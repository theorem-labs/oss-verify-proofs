(* SPDX-License-Identifier: MIT *)
(** MApiS.gzopen_s at GzSt's [gzops].  gz_open allocates the state, parses the mode ([mo_parse]: the
    mode, level, strategy and direct flag stay in range), allocates the path, opens the file ([mo_c_open]: musl's
    open at the flags gz_oflag gives, then fcntl for 'e'), moves to the file's end for 'a' ([mo_end_ap]) or reads
    the start offset for 'r' ([mo_start_rd]) (on the fresh fd of an empty file: offset 0, the entry as it was,
    [mo_lseek0]), and resets the handle ([MApi.gz_reset_m]), which then satisfies [h_ok] ([mo_fresh_ok],
    [mo_final]).  Every word gz_open opens with is one the nodes cover ([mo_word_ok]; "wx", O_WRONLY|O_CREAT|
    O_EXCL|O_TRUNC).
    zlib 1.4: mode 'G' (direct -1, reading only) and 'N' (O_NONBLOCK, which lps's open ignores on a
    regular file, so the words are unchanged); gz_open returns NULL for "rT", "wG" and "aG"; a read handle opens
    with direct 1 (auto-detect) or -1 ('G'); the fresh handle's junk and again start at 0 and gz_reset (1.4) sets
    junk -1 (reading), again 0 and skip 0 ([mo_rs]).  gzopen_m has six live branches: read -1 / 1, write 0 / 1,
    append 0 / 1. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MOwn MHandle MDriver MFile MApi MApiS MLib.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The mode string, the open flags                                           *)
(* ------------------------------------------------------------------------- *)

(** What gz_open's mode loop keeps: a mode it knows, a level of '0'..'9' or the default, one of the five
    strategies, direct -1 ('G', 1.4), 0 or 1 ('T'). *)
Definition pm_okp (p : gzmode) : Prop :=
  (pm_mode p = GZ_NONE \/ pm_mode p = GZ_READ \/ pm_mode p = GZ_WRITE \/ pm_mode p = GZ_APPEND)
  /\ -1 <= pm_level p <= 9 /\ 0 <= pm_strategy p <= 4 /\ (pm_direct p = -1 \/ pm_direct p = 0 \/ pm_direct p = 1).

Lemma mo_mode0 : pm_okp mode0.
Proof. unfold pm_okp, mode0, GZ_NONE, Z_DEFAULT_COMPRESSION, Z_DEFAULT_STRATEGY. cbn. lia. Qed.

Lemma mo_parse : forall m p pm, pm_okp p -> parse_mode m p = Some pm -> pm_okp pm.
Proof.
  induction m as [|c m IH]; intros p pm Hp E; cbn [parse_mode] in E.
  - injection E as <-. exact Hp.
  - destruct Hp as (Hm & Hl & Hs & Hd).
    repeat match type of E with
           | (if ?b then _ else _) = _ => let Eb := fresh "Eb" in destruct b eqn:Eb
           end;
    first [ discriminate E
          | eapply IH; [| exact E]; unfold pm_okp;
            cbn [pm_mode pm_level pm_strategy pm_direct pm_set_mode pm_set_level pm_set_strategy pm_set_direct
                 pm_set_cloexec pm_set_excl pm_set_nonblock];
            repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H end;
            repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end;
            unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND, Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE, Z_FIXED in *;
            repeat split; lia ].
Qed.

(** 1.4: gz_oflag takes the 'N' flag (O_NONBLOCK), which lps's open ignores on a regular file
    ([open_ignored_flags]), so every word below is the same as without it. *)
Lemma mo_lor_lf : forall m ce ex nb, Z.lor (gz_oflag m ce ex nb) O_LARGEFILE = gz_oflag m ce ex nb.
Proof.
  intros m ce ex nb. unfold gz_oflag. rewrite <- Z.lor_assoc. f_equal.
  rewrite (Z.lor_comm (Z.lor O_LARGEFILE _) O_LARGEFILE), Z.lor_assoc, Z.lor_diag. reflexivity.
Qed.

Lemma mo_ow_read : forall ce ex nb, open_word (gz_oflag GZ_READ ce ex nb) = 0.
Proof. intros [|] [|] [|]; reflexivity. Qed.

(** Each word gz_open opens with is one the nodes cover ("wx" too). *)
Lemma mo_word_ok : forall md ce ex nb, md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  oflags_okb (gz_oflag md ce ex nb) = true.
Proof. intros md ce ex nb [-> | [-> | ->]]; destruct ce, ex, nb; reflexivity. Qed.

Lemma mo_rd_fl : forall ce ex nb P fs s,
  open_entry P (gz_oflag GZ_READ ce ex nb) = FdFile P (wz 0) /\ open_fs fs P (gz_oflag GZ_READ ce ex nb) = fs
  /\ open_okb s P (gz_oflag GZ_READ ce ex nb) = match fs_lookup (gs_fs s) P with Some _ => true | None => false end.
Proof. intros ce ex nb P fs s. unfold open_entry, open_fs, open_okb. rewrite mo_ow_read. repeat split; reflexivity. Qed.

Lemma mo_wr_fl : forall ce ex nb P fs s,
  open_entry P (gz_oflag GZ_WRITE ce ex nb) = FdFileW P (wz 0)
  /\ open_fs fs P (gz_oflag GZ_WRITE ce ex nb) = fs_set fs P []
  /\ (open_okb s P (gz_oflag GZ_WRITE ce ex nb) = true -> fs_under (gs_fs s) P = false).
Proof.
  intros ce ex nb P fs s.
  destruct ce, ex, nb; (split; [reflexivity| split; [reflexivity|]]); unfold open_okb; intros H;
    (destruct (fs_under (gs_fs s) P); [vm_compute in H; discriminate H| reflexivity]).
Qed.

Lemma mo_ap_fl : forall ce ex nb P fs s,
  open_entry P (gz_oflag GZ_APPEND ce ex nb) = FdFileA P (wz 0)
  /\ open_fs fs P (gz_oflag GZ_APPEND ce ex nb) = append_open_fs fs P
  /\ (open_okb s P (gz_oflag GZ_APPEND ce ex nb) = true -> fs_under (gs_fs s) P = false).
Proof.
  intros ce ex nb P fs s.
  destruct ce, ex, nb; (split; [reflexivity| split; [reflexivity|]]); unfold open_okb; intros H;
    (destruct (fs_under (gs_fs s) P); [vm_compute in H; discriminate H| reflexivity]).
Qed.

(* ------------------------------------------------------------------------- *)
(* The ghost around the fresh fd                                             *)
(* ------------------------------------------------------------------------- *)

Section WithCeiling.
Context {CE__ : Ceiling}.

(** open's guard, on a name no fd names whose file, if any, is empty. *)
Lemma mo_guard : forall s P fl, fd_names_path (gs_fds s) P = false ->
  (forall d, fs_lookup (gs_fs s) P = Some d -> d = []) -> open_guard s P fl = false.
Proof.
  intros s P fl Hn He. unfold open_guard. rewrite Hn. cbn [orb].
  destruct (fs_lookup (gs_fs s) P) as [d|] eqn:El; [rewrite (He d ltac:(first [exact El | reflexivity]))|];
    destruct (open_word fl =? 0), (open_appendb fl); reflexivity.
Qed.

(** After a successful open: the new fd's entry, the only fd on the name. *)
Lemma mo_opened : forall s0 s2 s3 P fl,
  gs_fds s2 = gs_fds s0 -> fd_names_path (gs_fds s0) P = false ->
  fd_lookup (gs_fds s2) (alloc_fd (gs_fds s2)) = None ->
  s3 = open_ghost P fl (bv_unsigned (alloc_fd (gs_fds s2))) s2 ->
  gfd s3 (bv_unsigned (alloc_fd (gs_fds s0))) = Some (open_entry P fl)
  /\ only_fd (gs_fds s3) (bv_unsigned (alloc_fd (gs_fds s0))) P = true
  /\ gs_fds s3 = fd_insert (gs_fds s0) (alloc_fd (gs_fds s0)) (open_entry P fl)
  /\ gs_fs s3 = open_fs (gs_fs s2) P fl.
Proof.
  intros s0 s2 s3 P fl Ef Hn Hlk ->. unfold gfd, only_fd, open_ghost. cbn [gs_fds gs_fs set_ghost].
  rewrite Ef in *. rewrite Z_to_bv_bv_unsigned.
  rewrite GzGhost.fd_lookup_insert, GzGhost.bv_eqb_refl64. split; [reflexivity|].
  rewrite md_remove_insert by exact Hlk. rewrite Hn. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma mo_fe_at0 : forall E P, fe_file E = Some (P, wz 0) -> fe_at E (wz 0) = E.
Proof. intros E P H. destruct E; cbn [fe_file fe_at] in *; try discriminate H; injection H as -> ->; reflexivity. Qed.

End WithCeiling.

(* ------------------------------------------------------------------------- *)
(* The row                                                                   *)
(* ------------------------------------------------------------------------- *)

Section Open.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).
Local Notation h_ok := (h_ok dsinv obound).
Local Notation hblk := (hblk dblocks iblocks).

Lemma mo_gbind : forall {A B} (m : Monad.M GSt A) (f : A -> Monad.M GSt B) (P : @assn GSt) Q1 Q,
  mspec P m Q1 -> (forall a, mspec (Q1 a) (f a) Q) -> mspec P (gbind gops m f) Q.
Proof.
  intros A B m f P Q1 Q H1 H2. change (gbind gops m f) with (mbind m f). eapply mspec_bind; [exact H1| exact H2].
Qed.

Lemma mo_gret : forall {A} (a : A) (P : @assn GSt) (Q : A -> @assn GSt),
  (forall s mo, P s mo -> Q a s mo) -> mspec P (gret gops a) Q.
Proof. intros A a P Q H. change (gret gops a) with (@mret GSt A a). apply mspec_ret. exact H. Qed.

Lemma mo_gbind_ret : forall {A B} (a : A) (f : A -> Monad.M GSt B) (P : @assn GSt) Q,
  mspec P (f a) Q -> mspec P (gbind gops (gret gops a) f) Q.
Proof.
  intros A B a f P Q H. apply (mo_gbind (gret gops a) f P (fun x s mo => x = a /\ P s mo) Q).
  - apply mo_gret. intros s mo HP. split; [reflexivity| exact HP].
  - intros x. apply mspec_pointwise. intros s mo [-> HP]. eapply mspec_pre; [exact H|]. intros s' mo' [-> ->]. exact HP.
Qed.

(** musl's open at gz_open's flags, then fcntl for 'e': the fd lps allocates and the ghost [open_ghost] makes, or
    an errno and the state as it was. *)
Lemma mo_c_open : forall X path md ce ex nb s1,
  md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  name_okb (bytes_of path) = true -> open_guard s1 (bytes_of path) (gz_oflag md ce ex nb) = false ->
  3 <= bv_unsigned (alloc_fd (gs_fds s1)) <= 4096 ->
  mspec (fun s mo => s = s1 /\ own_g X s mo) (c_open gops path (gz_oflag md ce ex nb) 438)
        (fun r s mo => own_g X s mo
           /\ ((r = inl (bv_unsigned (alloc_fd (gs_fds s1))) /\ open_okb s1 (bytes_of path) (gz_oflag md ce ex nb) = true
                /\ fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) = None
                /\ s = open_ghost (bytes_of path) (gz_oflag md ce ex nb) (bv_unsigned (alloc_fd (gs_fds s1))) s1)
               \/ ((exists e, r = inr e) /\ s = s1))).
Proof.
  intros X path md ce ex nb s1 Hmd Hn Hg Ha. unfold c_open.
  assert (EL : Z.lor (gz_oflag md ce ex nb) O_LARGEFILE = gz_oflag md ce ex nb) by apply mo_lor_lf.
  assert (Hsys : forall mode, mspec (fun s mo => s = s1 /\ own_g X s mo) (g_sys_open path (gz_oflag md ce ex nb) mode)
     (fun v s mo => own_g X s mo
        /\ ((v = bv_unsigned (alloc_fd (gs_fds s1)) /\ open_okb s1 (bytes_of path) (gz_oflag md ce ex nb) = true
             /\ fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) = None
             /\ s = open_ghost (bytes_of path) (gz_oflag md ce ex nb) v s1)
            \/ (- 4095 <= v < 0 /\ s = s1)))).
  { intros mode. pose proof (g_sys_open_spec X path (gz_oflag md ce ex nb) mode s1 Hn) as H. rewrite EL in H.
    exact (H (mo_word_ok md ce ex nb Hmd) Hg Ha). }
  eapply mo_gbind; [apply Hsys|].
  intros v. apply mspec_pointwise. intros s2 mo2 (Ho & [(Ev & Hok & Hlk & Es) | (Hv & Es)]).
  - assert (Hr : fd_rangeb v = true)
      by (unfold fd_rangeb; rewrite Ev; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    eapply mo_gbind with (Q1 := fun _ s mo => s = s2 /\ own_g X s mo).
    + destruct ((0 <=? v) && negb (Z.land (gz_oflag md ce ex nb) O_CLOEXEC =? 0)).
      * eapply mo_gbind;
          [eapply mspec_pre; [apply (g_sys_fcntl_spec_s X v FD_CLOEXEC s2 Hr)| intros s mo [-> ->]; split; [reflexivity| exact Ho]]|].
        intros w. apply mo_gret. intros s mo H. exact H.
      * apply mo_gret. intros s mo [-> ->]. split; [reflexivity| exact Ho].
    + intros u. apply mo_gret. intros s mo [-> Ho']. split; [exact Ho'|]. left.
      replace (sys_failed v) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      split; [rewrite Ev; reflexivity|]. split; [exact Hok|]. split; [exact Hlk|]. rewrite Es, Ev. reflexivity.
  - eapply mo_gbind with (Q1 := fun _ s mo => s = s2 /\ own_g X s mo).
    + replace (0 <=? v) with false by (symmetry; apply Z.leb_gt; lia). cbn [andb].
      apply mo_gret. intros s mo [-> ->]. split; [reflexivity| exact Ho].
    + intros u. apply mo_gret. intros s mo [-> Ho']. split; [exact Ho'|]. right.
      replace (sys_failed v) with true
        by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
      split; [eexists; reflexivity| exact Es].
Qed.

(** lseek(fd, 0, SEEK_CUR or SEEK_END) on the fresh fd of an empty file: 0, the entry as it was. *)
Lemma mo_lseek0 : forall X s fd E P whence,
  fd_rangeb fd = true -> gfd s fd = Some E -> fe_file E = Some (P, wz 0) -> fs_lookup (gs_fs s) P = Some [] ->
  (is_wfd s fd = true -> wr_roomb s fd 0 = true) -> whence = SEEK_CUR \/ whence = SEEK_END ->
  mspec (fun s' mo => s' = s /\ own_g X s' mo) (c_lseek gops fd 0 whence)
        (fun r s' mo => own_g X s' mo /\ r = inl 0 /\ s' = ml_moved s fd E).
Proof.
  intros X s fd E P whence Hr HE Hf Hd Hw Hwh. unfold c_lseek.
  pose proof (ml_seek_ghost s fd E P (wz 0) [] whence 0 HE Hf Hd) as Esk.
  replace (lseek_base (wz whence) (wz 0) (len_word [])) with (Some (wz 0)) in Esk
    by (destruct Hwh as [-> | ->]; reflexivity).
  replace (lseek_dest (wz 0) (wz 0)) with (Some (wz 0)) in Esk by reflexivity.
  cbv beta iota in Esk. rewrite (mo_fe_at0 E P Hf) in Esk.
  assert (Hok : lseek_okb s fd 0 whence = true).
  { unfold lseek_okb. rewrite Hr, Esk. cbn [andb].
    destruct (is_wfd s fd) eqn:Ew; [|reflexivity]. cbn [negb orb].
    fold (ml_moved s fd E). rewrite (proj1 (ml_moved_same s fd E HE)). exact (Hw eq_refl). }
  eapply mo_gbind.
  { eapply mspec_pre; [apply (g_sys_lseek_spec X fd 0 whence s)|].
    intros s' mo [-> H]. split; [reflexivity| split; [exact H| exact Hok]]. }
  intros v. apply mspec_pointwise. intros s' mo (Ho & Hres). unfold lseek_res_g in Hres. rewrite Esk in Hres.
  destruct Hres as [-> ->]. apply mo_gret. intros s'' mo' [-> ->].
  split; [exact Ho|]. split; reflexivity.
Qed.

(** gz_open's start offset on a read handle: lseek(fd, 0, SEEK_CUR) = 0, the handle's start 0. *)
Lemma mo_start_rd : forall X s fd E P (g : G) {B} (K : G -> Monad.M GSt B) Q,
  fd_rangeb fd = true -> gfd s fd = Some E -> fe_file E = Some (P, wz 0) -> fs_lookup (gs_fs s) P = Some [] ->
  is_wfd s fd = false ->
  mspec (fun s' mo => s' = ml_moved s fd E /\ own_g X s' mo) (K (set_start 0 g)) Q ->
  mspec (fun s' mo => s' = s /\ own_g X s' mo)
        (gbind gops (gbind gops (c_lseek gops fd 0 SEEK_CUR)
                       (fun r => gret gops (set_start (match r with inl o => o | inr _ => 0 end) g))) K) Q.
Proof.
  intros X s fd E P g B K Q Hr HE Hf Hd Hw HK.
  eapply mo_gbind with (Q1 := fun g2 s' mo => g2 = set_start 0 g /\ s' = ml_moved s fd E /\ own_g X s' mo).
  - eapply mo_gbind.
    { apply (mo_lseek0 X s fd E P SEEK_CUR Hr HE Hf Hd); [intros H; rewrite Hw in H; discriminate H| left; reflexivity]. }
    intros r. apply mspec_pointwise. intros s1 mo1 (Ho & -> & ->). apply mo_gret. intros s' mo' [-> ->].
    split; [reflexivity|]. split; [reflexivity| exact Ho].
  - intros g2. apply mspec_pointwise. intros s1 mo1 (-> & -> & Ho).
    eapply mspec_pre; [exact HK|]. intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(** gz_open's append: lseek(fd, 0, SEEK_END) = 0 on the empty file, then the handle writes. *)
Lemma mo_end_ap : forall X s fd E P (g : G) {B} (K : G -> Monad.M GSt B) Q,
  fd_rangeb fd = true -> gfd s fd = Some E -> fe_file E = Some (P, wz 0) -> fs_lookup (gs_fs s) P = Some [] ->
  wr_roomb s fd 0 = true ->
  mspec (fun s' mo => s' = ml_moved s fd E /\ own_g X s' mo) (K (set_mode GZ_WRITE g)) Q ->
  mspec (fun s' mo => s' = s /\ own_g X s' mo)
        (gbind gops (gbind gops (c_lseek gops fd 0 SEEK_END) (fun _ => gret gops (set_mode GZ_WRITE g))) K) Q.
Proof.
  intros X s fd E P g B K Q Hr HE Hf Hd Hw HK.
  eapply mo_gbind with (Q1 := fun g2 s' mo => g2 = set_mode GZ_WRITE g /\ s' = ml_moved s fd E /\ own_g X s' mo).
  - eapply mo_gbind.
    { apply (mo_lseek0 X s fd E P SEEK_END Hr HE Hf Hd); [intros _; exact Hw| right; reflexivity]. }
    intros r. apply mspec_pointwise. intros s1 mo1 (Ho & -> & ->). apply mo_gret. intros s' mo' [-> ->].
    split; [reflexivity|]. split; [reflexivity| exact Ho].
  - intros g2. apply mspec_pointwise. intros s1 mo1 (-> & -> & Ho).
    eapply mspec_pre; [exact HK|]. intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(** gz_reset and the return: the handle's two blocks become its own, gz_reset_m's facts. *)
Lemma mo_reset_ret : forall Y (p q : gptr) (g2 : G) s0 (Q : option G -> @assn GSt),
  hblk (Some g2) = [fst p; fst q] -> msg_ok g2 ->
  (forall g4 s mo, own_k (hblk (Some (set_ain 0 (set_pos 0 g4))) ++ Y) (gs_fds s0) (gs_fs s0) s mo ->
     err_result (set_skip14 0 (set_again 0
                   (if g_mode g2 =? GZ_READ
                    then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g2))))
                    else set_reset 0 (set_past 0 (set_have 0 g2))))) Z_OK g4 ->
     msg_ok g4 -> g_msg g4 = None -> Q (Some (set_ain 0 (set_pos 0 g4))) s mo) ->
  mspec (fun s mo => s = s0 /\ own_g (fst q :: fst p :: Y) s mo) (gbind gops (gz_reset gops g2) (fun g3 => gret gops (Some g3)))
        Q.
Proof.
  intros Y p q g2 s0 Q Hb Hmo HQ.
  eapply mo_gbind.
  { eapply mspec_pre; [apply (gz_reset_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                i_init2 i_inflate i_reset i_end Y g2 (gs_fds s0) (gs_fs s0) Hmo)|].
    intros s mo [-> H]. eapply own_k_perm; [| exact (own_k_intro _ _ _ H)]. rewrite Hb. cbn [app]. apply perm_swap. }
  intros g3. apply mspec_pointwise. intros s mo (Hk & g4 & Her & Hmo4 & Hmsg & ->).
  apply mo_gret. intros s' mo' [-> ->]. exact (HQ g4 s mo Hk Her Hmo4 Hmsg).
Qed.

(** gz_open's fresh handle (gz_reset clears what it has not set; 1.4: junk and again start at 0). *)
Definition mo_g0 (p q : gptr) (md fd : Z) (path : list Z) (dr lv st : Z) : G :=
  mkGz p (mkX 0 0 0) md fd (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None []) dr 0 LOOK 0 0 0 0 lv st 0 0 0 Z_OK
       None (mkStrm (SrcIn 0) 0 0 0 ZNone).

(** gz_reset's fields on a fresh handle (gzlib.c 1.4 l.69-84, MApi's [gz_reset_m]). *)
Definition mo_rs (md : Z) (g : G) : G :=
  set_skip14 0 (set_again 0 (if md =? GZ_READ then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g))))
                             else set_reset 0 (set_past 0 (set_have 0 g)))).

(** The record's projections over its setters. *)
Local Ltac gzsimp :=
  cbn [g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past
       g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos s_src s_ain s_nout s_aout s_z
       b_ptr b_data fst snd Z.eqb
       set_x set_mode set_fd set_size set_want set_in set_out set_direct set_junk set_how set_again set_start set_eof
       set_past set_level set_strategy set_reset set_skip set_seek set_skip14 set_err set_msg set_strm set_have
       set_xnext set_pos set_src set_ain set_nout set_aout set_z set_inb set_outb] in *.

Local Ltac gzok_tac He :=
  unfold gz_ok, out_live, in_int, POS_MAX, GZBUFSIZE, LOOK, GZ_READ, GZ_WRITE in *; gzsimp;
  destruct He as [-> | ->]; unfold Z_OK, Z_MEM_ERROR;
  repeat split; try lia; try assumption; try reflexivity;
  first [intros [H _]; exfalso; lia | intros H; exfalso; lia].

(** The reset fresh handle satisfies [h_ok] and [open_ok]. *)
Lemma mo_fresh_ok : forall s (g4 : G) p q md fd path dr lv st C,
  (md = GZ_READ /\ (dr = 1 \/ dr = -1) \/ md = GZ_WRITE /\ (dr = 0 \/ dr = 1)) -> -1 <= lv <= 9 -> 0 <= st <= 4 ->
  3 <= fd <= 4096 -> Forall (fun c => 0 < c < 256) path -> zlen path < 32 ->
  (md = GZ_WRITE -> wr_roomb s fd 0 = true /\ flen s fd = 0) ->
  (md = GZ_READ -> rd_emptyb s fd = true /\ rd_offb s fd = true) ->
  (forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= C) -> C < WFILE_MAX ->
  err_result (mo_rs md (mo_g0 p q md fd path dr lv st)) Z_OK g4 ->
  g_msg g4 = None ->
  h_ok s (Some (set_ain 0 (set_pos 0 g4))) C /\ open_ok (Some (set_ain 0 (set_pos 0 g4)))
  /\ g_size (set_ain 0 (set_pos 0 g4)) = 0 /\ g_seek (set_ain 0 (set_pos 0 g4)) = 0
  /\ g_fd (set_ain 0 (set_pos 0 g4)) = fd.
Proof.
  intros s g4 p q md fd path dr lv st C Hmd Hlv Hst Hfd Hpb Hpl HW HR Hob HC (h & e & m & -> & He & Hh) Hmsg.
  assert (Hfr : fd_rangeb fd = true)
    by (unfold fd_rangeb; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
  destruct Hmd as [[-> Hdr]|[-> Hdr]].
  - (* read (1.4: direct 1, or -1 for 'G') *)
    unfold mo_rs, mo_g0 in *. rewrite Z.eqb_refl in *. gzsimp. subst m.
    assert (Eh : h = 0) by (destruct Hh as [-> | ->]; reflexivity). subst h.
    destruct (HR eq_refl) as [Hre Hro].
    split; [|split; [|split; [reflexivity| split; reflexivity]]].
    + apply h_ok_intro.
      * unfold src_ok. gzsimp. intros H. exfalso. apply H. reflexivity.
      * unfold wr_api. gzsimp. intros H. exfalso. unfold GZ_READ, GZ_WRITE in H. lia.
      * unfold er_api, msg_ok. gzsimp. intros _.
        split; [left; reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [left; reflexivity|].
        split; [intros H; exfalso; apply H; reflexivity|]. split; [left; reflexivity|].
        split; [unfold GZBUFSIZE; lia|]. split; [lia|].
        split; [destruct He as [-> | ->]; [left| right; left]; reflexivity|].
        split; [intros _; reflexivity|]. split; [intros H; exfalso; apply H; reflexivity|].
        split; [intros _; reflexivity|]. split; [constructor|]. split; [left; reflexivity|].
        split; [destruct He as [-> | ->]; unfold Z_OK, Z_MEM_ERROR, Z_BUF_ERROR; intros E; lia| reflexivity].
      * left. reflexivity.
      * destruct Hdr as [-> | ->]; gzok_tac He.
      * unfold z_ok, comp_live, in_off. gzsimp.
        split; [intros (H & _); exfalso; apply H; reflexivity|]. split; [intros d H; discriminate H|].
        split; [lia|]. split; [left; reflexivity|]. split; [intros _; lia| intros _ i0 Hi0; discriminate Hi0].
      * unfold h_file. gzsimp. split; [exact Hfr|].
        split; [intros H; exfalso; unfold GZ_READ, GZ_WRITE in H; lia| intros _; split; [exact Hre| split; [exact Hro| lia]]].
    + split; [intros g E; injection E as <-; left; reflexivity|].
      intros g E. injection E as <-. unfold gz_used. gzsimp. split; reflexivity.
  - (* write *)
    unfold mo_rs, mo_g0 in *. change (GZ_WRITE =? GZ_READ) with false in *. gzsimp. subst m.
    assert (Eh : h = 0) by (destruct Hh as [-> | ->]; reflexivity). subst h.
    destruct (HW eq_refl) as [Hwr Hfl].
    split; [|split; [|split; [reflexivity| split; reflexivity]]].
    + apply h_ok_intro.
      * unfold src_ok. gzsimp. intros H. exfalso. apply H. reflexivity.
      * unfold wr_api, fresh_ok, msg_ok, out_ok, comp_live. gzsimp. intros _.
        split; [split; [intros _; split; reflexivity| intros _; split; reflexivity]|].
        split; [intros H; exfalso; apply H; reflexivity|].
        split; [eexists; reflexivity|].
        split; [intros _; reflexivity|].
        split; [intros (H & _); exfalso; apply H; reflexivity|].
        split; [intros H; exfalso; apply H; reflexivity | left; reflexivity].
      * unfold er_api. gzsimp. intros H. exfalso. unfold GZ_READ, GZ_WRITE in H. lia.
      * right. reflexivity.
      * destruct Hdr as [-> | ->]; gzok_tac He.
      * unfold z_ok, comp_live, in_off. gzsimp.
        split; [intros (H & _); exfalso; apply H; reflexivity|]. split; [intros d H; discriminate H|].
        split; [lia|]. split; [left; reflexivity|]. split; [intros _; lia| intros _ i0 Hi0; discriminate Hi0].
      * unfold h_file. gzsimp. split; [exact Hfr|].
        split; [| intros H; exfalso; unfold GZ_READ, GZ_WRITE in H; lia].
        intros _. split; [exact Hwr|]. split; [| exact HC].
        match goal with |- _ + obound ?g <= _ => pose proof (Hob g eq_refl eq_refl eq_refl) end. lia.
    + split; [intros g E; injection E as <-; right; reflexivity|].
      intros g E. injection E as <-. unfold gz_used. gzsimp. split; reflexivity.
Qed.

(** gzopen_s's post for the fresh handle, from the ghost facts after the open (and lseek). *)
Lemma mo_final : forall Y C path s0 s mo (g4 : G) p q md dr lv st E v,
  v = bv_unsigned (alloc_fd (gs_fds s0)) ->
  (md = GZ_READ /\ (dr = 1 \/ dr = -1) \/ md = GZ_WRITE /\ (dr = 0 \/ dr = 1)) -> -1 <= lv <= 9 -> 0 <= st <= 4 ->
  3 <= v <= 4096 -> Forall (fun c => 0 < c < 256) path -> zlen path < 32 ->
  (forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= C) -> C < WFILE_MAX ->
  own_g (hblk (Some (set_ain 0 (set_pos 0 g4))) ++ Y) s mo ->
  gs_fds s = fd_insert (gs_fds s0) (alloc_fd (gs_fds s0)) E -> gfd s v = Some E ->
  fs_lookup (gs_fs s) (bytes_of path) = Some [] -> only_fd (gs_fds s) v (bytes_of path) = true ->
  (md = GZ_READ /\ E = FdFile (bytes_of path) (wz 0)
   \/ md = GZ_WRITE /\ (E = FdFileW (bytes_of path) (wz 0) \/ E = FdFileA (bytes_of path) (wz 0))) ->
  (gs_fs s = gs_fs s0 \/ (fs_under (gs_fs s0) (bytes_of path) = false /\ gs_fs s = fs_set (gs_fs s0) (bytes_of path) [])) ->
  fs_under (gs_fs s0) (bytes_of path) = false ->
  err_result (mo_rs md (mo_g0 p q md v path dr lv st)) Z_OK g4 ->
  g_msg g4 = None ->
  h_own Y C (Some (set_ain 0 (set_pos 0 g4))) s mo /\ open_ok (Some (set_ain 0 (set_pos 0 g4)))
  /\ (gs_fs s = gs_fs s0 \/ (fs_under (gs_fs s0) (bytes_of path) = false /\ gs_fs s = fs_set (gs_fs s0) (bytes_of path) []))
  /\ (forall g, Some (set_ain 0 (set_pos 0 g4)) = Some g ->
        g_fd g = bv_unsigned (alloc_fd (gs_fds s0)) /\ fd_on s (g_fd g) (bytes_of path)
        /\ (exists e, gs_fds s = fd_insert (gs_fds s0) (alloc_fd (gs_fds s0)) e)
        /\ fs_under (gs_fs s0) (bytes_of path) = false /\ g_size g = 0 /\ g_seek g = 0 /\ flen s (g_fd g) = 0)
  /\ (Some (set_ain 0 (set_pos 0 g4)) = None -> gs_fds s = gs_fds s0).
Proof.
  intros Y C path s0 s mo g4 p q md dr lv st E v Ev Hmd Hlv Hst Hv Hpb Hpl Hob HC Ho Efd HgE Hfs Hof HE Hfsp Hu Her Hmsg.
  assert (Hflen : flen s v = 0).
  { unfold flen. rewrite HgE. destruct HE as [[_ ->]|[_ [-> | ->]]]; cbv beta iota; [reflexivity| |];
      rewrite Hfs; reflexivity. }
  assert (HW : md = GZ_WRITE -> wr_roomb s v 0 = true /\ flen s v = 0).
  { intros Hw. split; [|exact Hflen].
    destruct HE as [[Hm _]|[_ [-> | ->]]]; [rewrite Hm in Hw; exfalso; unfold GZ_READ, GZ_WRITE in Hw; lia| |];
      unfold wr_roomb; rewrite HgE; cbv beta iota; rewrite Hfs; cbv beta iota; rewrite Hof; reflexivity. }
  assert (HR : md = GZ_READ -> rd_emptyb s v = true /\ rd_offb s v = true).
  { intros Hr. destruct HE as [[_ ->]|[Hm _]]; [| rewrite Hm in Hr; exfalso; unfold GZ_READ, GZ_WRITE in Hr; lia].
    split; [unfold rd_emptyb; rewrite HgE; cbv beta iota; rewrite Hfs; reflexivity|].
    unfold rd_offb. rewrite HgE. reflexivity. }
  destruct (mo_fresh_ok s g4 p q md v path dr lv st C Hmd Hlv Hst Hv Hpb Hpl HW HR Hob HC Her Hmsg)
    as (Hk & Hop & Hsz & Hsk & Hfd).
  split; [split; [exact Ho| exact Hk]|]. split; [exact Hop|]. split; [exact Hfsp|].
  split; [| intros E'; discriminate E'].
  intros g Eg. injection Eg as <-.
  rewrite Hfd. split; [exact Ev|].
  split; [exists E; split; [exact HgE| destruct HE as [[_ ->]|[_ [-> | ->]]]; reflexivity]|].
  split; [exists E; exact Efd|]. split; [exact Hu|]. split; [exact Hsz|]. split; [exact Hsk| exact Hflen].
Qed.

(** Closed boolean tests: computed. *)
Local Ltac zc :=
  repeat match goal with
  | |- context [?a =? ?b] =>
      let v := eval vm_compute in (a =? b) in
      lazymatch v with
      | true => change (a =? b) with true
      | false => change (a =? b) with false
      end
  | |- context [?a >? ?b] =>
      let v := eval vm_compute in (a >? b) in
      lazymatch v with
      | true => change (a >? b) with true
      | false => change (a >? b) with false
      end
  end.
Local Ltac zr := zc; cbn [andb negb orb]; cbv beta iota zeta.

Lemma gzopen_m :
  gzopen_s dblocks iblocks dsinv obound strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
    i_reset i_end.
Proof.
  intros Y C path mode s0 Hn Hpb Hpl Ha Hnm Hemp Hcan Hob HC.
  match goal with |- mspec _ _ ?Q => set (POST := Q) end.
  unfold gzopen, gz_open.
  apply mspec_pointwise. intros s1 mo1 [-> Ho1].
  pose proof (own_k_intro _ _ _ Ho1) as Hk1.
  eapply mo_gbind.
  { eapply mspec_pre; [apply (g_malloc_spec_k Y GZ_STATE_SIZE (gs_fds s0) (gs_fs s0)); unfold GZ_STATE_SIZE; lia|].
    intros s mo [-> ->]. exact Hk1. }
  intros [p|]; cbv beta iota.
  2:{ apply mo_gret. intros s mo (Ho & Ef & Efs). unfold POST.
      split; [apply h_own_None; exact Ho|]. split; [split; intros g E; discriminate E|].
      split; [left; exact Efs|]. split; [intros g E; discriminate E| intros _; exact Ef]. }
  (* the NULL returns: the state freed (then the path) *)
  assert (HN1 : mspec (own_k (fst p :: Y) (gs_fds s0) (gs_fs s0))
                      (gbind gops (gfree gops (Some p)) (fun _ => gret gops None)) POST).
  { eapply mo_gbind; [apply (g_free_spec_k Y p (gs_fds s0) (gs_fs s0))|].
    intros u. apply mo_gret. intros s mo (Ho & Ef & Efs). unfold POST.
    split; [apply h_own_None; exact Ho|]. split; [split; intros g E; discriminate E|].
    split; [left; exact Efs|]. split; [intros g E; discriminate E| intros _; exact Ef]. }
  destruct (parse_mode mode mode0) as [pm|] eqn:Epm.
  2:{ eapply mspec_pre; [exact HN1| intros s mo H; exact H]. }
  pose proof (mo_parse mode mode0 pm mo_mode0 Epm) as Hpm.
  destruct pm as [md lv st dr ce ex nb]. destruct Hpm as (Hm & Hl & Hs & Hd).
  cbn [pm_mode pm_level pm_strategy pm_direct pm_cloexec pm_excl pm_nonblock] in *.
  destruct Hm as [-> | [-> | [-> | ->]]]; destruct Hd as [-> | [-> | ->]]; zr.
  (* NULL: no mode; 1.4 (O4): reading with 'T', writing or appending with 'G' *)
  1-3, 6, 7, 10: eapply mspec_pre; [exact HN1| intros s mo H; exact H].
  (* READ ('G': direct -1; else 1), WRITE and APPEND (direct 0 or 1): the path, the open *)
  all: eapply mo_gbind;
         [eapply mspec_pre; [apply (g_malloc_spec_k (fst p :: Y) (zlen path + 1) (gs_fds s0) (gs_fs s0)); unfold zlen; lia|
                             intros s mo H; exact H]|].
  all: intros [q|]; cbv beta iota; [| eapply mspec_pre; [exact HN1| intros s mo H; exact H]].
  all: assert (HN2 : mspec (own_k (fst q :: fst p :: Y) (gs_fds s0) (gs_fs s0))
                           (gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None)))
                           POST)
         by (eapply mo_gbind; [apply (g_free_spec_k (fst p :: Y) q (gs_fds s0) (gs_fs s0))| intros u; exact HN1]).
  all: apply mspec_pointwise; intros s2 mo2 Hk2; pose proof Hk2 as (Ho2 & Ef2 & Efs2).
  all: eapply mo_gbind;
         [eapply mspec_pre;
            [apply (mo_c_open (fst q :: fst p :: Y) path _ ce ex nb s2);
               [ first [left; reflexivity| right; left; reflexivity| right; right; reflexivity]
               | exact Hn
               | apply mo_guard; [rewrite Ef2; exact Hnm| rewrite Efs2; exact Hemp]
               | rewrite Ef2; exact Ha ]
            | intros s mo [-> ->]; split; [reflexivity| exact Ho2]]|].
  all: intros rfd; apply mspec_pointwise; intros s3 mo3 (Ho3 & [(-> & Hok & Hlk & Es3) | ((e & ->) & ->)]);
         cbv beta iota zeta.
  2, 4, 6, 8, 10, 12: eapply mspec_pre; [exact HN2| intros s mo [-> ->]; split; [exact Ho3| split; assumption]].
  all: assert (Hr : fd_rangeb (bv_unsigned (alloc_fd (gs_fds s0))) = true)
         by (unfold fd_rangeb; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
  - (* READ *)
    apply mo_gbind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (mo_rd_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_READ ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3. rewrite Hokb in Hok.
    destruct (fs_lookup (gs_fs s2) (bytes_of path)) as [d|] eqn:El; [|discriminate Hok].
    rewrite Efs2 in El. pose proof (Hemp d El) as Ed. subst d.
    assert (Hu : fs_under (gs_fs s0) (bytes_of path) = false)
      by (destruct (fs_under (gs_fs s0) (bytes_of path)) eqn:U; [rewrite (Hcan eq_refl) in El; discriminate El| reflexivity]).
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some []) by (rewrite Efs3, Efs2; exact El).
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_start_rd (fst q :: fst p :: Y) s3 _ (FdFile (bytes_of path) (wz 0)) (bytes_of path));
        [exact Hr| exact HgE| reflexivity| exact Hfs3| unfold is_wfd; rewrite HgE; reflexivity|].
      cbv beta.
      apply (mo_reset_ret Y p q _ (ml_moved s3 (bv_unsigned (alloc_fd (gs_fds s0))) (FdFile (bytes_of path) (wz 0)))).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_READ _ lv st (FdFile (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs Ha
                  Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu Her Hmsg).
        + left. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. unfold ml_moved. cbn [gs_fds set_ghost]. rewrite Efd3, Z_to_bv_bv_unsigned, md_insert_insert.
          reflexivity.
        + unfold gfd. rewrite Ef5. exact (ml_gfd_moved s3 _ _).
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5, ml_only_moved. exact Hof.
        + left. split; reflexivity.
        + left. rewrite Efs5. unfold ml_moved. cbn [gs_fs set_ghost]. rewrite Efs3, Efs2. reflexivity. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* READ *)
    apply mo_gbind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (mo_rd_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_READ ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3. rewrite Hokb in Hok.
    destruct (fs_lookup (gs_fs s2) (bytes_of path)) as [d|] eqn:El; [|discriminate Hok].
    rewrite Efs2 in El. pose proof (Hemp d El) as Ed. subst d.
    assert (Hu : fs_under (gs_fs s0) (bytes_of path) = false)
      by (destruct (fs_under (gs_fs s0) (bytes_of path)) eqn:U; [rewrite (Hcan eq_refl) in El; discriminate El| reflexivity]).
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some []) by (rewrite Efs3, Efs2; exact El).
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_start_rd (fst q :: fst p :: Y) s3 _ (FdFile (bytes_of path) (wz 0)) (bytes_of path));
        [exact Hr| exact HgE| reflexivity| exact Hfs3| unfold is_wfd; rewrite HgE; reflexivity|].
      cbv beta.
      apply (mo_reset_ret Y p q _ (ml_moved s3 (bv_unsigned (alloc_fd (gs_fds s0))) (FdFile (bytes_of path) (wz 0)))).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_READ _ lv st (FdFile (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs Ha
                  Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu Her Hmsg).
        + left. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. unfold ml_moved. cbn [gs_fds set_ghost]. rewrite Efd3, Z_to_bv_bv_unsigned, md_insert_insert.
          reflexivity.
        + unfold gfd. rewrite Ef5. exact (ml_gfd_moved s3 _ _).
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5, ml_only_moved. exact Hof.
        + left. split; reflexivity.
        + left. rewrite Efs5. unfold ml_moved. cbn [gs_fs set_ghost]. rewrite Efs3, Efs2. reflexivity. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* WRITE *)
    apply mo_gbind_ret. cbv beta. cbn [g_mode]. zr. apply mo_gbind_ret. cbv beta.
    destruct (mo_wr_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_WRITE ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3.
    pose proof (Hokb Hok) as Hu. rewrite Efs2 in Hu.
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some [])
      by (rewrite Efs3, GzGhost.fs_lookup_set, path_eqb_refl; reflexivity).
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_reset_ret Y p q _ s3).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_WRITE _ lv st (FdFileW (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs
                  Ha Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu Her Hmsg).
        + right. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. exact Efd3.
        + unfold gfd. rewrite Ef5. exact HgE.
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5. exact Hof.
        + right. split; [reflexivity| left; reflexivity].
        + right. split; [exact Hu|]. rewrite Efs5, Efs3, Efs2. reflexivity. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* WRITE *)
    apply mo_gbind_ret. cbv beta. cbn [g_mode]. zr. apply mo_gbind_ret. cbv beta.
    destruct (mo_wr_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_WRITE ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3.
    pose proof (Hokb Hok) as Hu. rewrite Efs2 in Hu.
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some [])
      by (rewrite Efs3, GzGhost.fs_lookup_set, path_eqb_refl; reflexivity).
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_reset_ret Y p q _ s3).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_WRITE _ lv st (FdFileW (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs
                  Ha Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu Her Hmsg).
        + right. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. exact Efd3.
        + unfold gfd. rewrite Ef5. exact HgE.
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5. exact Hof.
        + right. split; [reflexivity| left; reflexivity].
        + right. split; [exact Hu|]. rewrite Efs5, Efs3, Efs2. reflexivity. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* APPEND *)
    destruct (mo_ap_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_APPEND ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3.
    pose proof (Hokb Hok) as Hu. rewrite Efs2 in Hu.
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some []).
    { rewrite Efs3, GzGhost.fs_lookup_append_open, path_eqb_refl, Efs2.
      destruct (fs_lookup (gs_fs s0) (bytes_of path)) as [d|] eqn:El; [rewrite (Hemp d ltac:(first [exact El | reflexivity]))|]; reflexivity. }
    assert (Hwr : wr_roomb s3 (bv_unsigned (alloc_fd (gs_fds s0))) 0 = true).
    { unfold wr_roomb. rewrite HgE. cbv beta iota. rewrite Hfs3. cbv beta iota. rewrite Hof. reflexivity. }
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_end_ap (fst q :: fst p :: Y) s3 _ (FdFileA (bytes_of path) (wz 0)) (bytes_of path));
        [exact Hr| exact HgE| reflexivity| exact Hfs3| exact Hwr|].
      cbv beta. cbn [g_mode set_mode]. zr. apply mo_gbind_ret. cbv beta.
      apply (mo_reset_ret Y p q _ (ml_moved s3 (bv_unsigned (alloc_fd (gs_fds s0))) (FdFileA (bytes_of path) (wz 0)))).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_WRITE _ lv st (FdFileA (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs
                  Ha Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu Her Hmsg).
        + right. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. unfold ml_moved. cbn [gs_fds set_ghost]. rewrite Efd3, Z_to_bv_bv_unsigned, md_insert_insert.
          reflexivity.
        + unfold gfd. rewrite Ef5. exact (ml_gfd_moved s3 _ _).
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5, ml_only_moved. exact Hof.
        + right. split; [reflexivity| right; reflexivity].
        + rewrite Efs5. unfold ml_moved. cbn [gs_fs set_ghost]. rewrite Efs3, Efs2. unfold append_open_fs.
          destruct (fs_lookup (gs_fs s0) (bytes_of path)) eqn:El; [left; reflexivity| right; split; [exact Hu| reflexivity]]. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* APPEND *)
    destruct (mo_ap_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_APPEND ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3.
    pose proof (Hokb Hok) as Hu. rewrite Efs2 in Hu.
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some []).
    { rewrite Efs3, GzGhost.fs_lookup_append_open, path_eqb_refl, Efs2.
      destruct (fs_lookup (gs_fs s0) (bytes_of path)) as [d|] eqn:El; [rewrite (Hemp d ltac:(first [exact El | reflexivity]))|]; reflexivity. }
    assert (Hwr : wr_roomb s3 (bv_unsigned (alloc_fd (gs_fds s0))) 0 = true).
    { unfold wr_roomb. rewrite HgE. cbv beta iota. rewrite Hfs3. cbv beta iota. rewrite Hof. reflexivity. }
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_end_ap (fst q :: fst p :: Y) s3 _ (FdFileA (bytes_of path) (wz 0)) (bytes_of path));
        [exact Hr| exact HgE| reflexivity| exact Hfs3| exact Hwr|].
      cbv beta. cbn [g_mode set_mode]. zr. apply mo_gbind_ret. cbv beta.
      apply (mo_reset_ret Y p q _ (ml_moved s3 (bv_unsigned (alloc_fd (gs_fds s0))) (FdFileA (bytes_of path) (wz 0)))).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_WRITE _ lv st (FdFileA (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs
                  Ha Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu Her Hmsg).
        + right. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. unfold ml_moved. cbn [gs_fds set_ghost]. rewrite Efd3, Z_to_bv_bv_unsigned, md_insert_insert.
          reflexivity.
        + unfold gfd. rewrite Ef5. exact (ml_gfd_moved s3 _ _).
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5, ml_only_moved. exact Hof.
        + right. split; [reflexivity| right; reflexivity].
        + rewrite Efs5. unfold ml_moved. cbn [gs_fs set_ghost]. rewrite Efs3, Efs2. unfold append_open_fs.
          destruct (fs_lookup (gs_fs s0) (bytes_of path)) eqn:El; [left; reflexivity| right; split; [exact Hu| reflexivity]]. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
Qed.

End Open.
