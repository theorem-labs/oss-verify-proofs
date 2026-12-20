(** * MgT.TdGzOpen —         (minigzip S3's TD facts, 2026-11-03): S3's TD_gzopen at minigzip's record
    ([GzInst.GzOpsMg.gr_opsMg]: gzopsW with    's sealed open, [g_sys_openW (sealZ path)]).

    gz_open of OUT_NAME, at any mode string, from a state where no live fd names the sealed name: every path is
    defined (lps's answers followed, no [unr] leaf) and keeps the hidden relation [TdW.GR]; a handle it returns owns
    exactly its state and path blocks ([MHandle.hblk gr_dblocks gr_iblocks],        's block function), and its fd is
    in lps's range.  The walk is GzM.MOpen's at W:
    - [gwf_open_all]: any open keeps [gwf] (append too); [gwf_ins]: a fd entry replaced keeps it;
    - [g_sys_lseekW_spec]: GzStW's lseek at [own_g] (MFile's [g_sys_lseek_spec] with the W decoder, no room test);
    - [seek_fresh_ok]: lseek(fd, 0, SEEK_CUR or SEEK_END) on a fd of a held file has an answer;
    - [go_c_open], [go_c_lseek], [go_reset]: musl's open (then fcntl for 'e'), lseek, and gz_reset at gr_opsMg;
    - [go_tail]: gz_reset and the return of the fresh handle;
    - [tdoW_gzopen]: S3's TD_gzopen, its blocks given as [hbo].
    #2049: a fd holds an inode, and an open needs a free lowest fd ([Lib.Nodes.nsafe]); [seek_fresh_ok] and
    [g_sys_lseekW_spec] read the inode's bytes ([GzM.MFile.g_sys_lseek_spec]'s #2049 proof at the W decoder);
    [go_c_open] takes [GzM.MFile.open_hubb] and the free fd; [tdoW_gzopen] takes, in place of the old model's
    [MgS3U.nolive], that OUT_NAME's walks at gz_open's words are modeled and answered by the hub, that its read open
    binds nothing or a file (an lseek of a folder fd has no ghost answer), and the free lowest fd. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpec RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzModelsRS GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzGhost.
(*        m20 (team-lead 08:22Z ruling 1, D1): the flag lemmas [mo_*] from GzM/MOpenFl (agreement edition p7k1),
   not from gzio's harness text GzM/MOpen, which leaves the minigzip cone. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MFile MApi MOpenFl.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MHandle.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require MgS3U MgStdioR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW TdNodes TdOpen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require TdGzKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** Any open keeps [gwf] (a read open, a create, an append open). *)
Lemma gwf_open_all : forall p fl v s, gwf s -> gwf (open_ghost p fl v s).
Proof. intros p fl v s Hw. exact (TdGzKit.gwf_open p fl v s Hw). Qed.

(** A fd's entry replaced keeps [gwf]. *)
Lemma gwf_ins : forall s k e, gwf s -> gwf (set_ghost (fd_insert (gs_fds s) k e) (gs_fs s) s).
Proof.
  intros s k e (N & S & C). split; [exact (nodup_insert _ _ _ N)|]. split; [exact S|].
  exact (chan_insert s k e (gs_fs s) C).
Qed.

(** lseek(fd, 0, SEEK_CUR or SEEK_END) on a fd of a file: an answer (a new offset or an errno).  #2049: the fd holds
    an inode, whose bytes give the size (no key lookup). *)
Lemma seek_fresh_ok : forall s fd e (i : Fs.ino) cur whence, gfd s fd = Some e -> fe_file e = Some (i, cur) ->
  whence = SEEK_CUR \/ whence = SEEK_END -> seek_ghost s fd 0 whence <> SkNone.
Proof.
  intros s fd e i cur whence Hg Hf Hw. unfold seek_ghost. rewrite Hg, Hf.
  destruct Hw as [-> | ->].
  - replace (lseek_base (wz SEEK_CUR) cur (len_word (fs_ino_data (gs_fs s) i))) with (Some cur) by reflexivity.
    destruct (lseek_dest cur (wz 0)); discriminate.
  - replace (lseek_base (wz SEEK_END) cur (len_word (fs_ino_data (gs_fs s) i)))
      with (Some (len_word (fs_ino_data (gs_fs s) i))) by reflexivity.
    destruct (lseek_dest (len_word (fs_ino_data (gs_fs s) i)) (wz 0)); discriminate.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** GzStW's lseek at [own_g]: lps's answer, the ghost moved as [seek_ghost] says. *)
Lemma g_sys_lseekW_spec : forall X fd off whence s0,
  fd_rangeb fd = true -> seek_ghost s0 fd off whence <> SkNone ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_lseekW fd off whence)
        (fun v s mo => own_g X s mo /\ lseek_res_g s0 fd off whence v s).
Proof.
  intros X fd off whence s0 Hr Hm. unfold g_sys_lseekW.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  rewrite Hr. cbn [negb].
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  assert (Hsafe : forall dp, fd_lookup (m_fds mo2) (wz fd) <> Some (FdDir dp)).
  { intros dp. rewrite EF. intros Hd. apply Hm. unfold seek_ghost, gfd. rewrite Hd. reflexivity. }
  unfold lseek_res_g. unfold seek_ghost, gfd in Hm |- *.
  destruct (fd_lookup (gs_fds s0) (wz fd)) as [e|] eqn:Hlk.
  2:{ (* a closed fd: -EBADF *)
    apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs (_ & Hl).
    unfold lseek_res in Hl. cbv zeta in Hl. rewrite EF, Hlk in Hl. destruct Hl as [-> ->].
    exists (- EBADF). split; [apply dec_isW_err; unfold EBADF; lia|]. split; [exact Ho| split; reflexivity]. }
  destruct (fe_file e) as [[p cur]|] eqn:Hfe; [|exfalso; apply Hm; reflexivity].
  (* #2049: the file fd holds an inode; its size is [fs_ino_data]'s *)
  set (data := fs_ino_data (gs_fs s0) p) in *.
  destruct (lseek_base (wz whence) cur (len_word data)) as [base|] eqn:Hb; [|exfalso; apply Hm; reflexivity].
  destruct (lseek_dest base (wz off)) as [r|] eqn:Hd.
  - (* the new offset *)
    set (e' := fe_at e r).
    eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ v = bv_unsigned r
                                   /\ OWN X (Gg (fd_insert (gs_fds s0) (wz fd) e') (gs_fs s0)) (gs_p s0) mo).
    + apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs Hst.
      pose proof Hst as (_ & Hl).
      unfold lseek_res in Hl. cbv zeta in Hl. rewrite EF, EFS, Hlk, Hfe in Hl. cbv iota zeta in Hl.
      change (fs_ino_data (gs_fs s0) p) with data in Hl. rewrite Hb, Hd in Hl. destruct Hl as [-> Emo].
      exists (bv_unsigned r). split; [apply dec_isW_eff0u|]. split; [reflexivity|]. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| subst mo'; reflexivity| |].
      * subst mo'. cbn [m_fds with_fds]. reflexivity.
      * subst mo'. cbn [m_fs with_fds]. exact EFS.
    + intros v. apply mspec_pointwise. intros s mo (-> & -> & H).
      eapply mspec_bind with (Q1 := fun _ s' mo' => s' = set_ghost (fd_insert (gs_fds s0) (wz fd) e') (gs_fs s0) s0
                                                    /\ mo' = mo).
      * intros s1 mo1 [-> ->]. cbn. split; reflexivity.
      * intros u. apply mspec_ret. intros s' mo' [-> ->]. split; [exact H|]. split; reflexivity.
  - (* -EINVAL *)
    apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs (_ & Hl).
    unfold lseek_res in Hl. cbv zeta in Hl. rewrite EF, EFS, Hlk, Hfe in Hl. cbv iota zeta in Hl.
    change (fs_ino_data (gs_fs s0) p) with data in Hl. rewrite Hb, Hd in Hl. destruct Hl as [-> ->].
    exists (- EINVAL). split; [apply dec_isW_err; unfold EINVAL; lia|]. split; [exact Ho| split; reflexivity].
Qed.

Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb := (MHandle.hblk gr_dblocks gr_iblocks).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).

(** A handle's blocks, [None] none: S3's [oblk] at        's block function. *)
Definition hbo (r : option G) : list bptr := match r with Some g => hb (Some g) | None => [] end.

Lemma go_bind : forall {A B} (m : M GSt A) (f : A -> M GSt B) (P : @assn GSt) Q1 Q,
  mspec P m Q1 -> (forall a, mspec (Q1 a) (f a) Q) -> mspec P (gbind gops m f) Q.
Proof.
  intros A B m f P Q1 Q H1 H2. change (gbind gops m f) with (mbind m f). eapply mspec_bind; [exact H1| exact H2].
Qed.

Lemma go_ret : forall {A} (a : A) (P : @assn GSt) (Q : A -> @assn GSt),
  (forall s mo, P s mo -> Q a s mo) -> mspec P (gret gops a) Q.
Proof. intros A a P Q H. change (gret gops a) with (@mret GSt A a). apply mspec_ret. exact H. Qed.

Lemma go_bind_ret : forall {A B} (a : A) (f : A -> M GSt B) (P : @assn GSt) Q,
  mspec P (f a) Q -> mspec P (gbind gops (gret gops a) f) Q.
Proof.
  intros A B a f P Q H. apply (go_bind (gret gops a) f P (fun x s mo => x = a /\ P s mo) Q).
  - apply go_ret. intros s mo HP. split; [reflexivity| exact HP].
  - intros x. apply mspec_pointwise. intros s mo [-> HP]. eapply mspec_pre; [exact H|]. intros s' mo' [-> ->]. exact HP.
Qed.

(** musl's open of the sealed OUT_NAME at gz_open's flags, then fcntl for 'e'. *)
Lemma go_c_open : forall Y md ce ex nb s1,
  md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  open_guardW s1 pOUT (gz_oflag md ce ex nb) = false ->
  open_hubb s1 pOUT (gz_oflag md ce ex nb) = true ->
  3 <= bv_unsigned (alloc_fd (gs_fds s1)) <= 4096 ->
  fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) = None ->
  mspec (fun s mo => s = s1 /\ own_g Y s mo) (c_open gops OUT_NAME (gz_oflag md ce ex nb) 438)
        (fun r s mo => own_g Y s mo
           /\ ((r = inl (bv_unsigned (alloc_fd (gs_fds s1))) /\ open_okb s1 pOUT (gz_oflag md ce ex nb) = true
                /\ fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) = None
                /\ s = open_ghost pOUT (gz_oflag md ce ex nb) (bv_unsigned (alloc_fd (gs_fds s1))) s1)
               \/ ((exists e, r = inr e) /\ s = s1))).
Proof.
  intros Y md ce ex nb s1 Hmd Hg Hh Ha Hfree. unfold c_open.
  assert (EL : Z.lor (gz_oflag md ce ex nb) O_LARGEFILE = gz_oflag md ce ex nb) by apply mo_lor_lf.
  assert (Hsys : forall mode, mspec (fun s mo => s = s1 /\ own_g Y s mo) (g_sys_openW (sealZ OUT_NAME) (gz_oflag md ce ex nb) mode)
     (fun v s mo => own_g Y s mo
        /\ ((v = bv_unsigned (alloc_fd (gs_fds s1)) /\ open_okb s1 pOUT (gz_oflag md ce ex nb) = true
             /\ fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) = None
             /\ s = open_ghost pOUT (gz_oflag md ce ex nb) v s1)
            \/ (- 4095 <= v < 0 /\ s = s1)))).
  { intros mode. pose proof (g_sys_openW_spec Y (sealZ OUT_NAME) (gz_oflag md ce ex nb) mode s1) as H. rewrite EL in H.
    apply H; [vm_compute; reflexivity| exact (mo_word_ok md ce ex nb Hmd)| exact Hg| exact Hh| exact Ha| exact Hfree]. }
  eapply go_bind; [apply Hsys|].
  intros v. apply mspec_pointwise. intros s2 mo2 (Ho & [(Ev & Hok & Hlk & Es) | (Hv & Es)]).
  - assert (Hr : fd_rangeb v = true)
      by (unfold fd_rangeb; rewrite Ev; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    eapply go_bind with (Q1 := fun _ s mo => s = s2 /\ own_g Y s mo).
    + destruct ((0 <=? v) && negb (Z.land (gz_oflag md ce ex nb) O_CLOEXEC =? 0)).
      * eapply go_bind;
          [eapply mspec_pre; [apply (g_sys_fcntl_spec_s Y v FD_CLOEXEC s2 Hr)| intros s mo [-> ->]; split; [reflexivity| exact Ho]]|].
        intros w. apply go_ret. intros s mo H. exact H.
      * apply go_ret. intros s mo [-> ->]. split; [reflexivity| exact Ho].
    + intros u. apply go_ret. intros s mo [-> Ho']. split; [exact Ho'|]. left.
      replace (sys_failed v) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      split; [rewrite Ev; reflexivity|]. split; [exact Hok|]. split; [exact Hlk|]. rewrite Es, Ev. reflexivity.
  - eapply go_bind with (Q1 := fun _ s mo => s = s2 /\ own_g Y s mo).
    + replace (0 <=? v) with false by (symmetry; apply Z.leb_gt; lia). cbn [andb].
      apply go_ret. intros s mo [-> ->]. split; [reflexivity| exact Ho].
    + intros u. apply go_ret. intros s mo [-> Ho']. split; [exact Ho'|]. right.
      replace (sys_failed v) with true
        by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
      split; [eexists; reflexivity| exact Es].
Qed.

(** lseek(fd, 0, whence) with an answer, at [GR]: the result ignored, the relation kept. *)
Lemma go_c_lseek : forall Y s1 fd whence, fd_rangeb fd = true -> seek_ghost s1 fd 0 whence <> SkNone -> gwf s1 ->
  mspec (fun s mo => s = s1 /\ own_g Y s mo) (c_lseek gops fd 0 whence) (fun _ s mo => GR Y s mo).
Proof.
  intros Y s1 fd whence Hr Hk Hw. unfold c_lseek.
  eapply go_bind; [apply (g_sys_lseekW_spec Y fd 0 whence s1 Hr Hk)|].
  intros v. apply go_ret. intros s mo [Ho Hres]. split; [exact Ho|].
  unfold lseek_res_g in Hres. destruct (seek_ghost s1 fd 0 whence) as [r e'|e|].
  - destruct Hres as [_ ->]. apply gwf_ins. exact Hw.
  - destruct Hres as [_ ->]. exact Hw.
  - contradiction.
Qed.

(** gz_reset on a handle with no message: field updates only. *)
Lemma go_reset : forall (g : G) (P : @assn GSt) (Q : G -> @assn GSt), g_msg g = None ->
  (forall g', hb (Some g') = hb (Some g) -> g_fd g' = g_fd g -> forall s mo, P s mo -> Q g' s mo) ->
  mspec P (gz_reset gops g) Q.
Proof.
  intros g P Q Hm H. unfold gz_reset. cbv zeta.
  (* zlib 1.4's gz_reset: past = 0 first, junk = -1 when reading, again = 0, skip = 0 (and the ghost seek) *)
  set (g3 := set_skip14 0 (set_again 0 (if g_mode (set_past 0 (set_have 0 g)) =? GZ_READ
                                        then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g))))
                                        else set_reset 0 (set_past 0 (set_have 0 g))))).
  assert (Hm3 : g_msg g3 = None)
    by (unfold g3; destruct (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ); exact Hm).
  assert (Hb3 : hb (Some g3) = hb (Some g))
    by (apply MHandle.hblk_same; unfold g3, MHandle.same_blk; destruct (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ);
        repeat split).
  assert (Hf3 : g_fd g3 = g_fd g)
    by (unfold g3; destruct (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ); reflexivity).
  clearbody g3. unfold gz_error. cbv zeta. rewrite Hm3. cbv iota.
  replace ((Z_OK =? Z_OK) || (Z_OK =? Z_BUF_ERROR)) with true by reflexivity. cbv iota.
  eapply go_bind with (Q1 := fun g4 s mo => P s mo /\ hb (Some g4) = hb (Some g) /\ g_fd g4 = g_fd g).
  - apply go_bind_ret. apply go_ret. intros s mo HP. split; [exact HP|]. split.
    + rewrite <- Hb3. apply MHandle.hblk_same. unfold MHandle.same_blk. repeat split.
    + exact Hf3.
  - intros g4. apply go_ret. intros s mo (HP & Hb4 & Hf4). apply H; [| exact Hf4| exact HP].
    rewrite <- Hb4. apply MHandle.hblk_same. unfold MHandle.same_blk. repeat split.
Qed.

(** gz_reset and the return of the fresh handle, whose blocks are its state's and its path's. *)
Lemma go_tail : forall X (p q : gptr) (fdv : Z) (g2 : G), fd_rangeb fdv = true ->
  mspec (fun s mo => g_msg g2 = None /\ hb (Some g2) = [fst p; fst q] /\ g_fd g2 = fdv /\ GR (fst q :: fst p :: X) s mo)
        (gbind gops (gz_reset gops g2) (fun g3 => gret gops (Some g3)))
        (fun r s mo => (forall g, r = Some g -> fd_rangeb (g_fd g) = true) /\ GR (hbo r ++ X) s mo).
Proof.
  intros X p q fdv g2 Hr. apply mspec_pointwise. intros s4 mo4 (Hm4 & Hb4 & Hf4 & [Ho4 Hw4]).
  eapply go_bind.
  { apply (go_reset g2 _ (fun g3 s mo => s = s4 /\ mo = mo4 /\ hb (Some g3) = [fst p; fst q] /\ g_fd g3 = fdv) Hm4).
    intros g' Hb' Hf' s mo [-> ->]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite Hb'; exact Hb4| rewrite Hf'; exact Hf4]. }
  intros g3. apply go_ret. intros s mo (-> & -> & Hb3 & Hf3).
  split; [intros g E; injection E as <-; rewrite Hf3; exact Hr|].
  cbn [hbo]. rewrite Hb3. split; [| exact Hw4]. eapply own_g_perm; [| exact Ho4]. apply perm_swap.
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

(** S3's TD_gzopen.  The walk premise is asked at the word of the mode [mode] parses to only, and the read
    open's premise (OUT_NAME's read open binds nothing or a file) at a read mode only. *)
Lemma tdoW_gzopen : forall (s0 : GSt) (mode : list Z),
  (forall pm, parse_mode mode mode0 = Some pm ->
     open_unmodeledb (gs_fs s0) pOUT (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm)) = false
     /\ open_hubb s0 pOUT (gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm)) = true) ->
  (forall pm, parse_mode mode mode0 = Some pm -> pm_mode pm = GZ_READ ->
     forall e fs', open_target (gs_fs s0) pOUT 0 = Some (e, fs') -> exists i, e = FdFile i (wz 0)) ->
  fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None ->
  tdoW [] (fun s => s = s0) (gzopen gops OUT_NAME mode) hbo
       (fun r _ => forall g, r = Some g -> fd_rangeb (g_fd g) = true).
Proof.
  intros s0 mode HW HR HF X. cbn [app]. unfold gzopen, gz_open.
  apply mspec_pointwise. intros s1 mo1 [-> [Ho0 Hw0]].
  set (F := gs_fds s0). set (FS := gs_fs s0).
  assert (HWk : forall s, ghost_is F FS s -> gwf s) by (intros s [E1 E2]; exact (gwf_same s0 s E1 E2 Hw0)).
  assert (KG : forall Y s mo, own_k Y F FS s mo -> GR Y s mo) by (intros Y s mo [Ho Hg]; split; [exact Ho| exact (HWk s Hg)]).
  match goal with |- mspec _ _ ?Q => set (POST := Q) end.
  assert (PN : forall s mo, own_k X F FS s mo -> POST None s mo).
  { intros s mo Hk. unfold POST. split; [intros g E; discriminate E| exact (KG X s mo Hk)]. }
  eapply go_bind.
  { eapply mspec_pre; [apply (g_malloc_spec_k X GZ_STATE_SIZE F FS); unfold GZ_STATE_SIZE; lia|].
    intros s mo [-> ->]. exact (own_k_intro _ _ _ Ho0). }
  intros [p|]; cbv beta iota.
  2:{ apply go_ret. intros s mo Hk. exact (PN s mo Hk). }
  (* the NULL returns: the state freed (then the path) *)
  assert (HN1 : mspec (own_k (fst p :: X) F FS) (gbind gops (gfree gops (Some p)) (fun _ => gret gops None)) POST).
  { eapply go_bind; [apply (g_free_spec_k X p F FS)|]. intros u. apply go_ret. intros s mo Hk. exact (PN s mo Hk). }
  destruct (parse_mode mode mode0) as [pm|] eqn:Epm.
  2:{ eapply mspec_pre; [exact HN1| intros s mo H; exact H]. }
  specialize (HW pm eq_refl). specialize (HR pm eq_refl).
  pose proof (mo_parse mode mode0 pm mo_mode0 Epm) as Hpm.
  destruct pm as [md lv st dr ce ex nb]. destruct Hpm as (Hm & Hlv & Hst & Hd).
  cbn [pm_mode pm_level pm_strategy pm_direct pm_cloexec pm_excl pm_nonblock] in *.
  destruct Hm as [-> | [-> | [-> | ->]]]; destruct Hd as [-> | [-> | ->]]; zr.
  (* NULL: no mode; 1.4 (O4): reading with 'T', writing or appending with 'G' *)
  1-3, 6, 7, 10: eapply mspec_pre; [exact HN1| intros s mo H; exact H].
  (* READ ('G' or plain), WRITE and APPEND (direct 0 or 1): the path, the open *)
  all: eapply go_bind;
         [eapply mspec_pre; [apply (g_malloc_spec_k (fst p :: X) (zlen OUT_NAME + 1) F FS); unfold zlen; lia|
                             intros s mo H; exact H]|].
  all: intros [q|]; cbv beta iota; [| eapply mspec_pre; [exact HN1| intros s mo H; exact H]].
  all: assert (HN2 : mspec (own_k (fst q :: fst p :: X) F FS)
                           (gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None)))
                           POST)
         by (eapply go_bind; [apply (g_free_spec_k (fst p :: X) q F FS)| intros u; exact HN1]).
  all: apply mspec_pointwise; intros s2 mo2 Hk2; pose proof Hk2 as (Ho2 & Ef2 & Efs2).
  all: assert (Hw2 : gwf s2) by (apply HWk; split; assumption).
  all: assert (Hg2 : forall fl, open_unmodeledb (gs_fs s0) pOUT fl = false /\ open_hubb s0 pOUT fl = true ->
                      open_guardW s2 pOUT fl = false /\ open_hubb s2 pOUT fl = true)
         by (intros fl' [W1 W2]; split;
             [ unfold open_guardW; apply open_held_false_u; [vm_compute; reflexivity| rewrite Efs2; exact W1]
             | unfold open_hubb in W2 |- *; rewrite Efs2; exact W2 ]).
  all: assert (Hfree2 : fd_lookup (gs_fds s2) (alloc_fd (gs_fds s2)) = None) by (rewrite Ef2; exact HF).
  all: try assert (HR2 : forall ce ex nb, open_okb s2 pOUT (gz_oflag GZ_READ ce ex nb) = true ->
                      exists i, open_entry (gs_fs s2) pOUT (gz_oflag GZ_READ ce ex nb) = FdFile i (wz 0))
         by (intros ce' ex' nb' Hok'; unfold open_okb in Hok'; unfold open_entry;
             rewrite mo_rd_fl in Hok' |- *; rewrite Efs2 in Hok' |- *;
             destruct (open_target FS pOUT 0) as [[e' fs']|] eqn:E'; [| discriminate Hok'];
             destruct (HR eq_refl e' fs' E') as [i' ->]; exists i'; reflexivity).
  all: try assert (HA2 : open_okb s2 pOUT (gz_oflag GZ_APPEND ce ex nb) = true ->
                      exists j, open_entry (gs_fs s2) pOUT (gz_oflag GZ_APPEND ce ex nb) = FdFileA j (wz 0))
         by (intros Hok'; destruct (mo_ap_fl ce ex nb) as (Aw & Aa & Ax);
             destruct HW as [_ Ah];
             unfold open_hubb in Ah; change (gs_fs s0) with FS in Ah;
             rewrite (proj2 (Z.eqb_neq _ _) Aw) in Ah; cbn [orb] in Ah;
             unfold open_okb in Hok'; unfold open_entry; unfold open_target in Hok' |- *;
             rewrite Efs2 in Hok' |- *; rewrite (proj2 (Z.eqb_neq _ _) Aw) in Hok' |- *; rewrite Aa in Hok' |- *;
             destruct (open_exclb (gz_oflag GZ_APPEND ce ex nb));
             destruct (open_res FS pOUT (gz_oflag GZ_APPEND ce ex nb)) as [k [i'| |[|]|lb]|par nm|kn|pre| | |dp nm];
             cbn in Ah, Hok' |- *; try discriminate; eexists; reflexivity).
  all: assert (Ha2 : 3 <= bv_unsigned (alloc_fd (gs_fds s2)) <= 4096) by exact (alloc_fd_ge3 s2 (proj2 (proj2 Hw2))).
  all: eapply go_bind;
         [eapply mspec_pre;
            [apply (go_c_open (fst q :: fst p :: X) _ ce ex nb s2);
               [ first [left; reflexivity| right; left; reflexivity| right; right; reflexivity]
               | exact (proj1 (Hg2 _ HW))
               | exact (proj2 (Hg2 _ HW))
               | exact Ha2
               | exact Hfree2 ]
            | intros s mo [-> ->]; split; [reflexivity| exact Ho2]]|].
  all: intros rfd; apply mspec_pointwise; intros s3 mo3 (Ho3 & [(-> & Hok & Hlk & Es3) | ((e & ->) & ->)]);
         cbv beta iota zeta.
  2, 4, 6, 8, 10, 12: eapply mspec_pre; [exact HN2| intros s mo [-> ->]; split; [exact Ho3| split; assumption]].
  all: assert (Hr : fd_rangeb (bv_unsigned (alloc_fd (gs_fds s2))) = true)
         by (unfold fd_rangeb; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
  all: assert (Hw3 : gwf s3) by (rewrite Es3; apply gwf_open_all; exact Hw2).
  - (* READ: lseek(fd, 0, SEEK_CUR) for the start *)
    apply go_bind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (HR2 ce ex nb Hok) as (i & Hent).
    assert (Hg3 : gfd s3 (bv_unsigned (alloc_fd (gs_fds s2))) = Some (FdFile i (wz 0)))
      by (rewrite Es3, MgStdioR.open_ghost_fd; exact (f_equal Some Hent)).
    assert (Hsk : seek_ghost s3 (bv_unsigned (alloc_fd (gs_fds s2))) 0 SEEK_CUR <> SkNone)
      by (apply (seek_fresh_ok s3 _ _ i (wz 0) SEEK_CUR Hg3 eq_refl); left; reflexivity).
    eapply go_bind with (Q1 := fun g2 s mo => g_msg g2 = None /\ hb (Some g2) = [fst p; fst q]
                                 /\ g_fd g2 = bv_unsigned (alloc_fd (gs_fds s2)) /\ GR (fst q :: fst p :: X) s mo).
    { eapply go_bind.
      { eapply mspec_pre; [apply (go_c_lseek (fst q :: fst p :: X) s3 _ SEEK_CUR Hr Hsk Hw3)|].
        intros s mo [-> ->]. split; [reflexivity| exact Ho3]. }
      intros r. apply go_ret. intros s mo HGR.
      split; [reflexivity|]. split; [rewrite MHandle.hblk_eq; reflexivity|]. split; [reflexivity| exact HGR]. }
    intros g2. exact (go_tail X p q _ g2 Hr).
  - (* READ: lseek(fd, 0, SEEK_CUR) for the start *)
    apply go_bind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (HR2 ce ex nb Hok) as (i & Hent).
    assert (Hg3 : gfd s3 (bv_unsigned (alloc_fd (gs_fds s2))) = Some (FdFile i (wz 0)))
      by (rewrite Es3, MgStdioR.open_ghost_fd; exact (f_equal Some Hent)).
    assert (Hsk : seek_ghost s3 (bv_unsigned (alloc_fd (gs_fds s2))) 0 SEEK_CUR <> SkNone)
      by (apply (seek_fresh_ok s3 _ _ i (wz 0) SEEK_CUR Hg3 eq_refl); left; reflexivity).
    eapply go_bind with (Q1 := fun g2 s mo => g_msg g2 = None /\ hb (Some g2) = [fst p; fst q]
                                 /\ g_fd g2 = bv_unsigned (alloc_fd (gs_fds s2)) /\ GR (fst q :: fst p :: X) s mo).
    { eapply go_bind.
      { eapply mspec_pre; [apply (go_c_lseek (fst q :: fst p :: X) s3 _ SEEK_CUR Hr Hsk Hw3)|].
        intros s mo [-> ->]. split; [reflexivity| exact Ho3]. }
      intros r. apply go_ret. intros s mo HGR.
      split; [reflexivity|]. split; [rewrite MHandle.hblk_eq; reflexivity|]. split; [reflexivity| exact HGR]. }
    intros g2. exact (go_tail X p q _ g2 Hr).
  - (* WRITE *)
    apply go_bind_ret. cbv beta. cbn [g_mode]. zr. apply go_bind_ret. cbv beta.
    eapply mspec_pre; [exact (go_tail X p q _ _ Hr)|].
    intros s mo [-> ->]. split; [reflexivity|]. split; [rewrite MHandle.hblk_eq; reflexivity|].
    split; [reflexivity|]. split; [exact Ho3| exact Hw3].
  - (* WRITE *)
    apply go_bind_ret. cbv beta. cbn [g_mode]. zr. apply go_bind_ret. cbv beta.
    eapply mspec_pre; [exact (go_tail X p q _ _ Hr)|].
    intros s mo [-> ->]. split; [reflexivity|]. split; [rewrite MHandle.hblk_eq; reflexivity|].
    split; [reflexivity|]. split; [exact Ho3| exact Hw3].
  - (* APPEND: lseek(fd, 0, SEEK_END), then the handle writes *)
    destruct (HA2 Hok) as (j & Hent).
    assert (Hg3 : gfd s3 (bv_unsigned (alloc_fd (gs_fds s2))) = Some (FdFileA j (wz 0)))
      by (rewrite Es3, MgStdioR.open_ghost_fd; exact (f_equal Some Hent)).
    assert (Hsk : seek_ghost s3 (bv_unsigned (alloc_fd (gs_fds s2))) 0 SEEK_END <> SkNone)
      by (apply (seek_fresh_ok s3 _ _ j (wz 0) SEEK_END Hg3 eq_refl); right; reflexivity).
    eapply go_bind with (Q1 := fun g1 s mo => g_mode g1 = GZ_WRITE /\ g_msg g1 = None /\ hb (Some g1) = [fst p; fst q]
                                 /\ g_fd g1 = bv_unsigned (alloc_fd (gs_fds s2)) /\ GR (fst q :: fst p :: X) s mo).
    { eapply go_bind.
      { eapply mspec_pre; [apply (go_c_lseek (fst q :: fst p :: X) s3 _ SEEK_END Hr Hsk Hw3)|].
        intros s mo [-> ->]. split; [reflexivity| exact Ho3]. }
      intros r. apply go_ret. intros s mo HGR. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite MHandle.hblk_eq; reflexivity|]. split; [reflexivity| exact HGR]. }
    intros g1. apply mspec_pointwise. intros s4 mo4 (Hmd4 & Hm4 & Hb4 & Hf4 & HGR4).
    rewrite Hmd4. zr. apply go_bind_ret.
    eapply mspec_pre; [exact (go_tail X p q _ g1 Hr)|].
    intros s mo [-> ->]. split; [exact Hm4|]. split; [exact Hb4|]. split; [exact Hf4| exact HGR4].
  - (* APPEND: lseek(fd, 0, SEEK_END), then the handle writes *)
    destruct (HA2 Hok) as (j & Hent).
    assert (Hg3 : gfd s3 (bv_unsigned (alloc_fd (gs_fds s2))) = Some (FdFileA j (wz 0)))
      by (rewrite Es3, MgStdioR.open_ghost_fd; exact (f_equal Some Hent)).
    assert (Hsk : seek_ghost s3 (bv_unsigned (alloc_fd (gs_fds s2))) 0 SEEK_END <> SkNone)
      by (apply (seek_fresh_ok s3 _ _ j (wz 0) SEEK_END Hg3 eq_refl); right; reflexivity).
    eapply go_bind with (Q1 := fun g1 s mo => g_mode g1 = GZ_WRITE /\ g_msg g1 = None /\ hb (Some g1) = [fst p; fst q]
                                 /\ g_fd g1 = bv_unsigned (alloc_fd (gs_fds s2)) /\ GR (fst q :: fst p :: X) s mo).
    { eapply go_bind.
      { eapply mspec_pre; [apply (go_c_lseek (fst q :: fst p :: X) s3 _ SEEK_END Hr Hsk Hw3)|].
        intros s mo [-> ->]. split; [reflexivity| exact Ho3]. }
      intros r. apply go_ret. intros s mo HGR. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite MHandle.hblk_eq; reflexivity|]. split; [reflexivity| exact HGR]. }
    intros g1. apply mspec_pointwise. intros s4 mo4 (Hmd4 & Hm4 & Hb4 & Hf4 & HGR4).
    rewrite Hmd4. zr. apply go_bind_ret.
    eapply mspec_pre; [exact (go_tail X p q _ g1 Hr)|].
    intros s mo [-> ->]. split; [exact Hm4|]. split; [exact Hb4|]. split; [exact Hf4| exact HGR4].
Qed.

End WithCeiling.
