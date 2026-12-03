(* SPDX-License-Identifier: MIT *)
(** gzrewind, gzclose's dispatch

    MApiS's rows for the gz library calls the harness makes, at GzSt's [gzops], from [MHandle.h_own] (the read half is GzM/MRead, with gzbuffer, gzclearerr, gzoffset and gzdirect, and gzseek too; the write half is in GzMW; gztell, gzeof and gzerror are pure, so the harness takes
    no row for them):
    - [gzclose_m]: gzclose's dispatch, from its two arms ([gzclose_r_s], [gzclose_w_s]);
    - [gzrewind_m]: on a read handle, lseek(fd, start, SEEK_SET) and gz_reset ([ml_reset_ok]).
    - helpers for a call that changes only the position fields, a pending seek and its skip ([ml_rel],
      [ml_h_ok_xs], [ml_mk_post], [ml_step]).
    What the rows need of the write side's [obound] / [wcost] is MApiS's [ob_laws] ([OBL]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MOwn MHandle MDriver MFile MApi MApiS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The handle's fd under lseek                                               *)
(* ------------------------------------------------------------------------- *)

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma ml_seek_ghost : forall s fd e p cur data whence off,
  gfd s fd = Some e -> fe_file e = Some (p, cur) -> fs_lookup (gs_fs s) p = Some data ->
  seek_ghost s fd off whence =
    match lseek_base (wz whence) cur (len_word data) with
    | Some base => match lseek_dest base (wz off) with None => SkErr EINVAL | Some r => SkTo r (fe_at e r) end
    | None => SkNone
    end.
Proof. intros s fd e p cur data whence off H1 H2 H3. unfold seek_ghost. rewrite H1, H2, H3. reflexivity. Qed.

(** The state after the fd moved within its file. *)
Definition ml_moved (s : GSt) (fd : Z) (e' : FdEntry) : GSt := set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s.

Lemma ml_gfd_moved : forall s fd e', gfd (ml_moved s fd e') fd = Some e'.
Proof.
  intros s fd e'. unfold gfd, ml_moved. cbn [gs_fds set_ghost]. rewrite GzGhost.fd_lookup_insert, GzGhost.bv_eqb_refl64.
  reflexivity.
Qed.

Lemma ml_only_moved : forall s fd e' p, only_fd (gs_fds (ml_moved s fd e')) fd p = only_fd (gs_fds s) fd p.
Proof. intros s fd e' p. unfold only_fd, ml_moved. cbn [gs_fds set_ghost]. rewrite GzGhost.remove_insert_same. reflexivity. Qed.

(** Moving the fd to the entry it has keeps a write fd's room, its file's length and a read fd's empty file. *)
Lemma ml_moved_same : forall s fd e, gfd s fd = Some e ->
  wr_roomb (ml_moved s fd e) fd 0 = wr_roomb s fd 0 /\ flen (ml_moved s fd e) fd = flen s fd
  /\ rd_emptyb (ml_moved s fd e) fd = rd_emptyb s fd.
Proof.
  intros s fd e He. unfold wr_roomb, flen, rd_emptyb. rewrite ml_gfd_moved, He.
  change (gs_fs (ml_moved s fd e)) with (gs_fs s).
  assert (Ho : forall p, only_fd (gs_fds (ml_moved s fd e)) fd p = only_fd (gs_fds s) fd p)
    by (intros p; apply ml_only_moved).
  destruct e; cbn beta iota; rewrite ?Ho; repeat split; reflexivity.
Qed.

(** The handle's fd: its entry, its offset and its file's contents, from [h_file]'s facts. *)
Lemma ml_fd_file : forall s fd p, fd_on s fd p ->
  (wr_roomb s fd 0 = true \/ rd_emptyb s fd = true) ->
  exists e cur data, gfd s fd = Some e /\ fe_file e = Some (p, cur) /\ fs_lookup (gs_fs s) p = Some data.
Proof.
  intros s fd p (e & He & Hp) Hw. unfold wr_roomb, rd_emptyb in Hw. rewrite He in Hw.
  exists e.
  destruct e as [ch|q o|q o|q o|q o| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; cbn [fe_file option_map fst] in Hp |- *;
    try discriminate Hp; injection Hp as ->; exists o;
    destruct (fs_lookup (gs_fs s) p) as [data|] eqn:Hd; try (exists data; auto; fail);
    exfalso; cbv beta iota in Hw; rewrite ?Hd in Hw; destruct Hw as [Hw|Hw]; discriminate Hw.
Qed.

(** Moving a read fd keeps its file empty. *)
Lemma ml_rd_moved_at : forall s fd e r, gfd s fd = Some e -> rd_emptyb (ml_moved s fd (fe_at e r)) fd = rd_emptyb s fd.
Proof.
  intros s fd e r He. unfold rd_emptyb. rewrite ml_gfd_moved, He.
  change (gs_fs (ml_moved s fd (fe_at e r))) with (gs_fs s). destruct e; reflexivity.
Qed.

(** [h_ok] where only the handle's fd moved within its file. *)
Lemma ml_h_ok_ghost : forall {DS IS} {ISI__ : ISInv IS} (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z)
  s0 s g C,
  h_ok dsinv obound s0 (Some g) C ->
  (g_mode g = GZ_WRITE -> wr_roomb s (g_fd g) 0 = true /\ flen s (g_fd g) = flen s0 (g_fd g)) ->
  (g_mode g = GZ_READ -> rd_emptyb s (g_fd g) = true /\ rd_offb s (g_fd g) = true) ->
  h_ok dsinv obound s (Some g) C.
Proof.
  intros DS IS ISI__ dsinv obound s0 s g C (HA & HM & HG) HW HR. split; [exact HA|]. split; [exact HM|].
  intros g' E. injection E as <-. destruct (HG g eq_refl) as (H1 & H2 & F1 & F2 & F3).
  split; [exact H1|]. split; [exact H2|]. split; [exact F1|]. split.
  - intros Hw. destruct (F2 Hw) as (W1 & W2 & W3). destruct (HW Hw) as [R1 R2]. split; [exact R1|]. rewrite R2. auto.
  - intros Hr. destruct (HR Hr) as [R1 R2]. destruct (F3 Hr) as (_ & _ & R3).
    split; [exact R1|]. split; [exact R2| exact R3].
Qed.

(** lseek(fd, z, SEEK_SET)'s destination, for [0 <= z < 2^63], is [z]. *)
Lemma ml_dest_set : forall z r, 0 <= z < 2 ^ 63 -> lseek_dest (wz 0) (wz z) = Some r -> bv_unsigned r = z.
Proof.
  intros z r Hz Ed. unfold lseek_dest in Ed. cbv zeta in Ed.
  rewrite (unsigned_lit 0) in Ed by lia.
  assert (Es : bv_signed (wz z) = z).
  { rewrite Z_to_bv_signed. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). lia. }
  rewrite Es in Ed.
  destruct ((0 <=? 0 + z) && (0 + z <? 2 ^ 63)); [| discriminate Ed]. injection Ed as <-.
  rewrite unsigned_lit by lia. lia.
Qed.

End WithCeiling.

(* ------------------------------------------------------------------------- *)
(* The rows                                                                  *)
(* ------------------------------------------------------------------------- *)

Section Lib.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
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
Variable gfuel : nat.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).
Local Notation h_ok := (h_ok dsinv obound).
Local Notation hblk := (hblk dblocks iblocks).

Hypothesis OBL : ob_laws obound wcost.
Local Notation WCN := (wc_nn obound wcost OBL).

Lemma ml_gbind : forall {A B} (m : Monad.M GSt A) (f : A -> Monad.M GSt B) (P : @assn GSt) Q1 Q,
  mspec P m Q1 -> (forall a, mspec (Q1 a) (f a) Q) -> mspec P (gbind gops m f) Q.
Proof.
  intros A B m f P Q1 Q H1 H2. change (gbind gops m f) with (mbind m f). eapply mspec_bind; [exact H1| exact H2].
Qed.

Lemma ml_gret : forall {A} (a : A) (P : @assn GSt) (Q : A -> @assn GSt),
  (forall s mo, P s mo -> Q a s mo) -> mspec P (gret gops a) Q.
Proof. intros A a P Q H. change (gret gops a) with (@mret GSt A a). apply mspec_ret. exact H. Qed.

(** A call that leaves the handle and the state as they were meets its row's post. *)
Lemma ml_post_same : forall Y C (f : option G) p s0 mo k, 0 <= k -> h_own Y C f s0 mo ->
  h_own Y C f s0 mo /\ gz_step f f k /\ w_grow obound wcost s0 s0 f f k
  /\ (forall g, f = Some g -> gmove (g_fd g) p s0 s0) /\ (f = None -> f = None /\ gs_fds s0 = gs_fds s0 /\ gs_fs s0 = gs_fs s0).
Proof.
  intros Y C f p s0 mo k Hk H. split; [exact H|]. split; [apply gz_step_same; exact Hk|].
  split; [intros g g' E1 E2 _; rewrite E1 in E2; injection E2 as <-; pose proof (WCN k Hk); lia|].
  split; [intros g _; apply gmove_refl| intros E; split; [exact E| split; reflexivity]].
Qed.

(** The handle's mode is one of the two ([mode_ok]), so [not_rw] is false. *)
Lemma ml_rw : forall Y C (g : G) s mo, h_own Y C (Some g) s mo -> not_rw g = false.
Proof.
  intros Y C g s mo [_ (_ & HM & _)]. unfold not_rw.
  destruct (HM g eq_refl) as [E|E]; rewrite E; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzclose                                                                   *)
(* ------------------------------------------------------------------------- *)

Lemma gzclose_m :
  gzclose_r_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
    i_inflate i_reset i_end ->
  gzclose_w_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
    i_inflate i_reset i_end gfuel ->
  gzclose_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
    i_inflate i_reset i_end gfuel.
Proof.
  intros HR HW Y C f p s0 Hroom Hon Hcap. destruct f as [g|].
  - unfold gzclose. cbv beta iota.
    assert (Hpost : forall (r : option G * Z) s mo,
              own_g Y s mo /\ gs_fds s = fd_remove (gs_fds s0) (wz (g_fd g))
              /\ (gs_fs s = gs_fs s0 \/ exists d, gs_fs s = fs_set (gs_fs s0) p d) ->
              own_g Y s mo
              /\ (forall g0, Some g = Some g0 ->
                    gs_fds s = fd_remove (gs_fds s0) (wz (g_fd g0))
                    /\ (gs_fs s = gs_fs s0 \/ exists d, gs_fs s = fs_set (gs_fs s0) p d))
              /\ (Some g = None -> gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0)).
    { intros r s mo (H1 & H2 & H3). split; [exact H1|]. split; [|intros E; discriminate E].
      intros g0 E. injection E as <-. split; assumption. }
    destruct (Z.eqb_spec (g_mode g) GZ_READ) as [Em|Em].
    + eapply mspec_post; [apply (HR Y C g p s0 Em (Hon g eq_refl) Hcap)|]. exact Hpost.
    + apply mspec_pointwise. intros s1 mo1 [-> Ho].
      assert (Ew : g_mode g = GZ_WRITE).
      { destruct Ho as [_ (_ & HM & _)]. destruct (HM g eq_refl) as [E|E]; [contradiction| exact E]. }
      eapply mspec_conseq;
        [apply (HW Y C g p s0 Ew Hroom (Hon g eq_refl) Hcap)| intros s mo [-> ->]; split; [reflexivity| exact Ho]|].
      exact Hpost.
  - unfold gzclose. cbv beta iota. apply ml_gret. intros s mo [-> H]. apply h_own_None in H.
    split; [exact H|]. split; [intros g E; discriminate E| intros _; split; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* gzrewind                                                                  *)
(* ------------------------------------------------------------------------- *)

(** lseek(fd, start, SEEK_SET) on a read handle's fd (gzrewind's): the fd moved within its file (still empty, its
    offset [start] below 2^62), or an errno. *)
Lemma ml_lseek_rd : forall Y C (g : G) p s0 off whence, g_mode g = GZ_READ -> fd_on s0 (g_fd g) p ->
  whence = SEEK_SET -> off = g_start g ->
  mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (c_lseek gops (g_fd g) off whence)
        (fun r s mo => h_own Y C (Some g) s mo /\ gmove (g_fd g) p s0 s).
Proof.
  intros Y C g p s0 off whence Hm Hon Hw Hoff. subst whence off. unfold c_lseek.
  apply mspec_pointwise. intros s1 mo1 [-> [Ho Hk]].
  destruct (h_ok_Some _ _ _ _ _ Hk) as (_ & _ & _ & _ & Hgz & _ & Hfd & _ & HfR).
  destruct (HfR Hm) as (Hre & _ & Hst).
  assert (Hst0 : 0 <= g_start g < 2 ^ 63).
  { unfold gz_ok in Hgz. destruct Hgz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & O10 & _). exact O10. }
  destruct (ml_fd_file s0 (g_fd g) p Hon (or_intror Hre)) as (e & cur & data & He & Hf & Hd).
  pose proof (ml_seek_ghost s0 (g_fd g) e p cur data SEEK_SET (g_start g) He Hf Hd) as Esk.
  assert (Hb : lseek_base (wz SEEK_SET) cur (len_word data) = Some (wz 0)) by reflexivity.
  rewrite Hb in Esk. cbv beta iota in Esk.
  assert (Hnw : is_wfd s0 (g_fd g) = false).
  { unfold is_wfd. unfold rd_emptyb in Hre. rewrite He in Hre |- *. destruct e; try reflexivity; discriminate Hre. }
  assert (Hok : lseek_okb s0 (g_fd g) (g_start g) SEEK_SET = true).
  { unfold lseek_okb. rewrite Hfd, Esk, Hnw. cbn [andb]. destruct (lseek_dest (wz 0) (wz (g_start g))); reflexivity. }
  eapply ml_gbind.
  { eapply mspec_pre; [apply (g_sys_lseek_spec (hblk (Some g) ++ Y) (g_fd g) (g_start g) SEEK_SET s0)|].
    intros s mo [-> ->]. split; [reflexivity| split; [exact Ho| exact Hok]]. }
  intros v. apply mspec_pointwise. intros s mo (Ho' & Hres). apply ml_gret. intros s' mo' [-> ->].
  unfold lseek_res_g in Hres. rewrite Esk in Hres.
  destruct (lseek_dest (wz 0) (wz (g_start g))) as [r|] eqn:Hr; cbv beta iota in Hres.
  - destruct Hres as [_ ->]. fold (ml_moved s0 (g_fd g) (fe_at e r)) in Ho' |- *.
    split; [split; [exact Ho'|]|].
    + apply (ml_h_ok_ghost dsinv obound s0 _ g C Hk).
      * intros Ew. rewrite Hm in Ew. discriminate Ew.
      * intros _. rewrite (ml_rd_moved_at s0 (g_fd g) e r He). split; [exact Hre|].
        pose proof (ml_dest_set (g_start g) r Hst0 Hr) as Er.
        unfold rd_offb. rewrite ml_gfd_moved. destruct e; cbn [fe_at]; try reflexivity.
        apply Z.ltb_lt. rewrite Er. exact Hst.
    + split; [|left; reflexivity]. left. exists (fe_at e r). split; [|reflexivity].
      destruct e; cbn [fe_file] in Hf; try discriminate Hf; injection Hf as <- <-; reflexivity.
  - destruct Hres as [_ ->]. split; [split; [exact Ho'| exact Hk]| apply gmove_refl].
Qed.

(** The record's projections over its setters. *)
Local Ltac gzsimp :=
  cbn [g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_start g_eof g_past
       g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos s_src s_ain s_nout s_aout s_z
       g_junk g_again
       set_x set_mode set_fd set_size set_want set_in set_out set_direct set_how set_start set_eof set_past
       set_level set_strategy set_reset set_skip set_seek set_err set_msg set_strm set_have set_xnext set_pos set_src
       set_ain set_nout set_aout set_z set_inb set_outb set_junk set_again set_skip14] in *.

(** gz_reset's result on a read handle keeps [h_ok].  zlib 1.4 (gzlib.c 1.4 l.69-84): past cleared, junk = -1,
    again = 0, skip = 0 (the ghost seek follows), as [MApi.gz_reset_m] states it. *)
Lemma ml_reset_ok : forall s (g g4 : G) C, h_ok s (Some g) C -> g_mode g = GZ_READ ->
  err_result (set_skip14 0 (set_again 0 (set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g)))))))
    Z_OK g4 ->
  msg_ok g4 -> h_ok s (Some (set_ain 0 (set_pos 0 g4))) C.
Proof.
  intros s g g4 C Hk Hm (h & e & m & -> & He & Hh) Hmo.
  destruct (h_ok_Some _ _ _ _ _ Hk) as (Hsrc & Hwr & Her & _ & Hok & Hz & Hfd & HfW & HfR).
  destruct (Her Hm) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14).
  unfold msg_ok in Hmo. gzsimp.
  assert (Eh : h = 0) by (destruct Hh as [-> | ->]; reflexivity). subst h.
  apply h_ok_intro; unfold src_ok, wr_api, er_api, gz_ok, z_ok, h_file, comp_live, out_live, in_off, msg_ok in *; gzsimp.
  - intros H. exfalso. apply H. reflexivity.
  - rewrite Hm. intros E. discriminate E.
  - intros _.
    split; [left; reflexivity|]. split; [exact R2|]. split; [reflexivity|]. split; [left; reflexivity|].
    split; [intros H; exfalso; apply H; reflexivity|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|].
    split; [destruct He as [-> | ->]; [left; reflexivity| right; left; reflexivity]|].
    split; [exact R10|]. split; [exact R11|]. split; [exact Hmo|]. split; [exact R13|].
    split; [left; reflexivity|].
    split; [destruct He as [-> | ->]; unfold Z_OK, Z_MEM_ERROR, Z_BUF_ERROR; intros E; lia|].
    (* gz_reset sets again 0 *)
    reflexivity.
  - left. exact Hm.
  - destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 &
                     O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
    (* 1.4: the ghost seek is set_skip14's (if 0 =? 0 then 0 else 1) *)
    destruct He as [-> | ->]; repeat split; try assumption; unfold in_int, POS_MAX, LOOK, Z_OK, Z_MEM_ERROR in *;
      cbn [Z.eqb] in *; lia.
  - destruct Hz as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6).
    split; [intros (_ & Hw & _); rewrite Hm in Hw; discriminate Hw|]. split; [exact Z2|]. split; [exact Z3|].
    split; [exact Z4|]. split; [intros _; lia| exact Z6].
  - split; [exact Hfd|]. split; [intros Hw; rewrite Hm in Hw; discriminate Hw| intros _; exact (HfR Hm)].
Qed.

Lemma gzrewind_m :
  gzrewind_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
    i_inflate i_reset i_end.
Proof.
  intros Y C f p s0 Hroom Hlow Hon Hcap. destruct f as [g|].
  2:{ unfold gzrewind. cbv beta iota. apply ml_gret. intros s mo [-> H].
      exact (ml_post_same Y C None p s0 mo 0 ltac:(lia) H). }
  unfold gzrewind. cbv beta iota.
  eapply ml_gbind with (Q1 := fun (x : G * Z) s mo => h_own Y C (Some (fst x)) s mo /\ gz_step (Some g) (Some (fst x)) 0
                                /\ w_grow obound wcost s0 s (Some g) (Some (fst x)) 0 /\ gmove (g_fd g) p s0 s).
  2:{ intros [g' r]. cbv beta iota. apply ml_gret. intros s mo (H1 & H2 & H3 & H4). cbn [fst] in *.
      split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
      split; [intros g0 E; injection E as <-; exact H4| intros E; discriminate E]. }
  unfold gzrewind_st. apply mspec_pointwise. intros s1 mo1 [-> Ho].
  destruct (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Hc.
  - apply ml_gret. intros s mo [-> ->]. cbn [fst].
    destruct (ml_post_same Y C (Some g) p s0 mo1 0 ltac:(lia) Ho) as (H1 & H2 & H3 & H4 & _).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact (H4 g eq_refl)].
  - assert (Hm : g_mode g = GZ_READ)
      by (apply orb_false_iff in Hc as [Hc _]; apply negb_false_iff, Z.eqb_eq in Hc; exact Hc).
    eapply ml_gbind;
      [eapply mspec_pre; [apply (ml_lseek_rd Y C g p s0 (g_start g) SEEK_SET Hm (Hon g eq_refl) eq_refl eq_refl)|
                          intros s mo [-> ->]; split; [reflexivity| exact Ho]]|].
    intros r. apply mspec_pointwise. intros s2 mo2 (Ho2 & Hmv).
    assert (Hwg : forall s g', w_grow obound wcost s0 s (Some g) (Some g') 0).
    { intros s g' g0 g1 E1 _ Hw. injection E1 as <-. rewrite Hm in Hw. discriminate Hw. }
    destruct r as [o|e]; cbv beta iota.
    + destruct Ho2 as [Hown2 Hk2].
      destruct (h_ok_Some _ _ _ _ _ Hk2) as (_ & _ & Her & _).
      destruct (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmo & _).
      eapply ml_gbind.
      { eapply mspec_pre; [apply (gz_reset_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                    i_init2 i_inflate i_reset i_end Y g (gs_fds s2) (gs_fs s2) Hmo)|].
        intros s mo [-> ->]. split; [exact Hown2| split; reflexivity]. }
      intros g'. apply mspec_pointwise. intros s3 mo3 ((Hown3 & Ef3 & Efs3) & g4 & Her4 & Hmo4 & Hmsg4 & ->).
      rewrite Hm, Z.eqb_refl in Her4. cbv beta iota in Her4.
      apply ml_gret. intros s mo [-> ->]. cbn [fst].
      split; [split; [exact Hown3| exact (h_ok_ghost dsinv obound s2 s3 _ C Ef3 Efs3 (ml_reset_ok s2 g g4 C Hk2 Hm Her4 Hmo4))]|].
      split.
      * split; [intros E; discriminate E|]. intros g0 g1 E1 E2. injection E1 as <-. injection E2 as <-.
        destruct Her4 as (h & e & m & -> & _ & _). unfold gz_used. gzsimp.
        split; [reflexivity|]. split; [reflexivity|]. rewrite Z.eqb_refl. cbn beta iota. split; [| lia].
        pose proof (Z.le_max_l 0 (x_pos (g_x g) + (if g_seek g =? 0 then 0 else g_skip g))). lia.
      * split; [apply Hwg|]. unfold gmove in *. rewrite Ef3, Efs3. exact Hmv.
    + apply ml_gret. intros s mo [-> ->]. cbn [fst].
      split; [exact Ho2|]. split; [apply gz_step_same; lia|]. split; [apply Hwg| exact Hmv].
Qed.

(* ------------------------------------------------------------------------- *)
(* gzseek                                                                    *)
(* ------------------------------------------------------------------------- *)

(** gzrewind_st on a read handle: the handle as it was (-1), or rewound by gz_reset (0). *)
Lemma ml_rewind_st : forall Y C (g : G) p s0, g_mode g = GZ_READ -> fd_on s0 (g_fd g) p ->
  mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (gzrewind_st gops g)
        (fun x s mo => h_own Y C (Some (fst x)) s mo /\ gmove (g_fd g) p s0 s
           /\ ((snd x = -1 /\ fst x = g)
               \/ (snd x = 0 /\ exists g5, fst x = set_ain 0 (set_pos 0 g5)
                     (* 1.4: gz_reset as [MApi.gz_reset_m] states it *)
                     /\ err_result (set_skip14 0 (set_again 0 (set_junk (-1)
                                      (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g))))))) Z_OK g5))).
Proof.
  intros Y C g p s0 Hm Hon. unfold gzrewind_st. apply mspec_pointwise. intros s1 mo1 [-> Ho].
  destruct (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Hc.
  - apply ml_gret. intros s mo [-> ->]. cbn [fst snd]. split; [exact Ho|]. split; [apply gmove_refl| left; split; reflexivity].
  - eapply ml_gbind;
      [eapply mspec_pre; [apply (ml_lseek_rd Y C g p s0 (g_start g) SEEK_SET Hm Hon eq_refl eq_refl)|
                          intros s mo [-> ->]; split; [reflexivity| exact Ho]]|].
    intros r. apply mspec_pointwise. intros s2 mo2 (Ho2 & Hmv).
    destruct r as [o|e]; cbv beta iota.
    + destruct Ho2 as [Hown2 Hk2].
      destruct (h_ok_Some _ _ _ _ _ Hk2) as (_ & _ & Her & _).
      destruct (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmo & _).
      eapply ml_gbind.
      { eapply mspec_pre; [apply (gz_reset_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                    i_init2 i_inflate i_reset i_end Y g (gs_fds s2) (gs_fs s2) Hmo)|].
        intros s mo [-> ->]. split; [exact Hown2| split; reflexivity]. }
      intros g'. apply mspec_pointwise. intros s3 mo3 ((Hown3 & Ef3 & Efs3) & g4 & Her4 & Hmo4 & Hmsg4 & ->).
      rewrite Hm, Z.eqb_refl in Her4. cbv beta iota in Her4.
      apply ml_gret. intros s mo [-> ->]. cbn [fst snd].
      split; [split; [exact Hown3| exact (h_ok_ghost dsinv obound s2 s3 _ C Ef3 Efs3 (ml_reset_ok s2 g g4 C Hk2 Hm Her4 Hmo4))]|].
      split; [unfold gmove in *; rewrite Ef3, Efs3; exact Hmv|].
      right. split; [reflexivity|]. exists g4. split; [reflexivity| exact Her4].
    + apply ml_gret. intros s mo [-> ->]. cbn [fst snd]. split; [exact Ho2|]. split; [exact Hmv| left; split; reflexivity].
Qed.

(** Every field but the position fields, a pending seek and its skip. *)
Definition ml_rel (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ g_size g' = g_size g /\ g_want g' = g_want g /\ g_in g' = g_in g /\ g_out g' = g_out g
  /\ g_direct g' = g_direct g /\ g_how g' = g_how g /\ g_start g' = g_start g /\ g_eof g' = g_eof g
  /\ g_past g' = g_past g /\ g_level g' = g_level g /\ g_strategy g' = g_strategy g /\ g_reset g' = g_reset g
  /\ g_err g' = g_err g /\ g_msg g' = g_msg g /\ g_strm g' = g_strm g.

Lemma ml_rel_blk : forall g g', ml_rel g g' -> hblk (Some g') = hblk (Some g).
Proof.
  intros g g' (E1 & _ & _ & E4 & E5 & _ & E7 & E8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & E18 & E19).
  rewrite !hblk_eq. rewrite E1, E4, E5, E7, E8, E18, E19. reflexivity.
Qed.

(** [h_ok] after the position fields, a pending seek or its skip changed. *)
Lemma ml_h_ok_xs : forall s (g g' : G) C, h_ok s (Some g) C -> ml_rel g g' ->
  0 <= x_have (g_x g') < 2 ^ 31 -> 0 <= x_next (g_x g') <= 2 * g_size g -> - POS_MAX <= x_pos (g_x g') <= POS_MAX ->
  g_seek g' = (if g_skip g' =? 0 then 0 else 1) -> 0 <= g_skip g' < 2 ^ 63 ->
  (g_mode g = GZ_READ -> x_have (g_x g') <> 0 -> x_next (g_x g') + x_have (g_x g') = 2 * g_size g) ->
  (g_mode g = GZ_WRITE -> x_next (g_x g') = x_next (g_x g) /\ 0 <= x_pos (g_x g') /\ flen s (g_fd g) + obound g' <= C) ->
  g_junk g' = g_junk g ->
  g_again g' = g_again g -> (* er_api's slot 16 and gz_ok's 26th conjunct read again; ml_rel does not
                               relate it *)
  h_ok s (Some g') C.
Proof.
  intros s g g' C Hk R Hh Hn Hp Hse Hsk HRd HWr Hj Hagw.
  destruct (h_ok_Some _ _ _ _ _ Hk) as (Hsrc & Hwr & Her & Hm & Hok & Hz & Hfd & HfW & HfR).
  destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19).
  apply h_ok_intro.
  - unfold src_ok in *. rewrite E19. exact Hsrc.
  - unfold wr_api, fresh_ok, msg_ok, out_ok, comp_live, in_off in *. rewrite E2. intros Hw.
    destruct (Hwr Hw) as (W1 & W2 & W3 & W4 & W5 & W6).
    rewrite ?E5, ?E6, ?E19, ?E9, ?E8, ?E17, ?E18. split; [exact W1|]. split; [exact W2|]. split; [exact W3|].
    split; [exact W4|]. split; [rewrite (proj1 (HWr Hw)); exact W5| exact W6].
  - unfold er_api, msg_ok in *. rewrite E2. intros Hr.
    destruct (Her Hr) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14).
    rewrite ?E10, ?E9, ?E19, ?E12, ?E5, ?E6, ?E3, ?E17, ?E18, ?E8, ?Hj, ?Hagw.
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exact (HRd Hr)|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9|].
    split; [exact R10|]. split; [exact R11|]. split; [exact R12|]. split; [exact R13| exact R14].
  - rewrite E2. exact Hm.
  - unfold gz_ok, out_live in *.
    destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 &
                     O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
    rewrite ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10, ?E11, ?E12, ?E13, ?E14, ?E15, ?E16, ?E17, ?E19, ?Hagw.
    unfold in_int, POS_MAX in *. repeat split; try assumption; lia.
  - unfold z_ok, comp_live, in_off in *. destruct Hz as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6).
    rewrite ?E5, ?E2, ?E9, ?E16, ?E19, ?E6.
    split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
    split; [intros Hw; exact (proj1 (proj2 (HWr Hw)))| exact Z6].
  - unfold h_file. rewrite E3, E2, E11. split; [exact Hfd|]. split.
    + intros Hw. destruct (HfW Hw) as (W1 & W2 & W3). split; [exact W1|]. split; [exact (proj2 (proj2 (HWr Hw)))| exact W3].
    + intros Hr. exact (HfR Hr).
Qed.

Lemma ml_mk_post : forall Y C (g g' : G) p s0 s mo k (r : Z),
  h_own Y C (Some g') s mo -> gz_step (Some g) (Some g') k -> w_grow obound wcost s0 s (Some g) (Some g') k ->
  gmove (g_fd g) p s0 s ->
  h_own Y C (hd1 (Some g) (Some g', r)) s mo /\ gz_step (Some g) (hd1 (Some g) (Some g', r)) k
  /\ w_grow obound wcost s0 s (Some g) (hd1 (Some g) (Some g', r)) k
  /\ (forall g0, Some g = Some g0 -> gmove (g_fd g0) p s0 s)
  /\ (Some g = None -> hd1 (Some g) (Some g', r) = None /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
Proof.
  intros Y C g g' p s0 s mo k r H1 H2 H3 H4. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [intros g0 E; injection E as <-; exact H4| intros E; discriminate E].
Qed.

Lemma ml_step : forall (g g' : G) k, g_mode g' = g_mode g -> g_fd g' = g_fd g ->
  gz_used g' <= Z.max 0 (gz_used g) + k -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g') -> gz_step (Some g) (Some g') k.
Proof.
  intros g g' k E1 E2 E3 E4. split; [intros E; discriminate E|]. intros g0 g1 F1 F2.
  injection F1 as <-. injection F2 as <-. auto.
Qed.

Lemma ml_wg_rd : forall (g g' : G) s0 s k, g_mode g = GZ_READ -> w_grow obound wcost s0 s (Some g) (Some g') k.
Proof. intros g g' s0 s k Hm g0 g1 E1 _ Hw. injection E1 as <-. rewrite Hm in Hw. discriminate Hw. Qed.

Lemma ml_gbind_ret : forall {A B} (a : A) (f : A -> Monad.M GSt B) (P : @assn GSt) Q,
  mspec P (f a) Q -> mspec P (gbind gops (gret gops a) f) Q.
Proof.
  intros A B a f P Q H. apply (ml_gbind (gret gops a) f P (fun x s mo => x = a /\ P s mo) Q).
  - apply ml_gret. intros s mo HP. split; [reflexivity| exact HP].
  - intros x. apply mspec_pointwise. intros s mo [-> HP]. eapply mspec_pre; [exact H|]. intros s' mo' [-> ->]. exact HP.
Qed.

End Lib.
