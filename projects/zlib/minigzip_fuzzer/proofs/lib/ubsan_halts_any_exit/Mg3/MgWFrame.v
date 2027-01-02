(** * Mg3.MgWFrame — what gzwrite and gzclose keep, whatever the handle (       , minigzip S3, 2026-11-03)

    A walk of every function gzwrite and gzclose_w run, generic in a state invariant [I]: if [I] survives a step
    that leaves the ghost alone ([gq]) and a write lps answers ([write_resW]), gzwrite keeps it ([gzwrite_is]); if it
    also survives a close, so does gzclose_w ([gzclose_w_is]).  malloc / free / fresh and deflate's init and end
    leave the ghost alone, so these are the only steps that touch it.  Two instances:
    - [fk s0 s]: every fd live at [s] was live at [s0], on the same file (nothing opens or re-points a fd):
      [gzwrite_fk], [gzclose_wr_fk];
    - S3's own (Mg3.MgS3C): IN_NAME's read fd and file stay as they are while the compress loop writes OUT_NAME.
    S3 needs them to carry "no live fd names IN_NAME / OUT_NAME" (lps's open and unlink guards) and the read FILE
    on IN_NAME across gz_compress. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzWrite GzModelE GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWInit MgWClose.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Gen.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).

Variable I : GSt -> Prop.
Hypothesis Igq : forall s s', gq s s' -> I s -> I s'.
Hypothesis Iwr : forall s fd bs r s', write_resW s fd bs = Some (r, s') -> I s -> I s'.
Hypothesis Icl : forall k s, I s -> I (close_ghost k s).

Definition IS {A} (m : M GSt A) : Prop := SALL I m (fun _ => I).

Lemma IS_ret : forall {A} (a : A), IS (mret a).
Proof. intros A a. apply SALL_ret. intros s Hs. exact Hs. Qed.

Lemma IS_unr : forall {A}, IS (munr (A:=A)).
Proof. intros A. apply SALL_unr. Qed.

Lemma IS_bind : forall {A B} (m : M GSt A) (k : A -> M GSt B), IS m -> (forall a, IS (k a)) -> IS (mbind m k).
Proof. intros A B m k Hm Hk. eapply SALL_bind; [exact Hm|]. intros a. exact (Hk a). Qed.

Lemma IS_sys : forall {A} (nd : node) (dec : resp -> option A), IS (msys nd dec).
Proof. intros A nd dec. apply SALL_sys. intros s rsp a Hs _. exact Hs. Qed.

Lemma IS_gq : forall {A} (m : M GSt A), (forall s1, SALL (gq s1) m (fun _ => gq s1)) -> IS m.
Proof.
  intros A m H s Hs. eapply all_ret_mono; [| exact (H s s (gq_refl s))].
  intros [|[a s']]; cbn; [intros; exact Logic.I| intros Hq; exact (Igq _ _ Hq Hs)].
Qed.

Lemma writeW_is : forall fd bs, IS (g_sys_writeW fd bs).
Proof.
  intros fd bs. unfold g_sys_writeW. apply SALL_get. intros s1.
  apply (SALL_pre (fun s => s = s1 /\ I s1)); [intros s [Hs ->]; split; [reflexivity| exact Hs]|].
  apply SALL_hypC. intros H1.
  destruct (fd_rangeb fd && (1 <=? zlen bs)); [| apply SALL_unr].
  (* zlib 1.4 line (NWriteR, s2 2026-11-12): a refused write is one node and leaves the state as it is *)
  destruct (wref_ghostW s1 fd (zlen bs)) as [e|].
  { apply SALL_sys. intros s rsp a -> _. exact H1. }
  destruct (write_resW s1 fd (bytes_of bs)) as [[r s']|] eqn:EW; [| apply SALL_unr].
  apply (SALL_bind _ _ _ (fun _ s => s = s1)); [apply SALL_sys; intros s rsp a Hs _; exact Hs|].
  intros v. apply (SALL_bind _ _ _ (fun _ s => s = s')); [apply SALL_put; intros; reflexivity|].
  intros []. apply SALL_ret. intros s ->. exact (Iwr _ _ _ _ _ EW H1).
Qed.

Lemma close_is : forall fd, IS (g_sys_close fd).
Proof.
  intros fd. unfold g_sys_close. cbv zeta. destruct ((fd =? -1) || fd_rangeb fd); [| apply IS_unr].
  apply IS_bind; [apply IS_sys|]. intros v. destruct (v =? 0); [| apply IS_ret].
  apply IS_bind; [| intros _; apply IS_ret]. apply SALL_upd. intros s Hs. apply Icl. exact Hs.
Qed.

Lemma malloc_is : forall n, IS (g_malloc n).
Proof. intros n. apply IS_gq. intros s1. apply g_malloc_gq. Qed.

Lemma free_is : forall o, IS (g_free o).
Proof. intros o. apply IS_gq. intros s1. apply g_free_gq. Qed.

Lemma fresh_is : forall p n, IS (g_fresh p n).
Proof. intros p n. apply IS_gq. intros s1. apply g_fresh_gq'. Qed.

Lemma dinit2_is : forall l st, IS (gr_d_init2 l st).
Proof.
  intros l st. apply IS_gq. intros s1. unfold gr_d_init2.
  eapply SALL_mono; [apply gd_init2_gq|]. intros r s [H _]. exact H.
Qed.

Lemma dend_is : forall d, IS (gr_d_end d).
Proof. intros d. apply IS_gq. intros s1. unfold gr_d_end. apply gd_end_gq. Qed.

Lemma c_write_is : forall fd bs, IS (c_write gops fd bs).
Proof.
  intros fd bs. unfold c_write. cbn [gsys_write gbind gret gr_opsMg gzopsMg].
  apply IS_bind; [apply writeW_is| intros r; apply IS_ret].
Qed.

Lemma c_close_is : forall fd, IS (c_close gops fd).
Proof.
  intros fd. unfold c_close. cbn [gsys_close gbind gret gr_opsMg gzopsMg].
  apply IS_bind; [apply close_is| intros r; apply IS_ret].
Qed.

Create HintDb wis discriminated.

Local Ltac is_step :=
  match goal with
  | |- IS (mbind _ _) => apply IS_bind; [| intros ?]
  | |- IS (mret _) => apply IS_ret
  | |- IS munr => apply IS_unr
  | |- IS (msys _ _) => apply IS_sys
  | |- IS (g_malloc _) => apply malloc_is
  | |- IS (g_free _) => apply free_is
  | |- IS (g_fresh _ _) => apply fresh_is
  | |- IS (gr_d_init2 _ _) => apply dinit2_is
  | |- IS (gr_d_end _) => apply dend_is
  | |- IS (c_write _ _ _) => apply c_write_is
  | |- IS (c_close _ _) => apply c_close_is
  | |- IS (match ?x with _ => _ end) => destruct x
  | |- IS _ => solve [eauto with wis]
  end.
Local Ltac iss := repeat (first [progress cbv zeta | is_step]).
Local Ltac gzcbn := cbn [gbind gret gunr gmalloc gfree gfresh gd_init2 gd_end gd_deflate gd_reset gstrerror gr_opsMg gzopsMg].

Lemma gz_error_is : forall (g : G) err msg, IS (gz_error gops g err msg).
Proof. intros g err msg. unfold gz_error. gzcbn. iss. Qed.
#[local] Hint Resolve gz_error_is : wis.

Lemma wloop_is : forall n (g : G), IS (gz_wloop gops n g).
Proof. induction n as [|n IH]; intros g; cbn [gz_wloop]; gzcbn; iss. Qed.
#[local] Hint Resolve wloop_is : wis.

Lemma direct_loop_is : forall n (g : G), IS (gz_direct_loop gops n g).
Proof. induction n as [|n IH]; intros g; cbn [gz_direct_loop]; try unfold in_read; gzcbn; iss. Qed.
#[local] Hint Resolve direct_loop_is : wis.

Lemma init_is : forall (g : G), IS (gz_init gops g).
Proof. intros g. unfold gz_init. gzcbn. iss. Qed.
#[local] Hint Resolve init_is : wis.

Lemma dloop_is : forall n (g : G) flush prev, IS (gz_dloop gops gfuel n g flush prev).
Proof. induction n as [|n IH]; intros g flush prev; cbn [gz_dloop]; try unfold in_read; gzcbn; iss. Qed.
#[local] Hint Resolve dloop_is : wis.

Lemma comp_is : forall (g : G) flush, IS (gz_comp gops gfuel g flush).
Proof. intros g flush. unfold gz_comp. gzcbn. iss. Qed.
#[local] Hint Resolve comp_is : wis.

(* zlib 1.4 (s2): gz_zero / gz_zero_loop take no length (they compress state->skip zeros) *)
Lemma zero_loop_is : forall n (g : G) first, IS (gz_zero_loop gops gfuel n g first).
Proof. induction n as [|n IH]; intros g first; cbn [gz_zero_loop]; gzcbn; iss. Qed.
#[local] Hint Resolve zero_loop_is : wis.

Lemma zero_is : forall (g : G), IS (gz_zero gops gfuel g).
Proof. intros g. unfold gz_zero. gzcbn. iss. Qed.
#[local] Hint Resolve zero_is : wis.

Lemma seek_pending_is : forall (g : G), IS (gz_seek_pending gops gfuel g).
Proof. intros g. unfold gz_seek_pending. gzcbn. iss. Qed.
#[local] Hint Resolve seek_pending_is : wis.

Lemma wbuf_loop_is : forall n (g : G) buf len, IS (gz_wbuf_loop gops gfuel n g buf len).
Proof. induction n as [|n IH]; intros g buf len; cbn [gz_wbuf_loop]; gzcbn; iss. Qed.
#[local] Hint Resolve wbuf_loop_is : wis.

Lemma wdir_loop_is : forall n (g : G) len, IS (gz_wdir_loop gops gfuel n g len).
Proof. induction n as [|n IH]; intros g len; cbn [gz_wdir_loop]; gzcbn; iss. Qed.
#[local] Hint Resolve wdir_loop_is : wis.

Lemma gz_write_is : forall (g : G) buf len, IS (gz_write gops gfuel g buf len).
Proof. intros g buf len. unfold gz_write. gzcbn. iss. Qed.
#[local] Hint Resolve gz_write_is : wis.

(** The two API calls. *)
Theorem gzwrite_is : forall (f : option G) buf len, IS (gzwrite gops gfuel f buf len).
Proof. intros f buf len. unfold gzwrite. gzcbn. iss. Qed.

Theorem gzclose_w_is : forall (f : option G), IS (gzclose_w gops gfuel f).
Proof. intros f. unfold gzclose_w. gzcbn. iss. Qed.

End Gen.

(** ** The fd-name frame *)

(* #2049 (       m11): an fd holds an inode ([State.fe_file] gives the inode), so the frame keeps inodes *)
Definition fe_pathf (e : FdEntry) : option Fs.ino := match fe_file e with Some (q, _) => Some q | None => None end.

Definition fk (s0 s : GSt) : Prop :=
  forall k e, fd_lookup (gs_fds s) k = Some e -> exists e0, fd_lookup (gs_fds s0) k = Some e0 /\ fe_pathf e = fe_pathf e0.

Lemma fk_refl : forall s, fk s s.
Proof. intros s k e E. exists e. split; [exact E| reflexivity]. Qed.

Lemma fk_trans : forall s0 s1 s2, fk s0 s1 -> fk s1 s2 -> fk s0 s2.
Proof.
  intros s0 s1 s2 H1 H2 k e E. destruct (H2 k e E) as (e1 & E1 & P1). destruct (H1 k e1 E1) as (e0 & E0 & P0).
  exists e0. split; [exact E0| rewrite P1; exact P0].
Qed.

Lemma fk_gq : forall s s', gq s s' -> fk s s'.
Proof. intros s s' [E _] k e H. exists e. split; [rewrite <- E; exact H| reflexivity]. Qed.

Lemma write_ghost_fk : forall fd bs s, fk s (write_ghost fd bs s).
Proof.
  intros fd bs s. unfold write_ghost. cbv zeta.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|] eqn:E; [| apply fk_refl].
  (* #2049 (       m11): the write ghost sets the inode's bytes, no lookup (GzSt p6g1) *)
  destruct e; try apply fk_refl;
    intros k e' E'; cbn [gs_fds set_ghost] in E'; rewrite fd_lookup_insert in E';
    (destruct (bv_eqb (Z_to_bv 64 fd) k) eqn:Ek;
     [injection E' as <-; apply bv_eqb_eq in Ek; subst k; eexists; split; [exact E| reflexivity]
     | exists e'; split; [exact E'| reflexivity]]).
Qed.

Lemma close_ghost_fk : forall k0 s, fk s (close_ghost k0 s).
Proof.
  intros k0 s k e E. unfold close_ghost in E. cbn [gs_fds set_ghost] in E. rewrite fd_lookup_remove in E.
  destruct (bv_eqb (Z_to_bv 64 k0) k); [discriminate E|]. exists e. split; [exact E| reflexivity].
Qed.

Lemma write_resW_fk : forall s fd bs r s', write_resW s fd bs = Some (r, s') -> fk s s'.
Proof.
  intros s fd bs r s' E. unfold write_resW in E.
  destruct (gfd s fd) as [e|]; [| discriminate E].
  (* #2049 (       m11): no lookup in the write arms (GzStW p6g3).         m22 (         e1, decision 3 (c)): the
     write-only arm past 2^63 - 1 answers None (munr), so that branch is discriminated *)
  destruct e; try discriminate E;
    repeat match type of E with context [if ?b then _ else _] => destruct b end;
    try discriminate E;
    injection E as _ <-; first [apply fk_refl | apply write_ghost_fk].
Qed.

Section Fk.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).

Theorem gzwrite_fk : forall (s0 : GSt) (f : option G) buf len,
  SALL (fun s => s = s0) (gzwrite gops gfuel f buf len) (fun _ s => fk s0 s).
Proof.
  intros s0 f buf len. apply (SALL_pre (fk s0)); [intros s ->; apply fk_refl|].
  apply gzwrite_is.
  - intros s s' Hq H. exact (fk_trans _ _ _ H (fk_gq _ _ Hq)).
  - intros s fd bs r s' E H. exact (fk_trans _ _ _ H (write_resW_fk _ _ _ _ _ E)).
Qed.

Theorem gzclose_wr_fk : forall (s0 : GSt) (g : G), g_mode g <> GZ_READ ->
  SALL (fun s => s = s0) (gzclose gops gfuel (Some g)) (fun _ s => fk s0 s).
Proof.
  intros s0 g Hm. unfold gzclose. replace (g_mode g =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hm).
  apply (SALL_pre (fk s0)); [intros s ->; apply fk_refl|].
  apply gzclose_w_is.
  - intros s s' Hq H. exact (fk_trans _ _ _ H (fk_gq _ _ Hq)).
  - intros s fd bs r s' E H. exact (fk_trans _ _ _ H (write_resW_fk _ _ _ _ _ E)).
  - intros k s H. exact (fk_trans _ _ _ H (close_ghost_fk k s)).
Qed.

End Fk.
