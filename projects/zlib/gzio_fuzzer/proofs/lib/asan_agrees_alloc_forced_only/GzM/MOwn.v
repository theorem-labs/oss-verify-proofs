(* SPDX-License-Identifier: MIT *)
(** * GzM.MOwn — the gz model side's state assertion on GSt, and its lift and allocator rules

    The model side proves [GzInst.GzProg.prog_g] safe by [Spec.MSafe]'s [mspec] over [GzSt.GSt].  Its assertion
    [own_g X] is the source's allocator ownership [Spec.KStep.OWN X] on the [PState] inside, with the frame
    predicate [Gg] carrying stdout's buffer bound ([Gso] of projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Spec/ModelInv.v) and the ghost equality: lps's fd table and
    file system are the ghost's ([m_fds mo = gs_fds s], [m_fs mo = gs_fs s]).  The allocator's steps change only
    the vm maps ([Lib.Nodes.vm_only]), so [Gg] is [frame_ok] and [KStepC.raw_malloc_spec_c] /
    [raw_free_spec_c] carry it; [mspec_lift] moves a [PState] spec through [GzSt.lift], which keeps the ghost.
    - [g_malloc_spec] / [g_free_spec]: the gz layer's allocator ([GzSt.g_malloc], [g_free]);
    - [mspec_pick], [g_fresh_spec]: the model's picks (twf takes every choice). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MStdio.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** The [PState]-level frame predicate: stdout in range, lps's fd table and file system as given. *)
Definition Gg (F : list (word * FdEntry)) (FS : Fs.Fs) : PState -> Model -> Prop :=
  fun p mo => so_ok (ps_so p) /\ m_fds mo = F /\ m_fs mo = FS.

Lemma frame_ok_Gg : forall F FS, frame_ok (Gg F FS).
Proof.
  intros F FS s s' mo mo' _ Hso (E1 & E2 & _) (H1 & H2 & H3). unfold Gg. rewrite Hso.
  split; [exact H1|]. split; congruence.
Qed.

(** The model side's assertion: the gz layer and the driver own [X]; the ghost is lps's. *)
Definition own_g (X : list bptr) : @assn GSt :=
  fun s mo => OWN X (Gg (gs_fds s) (gs_fs s)) (gs_p s) mo.

Lemma own_g_ghost : forall X s mo, own_g X s mo -> m_fds mo = gs_fds s /\ m_fs mo = gs_fs s.
Proof. intros X s mo H. pose proof (OWN_G _ _ _ _ H) as (_ & E1 & E2). split; assumption. Qed.

Lemma own_g_perm : forall X Y s mo, Permutation X Y -> own_g X s mo -> own_g Y s mo.
Proof. intros X Y s mo HP H. unfold own_g in *. eapply OWN_perm; [exact HP| exact H]. Qed.

(** A [PState] spec, for every ghost, is a [GSt] spec of its lift. *)
Lemma mspec_lift : forall {A} (c : Monad.M PState A) (P : list (word * FdEntry) -> Fs.Fs -> @assn PState)
    (Q : A -> list (word * FdEntry) -> Fs.Fs -> @assn PState),
  (forall F FS, mspec (P F FS) c (fun a => Q a F FS)) ->
  mspec (fun s mo => P (gs_fds s) (gs_fs s) (gs_p s) mo) (lift c)
        (fun a s mo => Q a (gs_fds s) (gs_fs s) (gs_p s) mo).
Proof.
  intros A c P Q H s mo HP. unfold lift. apply etwf_ebind.
  eapply etwf_mono; [exact (H (gs_fds s) (gs_fs s) (gs_p s) mo HP)|].
  intros [a p] mo1 HQ. cbn in HQ |- *. exact HQ.
Qed.

Lemma g_raw_malloc_spec : forall X n, 0 <= n ->
  mspec (own_g X) (lift (raw_malloc n))
        (fun r s mo => match r with Some p => own_g (p :: X) s mo /\ n < 2 ^ 63 | None => own_g X s mo end).
Proof.
  intros X n Hn. unfold own_g.
  apply (mspec_lift (raw_malloc n) (fun F FS => OWN X (Gg F FS))
           (fun r F FS s mo => match r with Some p => OWN (p :: X) (Gg F FS) s mo /\ n < 2 ^ 63
                                            | None => OWN X (Gg F FS) s mo end)).
  intros F FS. apply raw_malloc_spec_c; [apply frame_ok_Gg| exact Hn].
Qed.

Lemma g_raw_free_spec : forall X p, mspec (own_g (p :: X)) (lift (raw_free p)) (fun _ => own_g X).
Proof.
  intros X p. unfold own_g.
  apply (mspec_lift (raw_free p) (fun F FS => OWN (p :: X) (Gg F FS)) (fun _ F FS => OWN X (Gg F FS))).
  intros F FS. apply raw_free_spec_c. apply frame_ok_Gg.
Qed.

(** The model's picks: twf takes every choice. *)
Lemma mspec_pick : forall {St} (P : @assn St) n,
  mspec P (mpick n) (fun bs s mo => P s mo /\ length bs = Z.to_nat n).
Proof.
  intros St P n s mo HP. unfold mpick. cbn. intros bs. split; [exact HP| apply fit_length].
Qed.

Lemma g_malloc_spec : forall X n, 0 <= n ->
  mspec (own_g X) (g_malloc n)
        (fun r s mo => match r with Some p => own_g (fst p :: X) s mo /\ n < 2 ^ 63 | None => own_g X s mo end).
Proof.
  intros X n Hn. unfold g_malloc. eapply mspec_bind; [exact (g_raw_malloc_spec X n Hn)|].
  intros [b|]; cbn beta iota.
  - unfold pick_z. eapply mspec_bind with (Q1 := fun _ s mo => own_g (b :: X) s mo /\ n < 2 ^ 63).
    + eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [H _]. exact H.
    + intros a. apply mspec_ret. intros s mo H. exact H.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

Lemma g_free_spec : forall X p, mspec (own_g (fst p :: X)) (g_free (Some p)) (fun _ => own_g X).
Proof. intros X p. unfold g_free. apply g_raw_free_spec. Qed.

Lemma g_free_none_spec : forall (P : @assn GSt), mspec P (g_free None) (fun _ => P).
Proof. intros P. unfold g_free. apply mspec_ret. auto. Qed.

(** A fresh block's bytes: any bytes, each in range. *)
Lemma g_fresh_spec : forall (P : @assn GSt) p n,
  mspec P (g_fresh p n) (fun bs s mo => P s mo /\ Forall (fun c => 0 <= c < 256) bs /\ length bs = Z.to_nat n).
Proof.
  intros P p n. unfold g_fresh. eapply mspec_bind; [apply mspec_pick|].
  intros bs. apply mspec_ret. intros s mo [HP HL]. split; [exact HP|]. split.
  - apply Forall_forall. intros c Hc. apply in_map_iff in Hc. destruct Hc as (z & <- & _). unfold byte_of.
    apply Z.mod_pos_bound. lia.
  - rewrite length_map. exact HL.
Qed.

(** [own_g] at a fixed ghost: the allocator keeps the ghost, so the ghost's facts carry across it. *)
Definition ghost_is (F : list (word * FdEntry)) (FS : Fs.Fs) (s : GSt) : Prop := gs_fds s = F /\ gs_fs s = FS.

Definition own_k (X : list bptr) (F : list (word * FdEntry)) (FS : Fs.Fs) : @assn GSt :=
  fun s mo => own_g X s mo /\ ghost_is F FS s.

Lemma own_k_perm : forall X X' F FS s mo, Permutation X X' -> own_k X F FS s mo -> own_k X' F FS s mo.
Proof. intros X X' F FS s mo HP [H HG]. split; [exact (own_g_perm _ _ _ _ HP H)| exact HG]. Qed.

Lemma own_k_intro : forall X s mo, own_g X s mo -> own_k X (gs_fds s) (gs_fs s) s mo.
Proof. intros X s mo H. split; [exact H| split; reflexivity]. Qed.

Lemma g_raw_malloc_spec_k : forall X n F FS, 0 <= n ->
  mspec (own_k X F FS) (lift (raw_malloc n))
        (fun r s mo => match r with Some p => own_k (p :: X) F FS s mo /\ n < 2 ^ 63 | None => own_k X F FS s mo end).
Proof.
  intros X n F FS Hn. unfold own_k, own_g, ghost_is.
  apply (mspec_lift (raw_malloc n) (fun F' FS' p mo => OWN X (Gg F' FS') p mo /\ (F' = F /\ FS' = FS))
           (fun r F' FS' p mo => match r with
                                 | Some b => (OWN (b :: X) (Gg F' FS') p mo /\ (F' = F /\ FS' = FS)) /\ n < 2 ^ 63
                                 | None => OWN X (Gg F' FS') p mo /\ (F' = F /\ FS' = FS)
                                 end)).
  intros F' FS'. apply mspec_pure. intros HE.
  eapply mspec_post; [apply raw_malloc_spec_c; [apply frame_ok_Gg| exact Hn]|].
  intros [b|] p mo H.
  - destruct H as [H1 H2]. split; [split; [exact H1| exact HE]| exact H2].
  - split; [exact H| exact HE].
Qed.

Lemma g_raw_free_spec_k : forall X p F FS, mspec (own_k (p :: X) F FS) (lift (raw_free p)) (fun _ => own_k X F FS).
Proof.
  intros X p F FS. unfold own_k, own_g, ghost_is.
  apply (mspec_lift (raw_free p) (fun F' FS' q mo => OWN (p :: X) (Gg F' FS') q mo /\ (F' = F /\ FS' = FS))
           (fun _ F' FS' q mo => OWN X (Gg F' FS') q mo /\ (F' = F /\ FS' = FS))).
  intros F' FS'. apply mspec_pure. intros HE.
  eapply mspec_post; [apply raw_free_spec_c; apply frame_ok_Gg|]. intros a q mo H. split; [exact H| exact HE].
Qed.

End WithCeiling.
