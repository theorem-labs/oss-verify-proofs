(* SPDX-License-Identifier: MIT *)

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzObsB.
Import ITree.Exc.

(** A path under a smaller node relation is a path under a larger one. *)
Lemma tpath_incl : forall (ns1 ns2 : node -> Model -> resp -> Model -> list event -> Prop),
  (forall n mo rsp mo' evs, ns1 n mo rsp mo' evs -> ns2 n mo rsp mo' evs) ->
  forall R (t : itree node R) mo tr r mo', tpath ns1 t mo tr r mo' -> tpath ns2 t mo tr r mo'.
Proof.
  intros ns1 ns2 Hi R t. induction t as [r0|n k IH|k IH]; intros mo tr r mo' Hp; cbn in Hp |- *.
  - exact Hp.
  - destruct Hp as (rsp & m1 & evs & tr' & Hst & Hp & ->).
    pose proof (Hi _ _ _ _ _ Hst) as Hst2. pose proof (IH rsp _ _ _ _ Hp) as Hp2.
    exists rsp, m1, evs, tr'. repeat split; assumption.
  - destruct Hp as (bs & Hp). exists bs. exact (IH bs _ _ _ _ Hp).
Qed.

(** A [gnstepA] path moves to a model with the same fds and file system (GzA/ImplMA's [tpath_obs] at NOBS). *)
Lemma tpath_gA_obs : forall R (t : itree node R) mo1 mo2 tr r mo1', GzContractsB.obsF mo1 mo2 ->
  tpath gnstepA t mo1 tr r mo1' -> exists mo2', tpath gnstepA t mo2 tr r mo2' /\ GzContractsB.obsF mo1' mo2'.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo1 mo2 tr r mo1' Ho Hp; cbn in Hp |- *.
  - destruct Hp as (-> & -> & ->). exists mo2. split; [repeat split | exact Ho].
  - destruct Hp as (rsp & m1 & evs & tr' & Hst & Hp & ->).
    destruct (gA_nstep_obs _ _ _ _ _ _ Ho Hst) as (m2 & Hst2 & Ho2).
    destruct (IH rsp _ _ _ _ _ Ho2 Hp) as (m3 & Hp3 & Ho3).
    exists m3. split; [| exact Ho3]. exists rsp, m2, evs, tr'.
    split; [exact Hst2|]. split; [exact Hp3 | reflexivity].
  - destruct Hp as (bs & Hp). destruct (IH bs _ _ _ _ _ Ho Hp) as (m3 & Hp3 & Ho3).
    exists m3. split; [exists bs; exact Hp3 | exact Ho3].
Qed.

(** Step 3. *)
Lemma unr_free_fo_gA : forall X (t : itree node (exc X)) mo,
  @ImplMA.unr_free node GzioNodesFO.nstep_fo X t mo -> @ImplMA.unr_free node gnstepA X t mo.
Proof.
  intros X t mo H tr mo' Hp.
  exact (H tr mo' (tpath_incl gnstepA GzioNodesFO.nstep_fo gnstepA_fo _ t mo tr Unr mo' Hp)).
Qed.

(** Step 4. *)
Lemma unr_free_gA_obs : forall X (t : itree node (exc X)) mo1 mo2, GzContractsB.obsF mo1 mo2 ->
  @ImplMA.unr_free node gnstepA X t mo1 -> @ImplMA.unr_free node gnstepA X t mo2.
Proof.
  intros X t mo1 mo2 [E1 E2] H tr mo' Hp.
  assert (Ho : GzContractsB.obsF mo2 mo1) by (split; symmetry; assumption).
  destruct (tpath_gA_obs _ t mo2 mo1 tr Unr mo' Ho Hp) as (m & Hp' & _).
  exact (H tr m Hp').
Qed.

(** Steps 3 and 4: [unr_free] under [nstep_fo] at a model [mo'] with [mo]'s fds and file system (warm_exists'
    model) gives [unr_free] under [gnstepA] at [mo]. *)
Lemma unr_free_transfer : forall X (t : itree node (exc X)) mo mo', m_fds mo' = m_fds mo -> m_fs mo' = m_fs mo ->
  @ImplMA.unr_free node GzioNodesFO.nstep_fo X t mo' -> @ImplMA.unr_free node gnstepA X t mo.
Proof.
  intros X t mo mo' E1 E2 H. apply (unr_free_gA_obs X t mo' mo (conj E1 E2)). exact (unr_free_fo_gA X t mo' H).
Qed.
