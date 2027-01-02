(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA WPathA ImplMAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require GzA.NodeObs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzObsAW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Complete.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
(** At a refusable node with a step, there is a step with either refusal bit. *)
Hypothesis REFEX : forall n mo rsp mo1 evs, nstep n mo rsp mo1 evs -> fs_refusable n mo = true ->
  forall b, exists rsp' mo1' evs', nstep n mo rsp' mo1' evs' /\ refused n mo rsp' = b.

(** Every word has a path to a result, when no path reaches an unreachable leaf and every node reached has a step. *)
Lemma wpathA_complete : forall {X} (t : itree node (exc X)) mo,
  unr_free node nstep t mo -> prog_free node nstep t mo ->
  forall w, exists tr x mo' w', wpathA nstep t mo w tr (Ok x) mo' w'.
Proof.
  intros X t. induction t as [r0|n k IH|k IH]; intros mo Hu Hp w.
  - destruct r0 as [|x].
    + exfalso. apply (Hu [] mo). cbn. repeat split.
    + exists [], x, mo, w. cbn. repeat split.
  - cbn [prog_free] in Hp. destruct Hp as ((rsp0 & mo0 & evs0 & H0) & Hk).
    assert (Hu' : forall rsp mo1 evs, nstep n mo rsp mo1 evs -> unr_free node nstep (k rsp) mo1).
    { intros rsp mo1 evs Hst tr mo' Hpth. apply (Hu (evs ++ tr) mo'). cbn [tpath].
      exists rsp, mo1, evs, tr. split; [exact Hst|]. split; [exact Hpth| reflexivity]. }
    destruct (fs_refusable n mo) eqn:Hr.
    + destruct (REFEX n mo rsp0 mo0 evs0 H0 Hr (hd false w)) as (rsp & mo1 & evs & Hst & Hb).
      destruct (IH rsp mo1 (Hu' rsp mo1 evs Hst) (Hk rsp mo1 evs Hst) (tl w)) as (tr & x & mo' & w' & Hw).
      exists (evs ++ tr), x, mo', w'. cbn [wpathA]. exists rsp, mo1, evs, tr. split; [exact Hst|].
      split; [reflexivity|]. rewrite Hr. split; [exact Hb| exact Hw].
    + destruct (IH rsp0 mo0 (Hu' rsp0 mo0 evs0 H0) (Hk rsp0 mo0 evs0 H0) w) as (tr & x & mo' & w' & Hw).
      exists (evs0 ++ tr), x, mo', w'. cbn [wpathA]. exists rsp0, mo0, evs0, tr. split; [exact H0|].
      split; [reflexivity|]. rewrite Hr. exact Hw.
  - cbn [prog_free] in Hp.
    assert (Hu' : unr_free node nstep (k []) mo).
    { intros tr mo' Hpth. apply (Hu tr mo'). cbn [tpath]. exists []. exact Hpth. }
    destruct (IH [] mo Hu' (Hp []) w) as (tr & x & mo' & w' & Hw).
    exists tr, x, mo', w'. cbn [wpathA]. exists []. exact Hw.
Qed.

End Complete.

(** The may-fail instance's node relation answers a refusable node with either bit. *)
Lemma gAW_refex : forall n mo rsp mo1 evs, gnstepAW n mo rsp mo1 evs -> fs_refusable n mo = true ->
  forall b, exists rsp' mo1' evs', gnstepAW n mo rsp' mo1' evs' /\ refused n mo rsp' = b.
Proof.
  intros n mo rsp mo1 evs (Hn & _ & Hs) Hr b. destruct b.
  - destruct (refused_exists n mo Hr) as (rsp' & mo1' & evs' & Hst & Hb).
    exists rsp', mo1', evs'. split; [split; [exact Hn| split; [exact Hst| exact Hs]]| exact Hb].
  - destruct (unrefused_exists n mo (refusable_file n mo Hr) Hs) as (rsp' & mo1' & evs' & Hst & Hb).
    exists rsp', mo1', evs'. split; [split; [exact Hn| split; [exact Hst| exact Hs]]| exact Hb].
Qed.

Section RefFacts.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable rcall : list Z -> list (word * FdEntry) -> Fs -> list bool -> option (Z * list (word * FdEntry) * Fs * list bool).
Variable fds_c : list (word * FdEntry).
Variable FSOK : Fs -> Prop.
Variable DOK : list Z -> Prop.
Context {St : Type}.
(** For each payload and file system calls start from: a model call tree and a model, such that every word has a
    path to a result, and every such path ends where the reference ends, at a file system calls start from, with
    result 0 or -1. *)
Hypothesis M : forall d FS, DOK d -> FSOK FS -> exists (t : itree node (exc (Z * St))) (mo : Model),
  (forall w, exists tr x mo' w', wpathA nstep t mo w tr (Ok x) mo' w')
  /\ (forall w tr x mo' w', wpathA nstep t mo w tr (Ok x) mo' w' ->
        rcall d fds_c FS w = Some (fst x, fds_c, m_fs mo', w') /\ FSOK (m_fs mo') /\ (fst x = 0 \/ fst x = -1)).

Lemma ref_tot : forall d FS w, DOK d -> FSOK FS -> exists r FS' w', rcall d fds_c FS w = Some (r, fds_c, FS', w').
Proof.
  intros d FS w HD HF. destruct (M d FS HD HF) as (t & mo & HC & HS).
  destruct (HC w) as (tr & x & mo' & w' & Hp). destruct (HS _ _ _ _ _ Hp) as (E & _ & _).
  exists (fst x), (m_fs mo'), w'. exact E.
Qed.

Lemma ref_keep : forall d FS w r fds' FS' w', DOK d -> FSOK FS -> rcall d fds_c FS w = Some (r, fds', FS', w') -> FSOK FS'.
Proof.
  intros d FS w r fds' FS' w' HD HF H. destruct (M d FS HD HF) as (t & mo & HC & HS).
  destruct (HC w) as (tr & x & mo1 & w1 & Hp). destruct (HS _ _ _ _ _ Hp) as (E & HK & _).
  rewrite H in E. injection E as _ _ -> _. exact HK.
Qed.


Lemma ref_split : forall d FS w r fds' FS' w', DOK d -> FSOK FS -> rcall d fds_c FS w = Some (r, fds', FS', w') ->
  forall w2, exists w1, rcall d fds_c FS w1 = Some (r, fds', FS', w2).
Proof.
  intros d FS w r fds' FS' w' HD HF H w2. destruct (M d FS HD HF) as (t & mo & HC & HS).
  destruct (HC w) as (tr & x & mo1 & w1 & Hp). destruct (HS _ _ _ _ _ Hp) as (E & _ & _).
  rewrite H in E. injection E as Er Ef EF Ew.
  destruct (wpathA_rebase nstep t mo w tr (Ok x) mo1 w1 Hp) as (u & _ & _ & Hall).
  destruct (HS _ _ _ _ _ (Hall w2)) as (E2 & _ & _). exists (u ++ w2). rewrite E2, Er, Ef, EF. reflexivity.
Qed.

End RefFacts.
