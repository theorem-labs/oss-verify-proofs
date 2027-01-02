(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes NodesEvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import ShapeAlgU2 SpinAlgU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import ExitIn ShapeHaltsAU2.
Import ListNotations.

Local Definition allowed_event (S : list word) (e : event) : Prop :=
  match e with
  | ExitEv code _ => In code S
  | KillEv _ _ => False
  | _ => True
  end.

Local Lemma writes_allowed S fd bs :
  Forall (allowed_event S) (map (WriteEv fd) bs).
Proof. apply Forall_forall. intros e H. apply in_map_iff in H as (? & <- & _). exact I. Qed.

Local Lemma nstep_allowed S n mo eff mo' evs :
  nstep n mo eff mo' evs -> Forall (allowed_event S) evs.
Proof.
  intros H. destruct n; cbn [nstep] in H;
    solve [destruct H as (-> & _); constructor
          |contradiction
          |destruct H as (_ & [(_ & _ & ->) | (k & _ & _ & ->)]); [constructor | apply writes_allowed]
          |destruct H as (k & _ & _ & _ & ->); apply writes_allowed
          |destruct H as (e & _ & H); rewrite (check_fstat_evs _ _ _ _ _ _ _ H); constructor
          |cbn [wcreate_res] in H; destruct H as (-> & _); constructor
          |unfold unlink_res in H; destruct rmdir; [contradiction | destruct H as (-> & _); constructor]].
Qed.

Local Lemma ttrace_allowed {X} S (t : itree node X) :
  forall mo tr, tsafe nstep (exit_in S) t mo -> ttrace nstep nexit t mo tr ->
    Forall (allowed_event S) tr.
Proof.
  induction t as [r | n k IH]; intros mo tr Hsafe Htr.
  - cbn in Htr. subst tr. constructor.
  - destruct Hsafe as [Hhead Htail].
    destruct Htr as [(code & mo' & Hexit & ->) | (eff & mo' & evs & tr' & Hstep & Htr' & ->)].
    + constructor; [eapply nexit_in_of_exit_in; eassumption | constructor].
    + apply Forall_app. split.
      * eapply nstep_allowed; exact Hstep.
      * exact (IH eff mo' tr' (Htail eff mo' evs Hstep) Htr').
Qed.

Lemma tree_traces_end_in {X} S (t : itree node X) mo :
  tsafe nstep (exit_in S) t mo -> ends_in S (tree_traces t mo).
Proof.
  intros Hsafe.
  assert (last_event : forall tr e, tree_traces t mo (tr ++ [e]) -> allowed_event S e).
  { intros tr e (full & Htr & Hprefix).
    apply (proj1 (Forall_forall _ _) (ttrace_allowed S t mo full Hsafe Htr)).
    eapply in_is_prefix; [exact Hprefix | apply in_or_app; now right; left]. }
  split; intros tr x fs H; exact (last_event tr _ H).
Qed.



Theorem sanitizer_halts_from_tree {X} S (t : itree node X) mo
    segs pc ph lim en inp (T : TSet) :
  tsafe nstep (exit_in S) t mo ->
  trace_equiv (tree_traces t mo) T ->
  (let vsegs := run_segments segs inp (en_sp en) (en_mmap_base en) in
   srealizes vsegs
     (init_config vsegs pc ph (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
     T) ->
  must_exit_in_scfg forced_only_cfg S (mkImage segs pc ph) lim en inp.
Proof.
  intros Hsafe Heq Hrun.
  apply (must_exit_in_scfg_mono forced_only_cfg alloc_forced_cfg _ _ _ _ _
    (forced_only_cfg_least _) (run_decided_classic _ _ _ _ _)).
  destruct en as [sp brk mb draw].
  eapply realizes_must_exit_init.
  - exact (realizes_of_srealizes _ _ _ Hrun).
  - eapply ends_in_t_eq; [exact Heq | exact (tree_traces_end_in S t mo Hsafe)].
  - reflexivity.
Qed.
