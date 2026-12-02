(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import AcctCore ExecF ITreeAU2 ModelX MmXfer NodesA MadvStepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.MokA Require MokA.
Import ListNotations.
Open Scope Z_scope.

Lemma astepA_ok : forall segs n RNG rsp A A' ms mo mo_ mo' mo_' evs,
  at_nodeA segs n RNG ms ->
  mrel A mo mo_ -> nstepA n mo rsp mo' evs ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms mo_) evs (SNext (mkCfg (nret ms rsp) mo_')) ->
  mpost A mo' mo_' -> MokA.alw_stepA n rsp A A' -> mpost A' mo' mo_'.
Proof.
  intros segs n RNG rsp A A' ms mo mo_ mo' mo_' evs Hat MR Hn Hss MP HAS.
  destruct n; cbn [MokA.alw_stepA] in HAS; try (eapply mrel_le; [exact MP| exact HAS]).
  lazymatch type of HAS with (if ?b then _ else _) => destruct b eqn:E end;
    [| eapply mrel_le; [exact MP| exact HAS]].
  apply andb_true_iff in E as [_ E]. apply Z.eqb_eq in E.
  destruct MP as (SB & CAN & ND & AL).
  split; [exact SB|]. split; [exact CAN|]. split; [exact ND|]. intros p Hp.
  destruct (madv_mat_outsideA segs alloc_forced_cfg RNG _ _ _ ms mo mo_ mo' mo_' rsp evs Hat Hn E Hss p Hp)
    as [Hout _].
  apply HAS; [apply AL; exact Hp|]. unfold MokA.pg_outside. unfold page_outside_range in Hout.
  apply negb_true_iff, andb_false_iff in Hout.
  destruct Hout as [H|H]; [left; apply Z.leb_gt in H; exact H| right; apply Z.ltb_ge in H; exact H].
Qed.
