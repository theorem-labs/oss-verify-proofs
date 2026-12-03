(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require MutateAllocationA MutateCopiedA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmSpillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Return.
Context {rc:runConstT}.
Definition locals F FB sv m dst k bit n mask :=
  (exists lo mid,dframeA F FB lo mid sv m) /\
  rw_cells psegsAS m (ac_s1 F+40) [C8 (wz dst);C8 (wz k)] /\
  rw_cells psegsAS m (ac_s1 F+56) [C8 (wz (1+Z.of_N mask))] /\
  rw_cells psegsAS m (ac_s1 F+64) [C8 (wz (Z.b2z bit))] /\
  rw_cells psegsAS m (ac_s1 F+72) [C8 (wz (MutateModel.kind bit))] /\
  rw_cells psegsAS m (ac_s1 F+112) [C8 (wz n)].
Lemma after_copy F FB sv mz mx m bit mode pv n len mask dst k :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> dst+k<=ATOP ->
  MutateAllocationA.Frame.frame F FB sv mz (wz n) -> MutateAllocationA.saved F mz bit mode pv n len mask ->
  MutateCopiedA.moved F dst k mz mx ->
  munch [(dst,dst+k);(ac_s1 F-4096,ac_s1 F)] mx m -> wmono psegsAS mx m ->
  stk psegsAS m (ac_lo F) (ac_sp F) -> locals F FB sv m dst k bit n mask.
Proof.
  intros (_ & low & depth & _) top bound frame (_ & maskcell & bitcell & modepair) (pair & spill & sw) stored wm stack.
  unfold ARM_STACK_A in depth;unfold SA_DS_FRAME in top.
  set (S:=ac_s1 F) in *. set (W:=[(S+40,S+56);(dst,dst+k);(S-4096,S)]).
  assert (writes:munch W mz m).
  { intros x O. destruct O as [O1 O2]. rewrite (stored x O2).
    apply spill. cbn [outside] in O1|-*. exact (conj O1 I). }
  assert (mono:wmono psegsAS mz m) by (intros x H;apply wm,sw,H).
  assert (keep:forall a cs,S+56<=a -> rw_cells psegsAS mz a cs -> rw_cells psegsAS m a cs).
  { intros a cs above cell. eapply rw_cells_transport;[exact cell|exact writes|exact mono|].
    cbn [W disjoint_from fst snd]. unfold S in *;intuition lia. }
  destruct (MutateAllocationA.Frame.pack F FB sv mz (wz n) frame) as (old & mid & df).
  destruct (FreeFrameBand.stack_bytes psegsAS m _ _ S 88 stack ltac:(unfold S in *;lia) ltac:(unfold S in *;lia)) as (lo & free).
  split.
  - exists lo,mid. eapply ArmSpillKitSA.dframeA_respillSA;[exact df|exact writes| |exact free].
    cbn [W disjoint_from fst snd];unfold S in *;intuition lia.
  - split.
    + eapply rw_cells_transport;[exact pair|exact stored|exact wm|].
      cbn [disjoint_from fst snd];unfold S in *;intuition lia.
    + split;[apply keep;[lia|exact maskcell]|]. split;[apply keep;[lia|exact bitcell]|].
      split.
      * apply keep;[lia|]. exact (proj1 (proj1 (rw_cells_app _ _ _ [C8 (wz (MutateModel.kind bit))] [C8 (wz (Z.of_N mode))]) modepair)).
      * destruct frame as (_ & _ & _ & sn & _). apply keep;[lia|exact sn].
Qed.
End Return.
