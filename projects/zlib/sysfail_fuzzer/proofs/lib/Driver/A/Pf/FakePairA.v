(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment SplitWrites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module LK := ArmLocalKitSA.
#[local] Abbreviation header FB m := (rw_cells psegsAS m FB [C8 (wz SA_DS_MAGIC);C8 (wz SA_DS_DESC);C8 (wz SA_DSL_STEP)]).
Definition writes FB := [(FB+464,FB+484);(shadow_of FB+58,shadow_of FB+61)].
Theorem store {rc:runConstT} F FB R d s c sv lo mid m m' (hw:word) :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  MemInvAc LR HP AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> header FB m ->
  rw_cells psegsAS m (ac_s1 F+112) [C8 hw] ->
  munch (writes FB) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
  MemInvAc LR HP AI (arm_ctxA F FB) R d s m' c /\ dframeA F FB lo mid sv m' /\ header FB m' /\
  rw_cells psegsAS m' (ac_s1 F+112) [C8 hw] /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
Proof.
  intros ok top fake len inv frame head cell mu wm mi'.
  pose proof (FrameAlignment.A.arm_frame_aligned LR HP F FB R d s m c inv) as aligned.
  pose proof inv as (la & lbl & er & opn).
  pose proof opn as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
  destruct (SplitWrites.split_writes psegsAS _ _ _ _ m m' mu wm mi mi') as (mx & first & last & mu1 & mu2 & mix).
  assert (w1:LK.slot_winA FB (FB+464) (FB+484)) by (left;unfold SA_DS_LOC,SA_DS_FKN;lia).
  assert (w2:LK.slot_winA FB (shadow_of FB+58) (shadow_of FB+61)) by (right;lia).
  pose proof (LK.slot_storeA LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
     ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)) as step.
  destruct (step F FB R d s m mx c sv lo mid _ _ ok top fake aligned len inv frame head w1 first mu1 mix)
    as (ix & fx & hx & p1).
  destruct (step F FB R d s mx m' c sv lo mid _ _ ok top fake aligned len ix fx hx w2 last mu2 mi')
    as (i' & f' & h' & p2).
  refine (conj i' (conj f' (conj h' (conj _ (ASpPresSA.presFA_trans AI _ _ m mx m' p1 p2))))).
  eapply rw_cells_transport;[exact cell|exact mu|exact wm|].
  pose proof (LK.slot_bandsA FB fake) as (fblo & fhi & slo & shi & cap & rest).
  pose proof ok as (_ & low & lengthStack & bound & _). unfold SA_DS_FRAME in top. unfold ARM_STACK_A in lengthStack.
  pose proof (@ATOP_lo rc) as alo. cbn [writes disjoint_from cells_size csize]. repeat split;try exact I;lia.
Qed.
