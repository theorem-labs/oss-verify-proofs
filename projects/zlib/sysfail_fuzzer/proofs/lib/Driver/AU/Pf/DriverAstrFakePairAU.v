(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment SplitWrites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module LK := ArmLocalKitSA.
#[local] Abbreviation header FB m := (rw_cells psegsAUS m FB [C8 (wz SAU_DS_MAGIC);C8 (wz SAU_DS_DESC);C8 (wz SAU_DSL_STEP)]).
Definition writes FB := [(FB+464,FB+484);(shadow_of FB+58,shadow_of FB+61)].
Theorem store {rc:runConstT} F FB R d s c sv lo mid m m' (hw:word) :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  MemInvAc LR HP AI (arm_ctxA F FB) R d s m c -> dframeA F FB lo mid sv m -> header FB m ->
  rw_cells psegsAUS m (ac_s1 F+112) [C8 hw] ->
  munch (writes FB) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAc LR HP AI (arm_ctxA F FB) R d s m' c /\ dframeA F FB lo mid sv m' /\ header FB m' /\
  rw_cells psegsAUS m' (ac_s1 F+112) [C8 hw] /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
Proof.
  intros ok top fake len inv frame head cell mu wm mi'.
  pose proof (FrameAlignment.AU.arm_frame_aligned LR HP F FB R d s m c inv) as aligned.
  pose proof inv as (la & lbl & er & opn).
  pose proof opn as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & _).
  destruct (SplitWrites.split_writes psegsAUS _ _ _ _ m m' mu wm mi mi') as (mx & first & last & mu1 & mu2 & mix).
  assert (w1:LK.slot_winA FB (FB+464) (FB+484)) by (left;unfold SAU_DS_LOC,SAU_DS_FKN;lia).
  assert (w2:LK.slot_winA FB (shadow_of FB+58) (shadow_of FB+61)) by (right;lia).
  pose proof (LK.slot_storeA LR HP AI ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell]) ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])
     ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell]) ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell]) ltac:(first [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrCallsAU.operation_frame|OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.operation_cell])) as step.
  destruct (step F FB R d s m mx c sv lo mid _ _ ok top fake aligned len inv frame head w1 first mu1 mix)
    as (ix & fx & hx & p1).
  destruct (step F FB R d s mx m' c sv lo mid _ _ ok top fake aligned len ix fx hx w2 last mu2 mi')
    as (i' & f' & h' & p2).
  refine (conj i' (conj f' (conj h' (conj _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans AI _ _ m mx m' p1 p2))))).
  eapply rw_cells_transport;[exact cell|exact mu|exact wm|].
  pose proof (LK.slot_bandsA FB fake) as (fblo & fhi & slo & shi & cap & rest).
  pose proof ok as (_ & low & lengthStack & bound & _). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in lengthStack.
  pose proof (@ATOP_lo rc) as alo. cbn [writes disjoint_from cells_size csize]. repeat split;try exact I;lia.
Qed.
