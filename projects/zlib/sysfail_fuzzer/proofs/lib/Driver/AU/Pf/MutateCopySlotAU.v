(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU MutateCopiedAU MutateHandleCopyAU DriverAstrCallsAU CoreCallsAU
  DriverAstrStreamLawsAU DriverAstrRetainedOriginAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LocalCursorA QueryStackAU A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
Import ListNotations. Local Open Scope Z_scope.
Section Slot.
Context {rc:runConstT}.
Lemma preserve F FB R dy s m0 my mx c p A k la lb er tab :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> 0<k ->
  MutateCopiedAU.restored F FB R dy s m0 my c p A k la lb er tab ->
  munch [(ac_s1 F+40,ac_s1 F+48)] my mx -> wmono psegsAUS my mx -> mem_inv psegsAUS mx ->
  MutateCopiedAU.restored F FB R dy s m0 mx c p A k la lb er tab.
Proof.
  intros ok top block count (old & opened & fake & prior) writes mono mi.
  pose proof opened as (vat & rel & wf & chain & _ & heap & _).
  pose proof ok as (_ & floor & depth & _).
  pose proof (QueryStackAU.v_belowA F (actx_okA_site F ok)) as vm_low.
  assert (vat':VAT psegsAUS mx (V_A F) c).
  { unfold VAT. eapply rw_cells_transport;[exact vat|exact writes|exact mono|]. rewrite vcells_size.
    cbn [disjoint_from fst snd]. unfold SAU_V_SIZE,VSIZE,SAU_DS_FRAME,ARM_STACK_A in *;intuition lia. }
  assert (wide:munch (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to F 0 (ac_s1 F+48)) my mx).
  { eapply munch_weaken;[|exact writes]. intros x away. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_writes_to outside fst snd] in *;intuition lia. }
  set (dz:=FilingModel.grant dy p (16+k)) in *.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.operand_open_to (MutateHandleCopyAU.fixed tab) HP AI
      (DriverAstrStreamLawsAU.fixed_frame tab) (DriverAstrStreamLawsAU.fixed_vm tab)
      ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell])
      F FB R dz dz s my mx c c 0 (ac_s1 F+48) ((p,A,16+k)::la) lb er ok top block opened fake
      ltac:(lia) ltac:(unfold SAU_DS_FRAME in top;lia)
      vat' rel wf eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl wide mono mi)
    as (inv & fake' & pres).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_chain_blocks_ofA _ _ _ _ chain) as mapping.
  change (p::map (fun b:aptrA*Z*Z=>fst (fst b)) la=p::map fst (d_arena dy)) in mapping. injection mapping as mapped.
  split.
  - eapply (DriverAstrRetainedOriginAU.keep (arm_ctxA F FB) R s my mx p A k la lb tab dy (pws c));[exact count| |exact heap|exact mapped|exact old| |exact mono].
    + exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)).
    + eapply munch_weaken;[|exact writes]. intros x away. change (outside [(A+16,A+16+k);(ac_lo F,ac_sp F)] x) in away.
      cbn [outside fst snd] in *;unfold SAU_DS_FRAME,ARM_STACK_A in top,depth;intuition lia.
  - split;[exact inv|]. split;[exact fake'|]. eapply MutateAllocationAU.C.presFA_trans23;eassumption.
Qed.
End Slot.
