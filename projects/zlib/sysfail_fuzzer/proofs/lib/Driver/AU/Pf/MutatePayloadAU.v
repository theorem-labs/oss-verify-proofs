(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU MutateCopiedAU MutateReturnFrameAU
    DriverAstrRetainedCopyStateAU DriverAstrRetainedCopyViewAU DriverAstrRetainedPendingAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameKitSA SpillFrameAU StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Payload.
Context {rc:runConstT}.
Lemma file F FB sv R dy s m0 my m c p A k la lb er tab bit mode n bs :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> 0<k ->
  MutateCopiedAU.restored F FB R dy s m0 my c p A k la lb er tab ->
  MutateReturnFrameAU.locals F FB sv my bit mode n -> rw_cells psegsAUS my (ac_s1 F+40) [C8 (wz (A+16))] ->
  munch [(A+16,A+16+k)] my m -> wmono psegsAUS my m -> mem_inv psegsAUS m ->
  zlength bs=k -> bytes_at psegsAUS m (A+16) (to_bytes bs) ->
  let dz:=FilingModel.grant dy p (16+k) in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo (DriverAstrRetainedPendingAU.view bs (A+16)) HP AI (arm_ctxA F FB) R dz s m c ((p,A,16+k)::la) lb er /\
  MutateReturnFrameAU.locals F FB sv m bit mode n /\ rw_cells psegsAUS m (ac_s1 F+40) [C8 (wz (A+16))] /\
  dfkA FB m /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m.
Proof.
  intros ok top block pos (old & inv & fake & kept) locals slot mu wm mi size data dz.
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ok block)) as site.
  pose proof ok as (_ & low & depth & ceiling & _). unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth.
  pose proof inv as (_ & _ & _ & _ & _ & heap & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry (arm_ctxA F FB) R s my p A la lb k pos heap) as (_ & _ & _ & _ & _ & below & _).
  assert (writes:munch [(A+16,A+16+k);(ac_s1 F-4096,ac_s1 F)] my m).
  { intros x [no _]. apply mu;exact (conj no I). }
  destruct (DriverAstrRetainedCopyStateAU.keep (arm_ctxA F FB) R s dz dy my m c p A k (ac_s1 F) la lb er tab pos site
    ltac:(change (ac_lo F+4096<=ac_s1 F);lia) ltac:(change (ac_s1 F<=ac_sp F);lia)
    inv old eq_refl eq_refl eq_refl eq_refl writes wm mi) as (old' & cur & pres).
  pose proof cur as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack & _).
  split.
  - pose proof (DriverAstrRetainedCopyViewAU.before_insertion (arm_ctxA F FB) R dy dz s m c p A bs la lb er tab) as file. rewrite size in file.
    apply file;first [exact pos|exact cur|exact old'|exact data|reflexivity].
  - split.
    + eapply (MutateReturnFrameAU.preserve F FB sv my m bit mode n _ ok top locals mu wm stack).
      intros a z high. cbn [disjoint_from fst snd];intuition lia.
    + split.
      * eapply rw_cells_transport;[exact slot|exact mu|exact wm|]. cbn [disjoint_from fst snd];intuition lia.
      * split.
        -- eapply (SpillFrameAU.dfkA_presSA AI F FB);[|exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block)))|exact fake|].
           ++ exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA _ HP AI F FB R dz s my c ((p,A,16+k)::la) lb er ok inv)).
           ++ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres]. intros a [].
        -- eapply MutateAllocationAU.C.presFA_trans23;[exact kept|].
           eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pres]. intros a [].
Qed.
End Payload.
