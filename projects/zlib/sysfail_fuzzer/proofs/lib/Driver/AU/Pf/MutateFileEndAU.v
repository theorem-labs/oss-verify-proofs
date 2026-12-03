(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU MutateOutputWalkAU DriverAstrRetainedFileAU
    DriverAstrRetainedOutcomeAU DriverAstrRetainedPendingAU DriverAstrFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseSiteA DriverRuntimeKitA A_minvA ArmFrameKitSA SpillFrameAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Outcome := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRetainedOutcomeAU.
Section File.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation kill := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
Definition tree bit bs d := bindD (dsl_hput DslZlib.Lz kill (MutateModel.kind bit)
    (Some (DslZlibS.obj_of_kind (MutateModel.kind bit) bs)) (zlength bs)) (fun _=>retD DSL_OK) d.
Theorem run (close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) F FB R0 R (d0 d:DS) s m0 m c sv lo mid la lb er bit q bs
    (link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo (DriverAstrRetainedPendingAU.view bs q) HP AI (arm_ctxA F FB) R d s m c la lb er ->
  dinv d -> 0<zlength (d_prog d) -> dframeA F FB lo mid sv m -> dfkA FB m ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> ArmKitPA.mfSA 2 d0 d ->
  0<q<2^64 -> 0<=zlength bs<2^64 -> Forall (fun b=>0<=b<256) bs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> frm0 fc ->
  implMDA R (tree bit bs d) s (MutateAllocationAU.final F FB R0 d0 m0 sv)
     (MS (arm_regsSAU F FB (wz q) link (wz (ac_gp F)) (wz RATP_A)
       t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (MutateModel.kind bit)) (wz (V_A F)) (wz (zlength bs)) s9 s10 s11 t3 t4 t5 t6)
       fr (wz MutateOutputWalkAU.report_return) fc None m (seg_rom psegsAUS)).
Proof.
  intros ok top block count fp prior inv di prog df fake kept budget ptr size bytes runtime reserve ticks round.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ runtime) as [[_ [_ locale]] _].
  set (kind:=MutateModel.kind bit) in *. set (o:=DslZlibS.obj_of_kind kind bs).
  assert (object:(kind=DslZlib.K_RAW /\ o=ZO_raw bs) \/ (kind=DslZlib.K_ZBUF /\ o=ZO_zbuf bs)).
  { unfold kind,o,MutateModel.kind. destruct bit;[right|left];split;reflexivity. }
  set (ra:=wz MutateOutputWalkAU.insert_return).
  assert (even:bv_unsigned ra mod 2=0) by (vm_compute;reflexivity).
  apply MutateAllocationAU.C.implMDA_prefix23. unfold arm_regsSAU. eapply MutateOutputWalkAU.insert. apply ExecF.evtF_done.
  unfold tree. eapply MutateAllocationAU.C.implMDA_bindD23.
  - eapply (DriverAstrRetainedFileAU.call resv F FB R s d m c la lb er (Outcome.frame FB lo mid sv)
        kind q bs o ra t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F)) a4 a5 a6 a7 (wz FB) (wz (shadow_of FB))
        (wz FB) (wz q) (wz kind) (wz (V_A F)) (wz (zlength bs)) s9 s10 s11 t3 t4 t5 t6 fr fc close);
      first [exact ok|exact top|exact block|exact fp|exact inv|exact di|exact prog|exact df|exact ptr|exact size|exact object|
        exact bytes|exact locale|exact runtime|exact reserve|exact ticks|exact even|exact round|idtac].
    rewrite Outcome.frame_size by exact count. unfold SAU_DS_FRAME in top;lia.
  - intros slot dx sx rx ms (grow & post).
    pose proof (Outcome.from_file F FB d m lo mid sv ra (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB))
        (wz FB) (wz q) (wz kind) (wz (V_A F)) (wz (zlength bs)) s9 s10 s11 R d s m c la lb er
        kind bs o q slot dx sx rx ms ok block inv di (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj2 (vw_cur _ (di_wf _ di)))))
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_refl AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m) post)
      as (lr & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & cx & -> & fc0 & closed & frame & keep & progress & valid).
    cbn [snd] in closed,progress,valid.
    assert (fk:dfkA FB mx).
    { eapply (SpillFrameAU.dfkA_presSA AI F FB);[|exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ block)))|exact fake|exact keep].
      exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA _ HP AI F FB R d s m c la lb er ok inv)). }
    assert (ret:ret_pc ra=wz MutateOutputWalkAU.insert_return) by (apply bv_eq;vm_compute;reflexivity).
    rewrite ret. apply (MutateAllocationAU.C.implMDA_run23 rx _ (fun d:DS=>(DSL_OK,d)));[intros;reflexivity|].
    eapply MutateOutputWalkAU.finish. apply ExecF.evtF_done.
    eapply (DriverAstrFinishAU.post 27%N F FB R0 rx d0 dx sx m0 mx sv (2+GzCloseM.GZCLOSE_TICKS_S));
      first [exact fc0|solve [unfold DSL_OK;lia]|solve [exists cx;exact closed]|solve [exists lo,mid;exact frame]|exact fk|idtac].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact prior|exact grow].
    + eapply MutateAllocationAU.C.presFA_trans23;[exact kept|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact keep]. intros x rhs;now right.
    + eapply ArmKitPA.mf_transA;[exact budget|exact progress|lia|unfold GzCloseM.GZCLOSE_TICKS_S;lia].
    + unfold GzCloseM.GZCLOSE_TICKS_S;lia.
Qed.
End File.
