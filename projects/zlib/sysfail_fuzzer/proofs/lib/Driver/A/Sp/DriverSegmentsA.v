(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require CloseAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflateBlockModel DriverGzipFrames.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverScopedDispatchA DriverScopedOperationA DeflateBlockOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsModelA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRegistryA DriverStackDispatchA DriverSlotsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverCloseSiteA GzipInitializeA GzipInitNativeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipWriterCompressionA TeardownProofA.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DriverLoopModel SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA ZSerDI ZSerS DriverErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DriverLoopA RDriver_ifaceXSA
  LibRepFullA LocPin0InstSA kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AInstMapKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SfOcc6a AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA
  SA_S01_T_proof SA_S02_RK_proof SA_S03_L_proof SA_S05_J_proof SA_S06_VOP_proof
  SA_S07_U0_proof SA_S08_TD_proof SA_S08_TD_bodies SA_S09_EK_proof SA_S10_SREK_S0_proof
  SA_S10_SREK_proof SA_S11_X_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverOperationsA DriverDispatchA DriverAllocatorA DriverKillA DriverCompareA FrameShadowA
  LibRepA LawsGlueA LibLawsGlueA AciRowsSA A_vsiteA DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_V_stmts SA_S04_FL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require NativeSerializationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require OperationBindA.
Local Open Scope Z_scope.

Section Driver.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
  #[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
  #[local] Abbreviation kit := DriverRuntimeKitA.kit.
  #[local] Abbreviation step := (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io).
  #[local] Abbreviation kd := (ZArmsModelSA.ZKDA resv).
  #[local] Abbreviation ki := (ZArmsModelSA.ZKIA resv).
  #[local] Abbreviation kg := (ZArmsModelSA.ZKGA resv).
  #[local] Abbreviation sd := ZSerDI.zser_defS.
  #[local] Abbreviation si := ZSerDI.zser_infS.
  #[local] Abbreviation sg := ZSerS.ser_gzS.
  #[local] Abbreviation sf := ZSerS.ser_fdS.

  Let compress : CloseAsan.compress resv := GzipWriterCompressionA.remaining resv.
  Let gzip_close := CloseAsan.close resv compress (GzipInitializeA.initialize resv (GzipInitNativeA.initialize resv)).
  Variable remaining : DriverRegistryA.remaining resv compress (GzipInitializeA.initialize resv (GzipInitNativeA.initialize resv)).
  Let arms := DriverRegistryA.complete resv compress (GzipInitializeA.initialize resv (GzipInitNativeA.initialize resv)) remaining.
  Let object : DriverCompareA.check resv 6 := NativeSerializationA.object resv.
  Let snapshot : SA_V_stmts.V_snap_stmtSA resv step kd ki kg sd si sg sf LR HP AI := NativeSerializationA.snapshot resv.

  Local Ltac instance_law :=
    first [CoreCallsA.operation_runtime |CoreCallsA.operation_cell
      |exact (LibLawsGlueA.LR_FA_READY_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)
      |exact (LibLawsGlueA.LR_CLEAR_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)
      |exact (LawsGlueA.LR_EMPTY_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)
      |exact (LawsGlueA.LR_BEGIN_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)
      |exact (LawsGlueA.LR_STATICS_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)
      |exact (LawsGlueA.LR_HP_NONE_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full)
      |exact (proj2 (LawsGlueA.LR_HP_NONE_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full 0) eq_refl)
      |solve [rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity]
      |exact DriverAllocatorA.env_preserved |exact AInstMapKeepSA.AI_SA_mapkeep
      |exact DriverDispatchA.exit_kit_aci |exact DriverDispatchA.exit_kit_keep |solve [intros m K; exact (proj1 (DriverRuntimeKitA.original m K))] |exact FrameShadowA.mapped |rewrite AInstanceFSA.AI_SA_E; exact SfOcc6a.stack_free_occ6a_5
      |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeF6a.asan_memset_run6aF_ok |solve [pose proof DriverCloseDepthA.room; lia]
      |exact (DriverKillA.deflate resv) |exact (DriverKillA.inflate resv) |exact (DriverCloseSiteA.close resv gzip_close)
      |exact (DriverCompareA.compare resv object)|exact snapshot|apply A_vsiteA.vnote_siteA; first [CoreCallsA.operation_runtime|CoreCallsA.operation_cell]].

  Theorem driver_for_represented (scope:list (DslState.handle DslZlibS.zobj) -> Prop)
    (initial:forall d,SpinePureSA.slots_empty d -> scope (DState.d_h d))
    (keep:forall F R d st m, ArmStmtSA.MemInvA LR HP AI F R d st m -> ArmSpecSA.dinv d -> scope (DState.d_h d) -> DriverLoopModel.dspecT (DriverLoopModel.atT d)
      (DslRunD.frame_iterD ModelA.psa_so ModelA.set_so_psa (DslZlibDSA.zlib_targetSA resv step kd ki kg sd si sg sf))
      (DriverLoopModel.stT (fun dx=>scope (DState.d_h dx))))
    (frame:SA_S04_FL.frag_FLx_stmtSA_for resv step kd ki kg sd si sg sf LR HP AI kit
      (fun F SPE sv d=>SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (DState.d_t d)) /\ scope (DState.d_h d) /\
        SASpInv.unw_okSA F SPE sv /\ DriverSlotsA.slot F)) :
    DriverSlotsA.target true resv AI kit (DslZlibDSA.runD_zlibSA resv step kd ki kg sd si sg sf) (fun _ _ => True).
  Proof.
    eapply (DriverLoopA.target_for_represented_slots resv step kd ki kg sd si sg sf LR HP AI kit) with (slot_rule:=scope);
      try exact initial; try exact keep; try exact frame.
    - apply SA_S03_L_proof.frag_L0_proofSA; instance_law.
    - apply SA_S05_J_proof.frag_J_proofSA; instance_law.
    - apply SA_S06_VOP_proof.frag_VOP_proofSA; instance_law.
    - apply SA_S03_L_proof.frag_L0x_proofSA; instance_law.
    - apply SA_S07_U0_proof.frag_U0_proofSA; instance_law.
    - exact SA_S08_TD_proof.frag_TD_head_proofSA.
    - exact SA_S08_TD_proof.frag_TD_ohead_proofSA.
    - eapply TeardownProofA.frag_TD1_body_proofSA with (GZCLOSE_STACK_SA := DriverCloseDepthA.depth) (RESV := resv); instance_law.
    - exact SA_S08_TD_proof.frag_TD_itail_proofSA.
    - exact SA_S08_TD_proof.frag_TD_otail_proofSA.
    - eapply TeardownProofA.frag_TD2_body_proofSA with (GZCLOSE_STACK_SA := DriverCloseDepthA.depth) (RESV := resv); instance_law.
    - exact SA_S08_TD_proof.frag_TD2_tail_proofSA.
    - exact DriverDispatchA.exit_kit_keep.
    - apply SA_S09_EK_proof.frag_E0a_keep_proofSA; instance_law.
    - apply SA_S09_EK_proof.frag_E0_keep_proofSA; instance_law.
    - apply SA_S10_SREK_S0_proof.frag_S0_keep_proofSA; instance_law.
    - instance_law.
    - instance_law.
    - instance_law.
    - instance_law.
    - instance_law.
    - apply SA_S02_RK_proof.frag_R_keep_proofSA; instance_law.
    - apply SA_S10_SREK_proof.frag_RE_keep_proofSA; instance_law.
    - apply SA_S11_X_proof.frag_X_proofSA; instance_law.
    - apply SA_S01_T_proof.frag_T_keep_proofSA.
    - apply DriverErrno.independent.
  Qed.
  Theorem driver_for (scope:list (DslState.handle DslZlibS.zobj) -> Prop)
    (initial:forall d,SpinePureSA.slots_empty d -> scope (DState.d_h d))
    (keep:forall d,scope (DState.d_h d) -> DriverLoopModel.dspecT (DriverLoopModel.atT d)
      (DslRunD.frame_iterD ModelA.psa_so ModelA.set_so_psa (DslZlibDSA.zlib_targetSA resv step kd ki kg sd si sg sf))
      (DriverLoopModel.stT (fun dx=>scope (DState.d_h dx))))
    (frame:SA_S04_FL.frag_FLx_stmtSA_for resv step kd ki kg sd si sg sf LR HP AI kit
      (fun F SPE sv d=>SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (DState.d_t d)) /\ scope (DState.d_h d) /\
        SASpInv.unw_okSA F SPE sv /\ DriverSlotsA.slot F)) :
    DriverSlotsA.target true resv AI kit (DslZlibDSA.runD_zlibSA resv step kd ki kg sd si sg sf) (fun _ _ => True).
  Proof.
    apply (driver_for_represented scope initial); [|exact frame].
    intros F R d st m memory inv table;exact (keep d table).
  Qed.
  Theorem reached_blocks
    (params:DeflateBlockOperationA.at_dispatch resv 4%N)
    (other:forall k,(k<59)%N -> k<>4%N -> DriverScopedOperationA.at_dispatch resv DriverGzipFrames.slots k) :
    DriverSlotsA.target true resv AI kit (DslZlibDSA.runD_zlibSA resv step kd ki kg sd si sg sf) (fun _ _ => True).
  Proof.
    apply (driver_for_represented DeflateBlockModel.slots).
    - exact DeflateBlockModel.empty_slots.
    - intros F R d st m memory inv table.
      exact (DeflateBlockModel.reached_slots resv AddrAS.d_sc_io d inv
        (DeflateParamsModelA.at_memory F R d st m memory) table).
    - apply (DriverScopedDispatchA.frame resv DeflateBlockModel.slots).
      intros k valid. destruct (N.eq_dec k 4) as [->|different].
      + apply (DriverScopedOperationA.strengthen resv _ DeflateBlockModel.blocks).
        * intros hs table; exact (proj2 table).
        * exact params.
      + apply (DriverScopedOperationA.strengthen resv _ DriverGzipFrames.slots).
        * intros hs table; exact (proj1 table).
        * exact (other k valid different).
  Qed.
  Theorem driver :
    DriverSlotsA.target true resv AI kit (DslZlibDSA.runD_zlibSA resv step kd ki kg sd si sg sf) (fun _ _ => True).
  Proof.
    eapply driver_for with (scope:=fun _=>True).
    - intros;exact I.
    - intros d _ dx s _. apply DriverLoopModel.tall_true'.
    - pose proof (DriverStackDispatchA.frame resv arms) as frame.
      unfold SA_S04_FL.frag_FLx_stmtSA_for in frame |- *. intros.
      eapply frame;first [eassumption|tauto].
  Qed.
End Driver.
