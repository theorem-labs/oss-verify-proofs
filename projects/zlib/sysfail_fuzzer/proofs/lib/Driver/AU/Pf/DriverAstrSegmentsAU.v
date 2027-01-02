(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DriverLoopModel SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA ZSerDI ZSerS DriverErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DriverLoopA RDriver_ifaceXSAU
  LibRepFullA LocPin0InstSAU kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AInstanceIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SfOcc6a SmOcc6a AsanCalleeF6a AsanCalleeR6a CalleeSnp6aP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GlobalShadowAU MemsetHeapAU SAU_S01_TK_proof
  SAU_S02_RK_proof SAU_S03_L_proof SAU_S05_J_proof SAU_S06_VOP_proof
  SAU_S07_U0_proof SAU_S08_TD_proof SAU_S09_EK_proof SAU_S10_SREK_S0_proof
  SAU_S10_SREK_proof SAU_S11_X_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverSlotsA DriverRuntimeKitA DriverDispatchA DriverAllocatorA FrameShadowA
  LibRepA LawsGlueAU DriverCloseDepthA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts SAU_S01_TK SAU_S04_FL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require OperationBindAU.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require TeardownBodiesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrOperationsAU DriverAstrControlAU
  DriverAstrDispatchAU DriverAstrScopedDispatchAU DriverAstrScopedOperationAU DriverAstrCompareAU DriverAstrLoopAU DriverAstrRegistryAU
  DriverAstrTeardownAU DriverAstrObjectAU DriverAstrSnapshotAU DriverAstrSerializerStreamsAU
  DriverAstrSerializerGzipAU DriverAstrSerializerDescriptorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipFrames DeflateBlockModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateParamsModelA.
Section Driver.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
  #[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  #[local] Abbreviation kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
  #[local] Abbreviation step := (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io).
  #[local] Abbreviation kd := (ZArmsModelSA.ZKDA resv).
  #[local] Abbreviation ki := (ZArmsModelSA.ZKIA resv).
  #[local] Abbreviation kg := (ZArmsModelSA.ZKGA resv).
  #[local] Abbreviation sd := ZSerDI.zser_defS.
  #[local] Abbreviation si := ZSerDI.zser_infS.
  #[local] Abbreviation sg := ZSerS.ser_gzS.
  #[local] Abbreviation sf := ZSerS.ser_fdS.

  Variable remaining : DriverAstrRegistryAU.remaining resv.
  Let arms := DriverAstrRegistryAU.complete resv remaining.
  Let serializer := DriverAstrObjectAU.serialize_kinds DriverAstrSerializerStreamsAU.deflate
    DriverAstrSerializerStreamsAU.inflate DriverAstrSerializerGzipAU.gzip DriverAstrSerializerDescriptorAU.descriptor.
  Let object := DriverAstrObjectAU.object resv serializer.
  Let snapshot := DriverAstrSnapshotAU.snapshot resv serializer.
  Local Ltac instance_law :=
    first [DriverAstrCallsAU.operation_frame|solve [DriverAstrCallsAU.note_laws] |CoreCallsAU.operation_cell
      |exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_fa_readyA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
      |exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_clearA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
      |exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_kindsA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
      |exact (LawsGlueAU.LR_EMPTY_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
      |exact (LawsGlueAU.LR_BEGIN_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
      |exact (LawsGlueAU.LR_STATICS_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
      |exact (LawsGlueAU.LR_HP_NONE_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full)
      |exact (proj2 (LawsGlueAU.LR_HP_NONE_lawA_of _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full 0) eq_refl)
      |solve [rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity]
      |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverAllocatorA.env_preserved |exact AInstanceIshzSAU.AI_SA_free_ishz
      |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_aci |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep |solve [intros m K; exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original m K))] |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.FrameShadowA.mapped |rewrite AInstanceFSAU.AI_SA_E; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.SfOcc6a.stack_free_occ6a_5
      |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeSnp6aP.snprintf_run6a_proof |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
      |exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeF6a.asan_memset_run6aF_ok |solve [pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.room; lia]
      |exact (DriverAstrCompareAU.compare resv object)|exact snapshot|exact DriverAstrCompareAU.note
      |exact DriverAstrRepAU.statics|exact DriverAstrRepAU.empty|exact DriverAstrRepAU.ready].

  Theorem driver_for_represented (scope:list (DslState.handle DslZlibS.zobj) -> Prop)
    (initial:forall d,SpinePureSA.slots_empty d -> scope (DState.d_h d))
    (keep:forall F R d st m, ArmStmtSAU.MemInvA DriverAstrRepAU.rep HP AI F R d st m -> ArmSpecSA.dinv d -> scope (DState.d_h d) -> DriverLoopModel.dspecT (DriverLoopModel.atT d)
      (DslRunD.frame_iterD ModelA.psa_so ModelA.set_so_psa (DslZlibDSA.zlib_targetSA resv step kd ki kg sd si sg sf))
      (DriverLoopModel.stT (fun dx=>scope (DState.d_h dx))))
    (frame:SAU_S04_FL.frag_FLx_stmtSAU_for resv step kd ki kg sd si sg sf DriverAstrRepAU.rep HP AI kit
      (fun F SPE sv d=>SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (DState.d_t d)) /\ scope (DState.d_h d) /\
        SAUSpInv.unw_okSAU F SPE sv /\ DriverSlotsA.slot F)) :
    DriverSlotsA.target true resv AI kit (DslZlibDSA.runD_zlibSA resv step kd ki kg sd si sg sf) (fun _ _ => True).
  Proof.
    eapply (DriverAstrLoopAU.target_for_represented_slots resv step kd ki kg sd si sg sf LR HP AI kit) with (slot_rule:=scope);
      try exact initial; try exact keep; try exact frame.
    - exact DriverAstrControlAU.live_head.
    - exact DriverAstrControlAU.join.
    - apply SAU_S06_VOP_proof.SAU_S06_VOP_proof; instance_law.
    - exact DriverAstrControlAU.finished_head.
    - apply SAU_S07_U0_proof.frag_U0_proofSAU; instance_law.
    - exact SAU_S08_TD_proof.sau_TD_head.
    - exact SAU_S08_TD_proof.sau_TD_ohead.
    - exact (DriverAstrTeardownAU.first_body resv).
    - exact SAU_S08_TD_proof.sau_TD_itail.
    - exact SAU_S08_TD_proof.sau_TD_otail.
    - exact (DriverAstrTeardownAU.second_body resv).
    - exact SAU_S08_TD_proof.sau_TD2_tail.
    - exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep.
    - apply SAU_S09_EK_proof.frag_E0a_keep_proofSAU; instance_law.
    - apply SAU_S09_EK_proof.frag_E0_keep_proofSAU; instance_law.
    - apply SAU_S10_SREK_S0_proof.frag_S0_keep_proofSAU; instance_law.
    - instance_law.
    - instance_law.
    - instance_law.
    - instance_law.
    - instance_law.
    - apply SAU_S02_RK_proof.frag_R_keep_proofSAU; instance_law.
    - apply SAU_S10_SREK_proof.frag_RE_keep_proofSAU; instance_law.
    - apply SAU_S11_X_proof.frag_X_proofSAU; instance_law.
    - apply SAU_S01_TK_proof.frag_T_keep_proofSAU;
        first [rewrite AInstanceFSAU.AI_SA_E; exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.SmOcc6a.stack_malloc_occ6a_5
              |exact (MemsetHeapAU.rtms_heapA AI) |instance_law].
    - apply DriverErrno.independent.
  Qed.
  Theorem driver_for (scope:list (DslState.handle DslZlibS.zobj) -> Prop)
    (initial:forall d,SpinePureSA.slots_empty d -> scope (DState.d_h d))
    (keep:forall d,scope (DState.d_h d) -> DriverLoopModel.dspecT (DriverLoopModel.atT d)
      (DslRunD.frame_iterD ModelA.psa_so ModelA.set_so_psa (DslZlibDSA.zlib_targetSA resv step kd ki kg sd si sg sf))
      (DriverLoopModel.stT (fun dx=>scope (DState.d_h dx))))
    (frame:SAU_S04_FL.frag_FLx_stmtSAU_for resv step kd ki kg sd si sg sf DriverAstrRepAU.rep HP AI kit
      (fun F SPE sv d=>SysAbsentOk.sys_absent_ok (DslZlibS.zt_sys (DState.d_t d)) /\ scope (DState.d_h d) /\
        SAUSpInv.unw_okSAU F SPE sv /\ DriverSlotsA.slot F)) :
    DriverSlotsA.target true resv AI kit (DslZlibDSA.runD_zlibSA resv step kd ki kg sd si sg sf) (fun _ _ => True).
  Proof.
    apply (driver_for_represented scope initial); [|exact frame].
    intros F R d st m memory inv table;exact (keep d table).
  Qed.
  Theorem driver :
    DriverSlotsA.target true resv AI kit (DslZlibDSA.runD_zlibSA resv step kd ki kg sd si sg sf) (fun _ _ => True).
  Proof.
    eapply driver_for with (scope:=fun _=>True).
    - intros;exact I.
    - intros d _ dx s _. apply DriverLoopModel.tall_true'.
    - pose proof (DriverAstrDispatchAU.frame resv arms) as frame.
      unfold SAU_S04_FL.frag_FLx_stmtSAU_for in frame |- *. intros.
      eapply frame;first [eassumption|tauto].
  Qed.
  Theorem reached
    (operations:forall k,(k<59)%N -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots k) :
    DriverSlotsA.target true resv AI kit (DslZlibDSA.runD_zlibSA resv step kd ki kg sd si sg sf) (fun _ _ => True).
  Proof.
    apply (driver_for DriverGzipFrames.slots).
    - exact DriverGzipFrames.empty.
    - exact (DriverGzipFrames.at_head resv AddrAUS.d_sc_io).
    - exact (DriverAstrScopedDispatchAU.frame resv DriverGzipFrames.slots operations).
  Qed.

  Theorem reached_blocks
    (params:DriverAstrScopedOperationAU.at_dispatch resv DeflateBlockModel.blocks 4%N)
    (other:forall k,(k<59)%N -> k<>4%N -> DriverAstrScopedOperationAU.at_dispatch resv DriverGzipFrames.slots k) :
    DriverSlotsA.target true resv AI kit (DslZlibDSA.runD_zlibSA resv step kd ki kg sd si sg sf) (fun _ _ => True).
  Proof.
    apply (driver_for_represented DeflateBlockModel.slots).
    - exact DeflateBlockModel.empty_slots.
    - intros F R d st m memory inv table.
      apply DriverAstrRepAU.memory in memory as [ordinary string].
      exact (DeflateBlockModel.reached_slots resv AddrAUS.d_sc_io d inv
        (DeflateParamsModelA.at_memory F R d st m ordinary) table).
    - apply (DriverAstrScopedDispatchAU.frame resv DeflateBlockModel.slots).
      intros k valid. destruct (N.eq_dec k 4) as [->|different].
      + apply (DriverAstrScopedOperationAU.strengthen resv _ DeflateBlockModel.blocks).
        * intros hs table; exact (proj2 table).
        * exact params.
      + apply (DriverAstrScopedOperationAU.strengthen resv _ DriverGzipFrames.slots).
        * intros hs table; exact (proj1 table).
        * exact (other k valid different).
  Qed.
End Driver.
