(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS DriverInvariant.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S04_FL SAU_S04_FL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA SysOkInstDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU ExitKitSAU DispatchSAU
  D_EPI_proofSAU D_HEAD_proofSAU D_DISPATCH_proofSAU op_name_siteSAU_proof LocPin0InstSAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverOperationsA DpreMinvA GzRhinvCAU FrameShadowA EkitPresAS LibRepA OperationTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmOcc4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GlobalShadowAU FakeHeapAU MemsetHeapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require OperationBindAU.
Local Open Scope Z_scope.
Section Dispatch.
  Context {rc : runConstT}.
  Local Notation LR := LibRepFullA.librepFullA.
  Local Notation HP := LibRepA.hpA.
  Local Notation AI := AInstanceFSAU.AI_SA.
  Local Notation kit := DriverRuntimeKitA.kit.

  Lemma exit_kit_aci : EkitPresAS.EKIT_ACI_SAU AI.
  Proof.
    intros a H. rewrite AInstanceFSAU.AI_SA_aci.
    unfold EkitPresAS.ekit_addrSAU, ExitKitSAU.exit_cell_addrSAU, ExitKitSAU.locale_tlsSAU in H.
    repeat match type of H with _ \/ _ => destruct H as [H|H] end;
      apply (GlobalShadowAU.covb_in_ranges _ _ _ _ H); vm_compute; reflexivity.
  Qed.

  Local Lemma locale_keep : DispatchSAU.EXIT_KIT_KEEP_lawA AI LocPin0InstSAU.exit_kitSAU0.
  Proof.
    apply LocPin0InstSAU.EXIT_KIT_KEEP_lawSAU0_inst; [exact exit_kit_aci|].
    rewrite AInstanceFSAU.AI_SA_aci. apply GlobalShadowAU.covb_ok. vm_compute. reflexivity.
  Qed.

  Lemma exit_kit_keep : DispatchSAU.EXIT_KIT_KEEP_lawA AI kit.
  Proof.
    intros F W m m' K P G. apply (DriverRuntimeKitA.extend_arm F W m m' K P).
    exact (locale_keep F W m m' (DriverRuntimeKitA.original _ K) P G).
  Qed.

  Lemma epilogue : DispatchSAU.D_EPI_stmtSAU LR HP AI.
  Proof. apply D_EPI_proofSAU.D_EPI_SAU; first [CoreCallsAU.operation_frame |exact FakeHeapAU.gzv_frel_SA |exact FakeHeapAU.gzv_fake_flag_SA |exact (MemsetHeapAU.rtms_heapA AI)
         |exact FrameAlignment.AU.fake_frame_aligned |exact FrameShadowA.mapped]. Qed.

  Variable resv : list (Z * Z).
  Local Notation step := (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io).
  Local Notation killD := (ZArmsModelSA.ZKDA resv).
  Local Notation killI := (ZArmsModelSA.ZKIA resv).
  Local Notation killG := (ZArmsModelSA.ZKGA resv).
  Lemma head k : (k < 59)%N ->
    DispatchSAU.D_HEAD_stmtSAU resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
      ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit k.
  Proof.
    apply D_HEAD_proofSAU.D_HEAD_SAU; first [CoreCallsAU.operation_frame |exact CoreCallsAU.note_runtime_call
      |exact op_name_siteSAU_proof.A_dsl_op_name_SAU
      |rewrite AInstanceFSAU.AI_SA_E; exact SmOcc4A.stack_malloc_occ4_AHI
      |intros F RNG d st m (c & la & lb & er & _ & _ & _ & _ & _ & heap & _);
       exact (OperationTableA.from_heap _ _ _ _ _ _ heap)].
  Qed.
  Theorem dispatch
    (arms : forall k, (k < 59)%N -> DriverOperationsA.operation resv k) :
    forall k, (k < 59)%N ->
      DispatchSAU.dsl_step_call_stmtSAU resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
        ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit k.
  Proof. apply D_DISPATCH_proofSAU.D_DISPATCH_SAU; [exact exit_kit_keep|exact head|exact epilogue|exact arms]. Qed.
  Theorem frame
    (arms : forall k, (k < 59)%N -> DriverOperationsA.operation resv k) :
    SAU_S04_FL.frag_FLx_stmtSAU resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
      ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit.
  Proof.
    apply SAU_S04_FL_proof.frag_FLx_proofSAU; first [CoreCallsAU.operation_frame | CoreCallsAU.operation_cell
      |exact (dispatch arms) |apply DriverInvariant.preserves |exact exit_kit_keep
      |apply DpreMinvA.dpre_of_minvSA; exact GzRhinvCAU.gz_rhinv_model_CA
      |apply SysOkInstDA.sysok_keep59A_inst].
  Qed.
End Dispatch.
