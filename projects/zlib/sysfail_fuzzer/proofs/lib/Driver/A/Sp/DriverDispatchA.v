(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS DriverInvariant.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_S04_FL SA_S04_FL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA SysOkInstDA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA ExitKitSA DispatchSA
  D_EPI_proofSA D_HEAD_proofSA D_DISPATCH_proofSA op_name_siteSA_proof LocPin0InstSA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverOperationsA DpreMinvA GzRhinvCA AciRowsSA FrameShadowA EkitPresAS LibRepA OperationTableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require SmOcc4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require OperationBindA.
Local Open Scope Z_scope.
Section Dispatch.
  Context {rc : runConstT}.
  Local Notation LR := LibRepFullA.librepFullA.
  Local Notation HP := LibRepA.hpA.
  Local Notation AI := AInstanceFSA.AI_SA.
  Local Notation kit := DriverRuntimeKitA.kit.

  Lemma exit_kit_aci : EkitPresAS.EKIT_ACI_SA AI.
  Proof.
    intros a H. rewrite AInstanceFSA.AI_SA_aci.
    unfold EkitPresAS.ekit_addrSA, ExitKitSA.exit_cell_addrSA, ExitKitSA.locale_tlsSA in H.
    repeat match type of H with _ \/ _ => destruct H as [H|H] end;
      apply (AciRowsSA.covb_in_ranges _ _ _ _ H); vm_compute; reflexivity.
  Qed.

  Local Lemma locale_keep : DispatchSA.EXIT_KIT_KEEP_lawA AI LocPin0InstSA.exit_kitSA0.
  Proof.
    apply LocPin0InstSA.EXIT_KIT_KEEP_lawSA0_inst; [exact exit_kit_aci|].
    rewrite AInstanceFSA.AI_SA_aci. apply AciRowsSA.covb_ok. vm_compute. reflexivity.
  Qed.

  Lemma exit_kit_keep : DispatchSA.EXIT_KIT_KEEP_lawA AI kit.
  Proof.
    intros F W m m' K P G. apply (DriverRuntimeKitA.extend_arm F W m m' K P).
    exact (locale_keep F W m m' (DriverRuntimeKitA.original _ K) P G).
  Qed.

  Lemma epilogue : DispatchSA.D_EPI_stmtSA LR HP AI.
  Proof. apply D_EPI_proofSA.D_EPI_SA; first [CoreCallsA.operation_runtime
         |exact FrameAlignment.A.fake_frame_aligned |exact FrameShadowA.mapped]. Qed.

  Variable resv : list (Z * Z).
  Local Notation step := (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io).
  Local Notation killD := (ZArmsModelSA.ZKDA resv).
  Local Notation killI := (ZArmsModelSA.ZKIA resv).
  Local Notation killG := (ZArmsModelSA.ZKGA resv).
  Lemma head k : (k < 59)%N ->
    DispatchSA.D_HEAD_stmtSA resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
      ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit k.
  Proof.
    apply D_HEAD_proofSA.D_HEAD_SA; first [CoreCallsA.operation_frame |exact CoreCallsA.note_call
      |exact op_name_siteSA_proof.A_dsl_op_name_SA
      |rewrite AInstanceFSA.AI_SA_E; exact SmOcc4A.stack_malloc_occ4_AHI
      |intros F RNG d st m (c & la & lb & er & _ & _ & _ & _ & _ & heap & _);
       exact (OperationTableA.from_heap _ _ _ _ _ _ heap)].
  Qed.
  Theorem dispatch
    (arms : forall k, (k < 59)%N -> DriverOperationsA.operation resv k) :
    forall k, (k < 59)%N ->
      DispatchSA.dsl_step_call_stmtSA resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
        ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit k.
  Proof. apply D_DISPATCH_proofSA.D_DISPATCH_SA; [exact exit_kit_keep|exact head|exact epilogue|exact arms]. Qed.
  Theorem frame
    (arms : forall k, (k < 59)%N -> DriverOperationsA.operation resv k) :
    SA_S04_FL.frag_FLx_stmtSA resv step killD killI killG ZSerDI.zser_defS ZSerDI.zser_infS
      ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI kit.
  Proof.
    apply SA_S04_FL_proof.frag_FLx_proofSA; first [CoreCallsA.operation_frame | CoreCallsA.operation_cell
      |exact (dispatch arms) |apply DriverInvariant.preserves |exact exit_kit_keep
      |apply DpreMinvA.dpre_of_minvSA; exact GzRhinvCA.gz_rhinv_model_CA
      |apply SysOkInstDA.sysok_keep59A_inst].
  Qed.
End Dispatch.
