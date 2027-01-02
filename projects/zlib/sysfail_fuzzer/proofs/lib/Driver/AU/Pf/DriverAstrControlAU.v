(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import NArith ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU DispatchSAU D_HEAD_proofSAU D_EPI_proofSAU AddrAUS op_name_siteSAU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S03_L SAU_S05_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU CoreCallsAU FakeHeapAU MemsetHeapAU SAU_S03_L_proof SAU_S05_J_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA FrameShadowA OperationTableA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require SmOcc4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Section Driver.
Context {rc:runConstT}.
Local Ltac laws := first [DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell].
Lemma live_head : SAU_S03_L.frag_L0_stmtSAU LR HP AI.
Proof. apply SAU_S03_L_proof.frag_L0_proofSAU;laws. Qed.
Lemma finished_head : SAU_S03_L.frag_L0x_stmtSAU LR HP AI.
Proof. apply SAU_S03_L_proof.frag_L0x_proofSAU. Qed.
Lemma join : SAU_S05_J.frag_J_stmtSAU LR HP AI.
Proof. apply SAU_S05_J_proof.frag_J_proofSAU;laws. Qed.
Lemma epilogue : DispatchSAU.D_EPI_stmtSAU LR HP AI.
Proof. apply D_EPI_proofSAU.D_EPI_SAU;
  first [laws|exact FrameAlignment.AU.fake_frame_aligned|exact FrameShadowA.mapped|exact FakeHeapAU.gzv_frel_SA|exact FakeHeapAU.gzv_fake_flag_SA|exact (MemsetHeapAU.rtms_heapA AI)]. Qed.
Lemma dispatch_head resv k : (k < 59)%N ->
  DispatchSAU.D_HEAD_stmtSAU resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI DriverRuntimeKitA.kit k.
Proof.
  apply D_HEAD_proofSAU.D_HEAD_SAU; first [laws|exact DriverAstrCallsAU.runtime|exact op_name_siteSAU_proof.A_dsl_op_name_SAU
    |rewrite AInstanceFSAU.AI_SA_E;exact SmOcc4A.stack_malloc_occ4_AHI
    |intros F R d st m (c & arena & library & err & _ & _ & _ & _ & _ & heap & _);
      exact (OperationTableA.from_heap _ _ _ _ _ _ heap)].
Qed.
End Driver.
