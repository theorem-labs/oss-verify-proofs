(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrCompareAU CoreCallsAU
  SAU_ser_callS SAU_ser_callS_proof SerRawzSAU_proof SerBadSAU_proof SerKindsSAU_proof SerSlotxSAU_proof ObjectBranchesAU.

Section Driver.
Context {rc:runConstT}.
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation kind := (SAU_ser_callS.ser_stmtSAU LR HP AI).

Definition serialize := SAU_ser_callS.ser_callSAU_stmt ZSerDI.zser_defS ZSerDI.zser_infS
  ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI.

Local Ltac laws := first [DriverAstrCallsAU.note_laws
  |solve [intros m d ps LA LBL i o bs [obj _]; apply (LibRepA.ll_bytesA _ _ LibRepFullA.lib_lawsA_full _ _ _ _ _ _ _ _ obj)]].

Lemma raw : kind DslZlib.K_RAW SAU_ser_callS.ser_bytes_streamfSAU.
Proof. apply SerRawzSAU_proof.SER_RAW_siteSAU; laws. Qed.
Lemma zbuf : kind DslZlib.K_ZBUF SAU_ser_callS.ser_bytes_streamfSAU.
Proof. apply SerRawzSAU_proof.SER_ZBUF_siteSAU; laws. Qed.
Lemma refused : SAU_ser_callS.ser_bad_stmtSAU LR HP AI.
Proof. apply SerBadSAU_proof.ser_bad_siteSAU_gen; laws. Qed.

Lemma serialize_kinds
    (deflate : kind DslZlib.K_DEF (SAU_ser_callS.ser_def_streamfSAU ZSerDI.zser_defS))
    (inflate : kind DslZlib.K_INF (SAU_ser_callS.ser_inf_streamfSAU ZSerDI.zser_infS))
    (gzip : kind DslZlibS.K_GZ (SAU_ser_callS.ser_gz_streamfSAU ZSerS.ser_gzS))
    (descriptor : kind DslZlibS.K_FD (SAU_ser_callS.ser_fd_streamfSAU ZSerS.ser_fdS)) : serialize.
Proof.
  eapply SAU_ser_callS_proof.ser_callSAU. unfold SAU_ser_callS.ser_lawsSAU.
  refine (conj _ (conj _ (conj deflate (conj inflate (conj raw (conj zbuf (conj gzip (conj descriptor refused)))))))).
  - intros m d ps LA LBL [library _]. eapply SerKindsSAU_proof.LR_KINDS_lawSAU_ok;exact library.
  - intros m d ps LA LBL [library _]. eapply SerSlotxSAU_proof.lr_slotx_lawSAU_ok;exact library.
Qed.

Lemma object resv : serialize -> DriverAstrCompareAU.check resv 6%Z.
Proof.
  intro call. apply ObjectBranchesAU.V_obj_proofSAU;
    first [exact call|exact DriverAstrCompareAU.note|DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell].
Qed.
End Driver.
