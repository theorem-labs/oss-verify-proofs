(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A_copyCS A12_keepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA A_dcMidC A_dcBlit2A A_dcKit2C A_dcF A_dcF2 A_dcF3 A_dcF4 A_dcF5 A_dcTopC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.
Lemma stk_dc_okC : 0 < A_dcMidC.DC_STACK_C /\ A_dcMidC.DC_STACK_C + 224 <= ARM_STACK_A - 4096.
Proof. unfold A_dcMidC.DC_STACK_C, ARM_STACK_A. lia. Qed.
Lemma trs_dc_inC :
  Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; r] ATRACES_A) A_dcKit2C.dc_frasC ->
  incl A_dcTopC.TRS_DC ATRACES_A.
Proof.
  intros ROWS t Ht. unfold A_dcTopC.TRS_DC in Ht. apply in_map_iff in Ht as (r & <- & Hr).
  rewrite Forall_forall in ROWS. exact (ROWS r Hr).
Qed.
Section Inst.
  Context {rc : runConstT}.
  Hypothesis MCR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeR6a.asan_memcpy_run6aR.
  Hypothesis DEQ_DC14 : A_dcRepA.DEQ_DC14_rowA.
  Hypothesis RDI_DC14 : A_dcRepA.RDI_DC14_rowA.
  Hypothesis PH_DEQ : A_dcRepA.PH_DEQ_rowA.
  Theorem deflateCopy_AI : forall (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z)),
    A_copyCS.copy_call_stmtA AI RESV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.def_blksA A12_keepA.keep_def12A
      (fun hk st => Api14.deflateCopy14_m hk st) 5 AddrAS.f_deflateCopy A_dcMidC.DC_STACK_C A_dcTopC.TRS_DC.
  Proof.
    intros AI RESV.
    exact (A_dcTopC.deflateCopy_A AI RESV A_dcF.adcA_enter_ok (A_dcF5.adcA_ok_ok MCR) DEQ_DC14 RDI_DC14 PH_DEQ
             A_dcF4.adcA_fH_ok A_dcF4.adcA_fP_ok A_dcF4.adcA_fW_ok A_dcF4.adcA_fS_ok A_dcF4.adcA_fail_ok
             A_dcF4.adcA_fret_ok A_dcF2.adcA_h_ok A_dcF2.adcA_p_ok A_dcF2.adcA_w_ok A_dcF2.adcA_s0_ok
             (A_dcF3.adcA_sS_ok MCR)).
  Qed.
End Inst.
