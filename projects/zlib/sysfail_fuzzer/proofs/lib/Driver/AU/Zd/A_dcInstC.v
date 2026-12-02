(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_copyCS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A12_keepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdRdiDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqCopy14U ZdRdiCopy14U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcMidC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcBlit2A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcKit2C. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcF2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcF3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcF4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcF5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcTopC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Lemma stk_dc_okC : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcMidC.DC_STACK_C /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcMidC.DC_STACK_C + 224 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ARM_STACK_A - 4096.
Proof. unfold A_dcMidC.DC_STACK_C, ARM_STACK_A. lia. Qed.
Lemma trs_dc_inC :
  Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; r] OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ATRACES_A) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcKit2C.dc_frasC ->
  incl OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcTopC.TRS_DC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ATRACES_A.
Proof.
  intros ROWS t Ht. unfold A_dcTopC.TRS_DC in Ht. apply in_map_iff in Ht as (r & <- & Hr).
  rewrite Forall_forall in ROWS. exact (ROWS r Hr).
Qed.
Section Inst.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Hypothesis MCR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeR6a.asan_memcpy_run6aR.
  Theorem deflateCopy_AI : forall (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z)),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_copyCS.copy_call_stmtA AI RESV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A12_keepA.keep_def12A
      (fun hk st => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateCopy14_m hk st) 5 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateCopy OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcMidC.DC_STACK_C OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcTopC.TRS_DC.
  Proof.
    intros AI RESV.
    exact (A_dcTopC.deflateCopy_A AI RESV A_dcF.adcA_enter_ok (A_dcF5.adcA_ok_ok MCR)
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip
             A_dcF4.adcA_fH_ok A_dcF4.adcA_fP_ok A_dcF4.adcA_fW_ok A_dcF4.adcA_fS_ok A_dcF4.adcA_fail_ok
             A_dcF4.adcA_fret_ok A_dcF2.adcA_h_ok A_dcF2.adcA_p_ok A_dcF2.adcA_w_ok A_dcF2.adcA_s0_ok
             (A_dcF3.adcA_sS_ok MCR)).
  Qed.
End Inst.
Theorem deflateCopy_AI_closed {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} :
  forall (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface) (RESV : list (Z * Z)),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_copyCS.copy_call_stmtA AI RESV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.def_blksA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A12_keepA.keep_def12A
      (fun hk st => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Api14.deflateCopy14_m hk st) 5 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_deflateCopy OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcMidC.DC_STACK_C OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dcTopC.TRS_DC.
Proof.
  exact (@deflateCopy_AI rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok).
Qed.
