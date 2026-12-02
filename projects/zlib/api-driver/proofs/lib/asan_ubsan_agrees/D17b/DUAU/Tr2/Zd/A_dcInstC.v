(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                    (ASan text md5 in                        ), made by                           with the rules                                 THE INSTANCE, no machine step of its own. The words of its three statements are the ASan text's; what differs is only where the names point: the Requires and whole paths are the Both texts' (      's walks                  , A_dcF2 .. A_dcF5 with the same lemma names,                   's asan_memcpy_run6aR, the both image's AddrAU.f_deflateCopy [           its value removed from this comment, symbol only], ARM_STACK_A and ATRACES_A of                      , AFREE_PC of                 ). The number 224 of stk_dc_okC is                       's STKD_OK word for word (read at its l.212). It stands on my                       Other comments are the ASan text's. *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): THE INSTANCE. A_dcTopC.deflateCopy_A with        's
   machine pieces (A_dcF .. A_dcF5): deflateCopy's whole call in A_copyCS.copy_call_stmtA form, modulo the one
   hypothesis        's memcpy-running pieces take (CalleeR6a.asan_memcpy_run6aR; the instance's
   AsanCalleeR6a.asan_memcpy_run6aR_ok). With the arm's two side conditions on A_defcopyA's DCOPY Section (STKD_OK,
   TRSD_IN) at STKD = DC_STACK_C, TRSD = TRS_DC.
   zlib 1.4 (                 , rewritten):
   - the model is Api14.deflateCopy14_m (was DeflateApi2.deflateCopy_m);
   - sixteen machine pieces (1.3.1: nine): the entry, the five grants' pieces, the failure path's six (deflateCopy's
     own five zfree calls, 1.3.1 called deflateEnd), the success tail. Only A_dcF3.adcA_sS_ok and A_dcF5.adcA_ok_ok
     take the memcpy hypothesis now (the entry no longer copies the z_stream);
   - TRS_DC is deflateCopy's own five zfree return addresses (A_dcKit2C.dc_frasC), which DslSpec/ArmStmtA.ATRACES_A
     does not list yet (its rows are deflateEnd's five): [trs_dc_inC] takes the five rows as a premise until that
     table has them (           , ask to s4);
   - the instance carries the copy's three rows (DEQ_DC14, RDI_DC14, PH_DEQ: A_dcRepA's DEQ_DC14_rowA /
     RDI_DC14_rowA / PH_DEQ_rowA, which are DU/Zd/ZdCopyClosedU's three rows word for word, so a taker passes the
     same three terms it passes to ZdCopyClosedU.copy_closed;                  ). *)
(*           (                      / DCOPY;                      ,                 ), the AU edition: the copy's three
   rows are no longer Section hypotheses. They close by the placed, image-free DU lemmas (                     , from
             's A 4b wiring): DEQ_DC14 = ZdDeqCopy14U.deqs_flip_dcpy14, RDI_DC14 = ZdRdiCopy14U.rdi_dcpy14,
   PH_DEQ = ZdDeqCopy14U.ph_of_deqs_flip (each one's type is A_dcRepA's row; Print Assumptions: closed under the global
   context). MCR (CalleeR6a.asan_memcpy_run6aR) stays the one Section hypothesis, until             's AMEMCPY closes it.
   The statements of stk_dc_okC, trs_dc_inC and deflateCopy_AI are unchanged. *)
(*           ed.2 (                     ; SUPERSEDES ed.1         , which nothing imports): ADDITIVE. After End Inst, a
   second closed form deflateCopy_AI_closed: the same statement with MCR discharged by the PLACED AU
   D6A/AsanCalleeR6a.asan_memcpy_run6aR_ok (                l.38, AMEMCPY R form). deflateCopy_AI, stk_dc_okC and trs_dc_inC are
   word for word ed.1's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateState Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeR6a.   (* ed.2: MCR's placed proof *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A12_keepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqCopy14U ZdRdiCopy14U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcMidC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcBlit2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKit2C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcF2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcF3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcF4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcF5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcTopC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** A_defcopyA's STKD_OK at DC_STACK_C *)
Lemma stk_dc_okC : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C + 224 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A - 4096.
Proof. unfold A_dcMidC.DC_STACK_C, ARM_STACK_A. lia. Qed.

(** A_defcopyA's TRSD_IN at TRS_DC, given that deflateCopy's five zfree traces are rows of ATRACES_A *)
Lemma trs_dc_inC :
  Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r] OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ATRACES_A) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcKit2C.dc_frasC ->
  incl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcTopC.TRS_DC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ATRACES_A.
Proof.
  intros ROWS t Ht. unfold A_dcTopC.TRS_DC in Ht. apply in_map_iff in Ht as (r & <- & Hr).
  rewrite Forall_forall in ROWS. exact (ROWS r Hr).
Qed.

Section Inst.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.

  Theorem deflateCopy_AI : forall (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z)),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copy_call_stmtA AI RESV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A12_keepA.keep_def12A
      (fun hk st => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateCopy14_m hk st) 5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcTopC.TRS_DC.
  Proof.
    intros AI RESV.
    exact (A_dcTopC.deflateCopy_A AI RESV A_dcF.adcA_enter_ok (A_dcF5.adcA_ok_ok MCR)
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqCopy14U.deqs_flip_dcpy14
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiCopy14U.rdi_dcpy14
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqCopy14U.ph_of_deqs_flip
             A_dcF4.adcA_fH_ok A_dcF4.adcA_fP_ok A_dcF4.adcA_fW_ok A_dcF4.adcA_fS_ok A_dcF4.adcA_fail_ok
             A_dcF4.adcA_fret_ok A_dcF2.adcA_h_ok A_dcF2.adcA_p_ok A_dcF2.adcA_w_ok A_dcF2.adcA_s0_ok
             (A_dcF3.adcA_sS_ok MCR)).
  Qed.
End Inst.

(** ed.2: deflateCopy_AI with its one premise MCR discharged by the placed AU memcpy proof *)
Theorem deflateCopy_AI_closed {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} :
  forall (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface) (RESV : list (Z * Z)),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copy_call_stmtA AI RESV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A12_keepA.keep_def12A
      (fun hk st => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateCopy14_m hk st) 5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcTopC.TRS_DC.
Proof.
  exact (@deflateCopy_AI rc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok).
Qed.
