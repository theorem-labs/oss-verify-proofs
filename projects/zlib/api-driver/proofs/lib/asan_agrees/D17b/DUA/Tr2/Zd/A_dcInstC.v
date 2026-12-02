(*              (               ),           , edition r0 over                                                          (round o15's bytes, the twin
                            ), placed by              (via                 ): THE deflateCopy CALL's FILL at the no-patch
   ASan image. A_defcopyA (the patched arm 12's kit) is RED in o15 (a missing library, A_tr_CA) and leaves; this text
   needed only ONE name of it, keep_defA, whose body is word for word arm 12's top's A12_keepA.keep_def12A (          the
   copy keeps gzhead, status, wrap, gzindex). ONLY CHANGE: `A_defcopyA.keep_defA` -> `A12_keepA.keep_def12A` (1x) and
   `A_defcopyA` -> `A12_keepA` in the Require line (1x); base lines 24, 54. A12_keepA's cone holds no deflateCopy
   layer-C text (no cycle). No statement of arm 12's top changes; this text's statements change only in the keep
   predicate's NAME (the same body). Comments that name A_defcopyA are kept as they were. *)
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
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateState Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_copyCS A12_keepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqU ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA A_dcMidC A_dcBlit2A A_dcKit2C A_dcF A_dcF2 A_dcF3 A_dcF4 A_dcF5 A_dcTopC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** A_defcopyA's STKD_OK at DC_STACK_C *)
Lemma stk_dc_okC : 0 < A_dcMidC.DC_STACK_C /\ A_dcMidC.DC_STACK_C + 224 <= ARM_STACK_A - 4096.
Proof. unfold A_dcMidC.DC_STACK_C, ARM_STACK_A. lia. Qed.

(** A_defcopyA's TRSD_IN at TRS_DC, given that deflateCopy's five zfree traces are rows of ATRACES_A *)
Lemma trs_dc_inC :
  Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; r] ATRACES_A) A_dcKit2C.dc_frasC ->
  incl A_dcTopC.TRS_DC ATRACES_A.
Proof.
  intros ROWS t Ht. unfold A_dcTopC.TRS_DC in Ht. apply in_map_iff in Ht as (r & <- & Hr).
  rewrite Forall_forall in ROWS. exact (ROWS r Hr).
Qed.

Section Inst.
  Context {rc : runConstT}.
  Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.
  Hypothesis DEQ_DC14 : A_dcRepA.DEQ_DC14_rowA.
  Hypothesis RDI_DC14 : A_dcRepA.RDI_DC14_rowA.
  Hypothesis PH_DEQ : A_dcRepA.PH_DEQ_rowA.

  Theorem deflateCopy_AI : forall (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface)
      (RESV : list (Z * Z)),
    A_copyCS.copy_call_stmtA AI RESV ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A
      (fun hk st => Api14.deflateCopy14_m hk st) 5 AddrA.f_deflateCopy A_dcMidC.DC_STACK_C A_dcTopC.TRS_DC.
  Proof.
    intros AI RESV.
    exact (A_dcTopC.deflateCopy_A AI RESV A_dcF.adcA_enter_ok (A_dcF5.adcA_ok_ok MCR) DEQ_DC14 RDI_DC14 PH_DEQ
             A_dcF4.adcA_fH_ok A_dcF4.adcA_fP_ok A_dcF4.adcA_fW_ok A_dcF4.adcA_fS_ok A_dcF4.adcA_fail_ok
             A_dcF4.adcA_fret_ok A_dcF2.adcA_h_ok A_dcF2.adcA_p_ok A_dcF2.adcA_w_ok A_dcF2.adcA_s0_ok
             (A_dcF3.adcA_sS_ok MCR)).
  Qed.
End Inst.
