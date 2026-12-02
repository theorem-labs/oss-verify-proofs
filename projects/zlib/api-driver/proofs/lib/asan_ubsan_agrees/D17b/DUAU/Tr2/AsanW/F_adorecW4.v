(*                      (                        , owner; split                                ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_adorecW4.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                 (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* mmap-port (           W4 closed by mmap-port): W4, Quarantine::DoRecycle, in r6's form (ARecycleS.dorec_stmtA), from
   its walk (a) F_adorec, the bridges (b) F_adorecB, (e) F_adorecE,           's (c) ADorecC and (d) ADorecD, and the
   callees in r6's form: W5p F_aqcr, W6 F_alcd, W5s F_aqcrs, W8 F_alda. Open premises: W7 (ReturnToAllocator,
   rta_stmtA, W6's callee) and the two syscall contracts W8 calls (ASysUnmapS.unm_stmtA / rel_stmtA). NEW. *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARecycleS ADorecS ASysUnmapS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_adorec F_adorecB F_adorecE ADorecC F_alcd F_aqcr F_alda F_aqcrs.

Section CANSEC1. Context {rc : runConstT}.

Theorem dorec_closed : ARecycleS.rta_stmtA -> ASysUnmapS.unm_stmtA -> ASysUnmapS.rel_stmtA -> ARecycleS.dorec_stmtA.
Proof.
  intros RTA UNM REL.
  pose proof (F_alcd.lcd_spec RTA) as LCD.
  pose proof (F_alda.lda_spec UNM REL) as LDA.
  exact (F_adorec.dorec_spec2 F_adorecE.drec_hiframe (F_adorecB.prim_step (F_aqcr.qcrp_spec LCD))
           (F_adorecB.batch_step LCD) (ADorecC.sec_step (F_aqcrs.qcrs_spec LDA))).
Qed.

End CANSEC1.
