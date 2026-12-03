(*                      (                   ;                       TOP-PATH item RESET,            close the model
   hypotheses):                              , NEW AU text (no twin; the name is free in DUA, Both and DUAU).
   THE CLOSED AU RESET LAW: Theorem deflateReset_stmtA_closed : ZdStmt2A.deflateReset_stmtA, with no hypothesis left.
   ZdReset2A4.deflateReset_stmtA_ok (the Both route's AU twin of the ASan text) keeps two MODEL-level Section hypotheses;
   both are discharged here by PLACED DU model lemmas, model level, no walk:
   - DEQ_R14 by D17b/DU/Zd/ZdRows14U.deq_reset14_core: the same statement (ZdReset2A4's header: DEQ_R14 has
     deq_reset14_core's form "so that text discharges it as is");
   - RDI_R14 by D17b/DU/Zd/ZdRdiRkU.rdi_reset : DU/Zd/ZdRdiStmtU.RDI_RESET over Api14.deflateReset14_m; its premise
     rdi_r4 ds is ZdRepA's dsk_ranges4A ds /\ dsk_legalA ds /\ dsk_symA ds word for word (convertible).
   No address, no image fact. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2A ZdReset2A4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRows14U ZdRdiRkU.

Section C.
Context {rc : runConstT}.

Theorem deflateReset_stmtA_closed : ZdStmt2A.deflateReset_stmtA.
Proof.
  apply ZdReset2A4.deflateReset_stmtA_ok.
  - intros ds1 ds2 zc DQ L1 L2 L3 L4 HW.
    exact (ZdRows14U.deq_reset14_core ds1 ds2 zc DQ L1 L2 L3 L4 HW).
  - intros ds z R RD. exact (ZdRdiRkU.rdi_reset ds z R RD).
Qed.
End C.
