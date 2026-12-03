(* SPDX-License-Identifier: MIT *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ARecycleS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ADorecS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ASysUnmapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_adorec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_adorecB. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_adorecE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ADorecC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_alcd. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_aqcr. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_alda. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require F_aqcrs.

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
