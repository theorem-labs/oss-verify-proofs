(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_sn2 Printf_ref2r Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_vsnprintfG F_printf_ifaceG2 GzVprintfPfPrintfU.
Import ListNotations.
Open Scope Z_scope.

Lemma gzv_vsn9U : GzVprintfPfPrintfU.vsn9_stmtU.
Proof.
  unfold GzVprintfPfPrintfU.vsn9_stmtU. intros until canary. cbv zeta.
  intros E0 E1 E2 E3 DST BY HF P1 VAA AOK PP STAR NOG ST LO GLO SSP MI FRM HA0 HA Hn HD HDlo HDhi HVA VAHI.
  pose proof (Printf_sn2.printf_pieces2_length fmt args ps r PP) as LR.
  pose proof (F_printf_ifaceG2.printf_core1_at_2 fmt P1) as P1G.
  pose proof (F_printf_ifaceG2.printf_core_stmtG_2r fmt args
                (F_printf_ifaceG2.fp_calls2_nog (length fmt) fmt args NOG)) as PC2A.
  apply (F_vsnprintfG.vsnprintfG_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc m D n A VA junk fmt slots args
           (fun St OUT OUTFP => Printf_ref2r.printf_model2r OUT OUTFP fmt args) ps r lo canary
           E0 E1 E2 E3 DST BY HF P1G VAA AOK PC2A); try assumption.
  intros Q ms H. unfold Monad.implM in H.
  rewrite (Printf_ref2s.printf_model2r_sn_star fmt args ps r [] PP STAR) in H.
  cbn [app] in H. exact H.
Qed.
