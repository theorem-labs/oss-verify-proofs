(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState GzipReadSmallCopyModel GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchCopyOrdinaryA GzipFetchCopyDiagnosticA
  GzipFetchFileObjectA GzipFetchResolvedA.
Import ListNotations. Local Open Scope Z_scope.
Module Copy:=GzipReadSmallCopyModel.
Local Notation sy d:=(DslZlibS.zt_sys (DState.d_t d)).
Theorem call {rc:runConstT} resv D :
  208+GzStackDepthsSA.GZERROR_STACK_SA<=D -> GzipFetchResolvedA.copy_service resv D.
Proof.
  intros depth L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc fuel
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr entry hand pinned enough addr mode empty how positive low bound file guard.
  change (32976<=D) in depth.
  destruct (GzipFetchFileObjectA.inputs L R st d lb lib fk m p g mode ltac:(lia) hand (proj1 (proj1 entry)))
    as (self & obj & bo & oo & original & nx & alloc & opened & _).
  destruct (GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0) as [[[r bytes] next] e] eqn:trace.
  assert (which:Copy.ordinary r e bytes \/ (r<0 /\ GzipReadFileErrorModel.report e bytes)).
  { unfold Copy.ordinary,GzipReadFileErrorModel.report.
    destruct (Z_le_dec 0 r), (Z.eq_dec e SysState.EAGAIN), bytes;intuition (lia || discriminate). }
  destruct which as [ord|[neg report]].
  - eapply GzipFetchCopyOrdinaryA.run;first [eassumption|lia].
  - eapply GzipFetchCopyDiagnosticA.run;eassumption.
Qed.
