(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipReadFileErrorModel GzipReadSmallCopyModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchResolvedAU GzipCopyObjectAU GzipCopyFetchOrdinaryAU GzipCopyFetchDiagnosticAU.
Import ListNotations. Local Open Scope Z_scope.
Theorem call {rc:runConstT} resv D :
  320+GzStackDepthsSA.GZERROR_STACK_SA<=D -> GzipFetchResolvedAU.copy_service resv D.
Proof.
  intros depth L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc fuel
     t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr pre hand pin enough addr mode empty copy positive _ bound file guard.
  destruct (GzipCopyObjectAU.inputs L R st d lb lib fk m p g mode ltac:(lia) hand (proj1 (proj1 pre)))
    as (self & obj & bo & oo & old & nx & allocation & opened & _).
  destruct (GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (DslZlibS.zt_sys (DState.d_t d)) 0)
       as [[[r bytes] next] er] eqn:trace.
  assert (split_result:GzipReadSmallCopyModel.ordinary r er bytes \/ (r<0 /\ GzipReadFileErrorModel.report er bytes)).
  { unfold GzipReadSmallCopyModel.ordinary,GzipReadFileErrorModel.report.
    destruct (Z_lt_ge_dec r 0), (Z.eq_dec er SysState.EAGAIN), bytes;intuition (congruence || lia). }
  destruct split_result as [ordinary|[failed reports]].
  - eapply GzipCopyFetchOrdinaryAU.run;first [eassumption|change (320+32768<=D) in depth;lia].
  - eapply GzipCopyFetchDiagnosticAU.run;eassumption.
Qed.
