(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadByteAU GzipBulkBufferedTurnAU
  GzipBulkEofTurnAU GzipBulkFetchTurnAU.
Local Open Scope Z_scope.
Module Byte:=GzipBulkReadByteAU. Module Loop:=GzipBulkReadLoopAU.
Module Cases:=GzReadLoopInvP. Module Call:=GzipBulkFetchCallAU.

Lemma short_buffer (acc:list Z) g :
  GzReadM.gz_rhinv g -> GzipGetcInvokeAU.conditions g ->
  (Cases.C_COPYD (1-Z.of_nat (length acc)) g \/ Cases.C_GZIPD (1-Z.of_nat (length acc)) g) -> False.
Proof.
  intros read [_ fresh] cases. pose proof (GzReadFuelSPf.size_bound g read) as size.
  pose proof (Z.le_min_l (1-Z.of_nat (length acc)) 4294967295) as bound.
  destruct cases as [(_ & _ & other & direct & _)|(_ & _ & other & direct & _)];
    apply other;apply (proj1 (fresh ltac:(lia))).
Qed.

Theorem run {rc:runConstT} resv D child :
  4368<=D -> GzStackDepthsSA.GZERROR_STACK_SA+Call.frame_size<=D ->
  0<child<=D-Call.frame_size -> child mod 8=0 ->
  GzipFetchIndexedAU.specification resv child -> Byte.service resv D.
Proof.
  intros depth deep fits aligned refill g f L R entry d st lb lib fk lo B p fb ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc enough layout placed parent pinned held mode cond bounded file.
  apply Loop.run.
  - eapply GzipBulkBufferedTurnAU.run;first [eassumption|lia].
  - eapply GzipBulkEofTurnAU.run;first [eassumption|lia].
  - eapply (GzipBulkFetchTurnAU.run resv D child);first [eassumption|lia].
  - intros fuel ih Rx m sx dx libx fx h acc ms width progress [_ resources] ticks direct.
    destruct resources as (_ & _ & current & _ & conditions & reader & _).
    exfalso;eapply (short_buffer acc h);[exact (proj1 (proj1 (proj2 (proj1 current)) reader))|exact conditions|now left].
  - intros fuel ih Rx m sx dx libx fx h acc ms width progress [_ resources] ticks direct.
    destruct resources as (_ & _ & current & _ & conditions & reader & _).
    exfalso;eapply (short_buffer acc h);[exact (proj1 (proj1 (proj2 (proj1 current)) reader))|exact conditions|now right].
Qed.
