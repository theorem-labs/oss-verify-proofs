(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadStaticA GzipBulkBufferedTurnA
  GzipBulkEofTurnA GzipBulkFetchTurnA GzipBulkFileSelectedA GzipBulkDecompTurnA
  GzipFetchRegisteredA GzipDecompTraceA.
Local Open Scope Z_scope.
Local Notation io:=AddrAS.d_sc_io.

Theorem run {rc:runConstT} resv g n :
  0<n<=32768 -> GzipBulkReadStaticA.service resv 49040 g n.
Proof.
  intros extent f L R m d st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
    _ fuel layout parent pinned held mode conditions bounded file.
  assert (placed:GzipBulkReadDestinationA.placed m fk B io n) by now left.
  pose proof parent as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rows & _)].
  pose proof (GzipDecompTraceA.listed L rows) as decomp_row.
  pose proof (GzipFetchRegisteredA.call resv 48768 ltac:(vm_compute;repeat split;congruence)) as fetch.
  apply GzipBulkReadLoopA.run.
  - eapply GzipBulkBufferedTurnA.run;first [eassumption|lia].
  - eapply GzipBulkEofTurnA.run;first [eassumption|vm_compute;congruence].
  - eapply (GzipBulkFetchTurnA.run resv 49040 48768);first [eassumption|solve [vm_compute;repeat split;congruence]].
  - eapply GzipBulkFileSelectedA.turn;first [eassumption|now left|lia].
  - eapply (GzipBulkDecompTurnA.run resv 49040 48768);
      first [eassumption|solve [vm_compute;repeat split;congruence]].
Qed.
