(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Frame Step InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Startup_B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
Import ListNotations. Open Scope Z_scope.

Lemma range_bytes segs m lo hi a (n:nat):
  stk segs m lo hi -> lo<=a -> a+Z.of_nat n<=hi ->
  exists bs,rw_cells segs m a [CB n bs].
Proof.
  intros ST LO HI.
  destruct (stk_split segs m lo (a+Z.of_nat n) hi ST ltac:(lia)) as [T _].
  destruct (stk_carve segs m lo (a+Z.of_nat n) n T ltac:(lia)) as [_ [bs RW]].
  exists bs. now replace (a+Z.of_nat n-Z.of_nat n) with a in RW by lia.
Qed.

Lemma range_word segs m lo hi a:
  stk segs m lo hi -> lo<=a -> a+8<=hi -> exists w,rw_cells segs m a [C8 w].
Proof.
  intros ST LO HI. destruct (range_bytes segs m lo hi a 8 ST LO HI) as [bs RW].
  pose proof (proj1 (proj1 (proj1 RW))) as L. change (length bs=8%nat) in L.
  exists (le_bytes_to_word bs). eapply rw_cells_recast;[exact RW|cbn;tauto| |reflexivity].
  cbn [cells_bytes cbytes]. now rewrite Startup_B.le8_le_bytes_to_word.
Qed.

Lemma range_header segs m lo hi a:
  stk segs m lo hi -> lo<=a -> a+24<=hi ->
  exists w0 w1 w2,rw_cells segs m a [C8 w0;C8 w1;C8 w2].
Proof.
  intros ST LO HI.
  destruct (range_word segs m lo hi a ST LO ltac:(lia)) as [w0 R0].
  destruct (range_word segs m lo hi (a+8) ST ltac:(lia) ltac:(lia)) as [w1 R1].
  destruct (range_word segs m lo hi (a+16) ST ltac:(lia) ltac:(lia)) as [w2 R2].
  exists w0,w1,w2. apply (proj2 (ABytes.rw_cells_app segs m a [C8 w0] [C8 w1;C8 w2])).
  split;[exact R0|]. change (rw_cells segs m (a+8) ([C8 w1]++[C8 w2])).
  apply ABytes.rw_cells_app. split;[exact R1|]. change (rw_cells segs m (a+8+8) [C8 w2]).
  now replace (a+8+8) with (a+16) by lia.
Qed.

Lemma shadow_bytes segs m lo hi a:
  stk segs m lo hi -> lo<=a -> a+8<=hi ->
  exists b0 b1 b2 b3 b4 b5 b6 b7,rw_cells segs m a [C1 b0;C1 b1;C1 b2;C1 b3;C1 b4;C1 b5;C1 b6;C1 b7].
Proof.
  intros ST LO HI. destruct (range_bytes segs m lo hi a 8 ST LO HI) as [bs RW].
  pose proof (proj1 (proj1 (proj1 RW))) as L. change (length bs=8%nat) in L.
  do 8 (destruct bs as [|?b bs];[discriminate|]). destruct bs;[|discriminate].
  do 8 eexists. eapply rw_cells_recast;[exact RW|cbn;tauto|reflexivity|reflexivity].
Qed.
