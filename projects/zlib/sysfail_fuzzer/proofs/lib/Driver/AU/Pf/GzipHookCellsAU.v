(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.

Lemma hook_words : forall (m : mem) p j, rw_cells psegsAUS m (p + 200) [CB 24 j] ->
  exists a b c, rw_cells psegsAUS m (p + 200) [C8 a] /\ rw_cells psegsAUS m (p + 208) [C8 b]
                /\ rw_cells psegsAUS m (p + 216) [C8 c].
Proof.
  intros m p j H. destruct (ABytes.u64arr_of_CB m (p + 200) 3 j H) as [U L].
  destruct (ABytes.words_of_bytes j) as [|a [|b [|c [|d ws]]]]; cbn in L; try lia.
  assert (C : rw_cells psegsAUS m (p + 200) [C8 a; C8 b; C8 c]).
  { destruct U as [B W]. split; [split; [cbn; tauto | exact B] | exact W]. }
  exists a,b,c. split.
  { replace (p + 200) with ((p + 200) + 0) by lia. exact (GzqRepCellsP.rw_cells_slice psegsAUS m (p + 200) _ 0 1 C). }
  split.
  - replace (p + 208) with ((p + 200) + 8) by lia. exact (GzqRepCellsP.rw_cells_slice psegsAUS m (p + 200) _ 1 1 C).
  - replace (p + 216) with ((p + 200) + 16) by lia. exact (GzqRepCellsP.rw_cells_slice psegsAUS m (p + 200) _ 2 1 C).
Qed.

Lemma hook_join : forall (m : mem) p a b c,
  rw_cells psegsAUS m (p + 200) [C8 a] -> rw_cells psegsAUS m (p + 208) [C8 b] ->
  rw_cells psegsAUS m (p + 216) [C8 c] -> rw_cells psegsAUS m (p + 200) [C8 a; C8 b; C8 c].
Proof.
  intros m p a b c A B C.
  apply (proj2 (Malloc_ifaceP.rw_cells_app _ _ _ [C8 a] [C8 b; C8 c])). split; [exact A|].
  change (p + 200 + Z.of_nat (cells_size [C8 a])) with (p + 200 + 8).
  replace (p + 200 + 8) with (p + 208) by lia.
  apply (proj2 (Malloc_ifaceP.rw_cells_app _ _ _ [C8 b] [C8 c])). split; [exact B|].
  change (p + 208 + Z.of_nat (cells_size [C8 b])) with (p + 208 + 8).
  replace (p + 208 + 8) with (p + 216) by lia. exact C.
Qed.
