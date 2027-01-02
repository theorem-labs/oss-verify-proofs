(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Frame Step.
Import ListNotations. Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Lemma store segs m a c old :
  mem_inv segs m -> rw_cells segs m a [C1 old] ->
  let m' := write_to_mem m (wa (a+Z.of_nat O)) (le1 (wz c)) in
  rw_cells segs m' a [C1 (Z_to_bv 8 c)] /\ munch [(a,a+1)] m m' /\ wmono segs m m' /\ mem_inv segs m'.
Proof.
  intros MI CELL. cbv zeta. pose proof (rw_cells_bound segs _ _ _ CELL) as B. cbn [cells_size csize] in B.
  split.
  - pose proof (rw_cells_write segs _ _ _ O _ (C1 (Z_to_bv 8 (bv_unsigned (wz c)))) CELL eq_refl eq_refl I) as W.
    change (rw_cells segs (write_to_mem m (wa (a+Z.of_nat O)) (le1 (wz c))) a [C1 (Z_to_bv 8 (bv_unsigned (wz c)))]) in W.
    replace (Z_to_bv 8 c) with (Z_to_bv 8 (bv_unsigned (wz c)));[exact W|].
    apply bv_eq. change ((c mod 2^64) mod 2^8=c mod 2^8). apply Z.mod_mod_divide. exists (2^56);reflexivity.
  - split; [eapply munch_write;[apply munch_refl| | |];cbn in *;lia|].
    split;[apply wmono_write,wmono_refl|].
    eapply mem_inv_store_cbytes with (c':=C1 (Z_to_bv 8 (bv_unsigned (wz c))));[exact MI|exact I|].
    exact (rw_cells_store_ok segs _ _ _ O _ 1%nat CELL eq_refl eq_refl).
Qed.
