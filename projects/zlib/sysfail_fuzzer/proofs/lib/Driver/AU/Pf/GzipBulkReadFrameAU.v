(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition registers ra sp gp tp t0 t1 t2 (p got remaining:Z) a0 a1 a2 a3 a4 a5 a6 a7
    temp dest t3 t4 t5 t6 :=
  mkR ra sp gp tp t0 t1 t2 (wz p) (wz got) a0 a1 a2 a3 a4 a5 a6 a7
    (wz (shadow_of p)) (wz remaining) (wz (p+120)) (wz (p+72)) (wz (p+8))
    (wz SHB) (wz 4294967295) (wz (p+16)) temp dest t3 t4 t5 t6.

Definition fixed p := [
  C8 (wz (p+160));C8 (wz 3);C8 (wz 3);C8 (wz 3);C8 (wz 3);C8 (wz 3);
  C8 (wz (shadow_of (p+160)));C8 (wz (shadow_of (p+168)));C8 (wz (p+168));
  C8 (wz (shadow_of (p+40)));C8 (wz (p+40));C8 (wz (shadow_of (p+144)));C8 (wz (p+144));
  C8 (wz (shadow_of (p+72)));C8 (wz (shadow_of (p+88)));C8 (wz (p+88))].

Definition locals q p m := rw_cells psegsAUS m q (fixed p).

Lemma decompressor_slots q p m : locals q p m ->
  rw_cells psegsAUS m (q+48) [C8 (wz (shadow_of (p+160)))] /\
  rw_cells psegsAUS m (q+56) [C8 (wz (shadow_of (p+168)))] /\
  rw_cells psegsAUS m (q+64) [C8 (wz (p+168))].
Proof.
  intro slots;split;[exact (GzqRepCellsP.rw_cells_slice psegsAUS m q _ 6 1 slots)|split].
  - exact (GzqRepCellsP.rw_cells_slice psegsAUS m q _ 7 1 slots).
  - exact (GzqRepCellsP.rw_cells_slice psegsAUS m q _ 8 1 slots).
Qed.
