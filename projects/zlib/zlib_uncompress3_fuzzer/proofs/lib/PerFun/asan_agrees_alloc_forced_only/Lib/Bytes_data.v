(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); one copy each of sw32 (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache3.v) and walk and mz_init (from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ADepot.v) moved here; the other copies
   are deleted. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Bytes.v, SHA-256
   c7b8fc7ce32742a2ca8562cda6448e830cbea265631ad59f67797d605bab8d17; the items that hold data of
   asan_agrees_alloc_forced_only/Lib/Bytes.v; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Bytes_data.v, SHA-256
   a2f53b27c220574df7be2656016fa14905a10f37983d90935c8482f8bec4746b; with the module paths of this target. *)
(* 1 module: data of the program that stood in MemAnd3More.Bytes (Bytes). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More LiaTuning ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module Bytes.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.Riscv.Prelude MachineSteps_MStateAndPropExec.PropExec.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Theorem haszero64_clang : forall bs, MemAnd3More.Bytes.bytes_ok bs -> length bs = 8%nat ->
  let w := MemAnd3More.Bytes.le_val bs in
  Z.land (Z.lor ((72340172838076672 - w) mod 18446744073709551616) w) 9259542123273814144 = 9259542123273814144
  <-> ~ In 0 bs.
Proof.
  intros bs Hok Hlen w. change 18446744073709551616 with (2^64).
  pose proof (MemAnd3More.Bytes.le_val_range bs Hok) as Hw. rewrite Hlen in Hw. change (256 ^ Z.of_nat 8) with (2^64) in
    Hw.
  pose proof (MemAnd3More.Bytes.haszero_iff bs Hok) as HZ. rewrite Hlen in HZ. cbn zeta in HZ. fold w in HZ, Hw.
  change (256 ^ Z.of_nat 8) with (2^64) in HZ. rewrite MemAnd3More.Bytes.ones_8, MemAnd3More.Bytes.highs_8 in HZ. unfold
    MemAnd3More.Bytes.ONES64b,
    MemAnd3More.Bytes.HIGHS64b in HZ.
  set (D := (w - 72340172838076673) mod 2 ^ 64) in HZ.
  assert (HD : 0 <= D < 2^64) by (apply Z.mod_pos_bound; lia).
  replace ((72340172838076672 - w) mod 2 ^ 64) with (Z.lxor D 18446744073709551615).
  2:{ rewrite MemAnd3More.Bytes.lnot_mod64 by lia. unfold Z.lnot. subst D. Z.div_mod_to_equations. lia. }
  rewrite MemAnd3More.Bytes.demorgan_highs by lia.
  destruct HZ as [HZ1 HZ2]. split.
  - intros E I. apply HZ2 in I. apply I. exact E.
  - intros NI. match goal with |- ?x = 0 => destruct (Z.eq_dec x 0) as [E|NE] end; [assumption|].
    exfalso. apply NI. apply HZ1. exact NE.
Qed.
Definition mz_init (sz : Z) : Z := Z.lxor ((sz * 3829533694005038248) mod 18446744073709551616) 10900877739976798860.
End Bytes.
