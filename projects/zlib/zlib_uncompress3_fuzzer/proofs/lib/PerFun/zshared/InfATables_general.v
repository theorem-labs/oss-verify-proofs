(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_m2s_b.v, SHA-256
   40367126de962c48a55dd00fd3a3b97c2e8558fd8b962d77995d4d7a021ac859 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Fuzz_bridge.v, SHA-256
   792d0d00a636b6ccc384d6866bf2b1131f25f120c2f8c004701c4ce7def4487d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_WSlot.v, SHA-256
   8268759866db25e50dec290d3688160ed97fef9d5e65b5028a6adcda38a34629 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfATables.v, SHA-256
   ad968d9a02fa25c89a75b7001459bc197b060e8127e4b8bd9c1427614831a963 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_base.v, SHA-256
   d4c3aae4a1df74101fc5e8f3b12af3fc23286a6302e71e5c113471de76468f88 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/ItA_fill.v, SHA-256
   6606c8a60433f4ad612612e1edc63c4179c9a4bf43e4837405ca0279b79fb076 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/IfB_exit.v, SHA-256
   ddc63b54ef906e03e74403dfb4270f50f0840f890ed81388d63499512c2d111d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfBTables.v, SHA-256
   ba2018f1809c28f3c1fae8d483599a5e5a9e56578b1f1495a3a13803ec2f00ac; items without data of
   asan_agrees_alloc_forced_only/AsanW/F_m2s_b.v, asan_agrees_alloc_forced_only/OrigPlain/Fuzz_bridge.v,
   asan_agrees_alloc_forced_only/Spec/LB_WSlot.v, asan_agrees_alloc_forced_only/U2A/InfATables.v,
   asan_agrees_alloc_forced_only/U2A/ItA_base.v, asan_agrees_alloc_forced_only/U2A/ItA_fill.v,
   asan_ubsan_agrees_alloc_forced_only/U2B/IfB_exit.v, asan_ubsan_agrees_alloc_forced_only/U2B/InfBTables.v; names of
   files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/LB_WSlot_general.v, SHA-256
   b70f2de74f862fa0aca79f6c6b4b23cddbcb7ef671ea461aea0e9d248ac59438; some of its items, in a file of their own; loads
   and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/InfATables_general.v, SHA-256
   1a64116a5aafdbd6b1332264862e9ba30c2de44b3d4808e28e00ceafd4483852; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from InfATables (InfATables). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require Base_general.

Module InfATables.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import Base_general.Base.
Lemma allb_spec : forall f n i, allb f i n = true -> forall j, i <= j < i + Z.of_nat n -> f j = true.
Proof.
  intros f n. induction n as [|n IH]; intros i H j Hj; [lia|].
  cbn [allb] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec j i) as [->|Hne]; [exact H1|]. apply (IH (i + 1) H2). lia.
Qed.
End InfATables.
