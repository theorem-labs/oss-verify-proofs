(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 36 section lemmas. Addresses of this
   build written as names of its symbol module, Symbols.Plain, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; its Require lines now load Link/W_Plain_P11b.v (module W_Plain_P11b.F_memchr) in
   the place of the file that held that text before; addresses written as names of Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: L_CORE2 and L_CORE1 are proved by L_CORE2_g and L_CORE1_g of the shared walk
   zshared/PrintfCoreWhole.v at this build's values, and no longer from the lemmas of the 31 removed files
   Plain/F_printf_core_<block>.v; this file's own 33 lemmas for the blocks are removed, with the section Lets, notations
   and tactics that they and the old proofs used; the lemmas and the 2 definitions that give the walk's side conditions
   are new (memset_F, strnlen_F and arg_s_F state the walk's hypotheses at this build's values), as are 2 comments; its
   Require lines load the shared walk, zshared/PrintfCorePlainEnv.v and the files that the new lemmas name in the place
   of the removed files; the theorems printf_core_proof and printf_core1_proof keep their statements and proofs. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; towrite_g_proof and towrite_proof proved from the shared walk towrite_walk
   (zshared/P5w.v) over the footprint that holds every access (zshared/SymPlain.v), and the tactics zs, fix_ret and
   piece, which no proof uses now, removed; addresses written as names of Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; address numerals written as their Symbols.v names (parse-only abbreviations, so
   each term is today's). *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 4 comments are removed in the modules F_printf_core (1), F_vfprintf (1), F_vfprintf_stdout (1),
   F_fprintf (1); a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order
   of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_printf_core.v,
   sha256 2b0589576bde72fa882eea4ed598f8371f13a7dc77fdb9f64f3ecac282e6efc9;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_vfprintf.v,
   sha256 0e44e43ffb65a245f503272312cee9c0dfc772c118c2d3ef71522931ca84df15;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_vfprintf_stdout.v,
   sha256 517bc9f5e359195eff95511a67adb2baebbeeecffc0034a2f980872d6ad75377;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_fprintf.v,
   sha256 488a59aa4554a916e88d43cbf52e3d024b17ae738595abbf54d80b46de40ac35. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v, SHA-256
   90dbc8890e0e89480435934ce4870520a9ad855dd027978307bcd5d4a32e2426 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainPrintfEntryAndCore.v, SHA-256
   30d1eb7d508318326e0232835da43af07191cf57769cf8684d9dba53069f7d52; 2 files joined in one, each a module with its old
   name; items without data of asan_agrees_alloc_forced_only/OrigPlain/RMallocTree.v; items without data of
   asan_agrees_alloc_forced_only/OrigPlain/PlainPrintfEntryAndCore.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigPlain/PlainPrintfEntryAndCore_factsAndRMallocTree_facts.v,
   SHA-256 28e241eea05f6ab5dc3d9a1ed46dfeac24d1b1ef64ecf6686ccdbe4977ecae39; 2 modules of that file joined in this one;
   loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigPlain/PrintfEntryAndCore_factsAndRMallocTree_facts.v,
   SHA-256 b02b5a73bfb63b36faf19d2ec107049a51cefdd57f5fe663a0a8d17b31b2fc20; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them
   PrintfEntryAndCore_factsAndRMallocTree_facts.<module>: RMallocTree_facts, PlainPrintfEntryAndCore_facts. *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  LiaTuning MemAnd3More ZifyLit MachineStepsAndNumberGoals.

Module RMallocTree_facts.
(* 1 module: statements about the program's image that state no address, word or byte of it, from
   OrigPlain.RMallocRepAnd2More.RMallocTree (RMallocTree). *)

Module RMallocTree.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu RegsEquivAnd2More.Frame ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem OrigPlain.PImg MallocTree Plain.RunDraw.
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
Definition rpres_except (C : Z -> Prop) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> ~ C a ->
    m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Lemma rpres_except_stk C m m' lo hi :
  rpres_except C m m' -> stk psegs m lo hi -> (forall a, lo <= a < hi -> ~ C a) -> stk psegs m' lo hi.
Proof using . ltac2:(PinC.pin_clear []).
  intros HP (H0 & H1 & HW) HR. split; [exact H0|]. split; [exact H1|].
  intros i Hi. destruct (HP i ltac:(lia) ltac:(apply HR; lia)) as [E W]. destruct (HW i Hi) as [W0 [b Hb]].
  split; [apply W, W0|]. exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.
End RMallocTree.
End RMallocTree_facts.

Module PlainPrintfEntryAndCore_facts.
(* 1 module: statements about the program's image that state no address, word or byte of it, from
   OrigPlain.PlainPrintfEntryAndCore (F_vfprintf). *)

Module F_vfprintf.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineStepsAndNumberGoals.Step OrigPlain.PImg.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Lemma rwc_eq : forall m A A' cs, rw_cells psegs m A cs -> A = A' -> rw_cells psegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.
End F_vfprintf.
End PlainPrintfEntryAndCore_facts.
