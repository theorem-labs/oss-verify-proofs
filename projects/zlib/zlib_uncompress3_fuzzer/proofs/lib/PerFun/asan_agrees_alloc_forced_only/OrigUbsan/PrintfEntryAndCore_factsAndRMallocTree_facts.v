(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 1-457), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 36 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_printf_core.v (lines 1-530), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise. *)
(* Modified by Theorem Labs, 2026-12: L_CORE2 and L_CORE1 are proved by L_CORE2_g and L_CORE1_g of the shared walk
   zshared/PrintfCoreWhole.v at this build's values, and no longer from the lemmas of the 31 removed files
   PlainUT/F_printf_core_<block>.v; this file's own 33 lemmas for the blocks are removed, with the section Lets,
   notations and tactics that they and the old proofs used; the lemmas and the 2 definitions that give the walk's side
   conditions are new (memset_F, strnlen_F and arg_s_F state the walk's hypotheses at this build's values), as are 2
   comments; its Require lines load the shared walk, zshared/PrintfCorePlainEnv.v and the files that the new lemmas name
   in the place of the removed files; the theorems printf_core_proof and printf_core1_proof keep their statements and
   proofs; the statements of L_CORE2 and L_CORE1 write printf_core's address as Symbols.Ubsan.s_printf_core in the place
   of 0x18778; it loads F_memchr from Link/W_Ubsan_P11b.v. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_vfprintf.v (lines 1-147), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; its tactic zs is Local; a Local alias for the tactic if_lit,
   renamed in PlainUT.F_printf_core_common. *)
(* Modified by Theorem Labs, 2026-12: 13 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and Lib/ZBridge.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the two contracts of __towrite, towrite_g_proof and towrite_proof, come from
   towrite_walk of zshared/P5w.v, the walk that all builds share; the text after these lines is now that of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_vfprintf.v, sha256
   0e44e43ffb65a245f503272312cee9c0dfc772c118c2d3ef71522931ca84df15,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image). *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_vfprintf_stdout.v (lines 1-433), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; the Require of F_printf_core removed, as another of its Requires
   already loads it (the Import of F_printf_core kept); its tactics fix_ret, ienter, ileave and zs are Local; a Local
   alias for the tactic if_lit, renamed in PlainUT.F_printf_core_common. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_fprintf.v (lines 1-449), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; the Requires of F_printf_core and Stdio_kit2 removed, as other
   Requires of this file already load them (the Imports of F_printf_core and Stdio_kit2 kept); its tactics fix_ret,
   ienter, ileave and zs are Local; a Local alias for the tactic if_lit, renamed in PlainUT.F_printf_core_common. *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 4 comments are removed in the modules F_printf_core (1),
   F_vfprintf (1), F_vfprintf_stdout (1), F_fprintf (1); a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_printf_core.v,
   sha256 eef7d10fba84d54d30d62b35fb9869b12e7af980512b4967325e47789f85523a;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_vfprintf.v,
   sha256 7a2c329153bacfcc5884740829b8dbe0937b1c59918ba83e5af97a24f19de840;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_vfprintf_stdout.v,
   sha256 889f0b66cb66d905c1d44e19be9569ac2ef281ec0de11c6877e06937e9b0e3b2;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_fprintf.v,
   sha256 d1baaab485c398ad1707a68b822e78fd5224562713a7179d8675021fc12615f9. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RMallocTree.v, SHA-256
   57045e6cdc1bc9daa42b3508cb325bee614af7db9bf4a8609790447e7802370b and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/UbsanPrintfEntryAndCore.v, SHA-256
   931117a55694ff0e40ba784b70cb0f65fb6291c0dafbf719336a5882a74490ad; 2 files joined in one, each a module with its old
   name; items without data of asan_agrees_alloc_forced_only/OrigUbsan/RMallocTree.v; items without data of
   asan_agrees_alloc_forced_only/OrigUbsan/UbsanPrintfEntryAndCore.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigUbsan/UbsanPrintfEntryAndCore_factsAndRMallocTree_facts2.v,
   SHA-256 9317327cac01a3ed8d2b7b6067ff1f199ccdfe5e5ddcd59ebcb0c8a676f6a0a1; 2 modules of that file joined in this one;
   loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigUbsan/PrintfEntryAndCore_factsAndRMallocTree_facts.v,
   SHA-256 6b2e7a48c564e814be6c18e2e1d5624cd556f3db63c5823777b4f6a542dcd86e; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them
   PrintfEntryAndCore_factsAndRMallocTree_facts.<module>: RMallocTree_facts2, UbsanPrintfEntryAndCore_facts. *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  LiaTuning MemAnd3More ZifyLit MachineStepsAndNumberGoals.

Module RMallocTree_facts2.
(* 1 module: statements about the program's image that state no address, word or byte of it, from
   OrigUbsan.RMallocRepAnd2More.RMallocTree (RMallocTree). *)

Module RMallocTree.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu RegsEquivAnd2More.Frame ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem OrigUbsan.PImg MallocTree Plain.RunDraw.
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
End RMallocTree_facts2.

Module UbsanPrintfEntryAndCore_facts.
(* 1 module: statements about the program's image that state no address, word or byte of it, from
   OrigUbsan.UbsanPrintfEntryAndCore (F_vfprintf). *)

Module F_vfprintf.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineStepsAndNumberGoals.Step OrigUbsan.PImg.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Lemma rwc_eq : forall m A A' cs, rw_cells psegs m A cs -> A = A' -> rw_cells psegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.
End F_vfprintf.
End UbsanPrintfEntryAndCore_facts.
