(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a Require sentence that named both kinds is split in two. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules it replaces
   loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest word for word; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof
   using lines that clear unused section variables on 12 section lemmas; 6 Local redefinitions that set the tactic hooks
   addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied
   (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of transport_chunks, with
   the body that a release file gives it, but with names in it written with a longer module path in front (for example
   store_ctx as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of
   ck/C8.v, in place of the release text's Requires of AQConst and ARepInit_kit, which are modules of the merged ck/
   files; 4 Import sentences of modules of the merged ck/ files (for example Import C8_1.ABase), 3 of them between the
   parts of 1 Require sentence of the release text, which is split around them. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_B.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A -> ck/PBRepInit_A (a Require sentence that then
   names two folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line, as
   the modules it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest word
   for word; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires);
   tlia likewise; Proof using lines that clear unused section variables on 11 section lemmas. Addresses of this build
   written as names of its symbol module, Symbols.AsanUbsan, with offsets; 6 Local redefinitions that set the tactic
   hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies,
   copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of
   transport_chunks, with the body that a release file gives it, but with names in it written with a longer module path
   in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of ck/C8.v, in
   place of the release text's Requires of AQConst and ARepInit_kit, which are modules of the merged ck/ files; 4 Import
   sentences of modules of the merged ck/ files (for example Import C8_1.ABase), with 1 Require sentence of the release
   text split into parts around them; a Require of lib/Symbols.v. *)
(* Modified by Theorem Labs, 2026-12: the proof of aia_scan gives the computed value to the kernel once, by a VM cast at
   Qed, instead of computing it twice. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_C.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A -> ck/PBRepInit_A (a Require sentence that then
   names two folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line, as
   the modules it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest word
   for word; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires);
   tlia likewise; Proof using lines that clear unused section variables on 8 section lemmas; 6 Local redefinitions that
   set the tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their
   release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of
   transport_chunks, with the body that a release file gives it, but with names in it written with a longer module path
   in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of ck/C8.v, in
   place of the release text's Requires of AQConst, ARepInit_kit and PrimaryShadow0, which are modules of the merged ck/
   files; 5 Import sentences of modules of the merged ck/ files (for example Import C8_10.PrimaryShadow0), 4 of them
   between the parts of 1 Require sentence of the release text, which is split around them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_D.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A -> ck/PBRepInit_A (a Require sentence that then
   names two folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line, as
   the modules it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest word
   for word; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires);
   tlia likewise; Proof using lines that clear unused section variables on 12 section lemmas; 6 Local redefinitions that
   set the tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their
   release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of
   transport_chunks, with the body that a release file gives it, but with names in it written with a longer module path
   in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of ck/C8.v, in
   place of the release text's Requires of ARepInit_kit and PrimaryShadow0, which are modules of the merged ck/ files; 4
   Import sentences of modules of the merged ck/ files (for example Import C8_10.PrimaryShadow0), 3 of them between the
   parts of 1 Require sentence of the release text, which is split around them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_E.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A -> ck/PBRepInit_A (a Require sentence that then
   names two folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line, as
   the modules it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest word
   for word; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires);
   tlia likewise; Proof using lines that clear unused section variables on 8 section lemmas; 6 Local redefinitions that
   set the tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their
   release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of
   transport_chunks, with the body that a release file gives it, but with names in it written with a longer module path
   in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of ck/C8.v, in
   place of the release text's Require of ARepInit_kit, a module of the merged ck/ files; 3 Import sentences of modules
   of the merged ck/ files (for example Import C8_1.ABase), with 1 Require sentence of the release text split into parts
   around them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A -> ck/PBRepInit_A;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_B -> ck/PBRepInit_B;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_C -> ck/PBRepInit_C;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_D -> ck/PBRepInit_D;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_E -> ck/PBRepInit_E (a Require sentence that then names two
   folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules
   it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest word for word;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 6 section lemmas; 6 Local redefinitions that set
   the tactic hooks acc_facts, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their
   release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of
   transport_chunks, with the body that a release file gives it, but with names in it written with a longer module path
   in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of ck/C8.v, in
   place of the release text's Requires of ADepot_init, AInstance, AQConst, ARepInit_kit and F_adepot, which are modules
   of the merged ck/ files; 5 Import sentences of modules of the merged ck/ files (for example Import C8_1.ABase), with
   1 Require sentence of the release text split into parts around them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_S.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A -> ck/PBRepInit_A;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_D -> ck/PBRepInit_D (a Require sentence that then names two
   folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules
   it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest word for word;
   imports ACanary itself, whose lemma premap_canary_any it uses, since APoisonR_iface no longer re-exports it; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 9 section lemmas. Addresses of this build written as names
   of its symbol module, Symbols.AsanUbsan, with offsets; 5 Local redefinitions that set the tactic hooks
   transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed
   with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of transport_chunks, with the body
   that a release file gives it, but with names in it written with a longer module path in front (for example store_ctx
   as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of ck/C8.v,
   in place of the release text's Requires of ARepInit_kit, ASec and PrimaryShadow0, which are modules of the merged ck/
   files; 5 Import sentences of modules of the merged ck/ files (for example Import C8_10.PrimaryShadow0), 4 of them
   between the parts of 1 Require sentence of the release text, which is split around them; a Require of lib/Symbols.v.
   *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_glue.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothMain -> ck/AMainBoth;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A -> ck/PBRepInit_A;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_D -> ck/PBRepInit_D;
   asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit -> ck/PBRepInit;
   asan_ubsan_agrees_alloc_forced_only/BothW/AMain_asm -> ck/PBMain_asm (a Require sentence that then names two folders
   is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules it
   replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the qualified name
   ARepInit_D.x made PBRepInit_D.x (1 place: sb_facts); the rest word for word; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused
   section variables on 1 section lemma; 1 Local redefinition that sets the tactic hook transport_after_call back to its
   release body, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of
   transport_chunks, with the body that a release file gives it, but with names in it written with a longer module path
   in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of ck/C8.v, in
   place of the release text's Requires of ADepot_init, AInstance, AQConst, ARepInit_kit and F_adepot, which are modules
   of the merged ck/ files; 6 Import sentences of modules of the merged ck/ files (for example Import C8_1.ABase), with
   1 Require sentence of the release text split into parts around them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AResv.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules it replaces
   loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest word for word; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof
   using lines that clear unused section variables on 4 section lemmas; 6 Local redefinitions that set the tactic hooks
   addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied
   (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of transport_chunks, with
   the body that a release file gives it, but with names in it written with a longer module path in front (for example
   store_ctx as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of
   ck/C8.v, in place of the release text's Require of ARepInit_kit, a module of the merged ck/ files; 2 Import sentences
   of modules of the merged ck/ files (for example Import C8_1.ABase), 1 of them between the parts of 1 Require sentence
   of the release text, which is split around it. *)
(* Modified by Theorem Labs, 2026-12: 9 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 1 comment is reworded in the module PBRepInit_glue; 2 comments are removed in the modules
   PBRepInit_B (1), PBRepInit_S (1); a new comment says what the modules hold; the proofs are the sources' own; the
   sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBRepInit_A.v,
   sha256 f4c6147330e4cf4b4f57cd9066b4d0f8776e83eff252c38dc3637401a9ebaf11;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBRepInit_B.v,
   sha256 0d7c0fec390486f8992e1e8a3c86586e72c544f42779125b058a4f5dade200d8;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBRepInit_C.v,
   sha256 34e1c52a0136a2fced9490ddfd3643ed5c4534295da471287f826bcbfced5e9e;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBRepInit_D.v,
   sha256 efea70f0130ae6b71ac7e73d121e72d1240c01f6a7e2aa500ac6892a7be702c7;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBRepInit_E.v,
   sha256 8a4aa61984cfdcbd85c456343fdf49a2cca5583c494bb2501b5d93cd80148a92;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBRepInit.v,
   sha256 d490f258b445c660088f5bfe3a8199e816932afd49970b5b86d3cbc61f6d0aa6;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBRepInit_S.v,
   sha256 bf0f5cc2549ac683ebb9703635ed62b561d32dedc49f597dcd7e11613a2fae45;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBRepInit_glue.v,
   sha256 56b6d9d8069300ee540554a9f62ccb24d20618393897e7588cef197f8c7ec5ce;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBResv.v,
   sha256 e840428ab2b8cd9c6e9b299302058fbff5fb2ccede5e2f0ab0548bf45b20c13f. *)
(* 9 modules, each named after the file that it was; other files name them BothHandoff_Allocator.<module>. What they
   hold:
   - that the runtime's memory invariant holds when main starts in the ASan+UBSan build: PBRepInit_A, PBRepInit_B,
     PBRepInit_C, PBRepInit_D, PBRepInit_E, PBRepInit, PBRepInit_S, PBRepInit_glue;
   - that the address ranges reserved when main starts cover the image, the shadow memory and the runtime's mappings,
     in the ASan+UBSan build: PBResv. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude EquivalenceDefinition.Equivalence.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells MachineStepsAndNumberGoals Frame Arr InitMem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF Shadow ITreeA
  AsanMachineSteps_MmapAnswers.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl AsanEmbed
  MallocCtrl AsanProgDeps ProgA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PAAsanStart PAAsanStartU C8 AMainBoth PBMain_asm.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanMainEntry AsanPlan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require MainFactsBoth
  MainEntryBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg ABase
  BothRuntimeState ABytes ACanary APoisonR_iface BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel Symbols.

Module PBRepInit_A.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr.
Import ExecF.
Import STree AsanCtrl AsanEmbed. Import PAAsanStart PAAsanStartU.
Import AsanMainEntry.MainExport. Import MainFactsBoth.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import BothRuntimeState.ALayout BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.AHeapP.
Import C8_1.AHeapP C8_1.AQConst.
Import BothRuntimeState.ARepQ.
Import C8_1.ARepQ C8_6.ARepInit_kit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Definition X0 : aconc := mkAConc (fun _ => mkXClass [] []) [].
Definition ST0 (V : nat -> Z) : astate := ainit (a_space_beg0 V) (a_ptr_array0 V).

Lemma get_cls_ST0 : forall V c, get_cls (ST0 V) c = aclass0.
Proof using . ltac2:(PinC.pin_clear []). intros. apply get_cls_ainit. Qed.
Lemma max_count_ST0 : forall V c, max_count (ST0 V) c = 0.
Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.
Lemma ndist_ST0 : forall V c, ndist (ST0 V) c = 0.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold ndist. rewrite get_cls_ST0. cbn. apply Zdiv_0_l. Qed.
Lemma busy_of_X0 : forall c k, busy_of X0 c k = None.
Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.
Lemma busy_slots_X0 : forall c, busy_slots X0 c = [].
Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.

Lemma page_round_up_Z_bounds : forall x, x <= page_round_up_Z x < x + 4096 /\ page_round_up_Z x mod 4096 = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros x. unfold page_round_up_Z, page_size. split; [| apply Z_mod_mult]. Z.div_mod_to_equations. lia.
Qed.

Local Ltac aobj_close :=
  unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI;
  split; [rewrite Z.mul_comm; apply Z_mod_mult|]; split; [lia|]; split; [lia|]; split; lia.

Theorem alayout_stack_init : forall (V : nat -> Z) (w : bool) (U : list (list Z)),
  Forall (pfact_ok V) both_pure_facts -> 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
  al_bot (mkALayout (LV V) w U) + 0x800000 = al_top (mkALayout (LV V) w U) /\ al_top (mkALayout (LV V) w U) mod 4096 = 0
  /\ ATOP + 0x800000 - 160 <= al_top (mkALayout (LV V) w U) <= ATOP + 0x800000 + 3936 /\ al_top (mkALayout (LV V) w U) <= 2^47.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros V w U HP HAT. pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
  unfold al_bot, al_top. rewrite LV_sp0.
  pose proof (page_round_up_Z_bounds (32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 0xa0)) as [T1 T2].
  set (T := page_round_up_Z _) in *. clearbody T.
  apply Z.mod_divide in T2 as [q ->]; [| lia]. change (2^47) with (34359738368 * 4096).
  split; [lia|]. split; [apply Z_mod_mult|]. split; lia.
Qed.

Theorem alayout_ok_init : forall (V : nat -> Z) (w : bool) (U : list (list Z)),
  Forall (pfact_ok V) both_pure_facts -> (length U <= Z.to_nat AUMAX)%nat ->
  32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
  alayout_ok (mkALayout (LV V) w U).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros V w U HP HU HAT.
  pf V HP (PVar 0 4294901760 4294967295) Q0. pf V HP (PVar 6 0 255) Q6. pf V HP (PVar 10 0 7) Q10.
  constructor; rewrite ?LV_t, ?LV_ctx, ?LV_nodes, ?LV_store, ?LV_fake, ?LV_ptr_array, ?LV_space_beg; unfold al_res, al_dtls; cbv [al_V LV Nat.eqb].
  -
    pf V HP (PVar 227 1 34359736319) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZLit 2147446784) 17592186048512) DB.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZLit 65536) 6189056) DI.
    aobj_close.
  -
    pf V HP (PVar 228 1527 34359736304) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 453 1527 34359736064) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 454 1527 34359734272) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 377 1527 34359733495) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 208 4295491576 34326181871) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 226 1527 34359734272) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZLit 2147446784) 17592186048512) DB.
    aobj_close.
  -
    pf V HP (PVar 310 1 34359736319) P.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10))) (ZLit (-8388608))) 140737496743936) DW.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZLit 2147446784) 17592186048512) DB.
    pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZLit 65536) 6189056) DI.
    aobj_close.
  - pf V HP (PVar 208 4295491576 34326181871) P. lia.
  - pf V HP (PVar 209 0 15) P. lia.
  -
    pf V HP (PRange (ZAdd (ZMul (ZLit (-4096)) (ZV 209)) (ZAnd (ZMul (ZLit 4096) (ZV 208)) (ZLit 65535))) 0 0) H4.
    pf V HP (PVar 209 0 15) P.
    change 65535 with (Z.ones 16) in H4. rewrite Z.land_ones in H4 by lia. change (2^16) with 65536 in H4.
    pose proof (Z.mod_pos_bound (4096 * V 208%nat) 65536 ltac:(lia)) as B.
    set (u := (4096 * V 208%nat) mod 65536) in *.
    assert (Hv : (-4096 * V 209%nat + u) mod AsanMainEntry.MainExport.two64 = 0) by lia.
    apply Z.mod_divide in Hv; [| unfold AsanMainEntry.MainExport.two64; lia]. destruct Hv as [q Hq]. unfold
      AsanMainEntry.MainExport.two64 in Hq.
    replace (4096 * (V 208%nat - V 209%nat) + 65536) with ((4096 * V 208%nat / 65536 + 1) * 65536); [apply Z_mod_mult|].
    pose proof (Z.div_mod (4096 * V 208%nat) 65536 ltac:(lia)). lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 227)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 228)) 65536) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 226)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 228)) 65536) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 227)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 228)) 65536) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 377)) 11571200 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 310)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 227)) 4096 (ZMul (ZLit 4096) (ZV 310)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 228)) 65536 (ZMul (ZLit 4096) (ZV 310)) 4096) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 453)) 1048576) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 454)) 8388608) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 310)) 4096 (ZMul (ZLit 4096) (ZV 377)) 11571200) D. unfold adisj. lia.
  - pf V HP (PDisj (ZMul (ZLit 4096) (ZV 226)) 8388608 (ZMul (ZLit 4096) (ZV 310)) 4096) D. unfold adisj. lia.
  -
    clear Q0 Q6 Q10. pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
    unfold al_bot, al_top. rewrite LV_sp0.
    pose proof (page_round_up_Z_bounds (32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 0xa0)) as [T1 T2].
    set (T := page_round_up_Z _) in *. clearbody T.
    apply Z.mod_divide in T2 as [q ->]; [| lia]. change (2^47) with (34359738368 * 4096).
    split; [lia|]. split; [apply Z_mod_mult|]. split; lia.
  - exact HU.
Qed.

Theorem awf_init : forall (V : nat -> Z) (w : bool) (U : list (list Z)),
  Forall (pfact_ok V) both_pure_facts -> (length U <= Z.to_nat AUMAX)%nat ->
  32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
  awf (mkALayout (LV V) w U) (ST0 V) X0.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros V w U HP HU HAT. pose proof (alayout_space _ (alayout_ok_init V w U HP HU HAT)) as (S1 & S2 & S3 & S4).
  unfold awf. repeat match goal with |- _ /\ _ => split end.
  - unfold ST0, ainit, a_space_beg0, al_space_beg. cbn [a_space_beg al_V LV Nat.eqb]. lia.
  - reflexivity.
  - exact S3. - exact S1. - exact S2.
  - intros c Hc. rewrite get_cls_ST0, max_count_ST0, busy_slots_X0, ndist_ST0. cbn.
    unfold K_FREEARR_OFF, K_FREEARR_MAX, K_USER_MAP, K_FREEARR_MAP, UWIN.
    repeat match goal with |- _ /\ _ => split end; try lia; try reflexivity;
      first [ apply Zmod_0_l | constructor | intros k [] ].
  - intros c _. apply get_cls_ST0.
  - intros b [].
  - intros p c n H. cbn in H. rewrite lookup_empty in H. discriminate.
  - intros p ch H. cbn in H. rewrite lookup_empty in H. discriminate.
  - intros b1 b2 [].
Qed.

Theorem ablocks_init : forall L st, ablocks L st X0 [].
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L st. split; [intros p A n []|]. split; [intros cls A n []|]. split; constructor.
Qed.

Theorem qcoupled_init : forall L V, qcoupled L (ST0 V) X0 qconc0.
Proof using . ltac2:(PinC.pin_clear []).
  intros L V. unfold qcoupled. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [constructor|]. split; [constructor|]. split; [constructor|].
  split; [intros k; split; [intros []| intros (b & [] & _)]|].
  split; [intros c k; split; [intros []| intros (b & [] & _)]|]. constructor.
Qed.

Theorem qnum_init : forall V, qnum (ST0 V).
Proof using . ltac2:(PinC.pin_clear []).
  intros V. unfold qnum. cbn. unfold Q_CACHE, Q_MAX. repeat split; try lia. constructor.
Qed.
End CANSEC1.
End PBRepInit_A.

Module PBRepInit_B.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr InitMem.
Import ExecF.
Import STree AsanCtrl AsanEmbed. Import PAAsanStart PAAsanStartU.
Import AsanMainEntry.MainExport. Import MainFactsBoth.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ACanary BothRuntimeState.ALayout
  BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.AHeapP.
Import C8_1.AHeapP C8_1.AQConst.
Import BothRuntimeState.ARepQ.
Import C8_1.ARepQ C8_6.ARepInit_kit.
Import PBRepInit_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Section B.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Let L := mkALayout (LV V) w U.

  Lemma arelro_init : arelro m.
  Proof using V m HM. ltac2:(PinC.pin_clear [@V; @m; @HM]). intros i Hi. unfold ARELRO_LO, ARELRO_HI in Hi. mimg V m HM
    0x99000 0x9b000 IMG. apply IMG. lia. Qed.

  Lemma flags85_init : rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p55 [C1 (Z_to_bv 8
    1)].
  Proof using V m HM. ltac2:(PinC.pin_clear [@V; @m; @HM]).
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p50) 8 (ZLit
      72340172838010881)) F.
    assert (F' : rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p50 [C1 (Z_to_bv 8 1);
      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1);
                                          C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) by recast F.
    do 5 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Lemma cflags34_init : rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p22 [C1 (Z_to_bv 8
    1)].
  Proof using V m HM. ltac2:(PinC.pin_clear [@V; @m; @HM]).
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p20) 8 (ZLit 128849084416)) F.
    assert (F' : rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p20 [C1 (Z_to_bv 8 0); C1
      (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 30);
                                          C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F.
    do 2 apply rw_cells_tl in F'. apply rw_cells_hd in F'. exact F'.
  Qed.

  Theorem arep_rt_init : arep_rt L m.
  Proof using V w U m HM. ltac2:(PinC.pin_clear [@V; @w; @U; @m; @HM]).
    unfold arep_rt.
    aimg V m HM 0x998b8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE)] I1.
    aimg V m HM 0x998c8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
      Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
      Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                          C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                            Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                            Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)] I2.
    aimg V m HM 0x998f8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN14__interception11real_memsetE)] I3.
    aimg V m HM 0x9a440 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan21replace_intrin_cachedE)] I4.
    aimg V m HM 0x9a530 [C8 (Z_to_bv 64 0x10)] I5.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE) [C8 (Z_to_bv 64
      Symbols.AsanUbsan.s_memcpy); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memset)] I6.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I7.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN11__sanitizerL23allocator_out_of_memoryE) [C1 (Z_to_bv 8 0)] I8.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN11__sanitizerL18rss_limit_exceededE) [C1 (Z_to_bv 8 0)] I9.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN11__sanitizerL7MFHooksE) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I10.
    aimg V m HM 0x5d4aa0 [C4 (Z_to_bv 64 0)] I11.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe20) 8 (ZLit 1099511627776)) F1.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe28) 2 (ZLit 16)) F2.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe2a) 2 (ZLit 2048)) F3.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe2c) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE) 4 (ZLit 4294967295)) F5.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p4) 4 (ZLit 256)) F6.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p8) 4 (ZLit 1024)) F7.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_pc) 4 (ZLit 16)) F8.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p10) 4 (ZLit 2048)) F9.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c) 4 (ZLit 4096)) F10.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p30) 8 (ZLit 816043786240))
      F11.
    assert (F11' : rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p30 [C4 (Z_to_bv 64
      0); C4 (Z_to_bv 64 0xbe)]) by recast F11.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) 8 (ZLit 2147450880)) F12.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE) 1 (ZLit 1)) F13.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL14tsd_key_initedE) 1 (ZLit 1)) F14.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL7tsd_keyE) 4 (ZLit 0)) F15.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE) 1 (ZLit 1)) F16.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan21replace_intrin_cachedE) 1 (ZLit 1)) F17.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE) 8 (ZLit 140737488355327)) F18.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL19malloc_context_sizeE) 4 (ZLit 30)) F19.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizerL25allocator_may_return_nullE) 1 (ZLit 1)) F20.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE) 8 (ZLit 4096)) F21.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p20) 8 (ZLit 128849084416)) F22.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p78) 8 (ZLit
      18446744073709551615)) F23.
    mf V m HM (MCell (ZLit 6113848) 8 (ZLit Symbols.AsanUbsan.s___pthread_tsd_main)) F24.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s___pthread_tsd_main) 8 (ZMul (ZLit 4096) (ZV 228))) F25.
    mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 8)) 4 (ZLit 0)) F26.
    mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 228)) (ZLit 152)) 8 (ZMul (ZLit 4096) (ZV 227))) F27.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|]. split; [exact I6|].
    split; [apply rw_cells_cons; [exact F1| apply rw_cells_cons; [exact F2| apply rw_cells_cons; [exact F3| exact F4]]]|].
    split; [apply rw_cells_cons; [exact F5| apply rw_cells_cons; [exact F6| apply rw_cells_cons; [exact F7| apply rw_cells_cons; [exact F8| exact F9]]]]|].
    split; [apply rw_cells_cons; [exact F10| exact F11']|].
    split; [exact flags85_init|].
    split; [exact F12|]. split; [exact F13|]. split; [exact F14|]. split; [exact F15|].
    split; [apply rw_cells_cons; [exact F16| exact F17]|].
    split; [apply rw_cells_cons; [exact F18| exact I7]|].
    split; [exact F19|].
    split; [apply rw_cells_cons; [exact I8| apply rw_cells_cons; [exact F20| exact I9]]|].
    split; [exact F21|]. split; [exact I10|]. split; [exact F22|]. split; [exact cflags34_init|]. split; [exact F23|].
    split; [exact F24|]. split; [exact F25|]. split; [exact I11|]. split; [exact F26| exact F27].
  Qed.

  Theorem arep_rt2_init : arep_rt2 m.
  Proof using V m HM. ltac2:(PinC.pin_clear [@V; @m; @HM]).
    unfold arep_rt2.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p100) 8 (ZLit 16843009)) F1.
    assert (F1' : rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p100 [C1 (Z_to_bv 8 1);
      C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0);
                                           C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F1.
    do 4 apply rw_cells_tl in F1'. apply rw_cells_hd in F1'.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p90) 8 (ZLit 0)) F2.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN14__interception11real_memchrE) [C8 (Z_to_bv 64
      Symbols.AsanUbsan.s_memchr)] I1.
    split; [exact F1'|]. split; [exact F2| exact I1].
  Qed.

  Theorem arep_rt3_init : arep_rt3 m.
  Proof using V m HM. ltac2:(PinC.pin_clear [@V; @m; @HM]).
    unfold arep_rt3.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN14__interception12real_vprintfE) [C8 (Z_to_bv 64
      Symbols.AsanUbsan.s_vprintf); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_vfprintf)] I1.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN14__interception9real_readE) [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_read)]
      I2.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN14__interception11real_fwriteE) [C8 (Z_to_bv 64
      Symbols.AsanUbsan.s_fwrite)] I3.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN14__interception12real_strnlenE) [C8 (Z_to_bv 64
      Symbols.AsanUbsan.s_strnlen)] I4.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN14__interception11real_memchrE) [C8 (Z_to_bv 64
      Symbols.AsanUbsan.s_memchr)] I5.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p50) 8 (ZLit 4294967296)) F1.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf8) 8 (ZLit 72340172838076673))
      F2.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s___asan_option_detect_stack_use_after_return) 4 (ZLit 1)) F3.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p60) 1 (ZLit 1)) F4.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer17current_verbosityE) 4 (ZLit 0)) F5.
    aimg V m HM 0x998b8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE); C8 (Z_to_bv 64
      Symbols.AsanUbsan.s__ZN11__sanitizer22SecondaryAllocatorNameE)] I6.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN11__sanitizer22SecondaryAllocatorNameE) [C8 (Z_to_bv 64
      Symbols.AsanUbsan.Sec.s_rodata_p8edf)] I7.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE) 8 (ZLit 4096)) F6.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pd8) 8 (ZLit 1103823372544)) F7.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf0) 8 (ZLit 72339073309605888))
      F8.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s___libc_p30) 8 (ZLit 4096)) F10.
    split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|].
    split; [exact I6|]. split; [exact I7|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8|]. split; [apply premap_canary_any| exact F10].
  Qed.

  Theorem ainstance_init : ainstance L (ST0 V) m.
  Proof using V w U m HM. ltac2:(PinC.pin_clear [@V; @w; @U; @m; @HM; @L]).
    unfold ainstance, AINSTANCE.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p20) 8 (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208))
      (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 65536))) F1.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p30) 8 (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208))
      (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008))) F2.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p40) 8 (ZLit 4096)) F3.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p48) 8 (ZMul (ZLit 4096) (ZV 226))) F4.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p70) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] I5.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2a8) 1 (ZLit 0)) F6.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p3d8) [C1 (Z_to_bv 8 0)] I7.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p28) 4 (ZLit 18446744073709551615)) F8.
    assert (F8' : rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p28 [C4 (Z_to_bv 64 4294967295)]) by recast
      F8.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p38) 1 (ZLit 0)) F9.
    assert (ESB : al_space_beg L = 4096 * V 208%nat + -4096 * V 209%nat + 65536) by (unfold al_space_beg; cbn [al_V L LV Nat.eqb]; lia).
    split; [rewrite ESB; exact F1|].
    split; [rewrite ESB; unfold K_SPACE_SIZE; replace (4096 * V 208%nat + -4096 * V 209%nat + 65536 + 2 ^ 37)
                                                 with (4096 * V 208%nat + -4096 * V 209%nat + 137439019008) by lia; exact F2|].
    split; [exact F3|]. split; [exact F4|]. split; [exact I5|]. split; [exact F6|]. split; [exact I7|]. split; [exact F8'| exact F9].
  Qed.

  Theorem aquar_glob_const_init : aquar_glob_const m.
  Proof using V m HM. ltac2:(PinC.pin_clear [@V; @m; @HM]).
    unfold aquar_glob_const, AQ_MAX, AQ_MUTEX.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p318) 8 (ZLit 268435456)) F1.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p320) 8 (ZLit 241591905)) F2.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p328) 8 (ZLit 1048576)) F3.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p370) 1 (ZLit 0)) F4.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p371) 1 (ZLit 0)) F5.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p372) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I6.
    split.
    - apply rw_cells_cons; [exact F1|]. apply rw_cells_cons; [exact F2| exact F3].
    - apply rw_cells_cons; [exact F4|]. apply rw_cells_cons; [exact F5| exact I6].
  Qed.

  Theorem aqcache_glob_init : aqcache L m AQ_GCACHE [] [] 0.
  Proof using V w U m HM. ltac2:(PinC.pin_clear [@V; @w; @U; @m; @HM]).
    unfold aqcache, AQ_GCACHE. aimg V m HM constr:(Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p378) [C8 (Z_to_bv 64 0);
      C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] IG.
    split; [exact IG| exact Logic.I].
  Qed.

  Lemma aia_scan : zscanN Tgt_checksum_fuzzer_both_seg_bytes_003 64 (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) = true.
  Proof using . ltac2:(PinC.pin_clear []). vm_cast_no_check (eq_refl true). Qed.

  Theorem aintal_init : aintal false m.
  Proof using V m HM. ltac2:(PinC.pin_clear [@V; @m; @HM]).
    unfold aintal, AIA_FLAG.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN11__sanitizerL30internal_allocator_initializedE) [C1 (Z_to_bv 8 0); C1
      (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] I1.
    split; [exact I1|]. split; [| intros; discriminate].
    mimg V m HM constr:(Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE)
      (Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x81030) IMG. mwr V m HM (ZLit 626688)
      5618384 W.
    assert (EQN : Z.of_N (Z.to_N AIA_SIZE) = AIA_SIZE) by (apply Z2N.id; unfold AIA_SIZE; lia).
    pose proof (img_zero_stk (Z.to_N (AIA_BASE - SEG3)) (Z.to_N AIA_SIZE) m AIA_BASE aia_scan) as K. rewrite EQN in K.
    apply K.
    - unfold AIA_BASE, SEG3. reflexivity.
    - unfold AIA_BASE, AIA_SIZE. lia.
    - intros i Hi. apply IMG. unfold AIA_BASE, AIA_SIZE in Hi. lia.
    - eapply wr_at_sub; [exact W| unfold AIA_BASE; lia| unfold AIA_BASE; lia| unfold AIA_BASE, AIA_SIZE; lia].
  Qed.
End B.
End CANSEC1.
End PBRepInit_B.

Module PBRepInit_C.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr InitMem.
Import ExecF.
Import STree AsanCtrl AsanEmbed. Import PAAsanStart PAAsanStartU.
Import AsanMainEntry.MainExport. Import MainFactsBoth MainEntryBoth.
Import C8_10.PrimaryShadow0.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  BothRuntimeState.ALayout BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.AHeapP.
Import C8_1.AHeapP C8_1.AQConst.
Import BothRuntimeState.ARepQ.
Import C8_1.ARepQ C8_6.ARepInit_kit.
Import PBRepInit_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Section C.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Let L := mkALayout (LV V) w U.

  Lemma top_eq : al_top L = 32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat.
  Proof using rc V w U HP HU. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @HP; @HU; @L]).
    pf V HP (PVar 344 0 1) P344. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10. pf V HP (PVar 0 4294901760 4294967295) P0.
    pf V HP (PRange (ZAdd (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit (-4096)) (ZV 344))) (ZLit 3935)) 0 4095) R.
    unfold two64 in R.
    assert (R' : 0 <= 16 * V 6%nat + -4096 * V 344%nat + 3935 <= 4095).
    { destruct (Z.lt_ge_cases (16 * V 6%nat + -4096 * V 344%nat + 3935) 0) as [NEG|NN].
      - exfalso. rewrite <- (Z.mod_add _ 1) in R by lia. rewrite Z.mod_small in R by lia. lia.
      - rewrite Z.mod_small in R by lia. exact R. }
    unfold al_top, L. rewrite LV_sp0. unfold page_round_up_Z, page_size. Z.div_mod_to_equations. nia.
  Qed.

  Lemma t_eq : al_t L = 4096 * V 227%nat. Proof using V w U. ltac2:(PinC.pin_clear [@V; @w; @U]). reflexivity. Qed.
  Lemma ctx_eq : al_ctx L = 4096 * V 228%nat. Proof using V w U. ltac2:(PinC.pin_clear [@V; @w; @U]). reflexivity. Qed.

  Lemma t_zero : forall i, 80 <= i < 3168 -> m (wa (al_t L + i)) = Some (Z_to_bv 8 0).
  Proof using rc V w U m HM HU. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HU]).
    intros i Hi. mf V m HM (MZero (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 80)) 3088) ZR.
    rewrite t_eq. replace (4096 * V 227%nat + i) with (4096 * V 227%nat + 80 + (i - 80)) by lia. apply ZR. lia.
  Qed.
  Lemma t_wr : wr_at bsegs m (al_t L) 4096.
  Proof using V w U m HM. ltac2:(PinC.pin_clear [@V; @w; @U; @m; @HM]). mwr V m HM (ZMul (ZLit 4096) (ZV 227)) 4096 W.
    rewrite t_eq. exact W. Qed.
  Lemma t_pos : 4096 <= al_t L /\ al_t L + 4096 <= ATOP.
  Proof using rc V w U HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @HP; @HU; @HAT]). pose proof (ao_t _
    (alayout_ok_init V w U HP HU HAT)) as (_ & A & B & _). exact (conj A B). Qed.

  Theorem athread_init : athread L (ST0 V) X0 m.
  Proof using rc V w U m HM HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HP; @HU; @HAT; @L]).
    pose proof t_pos as [T1 T2]. atop_facts.
    unfold athread. split.
    { mf V m HM (MCell (ZMul (ZLit 4096) (ZV 227)) 8 (ZMul (ZLit 4096) (ZV 228))) F0.
      mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 8)) 8 (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 4096) (ZV 10)) (ZMul (ZLit 4096) (ZV 344))))) F8.
      mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 16)) 8 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 4096) (ZV 10)) (ZMul (ZLit 4096) (ZV 344)))) (ZLit (-8388608)))) F16.
      unfold al_bot. rewrite top_eq, t_eq.
      replace (32768 * V 0%nat + (4096 * V 10%nat + 4096 * V 344%nat)) with (32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat) in F8 by lia.
      replace (32768 * V 0%nat + (4096 * V 10%nat + 4096 * V 344%nat) + -8388608) with (32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat - 8388608) in F16 by lia.
      apply rw_cells_cons; [exact F0|]. apply rw_cells_cons; [exact F8|].
      replace (4096 * V 227%nat + Z.of_nat (csize (C8 (Z_to_bv 64 (al_ctx L)))) + Z.of_nat (csize (C8 (Z_to_bv 64 (32768 * V 0%nat + 4096 * V 10%nat + 4096 * V 344%nat)))))
        with (4096 * V 227%nat + 16) by (cbn; lia).
      exact F16. }
    split.
    { mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 40)) 1 (ZLit 0)) F40. rewrite t_eq. exact F40. }
    split.
    { intros c Hc. unfold acache_cells, acache_addr. rewrite get_cls_ST0, max_count_ST0. cbn [c_count aclass0 a_cinit ST0 ainit x_cls X0 xc_cache app length map].
      exists (repeat (Z_to_bv 64 0) 16). unfold K_NUM_CLASSES in Hc.
      split; [| split; [| rewrite repeat_length; reflexivity]].
      - apply zcells; [reflexivity| |].
        + cbn [cells_size csize Nat.add]. intros i Hi. replace (al_t L + 208 + c * 80 + i) with (al_t L + (208 + c * 80 + i)) by lia. apply t_zero. lia.
        + eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia].
      - apply u32arr_zero.
        + intros i Hi. cbn in Hi. replace (al_t L + 208 + c * 80 + 16 + i) with (al_t L + (224 + c * 80 + i)) by lia. apply t_zero. lia.
        + eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia]. }
    split.
    { exists (repeat (Z_to_bv 8 0) 32). apply zcells; [reflexivity| |].
      + cbn [cells_size csize Nat.add]. intros i Hi. replace (al_t L + 2768 + i) with (al_t L + (2768 + i)) by lia. apply t_zero. lia.
      + eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia]. }
    split.
    { exists (repeat (Z_to_bv 64 0) 46). split; [| rewrite repeat_length; reflexivity]. apply u64arr_zero.
      + intros i Hi. cbn in Hi. replace (al_t L + 2800 + i) with (al_t L + (2800 + i)) by lia. apply t_zero. lia.
      + eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia]. }
    mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 227)) (ZLit 3168)) 1 (ZLit 0)) F3168. rewrite t_eq. exact F3168.
  Qed.

  Theorem aqcache_loc_init : aqcache L m (aq_tcache L) [] [] 0.
  Proof using rc V w U m HM HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HP; @HU; @HAT; @L]).
    pose proof t_pos as [T1 T2]. atop_facts.
    unfold aqcache, aq_tcache. split; [| exact I].
    apply zcells; [reflexivity| |].
    - cbn [cells_size csize Nat.add]. intros i Hi. replace (al_t L + 80 + i) with (al_t L + (80 + i)) by lia. apply t_zero. lia.
    - eapply wr_at_sub; [exact t_wr| lia| lia| cbn; lia].
  Qed.
End C.
End CANSEC1.
End PBRepInit_C.

Module PBRepInit_D.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr InitMem.
Import ExecF.
Import STree AsanCtrl AsanEmbed. Import PAAsanStart PAAsanStartU.
Import AsanMainEntry.MainExport. Import MainFactsBoth MainEntryBoth.
Import C8_10.PrimaryShadow0.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  BothRuntimeState.ALayout BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.AHeapP.
Import C8_1.AHeapP C8_6.ARepInit_kit.
Import PBRepInit_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Section D.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Hypothesis SH0 : bshadow0 V m.
  Let L := mkALayout (LV V) w U.

  Lemma sb_eq : al_space_beg L = 4096 * V 208%nat + -4096 * V 209%nat + 65536.
  Proof using rc V w U HU. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @HU; @L; @m]). unfold al_space_beg. cbn [al_V L LV
    Nat.eqb]. lia. Qed.
  Lemma sb_eq' : aspace_beg V = al_space_beg L.
  Proof using rc V w U HU. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @HU; @m; @L]). unfold aspace_beg. rewrite sb_eq. lia.
    Qed.
  Lemma sb_facts : 0x10007fff8000 <= al_space_beg L /\ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP /\ al_space_beg L mod K_ALIGN = 0
                   /\ 0 <= al_space_beg L < 2^47.
  Proof using rc V w U HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @HP; @HU; @HAT; @m; @L]). exact (alayout_space
    _ (alayout_ok_init V w U HP HU HAT)). Qed.

  Lemma ri_zero : forall i, 0 <= i < 4096 -> m (wa (al_space_beg L + K_SPACE_SIZE + i)) = Some (Z_to_bv 8 0).
  Proof using rc V w U m HM HU. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HU; @L]).
    intros i Hi. mf V m HM (MZero (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008)) 4096) ZR.
    rewrite sb_eq. unfold K_SPACE_SIZE. replace (4096 * V 208%nat + -4096 * V 209%nat + 65536 + 2 ^ 37 + i)
      with (4096 * V 208%nat + -4096 * V 209%nat + 137439019008 + i) by lia. apply ZR. lia.
  Qed.
  Lemma ri_wr : wr_at bsegs m (al_space_beg L + K_SPACE_SIZE) 4096.
  Proof using rc V w U m HM HU. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HU; @L]).
    mwr V m HM (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 208)) (ZMul (ZLit (-4096)) (ZV 209))) (ZLit 137439019008)) 4096 W.
    rewrite sb_eq. unfold K_SPACE_SIZE. replace (4096 * V 208%nat + -4096 * V 209%nat + 65536 + 2 ^ 37)
      with (4096 * V 208%nat + -4096 * V 209%nat + 137439019008) by lia. exact W.
  Qed.

  Ltac ri_cells c Hc :=
    apply zcells; [reflexivity
      | cbn [cells_size csize Nat.add]; intros i Hi; unfold aregion_info, ARI_STRIDE;
        match goal with |- m (wa ?x) = _ => replace x with (al_space_beg L + K_SPACE_SIZE + (x - (al_space_beg L + K_SPACE_SIZE))) by lia end;
        apply ri_zero; lia
      | unfold aregion_info, ARI_STRIDE; eapply wr_at_sub; [exact ri_wr| unfold K_SPACE_SIZE; lia| lia| cbn; lia] ].

  Theorem aregion_cells_init : forall c, 1 <= c < K_NUM_CLASSES -> aregion_cells L (ST0 V) m c.
  Proof using rc V w U m HM HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HP; @HU; @HAT; @L]).
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    unfold aregion_cells. rewrite get_cls_ST0. cbn [c_num_freed c_mapped_free_array c_allocated_user c_mapped_user aclass0].
    split; [ri_cells c Hc|]. split; [ri_cells c Hc|].
    split; [exists (repeat (Z_to_bv 8 0) 4); ri_cells c Hc|].
    split; [ri_cells c Hc|]. exists (repeat (Z_to_bv 8 0) 56); ri_cells c Hc.
  Qed.

  Lemma shad_add : forall a k, a mod 8 = 0 -> shad (a + k) = shad a + k / 8.
  Proof using rc U HU. ltac2:(PinC.pin_clear [@rc; @U; @HU; @m; @L]). intros a k Ha. unfold shad. rewrite
    !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. nia. Qed.
  Lemma shlen_eq : forall n, shlen n = n / 8.
  Proof using rc U HU. ltac2:(PinC.pin_clear [@rc; @U; @HU; @m; @L]). intros n. unfold shlen. rewrite Z.shiftr_div_pow2
    by lia. reflexivity. Qed.

  Theorem afreearray_init : forall c, 1 <= c < K_NUM_CLASSES -> afreearray L (ST0 V) X0 m c.
  Proof using rc V w U m HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HP; @HU; @HAT; @L]).
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    unfold afreearray. rewrite get_cls_ST0. cbn [c_num_freed c_mapped_free_array aclass0 x_cls X0 xc_free map].
    unfold afreearr, aregion, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296.
    split; [apply u32arr_nil; lia|]. split.
    - exists []. rewrite Z.add_0_r. change (Z.to_nat (0 - 4 * 0)) with 0%nat. apply rw_cells_CB0; lia.
    - exists []. change (Z.to_nat (shlen 0)) with 0%nat. apply rw_cells_CB0; unfold shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Theorem aslots_init : forall c, 1 <= c < K_NUM_CLASSES -> aslots L (ST0 V) X0 m c.
  Proof using rc V w U m HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HP; @HU; @HAT; @L]).
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    unfold aslots. rewrite get_cls_ST0, ndist_ST0. cbn [c_allocated_user c_mapped_user aclass0]. split; [intros k Hk; lia|].
    exists []. unfold aregion, K_REGION. change (2^32) with 4294967296. rewrite Z.add_0_r. change (Z.to_nat (0 - 0)) with 0%nat. apply rw_cells_CB0; lia.
  Qed.

  Theorem aslot_shadow_init : forall c, 1 <= c < K_NUM_CLASSES -> aslot_shadow L (ST0 V) X0 m c.
  Proof using rc V w U m HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HP; @HU; @HAT; @L]).
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    unfold aslot_shadow. rewrite get_cls_ST0, ndist_ST0. cbn [c_allocated_user c_mapped_user aclass0]. split; [intros k Hk; lia|].
    unfold fill_at, aregion, K_REGION. change (2^32) with 4294967296. rewrite Z.add_0_r. change (Z.to_nat (shlen (0 - 0))) with 0%nat. cbn [repeat].
    apply rw_cells_CB0; unfold shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia.
  Qed.

  Theorem ashadow_avail_init : forall c, 1 <= c < K_NUM_CLASSES -> ashadow_avail L (ST0 V) m c.
  Proof using rc V w U m HP HU HAT SH0. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HP; @HU; @HAT; @SH0; @L]).
    intros c Hc. unfold K_NUM_CLASSES in Hc. pose proof sb_facts as (S1 & S2 & S3 & S4). unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in S1, S2, S3, S4.
    destruct (primary_shadow0 V m SH0 HP) as [Z0' W0]. rewrite sb_eq' in Z0', W0.
    assert (A8 : al_space_beg L mod 8 = 0) by (clear - S3; Z.div_mod_to_equations; lia).
    unfold ashadow_avail. rewrite get_cls_ST0. cbn [c_mapped_user c_mapped_free_array aclass0]. rewrite !Z.add_0_r, !Z.sub_0_r.
    unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX. change (2^32) with 4294967296.
    replace (shad (al_space_beg L + c * 4294967296 + 3758096384)) with (shad (al_space_beg L) + (c * 536870912 + 469762048))
      by (unfold shad; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - A8; Z.div_mod_to_equations; lia).
    replace (shad (al_space_beg L + c * 4294967296)) with (shad (al_space_beg L) + c * 536870912)
      by (unfold shad; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - A8; Z.div_mod_to_equations; lia).
    rewrite !shlen_eq. change (3758096384 / 8) with 469762048. change (536870912 / 8) with 67108864.
    split; split.
    - intros i Hi. replace (shad (al_space_beg L) + c * 536870912 + i) with (shad (al_space_beg L) + (c * 536870912 + i)) by lia. apply Z0'. lia.
    - eapply wr_at_sub; [exact W0| unfold shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia| lia| lia].
    - intros i Hi. replace (shad (al_space_beg L) + (c * 536870912 + 469762048) + i) with (shad (al_space_beg L) + (c * 536870912 + 469762048 + i)) by lia. apply Z0'. lia.
    - eapply wr_at_sub; [exact W0| unfold shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia| lia| lia].
  Qed.
End D.
End CANSEC1.
End PBRepInit_D.

Module PBRepInit_E.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr InitMem.
Import ExecF Shadow.
Import STree AsanCtrl AsanEmbed. Import PAAsanStart PAAsanStartU.
Import AsanMainEntry.MainExport. Import MainFactsBoth.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  BothRuntimeState.ALayout BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.AHeapP.
Import C8_1.AHeapP C8_6.ARepInit_kit.
Import PBRepInit_A.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac lit_divs := repeat match goal with |- context [?a / ?b] =>
  let v := eval vm_compute in (a / b) in lazymatch v with Zpos _ => change (a / b) with v | Z0 => change (a / b) with v end end.

Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Section E.
  Variables (lz : list (word * word)) (AL : word -> Prop) (V : nat -> Z) (w : bool) (U : list (list Z)).
  Hypothesis A0I : forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Let L := mkALayout (LV V) w U.
  Let RNG := fp_ok lz AL.
  Hypothesis ASH0 : forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
    shad (aregion L c) - 4096 <= bv_unsigned p < shad (aregion L c) + shlen UWIN -> AL p.

  Lemma page_base_of_val : forall z, 0 <= z < 2^64 -> bv_unsigned (page_base_of z) = z / 4096 * 4096.
  Proof using rc U HU. ltac2:(PinC.pin_clear [@rc; @U; @HU]).
    intros z Hz. unfold page_base_of, page_size. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|].
    unfold bv_modulus. change (2 ^ Z.of_N 64) with (2^64). Z.div_mod_to_equations. lia.
  Qed.

  Lemma vis_rng_gen : forall b n lo len,
    In (pagedown b, pageup (b + n)) (allow_of 2147450880 V both_vis) ->
    b <= lo -> lo + len <= b + n -> 0 <= lo -> lo + len <= 2^64 ->
    rng RNG lo len.
  Proof using rc lz AL V U A0I HU. ltac2:(PinC.pin_clear [@rc; @lz; @AL; @V; @U; @A0I; @HU; @p]).
    intros b n lo len HIN H1 H2 H3 H4. apply rng_fp_ok_allowed; [lia| lia|].
    intros p (z & Hz & ->). pose proof (page_base_of_val z ltac:(lia)) as PV.
    apply A0I; [rewrite PV; Z.div_mod_to_equations; lia|].
    exists (pagedown b, pageup (b + n)). split; [exact HIN|]. cbn [fst snd]. rewrite PV. unfold pagedown, pageup.
    Z.div_mod_to_equations. nia.
  Qed.

  Lemma allow_in_app : forall k bn, nth_error both_vis k = Some bn ->
    In (pagedown (zv V (fst bn)), pageup (zv V (fst bn) + zv V (snd bn))) (allow_of 2147450880 V both_vis)
    /\ In (pagedown (2147450880 + zv V (fst bn) / 8), pageup (2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8)) (allow_of 2147450880 V both_vis).
  Proof using V. ltac2:(PinC.pin_clear [@V]).
    intros k bn Hk. unfold allow_of. split; apply in_flat_map; exists bn; split; try (eapply nth_error_In; exact Hk); cbn; tauto.
  Qed.

  Lemma vis_rng : forall k bn lo len, nth_error both_vis k = Some bn ->
    zv V (fst bn) <= lo -> lo + len <= zv V (fst bn) + zv V (snd bn) -> 0 <= lo -> lo + len <= 2^64 -> rng RNG lo len.
  Proof using rc lz AL V U A0I HU. ltac2:(PinC.pin_clear [@rc; @lz; @AL; @V; @U; @A0I; @HU]). intros k bn lo len Hk H1
    H2 H3 H4. eapply vis_rng_gen; [exact (proj1 (allow_in_app k bn Hk))| lia| lia| lia| lia]. Qed.

  Lemma vis_rng_sh : forall k bn lo len, nth_error both_vis k = Some bn ->
    2147450880 + zv V (fst bn) / 8 <= lo -> lo + len <= 2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8 -> 0 <= lo -> lo + len <= 2^64 ->
    rng RNG lo len.
  Proof using rc lz AL V U A0I HU. ltac2:(PinC.pin_clear [@rc; @lz; @AL; @V; @U; @A0I; @HU]).
    intros k bn lo len Hk H1 H2 H3 H4.
    eapply (vis_rng_gen (2147450880 + zv V (fst bn) / 8) ((zv V (fst bn) + zv V (snd bn)) / 8 - zv V (fst bn) / 8)); [| lia| lia| lia| lia].
    replace (2147450880 + zv V (fst bn) / 8 + ((zv V (fst bn) + zv V (snd bn)) / 8 - zv V (fst bn) / 8)) with (2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8) by lia.
    exact (proj2 (allow_in_app k bn Hk)).
  Qed.

  Lemma rng_empty : forall b, 0 <= b <= 2^64 -> rng RNG b 0.
  Proof using rc lz AL U HU. ltac2:(PinC.pin_clear [@rc; @lz; @AL; @U; @HU]). intros b Hb. apply rng_fp_ok; [lia| lia|].
    intros z Hz. lia. Qed.

  Lemma obj_rng : forall k a n, nth_error both_vis k = Some (ZMul (ZLit 4096) (ZV a), ZLit n) ->
    4096 <= 4096 * V a -> 4096 * V a + n <= ATOP -> rng RNG (4096 * V a) n.
  Proof using rc lz AL V U A0I HU. ltac2:(PinC.pin_clear [@rc; @lz; @AL; @V; @U; @A0I; @HU]). intros k a n Hk H1 H2.
    atop_facts. eapply (vis_rng k); [exact Hk| cbn; lia| cbn; lia| lia| lia]. Qed.

  Theorem arng_init : arng L RNG (ST0 V).
  Proof using rc lz AL V w U A0I HP HU HAT ASH0. ltac2:(PinC.pin_clear [@rc; @lz; @AL; @V; @w; @U; @A0I; @HP; @HU; @HAT;
    @ASH0; @L; @p]).
    pose proof (alayout_ok_init V w U HP HU HAT) as ALO.
    pose proof (ao_t _ ALO) as (_ & T1 & T2 & _). pose proof (ao_ctx _ ALO) as (_ & C1 & C2 & _). pose proof (ao_nodes _ ALO) as (_ & N1 & N2 & _).
    pose proof (ao_store _ ALO) as (_ & S1 & S2 & _). pose proof (ao_fake _ ALO) as (_ & F1 & F2 & _). pose proof (ao_dtls _ ALO) as (_ & D1 & D2 & _).
    pose proof (alayout_space _ ALO) as (B1 & B2 & B3 & B4). pose proof (ao_ptr _ ALO) as (_ & P1 & P2 & _).
    revert T1 T2 C1 C2 N1 N2 S1 S2 F1 F2 D1 D2 B1 B2 B3 B4 P1 P2.
    unfold al_t, al_ctx, al_nodes, al_store, al_fake, al_dtls, al_ptr_array, K_SPACE_SIZE, K_SPACE_EXTRA. cbv [al_V LV Nat.eqb].
    intros T1 T2 C1 C2 N1 N2 S1 S2 F1 F2 D1 D2 B1 B2 B3 B4 P1 P2.
    unfold L in *.
    assert (ESB : al_space_beg (mkALayout (LV V) w U) = 4096 * V 208%nat + -4096 * V 209%nat + 65536) by (rewrite LV_space_beg; lia).
    rewrite ?ESB in B1, B2, B3, B4.
    unfold arng, al_t, al_ctx, al_nodes, al_store, al_fake, al_dtls, al_ptr_array. cbn [al_V LV Nat.eqb]. rewrite ESB.
    split; [eapply (vis_rng 11); [reflexivity| cbn; lia| cbn; lia| lia| lia]|].
    split; [eapply (obj_rng 7); [reflexivity| lia| atop_facts; lia]|].
    split; [eapply (obj_rng 6); [reflexivity| lia| atop_facts; lia]|].
    split; [eapply (obj_rng 2); [reflexivity| lia| atop_facts; lia]|].
    split; [eapply (obj_rng 1); [reflexivity| lia| atop_facts; lia]|].
    split.
    { unfold K_SPACE_SIZE, K_SPACE_EXTRA. eapply (vis_rng 8); [reflexivity| | | lia| lia];
        cbn [fst snd zv nth_error both_vis both_vis_app app]; lia. }
    split; [eapply (obj_rng 3); [reflexivity| lia| atop_facts; lia]|].
    split.
    { rewrite shad_div. unfold shlen, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      eapply (vis_rng_sh 3); [reflexivity| | | |]; cbn -[Z.div Z.mul]; Z.div_mod_to_equations; lia. }
    split; [eapply (obj_rng 4); [reflexivity| lia| atop_facts; lia]|].
    split.
    { intros c Hc. rewrite get_cls_ST0. cbn [c_mapped_user c_mapped_free_array aclass0]. change (shlen 0) with 0.
      unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. change (2^32) with 4294967296.
      repeat split; apply rng_empty; rewrite ?shad_div; unfold AsanEmbed.ASHOFF; try (Z.div_mod_to_equations; lia); lia. }
    split.
    { cbn [a_nres ST0 ainit]. change (8 * 0) with 0. apply rng_empty. change (al_V L 239%nat) with (V 226%nat). atop_facts. lia. }
    split. { unfold RSEC, sec_chunks_of, achunks. cbn [a_live a_qloc a_qglob ST0 ainit app flat_map]. rewrite map_to_list_empty. constructor. }
    intros c Hc.
    assert (SBA : shad (aregion L c) mod 4096 = 0 /\ 4096 <= shad (aregion L c) /\ shad (aregion L c) + shlen UWIN <= 2^64 /\ 0 <= shlen UWIN).
    { unfold L, aregion, K_REGION, UWIN, K_NUM_CLASSES in *. change (shlen 1073741824) with 134217728. rewrite shad_div, ESB. unfold AsanEmbed.ASHOFF in *. clear -B1 B2 B3 B4 Hc. unfold K_ALIGN in B3. change (2^32) with 4294967296. Z.div_mod_to_equations. lia. }
    unfold L in SBA. destruct SBA as (SBA & SB0 & SB1 & SB2).
    apply rng_fp_ok_allowed; [clear -SB0; lia| clear -SB1; lia|].
    intros p (z & Hz & ->). pose proof (page_base_of_val z ltac:(clear -Hz SB0 SB1; lia)) as PV. apply (ASH0 c); [rewrite PV; clear; Z.div_mod_to_equations; lia| exact Hc|].
    rewrite PV. clear -Hz SBA. Z.div_mod_to_equations. lia.
  Qed.
End E.
End CANSEC1.
End PBRepInit_E.

Module PBRepInit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr InitMem.
Import ExecF.
Import STree AsanCtrl AsanEmbed. Import PAAsanStart PAAsanStartU.
Import AsanMainEntry.MainExport. Import MainFactsBoth MainEntryBoth.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  BothRuntimeState.ALayout BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.AHeapP.
Import C8_1.AHeapP C8_1.AQConst.
Import BothRuntimeState.ARepQ.
Import C8_1.ARepQ.
Import BothRuntimeState.ADepot_iface BothRuntimeState.ADepot.
Import C8_1.ADepot C8_7.ADepot_init C8_1.F_adepot C8_11.AInstance C8_6.ARepInit_kit.
Import PBRepInit_A PBRepInit_B PBRepInit_C PBRepInit_D PBRepInit_E.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts B ::=
  C8_1.Defaults_ShadowTac.acc_facts_default B.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1. Context {rc : runConstT}.
Section Init.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Hypothesis SH0 : bshadow0 V m.
  Let L := mkALayout (LV V) w U.

  Theorem AQUAR_init : AQUAR L (ST0 V) X0 m.
  Proof using rc V w U m HM HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HP; @HU; @HAT; @L]).
    exists qconc0. unfold AQUAR_at. cbn [q_loc q_glob q_ia qconc0 a_qloc a_qglob a_qloc_bytes a_qglob_bytes ST0 ainit].
    split; [exact (aquar_glob_const_init V m HM)|].
    split; [exact (aqcache_loc_init V w U m HM HP HU HAT)|].
    split; [exact (aqcache_glob_init V w U m HM)|].
    split; [exact (aintal_init V m HM)|].
    split; [exact (qcoupled_init L V)| exact (qnum_init V)].
  Qed.

  Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (DEP : alayout -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
  Hypothesis HQ : AQ L (ST0 V) X0 m.
  Hypothesis HS : ASEC L (ST0 V) X0 m.
  Hypothesis HD : DEP L m.
  Let H := mkAHoles AQ ASEC DEP AFK.

  Theorem AREP_init : AREP H L (ST0 V) X0 m.
  Proof using rc V w U m HM HP HU HAT SH0 AQ ASEC DEP AFK HQ HS HD. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM;
    @HP; @HU; @HAT; @SH0; @AQ; @ASEC; @DEP; @AFK; @HQ; @HS; @HD; @H]).
    unfold AREP. cbn [ah_quar ah_sec ah_depot H].
    split; [exact (awf_init V w U HP HU HAT)|].
    split; [exact (arep_rt_init V w U m HM)|].
    split; [exact (ainstance_init V w U m HM)|].
    split; [exact (athread_init V w U m HM HP HU HAT)|].
    split.
    { intros c Hc. split; [exact (aregion_cells_init V w U m HM HP HU HAT c Hc)|]. split; [exact (afreearray_init V w U m HP HU HAT c Hc)|].
      split; [exact (aslots_init V w U m HP HU HAT c Hc)| exact (aslot_shadow_init V w U m HP HU HAT c Hc)]. }
    split; [exact HQ|]. split; [exact HS|]. split; [exact HD|].
    split; [exact (arelro_init V m HM)|].
    split; [exact (arep_rt2_init V m HM)|].
    split; [intros c Hc; exact (ashadow_avail_init V w U m HP HU HAT SH0 c Hc)|].
    exact (arep_rt3_init V m HM).
  Qed.

  Variables (lz : list (word * word)) (AL : word -> Prop).
  Hypothesis A0I : forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p.
  Hypothesis ASH0 : forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
    shad (aregion L c) - 4096 <= bv_unsigned p < shad (aregion L c) + shlen UWIN -> AL p.
  Hypothesis HF : AFK L [] m.

  Theorem AHEAP_P_init : AHEAP_P H L (fp_ok lz AL) (ST0 V) [] m.
  Proof using rc V w U m HM HP HU HAT SH0 AQ ASEC DEP AFK HQ HS HD lz AL A0I ASH0 HF. ltac2:(PinC.pin_clear [@rc; @V;
    @w; @U; @m; @HM; @HP; @HU; @HAT; @SH0; @AQ; @ASEC; @DEP; @AFK; @HQ; @HS; @HD; @lz; @AL; @A0I; @ASH0; @HF; @L]).
    split; [exact (alayout_ok_init V w U HP HU HAT)|].
    split; [exact (arng_init lz AL V w U A0I HP HU HAT ASH0)|].
    split; [exists X0; split; [exact AREP_init| exact (ablocks_init L _)]|].
    exact HF.
  Qed.
End Init.

Corollary AHEAP_P_init_fake :
  forall (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (DEP : alayout -> amem -> Prop)
         (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem) (lz : list (word * word)) (AL : word -> Prop),
    Forall (mfact_ok bsegs V m) both_mem_facts -> Forall (pfact_ok V) both_pure_facts -> (length U <= Z.to_nat AUMAX)%nat ->
    32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP -> bshadow0 V m ->
    AQ (mkALayout (LV V) w U) (ST0 V) X0 m -> ASEC (mkALayout (LV V) w U) (ST0 V) X0 m -> DEP (mkALayout (LV V) w U) m ->
    (forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p) ->
    (forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
       shad (aregion (mkALayout (LV V) w U) c) - 4096 <= bv_unsigned p < shad (aregion (mkALayout (LV V) w U) c) + shlen UWIN -> AL p) ->
    AHEAP_P (mkAHoles AQ ASEC DEP AFK0) (mkALayout (LV V) w U) (fp_ok lz AL) (ST0 V) [] m.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @AQ; @ASEC; @DEP; @V; @w; @U; @m; @lz; @AL; @HM; @HP; @HU; @HAT; @SH0; @HQ;
  @HS; @HD; @A0I]).
  intros AQ ASEC DEP V w U m lz AL HM HP HU HAT SH0 HQ HS HD A0I ASH0.
  apply AHEAP_P_init; try assumption. intros c F n HIn. exact HIn.
Qed.

Corollary AHEAP_P_init_quar_fake :
  forall (ASEC : alayout -> astate -> aconc -> amem -> Prop) (DEP : alayout -> amem -> Prop)
         (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem) (lz : list (word * word)) (AL : word -> Prop),
    Forall (mfact_ok bsegs V m) both_mem_facts -> Forall (pfact_ok V) both_pure_facts -> (length U <= Z.to_nat AUMAX)%nat ->
    32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP -> bshadow0 V m ->
    ASEC (mkALayout (LV V) w U) (ST0 V) X0 m -> DEP (mkALayout (LV V) w U) m ->
    (forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p) ->
    (forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
       shad (aregion (mkALayout (LV V) w U) c) - 4096 <= bv_unsigned p < shad (aregion (mkALayout (LV V) w U) c) + shlen UWIN -> AL p) ->
    AHEAP_P (mkAHoles AQUAR ASEC DEP AFK0) (mkALayout (LV V) w U) (fp_ok lz AL) (ST0 V) [] m.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @ASEC; @DEP; @V; @w; @U; @m; @lz; @AL; @HM; @HP; @HU; @HAT; @SH0; @HS; @HD;
  @A0I]).
  intros ASEC DEP V w U m lz AL HM HP HU HAT SH0 HS HD A0I ASH0.
  apply AHEAP_P_init_fake; try assumption. apply AQUAR_init; assumption.
Qed.

Corollary AHEAP_P_init_qdf :
  forall (ASEC : alayout -> astate -> aconc -> amem -> Prop)
         (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem) (lz : list (word * word)) (AL : word -> Prop),
    Forall (mfact_ok bsegs V m) both_mem_facts -> Forall (mfact_ok bsegs V m) (both_mem_facts_w w) -> Forall (pfact_ok V) both_pure_facts ->
    (length U <= 4096)%nat -> Forall (fun u => (length u <= 254)%nat) U ->
    32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP -> bshadow0 V m ->
    ASEC (mkALayout (LV V) w U) (ST0 V) X0 m ->
    (forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p) ->
    (forall c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
       shad (aregion (mkALayout (LV V) w U) c) - 4096 <= bv_unsigned p < shad (aregion (mkALayout (LV V) w U) c) + shlen UWIN -> AL p) ->
    AHEAP_P (mkAHoles AQUAR ASEC (ADEPOT adepot_iface) AFK0) (mkALayout (LV V) w U) (fp_ok lz AL) (ST0 V) [] m.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @ASEC; @V; @w; @U; @m; @lz; @AL; @HM; @HP; @HU; @HAT; @SH0; @HS; @A0I]).
  intros ASEC V w U m lz AL HM HMw HP HU HU' HAT SH0 HS A0I ASH0.
  apply AHEAP_P_init_quar_fake; try assumption. cbn [ADEPOT adepot_iface]. apply adepot_init; assumption.
Qed.
End CANSEC1.
End PBRepInit.

Module PBRepInit_S.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr InitMem.
Import ExecF.
Import STree AsanCtrl AsanEmbed. Import PAAsanStart PAAsanStartU.
Import AsanMainEntry.MainExport. Import MainFactsBoth MainEntryBoth.
Import C8_10.PrimaryShadow0.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  BothRuntimeState.ALayout BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.ARepFrame BothRuntimeState.AHeapP.
Import C8_1.AHeapP.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ACanary
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.APoisonR_iface.
Import C8_11.ASec C8_6.ARepInit_kit.
Import PBRepInit_A PBRepInit_D.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variables (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HU : (length U <= Z.to_nat AUMAX)%nat.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Hypothesis SH0 : bshadow0 V m.
  Let L := mkALayout (LV V) w U.

  Lemma premap_cells_init : premap_cells m.
  Proof using rc V U m HM HU. ltac2:(PinC.pin_clear [@rc; @V; @U; @m; @HM; @HU]).
    unfold premap_cells.
    aimg V m HM 0x998b8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE)] I1.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE) 8 (ZLit 4096)) F1.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p90) 8 (ZLit 0)) F2.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pd8) 8 (ZLit 1103823372544)) F3.
    assert (F3' : rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pd8 [C1 (Z_to_bv 8 0);
      C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1);
                                           C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]) by recast F3.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf0) 8 (ZLit 72339073309605888))
      F4.
    assert (F4' : rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf0 [C1 (Z_to_bv 8 0);
      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
                                           C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) by recast F4.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s___libc_p30) 8 (ZLit 4096)) F6.
    split; [exact I1|]. split; [exact F1|]. split; [exact F2|]. split; [exact F3'|]. split; [exact F4'|]. split; [apply premap_canary_any| exact F6].
  Qed.

  Lemma asec_inst_init : asec_inst L m.
  Proof using rc V w U m HM HU. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HU]).
    unfold asec_inst.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p50) 8 (ZMul (ZLit 4096) (ZV 226))) F1.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p80) [C1 (Z_to_bv 8 0)] I2.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p88) [CB 32 (repeat (Z_to_bv 8 0) 32)] I3.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pa8) [CB 512 (repeat (Z_to_bv 8 0) 512)] I4.
    mf V m HM (MZeroC (ZLit Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2a9) 3) F5.
    assert (F5' : rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2a9 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
      C1 (Z_to_bv 8 0)]) by recast F5.
    aimg V m HM constr:(Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2c0) [CB 16 (repeat (Z_to_bv 8 0) 16)] I6.
    split; [exact F1|]. split; [exists (Z_to_bv 8 0); exact I2|]. split; [exists (repeat (Z_to_bv 8 0) 32); exact I3|].
    split; [exists (repeat (Z_to_bv 8 0) 512); exact I4|]. split; [exact F5'|]. exists (repeat (Z_to_bv 8 0) 16); exact I6.
  Qed.

  Lemma asec_arr_init : asec_arr L (ST0 V) [] m.
  Proof using rc V w U m HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HP; @HU; @HAT; @L]).
    pose proof (ao_ptr _ (alayout_ok_init V w U HP HU HAT)) as (_ & P1 & P2). atop_facts. change (mkALayout (LV V) w U) with L in P1, P2.
    exists []. split; [apply Permutation_refl|]. cbn [map a_nsec a_nres ST0 ainit].
    split; [apply u64arr_nil; lia|]. split; [| intros i ch Hi; destruct i; discriminate].
    exists []. rewrite Z.add_0_r. change (Z.to_nat (8 * (0 - 0))) with 0%nat. apply rw_cells_CB0; lia.
  Qed.

  Lemma asec_wf_init : asec_wf L (ST0 V) [].
  Proof using rc V w U HP HU HAT. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @HP; @HU; @HAT]).
    unfold asec_wf. split; [exact (alayout_ok_init V w U HP HU HAT)|]. cbn. split; [reflexivity|]. split; [split; [reflexivity| lia]|]. split; [reflexivity|]. split; [lia|].
    split; [constructor| exact sec_disjoint_nil].
  Qed.

  Lemma aprim0_init : aprim0 L m.
  Proof using rc V w U m HP HU SH0. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HP; @HU; @SH0; @L]).
    unfold aprim0. destruct (primary_shadow0 V m SH0 HP) as [Z0 W0]. rewrite (sb_eq' V w U HU) in Z0, W0. change (mkALayout (LV V) w U) with L in Z0, W0.
    unfold K_REGION. rewrite BothRuntimeState.ARepFrame.shlen_div. change (2 ^ 32 / 8) with 536870912. change (2^34)
      with 17179869184 in Z0, W0.
    split; [intros i Hi; apply Z0; lia|].
    destruct W0 as (W1 & W2 & W3). split; [exact W1|]. split; [lia|]. intros i Hi. apply W3. lia.
  Qed.

  Lemma ashz_init : ashz L [] m.
  Proof using rc V w U m HM HP HU HAT SH0. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HP; @HU; @HAT; @SH0; @L]).
    intros x Hx HF _. pose proof SH0 as SZ. unfold K_HIGH_MEM, AIMG_HI, KLS in Hx.
    pf V HP (PVar 208 4295491576 34326181871) P208. pf V HP (PVar 209 0 15) P209.
    pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 10 0 7) P10. pf V HP (PVar 6 0 255) P6.
    unfold astartup_hulls in HF. cbv [al_V L LV Nat.eqb] in HF.
    unfold al_store, al_nodes, al_fake, al_dtls, al_ctx, al_t, al_res, al_ptr_array in HF. cbv [al_V L LV Nat.eqb] in HF.
    repeat lazymatch type of HF with
           | Forall _ (_ :: _) => let H1 := fresh "NH" in pose proof (Forall_inv HF) as H1; cbn [fst snd] in H1; apply Forall_inv_tail in HF
           | _ => clear HF
           end.
    assert (SX : shad x = ASHOFF + x / 8) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity). unfold ASHOFF in SX.
    destruct (Z.lt_ge_cases x (32768 * V 0%nat + 4096 * V 10%nat - 8388608)) as [LOW|WIN].
    - apply SZ.
      + unfold bshadow. rewrite SX. clear -Hx HAT P0 P6 P10. atop_facts. Z.div_mod_to_equations. lia.
      + intros (bn & Hin & Hr). rewrite SX in Hr. unfold ASHOFF in Hr. unfold both_vis_app in Hin. cbn [In] in Hin.
        repeat (destruct Hin as [<- | Hin];
          [ cbn [fst snd zv] in Hr;
            first [ match reverse goal with NHk : ~ _ |- _ => solve [clear -Hr NHk P208 P209 P0 P10 Hx LOW; Z.div_mod_to_equations; lia] end
                  | solve [clear -Hr P208 P209 P0 P10 Hx LOW; Z.div_mod_to_equations; lia]
                  | match goal with NHk : ~ _ |- _ => solve [clear -Hr NHk P208 P209 P0 P10 Hx LOW; Z.div_mod_to_equations; lia] end ]
          | try (match reverse goal with NHk : ~ _ |- _ => clear NHk end) ]).
        exact Hin.
    - mf V m HM (MZeroS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))) ZW.
      rewrite SX.
      replace (2147450880 + x / 8) with (4096 * V 0%nat + 512 * V 10%nat + 2146402304 + (x / 8 - 4096 * V 0%nat - 512 * V 10%nat + 1048576))
        by (clear; lia).
      apply ZW. clear -Hx WIN HAT P0 P6 P10. atop_facts. Z.div_mod_to_equations. lia.
  Qed.

  Theorem ASECc_init : ASECc [] L (ST0 V) X0 m.
  Proof using rc V w U m HM HP HU HAT SH0. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HP; @HU; @HAT; @SH0]).
    split; [exact asec_wf_init|]. split; [exact asec_arr_init|]. split; [exact asec_inst_init|]. split; [exact aprim0_init| exact ashz_init].
  Qed.

  Lemma sec_chunks_of_ST0 : sec_chunks_of (ST0 V) = [].
  Proof using V. ltac2:(PinC.pin_clear [@V]). unfold sec_chunks_of, achunks, ST0, ainit. cbn. rewrite
    ?map_to_list_empty. reflexivity. Qed.

  Theorem ASEC_of_init : ASEC_of L (ST0 V) X0 m.
  Proof using rc V w U m HM HP HU HAT SH0. ltac2:(PinC.pin_clear [@rc; @V; @w; @U; @m; @HM; @HP; @HU; @HAT; @SH0]).
    unfold ASEC_of. rewrite sec_chunks_of_ST0. exact ASECc_init. Qed.
End S.
End CANSEC1.
End PBRepInit_S.

Module PBRepInit_glue.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr InitMem ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX.
Import STree AsanCtrl AsanEmbed AsanProgDeps ProgA. Import PAAsanStart PAAsanStartU.
Import AsanMainEntry.MainExport. Import MainFactsBoth MainEntryBoth.
Import AMainBoth.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  BothRuntimeState.ALayout BothRuntimeState.ARep.
Import C8_1.ARep.
Import BothRuntimeState.AHeapP.
Import C8_1.AHeapP C8_1.AQConst.
Import BothRuntimeState.ARepQ.
Import C8_1.ARepQ.
Import BothRuntimeState.ADepot_iface BothRuntimeState.ADepot.
Import C8_1.ADepot C8_7.ADepot_init C8_1.F_adepot C8_11.AInstance.
Import BothRuntimeState.ARepFrame.
Import C8_6.ARepInit_kit.
Import PBRepInit_A PBRepInit_D PBRepInit PBMain_asm.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1. Context {rc : runConstT}.
Section Glue.
  Variable A0 : (nat -> Z) -> alw.
  Hypothesis A0I : A0_init_stmt A0.
  Hypothesis ASH : forall V c (p : word), bv_unsigned p mod 4096 = 0 -> 1 <= c < K_NUM_CLASSES ->
    shad (a_space_beg0 V + c * K_REGION) - 4096 <= bv_unsigned p < shad (a_space_beg0 V + c * K_REGION) + shlen UWIN -> 0 <= shad (a_space_beg0 V) -> A0 V p.
  Variable U : list (list Z).
  Hypothesis HU : (length U <= 4096)%nat.
  Hypothesis HU' : Forall (fun u => (length u <= 254)%nat) U.
  Variable ASEC : alayout -> astate -> aconc -> amem -> Prop.

  Theorem aheapP_at_main : forall en inp w V m ms mo,
    valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp ->
    bmain_open en inp w V m ms mo -> atop_of (en_sp en) = ATOP ->
    ASEC (mkALayout (LV V) w U) (ainit (a_space_beg0 V) (a_ptr_array0 V)) X0 m ->
    AHEAP_P (mkAHoles AQUAR ASEC (ADEPOT adepot_iface) AFK0) (mkALayout (LV V) w U) (RNG0 A0 V mo)
            (aps_m (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP)) [] m.
  Proof using rc A0 A0I ASH U HU HU' ASEC. ltac2:(PinC.pin_clear [@rc; @A0; @A0I; @ASH; @U; @HU; @HU'; @ASEC; @p]).
    intros en inp w V m ms mo _ _ HM HA HS.
    (* bmain_open has bmain_at's argv-facts conjunct (AS/MainEntryBoth) *)
    pose proof HM as (_ & _ & PIN & HMF & HPF & _ & _ & _ & _ & SH0 & _).
    apply Forall_app in HMF as [HMF HMW]. apply Forall_app in HPF as [HPF _].
    assert (HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP).
    { destruct PIN as (_ & _ & _ & USP & _). rewrite USP. exact HA. }
    change (aps_m (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP)) with (ST0 V).
    unfold RNG0. apply AHEAP_P_init_qdf; try assumption.
    - intros p Hp Ha. apply A0I; assumption.
    - assert (E : al_space_beg (mkALayout (LV V) w U) = a_space_beg0 V) by (unfold al_space_beg, a_space_beg0; cbn [al_V LV Nat.eqb]; lia).
      unfold aregion. rewrite E. intros c p Hp Hc Hr. apply (ASH V c p Hp Hc Hr).
      pose proof (PBRepInit_D.sb_facts V w U HPF HU HAT) as (S1 & _). rewrite E in S1. rewrite
        BothRuntimeState.ARepFrame.shad_div. unfold ASHOFF, AsanEmbed.ASHOFF. clear -S1. Z.div_mod_to_equations. lia.
  Qed.
End Glue.
End CANSEC1.
End PBRepInit_glue.

Module PBResv.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.MState Mem Cells ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import STree AsanCtrl. Import PAAsanStart PAAsanStartU.
Import AsanPlan AsanMainEntry.MainExport. Import MainFactsBoth.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import BothStatementsAndWalkKit.AMalloc_iface.
Import C8_6.ARepInit_kit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac ZifyLit.zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AP.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_1.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_1.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_1.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_1.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Lemma resv_named : forall V k n kd lo hi,
  In (LMap (ZMul (ZLit 4096) (ZV k)) n kd) both_ledger ->
  0 <= V k <= 34359738368 -> 0 <= n < 2^62 ->
  4096 * V k <= lo -> hi <= 4096 * V k + n ->
  pcov (resv_of V) lo hi.
Proof using . ltac2:(PinC.pin_clear []).
  intros V k n kd lo hi HIN HV HN LO HI x Hx.
  exists (4096 * V k, 4096 * V k + n). split; [| cbn [fst snd]; lia].
  unfold resv_of, resv_entries. rewrite map_app. apply in_app_iff. left.
  apply in_map_iff. exists (wa (zv V (ZMul (ZLit 4096) (ZV k))), wa n). split.
  - unfold iv_of, wa. cbn [fst snd zv]. rewrite !unsigned_lit by lia. reflexivity.
  - apply in_flat_map. exists (LMap (ZMul (ZLit 4096) (ZV k)) n kd). split; [exact HIN| left; reflexivity].
Qed.

Lemma resv_lit : forall V b n kd lo hi,
  In (LMap (ZLit b) n kd) both_ledger ->
  0 <= b < 2^62 -> 0 <= n < 2^62 ->
  b <= lo -> hi <= b + n ->
  pcov (resv_of V) lo hi.
Proof using . ltac2:(PinC.pin_clear []).
  intros V b n kd lo hi HIN HB HN LO HI x Hx.
  exists (b, b + n). split; [| cbn [fst snd]; lia].
  unfold resv_of, resv_entries. rewrite map_app. apply in_app_iff. left.
  apply in_map_iff. exists (wa (zv V (ZLit b)), wa n). split.
  - unfold iv_of, wa. cbn [fst snd zv]. rewrite !unsigned_lit by lia. reflexivity.
  - apply in_flat_map. exists (LMap (ZLit b) n kd). split; [exact HIN| left; reflexivity].
Qed.

Lemma resv_img : forall V, pcov (resv_of V) 0x10000 AIMG_HI.
Proof using . ltac2:(PinC.pin_clear []).
  intros V x Hx. unfold AIMG_HI in Hx.
  assert (SEG : forall b n, In (b, n) (map uns2 (segments_reserved bsegs)) -> In (b, b + n) (resv_of V)).
  { intros b n Hin. apply in_map_iff in Hin. destruct Hin as ([a m] & E & Hin). unfold uns2 in E. cbn [fst snd] in E. injection E as <- <-.
    unfold resv_of, resv_entries. rewrite map_app. apply in_app_iff. right. apply in_map_iff. exists (a, m). split; [reflexivity| exact Hin]. }
  rewrite reserved_eval in SEG.
  destruct (Z_lt_le_dec x 200704); [| destruct (Z_lt_le_dec x 626688); [| destruct (Z_lt_le_dec x 634880)]].
  - exists (65536, 65536 + 135168). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
  - exists (200704, 200704 + 425984). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
  - exists (626688, 626688 + 8192). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
  - exists (634880, 634880 + 5619712). split; [apply SEG; cbn; tauto| cbn [fst snd]; lia].
Qed.

End CANSEC1.
Local Ltac inled := cbn; repeat (first [left; reflexivity | right]).
Local Ltac pv PF k lo hi :=
  let H := fresh in pose proof (pfact_find _ (PVar k lo hi) PF ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok] in H.

Section CANSEC2. Context {rc : runConstT}.
Theorem aresv_ok_handoff : forall V (w : bool) (U : list (list Z)),
  Forall (pfact_ok V) both_pure_facts ->
  aresv_ok (mkALayout (LV V) w U) (resv_of V).
Proof using . ltac2:(PinC.pin_clear []).
  intros V w U PF.
  pv PF 78%nat 1527 34359736304. pv PF 207%nat 1527 34359735410. pv PF 208%nat 4295491576 34326181871.
  pv PF 226%nat 1527 34359734272. pv PF 227%nat 1 34359736319. pv PF 228%nat 1527 34359736304.
  pv PF 245%nat 1 34359736319. pv PF 310%nat 1 34359736319. pv PF 377%nat 1527 34359733495.
  pv PF 453%nat 1527 34359736064. pv PF 454%nat 1527 34359734272. pv PF 471%nat 1 34359736319. pv PF 471%nat 1 34359736319.
  unfold aresv_ok, al_space_beg, al_ptr_array, al_t, al_ctx, al_nodes, al_store, al_fake. cbv [al_V LV Nat.eqb].
  split; [apply resv_img|].
  split.
  {
    intros x Hx.
    destruct (Z_lt_le_dec x 0x8fff7000); [| destruct (Z_lt_le_dec x 0x2008fff7000)].
    - eapply (resv_lit V 2147446784 268435456 KRWLAZY); [inled| lia| lia| | | exact (conj (proj1 Hx) l)]; cbn; lia.
    - eapply (resv_lit V 2415882240 2199023255552 KNONELAZY); [inled| lia| lia| | | exact (conj l l0)]; cbn; lia.
    - eapply (resv_lit V 2201439137792 15392894357504 KRWLAZY); [inled| lia| lia| | | exact (conj l0 (proj2 Hx))]; cbn; lia. }
  split; [eapply (resv_named V 208 137439023104 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 226 8388608 KNONELAZY); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 227 4096 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 228 65536 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 453 1048576 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 454 8388608 KRWLAZY); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 377 11571200 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 310 4096 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 78 65536 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 207 3727360 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 245 4096 KRW); [inled| lia| lia| lia| cbn; lia]|].
  split; [eapply (resv_named V 471 4096 KRW); [inled| lia| lia| lia| cbn; lia]|].
  eapply (resv_named V 471 4096 KRW); [inled| lia| lia| lia| cbn; lia].
Qed.
End CANSEC2.
End PBResv.
