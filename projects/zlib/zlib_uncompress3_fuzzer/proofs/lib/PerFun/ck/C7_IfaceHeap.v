(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_amalloc_icpt.v (release lines 26-33,
   38-42, 44-61), F_amalloc_arep.v (release lines 23, 28-46), F_amalloc_pre.v (release lines 25-46, 48-218),
   F_amalloc_tailg.v (release lines 18-26, 74-76, 90-94, 96-113, 115-295; addresses written as Symbols names),
   ARepInit_kit.v (release lines 16-38, 41-64, 85-89, 91-95, 97-105, 107-112, 114-119, 121-124, 126-135, 137-148,
   150-160, 165-172, 174-186, 189, 191, 193-194, 196-207, 209-224, 226-236, 240-246, 248-249, 251-252, 254-263, 265-271,
   273-279, 281-287, 290-305, 313-322), ADepot_init.v (release lines 18-40, 42-57, 66-81, 88-94, 96-100, 102-111,
   113-117, 119-120, 122-133, 135-220; addresses written as Symbols names), ASecFacts.v (its Ltac, Require, Import,
   Unset and Open Scope lines only), ARepExt.v (release lines 19-24, 28-36, 38-39, 41-46, 48-64, 70-224, 228-229,
   231-232, 234-261), ARepExt2.v (release lines 19-20, 22-35, 41-173), ASecModel.v (release lines 17-19, 21-28, 30-33,
   35-37, 39-43, 45-46, 48-59, 61-72, 74-75, 77-78, 80-84, 86-95, 97-113, 115-123, 125-136, 138-148, 150-155, 157-164,
   166-173), F_aalloc1s.v (release lines 25-40, 42-117), F_aalloc3s.v (release lines 45-186), F_afree_arepR.v (release
   lines 31-32, 37, 46, 48-53, 55-69, 71-100, 106-114, 116-199, 201-547, 549-720; addresses written as Symbols names),
   AFreeNull.v (release lines 21, 23-54, 56-57, 69-195, 197-298; addresses written as Symbols names), ARepStore.v
   (release lines 19-22, 75-78, 80-88, 93-146, 148-169, 171, 195-205), AFreeStore.v (release lines 20-25, 28-41, 43-74,
   76-84, 86-87, 89-102, 104-114, 116-133, 135-142, 144, 146-161, 163-176, 178-182, 184-185, 187-193, 205-1200, 1202;
   addresses written as Symbols names); in the 16 modules made from release files, these sentences that the release
   texts do not have: 42 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the
   hypothesis selection of ZArithSel (a Require of ZArithSel in 14 of the 16 modules); 87 Local redefinitions that set
   the tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their
   release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C7_1.v; 30 other Local redefinitions,
   of transport_chunks and zify_convert_to_euclidean_division_equations_flag, each with the body that a release file
   gives that tactic (16 of them with names in the body written with a longer module path in front, for example
   store_ctx as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using
   lines on 113 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in 7 sentences besides the Local redefinitions, names written with a longer module path in front (for example
   ABase.AIMG_HI as AsanW.KitCore.ABase.AIMG_HI); in those modules, besides the Requires of ZArithSel, 148 Require,
   Import and Export sentences that the release texts do not have (70 Import sentences of modules of the merged ck/
   files (for example Import C7_1.ABase); 70 release sentences with some of their names only; 5 Requires of
   lib/Symbols.v; 3 others (for example From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS
   Require Import HexScanFast)), in place of 19 of theirs; in the 16 modules made from release files, against the
   release texts, leaving out changes only of white space or of these kinds (Require, Import and Export sentences;
   numbers written as Symbols names; names written with a longer module path; Proof using lines; pin_clear steps; and
   Local redefinitions of tactics): 2 new or changed lemma statements, in the module ADepot_init; besides the cited
   lines, the modules with cited lines copy word for word these lines of the same release files (each release line
   counted once): 131 lines of Require and Import sentences; 66 lines of Section, Variable, Variables, Hypothesis and
   End sentences; 15 lines of Unset sentences; 15 lines of Open Scope sentences; and 106 lines of Ltac definitions and
   Ltac redefinitions; outside the cited lines, the modules with cited lines hold 19 release lines whose only change is
   white space (line breaks or indentation), and 9 whose only change, apart from white space, is that numbers are
   written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 30 Local redefinitions of tactics from Stdlib's Zify, PreOmega and Lia and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 14 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the disjointness goals of afree_refill use lia_d1 of that
   file, which first gives lia at most one "or" hypothesis, and its d1_flat in place of wf_split_hyps; store_free splits
   the cases of the list block and of the global list only for the goals that name them, after the goal is split, with
   kfact_cases of ck/CellLia.v; the local tactics wf_split_hyps, wf_prune_atoms and wf_lia, which nothing uses now, are
   removed. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_common.v (release lines
   73-98, 100-101, 105-127, 129-161, 164-165, 167-173, 175-193, 195-239, 241-252, 254-283, 285-286, 288-297, 301-334,
   337-346, 348-349, 351-365, 375-427, 429-449, 451-456, 458-466, 468-479, 540-542, 544, 546, 548-568, 570-574, 576-586,
   588-589, 591-594, 596-602, 632-635, 648-659, 661-681, 683-712, 714-721, 723-747, 749-756, 758-765, 771-772, 780-797,
   814-833, 835-860, 923-964, 966-1003, 1005-1011, 1013-1050, 1052-1085, 1087-1093, 1131-1144, 1146-1164, 1166-1183,
   1185-1202, 1204-1221, 1223-1240, 1242-1261, 1263-1277, 1279-1298, 1301-1314, 1316-1333, 1335-1361, 1363-1366,
   1368-1392, 1394-1396, 1398-1411, 1439-1449, 1451-1461, 1463-1473, 1475-1485, 1487-1497, 1499-1510, 1512-1538,
   1540-1565, 1567-1587, 1589-1614, 1616-1640, 1642-1670, 1672-1694, 1696-1715, 1717-1742, 1744-1777, 1779-1805,
   1807-1813, 1815-1827, 1829-1841, 1843-1860);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: CkATables.v (release lines 19-21, 23-27,
   32-44, 46-52, 56-60, 62-81, 83-87, 96-101, 103-117, 119-124, 134-141, 143-144, 146-147), CkAShadow.v (release lines
   20-23, 25, 31-36, 41-45, 47-49, 51-59, 62-63, 65-69, 76-77, 79-87, 89-101, 109-111, 115-122, 124-135, 137-140,
   144-154, 158-159, 162-165, 174-177, 179-189, 191-204, 206, 208-215, 217-223, 225-229, 236-240, 249-254; addresses
   written as Symbols names); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/:
   AHarness_closed.v (release lines 22-23, 25-70);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: AdlA_wrap.v (release lines 20-28,
   30-37), CrcAMirror.v (release lines 139-140, 180-183, 236-243), CrcA_comb.v (release lines 18-44, 46-60, 78-79,
   81-82, 91-95, 98-101, 104-373; addresses written as Symbols names), CrcA_cop.v (release lines 151-161, with a new
   proof at 152-161: exact of the walk in zshared/P7.v), CrcA_gen.v (release lines 19-46, 48-49, 77-80, 83-84, 86-265;
   addresses written as Symbols names); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/:
   PrimaryShadow0.v (release lines 14-36, 39, 41-86);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: AKit2.v (release lines 17-21),
   F_adrain.v (release lines 25-37, 39-113; 1 name not in the release), F_aenqueue.v (release lines 24-25, 28-44,
   46-161, 163-174, 176-224; 1 name not in the release), F_aenqueueR.v (release lines 24-25, 28-39, 41-91, 93-109,
   111-221; 1 name not in the release; addresses written as Symbols names), F_afree_s.v (release lines 19-46; addresses
   written as Symbols names), F_aintal.v (release lines 134-144, 146-254; internal_allocator_spec proved from the walk
   of internal_allocator in zshared/P1.v, with the walk of internal_memset there for its call; the section IMemset,
   imemset_spec and imemset_post removed; addresses written as Symbols names), F_afree_iseg.v (release lines 20-37,
   39-110, 112-139), F_amalloc_iseg.v (release lines 19-32, 34-77, 79-89, 91-110, 112-144), F_aput.v (release lines
   21-31, 33-66; addresses written as Symbols names), F_aqchunk.v (release lines 28-38, 40-127; addresses written as
   Symbols names), F_aalloc2.v (release lines 17-25, 73); in the 21 modules made from release files, these sentences
   that the release texts do not have: 52 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that
   first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 19 of the 21 modules); 3 Local
   redefinitions that set lia, zify_internal_to_euclidean_division_equations and zify_pre_hook to bodies that the
   standard library gives them; 99 Local redefinitions that set the tactic hooks is_concrete_map, map_cbv_get,
   map_cbv_set, mem_after_store, mem_after_store_opt, step_core, transport_after_call, transport_chunks, zs_idioms,
   zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_
   modules of ck/C7_1.v; 36 other Local redefinitions, of acc_facts, solve_load, transport_chunks,
   zify_convert_to_euclidean_division_equations_flag, zify_pre_extra and zstep, each with the body that a release file
   gives that tactic (21 of them with names in the body written with a longer module path in front, for example BND_ok
   as C7_2.I_fwrite.BND_ok); Proof using lines on 131 lemmas, 123 of them followed by ltac2:(PinC.pin_clear [...]),
   which clears from the proof's context the section variables that its list does not name, but not one that the goal
   depends on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, names written
   with a longer module path in front (F_pop_arg.pop_arg_lo as C7_2.F_pop_arg.pop_arg_lo and F_pop_arg.pop_arg_hi as
   C7_2.F_pop_arg.pop_arg_hi); in those modules, besides the Requires of ZArithSel, 117 Require, Import and Export
   sentences that the release texts do not have (41 Import sentences of modules of the merged ck/ files (for example
   Import C7_2.Stdio_kit C7_2.Stdio_kitI); 57 release sentences with some of their names only; 4 Requires of
   lib/Symbols.v; 1 Import by full module path (Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 14
   others (for example From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.CkA Require Import
   CkATables)), in place of 45 of theirs; in the 21 modules made from release files, against the release texts, leaving
   out changes only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols
   names; names written with a longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics;
   and Section CANSEC, Context and End CANSEC lines): 24 new or changed proofs, in the modules AdlA_wrap, CrcA_cop,
   F_adrain, F_aenqueue, F_aenqueueR, F_afree_s, F_aintal, F_aput and F_aqchunk; 12 new or changed lemma statements, in
   the modules F_adrain, F_aenqueue, F_aenqueueR, F_afree_s, F_aintal, F_aput and F_aqchunk; 6 other new or changed
   sentences, in the modules F_adrain, F_aenqueue and F_aenqueueR; besides the cited lines, the modules with cited lines
   copy word for word these lines of the same release files (each release line counted once): 157 lines of Require and
   Import sentences; 93 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 19 lines of Unset
   sentences; 22 lines of Open Scope sentences; 354 lines of Ltac definitions, Ltac redefinitions and Tactic Notations;
   and 5 lines of Notations; outside the cited lines, the modules with cited lines hold 14 release lines whose only
   change is white space (line breaks or indentation), and 2 whose only change, apart from white space, is that numbers
   are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of addr_diff (in the module AKit2) made
   Local; a name for the body it gives addr_diff; 39 Local redefinitions of tactics from Stdlib's
   Zify, PreOmega and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v,
   Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic bodies as before; 18 of them
   are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_5.v, SHA-256
   d48199d8dec165f100e9204da076204adde441e8ad056c4da128c9aa4ea415c3 and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_3.v, SHA-256
   b8db700b1bdbb4da1356111cc840fa1a9acbae84a2a6e6a571a2ce0c38a532c6; modules of ck/C7_5.v, ck/C7_3.v, unchanged, by
   themselves: no step walk stands in them; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C7_IfaceHeap.v,
   SHA-256 dcfa7f4602d2d5a8797db0362f128e55484bcf763a44c7d55ace56204705dc08; with the module paths, addresses and sizes
   of this target. *)
(* Facts about the allocator's representation that the statements of the ASan build name: the second allocator,
   how a representation grows, and the first state of the shadow, the heap and the stack depot. No step walk
   stands here. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry
  MainFactsAsan MainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  AsanHandoff_general C8_13_generalAnd2More BothRuntimeState_general C8_Iface_general2And3More C7_IfaceHeap_general2
  C8_Iface_general KitCore_general KitCore_general2 MainEntryBoth_general MainEntry_general.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.

Module ASecFacts.
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABase.
Import C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
Import AFreeModelAnd4More.AModelFacts AFreeModelAnd4More.APrimFacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Export AsanW.KitCore.ASecFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
End ASecFacts.

Module ARepExt.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells
  RegsEquivAnd2More Arr Tac ITree Nodes Decode InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl
  AsanEmbed.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import C8_Iface_general.ABase KitCore_general.ABase C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require ABytes.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes
  AFreeModelAnd4More.AModelFacts.
Import C7_IfaceHeap.ASecFacts.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
  C8_13_generalAnd2More.AsanRuntimeState_general.ARep AsanRuntimeState.ARep.
Import KitCore_general2.ARep C7_Iface.ARep.
Import BothRuntimeState_general.ALayout AsanRuntimeState.ALayout
  BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP
  AsanRuntimeState.AHeapP.
Import C8_Iface_general.AHeapP C7_Iface.AHeapP.
Import AsanRuntimeState.ARepKit BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame
  KitCore_general.ARepFrame
  C8_13_generalAnd2More.AsanRuntimeState_general.ARepFrame
  AsanRuntimeState.ARepFrame.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_Iface_general2And3More.C7_IfaceHeap_general.ARepExt.
Section CANSEC1.
Context {rc : runConstT}.
Local Abbreviation aext := (C8_Iface_general2And3More.C7_IfaceHeap_general.ARepExt.aext (rc:=rc)).
Local Abbreviation ext_clear := (C8_Iface_general2And3More.C7_IfaceHeap_general.ARepExt.ext_clear (rc:=rc)).
Section Ext.
Variable H : aholes.
Hypothesis HL : ahole_laws H.
Theorem AREP_frame_ext : forall L st X m m' W,
  alayout_ok L -> AREP H L st X m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => fst iv < snd iv ->
             (al_fake L <= fst iv /\ snd iv <= al_fake L + 11571200)
          \/ (shad (al_fake L) <= fst iv /\ snd iv <= shad (al_fake L) + shlen 11571200)
          \/ ATOP <= fst iv
          \/ (shad ATOP <= fst iv /\ snd iv <= shad (2^47))) W ->
  AREP H L st X m'.
Proof using rc H HL. ltac2:(PinC.pin_clear [@rc; @H; @HL]).
  intros L st X m m' W ALO AR MU0 WM EXT.
  change (Forall (aext L) W) in EXT.
  pose proof (munch_filter_nonempty W m m' MU0) as MU. clear MU0. set (W' := List.filter nonempty W) in *.
  pose proof (ao_fake L ALO) as FK. pose proof (aobj_img _ _ FK ltac:(lia)) as FKI. unfold aobj in FK. destruct FK as
    (FK3 & FK1 & FK2 & FKS & _).
  unfold sclr, KLS in FKS. unfold AIMG_HI in FKI. pose proof atop_range as ATR.
  pose proof (fun A k => ext_clear L W A k EXT) as KX. cbn beta in KX. fold W' in KX.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_res L ALO) as ORS. pose proof (ao_nodes
    L ALO) as ON. pose proof (ao_store L ALO) as OS.
  pose proof (ao_res_hi L ALO) as ORH.
  unfold aobj, sclr, KLS in OT, OC, ORS, ON, OS. pose proof (ao_space L ALO) as RSP.
  pose proof (ad_t_fake L ALO) as D_t_f. pose proof (ad_ctx_fake L ALO) as D_c_f. pose proof (ad_fake_res L ALO) as
    D_f_res.
  pose proof (ad_nodes_fake L ALO) as D_n_f. pose proof (ad_store_fake L ALO) as D_s_f.
  unfold adisj in D_t_f, D_c_f, D_f_res, D_n_f, D_s_f.
  assert (SHF : 2147450880 + 834084 <= shad (al_fake L) /\ shad (al_fake L) + shlen 11571200 <= shad ATOP
                /\ shad ATOP + 1048576 <= shad (2^47) /\ shad (2^47) = 17594333495296).
  { rewrite !shad_div, shlen_div. change (2^47) with 140737488355328. unfold ASHOFF in *. clear -FKI FK2 ATR.
    Z.div_mod_to_equations. lia. }
  destruct SHF as (SF1 & SF2 & SF3 & SF4).
  assert (SF0 : shlen 11571200 = 1446400) by (rewrite shlen_div; reflexivity).
  assert (SAT : 0x10006fef8000 <= shad ATOP <= 0x10007fef8000) by (rewrite shad_div; unfold ASHOFF; clear -ATR;
    Z.div_mod_to_equations; lia).
  assert (SHR : shad (al_res L) + shlen 137439023104 <= shad (al_fake L) \/ shad (al_fake L) + shlen 11571200 <= shad
    (al_res L)).
  { destruct D_f_res as [D|D]; [right | left]; apply shad_sep; [exact D | clear -FK3 | exact D | clear -ORS];
    Z.div_mod_to_equations; lia. }
  assert (SHRES : 2201439137792 <= shad (al_res L) /\ shad (al_res L) + shlen 137439023104 = shad (al_res L +
    137439023104)
                  /\ shad (al_res L + 137439023104) <= shad ATOP).
  { rewrite !shad_div, shlen_div. unfold ASHOFF in *. clear -ORS ORH. Z.div_mod_to_equations. lia. }
  destruct SHRES as (SR1 & SR2 & SR3).
  assert (FKB : al_fake L + 11571200 <= 2147450880 \/ 17594333495296 <= al_fake L) by (clear -FKS; lia).
  assert (Kimg : forall A k, 0 <= A -> 0 <= k -> A + k <= AIMG_HI -> disjoint_from W' A k).
  { intros A k H1 H2 H3. unfold AIMG_HI in H3. apply KX; [exact H2| clear -H3 FKI; lia| clear -H3 SF1; lia| clear -H3
    ATR; lia| clear -H3 SF0 SF1 SF2; lia]. }
  assert (Kres_sh : forall A k, shad (al_res L) <= A -> 0 <= k -> A + k <= shad (al_res L + 137439023104) ->
    disjoint_from W' A k).
  { intros A k H1 H2 H3. apply KX; [exact H2| | clear -H1 H2 H3 SHR SR2; lia| clear -H3 SR3 ATR; rewrite (shad_div ATOP)
    in *; unfold ASHOFF in *; lia| clear -H3 SR3; lia].
    clear -H1 H3 SR1 SR3 FKB ATR. rewrite (shad_div ATOP) in *. unfold ASHOFF in *. lia. }
  assert (Kobj : forall A k, 0 <= k -> A + k <= ATOP -> (A + k <= 2147450880 \/ 17594333495296 <= A) ->
                 (A + k <= al_fake L \/ al_fake L + 11571200 <= A) -> disjoint_from W' A k).
  { intros A k H2 H3 HB H4. apply KX; [exact H2| exact H4| clear -HB SF0 SF1 SF2 SF3 SF4 ATR; rewrite (shad_div ATOP) in
    *; unfold ASHOFF in *; lia| exact H3| clear -HB H3 SF3 SF4 ATR; rewrite (shad_div ATOP) in *; unfold ASHOFF in *;
    lia]. }
  clear KX.
  assert (Kres : forall A k, al_res L <= A -> 0 <= k -> A + k <= al_res L + 137439023104 -> disjoint_from W' A k).
  { intros A k H1 H2 H3. apply Kobj; [exact H2 | clear -H3 ORS; lia | clear -H1 ORH; lia | clear -H1 H3 D_f_res; lia]. }
  assert (Kt : forall A k, al_t L <= A -> 0 <= k -> A + k <= al_t L + 4096 -> disjoint_from W' A k).
  { intros A k H1 H2 H3. apply Kobj; [exact H2 | clear -H3 OT; lia | clear -H1 H3 OT; lia | clear -H1 H3 D_t_f; lia]. }
  assert (Kctx : forall A k, al_ctx L <= A -> 0 <= k -> A + k <= al_ctx L + 65536 -> disjoint_from W' A k).
  { intros A k H1 H2 H3. apply Kobj; [exact H2 | clear -H3 OC; lia | clear -H1 H3 OC; lia | clear -H1 H3 D_c_f; lia]. }
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  split; [exact WF|].
  split. { eapply arep_rt_frame; [exact MU | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
           repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI; lia | apply Kctx; clear;
             lia] |]). apply Forall_nil. }
  split. { eapply ainstance_frame; [exact MU | exact WM | exact INST | reflexivity | reflexivity | | |]; apply Kimg;
    clear; unfold AINSTANCE, AIMG_HI; lia. }
  split.
  { destruct THR as (T0 & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW). unfold athread.
    split; [eapply cells_frame; [exact T0 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat
      Pos.succ]; apply Kt; clear; lia]|].
    split; [eapply cells_frame; [exact T40 | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat
      Pos.of_succ_nat Pos.succ]; apply Kt; clear; lia]|].
    split. { intros c Hc. eapply acache_cells_frame; [exact MU | exact WM | exact (CACHES c Hc) | reflexivity |
      reflexivity | reflexivity |].
             unfold acache_addr. unfold K_NUM_CLASSES in Hc. apply Kt; clear -Hc; lia. }
    split; [eapply junk_frame; [exact CSTATS | exact MU | exact WM | intros _; apply Kt; clear; lia]|].
    split; [exists sj; split; [eapply u64arr_frame; [exact STATS | exact MU | exact WM | replace (8 * Z.of_nat (length
      sj)) with 368 by (rewrite LSJ; reflexivity); apply Kt; clear; lia] | exact LSJ]|].
    eapply cells_frame; [exact UNW | exact MU | exact WM | cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat
      Pos.succ]; apply Kt; clear; lia]. }
  split.
  { intros c Hc. destruct (CLS c Hc) as (REG & FARR & SLOTS & SHADOW).
    destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c Hc) as [QS QS16]. pose proof (aregion_mod L c SAL) as RM. unfold K_NUM_CLASSES in
      Hc.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2,
      RI3.
    split; [| split; [| split]].
    - eapply aregion_cells_frame; [exact MU | exact WM | exact REG | reflexivity | reflexivity | reflexivity |
      reflexivity |].
      apply Kres; unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE; change (2^37) with 137438953472; clear -Hc RSP; lia.
    - eapply afreearray_frame; [exact MU | exact WM | exact FARR | reflexivity | reflexivity | reflexivity | exact QLENF
      | exact Q5 | | clear -Q6; lia |].
      + apply Kres; unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *; [clear -RI1; lia | clear -Q5 Q6; lia | clear
        -RI2 RI3 Q6; lia].
      + apply Kres_sh; [apply shad_mono; unfold afreearr, K_FREEARR_OFF; clear -RI1; lia | apply shlen_nonneg; clear -Q5
        Q6; lia |].
        rewrite <- shad_add_shlen by (unfold afreearr, K_FREEARR_OFF; clear -RM; Z.div_mod_to_equations; lia). apply
          shad_mono.
        unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX in *. clear -RI2 RI3 Q6. lia.
    - eapply (aslots_update L W' m m' MU WM st st X X c (-1)); [exact SLOTS | reflexivity | reflexivity | reflexivity |
      | | intros Hk; exfalso; clear -Hk; lia].
      + intros k Hk _. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        split; [reflexivity|]. split.
        * apply Kres; [clear -P5 RI1; lia | clear -QS; lia | clear -P4 Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *; lia].
        * intros b Hb. pose proof Hb as Hb'. unfold busy_of in Hb'. apply find_some in Hb'. destruct Hb' as [HIn HP].
          apply andb_true_iff in HP. destruct HP as [HP1 HP2]. apply Z.eqb_eq in HP1. apply Z.eqb_eq in HP2.
          split; [exact HP1|]. split; [exact HP2|]. exact (awf_fits L st X b WF HIn).
      + intros POS. apply Kres; [clear -Q1 RI1; lia | clear -POS; lia | clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF in *;
        lia].
    - eapply (aslot_shadow_update L W' m m' MU WM st st X X c (-1)); [exact SHADOW | reflexivity | reflexivity |
      reflexivity | | | intros Hk; exfalso; clear -Hk; lia | apply shlen_nonneg; clear -QS; lia].
      + intros k Hk _. pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 Q1) Hk) as (P5 & P4 & P0).
        pose proof (slot_aligned L c k SAL ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) as AL.
        split; [reflexivity|]. apply Kres_sh; [apply shad_mono; clear -P5 RI1; lia | apply shlen_nonneg; clear -QS; lia
          |].
        rewrite <- shad_add_shlen by (clear -AL; Z.div_mod_to_equations; lia). apply shad_mono. clear -P4 Q1 Q2 RI2 RI3.
          unfold K_FREEARR_OFF in *. lia.
      + intros POS. apply Kres_sh; [apply shad_mono; clear -Q1 RI1; lia | clear -POS; lia |].
        rewrite <- shad_add_shlen by (pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM;
          Z.div_mod_to_equations; lia).
        apply shad_mono. clear -Q1 Q2 RI2 RI3. unfold K_FREEARR_OFF in *. lia. }
  assert (BB : forall b, In b (x_busy X) -> al_res L <= xb_alloc L b /\ xb_alloc L b + size_of_class (xb_class b) <=
    al_res L + 137439023104).
  { intros b Hb. destruct (BUSY b Hb) as [CLB _].
    destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & QR).
    pose proof (size_of_class_facts (xb_class b) CLB) as [QS _].
    assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
    { apply QR. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map_iff. exists b. split;
      [reflexivity|].
      apply filter_In. split; [exact Hb| apply Z.eqb_refl]. }
    pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -QS; lia) (proj1 Q1) KB) as (P5 & P4 & P0).
    unfold xb_alloc, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *. clear -P5 P4 Q1 Q2 CLB RSP. lia. }
  split.
  { eapply (hq_frame _ HL L st st X X m m' W'); [exact HQ | exact MU | exact WM | |].
    - unfold quar_untouched. apply Forall_forall. intros [lo hi] Hin. cbn [fst snd].
      unfold W' in Hin. apply List.filter_In in Hin. destruct Hin as [Hin NE]. unfold nonempty in NE. cbn [fst snd] in
        NE. apply Z.ltb_lt in NE.
      pose proof (proj1 (Forall_forall _ _) EXT _ Hin) as E. unfold aext in E. cbn [fst snd] in E. specialize (E NE).
        change (2^47)%Z with 140737488355328%Z in E.
      unfold AINSTANCE in *. change (shad 140737488355328) with 17594333495296%Z in E.
      split; [clear -E OT D_t_f SF0 SF1 SF2 SAT; lia|].
      split; [clear -E FKI SF1 SAT ATR; lia|].
      split; [clear -E FKI SF1 SAT ATR; lia|].
      split; [clear -E FKI SF1 SAT ATR; lia|].
      intros b Hb. destruct (BB b Hb) as [B1 B2]. destruct (xb_st b); [exact I| |];
        clear -E B1 B2 ORS ORH D_f_res SF0 SF2 SAT; lia.
    - unfold quar_same. repeat (split; [reflexivity|]). split; intros b Hb; destruct (xb_st b); first [exact I | exact
      Hb]. }
  split.
  { eapply (hs_frame _ HL L st st X X m m' W'); [exact HS | exact MU | exact WM | |].
    - unfold sec_untouched, aknown. apply Forall_forall. intros [lo hi] Hin a Ha. cbn [fst snd] in Ha.
      unfold W' in Hin. apply List.filter_In in Hin. destruct Hin as [Hin NE].
      pose proof (proj1 (Forall_forall _ _) EXT _ Hin) as E. unfold aext in E. cbn [fst snd] in E. specialize (E
        ltac:(clear -Ha; lia)). change (2^47)%Z with 140737488355328%Z in E.
      atop_facts. clear -E Ha FK1 FK2.
      destruct E as [[E1 E2]|[[E1 E2]|[E1|[E1 E2]]]].
      + do 10 right. left. lia.
      + do 2 right. left. rewrite shlen_div in E2. lia.
      + do 4 right. left. lia.
      + do 3 right. left. rewrite (shad_div 140737488355328) in E2. change (140737488355328 / 8)%Z with 17592186044416%Z
        in E2. unfold ASHOFF in E2. lia.
    - apply sec_same_refl. }
  split.
  { eapply (hd_frame _ HL L m m' W'); [exact HD | exact MU | exact WM |].
    apply Forall_forall. intros [lo hi] Hin a Ha. cbn [fst snd] in Ha.
    unfold W' in Hin. apply List.filter_In in Hin. destruct Hin as [Hin NE].
    pose proof (proj1 (Forall_forall _ _) EXT _ Hin) as E. unfold aext in E. cbn [fst snd] in E. specialize (E
      ltac:(clear -Ha; lia)). change (2^47)%Z with 140737488355328%Z in E.
    change (shad 140737488355328) with 17594333495296%Z in E.
    clear -E Ha FKI SF0 SF1 SF2 SAT ON OS D_n_f D_s_f ATR. lia. }
  split; [eapply arelro_frame; [exact MU | exact HRO | apply Kimg; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_HI; lia]|].
  split; [eapply arep_rt2_frame; [exact MU | exact WM | exact RT2 | | |]; apply Kimg; clear; unfold AIMG_HI; lia|].
  split; [| eapply arep_rt3_frame; [exact MU | exact WM | exact RT3 |]; unfold rt3_hulls;
            repeat (apply Forall_cons; [cbn [fst snd]; apply Kimg; clear; unfold AIMG_HI; lia |]); apply Forall_nil].
  intros c Hc. destruct (PERC c Hc) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). unfold K_NUM_CLASSES in Hc.
  assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_space_beg L + K_SPACE_SIZE
               /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
  { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc RSP. lia. }
  destruct RI as (RI1 & RI2 & RI3). unfold K_REGION, K_SPACE_SIZE in RI2, RI3. change (2^37) with 137438953472 in RI2,
    RI3.
  eapply (ashadow_avail_frame L W' m m' MU WM st); [exact (AVL c ltac:(unfold K_NUM_CLASSES; clear -Hc; lia)) |
    reflexivity | reflexivity | |].
  - intros POS. apply Kres_sh; [apply shad_mono; unfold aregion in *; clear -Q1 RI1; lia | clear -POS; lia |].
    rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; clear -RM Q4; unfold K_USER_MAP in *;
      Z.div_mod_to_equations; lia).
    apply shad_mono. unfold K_FREEARR_OFF, K_REGION in *. clear -Q1 Q2 RI2 RI3. lia.
  - intros POS. apply Kres_sh; [apply shad_mono; unfold afreearr, K_FREEARR_OFF, aregion in *; clear -Q5 Q6 RI1; lia |
    clear -POS; lia |].
    rewrite <- shad_add_shlen by (pose proof (aregion_mod L c SAL) as RM; unfold afreearr, K_FREEARR_OFF; clear -RM Q7;
      unfold K_FREEARR_MAP in *; Z.div_mod_to_equations; lia).
    apply shad_mono. unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q5 Q6 RI2 RI3. lia.
Qed.
End Ext.
Lemma AREP_relro : forall H L st X m, AREP H L st X m -> forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @H]). intros H L st X m AR. destruct AR as (_ & _ & _ & _ & _ & _ & _ & _ &
  HRO & _). exact HRO. Qed.
Lemma AHEAP_P_relro : forall H L RNG st LB m, AHEAP_P H L RNG st LB m -> forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa
  i) = None.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @H]). intros H L RNG st LB m (_ & _ & [X [AR _]] & _). exact (AREP_relro H L
  st X m AR). Qed.
Lemma AHEAP_P_hb_range : forall H L RNG st LB m p A n,
  AHEAP_P H L RNG st LB m -> In (HB p A n) LB -> ablock_range A n.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @H]).
  intros H L RNG st LB m p A n (ALO & _ & [X [AR BL]] & _) Hin.
  destruct AR as (WF & _). pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY &
    LIVE & FRESH & UNIQ).
  destruct (proj1 BL p A n Hin) as [(b & Hb & Sb & Ub & Nb)|(mb & ms & Lp & EA & G)].
  2: { cbn [sec_wf1] in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
       pose proof (sec_facts n ltac:(lia) G6) as SF. subst A. unfold ablock_range, SEC_UOFF in *. clear -G1 G2 G3 G4 G5
         SF.
       split; [eapply ablk_sub; [exact G2| lia| lia]|]. split; [lia|]. split; [lia|]. Z.div_mod_to_equations. lia. }
  destruct (BUSY b Hb) as [CLB M]. rewrite Sb in M. destruct M as (N0 & FIT & _).
  destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & QR).
  pose proof (size_of_class_facts (xb_class b) CLB) as [QS _].
  assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
  { apply QR. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map_iff. exists b. split;
    [reflexivity|].
    apply filter_In. split; [exact Hb| apply Z.eqb_refl]. }
  pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -QS; lia) (proj1 Q1) KB) as (P5 & P4 & P0).
  pose proof (slot_aligned L (xb_class b) (xb_slot b) SAL CLB) as AL.
  pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS. unfold aobj in ORS. pose proof (ao_res_hi L ALO)
    as ORH.
  pose proof (rounded_size_ge (xb_n b)) as RG. pose proof (rz_size_ge16 (xb_n b)) as RZ. pose proof (rz_size_eq (xb_n
    b)) as RZE.
  assert (RZ16 : rz_size (xb_n b) mod 16 = 0).
  { rewrite RZE. assert (0 <= rz_log (xb_n b)) by (unfold rz_log; repeat (destruct (_ <=? _)); lia).
    replace (2 ^ rz_log (xb_n b)) with (2 ^ (rz_log (xb_n b) - 0)) by (f_equal; lia).
    rewrite Z.mul_comm. apply Z_mod_mult. }
  subst A n. unfold ablock_range, xb_user, xb_alloc, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *.
  split; [right; split; [clear -P5 RSP ORS ORH CLB RZ; lia| clear -P4 Q1 Q2 CLB RSP ORS FIT RG; lia]|]. split; [clear
    -N0; lia|].
  split; [clear -P4 Q1 Q2 CLB RSP ORS FIT RG; lia|].
  clear -AL RZ16. Z.div_mod_to_equations. lia.
Qed.
End CANSEC1.
End ARepExt.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).

Module PrimaryShadow0.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require MainFactsAsan
  MainEntry.
Import AsanMainEntry.MainExport MainFactsAsan MainEntryBoth_general.MainEntryBoth MainEntry_general.MainEntry
  MainEntry.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  C7_Iface.Defaults_Step.is_concrete_map_default R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::=
  C7_Iface.Defaults_Step.map_cbv_get_default.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::=
  C7_Iface.Defaults_Step.map_cbv_set_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  C7_Iface.Defaults_Step.mem_after_store_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  C7_Iface.Defaults_Step.mem_after_store_opt_default.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::=
  MachineStepsAndNumberGoals.Step.solve_load_base.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C7_Iface.Defaults_Step.step_core_default segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= C8_Iface_general.Defaults_Step.transport_chunks_default segs m a bs.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  MachineStepsAndNumberGoals.Step.step;
  MachineStepsAndNumberGoals.ZBridge.zsimp.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Import C7_IfaceHeap_general2.PrimaryShadow0.
Theorem primary_shadow0 : forall (V : nat -> Z) (m : word -> option byte),
  ashadow0 V m -> Forall (pfact_ok V) asan_pure_facts ->
  (forall i, 0 <= i < 2^34 -> m (wa (shad (aspace_beg V) + i)) = Some (Z_to_bv 8 0))
  /\ wr_at asegs m (shad (aspace_beg V)) (2^34).
Proof.
  intros V m SH HP.
  pf V HP (PVar 208 4295491576 34326181871) P208. pf V HP (PVar 209 0 15) P209.
  pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 10 0 7) P10.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 207)) 3727360 (ZMul (ZLit 4096) (ZV 208)) 137439023104) D207.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 78)) 65536 (ZMul (ZLit 4096) (ZV 208)) 137439023104) D78.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 226)) 8388608) D226.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 227)) 4096) D227.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 228)) 65536) D228.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 245)) 4096) D245.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 310)) 4096) D310.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 377)) 11571200) D377.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 453)) 1048576) D453.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 454)) 8388608) D454.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZMul (ZLit 4096) (ZV 471)) 4096) D471.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 208)) 137439023104 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV
    10))) (ZLit (-8388608))) 140737496743936) DW.
  set (SB := aspace_beg V).
  assert (SBR : 4096 * V 208%nat + 4096 <= SB /\ SB + 2^37 + 4096 <= 4096 * V 208%nat + 137439023104 /\ SB mod 8 = 0).
  { subst SB. unfold aspace_beg. split; [lia|]. split; [lia|]. Z.div_mod_to_equations. lia. }
  destruct SBR as (S1 & S2 & S8).
  assert (SHE : shad SB = 2147450880 + SB / 8) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  destruct (ashadow0_range V m (shad SB) (2^34) SH ltac:(lia)) as (Z0 & W0 & _); [| split; [exact Z0| exact W0]].
  intros a Ha. rewrite SHE in Ha.
  split.
  - unfold ashadow. right. clear - Ha P208 S1 S2. Z.div_mod_to_equations. lia.
  - intros (bn & Hin & Hr). unfold asan_vis_app in Hin. cbn [In] in Hin. unfold ASHOFF in Hr.
    destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]; cbn [fst snd zv] in Hr.
    + clear - Ha Hr D471 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D454 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D453 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D377 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D310 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D245 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D228 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D227 S1 S2 S8. Z.div_mod_to_equations. lia.
    +
      clear - Ha Hr S1 S2 S8 P209. subst SB. unfold aspace_beg in *. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D207 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr D78 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr P208 S1 S2 S8. Z.div_mod_to_equations. lia.
    + clear - Ha Hr DW P0 P10 P208 S1 S2 S8. Z.div_mod_to_equations. lia.
Qed.
End PrimaryShadow0.

Module ARepInit_kit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  HexScanFastAnd2More.
Import HexScanFastAnd2More.HexScanFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr Tac
  InitMem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry
  MainFactsAsan.
Import AsanMainEntry.MainExport MainFactsAsan.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Definition LV (V : nat -> Z) (i : nat) : Z :=
  if Nat.eqb i 6 then 256 * V 10%nat + V 6%nat
  else if Nat.eqb i 42 then V 44%nat else if Nat.eqb i 91 then V 78%nat
  else if Nat.eqb i 220 then V 207%nat else if Nat.eqb i 221 then V 208%nat else if Nat.eqb i 222 then V 209%nat
  else if Nat.eqb i 239 then V 226%nat else if Nat.eqb i 240 then V 227%nat else if Nat.eqb i 241 then V 228%nat
  else if Nat.eqb i 258 then V 245%nat else if Nat.eqb i 323 then V 310%nat else if Nat.eqb i 357 then V 344%nat
  else if Nat.eqb i 406 then V 377%nat else if Nat.eqb i 485 then V 453%nat else if Nat.eqb i 486 then V 454%nat
  else if Nat.eqb i 503 then V 471%nat else if Nat.eqb i 584 then V 471%nat
  else if Nat.eqb i 617 then V 712%nat else if Nat.eqb i 618 then V 713%nat else if Nat.eqb i 619 then V 714%nat
  else if Nat.eqb i 620 then V 715%nat else if Nat.eqb i 621 then V 716%nat else if Nat.eqb i 622 then V 717%nat
  else if Nat.eqb i 623 then V 718%nat else if Nat.eqb i 624 then V 719%nat else if Nat.eqb i 625 then V 720%nat
  else if Nat.eqb i 626 then V 721%nat else if Nat.eqb i 627 then V 722%nat
  else if Nat.eqb i 484 then V 452%nat else if Nat.eqb i 324 then V 311%nat
  else V i.
Lemma LV_sp0 : forall V w U, al_sp0 (mkALayout (LV V) w U) = 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat.
Proof. intros. unfold al_sp0. cbn [al_V LV Nat.eqb]. lia. Qed.
Lemma LV_t : forall V w U, al_t (mkALayout (LV V) w U) = 4096 * V 227%nat.            Proof. reflexivity. Qed.
Lemma LV_ctx : forall V w U, al_ctx (mkALayout (LV V) w U) = 4096 * V 228%nat.        Proof. reflexivity. Qed.
Lemma LV_space_beg : forall V w U, al_space_beg (mkALayout (LV V) w U) = 4096 * (V 208%nat - V 209%nat) + 0x10000.
  Proof. reflexivity. Qed.
Lemma LV_ptr_array : forall V w U, al_ptr_array (mkALayout (LV V) w U) = 4096 * V 226%nat. Proof. reflexivity. Qed.
Lemma LV_nodes : forall V w U, al_nodes (mkALayout (LV V) w U) = 4096 * V 453%nat.    Proof. reflexivity. Qed.
Lemma LV_store : forall V w U, al_store (mkALayout (LV V) w U) = 4096 * V 454%nat.    Proof. reflexivity. Qed.
Lemma LV_fake : forall V w U, al_fake (mkALayout (LV V) w U) = 4096 * V 377%nat.      Proof. reflexivity. Qed.
Ltac mf V m HM f H := pose proof (mfact_find asegs V m _ f HM ltac:(vm_compute; reflexivity)) as H; cbn [mfact_ok zv
  cellw] in H.
Ltac mwr V m HM a n H := pose proof (mwr_find asegs V m _ a n HM ltac:(vm_compute; reflexivity)) as H; cbn [zv] in H.
Ltac mimg V m HM lo hi H := pose proof (mimg_cover asegs V m _ lo hi HM ltac:(vm_compute; reflexivity)) as H.
Import C8_Iface_general.ADepot_tabscan C7_IfaceHeap_general2.ARepInit_kit.
Section CANSEC2.
Context {rc : runConstT}.
Lemma wr_at_sub : forall m a n a' n', wr_at asegs m a n -> 0 <= a' -> a <= a' -> a' + n' <= a + n -> wr_at asegs m a'
  n'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m a n a' n' (W1 & W2 & W3) H0 H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.
Lemma zcells : forall m A cs,
  zshape cs = true ->
  (forall i, 0 <= i < Z.of_nat (cells_size cs) -> m (wa (A + i)) = Some (Z_to_bv 8 0)) ->
  wr_at asegs m A (Z.of_nat (cells_size cs)) ->
  rw_cells asegs m A cs.
Proof using . ltac2:(PinC.pin_clear []).
  intros m A cs Hz Z0 W. destruct (zshape_bytes cs Hz) as [E WF].
  eapply rw_cells_recast; [apply (mzero_rw_cells asegs m A (Z.of_nat (cells_size cs))); [exact Z0| exact W| lia]| exact
    WF| |].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r, E. unfold zeros. rewrite Nat2Z.id. reflexivity.
  - cbn. lia.
Qed.
End CANSEC2.
Notation S3 := Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_003 (only parsing).
Section CANSEC3.
Context {rc : runConstT}.
Definition SEG3 : Z := 0xd1000.
Lemma seg3_chunk_bytes : Z.to_N (Uint63.to_Z (PrimString.length Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_003) / 2) =
  0x5ad000%N.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma a_find_segment_3 : forall i, 0xd1000 <= i < 0x67e000 -> find_segment asegs i 1 = Some
  Tgt_zlib_uncompress3_fuzzer_asan_segment_003.
Proof using . ltac2:(PinC.pin_clear []).
  intros i Hi. rewrite a_find_segment_1 by lia.
  destruct (Z.leb_spec0 0x10000 i); destruct (Z.leb_spec0 (i + 1) 0x3b000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0x3b000 i); destruct (Z.leb_spec0 (i + 1) 0xcc000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xcc000 i); destruct (Z.leb_spec0 (i + 1) 0xd1000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xd1000 i); destruct (Z.leb_spec0 (i + 1) 0x67e000); cbn [andb]; try lia. reflexivity.
Qed.
Lemma seg3_base : Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_asan_segment_003) = 0xd1000.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma seg3_readable : seg_readable Tgt_zlib_uncompress3_fuzzer_asan_segment_003 = true.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma img_zero_run : forall (off n : N) m lo,
  zscanN Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_003 64 off n = true ->
  lo = 0xd1000 + Z.of_N off -> lo + Z.of_N n <= 0x67e000 ->
  (forall i, lo <= i < lo + Z.of_N n -> m (wa i) = None) ->
  forall i, 0 <= i < Z.of_N n -> mrd asegs m (wa (lo + i)) = Some (Z_to_bv 8 0).
Proof using . ltac2:(PinC.pin_clear []).
  intros off n m lo SC -> Hhi Hnone i Hi.
  unfold mrd. rewrite (Hnone (0xd1000 + Z.of_N off + i)) by lia.
  unfold seg_rom, memory_read. rewrite wa_unsigned by lia. change (Z.of_N 1) with 1.
  rewrite (a_find_segment_3 (0xd1000 + Z.of_N off + i)) by lia. rewrite seg3_readable, seg3_base. change (N.to_nat 1)
    with 1%nat.
  cbn [segment_read_bytes seg_bytes Tgt_zlib_uncompress3_fuzzer_asan_segment_003 segment_byte_at].
  rewrite seg3_chunk_bytes.
  replace (Z.to_N (0xd1000 + Z.of_N off + i - 0xd1000) <? 0x5ad000)%N with true by (symmetry; apply N.ltb_lt; lia).
  replace (Z.to_N (0xd1000 + Z.of_N off + i - 0xd1000)) with (off + Z.to_N i)%N by lia.
  rewrite (zscanN_sound _ 64 off n SC (Z.to_N i)) by lia. reflexivity.
Qed.
Lemma img_zero_stk : forall (off n : N) m lo,
  zscanN Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_003 64 off n = true ->
  lo = 0xd1000 + Z.of_N off -> lo + Z.of_N n <= 0x67e000 ->
  (forall i, lo <= i < lo + Z.of_N n -> m (wa i) = None) -> wr_at asegs m lo (Z.of_N n) ->
  stk asegs m lo (lo + Z.of_N n).
Proof using . ltac2:(PinC.pin_clear []).
  intros off n m lo SC Hlo Hhi Hnone W. pose proof (img_zero_run off n m lo SC Hlo Hhi Hnone) as R.
  destruct W as (W1 & W2 & W3). split; [lia|]. split; [lia|]. intros a Ha.
  split; [replace a with (lo + (a - lo)) by lia; apply W3; lia|].
  exists (Z_to_bv 8 0). replace a with (lo + (a - lo)) by lia. apply R. lia.
Qed.
Lemma rw_cells_CB0 : forall m A, 0 <= A -> A <= 2^64 -> rw_cells asegs m A [CB 0 []].
Proof using . ltac2:(PinC.pin_clear []).
  intros m A H0 H1. split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn. unfold bytes_at. cbn. split; [lia|]. split; [lia|]. intros i Hi. lia.
  - cbn. unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.
Lemma u32arr_nil : forall m A, 0 <= A -> A <= 2^64 -> u32arr asegs m A [].
Proof using . ltac2:(PinC.pin_clear []). intros m A H0 H1. unfold u32arr, bytes_at, wr_at. cbn. repeat split; intros;
  lia. Qed.
Lemma u64arr_nil : forall m A, 0 <= A -> A <= 2^64 -> u64arr asegs m A [].
Proof using . ltac2:(PinC.pin_clear []). intros m A H0 H1. unfold u64arr, bytes_at, wr_at. cbn. repeat split; intros;
  lia. Qed.
Lemma bytes_at_zero : forall m A n,
  (forall i, 0 <= i < Z.of_nat n -> m (wa (A + i)) = Some (Z_to_bv 8 0)) -> 0 <= A -> A + Z.of_nat n <= 2^64 ->
  bytes_at asegs m A (repeat (Z_to_bv 8 0) n).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n Z0 H0 H1. split; [lia|]. rewrite repeat_length. split; [lia|]. intros i Hi.
  rewrite (nth_error_repeat (Z_to_bv 8 0) Hi). unfold mrd. rewrite (Z0 (Z.of_nat i) ltac:(lia)). reflexivity.
Qed.
Lemma u32arr_zero : forall m A n,
  (forall i, 0 <= i < 4 * Z.of_nat n -> m (wa (A + i)) = Some (Z_to_bv 8 0)) -> wr_at asegs m A (4 * Z.of_nat n) ->
  u32arr asegs m A (repeat (Z_to_bv 64 0) n).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n Z0 W. pose proof W as (W1 & W2 & _). split; [| rewrite repeat_length; exact W].
  rewrite u32s_zero. apply bytes_at_zero; [| lia| lia]. intros i Hi. apply Z0. lia.
Qed.
Lemma u64arr_zero : forall m A n,
  (forall i, 0 <= i < 8 * Z.of_nat n -> m (wa (A + i)) = Some (Z_to_bv 8 0)) -> wr_at asegs m A (8 * Z.of_nat n) ->
  u64arr asegs m A (repeat (Z_to_bv 64 0) n).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n Z0 W. pose proof W as (W1 & W2 & _). split; [| rewrite repeat_length; exact W].
  rewrite u64s_zero. apply bytes_at_zero; [| lia| lia]. intros i Hi. apply Z0. lia.
Qed.
Lemma img_chunk : forall V m (l : list mfact) A cs,
  Forall (mfact_ok asegs V m) l ->
  existsb (fun f => match f with MImg lo' hi' => (lo' <=? A) && (A + Z.of_nat (cells_size cs) <=? hi') | _ => false end)
    l = true ->
  cells_wf cs -> rw_bytes_b asegs A (cells_bytes cs) = true -> 0 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  rw_cells asegs m A cs.
Proof using . ltac2:(PinC.pin_clear []).
  intros V m l A cs HM HE WF HB HA HHI.
  pose proof (cells_bytes_length cs WF) as LEN.
  assert (R : forall i, A <= i < A + Z.of_nat (cells_size cs) -> m (wa i) = None).
  { eapply mimg_cover; [exact HM| exact HE]. }
  eapply rw_cells_recast; [apply (rw_cells_image0 asegs m A (cells_bytes cs))| exact WF| cbn [cells_bytes cbytes];
    rewrite app_nil_r; reflexivity| cbn; rewrite LEN, Nat.add_0_r; reflexivity].
  - intros a Ha. rewrite <- (Z_to_bv_bv_unsigned a). apply R. rewrite LEN in Ha. lia.
  - exact HB.
  - exact HA.
  - rewrite LEN. exact HHI.
Qed.
End CANSEC3.
Ltac aimg := AsanHandoff_general.AD_handoff0.aimg_with img_chunk.
Section CANSEC4.
Context {rc : runConstT}.
Lemma rw_cells_cons : forall m A c cs,
  rw_cells asegs m A [c] -> rw_cells asegs m (A + Z.of_nat (csize c)) cs -> rw_cells asegs m A (c :: cs).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A c cs H1 H2. apply (proj2 (rw_cells_app asegs m A [c] cs)). split; [exact H1|].
  cbn [cells_size]. rewrite Nat.add_0_r. exact H2.
Qed.
Lemma rw_cells_hd : forall m A c cs, rw_cells asegs m A (c :: cs) -> rw_cells asegs m A [c].
Proof using . ltac2:(PinC.pin_clear []). intros m A c cs H. apply (proj1 (rw_cells_app asegs m A [c] cs)) in H as [H _].
  exact H. Qed.
Lemma rw_cells_tl : forall m A c cs, rw_cells asegs m A (c :: cs) -> rw_cells asegs m (A + Z.of_nat (csize c)) cs.
Proof using . ltac2:(PinC.pin_clear []). intros m A c cs H. apply (proj1 (rw_cells_app asegs m A [c] cs)) in H as [_ H].
  cbn [cells_size] in H. rewrite Nat.add_0_r in H. exact H. Qed.
End CANSEC4.
End ARepInit_kit.

Module ADepot_init.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
Import C7_IfaceHeap.PrimaryShadow0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr.
Import StepFAndExecF.ExecF.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase.
Import AsanRuntimeState.ADepot_iface BothRuntimeState_general.ADepot AsanRuntimeState.ADepot.
Import C8_Iface_general.ADepot C7_Iface.ADepot.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  ADepotKit.
Import C7_Iface.ADepot_tabscan C7_IfaceHeap.ARepInit_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require MainFactsAsan
  MainEntry.
Import AsanMainEntry.MainExport MainFactsAsan MainEntry.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma tab_image : forall i, TAB <= i < NUNIQ ->
  seg_rom asegs (wa i) = Some (Z_to_bv 8 0) /\ forall m, m (wa i) = None -> wview asegs m (wa i) <> None.
Proof using . ltac2:(PinC.pin_clear []).
  intros i Hi. unfold TAB, NUNIQ in Hi.
  assert (U : bv_unsigned (wa i) = i) by (apply wa_unsigned; lia).
  assert (FS : find_segment asegs i 1 = Some Tgt_zlib_uncompress3_fuzzer_asan_segment_003).
  { rewrite a_find_segment_1 by lia.
    destruct (Z.leb_spec0 0x10000 i); destruct (Z.leb_spec0 (i + 1) 0x3b000); cbn [andb]; try lia.
    destruct (Z.leb_spec0 0x3b000 i); destruct (Z.leb_spec0 (i + 1) 0xcc000); cbn [andb]; try lia.
    destruct (Z.leb_spec0 0xcc000 i); destruct (Z.leb_spec0 (i + 1) 0xd1000); cbn [andb]; try lia.
    destruct (Z.leb_spec0 0xd1000 i); destruct (Z.leb_spec0 (i + 1) 0x67e000); cbn [andb]; try lia. reflexivity. }
  assert (OFF : Z.to_N (i - Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_asan_segment_003)) = (0xe9858 + Z.to_N (i -
    Symbols.Asan.s__ZN11__sanitizerL8theDepotE))%N).
  { replace (Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_asan_segment_003)) with 0xd1000 by (vm_compute; reflexivity).
    lia. }
  pose proof (tab_byte_at (0xe9858 + Z.to_N (i - Symbols.Asan.s__ZN11__sanitizerL8theDepotE))%N ltac:(lia)) as B.
  split.
  - unfold seg_rom, memory_read. rewrite U. change (Z.of_N 1) with 1. rewrite FS.
    replace (seg_readable Tgt_zlib_uncompress3_fuzzer_asan_segment_003) with true by (vm_compute; reflexivity).
    rewrite OFF. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
    rewrite B. reflexivity.
  - intros m Hm. unfold wview. rewrite Hm, U, FS.
    replace (seg_writable Tgt_zlib_uncompress3_fuzzer_asan_segment_003) with true by (vm_compute; reflexivity).
    rewrite OFF, B. discriminate.
Qed.
Lemma tab_cell0 : forall m b, 0 <= b < 1048576 ->
  (forall i, TAB + 4 * b <= i < TAB + 4 * b + 4 -> m (wa i) = None) ->
  rw_cells asegs m (TAB + 4 * b) [C4 (Z_to_bv 64 0)].
Proof using . ltac2:(PinC.pin_clear []).
  intros m b Hb Hnone. unfold TAB, NUNIQ in *.
  split; [split|].
  - cbn. split; [reflexivity| exact I].
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    assert (R : TAB <= Symbols.Asan.s__ZN11__sanitizerL8theDepotE + 4 * b + Z.of_nat i < NUNIQ) by (unfold TAB, NUNIQ;
      lia).
    destruct (tab_image _ R) as [SR _].
    unfold mrd. rewrite Hnone by lia. rewrite SR.
    destruct i as [|[|[|[|i]]]]; try reflexivity. lia.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    assert (R : TAB <= Symbols.Asan.s__ZN11__sanitizerL8theDepotE + 4 * b + i < NUNIQ) by (unfold TAB, NUNIQ; lia).
    destruct (tab_image _ R) as [_ WV]. apply WV. apply Hnone. lia.
Qed.
End CANSEC1.
Local Ltac mf V m HM f H := pose proof (mfact_find asegs V m _ f HM ltac:(vm_compute; reflexivity)) as H; cbn [mfact_ok
  zv cellw] in H.
Import C7_IfaceHeap_general2.ADepot_init.
Section CANSEC2.
Context {rc : runConstT}.
Lemma stk_of_zero : forall m a n, 0 <= a ->
  (forall i, 0 <= i < n -> m (wa (a + i)) = Some (Z_to_bv 8 0)) -> wr_at asegs m a n -> stk asegs m a (a + n).
Proof using . ltac2:(PinC.pin_clear []).
  intros m a n Ha Z0 (W1 & W2 & W3). split; [lia|]. split; [lia|]. intros x Hx.
  replace x with (a + (x - a)) by lia. split; [apply W3; lia|].
  exists (Z_to_bv 8 0). unfold mrd. rewrite Z0 by lia. reflexivity.
Qed.
Lemma wr_at_sub' : forall m a n a' n', wr_at asegs m a n -> 0 <= a' -> a <= a' -> a' + n' <= a + n -> wr_at asegs m a'
  n'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m a n a' n' (W1 & W2 & W3) H0 H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.
Lemma BUD_le : forall U hs n, Forall (fun u => (length u <= 254)%nat) U -> BUD U hs n <= 255 * Z.of_nat (length U).
Proof using . ltac2:(PinC.pin_clear []).
  induction U as [|u U IH]; intros hs n F; cbn [BUD length]; [lia|].
  inversion F; subst. specialize (IH hs n ltac:(assumption)). unfold ucost. destruct (has_hash hs n (hashU u)); lia.
Qed.
Lemma CNT_le : forall U hs n, CNT U hs n <= Z.of_nat (length U).
Proof using . ltac2:(PinC.pin_clear []).
  induction U as [|u U IH]; intros hs n; cbn [CNT length]; [lia|].
  specialize (IH hs n). destruct (has_hash hs n (hashU u)); lia.
Qed.
Definition hw0 (w : bool) : Z := if w then 11519883094563507069 else 12622338359168852680.
Definition bw0 (w : bool) : Z := if w then 805757 else 778952.
Definition D0 (w : bool) : dstate :=
  mkD 1 (fun b => if b =? bw0 w then 1 else 0) (fun _ => hw0 w) (fun _ => 0) (fun _ => 1) (tf0 w).
Lemma bw0_bkt : forall w, bkt (hw0 w) = bw0 w.
Proof using . ltac2:(PinC.pin_clear []). intros [|]; reflexivity. Qed.
Lemma D0_wf : forall w U, (length U <= 4096)%nat -> Forall (fun u => (length u <= 254)%nat) U -> dwf U (D0 w).
Proof using . ltac2:(PinC.pin_clear []).
  intros w U LU FU. pose proof (BUD_le U (fun _ => hw0 w) 1 FU) as B1. pose proof (CNT_le U (fun _ => hw0 w) 1) as C1.
  assert (HW : 0 <= hw0 w < 2^64) by (destruct w; cbn; lia).
  assert (TF : 0 <= tf0 w <= 3) by (destruct w; cbn; lia).
  unfold dwf, D0; cbn [dN dhd dhs dlk dsid dtf].
  split; [lia|]. split. { intros i Hi. lia. }
  split. { intros b Hb. destruct (Z.eqb_spec b (bw0 w)); [| lia]. split; [lia|]. intros _. rewrite bw0_bkt. lia. }
  split. { intros i Hi. split; [exact HW|]. split; [lia|]. intros C. exfalso. exact (C eq_refl). }
  split. { intros i Hi. rewrite bw0_bkt, Z.eqb_refl. assert (i = 1) by lia. subst i. cbn. left. reflexivity. }
  change (Z.to_nat 1) with 1%nat. lia.
Qed.
Theorem adepot_init : forall (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem),
  Forall (mfact_ok asegs V m) asan_mem_facts ->
  Forall (mfact_ok asegs V m) (asan_mem_facts_w w) ->
  Forall (pfact_ok V) asan_pure_facts ->
  (length U <= 4096)%nat -> Forall (fun u => (length u <= 254)%nat) U ->
  32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
  ADEPOTi (mkALayout (LV V) w U) m.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros V w U m HM HMW HP LU FU HAT.
  set (L := mkALayout (LV V) w U).
  assert (EN : al_nodes L = 4096 * V 453%nat) by reflexivity.
  assert (ES : al_store L = 4096 * V 454%nat) by reflexivity.
  assert (EU : al_U L = U) by reflexivity.
  exists (D0 w). split; [rewrite EU; apply D0_wf; assumption|].
  pf V HP (PVar 453 1662 34359736064) P469. pf V HP (PVar 454 1662 34359734272) P470.
  pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10)))
    (ZLit (-8388608))) 140737496743936) DW469.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096) (ZV 10)))
    (ZLit (-8388608))) 140737496743936) DW470.
  pf V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZMul (ZLit 4096) (ZV 454)) 8388608) D56.
  split.
  2:{ unfold dlayout. rewrite EN, ES. unfold KitCore_general.ABase.AIMG_HI. repeat split; try (clear - P469 P470 P0 P6
    P10
    DW469 DW470 D56 HAT; lia).
      all: rewrite Z.mul_comm; apply Z_mod_mult. }
  clear DW469 DW470.
  mf V m HM (MCell (ZLit 1747032) 8 (ZMul (ZLit 4096) (ZV 454))) CPTR.
  mf V m HM (MCell (ZLit 6006872) 4 (ZLit 1)) CNU.
  mf V m HM (MCell (ZLit 6006888) 8 (ZMul (ZLit 4096) (ZV 453))) CMAP.
  mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 24)) 4 (ZLit 0)) CN24.
  mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 28)) 4 (ZLit 1)) CN28.
  mf V m HM (MZero (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 32)) 1048544) ZN.
  mf V m HM (MWr (ZMul (ZLit 4096) (ZV 453)) 1048576) WN.
  mf V m HM (MWr (ZMul (ZLit 4096) (ZV 454)) 8388608) WS.
  mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 8)) 8 (ZLit Symbols.Asan.s___asan_register_globals_pd0)) CS8.
  assert (WF : rw_cells asegs m Symbols.Asan.s__ZN11__sanitizerL10stackStoreE [C8 (Z_to_bv 64 (tf0 w))]
            /\ rw_cells asegs m 1747040 [C4 (Z_to_bv 64 (tf0 w))]
            /\ rw_cells asegs m (Symbols.Asan.s__ZN11__sanitizerL8theDepotE + 4 * bw0 w) [C4 (Z_to_bv 64 1)]
            /\ (forall i, 1747048 <= i < Symbols.Asan.s__ZN11__sanitizerL8theDepotE + 4 * bw0 w -> m (wa i) = None)
            /\ (forall i, Symbols.Asan.s__ZN11__sanitizerL8theDepotE + 4 * bw0 w + 4 <= i < 6006872 -> m (wa i) = None)
            /\ rw_cells asegs m (4096 * V 453%nat + 16) [C8 (Z_to_bv 64 (hw0 w))]
            /\ rw_cells asegs m (4096 * V 454%nat) [C8 (Z_to_bv 64 (if w then 2 else 1))]
            /\ stk asegs m (4096 * V 454%nat + 16) (4096 * V 454%nat + 8388608)).
  { destruct w; cbn [tf0 bw0 hw0] in *; unfold asan_mem_facts_w in HMW.
    - mf V m HMW (MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL10stackStoreE) 8 (ZLit 3)) F1. mf V m HMW (MCell (ZLit
      1747040) 4 (ZLit 3)) F2.
      mf V m HMW (MCell (ZLit 5035596) 4 (ZLit 1)) F3. mf V m HMW (MImg 1747048 5035596) F4. mf V m HMW (MImg 5035600
        6006872) F5.
      mf V m HMW (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) 8 (ZLit 11519883094563507069)) F6.
      mf V m HMW (MCell (ZMul (ZLit 4096) (ZV 454)) 8 (ZLit 2)) F7.
      mf V m HMW (MCell (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 16)) 8 (ZLit
        Symbols.Asan.s___asan_register_elf_globals_p38)) F8.
      mf V m HMW (MZero (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 24)) 8388584) F9.
      refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 _))))))).
      apply (stk_merge asegs m _ (4096 * V 454%nat + 24)); [| | lia].
      + pose proof (stk_of_rw_cells asegs m _ _ F8) as K. cbn [cells_size csize Nat.add] in K.
        replace (4096 * V 454%nat + 16 + Z.of_nat 8) with (4096 * V 454%nat + 24) in K by lia. exact K.
      + replace (4096 * V 454%nat + 8388608) with (4096 * V 454%nat + 24 + 8388584) by lia.
        apply stk_of_zero; [lia | exact F9 |]. eapply wr_at_sub'; [exact WS | lia | lia | lia].
    - mf V m HMW (MCell (ZLit Symbols.Asan.s__ZN11__sanitizerL10stackStoreE) 8 (ZLit 2)) F1. mf V m HMW (MCell (ZLit
      1747040) 4 (ZLit 2)) F2.
      mf V m HMW (MCell (ZLit 4928376) 4 (ZLit 1)) F3. mf V m HMW (MImg 1747048 4928376) F4. mf V m HMW (MImg 4928380
        6006872) F5.
      mf V m HMW (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) 8 (ZLit 12622338359168852680)) F6.
      mf V m HMW (MCell (ZMul (ZLit 4096) (ZV 454)) 8 (ZLit 1)) F7.
      mf V m HMW (MZero (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 16)) 8388592) F9.
      refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 _))))))).
      replace (4096 * V 454%nat + 8388608) with (4096 * V 454%nat + 16 + 8388592) by lia.
      apply stk_of_zero; [lia | exact F9 |]. eapply wr_at_sub'; [exact WS | lia | lia | lia]. }
  destruct WF as (CTF & CST & CBK & IM1 & IM2 & CN16 & CS0 & SKS16).
  unfold dcells, D0; cbn [dN dhd dhs dlk dsid dtf]. rewrite EN, ES. unfold SSTF, SSPTR, SSST, NUNIQ, MAP1.
  split; [exact CTF|]. split; [exact CPTR|]. split; [exact CST|]. split; [exact CNU|]. split; [exact CMAP|].
  split.
  { intros b Hb. destruct (Z.eqb_spec b (bw0 w)) as [->|NE]; [exact CBK|].
    apply tab_cell0; [exact Hb|]. unfold TAB. intros i Hi.
    assert (BW : 0 <= bw0 w < 1048576) by (destruct w; cbn; lia).
    destruct (Z.lt_ge_cases b (bw0 w)); [apply IM1; lia | apply IM2; lia]. }
  split.
  { intros i Hi. assert (i = 1) by lia. subst i.
    apply (proj2 (rw_cells_app asegs m _ [_] _)). split; [exact CN16|]. cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app asegs m _ [_] [_])). cbn [cells_size csize Nat.add]. split.
    - replace (4096 * V 453%nat + 16 * 1 + Z.of_nat 8) with (4096 * V 453%nat + 24) by lia. exact CN24.
    - replace (4096 * V 453%nat + 16 * 1 + Z.of_nat 8 + Z.of_nat 4) with (4096 * V 453%nat + 28) by lia. exact CN28. }
  split.
  { replace (4096 * V 453%nat + 1048576) with (4096 * V 453%nat + 32 + 1048544) by lia.
    replace (4096 * V 453%nat + 16 * (1 + 1)) with (4096 * V 453%nat + 32) by lia.
    apply stk_of_zero; [lia | exact ZN |]. eapply wr_at_sub'; [exact WN | lia | lia | lia]. }
  apply (stk_merge asegs m _ (4096 * V 454%nat + 8)); [| | lia].
  { pose proof (stk_of_rw_cells asegs m _ _ CS0) as K. cbn [cells_size csize Nat.add] in K.
    replace (4096 * V 454%nat + Z.of_nat 8) with (4096 * V 454%nat + 8) in K by lia. exact K. }
  apply (stk_merge asegs m _ (4096 * V 454%nat + 16)); [| exact SKS16 | lia].
  pose proof (stk_of_rw_cells asegs m _ _ CS8) as K. cbn [cells_size csize Nat.add] in K.
  replace (4096 * V 454%nat + 8 + Z.of_nat 8) with (4096 * V 454%nat + 16) in K by lia. exact K.
Qed.
End CANSEC2.
End ADepot_init.
