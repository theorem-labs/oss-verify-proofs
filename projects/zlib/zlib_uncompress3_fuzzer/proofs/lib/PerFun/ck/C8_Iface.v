(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ABase.v (release lines 18,
   42-47, 79-84, 87, 109, 135-151, 153-170; 3 names not in the release; addresses written as Symbols names), ADepot.v
   (release lines 17-27, 29-31, 36-59, 70-78, 80-86, 90, 92-94, 96-104, 115-116, 118-125, 127-131, 133-136, 138-149,
   151-161, 163-176, 178-191, 193-200, 203-211, 213-219, 221-231, 233-288, 290-295, 297-305, 307-313, 315-316, 318-328,
   330-333, 335-336, 338-361; addresses written as Symbols names), ADepot_tabscan.v (release lines 21-28, 30-46, 49-51,
   54-55, 57-58, 60-68), AKit.v (release lines 18-24, 73-76, 81-88, 90-96, 140-143), AKitQ.v (release lines 17-27,
   29-58, 60-72, 75-88, 90-102, 105-110, 117-141, 143-146, 148-149, 151-152), AProto.v (release lines 37-45, 81-91, 98,
   114-116), AQConst.v (release lines 13-17, 19-24, 27, 29-43; addresses written as Symbols names), ARep.v (its Require,
   Import, Unset and Open Scope lines only), AFrameD.v (release lines 18-19, 21-26, 28-34, 36-44, 52-64, 66-78, 80-82),
   AHeapP.v (release lines 36-37, 39-45, 47-49, 51-52, 54-69, 71-88, 90-104, 106-115, 117-126, 128-134, 136-149,
   151-152, 184-185), ARefill_iface.v (release lines 20-29, 31-35, 37-38, 40-43, 45-48, 51-58, 61-75, 77-93; addresses
   written as Symbols names), ARepQ.v (release lines 20, 22-26, 39-43, 45-47, 50-56, 58-64, 66-69, 71-73, 75-78, 81-85,
   87-91, 96-104, 106-109, 111-117, 119-120, 122), AFreeGeo.v (release lines 28-47, 49-56, 58-67, 70-82, 84-91, 93-97,
   112-120, 122-134), ARepQP.v (release lines 18-19, 21-26, 28-38, 40-55, 57-63, 65-70, 73-81, 83-85, 92-101, 103-113,
   115-122, 124-134, 136-142, 145-150, 152-198), AFreeRep.v (release lines 18-25, 27-35, 39, 43-47, 49-54, 56-66, 68-78,
   80-81, 83-87, 89-95, 97-105, 110-112, 116-120, 122-127, 129-133, 135-145, 147-157, 159-169, 171-172, 174-183,
   185-191, 193-200, 202-242, 247-250, 256-257, 259-268, 270-287, 289-292, 294-335, 338-339, 341-362, 364-416, 426-451,
   453-477, 479-512, 514-523, 526-556, 558-563, 565-574, 576-586, 588-597, 605-619, 621-624, 628-647), AFreeStoreK.v
   (release lines 20-25, 27-35, 55-66, 78-82, 84-86, 88-90, 92-95, 97-102, 104-109, 111-118, 120-124, 132-152, 154-173,
   176-182; addresses written as Symbols names), F_aalloc_s.v (release lines 19-25, 27-50, 52-75, 77-89, 91-102,
   104-119, 121-146; 6 names not in the release; addresses written as Symbols names), F_acache.v (release lines 25-26,
   29-39), F_acache2.v (release lines 24-25, 28-38; addresses written as Symbols names), F_adepot1.v (release lines
   28-34, 40-41, 52, 54-89, 91-105, 109-115, 117-135, 137-150, 187-193, 195-217, 266-277, 279-387, 401-438, 459-461,
   463-500; addresses written as Symbols names), F_adepot.v (release lines 31-44, 46-57, 84-86, 89-135, 167, 169-347,
   350-351, 353; addresses written as Symbols names), F_aunwind.v (release lines 26-37, 39-70, 365-366, 369-380,
   382-462; 9 names not in the release; addresses written as Symbols names), F_aalloc1.v (release lines 25, 27-60,
   62-85, 87-93), F_aunwind2.v (release lines 27-28, 76-152; 9 names not in the release), F_extenddftf2.v (release lines
   29-34, 42-93; 1 name not in the release), F_memset.v (release lines 43-50, 187-200; 1 name not in the release;
   addresses written as Symbols names), F_apoison.v (release lines 30-40, 42-49, 133-164; 1 name not in the release;
   addresses written as Symbols names), F_apoison0.v (release lines 134-141, 143-159, 161-177; 1 name not in the
   release; addresses written as Symbols names); the modules Defaults_ShadowTac, Defaults_Step, Defaults_StepFast,
   Defaults_Tac, Defaults_ZBridge and Defaults_StepF hold copies of the release bodies of tactic hooks, each renamed
   with _default, and of the bodies that Lib/StepFast.v gives step_core and zstep, renamed with _set1, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ShadowTac.v (line 52),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Step.v (lines 251-257, 426-440, 620-635,
   637-661, 663-667, 768-790, 887),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StepFast.v (lines 2350-2351),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Tac.v (lines 904-907),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ZBridge.v (lines 313-328) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 211-246, 300-309, 342-366,
   406), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; each of these modules also has a Require of ZArithSel and a
   Require Import of the file it copies from; in the 28 modules made from release files, these sentences that the
   release texts do not have: 72 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run
   the hypothesis selection of ZArithSel (a Require of ZArithSel in 24 of the 28 modules); 12 Local redefinitions that
   set the tactic hooks zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed
   with _default) in the Defaults_ modules of ck/C8_1.v; 4 release sentences in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them Local redefinitions); Proof
   using lines on 244 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the
   section variables that its list does not name, but not one that the goal depends on, nor a section Let whose
   hypotheses all stay; in those modules, besides the Requires of ZArithSel, 277 Require, Import and Export sentences
   that the release texts do not have (69 Import sentences of modules of the merged ck/ files (for example Import
   C8_1.ABase); 57 release sentences with some of their names only; 110 release sentences (whole, or with only some of
   their names) in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 7 release
   sentences (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 13 Requires of lib/Symbols.v; 21 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes)), in place of 134 of theirs; in the 28
   modules made from release files, against the release texts, leaving out changes only of white space or of these kinds
   (Require, Import and Export sentences; numbers written as Symbols names; module paths of
   asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines; pin_clear
   steps; Local redefinitions of tactics; and Section CANSEC, Context and End CANSEC lines): 43 new or changed proofs,
   in the modules F_aalloc_s, F_aunwind, F_aunwind2, F_extenddftf2, F_memset, F_apoison and F_apoison0; 28 new or
   changed lemma statements, in the modules F_aalloc_s, F_aunwind, F_aunwind2, F_extenddftf2, F_memset, F_apoison and
   F_apoison0; 19 other new or changed sentences, in the modules ABase, AKit, F_aalloc_s, F_aunwind, F_aunwind2,
   F_extenddftf2, F_memset, F_apoison and F_apoison0; besides the cited lines, the modules with cited lines copy word
   for word these lines of the same release files (each release line counted once): 173 lines of Require and Import
   sentences; 225 lines of Section, Variable, Variables, Hypothesis and End sentences; 9 lines of Let definitions; 27
   lines of Unset sentences; 33 lines of Open Scope sentences; 236 lines of Ltac definitions, Ltac redefinitions and
   Tactic Notations; and 2 lines of Arguments sentences; outside the cited lines, the modules with cited lines hold 41
   release lines whose only change is white space (line breaks or indentation), and 110 whose only change, apart from
   white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are written as paths of
   asan_agrees_alloc_forced_only (106 lines of Require sentences and 4 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 45 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 26 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the tactic kind starts with kpre_free of that file, through
   the new tactic kpre, in place of its own first step; the lemmas KF_ctx, KF_t, KF_res and KF_obj start with kpre and
   name, for each written range, the hypothesis that keeps it apart (for the list's block and the global list's word,
   one for each of their two cases), with the tactics kws, kw, klst and kgl of that file. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are new. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: F_memsetZ.v (release lines
   18-24, 26-45), F_pop_arg.v (release lines 23, 28-34, 36-47, 49-50, 80-81, 93-159; pop_arg_spec proved from the walk
   of pop_arg in zshared/P1.v and firstn4_le8 from its copy there; va_read8 and va_read4 removed; addresses written as
   Symbols names), F_syscalls.v (release lines 60-61, 144-153, 155-163, 165-209, 215-218, 220-233, 235-290; 8 names not
   in the release; addresses written as Symbols names), FsKit.v (release lines 98-103, 105-106, 112-140, 142-147),
   AShadowChunks.v (release lines 17-21, 28-51), MonadF.v (release lines 23, 44-51, 53-63, 65-74, 76-85, 87-94, 103-109,
   113, 122-125, 130-132, 134-135, 190-192, 197-204, 233-235), MonadF2.v (release lines 19-20, 22-23, 25-30, 32-34,
   36-38, 47, 49-54, 59, 62, 64-69, 71-76, 78-82, 84-85, 87-88), Printf_outsA.v (release lines 25, 28-32, 34-35, 37-44,
   47-49, 51-73, 75-82, 84-100, 102-128, 130-132, 134-137), RtCells.v (release lines 21-28, 30-31; addresses written as
   Symbols names), AF_atexit.v (release lines 19, 94-99, 101-108, 110-123), AF_atexit_proof.v (release lines 40-58,
   60-103), F_rip.v (release lines 28-35, 207-221; 1 name not in the release; addresses written as Symbols names),
   F_tryinit.v (release lines 20-27, 29-46; 1 name not in the release; addresses written as Symbols names), I_fwrite.v
   (release lines 45, 48-58, 73-94, 97-103, 110, 131, 133-138, 140-154, 157-162, 174-185, 187-190, 192-207, 209-222,
   224-239, 241-291; addresses written as Symbols names), I_memcpy.v (release lines 29-38, 45-47, 92-101, 103-110,
   361-385; 1 name not in the release; addresses written as Symbols names), I_memset.v (release lines 29-38, 45-46,
   81-87, 89-96, 100-104, 250-267; 1 name not in the release), I_read.v (release lines 31-45, 52, 98-105, 107-113,
   300-321; 1 name not in the release; addresses written as Symbols names), StdioFiles.v (release lines 18, 31-33,
   35-36; addresses written as Symbols names), Stdio_kit.v (release lines 23-24, 137-138), AExit.v (release lines 23),
   F_stdio_write.v (release lines 20, 31, 47-57, 438-466; 2 names not in the release), F_stdio_flush.v (release lines
   21-67), F_stdout_write.v (release lines 22, 25-28, 30, 49-67, 78-87, 89-95, 97-104, 111-112, 114-124, 126-236),
   F_vfprintf.v (release lines 36, 44-61, 63-81, 84-85, 98), Printf_bridge.v (release lines 24-26, 28-43, 45-51, 53-60,
   62-85, 87-96), Stdio_kit2.v (release lines 17-21, 23-29), Stdio_kitI.v (release lines 20-27, 29-59, 62-70, 72-108,
   110-118, 120-146; addresses written as Symbols names), F_fwritex_gen.v (release lines 22, 26-32, 34-61, 64-74,
   148-192, with new proofs at 34-61, 148-192: exact of the walk in zshared/P2.v; also the new lemma fwritex_code_AU;
   removed: fwx_tail; addresses written as Symbols names), F_fwrite.v (release lines 106-210, with a new proof at
   106-210: exact of the walk in zshared/P2.v; also the new lemma fwrite_code_AU; removed: bv_eqb_refl', fwx_nofit0,
   land8_of_land40, zb_length'), F_fwritex_stderr.v (release lines 22-25, 27-160), F_fwritex_stdout.v (release lines
   173-180, 183-184, 190-578, with new proofs at 173-180, 190-578: exact of the walk in zshared/P2.v; also the new
   definition fwritex_zhw_AU; removed: RBstdout_facts, after_last_nl_app_nonl, after_last_nl_found, after_last_nl_nil,
   after_last_nl_range, after_last_nl_snoc, appW_stdout, combine_app1, scan_loop, scan_st, split_at_znth, zb_app,
   zb_length, zb_to_bytes, zbv_sub_wrap; addresses written as Symbols names); in the 31 modules made from release files,
   these sentences that the release texts do not have: 93 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and
   tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 30 of the 31 modules); 84
   Local redefinitions that set the tactic hooks acc_facts, is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store,
   mem_after_store_opt, step_core, transport_chunks, zs_idioms, zs_idioms_in, zs_wrap, zs_wrap_in and zstep back to
   their release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 2 Local redefinitions
   that set step_core and zstep to the bodies that asan_agrees_alloc_forced_only/Lib/StepFast.v gives them, copied
   (renamed with _set1) in the module Defaults_StepFast of ck/C8_1.v; 30 other Local redefinitions, of acc_facts,
   is_concrete_map, lia, lia3, map_cbv_get, map_cbv_set, mem_after_store, mem_after_store_opt, solve_load, tlia,
   transport_chunks, zify_pre_extra, zs_idioms, zs_idioms_in, zs_wrap, zs_wrap_in and zstep, each with the body that a
   release file gives that tactic (20 of them with names in the body written with a longer module path in front, for
   example solve_load_base as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base); 8 release
   sentences in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them Local
   redefinitions); 3 Open Scope lines, each a second copy of one that its module already has; Proof using lines on 129
   lemmas, 122 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in those modules, besides the Requires of ZArithSel, 350 Require, Import and Export sentences that the release
   texts do not have (80 Import sentences of modules of the merged ck/ files (for example Import C8_1.F_memset); 67
   release sentences with some of their names only; 160 release sentences (whole, or with only some of their names) in
   which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 5 release sentences (whole, or
   with only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 12 Requires of lib/Symbols.v; 1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 4 second copies, in the same module, of release sentences
   (for example Import ListNotations); 21 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import F_pop_arg)), in
   place of 187 of theirs; in the 31 modules made from release files, against the release texts, leaving out changes
   only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; module
   paths of asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines;
   pin_clear steps; Local redefinitions of tactics; Section CANSEC, Context and End CANSEC lines; and Open Scope lines):
   37 new or changed proofs, in the modules F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset, I_read,
   F_stdio_write, F_vfprintf, F_fwritex_gen, F_fwrite and F_fwritex_stdout; 21 new or changed lemma statements, in the
   modules F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset, I_read, F_stdio_write, F_fwritex_gen and
   F_fwrite; 15 other new or changed sentences, in the modules F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset, I_read,
   F_stdio_write and F_fwritex_stdout; besides the cited lines, the modules with cited lines copy word for word these
   lines of the same release files (each release line counted once): 159 lines of Require and Import sentences; 204
   lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 31 lines of Unset sentences; 36 lines
   of Open Scope sentences; 245 lines of Ltac definitions, Ltac redefinitions and Tactic Notations; and 2 lines of
   Arguments sentences; outside the cited lines, the modules with cited lines hold 33 release lines whose only change is
   white space (line breaks or indentation), 2 whose only change, apart from white space, is that numbers are written as
   Symbols names, and 168 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (160 lines of Require
   sentences and 8 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 49 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 31 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the definition of mteq and the laws of teq and mteq (the sections Teq and MTeq of
   the module MonadF2, but for the lemma implAM_teq) are removed here, with the Local Open Scope mspec_scope that only
   they needed; they are now in zshared/TreeEq.v, which the module loads and exports. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_1.v, SHA-256
   ddcd81843289992ffe585c87c6bdee7e7d89650e3c8419c835a79d5110984a85 and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_2.v, SHA-256
   200f5d3aa9070548f1e903911f0dfe3b4059adf4fcba107717a1f83f2fcd80aa; modules of ck/C8_1.v, ck/C8_2.v, unchanged, by
   themselves: no step walk stands in them; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; a tactic called by another
   name. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_Iface.v, SHA-256
   d8fbeb8422dd472167814ba5b32026f0f4433aec6000ef0360b34f5c625858d3; with the module paths and addresses of this target.
   *)
(* The definitions and facts that the statements of the ASan and UBSan build name: its base facts, the
   allocator's stack depot, quarantine and heap, the call contracts, the run-time state's cells, the file
   descriptors and the output buffers, with the tactic bodies that these modules set again. No step walk stands
   here. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals MachineSteps_FastStepsAndStepDiet Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From Stdlib Require ZArith NArith List Lia Bool.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells
  RegsEquivAnd2More Arr ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes AGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  SysStepAndMonadX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  AProtoAnd2More BothRuntimeState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  HexScanFastAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA.
From Stdlib Require Permutation.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require ABytes
  Stdio_kitAndRtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  Stdio_pureAndMM_syscalls.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothRuntimeState_general C8_Iface_general C8_Iface_general2And3More KitCore_general
  SFModel_generalAndF_memset_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Bytes_data.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.

Module Defaults_Step.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Cells.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec.

Export MemAnd3More.FP MachineStepsAndNumberGoals.ZBridge.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import MachineStepsAndNumberGoals.Step.
Ltac is_concrete_map_default R := lazymatch R with TNode _ _ _ => idtac | TEmpty => idtac end.
Ltac map_cbv_get_default :=
  let g := lazymatch goal with |- ?g => g end in
  let g' := eval cbv beta iota delta [tget] in g in set_concl g'.
Ltac map_cbv_set_default :=
  let g := lazymatch goal with |- ?g => g end in
  let g' := eval cbv beta iota delta [tset] in g in set_concl g'.
Ltac mem_after_store_default :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    lazymatch goal with
    | H : rw_cells segs m A ?cs |- _ =>
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
          let m' := fresh "m" in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:Heqm;
          clear Heqm; try clear m; try rename H' into H
        end
    end
  end.
Ltac mem_after_store_opt_default :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ _) _) => mem_after_store
  | _ => idtac
  end.
Ltac step_core_default segs R F pc fc rv m ro :=
  let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
  lazymatch fw with
  | Some ?w =>
    let ec := eval vm_compute in (is_ecall w) in
    lazymatch ec with
    | false =>
      let d := eval vm_compute in (decode_any w) in
      lazymatch d with
      | Some (?i, ?sz) =>
        eapply (evt_step_gen segs _ R F (Z_to_bv 64 pc) fc rv m ro w i sz);
        [ vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity
        | exec_pre i;
          exec_cbv; simp_is_x0; simp_regs; vnorm_for i;
          try solve_load; try solve_store;
          reflexivity
        | simp_regs; vnorm_for i; mem_after_store_opt; post_step i ]
      | None => fail "undecodable instruction at" pc
      end
    | true => fail "ecall at" pc
    end
  | None => fail "no instruction at" pc
  end.
Ltac zstep_default := step; zsimp.
End Defaults_Step.

Module Defaults_Tac.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr.
Export MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr RegsEquivAnd2More.Image.
Export MachineSteps_FastStepsAndStepDiet.StepDiet.
From Ltac2 Require Ltac2.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import Ltac2.
Export MachineSteps_FastStepsAndStepDiet.StepFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac.
End Defaults_Tac.

Module Defaults_ZBridge.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.

Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import MachineStepsAndNumberGoals.ZBridge.
Ltac zs_wrap_default e := rewrite (unsigned_lit_wrap e).
Ltac zs_wrap_in_default e H := rewrite (unsigned_lit_wrap e) in H.
End Defaults_ZBridge.

Module Defaults_ShadowTac.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import AFreeModelAnd4More.ShadowTac.
Ltac acc_facts_default B := assert (B : True) by exact I.
End Defaults_ShadowTac.

Module Defaults_StepFast.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame.
From Ltac2 Require Import Ltac2 Printf.
From Ltac2 Require Import Bool.
Import Ltac2.Bool.BoolNotations.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import MachineSteps_FastStepsAndStepDiet.StepFast.
Ltac step_core_set1 segs R F pc fc rv m ro := ltac2:(sf_core false).
Ltac zstep_set1 := ltac2:(sf_core true).
End Defaults_StepFast.

Module Defaults_StepF.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr Tac.
Export MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr RegsEquivAnd2More.Image
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
    MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require StoreFast
  WalkAndLiaTier0U.
Export OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast
  WalkAndLiaTier0U.Walk.
Export StepFAndExecF.ExecF.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From Ltac2 Require Import Ltac2 Printf.
From Ltac2 Require Import Bool.
Import Ltac2.Bool.BoolNotations.
Import StepFAndExecF.StepF.
Ltac mem_after_store_default :=
  lazymatch goal with
  | |- evtF ?segs _ ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    let kz := eval vm_compute in (Z.of_nat kn) in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB; lit_of_nat_in HB;
          change (write_to_mem m (wa (A + Z.of_nat kn)) bs) with (write_to_mem m (wa (A + kz)) bs);
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + kz)) c') in HI;
              [ | exact I
                | change (wa (A + kz)) with (wa (A + Z.of_nat kn));
                  apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          change (wa (A + Z.of_nat kn)) with (wa (A + kz)) in H';
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + kz)%Z (cbytes c');
          footprint_after_store segs m (A + kz)%Z (cbytes c');
          let m' := fresh "m" in
          remember (write_to_mem m (wa (A + kz)) (cbytes c')) as m' eqn:Heqm;
          clear Heqm; clear HB; try clear m; try rename H' into H
        end
    end
  end.
Ltac mem_after_store_opt_default :=
  norm_lit_store_bytes;
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ (write_to_mem ?m (wa (?A + Z.of_nat _)) _) _) =>
      match goal with
      | H : rw_cells segs m A _ |- _ => mem_after_store
      | _ => idtac
      end
  | _ => idtac
  end.
Ltac step_core_default segs RNG R F pc fc rv m ro :=
  let fw := eval vm_compute in (fetch_word segs (Z_to_bv 64 pc)) in
  lazymatch fw with
  | Some ?w =>
    let ec := eval vm_compute in (is_ecall w) in
    lazymatch ec with
    | false =>
      let d := eval vm_compute in (decode_any w) in
      lazymatch d with
      | Some (?i, ?sz) =>
        eapply (evtF_step_acc segs RNG);
        [ reflexivity
        | rewrite (stepF_gen segs R F (Z_to_bv 64 pc) fc rv m ro w i sz) by (vm_compute; reflexivity);
          exec_pre i;
          exec_cbv; simp_is_x0; simp_regs; vnorm_for i;
          try solve_load; try solve_store;
          reflexivity
        | solve_accs
        | simp_regs; vnorm_for i; mem_after_store_opt; post_step i ]
      | None => fail "undecodable instruction at" pc
      end
    | true => fail "ecall at" pc
    end
  | None => fail "no instruction at" pc
  end.
Ltac zstep_default := step; zsimp.
End Defaults_StepF.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.

Module ABase.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr ITree
  Nodes
  Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow.
Import StepFAndExecF.ExecF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Export ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import KitCore_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABase.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Notation amem := (word -> option byte).
Section ABLK.
Context {rc : runConstT}.
Lemma ablk_sub : forall lo hi lo' hi', ablk lo hi -> lo <= lo' -> hi' <= hi -> ablk lo' hi'.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros lo hi lo' hi' H A B. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
Lemma ablk_lin : forall lo hi, ablk lo hi -> AIMG_HI <= lo /\ 0 <= lo /\ hi <= ATOP /\ hi + 8 <= 2^47.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros lo hi H. atop_facts. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
Lemma ablk_app_blk : forall lo hi, ablk lo hi -> lo <= hi -> app_blk lo hi.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros lo hi H LE. atop_facts. unfold ablk, app_blk, AIMG_HI, KLS, KLOW,
  KHIGH, KEND in *. lia. Qed.
End ABLK.
Definition AFLAGS : Z := Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE.
Definition AINITED : Z := Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE.
Definition ACANPOISON : Z := Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE.
Definition APGSZ : Z := Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE.
Definition ATSDI : Z := Symbols.AsanUbsan.s__ZN6__asanL14tsd_key_initedE.
Definition ATSDK : Z := Symbols.AsanUbsan.s__ZN6__asanL7tsd_keyE.
Definition GOT_PGSZ : Z := 0xd1698.
Notation uchain := (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AGen.T_uchain.uchain bsegs).
Notation uc_stop := (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AGen.T_uchain.uc_stop bsegs).
Notation uc_lowpc := (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AGen.T_uchain.uc_lowpc bsegs).
Notation uc_step := (OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AGen.T_uchain.uc_step bsegs).
Lemma uchain_frame : forall m m' top pc prev frame k tr,
  uchain m top pc prev frame k tr ->
  (forall a, frame - 16 <= a < top -> m' (wa a) = m (wa a)) ->
  uchain m' top pc prev frame k tr.
Proof.
  intros m m' top pc prev frame k tr H. induction H as [prev frame k Hn | prev frame k fp ra H1 H2 H3 H4 B1 B2 Hra |
    prev frame k fp ra tr H1 H2 H3 H4 B1 B2 Hra Hfp HC IH]; intros HM.
  - apply uc_stop. exact Hn.
  - eapply uc_lowpc; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd.
      rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd.
      rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
  - eapply uc_step; eauto.
    + destruct B1 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd.
      rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct B2 as (X & Y & B). split; [exact X|]. split; [exact Y|]. intros i Hi. rewrite <- (B i Hi). unfold mrd.
      rewrite HM; [reflexivity|]. rewrite length_le8 in Hi. lia.
    + destruct (Z_lt_le_dec frame fp) as [LT|GE].
      * apply IH. intros a Ha. apply HM. lia.
      *
        inversion HC; subst; [apply uc_stop; assumption | exfalso; lia | exfalso; lia].
Qed.
End ABase.

Module AProto.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Export
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import NodesAAndSysStepF.SysStepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import AProtoAnd2More.AProto.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma fstepS_mmap_grant : forall addr len flags rsp R R',
  fstepS (NMmap addr len (PROT_READ + PROT_WRITE) flags) rsp R R' ->
  Z.land flags MAP_NORESERVE = 0 ->
  bv_unsigned (eff_ret rsp) mod page_size = 0 ->
  rng R' (bv_unsigned (eff_ret rsp)) (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))
  /\ rng R' (shad (bv_unsigned (eff_ret rsp))) (shlen (page_round_up_Z (bv_unsigned (Z_to_bv 64 len)))).
Proof using . ltac2:(PinC.pin_clear []).
  intros addr len flags rsp R R' [HF [HS _]] NR Hal. split.
  - eapply fstepA_mmap_grant; eauto.
  - apply HS; [exact NR | reflexivity | exact Hal].
Qed.
End CANSEC1.
Notation implS segs RNG t Q ms := (@implF node segs (at_nodeA segs) fstepS _ RNG t Q ms).
Tactic Notation "fstepS_intro" ident(rsp) ident(RNG') ident(a) ident(HF) ident(Hdec) :=
  intros rsp RNG' a HF Hdec; fstepS_transport HF.
Section CANSEC2.
Context {rc : runConstT}.
Lemma implS_ret : forall RNG {R} (r : R) (Q : R -> footprint -> machine_state -> Prop) ms,
  evtF bsegs RNG (Q r RNG) ms -> implS bsegs RNG (aembed ATOP (SRet r)) (epostF Q) ms.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros RNG R r Q ms H. rewrite aembed_ret. apply implF_ret_ok. exact H.
  Qed.
End CANSEC2.
End AProto.

Module ADepot.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr.
Import Bytes_data.Bytes.
Import StepFAndExecF.ExecF StepFAndExecF.StepF.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
Import C8_Iface.ABase.
Import BothRuntimeState.ADepot_iface.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import BothRuntimeState_general.ADepot BothRuntimeState.ADepot.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import C8_Iface_general.ADepot.
Section CANSEC1.
Context {rc : runConstT}.
Definition SSTF : Z := Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE.
Definition SSPTR : Z := 0x1abd98.
Definition SSST : Z := 0x1abda0.
Definition TAB : Z := Symbols.AsanUbsan.s__ZN11__sanitizerL8theDepotE.
Definition NUNIQ : Z := 0x5bbd98.
Definition MAP1 : Z := 0x5bbda8.
Definition hashU (u : list Z) : Z := mz_fin (mz_adds (mz_init (Z.of_nat (length u))) u).
End CANSEC1.
Arguments hashU : simpl never.
Section CANSEC2.
Context {rc : runConstT}.
Lemma mz_init_range : forall sz, 0 <= mz_init sz < 2^64.
Proof using . ltac2:(PinC.pin_clear []).
  intros. unfold mz_init. apply lxor_range64; [| lia].
  change 18446744073709551616 with (2^64). apply Z.mod_pos_bound. lia.
Qed.
Lemma hashU_range : forall u, 0 <= hashU u < 2^64.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold hashU. apply mz_fin_range. Qed.
Fixpoint BUD (U : list (list Z)) (hs : Z -> Z) (n : nat) : Z :=
  match U with [] => 0 | u :: U' => (if has_hash hs n (hashU u) then 0 else ucost u) + BUD U' hs n end.
Fixpoint CNT (U : list (list Z)) (hs : Z -> Z) (n : nat) : Z :=
  match U with [] => 0 | u :: U' => (if has_hash hs n (hashU u) then 0 else 1) + CNT U' hs n end.
Lemma BUD_nonneg : forall U hs n, 0 <= BUD U hs n.
Proof using . ltac2:(PinC.pin_clear []). induction U as [|u0 U IHU]; intros; cbn [BUD]; [lia|]. unfold ucost. destruct
  (has_hash hs n (hashU u0)); specialize (IHU hs n); lia. Qed.
Lemma CNT_nonneg : forall U hs n, 0 <= CNT U hs n.
Proof using . ltac2:(PinC.pin_clear []). induction U as [|u0 U IHU]; intros; cbn [CNT]; [lia|]. destruct (has_hash hs n
  (hashU u0)); specialize (IHU hs n); lia. Qed.
Lemma BUD_In : forall U hs n u, In u U -> has_hash hs n (hashU u) = false -> ucost u <= BUD U hs n.
Proof using . ltac2:(PinC.pin_clear []).
  induction U as [|u0 U IH]; intros hs n u Hin Hh; [destruct Hin|]. cbn [BUD CNT]. destruct Hin as [-> | Hin].
  - rewrite Hh. pose proof (BUD_nonneg U hs n). lia.
  - pose proof (IH hs n u Hin Hh). destruct (has_hash hs n (hashU u0)); unfold ucost in *; lia.
Qed.
Lemma CNT_In : forall U hs n u, In u U -> has_hash hs n (hashU u) = false -> 1 <= CNT U hs n.
Proof using . ltac2:(PinC.pin_clear []).
  induction U as [|u0 U IH]; intros hs n u Hin Hh; [destruct Hin|]. cbn [BUD CNT]. destruct Hin as [-> | Hin].
  - rewrite Hh. pose proof (CNT_nonneg U hs n). lia.
  - pose proof (IH hs n u Hin Hh). destruct (has_hash hs n (hashU u0)); lia.
Qed.
Lemma BUD_insert : forall U hs hs' n h, (forall i, 1 <= i <= Z.of_nat n -> hs' i = hs i) -> hs' (Z.of_nat (S n)) = h ->
  forall u, In u U -> hashU u = h -> has_hash hs n h = false ->
  BUD U hs' (S n) + ucost u <= BUD U hs n.
Proof using . ltac2:(PinC.pin_clear []).
  intros U hs hs' n h E Eh. induction U as [|u0 U IH]; intros u Hin Hu Hh; [destruct Hin|]. cbn [BUD CNT].
  rewrite (has_hash_S hs hs' n h) by assumption.
  destruct Hin as [-> | Hin].
  - rewrite Hu, Z.eqb_refl, Hh. cbn [orb].
    assert (M : BUD U hs' (S n) <= BUD U hs n).
    { clear IH. induction U as [|u1 U IH1]; cbn [BUD]; [lia|]. rewrite (has_hash_S hs hs' n h) by assumption.
      destruct (h =? hashU u1); destruct (has_hash hs n (hashU u1)); cbn [orb]; unfold ucost in *; lia. }
    lia.
  - pose proof (IH u Hin Hu Hh). destruct (h =? hashU u0); destruct (has_hash hs n (hashU u0)); cbn [orb]; unfold ucost
    in *; lia.
Qed.
Lemma CNT_insert : forall U hs hs' n h, (forall i, 1 <= i <= Z.of_nat n -> hs' i = hs i) -> hs' (Z.of_nat (S n)) = h ->
  forall u, In u U -> hashU u = h -> has_hash hs n h = false ->
  CNT U hs' (S n) + 1 <= CNT U hs n.
Proof using . ltac2:(PinC.pin_clear []).
  intros U hs hs' n h E Eh. induction U as [|u0 U IH]; intros u Hin Hu Hh; [destruct Hin|]. cbn [BUD CNT].
  rewrite (has_hash_S hs hs' n h) by assumption.
  destruct Hin as [-> | Hin].
  - rewrite Hu, Z.eqb_refl, Hh. cbn [orb].
    assert (M : CNT U hs' (S n) <= CNT U hs n).
    { clear IH. induction U as [|u1 U IH1]; cbn [CNT]; [lia|]. rewrite (has_hash_S hs hs' n h) by assumption.
      destruct (h =? hashU u1); destruct (has_hash hs n (hashU u1)); cbn [orb]; lia. }
    lia.
  - pose proof (IH u Hin Hu Hh). destruct (h =? hashU u0); destruct (has_hash hs n (hashU u0)); cbn [orb]; lia.
Qed.
Definition dwf (U : list (list Z)) (D : dstate) : Prop :=
  1 <= dN D
  /\ lk_ok (dlk D) (dN D)
  /\ (forall b, 0 <= b < 1048576 -> 0 <= dhd D b <= dN D /\ (dhd D b <> 0 -> bkt (dhs D (dhd D b)) = b))
  /\ (forall i, 1 <= i <= dN D -> 0 <= dhs D i < 2^64 /\ 0 <= dsid D i < 2^32 /\ (dlk D i <> 0 -> bkt (dhs D (dlk D i))
    = bkt (dhs D i)))
  /\ (forall i, 1 <= i <= dN D -> In i (chain (dlk D) (dhd D (bkt (dhs D i)))))
  /\ 0 <= dtf D /\ dtf D + BUD U (dhs D) (Z.to_nat (dN D)) < 1048576
  /\ dN D + CNT U (dhs D) (Z.to_nat (dN D)) < 65536.
Lemma absent_has_hash : forall U D h, dwf U D -> 0 <= h ->
  Forall (fun j => dhs D j <> h) (chain (dlk D) (dhd D (bkt h))) -> has_hash (dhs D) (Z.to_nat (dN D)) h = false.
Proof using . ltac2:(PinC.pin_clear []).
  intros U D h WF Hh FA. destruct (has_hash (dhs D) (Z.to_nat (dN D)) h) eqn:E; [|reflexivity]. exfalso.
  apply has_hash_spec in E. destruct E as (i & Hi & Ei).
  pose proof WF as (N1 & LK & HD & ND & CMP & _).
  pose proof (CMP i ltac:(lia)) as IN. rewrite Ei in IN.
  apply (proj1 (Forall_forall _ _) FA) in IN. exact (IN Ei).
Qed.
Lemma dwf_absent_budget : forall U D u h,
  dwf U D -> In u U -> hashU u = h ->
  Forall (fun j => dhs D j <> h) (chain (dlk D) (dhd D (bkt h))) ->
  dtf D + Z.of_nat (length u) + 1 < 1048576 /\ dN D + 1 < 65536.
Proof using . ltac2:(PinC.pin_clear []).
  intros U D u h WF IN HU FA. pose proof (hashU_range u) as HR. rewrite HU in HR.
  pose proof (absent_has_hash U D h WF ltac:(lia) FA) as AB. rewrite <- HU in AB.
  pose proof (BUD_In U (dhs D) (Z.to_nat (dN D)) u IN AB) as B1.
  pose proof (CNT_In U (dhs D) (Z.to_nat (dN D)) u IN AB) as C1.
  pose proof WF as (N1 & LK & HD & ND & CMP & TF0 & TFB & NB). unfold ucost in B1. lia.
Qed.
Lemma dwf_insert : forall U D u h v sid,
  dwf U D -> In u U -> hashU u = h ->
  v = dhd D (bkt h) ->
  Forall (fun j => dhs D j <> h) (chain (dlk D) v) ->
  0 <= sid < 2^32 ->
  dwf U (dins D (bkt h) h v sid (Z.of_nat (length u))).
Proof using . ltac2:(PinC.pin_clear []).
  intros U D u h v sid WF IN HU Hv FA SID.
  pose proof (hashU_range u) as HR. rewrite HU in HR.
  assert (HB : 0 <= bkt h < 1048576) by (unfold bkt; apply Z.mod_pos_bound; lia).
  pose proof WF as (N1 & LK & HD & ND & CMP & TF0 & TFB & NB).
  destruct (HD (bkt h) HB) as [VR VB]. rewrite <- Hv in VR, VB.
  subst v. pose proof (absent_has_hash U D h WF ltac:(lia) FA) as AB.
  pose proof (dwf_absent_budget U D u h WF IN HU FA) as [BB CB0].
  set (N := dN D) in *. set (D' := dins D (bkt h) h (dhd D (bkt h)) sid (Z.of_nat (length u))).
  assert (EN : dN D' = N + 1) by reflexivity.
  assert (EHS : forall i, 1 <= i <= N -> dhs D' i = dhs D i).
  { intros i Hi. cbn. fold N. destruct (Z.eqb_spec i (N + 1)); [lia| reflexivity]. }
  assert (ELK : forall i, 1 <= i <= N -> dlk D' i = dlk D i).
  { intros i Hi. cbn. fold N. destruct (Z.eqb_spec i (N + 1)); [lia| reflexivity]. }
  assert (ESID : forall i, 1 <= i <= N -> dsid D' i = dsid D i).
  { intros i Hi. cbn. fold N. destruct (Z.eqb_spec i (N + 1)); [lia| reflexivity]. }
  assert (EHS1 : dhs D' (N + 1) = h) by (cbn; fold N; rewrite Z.eqb_refl; reflexivity).
  assert (ELK1 : dlk D' (N + 1) = dhd D (bkt h)) by (cbn; fold N; rewrite Z.eqb_refl; reflexivity).
  assert (ESID1 : dsid D' (N + 1) = sid) by (cbn; fold N; rewrite Z.eqb_refl; reflexivity).
  assert (EHD : forall b, dhd D' b = if b =? bkt h then N + 1 else dhd D b) by (intros; reflexivity).
  assert (LK' : lk_ok (dlk D') (N + 1)).
  { intros i Hi. destruct (Z.eq_dec i (N + 1)) as [->|].
    - rewrite ELK1. lia.
    - rewrite ELK by lia. pose proof (LK i ltac:(lia)). lia. }
  assert (CHX : forall s, 0 <= s <= N -> chain (dlk D') s = chain (dlk D) s).
  { intros s Hs. apply (chain_ext (dlk D) (dlk D') N s LK); [| exact Hs]. intros i Hi. apply ELK. exact Hi. }
  unfold dwf. rewrite EN. split; [lia|]. split; [exact LK'|].
  split.
  { intros b Hb. rewrite EHD. destruct (Z.eqb_spec b (bkt h)) as [->|NE].
    - split; [lia|]. intros _. rewrite EHS1. reflexivity.
    - destruct (HD b Hb) as [R1 R2]. split; [lia|]. intros NZ. rewrite EHS by lia. apply R2. exact NZ. }
  split.
  { intros i Hi. destruct (Z.eq_dec i (N + 1)) as [->|NE].
    - rewrite EHS1, ESID1, ELK1. split; [lia|]. split; [lia|]. intros NZ. rewrite EHS by lia. rewrite (VB NZ).
      reflexivity.
    - rewrite EHS, ESID, ELK by lia. destruct (ND i ltac:(lia)) as (A1 & A2 & A3). split; [exact A1|]. split; [exact
      A2|].
      intros NZ. pose proof (LK i ltac:(lia)). rewrite EHS by lia. apply A3. exact NZ. }
  split.
  { intros i Hi. rewrite EHD. destruct (Z.eq_dec i (N + 1)) as [->|NE].
    - rewrite EHS1, Z.eqb_refl. rewrite (chain_cons (dlk D') (N + 1) (N + 1) LK') by lia. left. reflexivity.
    - rewrite EHS by lia. destruct (Z.eqb_spec (bkt (dhs D i)) (bkt h)) as [E|NE2].
      + rewrite (chain_cons (dlk D') (N + 1) (N + 1) LK') by lia. right. rewrite ELK1. rewrite CHX by lia.
        rewrite <- E. apply CMP. lia.
      + rewrite CHX by (destruct (HD (bkt (dhs D i)) ltac:(unfold bkt; apply Z.mod_pos_bound; lia)); lia). apply CMP.
        lia. }
  assert (EXT : forall i, 1 <= i <= Z.of_nat (Z.to_nat N) -> dhs D' i = dhs D i) by (intros; apply EHS; lia).
  assert (EH1 : dhs D' (Z.of_nat (S (Z.to_nat N))) = h) by (replace (Z.of_nat (S (Z.to_nat N))) with (N + 1) by lia;
    exact EHS1).
  pose proof (BUD_insert U (dhs D) (dhs D') (Z.to_nat N) h EXT EH1 u IN HU AB) as BI.
  pose proof (CNT_insert U (dhs D) (dhs D') (Z.to_nat N) h EXT EH1 u IN HU AB) as CI.
  replace (Z.to_nat (N + 1)) with (S (Z.to_nat N)) by lia.
  change (dtf D') with (dtf D + Z.of_nat (length u) + 1). unfold ucost in BI. lia.
Qed.
Lemma bytes_at_agree : forall m m' a bs,
  bytes_at bsegs m a bs -> (forall x, a <= x < a + Z.of_nat (length bs) -> m' (wa x) = m (wa x)) -> bytes_at bsegs m' a
    bs.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' a bs (H0 & H1 & H) E. split; [lia|]. split; [lia|]. intros i Hi.
  unfold mrd in *. rewrite E by lia. apply H. exact Hi.
Qed.
Lemma rw_cells_agree : forall m m' A cs,
  rw_cells bsegs m A cs -> (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) -> wmono bsegs m m'
    ->
  rw_cells bsegs m' A cs.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' A cs [[WF B] (W0 & W1 & W)] E WM. pose proof (cells_bytes_length cs WF) as L.
  split; [split; [exact WF|]|].
  - eapply bytes_at_agree; [exact B|]. rewrite L. exact E.
  - split; [lia|]. split; [lia|]. intros i Hi. apply WM. apply W. exact Hi.
Qed.
Lemma stk_agree : forall m m' lo hi,
  stk bsegs m lo hi -> (forall x, lo <= x < hi -> m' (wa x) = m (wa x)) -> wmono bsegs m m' -> stk bsegs m' lo hi.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' lo hi (H0 & H1 & H) E WM. split; [lia|]. split; [lia|]. intros a Ha.
  destruct (H a Ha) as [Hw (b & Hb)]. split; [apply WM; exact Hw|].
  exists b. unfold mrd in *. rewrite E by lia. exact Hb.
Qed.
Definition dcells (L : alayout) (D : dstate) (m : amem) : Prop :=
  rw_cells bsegs m SSTF [C8 (Z_to_bv 64 (dtf D))]
  /\ rw_cells bsegs m SSPTR [C8 (Z_to_bv 64 (al_store L))]
  /\ rw_cells bsegs m SSST [C4 (Z_to_bv 64 (dtf D))]
  /\ rw_cells bsegs m NUNIQ [C4 (Z_to_bv 64 (dN D))]
  /\ rw_cells bsegs m MAP1 [C8 (Z_to_bv 64 (al_nodes L))]
  /\ (forall b, 0 <= b < 1048576 -> rw_cells bsegs m (TAB + 4 * b) [C4 (Z_to_bv 64 (dhd D b))])
  /\ (forall i, 1 <= i <= dN D ->
        rw_cells bsegs m (al_nodes L + 16 * i) [C8 (Z_to_bv 64 (dhs D i)); C4 (Z_to_bv 64 (dlk D i)); C4 (Z_to_bv 64
          (dsid D i))])
  /\ stk bsegs m (al_nodes L + 16 * (dN D + 1)) (al_nodes L + 1048576)
  /\ stk bsegs m (al_store L) (al_store L + 8388608).
Definition dlayout (L : alayout) : Prop :=
  al_nodes L mod 4096 = 0 /\ al_store L mod 4096 = 0
  /\ AIMG_HI <= al_nodes L /\ al_nodes L + 1048576 <= ATOP /\ AIMG_HI <= al_store L /\ al_store L + 8388608 <= ATOP
  /\ (al_nodes L + 1048576 <= al_store L \/ al_store L + 8388608 <= al_nodes L).
Definition ADEPOTi (L : alayout) (m : amem) : Prop :=
  exists D, dwf (al_U L) D /\ dcells L D m /\ dlayout L.
Lemma adepot_frame : depot_frame_stmt ADEPOTi.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  unfold depot_frame_stmt. intros L m m' W (D & WF & DC & LY) MU WM FA.
  exists D. split; [exact WF|]. split; [| exact LY].
  pose proof LY as (_ & _ & LN0 & LN1 & LS0 & LS1 & _). unfold AIMG_HI in *.
  pose proof WF as (N1 & LK & HD & ND & CMP & TF0 & TFB & NB).
  pose proof (CNT_nonneg (al_U L) (dhs D) (Z.to_nat (dN D))) as CN.
  assert (OUT : forall x, (Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE <= x < Symbols.AsanUbsan.Sec.s_bss_p5255d0
    \/ al_nodes L <= x < al_nodes L + 1048576 \/ al_store L <= x < al_store L + 8388608) ->
                         m' (wa x) = m (wa x)).
  { intros x Hx. apply (munch_point W m m' x MU); [lia|].
    clear - FA Hx. induction FA as [| [lo hi] W Hiv FA IH]; cbn; [exact I|]. split; [| exact IH].
    intros Hin. destruct (Hiv x Hin) as (A & B & C). cbn in *. lia. }
  destruct DC as (C1 & C2 & C3 & C4 & C5 & CT & CN' & SK1 & SK2).
  unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in *.
  split; [eapply rw_cells_agree; [exact C1| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx;
    cbn in Hx; lia| exact WM]|].
  split; [eapply rw_cells_agree; [exact C2| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx;
    cbn in Hx; lia| exact WM]|].
  split; [eapply rw_cells_agree; [exact C3| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx;
    cbn in Hx; lia| exact WM]|].
  split; [eapply rw_cells_agree; [exact C4| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx;
    cbn in Hx; lia| exact WM]|].
  split; [eapply rw_cells_agree; [exact C5| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST, NUNIQ, MAP1, TAB in Hx;
    cbn in Hx; lia| exact WM]|].
  split. { intros b Hb. eapply rw_cells_agree; [exact (CT b Hb)| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST,
    NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia| exact WM]. }
  split. { intros i Hi. eapply rw_cells_agree; [exact (CN' i Hi)| intros x Hx; apply OUT; unfold SSTF, SSPTR, SSST,
    NUNIQ, MAP1, TAB in Hx; cbn in Hx; lia| exact WM]. }
  split. { eapply stk_agree; [exact SK1| intros x Hx; apply OUT; lia| exact WM]. }
  eapply stk_agree; [exact SK2| intros x Hx; apply OUT; lia| exact WM].
Qed.
End CANSEC2.
End ADepot.

Module ADepot_tabscan.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
Import HexScanFastAnd2More.HexScanFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
Import C8_Iface.ABase.
Import BothRuntimeState.ADepot_iface BothRuntimeState.ADepot.
Import C8_Iface.ADepot.
Import STRW_memsetAndRunDraw.RunDraw.

Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_Iface_general.ADepot_tabscan.
Lemma zscanN_fastE : forall s fuel base n, zscanN s fuel base n = HexScanFastAnd2More.HexScanFast.gscanN
  (HexScanFastAnd2More.HexScanFast.byte_zero s) fuel base
  n.
Proof. intros s fuel. induction fuel as [|f IH]; intros base n; cbn [zscanN HexScanFastAnd2More.HexScanFast.gscanN];
  [reflexivity|]. rewrite
  !IH. reflexivity. Qed.
Notation S3 := Tgt_zlib_uncompress3_fuzzer_both_seg_bytes_003 (only parsing).
Section CANSEC2.
Context {rc : runConstT}.
Lemma tab_scan : zscanN Tgt_zlib_uncompress3_fuzzer_both_seg_bytes_003 64 0xe8d98 4194304 = true.
Proof using . ltac2:(PinC.pin_clear []). rewrite zscanN_fastE. apply HexScanFastAnd2More.HexScanFast.zscanN_of_I;
  [vm_cast_no_check (eq_refl
  true) | vm_compute; reflexivity]. Qed.
Lemma seg3_chunk_bytes : Z.to_N (Uint63.to_Z (PrimString.length Tgt_zlib_uncompress3_fuzzer_both_seg_bytes_003) / 2) =
  0x5ac000%N.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma tab_byte_at : forall off : N, (0xe8d98 <= off < 0xe8d98 + 4194304)%N ->
  segment_byte_at (seg_bytes Tgt_zlib_uncompress3_fuzzer_both_segment_003) off = Some (Z_to_bv 8 0).
Proof using . ltac2:(PinC.pin_clear []).
  intros off Hoff. cbn [seg_bytes Tgt_zlib_uncompress3_fuzzer_both_segment_003 segment_byte_at].
  rewrite seg3_chunk_bytes.
  replace (off <? 0x5ac000)%N with true by (symmetry; apply N.ltb_lt; lia).
  replace off with (0xe8d98 + (off - 0xe8d98))%N by lia.
  apply (zscanN_sound _ 64 _ 4194304 tab_scan). lia.
Qed.
End CANSEC2.
End ADepot_tabscan.

Module AQConst.
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABase.
Import C8_Iface.ABase.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= BothRuntimeState_general.ALayout.lia_of_ALayout.
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition AQUAR_Q : Z := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p2d8.
Definition AQ_MAX : Z := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p318.
Definition AQ_MUTEX : Z := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p370.
Definition AQ_GCACHE : Z := Symbols.AsanUbsan.s__ZN6__asanL8instanceE_p378.
Definition AIA_BASE : Z := Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE.
Definition AIA_MAP1 : Z := 0xdb0c8.
Definition AIA_FLAG : Z := Symbols.AsanUbsan.s__ZN11__sanitizerL30internal_allocator_initializedE.
Definition AFHOOK : Z := Symbols.AsanUbsan.s__ZN11__sanitizerL7MFHooksE_p8.
End CANSEC1.
Import C8_Iface_general.AQConst.
Arguments qsz : simpl never.
End AQConst.

Module ARep.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr ITree
  Nodes
  Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
Import C8_Iface.ABase.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Import BothRuntimeState.ARep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
End ARep.

Module AHeapP.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr ITree
  Nodes
  Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA.
Import StepFAndExecF.ExecF ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl
  AsanEmbed.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
Import C8_Iface_general.ABase C8_Iface.ABase.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep.
Import C8_Iface.ARep.
Import BothRuntimeState_general.ALayout BothRuntimeState.ALayout.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP BothRuntimeState.AHeapP.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_Iface_general.AHeapP.
Section CANSEC1.
Context {rc : runConstT}.
Definition arng (L : alayout) (RNG : footprint) (st : astate) : Prop :=
     rng RNG 0x10000 0x66f000
  /\ rng RNG (al_t L) 4096 /\ rng RNG (al_ctx L) 65536
  /\ rng RNG (al_nodes L) 1048576 /\ rng RNG (al_store L) 8388608
  /\ rng RNG (al_space_beg L + K_SPACE_SIZE) K_SPACE_EXTRA
  /\ rng RNG (al_fake L) 11571200 /\ rng RNG (shad (al_fake L)) (shlen 11571200) /\ rng RNG (al_dtls L) 4096
  /\ (forall c, 1 <= c < K_NUM_CLASSES ->
        let r := get_cls st c in
           rng RNG (aregion L c) (c_mapped_user r)
        /\ rng RNG (shad (aregion L c)) (shlen (c_mapped_user r))
        /\ rng RNG (afreearr L c) (c_mapped_free_array r)
        /\ rng RNG (shad (afreearr L c)) (shlen (c_mapped_free_array r)))
  /\ rng RNG (al_ptr_array L) (8 * a_nres st)
  /\ RSEC (sec_chunks_of st) RNG
  /\ (forall c, 1 <= c < K_NUM_CLASSES -> rng RNG (shad (aregion L c) - 4096) (shlen UWIN + 4096)).
Lemma arng_mono : forall L RNG RNG' st, fp_le RNG RNG' -> arng L RNG st -> arng L RNG' st.
Proof using . ltac2:(PinC.pin_clear []).
  intros L RNG RNG' st LE (A1 & A2 & A3 & A4 & A5 & A6 & A6a & A6b & A6c & A7 & A8 & A9 & A10).
  assert (M : forall lo n, rng RNG lo n -> rng RNG' lo n).
  { intros lo n (R1 & R2 & R3). split; [exact R1|]. split; [exact R2|]. intros b j Hb Hj. apply LE. apply R3;
    assumption. }
  split; [apply M; exact A1|]. split; [apply M; exact A2|]. split; [apply M; exact A3|]. split; [apply M; exact A4|].
  split; [apply M; exact A5|]. split; [apply M; exact A6|]. split; [apply M; exact A6a|]. split; [apply M; exact A6b|].
    split; [apply M; exact A6c|].
  split. { intros c Hc. destruct (A7 c Hc) as (B1 & B2 & B3 & B4). split; [apply M; exact B1|]. split; [apply M; exact
    B2|]. split; [apply M; exact B3| apply M; exact B4]. }
  split; [apply M; exact A8|]. split; [eapply RSEC_mono; [exact LE| exact A9]| intros c Hc; apply M; exact (A10 c Hc)].
Qed.
Lemma arng_st : forall L RNG st st',
  (forall c, 1 <= c < K_NUM_CLASSES -> get_cls st' c = get_cls st c) -> a_nres st' = a_nres st ->
  Permutation (sec_chunks_of st') (sec_chunks_of st) ->
  arng L RNG st -> arng L RNG st'.
Proof using . ltac2:(PinC.pin_clear []).
  intros L RNG st st' EC EN P (A1 & A2 & A3 & A4 & A5 & A6 & A6a & A6b & A6c & A7 & A8 & A9 & A10).
  repeat (split; [assumption|]). split.
  { intros c Hc. rewrite (EC c Hc). exact (A7 c Hc). }
  rewrite EN. split; [exact A8|]. split; [eapply RSEC_perm; [apply Permutation_sym; exact P| exact A9]| exact A10].
Qed.
Definition ablocks (L : alayout) (st : astate) (X : aconc) (LB : list ablock) : Prop :=
     (forall p A n, In (HB p A n) LB ->
           (exists b, In b (x_busy X) /\ xb_st b = BLive p /\ xb_user L b = A /\ xb_n b = n)
        \/ (exists mb ms, (a_live st) !! p = Some (CSec mb ms n) /\ A = mb + SEC_UOFF /\ sec_wf1 L (CSec mb ms n)))
  /\ (forall cls A n, In (mkABlock (ABFake cls) A n) LB -> al_fake L <= A /\ 0 <= n /\ A + n <= al_fake L + 11571200)
  /\ List.NoDup (hb_ids LB)
  /\ List.NoDup LB.
Lemma ablocks_mono : forall L st st' X X' LB,
  ablocks L st X LB ->
  (forall b p, In b (x_busy X) -> xb_st b = BLive p -> In b (x_busy X')) ->
  (forall p mb ms n, (a_live st) !! p = Some (CSec mb ms n) -> (a_live st') !! p = Some (CSec mb ms n)) ->
  ablocks L st' X' LB.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L st st' X X' LB (B1 & B2 & B3 & B4) HX HL. split; [| split; [exact B2| split; [exact B3| exact B4]]].
  intros p A n Hin. destruct (B1 p A n Hin) as [(b & Hb & Sb & Ub & Nb)|(mb & ms & Lp & EA & G)].
  - left. exists b. split; [exact (HX b p Hb Sb)|]. split; [exact Sb|]. split; [exact Ub| exact Nb].
  - right. exists mb, ms. split; [exact (HL _ _ _ _ Lp)| split; [exact EA| exact G]].
Qed.
Lemma ablocks_same : forall L st st' X X' LB,
  ablocks L st X LB -> x_busy X' = x_busy X -> a_live st' = a_live st -> ablocks L st' X' LB.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros L st st' X X' LB B EX EL. eapply ablocks_mono; [exact B| intros b p
  Hb _; rewrite EX; exact Hb| intros; rewrite EL; assumption]. Qed.
Definition AHEAP_P (H : aholes) (L : alayout) (RNG : footprint) (st : astate) (LB : list ablock) (m : amem) : Prop :=
  alayout_ok L /\ arng L RNG st /\ (exists X, AREP H L st X m /\ ablocks L st X LB) /\ ah_fake H L LB m.
End CANSEC1.
End AHeapP.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.

Module ARepQ.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr ITree
  Nodes
  Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import StepFAndExecF.ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
Import C8_Iface.ABase.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep.
Import C8_Iface.ARep.
Export C8_Iface.AQConst.
Import STRW_memsetAndRunDraw.RunDraw.
Import BothRuntimeState_general.ARepQ BothRuntimeState.ARepQ.
Import C8_Iface_general.AQConst C8_Iface.AQConst.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import C8_Iface_general.ARepQ.
Section CANSEC1.
Context {rc : runConstT}.
Definition abatch_cells (L : alayout) (m : amem) (b : abatch) (q : qbatchc) (nx : Z) : Prop :=
  let B := abatch_addr L (qb_slot q) in
     rw_cells bsegs m B [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (b_size b)); C8 (Z_to_bv 64 (b_count b))]
  /\ u64arr bsegs m (B + 24) (map (Z_to_bv 64) (qhdrs L (b_chunks b) (qb_ks q)))
  /\ junk_at m (B + 24 + 8 * b_count b) (Q_BATCH_BYTES - 24 - 8 * b_count b)
  /\ b_count b = Z.of_nat (length (b_chunks b)) /\ length (qb_ks q) = length (b_chunks b)
  /\ 0 <= b_count b <= Q_BATCH.
Fixpoint abatches_to (L : alayout) (m : amem) (bs : list abatch) (qs : list qbatchc) (nxt : Z) : Prop :=
  match bs, qs with
  | [], [] => True
  | b :: bs', q :: qs' => abatch_cells L m b q (hd nxt (qaddrs L qs')) /\ abatches_to L m bs' qs' nxt
  | _, _ => False
  end.
Definition abatches (L : alayout) (m : amem) (bs : list abatch) (qs : list qbatchc) : Prop := abatches_to L m bs qs 0.
Definition aqcache (L : alayout) (m : amem) (C : Z) (bs : list abatch) (qs : list qbatchc) (bytes : Z) : Prop :=
     rw_cells bsegs m C [C8 (Z_to_bv 64 (Z.of_nat (length bs))); C8 (Z_to_bv 64 (qfirst L qs));
                        C8 (Z_to_bv 64 (qlast L qs)); C8 (Z_to_bv 64 bytes)]
  /\ abatches L m bs qs.
Definition aquar_glob_const (m : amem) : Prop :=
     rw_cells bsegs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)]
  /\ rw_cells bsegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].
Definition aintal (ia : bool) (m : amem) : Prop :=
     rw_cells bsegs m AIA_FLAG [C1 (Z_to_bv 8 (if ia then 1 else 0)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8
       0)]
  /\ stk bsegs m AIA_BASE (AIA_BASE + AIA_SIZE)
  /\ (ia = true -> forall j, 0 <= j < AIA_MAP1_LEN / 8 -> bytes_at bsegs m (AIA_MAP1 + 8 * j) (le8 (Z_to_bv 64 0))).
Definition AQUAR_at (L : alayout) (st : astate) (X : aconc) (Q : qconc) (m : amem) : Prop :=
     aquar_glob_const m
  /\ aqcache L m (aq_tcache L) (a_qloc st) (q_loc Q) (a_qloc_bytes st)
  /\ aqcache L m AQ_GCACHE (a_qglob st) (q_glob Q) (a_qglob_bytes st)
  /\ aintal (q_ia Q) m
  /\ qcoupled L st X Q
  /\ qnum st.
Definition AQUAR (L : alayout) (st : astate) (X : aconc) (m : amem) : Prop :=
  exists Q, AQUAR_at L st X Q m.
End CANSEC1.
End ARepQ.

Module FsKit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABytes.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Import C8_Iface_general.FsKit.
Ltac solve_load_g :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] =>
    let E := addr_expr a in
    match goal with
    | H : rw_cells segs m ?A ?cs0 |- _ =>
        let k := addr_diff_g E A in
        let kn := eval vm_compute in (Z.to_nat k) in
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          rewrite (rw_cells_read_at segs m A cs kn c0 n a H) by (first [cells_cbv; reflexivity | reflexivity |
            addr_eq_tac])
        end
    | H : ro_cells segs m ?A ?cs0 |- _ =>
        let k := addr_diff_g E A in
        let kn := eval vm_compute in (Z.to_nat k) in
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with ro_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          rewrite (ro_cells_read_at segs m A cs kn c0 n a H) by (first [cells_cbv; reflexivity | reflexivity |
            addr_eq_tac])
        end
    | HR : ov_read_bytes segs m ?a' n = Some ?bs |- _ =>
        cbv delta [wa] in HR;
        first [ rewrite HR
              | replace (ov_read_bytes segs m a n) with (Some bs)
                  by (rewrite <- HR; f_equal; word_eq_tac) ]
    end
  end;
  load_post.
Ltac solve_store_g :=
  match goal with
  | |- context [store_ok ?segs ?m ?a ?n] =>
    rewrite ?store_bytes_8', ?store_bytes_4', ?store_bytes_2', ?store_bytes_1';
    let E := addr_expr a in
    match goal with
    | H : rw_cells segs m ?A ?cs0 |- _ =>
        let k := addr_diff_g E A in
        let kn := eval vm_compute in (Z.to_nat k) in
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          rewrite (rw_cells_store_ok_at segs m A cs kn c0 n a H) by (first [cells_cbv; reflexivity | reflexivity |
            addr_eq_tac]);
          cbv beta iota;
          match goal with
          | |- context [write_to_mem m a ?bs] =>
              replace (write_to_mem m a bs) with (write_to_mem m (wa (A + Z.of_nat kn)) bs) by (f_equal; addr_eq_tac)
          end
        end
    | HS : store_ok segs m ?a' n = true |- _ =>
        cbv delta [wa] in HS;
        first [ rewrite HS
              | replace (store_ok segs m a n) with true
                  by (rewrite <- HS; f_equal; word_eq_tac);
                try replace (write_to_mem m a) with (write_to_mem m a')
                  by (f_equal; word_eq_tac) ];
        cbv beta iota
    end
  end.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition dc_at (m : word -> option byte) (A n : Z) : Prop :=
  exists bs, rw_cells bsegs m A [CB (Z.to_nat n) bs].
Lemma dc_at_any2 : forall m m' A n,
  dc_at m A n -> wmono bsegs m m' -> (0 <= A /\ A + n <= 0x10000 \/ 0x67f000 <= A) -> dc_at m' A n.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' A n [bs [[[WF _] [B0 [B1 BR]]] [W0 [W1 WR]]]] WM HA. cbn [cells_size csize cells_bytes cbytes app Nat.add]
    in *.
  rewrite app_nil_r in B1, BR. cbn in WF. rewrite Nat.add_0_r in W1, WR.
  assert (RD : forall i, 0 <= i < Z.of_nat (length bs) -> exists b, m' (wa (A + i)) = Some b).
  { intros i Hi. specialize (WR i ltac:(lia)). apply WM in WR.
    rewrite ref_wview_overlay in WR by (rewrite wa_unsigned by lia; lia).
    destruct (m' (wa (A + i))) as [b|]; [exists b; reflexivity| congruence]. }
  assert (BS : forall k, (k <= length bs)%nat -> exists bs' : list byte, length bs' = k /\
            forall i, (i < k)%nat -> m' (wa (A + Z.of_nat i)) = nth_error bs' i).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. intros i Hi. lia.
    - destruct (IH ltac:(lia)) as (bs' & L & E). destruct (RD (Z.of_nat k) ltac:(lia)) as [b Hb].
      exists (bs' ++ [b]). split; [rewrite length_app; cbn; lia|].
      intros i Hi. destruct (Nat.eq_dec i k) as [->|NE].
      + rewrite nth_error_app2 by lia. rewrite L, Nat.sub_diag. cbn. exact Hb.
      + rewrite nth_error_app1 by lia. apply E. lia. }
  destruct (BS (length bs) ltac:(lia)) as (bs' & L & E).
  exists bs'. split; [split; [cbn; destruct WF as [WF _]; split; [lia| exact I]|]|].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r. split; [lia|]. split; [rewrite L; lia|].
    intros i Hi. unfold mrd. rewrite (E i ltac:(lia)).
    destruct (nth_error bs' i) eqn:N; [reflexivity|]. apply nth_error_None in N. lia.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. apply WM. apply WR. lia.
Qed.
Lemma dc_at_any : forall m m' A n,
  dc_at m A n -> wmono bsegs m m' -> 0x67f000 <= A -> dc_at m' A n.
Proof using . ltac2:(PinC.pin_clear []). intros m m' A n D W H. eapply dc_at_any2; [exact D | exact W | right; exact H].
  Qed.
Lemma seg_rom_high : forall a : word, 0x67f000 <= bv_unsigned a -> seg_rom bsegs a = None.
Proof using . ltac2:(PinC.pin_clear []). intros a Ha. unfold seg_rom. rewrite ref_memory_read_none; [reflexivity| cbn;
  lia| lia]. Qed.
Lemma mrd_high : forall m a, 0x67f000 <= a < 2^64 -> mrd bsegs m (wa a) = m (wa a).
Proof using . ltac2:(PinC.pin_clear []).
  intros m a Ha. unfold mrd. destruct (m (wa a)); [reflexivity|]. apply seg_rom_high. rewrite wa_unsigned by lia. lia.
Qed.
End CANSEC1.
End FsKit.

Module RtCells.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import Stdio_kitAndRtCells.RtCells.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  C8_Iface.Defaults_Step.is_concrete_map_default R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::=
  C8_Iface.Defaults_Step.map_cbv_get_default.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::=
  C8_Iface.Defaults_Step.map_cbv_set_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  C8_Iface.Defaults_Step.mem_after_store_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  C8_Iface.Defaults_Step.mem_after_store_opt_default.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::=
  MachineStepsAndNumberGoals.Step.solve_load_base.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C8_Iface.Defaults_Step.step_core_default segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= C8_Iface_general.Defaults_Step.transport_chunks_default segs m a bs.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  MachineStepsAndNumberGoals.Step.step;
  MachineStepsAndNumberGoals.ZBridge.zsimp.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Notation rt_got m :=
  (rw_cells bsegs m 0xd16a8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv
    64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_got_ric m := (rw_cells bsegs m 0xd2220 [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s__ZN6__asan21replace_intrin_cachedE)]).
Notation rt_shbase m := (rw_cells bsegs m Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
  0x7fff8000)]).
Notation rt_inited m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8
  1)]).
Notation rt_layout m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff);
  C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Notation rt_real_mem m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_memcpy); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memset)]).
Notation rt_real_read m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception9real_readE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_read)]).
Notation rt_real_printf m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception12real_vprintfE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_vprintf); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_vfprintf)]).
End RtCells.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.

Module Stdio_kit.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
Export Stdio_pureAndMM_syscalls.Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Export ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import Stdio_kitAndRtCells.Stdio_kit.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Ltac solve_ashsafe :=
  repeat first [ apply ashsafe_nil
               | apply ashsafe_cons_high; [unfold KHIGH in *; lia|]
               | apply ashsafe_cons_file; [lia| lia|]
               |
                 unfold ashsafe; cbn [disjoint_from]; unfold KHIGH in *; repeat split; lia ].
Import C8_Iface_general2And3More.C8_Iface_general2.Stdio_kit.
Tactic Notation "xport_env" constr(ENV) constr(MU) constr(WM) "as" ident(X) :=
  pose proof (ashenv_transport _ _ _ ENV MU WM ltac:(solve_ashsafe)) as X.
Tactic Notation "xport_reg" constr(RC) constr(MU) constr(WM) "as" ident(X) :=
  pose proof (rclean_transport _ _ _ _ RC MU WM ltac:(solve_appW)) as X.
End Stdio_kit.
