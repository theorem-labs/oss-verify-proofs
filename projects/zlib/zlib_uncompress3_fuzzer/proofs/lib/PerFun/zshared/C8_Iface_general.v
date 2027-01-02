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
   200f5d3aa9070548f1e903911f0dfe3b4059adf4fcba107717a1f83f2fcd80aa; items without data of ck/C8_Iface.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; a tactic called by another
   name; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C8_Iface_general.v, SHA-256
   1342c3d7005a7165897cf105c2f9e5cfb21afef07a7f2f7c150284d88e6abcb0; with the module paths of this target. *)
(* 11 modules: definitions, lemmas and tactics that hold no data of the program, from C8_Iface (ADepot, ABase, ARepQ,
   AHeapP, ADepot_tabscan, Defaults_Step, Defaults_Tac, Defaults_ZBridge, AProto, AQConst, FsKit). *)
From Ltac2 Require Ltac2 Printf Bool.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals Tac MemAnd3More RegsEquivAnd2More StoreFast LiaTuning RunConst ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  HexScanFastAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothRuntimeState_general.

Module ADepot.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude MemAnd3More.Mem
  RegsEquivAnd2More.Frame MemAnd3More.Bytes Common.PropExec asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel BothRuntimeState_general.ADepot.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition mz_mix (k : Z) : Z :=
  (Z.lxor (Z.shiftr ((k * 14313749767032793493) mod 18446744073709551616) 47)
          ((k * 14313749767032793493) mod 18446744073709551616) * 14313749767032793493) mod 18446744073709551616.
Definition mz_add (h k : Z) : Z := (Z.lxor (mz_mix k) h * 14313749767032793493) mod 18446744073709551616.
Definition mz_adds (h : Z) (ks : list Z) : Z := fold_left mz_add ks h.
Definition mz_fin (h : Z) : Z := let x2 := mz_mix (Z.lxor 0 h) in Z.lxor (Z.shiftr x2 47) x2.
Definition bkt (h : Z) : Z := h mod 1048576.
Lemma lxor_range64 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lxor a b < 2^64.
Proof using . ltac2:(PinC.pin_clear []). intros. apply Z_lxor_range; assumption. Qed.
Lemma mz_mix_range : forall k, 0 <= mz_mix k < 2^64.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold mz_mix. change 18446744073709551616 with (2^64). apply
  Z.mod_pos_bound. lia. Qed.
Lemma mz_add_range : forall h k, 0 <= mz_add h k < 2^64.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold mz_add. change 18446744073709551616 with (2^64). apply
  Z.mod_pos_bound. lia. Qed.
Lemma mz_adds_range : forall ks h, 0 <= h < 2^64 -> 0 <= mz_adds h ks < 2^64.
Proof using . ltac2:(PinC.pin_clear []).
  intros ks. unfold mz_adds. induction ks as [|k ks IH] using rev_ind; intros h Hh; cbn; [exact Hh|].
  rewrite fold_left_app. cbn. apply mz_add_range.
Qed.
Lemma mz_fin_range : forall h, 0 <= mz_fin h < 2^64.
Proof using . ltac2:(PinC.pin_clear []).
  intros. unfold mz_fin. cbv zeta. pose proof (mz_mix_range (Z.lxor 0 h)).
  apply lxor_range64; [| lia]. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; lia.
Qed.
Lemma walk_fuel : forall lk N, lk_ok lk N -> forall f f' s, 0 <= s <= N -> (Z.to_nat s <= f)%nat -> (Z.to_nat s <=
  f')%nat ->
  walk lk f s = walk lk f' s.
Proof using . ltac2:(PinC.pin_clear []).
  intros lk N LK f. induction f as [|f IH]; intros f' s Hs Hf Hf'.
  - assert (s = 0) by lia. subst s. destruct f'; [reflexivity|]. cbn. reflexivity.
  - destruct f' as [|f']. { assert (s = 0) by lia. subst s. cbn. reflexivity. }
    cbn. destruct (Z.eqb_spec s 0); [reflexivity|]. f_equal.
    pose proof (LK s ltac:(lia)). apply IH; lia.
Qed.
Lemma walk_unfold : forall lk N s, lk_ok lk N -> 1 <= s <= N ->
  walk lk (Z.to_nat s) s = s :: walk lk (Z.to_nat (lk s)) (lk s).
Proof using . ltac2:(PinC.pin_clear []).
  intros lk N s LK Hs. pose proof (LK s Hs).
  replace (Z.to_nat s) with (S (Z.to_nat s - 1)) by lia. cbn.
  destruct (Z.eqb_spec s 0); [lia|]. f_equal. eapply walk_fuel; eauto; lia.
Qed.
Definition chain (lk : Z -> Z) (s : Z) : list Z := walk lk (Z.to_nat s) s.
Lemma chain_0 : forall lk, chain lk 0 = []. Proof using . ltac2:(PinC.pin_clear []). intros; reflexivity. Qed.
Lemma chain_cons : forall lk N s, lk_ok lk N -> 1 <= s <= N -> chain lk s = s :: chain lk (lk s).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold chain. eapply walk_unfold; eauto. Qed.
Lemma walk_ext : forall lk lk' N, lk_ok lk N -> (forall i, 1 <= i <= N -> lk' i = lk i) ->
  forall f s, 0 <= s <= N -> walk lk' f s = walk lk f s.
Proof using . ltac2:(PinC.pin_clear []).
  intros lk lk' N LK E f. induction f as [|f IH]; intros s Hs; cbn; [reflexivity|].
  destruct (Z.eqb_spec s 0); [reflexivity|]. pose proof (LK s ltac:(lia)). rewrite E by lia. f_equal. apply IH. lia.
Qed.
Lemma chain_ext : forall lk lk' N s, lk_ok lk N -> (forall i, 1 <= i <= N -> lk' i = lk i) -> 0 <= s <= N ->
  chain lk' s = chain lk s.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold chain. eapply walk_ext; eauto. Qed.
Fixpoint has_hash (hs : Z -> Z) (n : nat) (h : Z) : bool :=
  match n with O => false | S n' => (hs (Z.of_nat n) =? h) || has_hash hs n' h end.
Lemma has_hash_spec : forall hs n h, has_hash hs n h = true <-> exists i, 1 <= i <= Z.of_nat n /\ hs i = h.
Proof using . ltac2:(PinC.pin_clear []).
  intros hs n h. induction n as [|n IH]; cbn.
  - split; [discriminate|]. intros (i & Hi & _). lia.
  - rewrite Bool.orb_true_iff, Z.eqb_eq, IH. split.
    + intros [E | (i & Hi & E)]; [exists (Z.of_nat (S n)); split; [lia| exact E] | exists i; split; [lia| exact E]].
    + intros (i & Hi & E). destruct (Z.eq_dec i (Z.of_nat (S n))) as [->|]; [left; exact E | right; exists i; split;
      [lia|exact E]].
Qed.
Definition ucost (u : list Z) : Z := Z.of_nat (length u) + 1.
Lemma has_hash_ext : forall hs hs' n x, (forall i, 1 <= i <= Z.of_nat n -> hs' i = hs i) ->
  has_hash hs' n x = has_hash hs n x.
Proof using . ltac2:(PinC.pin_clear []).
  intros hs hs' n x. induction n as [|n IH]; intros E; cbn [has_hash]; [reflexivity|].
  rewrite E by lia. f_equal. apply IH. intros; apply E; lia.
Qed.
Lemma has_hash_S : forall hs hs' n h x, (forall i, 1 <= i <= Z.of_nat n -> hs' i = hs i) -> hs' (Z.of_nat (S n)) = h ->
  has_hash hs' (S n) x = (h =? x) || has_hash hs n x.
Proof using . ltac2:(PinC.pin_clear []).
  intros hs hs' n h x E Eh. cbn [has_hash]. rewrite Eh. f_equal. apply has_hash_ext. exact E.
Qed.
Definition dins (D : dstate) (b0 h v sid sz : Z) : dstate :=
  mkD (dN D + 1)
      (fun b => if b =? b0 then dN D + 1 else dhd D b)
      (fun i => if i =? dN D + 1 then h else dhs D i)
      (fun i => if i =? dN D + 1 then v else dlk D i)
      (fun i => if i =? dN D + 1 then sid else dsid D i)
      (dtf D + sz + 1).
Lemma munch_point : forall W m m' x, munch W m m' -> 0 <= x < 2^64 -> outside W x -> m' (wa x) = m (wa x).
Proof using . ltac2:(PinC.pin_clear []). intros W m m' x MU Hx Ho. apply MU. rewrite wa_unsigned by lia. exact Ho. Qed.
End ADepot.

Module ABase.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu ATypes.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Notation HB p A n := (mkABlock (ABHeap p) A n).
End ABase.

Module ARepQ.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu AsanCtrl BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
    BothRuntimeState_general.ARepQ.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ATypes.
Definition abatch_addr (L : alayout) (k : Z) : Z := aslot_addr L K_BATCH_CLASS k.
Definition qhdr (L : alayout) (ch : achunk) (k : Z) : Z :=
  match ch with
  | CPrim c n => aslot_addr L c k + rz_size n - 16
  | CSec mb ms n => mb + PG + rz_size n - 16
  end.
Fixpoint qhdrs (L : alayout) (chs : list achunk) (ks : list Z) : list Z :=
  match chs, ks with
  | ch :: chs', k :: ks' => qhdrs L chs' ks' ++ [qhdr L ch k]
  | _, _ => []
  end.
Definition qaddrs (L : alayout) (qs : list qbatchc) : list Z := map (fun q => abatch_addr L (qb_slot q)) qs.
Definition qfirst (L : alayout) (qs : list qbatchc) : Z := hd 0 (qaddrs L qs).
Definition qlast (L : alayout) (qs : list qbatchc) : Z := List.last (qaddrs L qs) 0.
Fixpoint qentries (bs : list abatch) (qs : list qbatchc) : list (achunk * Z) :=
  match bs, qs with
  | b :: bs', q :: qs' => combine (b_chunks b) (qb_ks q) ++ qentries bs' qs'
  | _, _ => []
  end.
Definition qentry_ok (X : aconc) (e : achunk * Z) : Prop :=
  match fst e with
  | CPrim c n => exists b1 ctx, In (mkXBusy c (snd e) n BQuar b1 ctx) (x_busy X)
  | CSec _ _ _ => True
  end.
Definition qcoupled (L : alayout) (st : astate) (X : aconc) (Q : qconc) : Prop :=
  let es := qentries (a_qloc st) (q_loc Q) ++ qentries (a_qglob st) (q_glob Q) in
  let bslots := map qb_slot (q_loc Q ++ q_glob Q) in
     length (q_loc Q) = length (a_qloc st) /\ length (q_glob Q) = length (a_qglob st)
  /\ Forall (qentry_ok X) es
  /\ List.NoDup (qprim_ids es ++ q_pend Q) /\ List.NoDup bslots
  /\ (forall k, In k bslots <-> exists b, In b (x_busy X) /\ xb_st b = BBatch /\ xb_class b = K_BATCH_CLASS /\ xb_slot b
    = k)
  /\ (forall c k, In (c, k) (qprim_ids es ++ q_pend Q) <-> exists b, In b (x_busy X) /\ xb_st b = BQuar /\ xb_class b =
    c /\ xb_slot b = k)
  /\ Forall (fun k => 0 <= k) bslots.
Definition qnum (st : astate) : Prop :=
     a_qloc_bytes st = batches_bytes (a_qloc st) /\ a_qglob_bytes st = batches_bytes (a_qglob st)
  /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st ++ a_qglob st)
  /\ a_qloc_bytes st <= Q_CACHE /\ a_qglob_bytes st <= Q_MAX.
Definition qconc0 : qconc := mkQConc [] [] false [].
End ARepQ.

Module AHeapP.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    StepFAndExecF.ExecF ITreeA
  AsanCtrl AsanEmbed.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP.
Definition RSEC (cs : list achunk) (RNG : footprint) : Prop :=
  Forall (fun ch => rng RNG (sec_mb ch) (sec_ms ch) /\ rng RNG (shad (sec_mb ch)) (sec_ms ch / 8)) cs.
Lemma RSEC_mono : forall cs RNG RNG', fp_le RNG RNG' -> RSEC cs RNG -> RSEC cs RNG'.
Proof using . ltac2:(PinC.pin_clear []).
  intros cs RNG RNG' LE H. unfold RSEC in *. eapply Forall_impl; [| exact H]. cbn. intros ch [A B].
  split; (eapply rng_fp_le; [exact LE | assumption]).
Qed.
Lemma RSEC_perm : forall cs cs' RNG, Permutation cs cs' -> RSEC cs RNG -> RSEC cs' RNG.
Proof using . ltac2:(PinC.pin_clear []). intros cs cs' RNG P H. unfold RSEC in *. rewrite Forall_forall in H |- *.
  intros x Hx. apply H. eapply Permutation_in; [apply Permutation_sym; exact P | exact Hx]. Qed.
Lemma sec_chunks_of_eq : forall st st',
  a_live st' = a_live st -> a_qloc st' = a_qloc st -> a_qglob st' = a_qglob st -> sec_chunks_of st' = sec_chunks_of st.
Proof using . ltac2:(PinC.pin_clear []). intros st st' E1 E2 E3. unfold sec_chunks_of, achunks. rewrite E1, E2, E3.
  reflexivity. Qed.
Lemma filter_is_sec_app : forall l1 l2, List.filter is_sec (l1 ++ l2) = List.filter is_sec l1 ++ List.filter is_sec l2.
Proof using . ltac2:(PinC.pin_clear []). intros. apply List.filter_app. Qed.
Lemma sec_chunks_of_insert_prim : forall st st' p c n,
  (a_live st) !! p = None ->
  a_live st' = <[p := CPrim c n]> (a_live st) -> a_qloc st' = a_qloc st -> a_qglob st' = a_qglob st ->
  Permutation (sec_chunks_of st') (sec_chunks_of st).
Proof using . ltac2:(PinC.pin_clear []).
  intros st st' p c n NONE E1 E2 E3. unfold sec_chunks_of, achunks. rewrite E1, E2, E3, !filter_is_sec_app.
  apply Permutation_app_tail.
  pose proof (map_to_list_insert (a_live st) p (CPrim c n) NONE) as P.
  apply (Permutation_map snd) in P. cbn [map snd] in P.
  assert (FP : forall (l l' : list achunk), Permutation l l' -> Permutation (List.filter is_sec l) (List.filter is_sec
    l')).
  { intros l l' HP. induction HP; cbn; [constructor| | |].
    - destruct (is_sec x); [apply perm_skip|]; assumption.
    - destruct (is_sec x), (is_sec y); try apply perm_swap; try apply perm_skip; try apply Permutation_refl.
    - eapply Permutation_trans; eassumption. }
  eapply Permutation_trans; [apply FP; exact P|]. cbn. apply Permutation_refl.
Qed.
Lemma sec_chunks_of_delete_prim : forall st st' p c n,
  (a_live st) !! p = Some (CPrim c n) ->
  a_live st' = delete p (a_live st) ->
  Permutation (List.filter is_sec (flat_map b_chunks (a_qloc st' ++ a_qglob st')))
              (List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st))) ->
  Permutation (sec_chunks_of st') (sec_chunks_of st).
Proof using . ltac2:(PinC.pin_clear []).
  intros st st' p c n SOME E1 PQ. unfold sec_chunks_of, achunks. rewrite E1, !filter_is_sec_app.
  apply Permutation_app; [| exact PQ].
  pose proof (map_to_list_delete (a_live st) p (CPrim c n) SOME) as P.
  apply (Permutation_map snd) in P. cbn [map snd] in P.
  assert (FP : forall (l l' : list achunk), Permutation l l' -> Permutation (List.filter is_sec l) (List.filter is_sec
    l')).
  { intros l l' HP. induction HP; cbn; [constructor| | |].
    - destruct (is_sec x); [apply perm_skip|]; assumption.
    - destruct (is_sec x), (is_sec y); try apply perm_swap; try apply perm_skip; try apply Permutation_refl.
    - eapply Permutation_trans; eassumption. }
  apply FP in P. cbn in P. exact P.
Qed.
Lemma sec_same_refl : forall st, sec_same st st.
Proof using . ltac2:(PinC.pin_clear []). intros st. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros; tauto| apply Permutation_refl]. Qed.
End AHeapP.

Module ADepot_tabscan.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude HexScanFastAnd2More.HexScanFast
  asan_agrees_alloc_forced_only.Lib.LiaTuning STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Fixpoint zscanN (s : PrimString.string) (fuel : nat) (base n : N) : bool :=
  match fuel with
  | O => N.eqb n 0
  | S f =>
      if N.eqb n 0 then true
      else if N.eqb n 1 then byte_zero s base
      else let h := N.div2 n in (zscanN s f base h && zscanN s f (base + h) (n - h))%bool
  end.
Lemma zscanN_sound : forall s fuel base n,
  zscanN s fuel base n = true -> forall i, (i < n)%N -> hex_byte_at s (base + i)%N = Some (Z_to_bv 8 0).
Proof using . ltac2:(PinC.pin_clear []).
  intros s fuel. induction fuel as [|f IH]; intros base n H i Hi; cbn [zscanN] in H.
  - apply N.eqb_eq in H. lia.
  - destruct (N.eqb_spec n 0) as [E0|Hn0]; [lia|].
    destruct (N.eqb_spec n 1) as [E1|Hn1].
    + subst n. replace i with 0%N by lia. rewrite N.add_0_r. unfold byte_zero in H.
      destruct (hex_byte_at s base) as [b|]; [|discriminate]. apply Z.eqb_eq in H. f_equal. apply bv_eq. rewrite H.
        reflexivity.
    + apply andb_prop in H as [H1 H2].
      rewrite N.div2_div in *.
      set (h := (n / 2)%N) in *.
      destruct (N.lt_ge_cases i h) as [Hl|Hge].
      * exact (IH _ _ H1 i Hl).
      * specialize (IH _ _ H2 (i - h)%N ltac:(lia)).
        replace (base + h + (i - h))%N with (base + i)%N in IH by lia. exact IH.
Qed.
End ADepot_tabscan.

Module Defaults_Step.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MemAnd3More.Mem Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import MachineStepsAndNumberGoals.Step.
Ltac addr_diff_default E A :=
  lazymatch E with
  | Z.add ?X ?c1 =>
      lazymatch A with
      | Z.add X ?c2 => let c1 := zlit c1 in let c2 := zlit c2 in eval vm_compute in (c1 - c2)%Z
      | X => zlit c1
      | _ => let e := zlit E in let a := zlit A in eval vm_compute in (e - a)%Z
      end
  | _ =>
      lazymatch A with
      | Z.add E ?c2 => let c2 := zlit c2 in eval vm_compute in (- c2)%Z
      | E => constr:(0%Z)
      | _ => let e := zlit E in let a := zlit A in eval vm_compute in (e - a)%Z
      end
  end.
Ltac transport_chunks_default segs m a bs :=
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_frame segs m A2 cs2 a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_frame segs m A2 cs2 a bs) in H;
              [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
  end.
End Defaults_Step.

Module Defaults_Tac.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import Ltac2.Ltac2 asan_agrees_alloc_forced_only.Lib.Tac.
Ltac transport_after_call_default segs m m' MU WM :=
  call_ctx_pose segs m m' MU WM ltac:(lia)
    ltac:(fun CC X B => transport_after_call_cc segs m m' MU WM CC X B)
    ltac:(transport_after_call_orig segs m m' MU WM).
End Defaults_Tac.

Module Defaults_ZBridge.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import MachineStepsAndNumberGoals.ZBridge.
Ltac zs_idioms_default :=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
Ltac zs_idioms_in_default H :=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.
End Defaults_ZBridge.

Module AProto.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    StepFAndExecF.ExecF
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel BothRuntimeState_general2And3More.AProto_general.AProto.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma rng_merge : forall R lo n1 n2, fp_bw R -> 0 <= n1 -> 0 <= n2 ->
  rng R lo n1 -> rng R (lo + n1) n2 -> rng R lo (n1 + n2).
Proof using . ltac2:(PinC.pin_clear []).
  intros R lo n1 n2 BW N1 N2 (A1 & A2 & A) (B1 & B2 & B). split; [exact A1|]. split; [lia|].
  intros b j Hb Hj. apply BW; [lia | lia |]. intros k Hk.
  destruct (Z_lt_le_dec (b + Z.of_nat k) (lo + n1)) as [L|G].
  - apply A; lia.
  - apply B; lia.
Qed.
End AProto.

Module AQConst.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia BothRuntimeState_general2And3More.ABase_general.ABase
  STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= BothRuntimeState_general.ALayout.lia_of_ALayout.
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import ATypes.
Definition aq_tcache (L : alayout) : Z := al_t L + 80.
Definition AIA_SIZE : Z := 0x81030.
Definition AIA_MAP1_LEN : Z := 0x40000.
Definition qsz (lst : Z) : Z := if lst =? 0 then 8 else 8192.
Local Arguments qsz : simpl never.
Lemma qsz_0 : qsz 0 = 8.
Proof. reflexivity. Qed.
Lemma qsz_eq0 : forall lst, lst = 0 -> qsz lst = 8.
Proof. intros lst ->. reflexivity. Qed.
Lemma qsz_nz : forall lst, lst <> 0 -> qsz lst = 8192.
Proof. intros lst H. unfold qsz. destruct (Z.eqb_spec lst 0); [contradiction| reflexivity]. Qed.
Lemma qsz_pos : forall lst, 0 < lst -> qsz lst = 8192.
Proof. intros lst H. apply qsz_nz. lia. Qed.
Lemma qsz_bound : forall lst, 8 <= qsz lst <= 8192.
Proof. intros lst. unfold qsz. destruct (lst =? 0); lia. Qed.
Lemma qsz_int : forall lst, 0 <= lst -> lst < 18446744073709551616 ->
  exists z, 0 <= z <= 1 /\ qsz lst = 8 + 8184 * z /\ z <= lst /\ lst <= 18446744073709551616 * z.
Proof.
  intros lst H0 H1. unfold qsz. destruct (Z.eqb_spec lst 0) as [E|NE]; [exists 0| exists 1]; lia.
Qed.
End AQConst.

Module FsKit.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.StoreFast RegsEquivAnd2More.Frame
  MachineStepsAndNumberGoals.Step asan_agrees_alloc_forced_only.Lib.LiaTuning STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac addr_diff_g E A :=
  let k := addr_diff E A in
  let ok := eval vm_compute in (Z.ltb k 65536) in
  lazymatch ok with true => k end.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  disjoint_from W A' n'.
Proof using . ltac2:(PinC.pin_clear []).
  induction W as [|[lo hi] W IH]; intros A n A' n' H H1 H2 H3; cbn in *; [exact I|].
  destruct H as [D H]. split; [lia|]. eapply IH; eauto.
Qed.
End FsKit.
