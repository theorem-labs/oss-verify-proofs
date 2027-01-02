(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 19 section
   lemmas; its Require lines now load Link/W_AsanUbsan_P8.v (module W_AsanUbsan_P8.F_stdout_write) in the place of the
   file that held that text before; addresses that Symbols.AsanUbsan names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: 21 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the walk of __fwritex for stdout is made once up to the test of the length, and
   the case split on a newline in the data comes just before that test; before, the part up to the test was walked
   twice; 1 comment is new. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 3
   section lemmas; its Require lines now load Link/W_AsanUbsan_P8.v (module W_AsanUbsan_P8.F_stdout_write) in the place
   of the file that held that text before; addresses that Symbols.AsanUbsan names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: 18 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 6
   section lemmas; addresses that Symbols.v names written as those names. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of BothW.F_module_dtor.hstep made Local; a
   name for the body it gives BothW.F_module_dtor.hstep; 18 Local redefinitions of tactics from
   Stdlib's Zify and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v
   and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; removed the Require of RtCells, which it does not use; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 19 section lemmas; the definition AAEF_ARGC removed (no
   text uses it); 3 definitions and lemmas that only the ck/ copies used moved to ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; a qualified name
   that could also mean another module has more of its path in front; lines that got too long are broken; 4 comments are
   removed in the modules F_fwritex_stdout (1), F_stdio_exit (1), F_module_dtor (1), ADriver_iface (1); a new comment
   says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_fwritex_stdout.v,
   sha256 779e1910699c3547c1f33e2b150bc4ae19bdc463480fdfe043a0bdd5887aea07;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_stdio_exit.v,
   sha256 6df44dc26f664e1bc93ecafdf1685c902bfea9d02856da055fbea05f96a19aa4;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_module_dtor.v,
   sha256 83c77b71b3d189e8ec0f3e200a6bbfdacb200514c3ec2fc1c1b533ffd5cf186f;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ADriver_iface.v,
   sha256 8571b2fbe95223dd7ff8ec3fddf58655459b6700cf01cdb11e690b0193c01218. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_apoison0.v (release lines 134-141,
   143-159, 161-177; 1 name not in the release; addresses written as Symbols names), F_memsetZ.v (release lines 18-24,
   26-45), F_pop_arg.v (release lines 23, 28-34, 36-47, 49-50, 80-81, 93-159; pop_arg_spec proved from the walk of
   pop_arg in zshared/P1.v and firstn4_le8 from its copy there; va_read8 and va_read4 removed; addresses written as
   Symbols names), F_syscalls.v (release lines 144-153, 155-163, 165-209, 215-218, 220-233, 235-290; 8 names not in the
   release; addresses written as Symbols names), FsKit.v (release lines 98-103, 105-106, 112-140, 142-147),
   AShadowChunks.v (release lines 17-21, 28-51), MonadF.v (release lines 23, 44-51, 53-63, 65-74, 76-85, 87-94, 103-109,
   113, 122-125, 130-132, 134-135, 190-192, 197-204, 233-235), MonadF2.v (release lines 19-20, 22-23, 25-30, 32-34,
   36-38, 47, 49-54, 59, 62, 64-69, 71-76, 78-82, 84-85, 87-88), Printf_outsA.v (release lines 25, 28-32, 34-35, 37-44,
   47-49, 51-73, 75-82, 84-100, 102-128, 130-132, 134-137), RtCells.v (release lines 21-28, 30-31; addresses written as
   Symbols names), AF_atexit.v (release lines 94-99), AF_atexit_proof.v (release lines 40-58), F_rip.v (release lines
   28-35, 207-221; 1 name not in the release; addresses written as Symbols names), F_tryinit.v (release lines 20-27,
   29-46; 1 name not in the release; addresses written as Symbols names), I_fwrite.v (release lines 45, 48-58, 73-94,
   97-103, 110, 131, 133-138, 140-154, 157-162, 174-185, 187-190, 192-207, 209-222, 224-239, 241-291; addresses written
   as Symbols names), I_memcpy.v (release lines 29-38, 45-47, 92-101, 103-110, 114-119, 361-385; 1 name not in the
   release; addresses written as Symbols names), I_memset.v (release lines 29-38, 45-46, 81-87, 89-96, 100-104, 250-267;
   1 name not in the release), I_read.v (release lines 31-45, 52, 98-105, 107-113, 117-122, 300-321; 1 name not in the
   release; addresses written as Symbols names), Stdio_kit.v (release lines 23-24, 137-138), F_stdio_write.v (release
   lines 20, 31, 47-57, 438-466; 2 names not in the release), F_stdio_flush.v (release lines 21-67), F_vfprintf.v
   (release lines 36, 44-61, 63-81, 84-85, 98), Printf_bridge.v (release lines 24-26, 28-43, 45-51, 53-60, 62-85,
   87-96), Stdio_kit2.v (release lines 17-21, 23-29), Stdio_kitI.v (release lines 20-27, 29-59, 62-70, 72-108, 110-118,
   120-146; addresses written as Symbols names), F_fwritex_gen.v (release lines 22, 26-32, 34-61, 64-74, 148-192, with
   new proofs at 34-61, 148-192: exact of the walk in zshared/P2.v; also the new lemma fwritex_code_A; removed:
   fwx_tail; addresses written as Symbols names), ADriver_iface.v (release lines 138-150, 152-164), AD_kit.v (release
   lines 24-25, 27-33, 35-49, 57-64, 67-71, 73-78, 80-88, 90-94, 96-104, 107-108, 114-124, 126-135, 149-153, 164-168,
   170-173, 180-199, 202-204, 206-214, 216-221; addresses written as Symbols names), AD_ctx.v (release lines 27-29, 33,
   40, 42-43, 45-82, 84-91, 93-99, 101-113, 115-121, 123-130, 132-143, 155-161, 163-164, 166-167, 177-197, 199-247,
   249-254, 257-263, 265-279, 281-286, 288-316, 318-328, 330-343, 346-366, 368-373, 375-398, 400-417, 419-433; addresses
   written as Symbols names), F_fwrite.v (release lines 106-210, with a new proof at 106-210: exact of the walk in
   zshared/P2.v; also the new lemma fwrite_code_A; removed: bv_eqb_refl', fwx_nofit0, land8_of_land40, zb_length'),
   F_fwritex_stderr.v (release lines 22-25, 27-160); the Require of F_module_dtor removed, as another of its Requires
   already loads it (the Import of F_module_dtor kept); in the 31 modules made from release files, these sentences that
   the release texts do not have: 107 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first
   run the hypothesis selection of ZArithSel (a Require of ZArithSel in all 31 modules); 67 Local redefinitions that set
   the tactic hooks is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store, mem_after_store_opt, step_core,
   transport_chunks, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with
   _default) in the Defaults_ modules of ck/C7_1.v; 13 other Local redefinitions, of acc_facts, lia, lia3, solve_load,
   tlia and zstep, each with the body that a release file gives that tactic (4 of them with names in the body written
   with a longer module path in front, for example solve_load_base as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base); 3 Open Scope
   lines, each a second copy of one that its module already has; Proof using lines on 177 lemmas, 172 of them followed
   by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section variables that its list does not
   name, but not one that the goal depends on, nor a section Let whose hypotheses all stay; in those modules, besides
   the Requires of ZArithSel, 179 Require, Import and Export sentences that the release texts do not have (71 Import
   sentences of modules of the merged ck/ files (for example Import C7_1.ABase C7_1.F_memset); 63 release sentences with
   some of their names only; 11 Requires of lib/Symbols.v; 3 Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 4 second copies, in the same module, of release sentences
   (for example Import ListNotations); 27 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require F_apoison)), in place of 26 of
   theirs; in the 31 modules made from release files, against the release texts, leaving out changes only of white space
   or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; Proof using lines;
   pin_clear steps; Local redefinitions of tactics; Section CANSEC, Context and End CANSEC lines; and Open Scope lines):
   39 new or changed proofs, in the modules F_apoison0, F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset,
   I_read, F_stdio_write, F_vfprintf, F_fwritex_gen, AD_ctx and F_fwrite; 22 new or changed lemma statements, in the
   modules F_apoison0, F_pop_arg, F_syscalls, F_rip, F_tryinit, I_memcpy, I_memset, I_read, F_stdio_write, F_fwritex_gen
   and F_fwrite; 16 other new or changed sentences, in the modules F_apoison0, F_syscalls, F_rip, F_tryinit, I_memcpy,
   I_memset, I_read and F_stdio_write; besides the cited lines, the modules with cited lines copy word for word these
   lines of the same release files (each release line counted once): 317 lines of Require and Import sentences; 232
   lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 1 line of Let definitions; 31 lines of
   Unset sentences; 36 lines of Open Scope sentences; 265 lines of Ltac definitions, Ltac redefinitions and Tactic
   Notations; and 1 line of Arguments sentences; outside the cited lines, the modules with cited lines hold 34 release
   lines whose only change is white space (line breaks or indentation), and 2 whose only change, apart from white space,
   is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 49 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's AsanW/F_module_dtor.v, Lib/Step.v,
   Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic bodies as before;
   30 of them are in the modules made from release files (the release texts do not have them). *)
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
   the module MonadF2, but for the lemma implAM_teq), the same text in
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_2.v, sha256
   e2b52d79414f01e3c3d0ff5b4357f782b70a835bbf04321b250e05514cd89aa2
   and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_2.v, sha256
   44b365830581ce469ebc3f0a46d21698abc50870b74ba3e051225a4caaafee30,
   out of both into a file of its own, with its own Require lines; its comment is new. *)
(* Modified by Theorem Labs, 2026-12: the symbolic walks of __fwritex and fwrite, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_fwritex_gen.v (release lines 20,
   22, 26-32, 34-61, 64-74, 76-145, 148-192, with new proofs at 34-61, 76-145, 148-192), F_fwritex_stdout.v (release
   lines 13-18, 20-26, 28-29, 31-37, 39-43, 45-49, 66, 69-78, 80-91, 96-102, 104-117, 119-165, 168-171, 173-180, with
   new proofs at 119-165), F_fwrite.v (release lines 33-36, 42-91, 97-104, with new proofs at 42-91); the declarations
   at these lines keep their statements (names with the suffix _g, notations with the prefix p2_) and, except at the
   lines of new proofs, their proofs (but for zbl, below); the new proofs work over symbolic addresses (a walk for
   each block of code); the facts on addresses and code, the callee hypotheses and the step tactics are new; in the
   section GEN (the walks of __fwritex, with its scan loop) and in the lemmas after_last_nl_app_nonl,
   after_last_nl_range and land8_of_land40, a goal of numerals alone is closed by a boolean computation (zbl, new; a
   goal that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the tactics fwx_side and fwx_bounds of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_1a.v, sha256
   afb8ba2bed01ac5ea977777df9db53de44b423e0023cd06c685e3c07b8519c7d,
   are now here, for the plain and the UBSan build; fwx_bounds takes the build's file_cells as an argument, and fwx_side
   writes lia as Lia.lia; their comment is reworded; it loads SymPlain.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   7 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol, jump-table entries by their targets; module paths Plain -> PlainUT, the image
   binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_printf_core_common.v (lines 1-1749),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 50 section lemmas; its
   tactics dlia, show_goal and show_hyp are Local; its tactic if_lit is renamed if_lit_F_printf_core_common, with a
   Local alias under its old name. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 170 lemmas, definitions, notations and tactics, and one redefinition of mseq, are
   removed: nothing uses them now that the 31 files PlainUT/F_printf_core_<block>.v are removed and
   PlainUT/F_printf_core.v takes the shared walk zshared/PrintfCoreWhole.v; its Require lines load Link/W_Ubsan_P11b.v
   for F_memchr and Link/W_Ubsan_P11c.v for pop_arg_spec. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_t3.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-97, 102-109, 113-118, 122-126, 131-140, 161-163, 166-172, 174-183, 185-215, 217,
   222, 224-243, 263-269, 271-295, 297, 299-355, with new proofs at 299-355), F_printf_core_common.v (release lines
   55-59, 69-70, 570, 632-633, 648-659, 661-666, 672-676, 749-756, 758-765, 771-772), F_printf_core_t4.v (release
   lines 297, 299-351, with new proofs at 299-351), F_printf_core_t6.v (release lines 298-361, with new proofs at
   298-361), F_printf_core_tail.v (release lines 297-298, 300-308, 310-322, 324-361, with new proofs at 300-308,
   324-361), F_printf_core_prec.v (release lines 298-333, 335-364, with new proofs at 298-333, 335-364),
   F_printf_core_width.v (release lines 298-334, 336-353, with new proofs at 298-334, 336-353), F_printf_core_state.v
   (release lines 298-312, with new proofs at 298-312); the declarations at these lines keep their statements (names
   with the suffix _g, notations with the prefix p2_) and, except at the lines of new proofs, their proofs (but for
   zbl, below); the new proofs work over symbolic addresses (a walk for each block of code); the facts on addresses
   and code, the callee hypotheses and the step tactics are new; in the walks of the blocks above (sections P_t3,
   P_t4, P_t6, P_tail, P_prec, P_width and P_state) and in the step tactics mseq and p2_mk_tinv, a goal of numerals
   alone is closed by a boolean computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia.
   *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and Lia
   and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc3.v, sha256
   3490ccbac3891bf8e6aa049b3f9f5738e735702148563619b296e5e74c4986dd,
   under a new name; its walks are over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts'
   monadic goal, facts on shadow memory, lowest stack bound and address between the constant strings and the writable
   data, and with the memset hypothesis at one footprint; mseq is that of zshared/PrintfCoreKit.v in the place of its
   own copies, and p2_ienter and p2_ord call p2_ienter_of and p2_ord_of of that file; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_cvd.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-98, 100-109, 113-119, 121, 128, 131-133, 141-142, 146-148, 150-155, 161-163,
   174-175, 183, 185-202, 206-215, 217, 222, 224-243, 297, 299-306, 308-354, with new proofs at 308-354),
   F_printf_core_common.v (release lines 55-59, 69-70, 570, 632-633, 648-652, 661-676, 733-747, 771-772, 1005-1011,
   1087-1093), F_printf_core_cvfp.v (release lines 298-344, with new proofs at 298-344), F_printf_core_cvs.v (release
   lines 297, 299-305, 307-384, with new proofs at 307-384), F_printf_core_cvu.v (release lines 299-310, with new
   proofs at 299-310), F_printf_core_cvx.v (release lines 297-298, 300-359, with new proofs at 300-359),
   F_printf_core_end.v (release lines 297, 299-306, with new proofs at 299-306), F_printf_core_exit.v (release lines
   298-315, with new proofs at 298-315), F_printf_core_exit1.v (release lines 298-315, with new proofs at 298-315),
   F_printf_core_intc.v (release lines 297, 299-325, with new proofs at 299-325), F_printf_core_flags.v (release lines
   298-346, with new proofs at 298-346); the declarations at these lines keep their statements (names with the suffix
   _g, notations with the prefix p2_) and, except at the lines of new proofs, their proofs (but for zbl, below); the
   new proofs work over symbolic addresses (a walk for each block of code); the facts on addresses and code, the
   callee hypotheses and the step tactics are new; in the walks of the blocks above (sections P_cvd, P_cvfp, P_cvs,
   P_cvu, P_cvx, P_end, P_exit, P_exit1, P_intc and P_flags) and in the step tactic mseq, a goal of numerals alone is
   closed by a boolean computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc1.v, sha256
   e6632278f180973c3382e0f231f0c9e979dcaafcb1a1474693eb628a797717c4,
   under a new name; its walks are over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts'
   monadic goal, facts on shadow memory, lowest stack bound and address between the constant strings and the writable
   data, and with the memset hypothesis at one footprint; mseq is that of zshared/PrintfCoreKit.v in the place of its
   own copies, and p2_ienter and p2_ord call p2_ienter_of and p2_ord_of of that file; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: the symbolic walk of printf_core's conversion block, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_conv.v (release lines
   41-48, 52-54, 61-93, 100-101, 104-107, 109, 111, 113-127, 139, 142, 156-157, 160-162, 170-172, 192, 194-226, 231,
   233-252, 306-310, 312-404, with new proofs at 312-404), F_printf_core_common.v (release lines 55-59, 69-70, 570,
   632-633, 648-652, 661-666, 672-676, 714-721, 723-730, 733-747, 771-772, 1087-1093); the declarations at these lines
   keep their statements (names with the suffix _g, notations with the prefix p2_) and, except at the lines of new
   proofs, their proofs (but for zbl, below); the new proofs work over symbolic addresses (a walk for each block of
   code); the facts on addresses and code, the callee hypotheses and the step tactics are new; in the walk of the
   conversion block (section P_conv), in the lemma jt_okb_le4 and in the step tactic mseq, a goal of numerals alone is
   closed by a boolean computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: 19 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc5.v, sha256
   17ab24dfa6b5da8b5a5078f429d3e41f5f09e095b85071cfd3b6a2ed41ab64fb,
   under a new name; its walks are over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts'
   monadic goal, facts on shadow memory, lowest stack bound and address between the constant strings and the writable
   data, and with the memset hypothesis at one footprint; mseq is that of zshared/PrintfCoreKit.v in the place of its
   own copies, and p2_ienter and p2_ord call p2_ienter_of and p2_ord_of of that file; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order
   of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk1.v,
   sha256 86192279e8edaafe333f181f9dfbf731a525e475d8762db61d71f991a3441fc2;
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk5.v,
   sha256 6deaad69bbf76da6802a66cdf7ff4710565ab2e62cb3c5b71ad0769bd695b2ed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/BothOutputAndExit.v, SHA-256
   cccf4c4b0f3d5944c32e49e934184ace4d6f8fe805f1519c3644b30a219da58a and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ADriver_iface.v, SHA-256
   1a1245dce98d865192dcfeb93f4466dcb31791977fdc54f40bf14cf43eb7a1e9 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_module_dtor.v, SHA-256
   1cfeab0efa6c5a373af79519c19c265d4f2b12742f2be0e98c78478997c809d2 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AExit.v, SHA-256
   a46356166d78b33faaa27551865f88b6d6447ca6fb4be26a0303022c74776d32 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/TreeEq.v, SHA-256
   9c68aef261880a44449d146a1823e44782b6ccdc0e5552d21f80ff063860d46c and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2.v, SHA-256
   b0e5ad36d2ce477f0bf2ad936ea98d9b3e0817e3937ad57bfbbda8a6f653f61d and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_printf_core_common.v, SHA-256
   829bea4e1709d8743dc13fbfbe7f1c99cc66e23de80f6d863237a705b9b963d2 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_diag.v, SHA-256
   316481a6e0e500b9fbe5c691905498dcbb46377c6b0d139a56a35a88a52ad35b and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_main_A.v, SHA-256
   ce42d24c498c0d27ee2525f14211696eee52f0f032ff2c701019e2bb03b9faaa and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_main_B1.v, SHA-256
   62d217ff82be71297567a8557831b5aea383451d74e1db34fb8c9de1be0ec3aa and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_main_C.v, SHA-256
   8ec07a11b0fd2cda44d0b7fed6c18db59cc31ce8f9ba4a241ed7456c88808b7e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ADriver_iface.v, SHA-256
   07156465b55fa3baf464596018247b7a8b4fe3adbe4e044fd5d2dafa63021769 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AFake_arep1.v, SHA-256
   eb0dfeca8ebc1f08fea6319debac7cef1f923143d16d0a510db415cdd37c3fcd and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v, SHA-256
   2df803c0e8e47a247e909d3a72187b514a0dd1d981f13a27b958915761d543ee and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ALayout.v, SHA-256
   41400fdf0074df2e93b15a7cdadefe62b4a3e25cea7a7d6737387b3c8febc06e and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/FsKit.v, SHA-256
   ec594f34bf02e48b4b3b35ee9c0b129d3360463366672ad0a49932b9ae800e94 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_handoff0.v, SHA-256
   ccb302a44fbae70c667576416d3153152ef8fd3441b355aa82ac4dae30440930 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_main_A.v, SHA-256
   59ac456c164ffa2f0d26bffce4663cd64498be4e0a59c4ff1076ee96b7cbe00c and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A.v, SHA-256
   cbfe3a9a63dec42a6329b3471ac85bcef303a3dd05330e5a1f285ad0de9edd61 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InitB_fin.v, SHA-256
   f19f15408a0ae8cb075dc727e5c2f9d1ec27f547d0d3674956bb7a0adfa2016b and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWalk3.v, SHA-256
   0df838c0d466ce24ef191f82e3c5e1da401bf8b7a8b74cd12ddd133ef3310f0d and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.v, SHA-256
   1f89fbee3c3ea121fc72dc1305ec40e727ebf66232366ad7a555fecc4bde57f5; 7 files joined in one, each a module with its old
   name; items without data of asan_ubsan_agrees_alloc_forced_only/BothW/BothOutputAndExit.v; the target's name and the
   library's path; items without data of zshared/P2.v; items without data of
   asan_agrees_alloc_forced_only/OrigUbsan/F_printf_core_common.v; items without data of
   asan_agrees_alloc_forced_only/AsanW/AD_diag.v, asan_agrees_alloc_forced_only/AsanW/AD_main_A.v,
   asan_agrees_alloc_forced_only/AsanW/AD_main_B1.v, asan_agrees_alloc_forced_only/AsanW/AD_main_C.v,
   asan_agrees_alloc_forced_only/AsanW/ADriver_iface.v, asan_agrees_alloc_forced_only/AsanW/AFake_arep1.v,
   asan_agrees_alloc_forced_only/AsanW/FakeCells.v, asan_ubsan_agrees_alloc_forced_only/BothW/AD_handoff0.v,
   asan_ubsan_agrees_alloc_forced_only/BothW/AD_main_A.v, asan_ubsan_agrees_alloc_forced_only/BothW/ARepInit_A.v,
   asan_ubsan_agrees_alloc_forced_only/U2B/InitB_fin.v; items without data of zshared/PrintfCoreWalk3.v; items without
   data of zshared/SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/AD_main_C_generalAnd6More.v, SHA-256
   5a32886059414263d6edf098db0ee4900c3335fe660c1727bac29b8f74d39c56 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/PrintfCoreKit_general.v, SHA-256
   addf308277b415a8c2ce472ad2e36f799dbb6f0b3e40dc7c5e5befee586e0a52; one module of it, as a file of its own; items that
   other files hold now left out; loads and names of other files brought up to date; a tactic called by another name;
   one tactic under another name. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/PrintfCoreWalk3_general.v, SHA-256
   dbfda8f1d5fef6ba6aae0ce25f17130f60b1338c2850950fb4770dabf4260970; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from PrintfCoreWalk3 (PCore3). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require F_fmt_fp_lib
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr
  MachineSteps_MStateAndPropExec RegsEquivAnd2More MachineStepsAndNumberGoals MemAnd3More Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreKit_general.

Module PCore3.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Prelim F_fmt_fp_lib StepFAndExecF.ExecF STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Set Suggest Proof Using.
Import Arr RegsEquivAnd2More.Frame MachineStepsAndNumberGoals.Step MachineSteps_MStateAndPropExec.MState
  MemAnd3More.Mem asan_agrees_alloc_forced_only.Lib.Tac PrintfCoreKit_general.PCore
  PrintfCoreKit_general.PCore_3.
Ltac p2_ienter_with segs St implAM_from_evt := p2_ienter_of implAM_from_evt.
Ltac p2_ssp_split_with segs g___stack_chk_guard s___stack_chk_guard ssp_cells ssp_cells_eq :=
    repeat match goal with H : ssp_cells _ _ |- _ => rewrite ssp_cells_eq in H; destruct H as [? ?] end.
Ltac hush := idtac.
Ltac zs := hush; zstep; try (fix_litstore; mem_after_store_opt).
Ltac hyp :=
    lazymatch goal with
    | |- rw_cells _ ?m ?A ?cs =>
        match goal with H : rw_cells _ ?m' ?A' ?cs' |- _ => constr_eq m' m; constr_eq A' A; unify cs' cs; exact H end
    | |- ?G => match goal with H : ?T |- _ => constr_eq T G; exact H end
    end.
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q0) _ _ _ _) => constr_eq q0 p end.
Ltac zsto p := repeat (tryif at_pc p then fail else
                   lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zs end).
Ltac rd_fmt_with A fmt HF idx :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
      match goal with BYH : bytes_at _ m A (zb fmt) |- _ =>
        let RD := fresh "RD" in let RG := fresh "RG" in
        pose proof (zbytes_read_g m A fmt idx _ BYH ltac:(unfold zlength in *; lia) eq_refl) as RD;
        pose proof ((PrintfCoreKit_general.PCore_3.fmt_rng_g fmt HF) idx ltac:(unfold zlength in *; lia)) as RG;
        repeat match type of RD with context [(?a + (?b + ?c))%Z] =>
          replace (a + (b + c))%Z with (a + b + c)%Z in RD by lia end
      end end.
Ltac transport_after_call_of_PCore3 segs St Fp B BS SINK SFR segs m m' MU WM :=
    let p2_W := lazymatch type of MU with munch ?p2_W _ _ => p2_W end in
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_transport segs p2_W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_transport segs p2_W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from];
          simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_transport segs p2_W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_transport segs p2_W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from];
          simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_transport segs p2_W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ eapply ((PrintfCoreKit_general.PCore_3.sink_call_g (segs:=segs) (St:=St) Fp B BS SINK SFR) p2_W m m' st)
          in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : stk segs m ?loq ?hiq |- _ =>
        first [ apply (stk_transport_disjoint segs p2_W m m' loq hiq) in H; [ | exact MU | exact WM | cbn
          [disjoint_from]; slia ]
              | clear H ]
    | H : munch ?Wq ?mq m |- _ =>
        first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken p2_W Wq m m'); [ unfold sub_fp; cbn
          [outside]; intros; slia | exact MU ] ]
              | fail 100 "callee footprint not inside caller footprint" ]
    | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
    end.
Ltac p2_out_ret_with segs St g___stack_chk_guard s___stack_chk_guard ssp_cells ssp_cells_eq implAM_from_evt m :=
    let st' := fresh "st" in intros [] st'; (post_call segs m; p2_ssp_split_with segs g___stack_chk_guard
      s___stack_chk_guard ssp_cells ssp_cells_eq);
    try (let MIn := fresh "MI" in match goal with H : mem_inv _ _ |- _ => rename H into MIn end);
    p2_ienter_with segs St implAM_from_evt;
    try (lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
           replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end).
Ltac join_cut J := let G := fresh "GJ" in evar (G : Prop); cut G; [ subst G; intro J | subst G ].
End PCore3.
