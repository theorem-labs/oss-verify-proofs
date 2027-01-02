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
(* Modified by Theorem Labs, 2026-12: with text from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/Stdio_pureAndMM_syscalls.v,
   SHA-256 08527a37ab5f4d15b5699aa587b1c99f13a8a159e7f778b77698ec4a256b5580; modules added: AsanOutputAndExit_general,
   AsanOutputAndExit_general2; modules moved to other files: PrintfCoreWalk3_general; items that other files hold now
   left out; loads and names of other files brought up to date; tactics called by another name; one tactic under another
   name; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/AD_main_C_generalAnd6More.v, SHA-256
   72e7e3c5470f9fa0c8ed8f4861339cbe33f4addc840c0e32c0f464c931d5a419; with the module paths and names of this target. *)
(* 7 modules, each named after the file that it was; other files name them AD_main_C_generalAnd6More.<module>:
   AsanOutputAndExit_general, AsanOutputAndExit_general2, TreeEq, P2_general, F_printf_core_common_general,
   AD_main_C_general, SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5_general. *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool NArith.NArith Lists.List Sorting.Permutation
  Strings.String Numbers.Cyclic.Int63.Uint63.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.StackLayout LinuxProcessSem.Specs.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  AsanProgDepsAnd2More Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw F_fmt_fp_lib Printf_piecesAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals Cells WalkAndLiaTier0U LiaTuning MachineSteps_MStateAndPropExec StoreFast ZifyLit Tac
  ITree Nodes Arr MemAnd3More RegsEquivAnd2More RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  StrwF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general.

Module AsanOutputAndExit_general.
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from AsanOutputAndExit
   (F_fwritex_stdout, F_stdio_exit, F_module_dtor). *)

Module F_fwritex_stdout.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Prelim StdioAnd5More.Stdio
  STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= BothRuntimeState_general.ALayout.lia_of_ALayout.
Lemma combine_app1 {A B} : forall (l1 : list A) (l2 : list B) a b,
  length l1 = length l2 -> combine (l1 ++ [a]) (l2 ++ [b]) = combine l1 l2 ++ [(a, b)].
Proof using . ltac2:(PinC.pin_clear []).
  induction l1 as [|x l1 IH]; intros [|y l2] a b L; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.
Lemma after_last_nl_snoc : forall s c,
  after_last_nl (s ++ [c]) = if c =? 10 then zlength s + 1 else after_last_nl s.
Proof using . ltac2:(PinC.pin_clear []).
  intros s c. unfold after_last_nl. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, map_app. cbn [map].
  rewrite combine_app1 by (rewrite length_map, length_seq; reflexivity).
  rewrite fold_left_app. cbn [fold_left fst snd]. unfold zlength. rewrite Nat.add_0_l. destruct (c =? 10); reflexivity.
Qed.
Lemma after_last_nl_nil : after_last_nl [] = 0.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma after_last_nl_app_nonl : forall s t, ~ In 10 t -> after_last_nl (s ++ t) = after_last_nl s.
Proof using . ltac2:(PinC.pin_clear []).
  intros s t. induction t as [|c t IH] using rev_ind; intros NI.
  - rewrite app_nil_r. reflexivity.
  - rewrite app_assoc, after_last_nl_snoc. rewrite in_app_iff in NI. cbn in NI.
    destruct (Z.eqb_spec c 10); [exfalso; apply NI; right; left; lia|]. apply IH. intros H; apply NI; left; exact H.
Qed.
Lemma after_last_nl_found : forall s t, ~ In 10 t -> after_last_nl (s ++ 10 :: t) = zlength s + 1.
Proof using . ltac2:(PinC.pin_clear []).
  intros s t NI. change (s ++ 10 :: t) with (s ++ [10] ++ t). rewrite app_assoc, after_last_nl_app_nonl by exact NI.
  rewrite after_last_nl_snoc. rewrite Z.eqb_refl. reflexivity.
Qed.
Lemma after_last_nl_range : forall s, 0 <= after_last_nl s <= zlength s.
Proof using . ltac2:(PinC.pin_clear []).
  induction s as [|c s IH] using rev_ind. { rewrite after_last_nl_nil. unfold zlength. cbn. lia. }
  rewrite after_last_nl_snoc. unfold zlength in *. rewrite length_app. cbn [length]. destruct (c =? 10); lia.
Qed.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu F_fmt_fp_lib MachineSteps_MStateAndPropExec.MState
  asan_agrees_alloc_forced_only.Lib.LiaTuning.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zb. apply map_app. Qed.
Lemma zb_length : forall a, length (zb a) = length a.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold zb. apply length_map. Qed.
Lemma zb_to_bytes : forall l, zb l = to_bytes l.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma split_at_znth : forall (cs : list Z) i, 0 <= i < zlength cs ->
  cs = firstn (Z.to_nat i) cs ++ znth cs i :: skipn (Z.to_nat (i + 1)) cs.
Proof using . ltac2:(PinC.pin_clear []).
  intros cs i Hi. unfold zlength in Hi.
  rewrite <- (firstn_skipn (Z.to_nat i) cs) at 1. f_equal.
  replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat by lia. rewrite <- skipn_skipn.
  unfold znth. destruct (Z.ltb_spec i 0); [lia|].
  rewrite <- (Nat.add_0_r (Z.to_nat i)) at 2. rewrite <- (nth_skipn _ cs 0 0%Z).
  destruct (skipn (Z.to_nat i) cs) as [|c rest] eqn:E.
  - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
  - reflexivity.
Qed.
Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof using . ltac2:(PinC.pin_clear []).
  intros e k. apply MachineStepsAndNumberGoals.ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite
    Zminus_mod_idemp_l. reflexivity.
Qed.
End F_fwritex_stdout.

Module F_stdio_exit.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StepFAndExecF.ExecF MachineStepsAndNumberGoals.Step
    MachineSteps_MStateAndPropExec.MState
  asan_agrees_alloc_forced_only.Lib.StoreFast StepFAndExecF.StepF.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.
Ltac raise_high_with asegs lit :=
  repeat match goal with H : rw_cells asegs _ ?A _ |- _ =>
    lazymatch A with Zpos _ => idtac | _ => fail end;
    lazymatch eval vm_compute in (lit <=? A)%Z with true => idtac | false => fail end;
    move H at bottom;
    lazymatch type of H with ?T => change T with (sf_hide T) in H end
  end; sf_unhide.
Ltac hstep_with asegs lit := raise_high_with asegs lit; step.
End F_stdio_exit.

Module F_module_dtor.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StrwF Cells StepFAndExecF.ExecF MachineStepsAndNumberGoals.Step
  MachineSteps_MStateAndPropExec.MState StepFAndExecF.StepF ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Definition SHOFF : Z := 0x7fff8000.
Definition shd (a : Z) : Z := SHOFF + Z.shiftr a 3.
Definition shn (l : Z) : Z := Z.shiftr l 3.
Ltac sort_lits_with asegs :=
  repeat (match goal with H : rw_cells asegs _ (Zpos ?p) _ |- _ =>
            tryif (match goal with H' : rw_cells asegs _ (Zpos ?p') _ |- _ =>
                     lazymatch eval vm_compute in (Z.ltb (Zpos p') (Zpos p)) with true => idtac | false => fail end end)
            then fail
            else (move H at bottom; lazymatch type of H with ?T => change T with (sf_hide T) in H end)
          end); sf_unhide.
Ltac hstep_with asegs := sort_lits_with asegs; zstep; fix_lit_store.
Ltac astep_with asegs := hstep_with asegs; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to_with asegs p := repeat (tryif at_pc p then fail else astep_with asegs).
Lemma unsigned_lit8 : forall z, 0 <= z < 256 -> bv_unsigned (Z_to_bv 8 z) = z.
Proof using . ltac2:(PinC.pin_clear []).
  intros. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia. Qed.
Ltac hstep_of_F_module_dtor asegs := zstep; fix_lit_store.
Ltac lit_nat := repeat match goal with H : rw_cells _ _ _ [CB (Z.to_nat (Zpos ?p)) _] |- _ =>
                  let small := eval vm_compute in (Pos.leb p 5000) in
                  lazymatch small with true => idtac end;
                  let v := eval vm_compute in (Z.to_nat (Zpos p)) in change (Z.to_nat (Zpos p)) with v in H; move H at top end.
Ltac lit_addr := repeat match goal with H : rw_cells _ _ (Zpos ?a + Zpos ?b) _ |- _ =>
                  let v := eval vm_compute in (Zpos a + Zpos b) in change (Zpos a + Zpos b) with v in H end.
Ltac lit_rng := repeat match goal with H : rng _ _ (Zpos ?a - Zpos ?b) |- _ =>
                  let v := eval vm_compute in (Zpos a - Zpos b) in change (Zpos a - Zpos b) with v in H end.
Definition parked (P : Prop) : Prop := P.
Ltac park H := lazymatch type of H with ?T => change T with (parked T) in H end.
End F_module_dtor.
End AsanOutputAndExit_general.

Module AsanOutputAndExit_general2.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from AsanOutputAndExit (ADriver_iface).
   *)

Module ADriver_iface.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.Riscv.Sem AsanProgDepsAnd2More.AsanProgDeps.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Definition AFUZZ_INIT : Z := 0.
Definition astage_len_sig : { n : nat | Z.of_nat n = 65536 }.
Proof. exists (Z.to_nat 65536). apply Z2Nat.id. apply Z.leb_le. reflexivity. Qed.
Definition ASTAGE_LEN : nat := proj1_sig astage_len_sig.
Lemma ASTAGE_LEN_Z : Z.of_nat ASTAGE_LEN = 65536.
Proof using . ltac2:(PinC.pin_clear []). exact (proj2_sig astage_len_sig). Qed.
Lemma aps_get_set' : forall (s : APS) so, aps_so (aset_so so s) = so. Proof using . ltac2:(PinC.pin_clear []).
  reflexivity. Qed.
Lemma aps_set_set' : forall (s : APS) so so', aset_so so' (aset_so so s) = aset_so so' s. Proof using .
  ltac2:(PinC.pin_clear []). reflexivity. Qed.
Fixpoint rin_ivs (ivs : list (Z * Z)) (a : Z) : Prop :=
    match ivs with [] => False | (lo, hi) :: ivs' => (lo <= a < hi) \/ rin_ivs ivs' a end.
End ADriver_iface.
End AsanOutputAndExit_general2.

Module TreeEq.
(** The laws of [teq] (module Printf_mlib of Common/Printf_piecesAnd4More.v), the equality of interaction trees node by
    node: reflexive, symmetric, transitive, kept by bind, and bind is associative; the same for the computations of the
    models' monad ([mteq]). *)
Import Stdlib.Lists.List.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import StdioAnd5More.Monad.
Import Printf_piecesAnd4More.Printf_mlib.
Import ZArithSel.
Import ITree.

Section Teq.
  Context {node : Type}.
  Lemma teq_refl : forall {A} (t : itree node A), teq t t.
  Proof using node. ltac2:(PinC.pin_clear [@node]). induction t; constructor; auto. Qed.
  Lemma teq_sym : forall {A} (t t' : itree node A), teq t t' -> teq t' t.
  Proof using node. ltac2:(PinC.pin_clear [@node]). intros A t t' H; induction H; constructor; auto. Qed.
  Lemma teq_trans : forall {A} (t1 t2 t3 : itree node A), teq t1 t2 -> teq t2 t3 -> teq t1 t3.
  Proof using node. ltac2:(PinC.pin_clear [@node]).
    intros A t1 t2 t3 H12; revert t3. induction H12 as [r|n k k' Hk IH]; intros t3 H23.
    - exact H23.
    - inversion H23; subst. constructor. intros x. apply IH. auto.
  Qed.
  Lemma teq_bind_cong : forall {A B} (t : itree node A) (f g : A -> itree node B),
    (forall x, teq (f x) (g x)) -> teq (ITree.bind node t f) (ITree.bind node t g).
  Proof using node. ltac2:(PinC.pin_clear [@node]). induction t as [r|n k IH]; intros f g H; cbn; [apply H| constructor;
    intros x; apply IH; exact H]. Qed.
  Lemma teq_bind_assoc : forall {A B C} (t : itree node A) (f : A -> itree node B) (g : B -> itree node C),
    teq (ITree.bind node (ITree.bind node t f) g) (ITree.bind node t (fun x => ITree.bind node (f x) g)).
  Proof using node. ltac2:(PinC.pin_clear [@node]). induction t as [r|n k IH]; intros f g; cbn; [apply teq_refl|
    constructor; intros x; apply IH]. Qed.
End Teq.
Section MTeq.
  Context {St : Type}.
  Local Notation M := (StdioAnd5More.Monad.M St).
  Local Open Scope mspec_scope.
  Definition mteq {A} (c c' : M A) : Prop := forall s, teq (c s) (c' s).
  Lemma mteq_refl : forall {A} (c : M A), mteq c c.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A c s. apply teq_refl. Qed.
  Lemma mteq_sym : forall {A} (c c' : M A), mteq c c' -> mteq c' c.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A c c' H s. apply teq_sym. apply H. Qed.
  Lemma mteq_trans : forall {A} (c1 c2 c3 : M A), mteq c1 c2 -> mteq c2 c3 -> mteq c1 c3.
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A c1 c2 c3 H1 H2 s. eapply teq_trans; [apply H1 | apply H2]. Qed.
  Lemma mteq_assoc : forall {A B C} (a : M A) (b : A -> M B) (k : B -> M C),
    mteq (mbind (mbind a b) k) (mbind a (fun x => mbind (b x) k)).
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A B C a b k s. unfold mbind, ebind.
    eapply teq_trans; [apply teq_bind_assoc|]. apply teq_bind_cong. intros r; destruct r; cbn; apply teq_refl.
  Qed.
  Lemma mteq_cong : forall {A B} (a : M A) (f g : A -> M B),
    (forall x, mteq (f x) (g x)) -> mteq (mbind a f) (mbind a g).
  Proof using St. ltac2:(PinC.pin_clear [@St]).
    intros A B a f g H s. unfold mbind, ebind. apply teq_bind_cong. intros r; destruct r; cbn; first [apply H | apply
      teq_refl].
  Qed.
  Lemma mteq_ret_l : forall {A B} (v : A) (k : A -> M B), mteq (mbind (mret v) k) (k v).
  Proof using St. ltac2:(PinC.pin_clear [@St]). intros A B v k s. apply teq_refl. Qed.
End MTeq.
End TreeEq.

Module P2_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from P2 (P2). *)

Module P2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Prelim StdioAnd5More.Stdio F_fmt_fp_lib MachineSteps_MStateAndPropExec.MState ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Set Suggest Proof Using.
(* zbl closes a goal with no evar and no variable (once intros, subst and the local definitions leave none), or the goal
   False with such a hypothesis, by computing a boolean over the numerals (stdpp's bool_decide); every other goal goes
   to lia. *)
Ltac zbl_b :=
  lazymatch goal with
  | |- False => idtac
  | |- ?g =>
      assert_fails (idtac; has_evar g);
      tryif assert_fails (idtac; match g with context [?x] => is_var x end) then idtac
      else (intros; subst; repeat match goal with x := _ |- _ => subst x end)
  end;
  lazymatch goal with
  | |- False =>
      match goal with
      | H : ?P |- _ =>
          assert_fails (idtac; has_evar P); assert_fails (idtac; match P with context [?x] => is_var x end);
          refine (bool_decide_eq_false_1 P _ H); vm_compute; reflexivity
      end
  | |- ?g =>
      assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end);
      refine (bool_decide_eq_true_1 g _); vm_compute; reflexivity
  end.
Ltac zbl := first [ zbl_b | lia ].
(** List facts for the newline scan of a line-buffered __fwritex (no machine state). *)
Lemma combine_app1 {A B} : forall (l1 : list A) (l2 : list B) a b,
  length l1 = length l2 -> combine (l1 ++ [a]) (l2 ++ [b]) = combine l1 l2 ++ [(a, b)].
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] a b L; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.
Lemma after_last_nl_snoc : forall s c,
  after_last_nl (s ++ [c]) = if c =? 10 then zlength s + 1 else after_last_nl s.
Proof.
  intros s c. unfold after_last_nl. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, map_app. cbn [map].
  rewrite combine_app1 by (rewrite length_map, length_seq; reflexivity).
  rewrite fold_left_app. cbn [fold_left fst snd]. unfold zlength. rewrite Nat.add_0_l. destruct (c =? 10); reflexivity.
Qed.
Lemma after_last_nl_nil : after_last_nl [] = 0.
Proof. reflexivity. Qed.
Lemma after_last_nl_app_nonl : forall s t, ~ In 10 t -> after_last_nl (s ++ t) = after_last_nl s.
Proof.
  intros s t. induction t as [|c t IH] using rev_ind; intros NI.
  - rewrite app_nil_r. reflexivity.
  - rewrite app_assoc, after_last_nl_snoc. rewrite in_app_iff in NI. cbn in NI.
    destruct (Z.eqb_spec c 10); [exfalso; apply NI; right; left; zbl|]. apply IH. intros H; apply NI; left; exact H.
Qed.
Lemma after_last_nl_found : forall s t, ~ In 10 t -> after_last_nl (s ++ 10 :: t) = zlength s + 1.
Proof.
  intros s t NI. change (s ++ 10 :: t) with (s ++ [10] ++ t). rewrite app_assoc, after_last_nl_app_nonl by exact NI.
  rewrite after_last_nl_snoc. rewrite Z.eqb_refl. reflexivity.
Qed.
Lemma after_last_nl_range : forall s, 0 <= after_last_nl s <= zlength s.
Proof.
  induction s as [|c s IH] using rev_ind. { rewrite after_last_nl_nil. unfold zlength. cbn. zbl. }
  rewrite after_last_nl_snoc. unfold zlength in *. rewrite length_app. cbn [length]. destruct (c =? 10); lia.
Qed.
Lemma land8_of_land40 : forall f, Z.land f 40 = 0 -> Z.land f 8 = 0.
Proof.
  intros f H. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 3) as [->|NE].
  - pose proof (f_equal (fun z => Z.testbit z 3) H) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
    change (Z.testbit 8 3) with true. change (Z.testbit 40 3) with true in T. exact T.
  - change 8 with (2^3). rewrite Z.pow2_bits_eqb by zbl. destruct (Z.eqb_spec 3 i); [lia|]. apply Bool.andb_false_r.
Qed.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma zb_to_bytes : forall l, zb l = to_bytes l.
Proof. reflexivity. Qed.
Lemma split_at_znth : forall (cs : list Z) i, 0 <= i < zlength cs ->
  cs = firstn (Z.to_nat i) cs ++ znth cs i :: skipn (Z.to_nat (i + 1)) cs.
Proof.
  intros cs i Hi. unfold zlength in Hi.
  rewrite <- (firstn_skipn (Z.to_nat i) cs) at 1. f_equal.
  replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat by lia. rewrite <- skipn_skipn.
  unfold znth. destruct (Z.ltb_spec i 0); [lia|].
  rewrite <- (Nat.add_0_r (Z.to_nat i)) at 2. rewrite <- (nth_skipn _ cs 0 0%Z).
  destruct (skipn (Z.to_nat i) cs) as [|c rest] eqn:E.
  - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
  - reflexivity.
Qed.
Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof.
  intros e k. apply MachineStepsAndNumberGoals.ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite
    Zminus_mod_idemp_l. reflexivity.
Qed.
End P2.
End P2_general.

Module F_printf_core_common_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   OrigPlain.F_printf_ifaceAnd5More.F_printf_core_common (F_printf_core_common). *)

Module F_printf_core_common.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Arr MemAnd3More.Exec MachineStepsAndNumberGoals.Step
    MachineSteps_MStateAndPropExec.MState
  MemAnd3More.Mem asan_agrees_alloc_forced_only.Lib.Tac F_fmt_fp_lib.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Local Open Scope bv_scope.
Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv iota
  end.
Lemma zb_length : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply length_map. Qed.
Section PrintfCore.
Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
Definition ctx_all : unit :=
    let _ := (ra, q, gp, tp, s0e, s1e, s2e, s3e, s4e, s5e, s6e, s7e, s8e, s9e, s10e, s11e, F, fc0, m0,
              lo, canary, A, fmt, AP, VA, slots, nla, nlt) in tt.
End PrintfCore.
Ltac transport_chunks_of_F_printf_core_common St Fp B BS SINK SFR sink_store segs m a bs :=
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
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
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ apply (sink_store m st a bs) in H; [ | lia | simpl_sizes; slia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
End F_printf_core_common.
End F_printf_core_common_general.

Module AD_main_C_general.
(* 10 modules: definitions, lemmas and tactics that hold no data of the program, from AsanW.AD_diagAnd2More.AD_diag
   (AD_diag); AsanW.AD_diagAnd2More.AD_main_A (AD_main_A); AsanW.AD_diagAnd2More.AD_main_B1 (AD_main_B1);
   AsanW.AD_main_CAndAD_main_D.AD_main_C (AD_main_C); AsanW.F_tlsgaAnd5More.ADriver_iface (ADriver_iface);
   AsanW.AFake_arep1AndAClient_inst.AFake_arep0L (AFake_arep0L); AsanW.FakeCellsAndAFake_iface_data.FakeCells
   (FakeCells);
   BothW.AD_handoff0 (AD_handoff0); BothW.AD_diagAnd2More.AD_main_A (AD_main_A_2); InitB_fin (InitB_fin). *)

Module AD_diag.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu F_fmt_fp_lib StepFAndExecF.ExecF MachineSteps_MStateAndPropExec.MState
    StepFAndExecF.StepF STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
Lemma forall_range_b : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof.
  intros l H. rewrite forallb_forall in H. apply Forall_forall. intros c Hc. specialize (H c Hc).
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
End AD_diag.

Module AD_main_A.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Prelim Spec.Prog RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section A.
Context {rc : runConstT}.
Variables (usp TID : Z).
Variables (argv : list (list byte)).
Hypothesis VARGV : valid_argv argv.
Local Notation argc := (Z.of_nat (length argv)).
Lemma nth_argv_Z : forall i, nth i (argv_Z argv) [] = map bv_unsigned (nth i argv []).
  Proof. intros i. unfold argv_Z. change (@nil Z) with (map bv_unsigned (@nil byte)) at 1. apply map_nth. Qed.
Lemma argc_facts : 1 <= argc <= 1024.
  Proof. destruct VARGV as (A & _). exact A. Qed.
Lemma arg_facts : forall i, Forall (fun c => 0 < c < 256) (map bv_unsigned (nth i argv [])) /\ zlength (map bv_unsigned
  (nth i argv [])) <= 131071.
  Proof using rc usp argv VARGV.
    intros i. destruct VARGV as (_ & _ & LEN & NONUL & _).
    destruct (Nat.lt_ge_cases i (length argv)) as [LT|GE].
    - pose proof (proj1 (Forall_forall _ _) LEN _ (nth_In argv [] LT)) as L1. pose proof (proj1 (Forall_forall _ _) NONUL _ (nth_In argv [] LT)) as N1.
      cbv beta in L1, N1. split.
      + apply Forall_forall. intros c Hc. apply in_map_iff in Hc. destruct Hc as (b & <- & Hb).
        pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R.
        assert (bv_unsigned b <> 0); [| lia]. intros E. apply N1. replace (Z_to_bv 8 0) with b; [exact Hb|].
        apply bv_eq. rewrite E. vm_compute. reflexivity.
      + unfold zlength in *. rewrite length_map. lia.
    - rewrite nth_overflow by lia. cbn. split; [constructor| unfold zlength; cbn; lia].
  Qed.
End A.
End AD_main_A.

Module AD_main_B1.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    StdioAnd5More.Stdio
  STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma str_range : forall s, Forall (fun c => 0 <= c < 256) (str s).
Proof.
  intros s. unfold str. induction (list_ascii_of_string s) as [|a l IH]; cbn; constructor; [| exact IH].
  pose proof (Ascii.N_ascii_bounded a). lia.
Qed.
End AD_main_B1.

Module AD_main_C.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma byte_range : forall b : byte, 0 <= bv_unsigned b < 256.
Proof. intros b. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. Qed.
Definition sx8 (c : Z) : Z := if c <? 128 then c else c - 256.
Lemma land15_mod : forall x, Z.land x 32767 = x mod 32768.
Proof. intros. change 32767 with (Z.ones 15). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_shiftl_small : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.land (Z.shiftl b k) a = 0.
Proof.
  intros a b k Hk Ha. rewrite Z.shiftl_mul_pow2 by lia.
  replace a with (Z.land a (Z.ones k)) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite (Z.land_comm a), Z.land_assoc, Z.land_ones by lia. rewrite Z_mod_mult. apply Z.land_0_l.
Qed.
Lemma lor_shiftl_add : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (Z.shiftl b k) a = a + b * 2^k.
Proof.
  intros a b k Hk Ha. rewrite <- Z.lxor_lor by (apply land_shiftl_small; lia).
  rewrite <- Z.add_nocarry_lxor by (apply land_shiftl_small; lia). rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.
Lemma lor_mul_add : forall a b k, 0 <= k -> 0 <= a < 2^k -> Z.lor (b * 2^k) a = a + b * 2^k.
Proof. intros a b k Hk Ha. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite lor_shiftl_add by lia. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.
Lemma testbit15 : forall c0 c1, 0 <= c0 < 256 -> 0 <= c1 < 256 -> Z.testbit (c0 + c1 * 256) 15 = (128 <=? c1).
Proof.
  intros c0 c1 H0 H1. rewrite Z.testbit_eqb by lia. change (2 ^ 15) with 32768.
  replace ((c0 + c1 * 256) / 32768) with (c1 / 128) by (Z.div_mod_to_equations; nia).
  destruct (Z.leb_spec 128 c1).
  - replace (c1 / 128) with 1 by (Z.div_mod_to_equations; nia). reflexivity.
  - replace (c1 / 128) with 0 by (Z.div_mod_to_equations; nia). reflexivity.
Qed.
End AD_main_C.

Module ADriver_iface.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.Riscv.Sem AsanProgDepsAnd2More.AsanProgDeps.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Lemma aps_set_get' : forall (s : APS), aset_so (aps_so s) s = s. Proof. intros [a b]; reflexivity. Qed.
End ADriver_iface.

Module AFake_arep0L.
Import STRW_memsetAndRunDraw.RunDraw Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia
  Stdlib.Bool.Bool stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu Cells
    RegsEquivAnd2More.Frame.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac xport H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from cells_size csize
  Nat.add length]; lia].
Ltac xportk H MU WM K := eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn [disjoint_from cells_size csize
  Nat.add length]; first [K; lia | lia]].
End AFake_arep0L.

Module FakeCells.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineStepsAndNumberGoals.Step.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac lit_in H :=
  repeat match type of H with
  | context [Z.add ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.add a b) in change (Z.add a b) with v
    in H
  | context [Z.sub ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.sub a b) in change (Z.sub a b) with v
    in H
  | context [Z.mul ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.mul a b) in change (Z.mul a b) with v
    in H
  end.
End FakeCells.

Module AD_handoff0.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StepFAndExecF.ExecF STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma page_base_of_val : forall z, 0 <= z < 2^64 -> bv_unsigned (page_base_of z) = z / 4096 * 4096.
  Proof.
    idtac. intros z Hz. unfold page_base_of, page_size. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|].
    unfold bv_modulus. change (2 ^ Z.of_N 64) with (2^64). Z.div_mod_to_equations. lia.
  Qed.
Section VisRng.
Variables (lz : list (word * word)) (AL : word -> Prop).
Lemma rng_empty : forall b, 0 <= b <= 2^64 -> rng (fp_ok lz AL) b 0.
  Proof. idtac. intros b Hb. apply rng_fp_ok; [lia| lia|]. intros z Hz. lia. Qed.
End VisRng.
End AD_handoff0.

Module AD_main_A_2.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Prelim RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section A.
Context {rc : runConstT}.
Variables (usp TID : Z).
Variables (argv : list (list byte)).
Hypothesis VARGV : valid_argv argv.
Lemma arg_facts : forall i, Forall (fun c => 0 < c < 256) (map bv_unsigned (nth i argv [])) /\ zlength (map bv_unsigned
  (nth i argv [])) <= 131071.
  Proof using rc usp argv VARGV.
    intros i. destruct VARGV as (_ & _ & LEN & NONUL & _).
    destruct (Nat.lt_ge_cases i (length argv)) as [LT|GE].
    - pose proof (proj1 (Forall_forall _ _) LEN _ (nth_In argv [] LT)) as L1. pose proof (proj1 (Forall_forall _ _) NONUL _ (nth_In argv [] LT)) as N1.
      cbv beta in L1, N1. split.
      + apply Forall_forall. intros c Hc. apply in_map_iff in Hc. destruct Hc as (b & <- & Hb).
        pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R.
        assert (bv_unsigned b <> 0); [| lia]. intros E. apply N1. replace (Z_to_bv 8 0) with b; [exact Hb|].
        apply bv_eq. rewrite E. vm_compute. reflexivity.
      + unfold zlength in *. rewrite length_map. lia.
    - rewrite nth_overflow by lia. cbn. split; [constructor| unfold zlength; cbn; lia].
  Qed.
End A.
End AD_main_A_2.

Module InitB_fin.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Cells.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
(* zlib 1.4's inflateInit2_ zeroes the whole state block with memset (combined image: jal __asan_memset with a0 = state,
   a1 = 0, a2 = 7176; 1.3.1 wrote the fields one by one). The 7176 zero bytes as the 1.4 inflate_state cells of
   U2AObj.istate_cells (33 head cells, 168 bytes), the 6992-byte arrays and the 16-byte tail. *)
Definition isz4 : cell := C4 (Z_to_bv 64 0).
Definition isz8 : cell := C8 (Z_to_bv 64 0).
Definition isall0 : list cell :=
  [isz8; isz4; isz4; isz4; isz4; isz4; isz4; isz4; isz4; isz8; isz8; isz8; isz4; isz4; isz4; isz4; isz4; isz4; isz8; isz8;
   isz4; isz4; isz4; isz4; isz8; isz8; isz4; isz4; isz4; isz4; isz4; isz4; isz8;
   CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992)); isz4; isz4; isz4; isz4].
End InitB_fin.
End AD_main_C_general.

Module SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5 (PCore5). *)

Module PCore5.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StepFAndExecF.ExecF.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Set Suggest Proof Using.
Import MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem.
Ltac the_mi k := lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) => match goal with M : mem_inv _ m |- _
    => k M end end.
End PCore5.
End SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5_general.
