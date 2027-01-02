(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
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
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/StdioFiles.v (lines 16-18, 20-25, 27-32, 34-48, 50-52, 58, 60-71, 73-92: z64, RTP, GLOBALS_TOP, file_cells, RSTDOUT and 9 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_syscalls.v (lines 206-207: got_ssp, ssp_guard); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Exit.v (lines 18, 116-117, 119-143: rsegs, exit_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Startup_A.v (line 25: RTD); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_atexit.v (lines 18, 20, 23-26, 32-35, 37-40, 42: mem, PATX_CALL, PAEF_GUARD, PAEF_INCB, PATX and 3 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Startup.v (lines 22, 25, 28-30, 32-33, 37-38, 40-89, 112-114, 116, 118, 120-124, 127, 153, 155-158: rsegs, pentry, usp0, pcrt_written, pimg and 8 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Startup_B.v (lines 151-152: canary_bytes, canary_of); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Harness_iface.v (lines 20, 22-23, 26, 28, 30-31, 37-50, 52-71: mem, PFUZZ_ENTRY, HARNESS_STACK, harness_cells, stderr_file0 and 2 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_iface.v (lines 24, 74-78: rclient_range with its section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RDriver_iface.v (lines 22, 24, 27, 30, 32-34, 37, 40-63, 67-69, 71-78, 108-111, 113-114, 116-117, 119-121, 139-152, 154-172: mem, PEXIT, PTARGET_RUN, PFUZZ_INIT, PGOT_FUZZ_INIT and 11 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PImg.v (line 107: PREAD_STAGE), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; MallocCtrl Required here, which it loaded through MallocBlocks, MallocHINV, MallocRep and malloc_c before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 14 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and Lib/ZBridge.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 15 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 10 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_2.v, SHA-256
   200f5d3aa9070548f1e903911f0dfe3b4059adf4fcba107717a1f83f2fcd80aa and
   projects/zlib/checksum_fuzzer/proofs/lib/Prog/driver_c.v, SHA-256
   d83083633fb4ce0addd23c192bad3052bba673065eb2aac7aa926cf7d758dc70 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Harness_iface.v, SHA-256
   f422ea3f6e1cc99b5c3dfdb0becc9c3e0f5bf2e55ad1d77282c9d566618dd6f7 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_iface.v, SHA-256
   d32a8593055a47be0062787732c759f16a9d271c7ad2c3dd22ddb3c843a9ad88 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/Malloc_fp.v, SHA-256
   212dab54089a8d2f0713f4faa16eab1005ae27d896d67318ac3166803cdef5de and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/ASlot_W9.v, SHA-256
   4293be4ef52e0b2a1bd783ab6dace61fb7ea1a3eb235f727bea2cb60e21704f5; 5 files joined in one, each a module with its old
   name; items without data of ck/C8_2.v; items without data of Prog/driver_c.v; items without data of
   asan_agrees_alloc_forced_only/OrigPlain/RMalloc_iface.v; items without data of
   asan_agrees_alloc_forced_only/Malloc/Malloc_fp.v; items without data of
   asan_agrees_alloc_forced_only/Malloc/ASlot_W9.v. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C8_2_general2And4More.v, SHA-256
   d995e1c91e250847b38df31eb4d6f8993f9cf8d9ac7022c0e872a8d073cef89d; 4 modules of that file joined in this one; items
   that other files hold now left out; loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/driver_c_generalAnd3More.v, SHA-256
   fcd6378a415d2d8311c5ae1d5a68174429d3810cc771142894394356d6bc593d; with the module paths of this target. *)
(* 4 modules, each named after the file that it was; other files name them driver_c_generalAnd3More.<module>:
   driver_c_general, RMalloc_iface_general, Malloc_fp_general, ASlot_W9_general. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.MemImageType LinuxProcessSem.RiscvSemantics
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.Sys.Fs.Namei LinuxProcessSem.StackLayout LinuxProcessSem.Specs.
From stdpp Require gmap.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module driver_c_general.
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from driver_c (driver, driver_2). *)

Module driver.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.MemImageType Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List
  Stdlib.micromega.Lia Stdlib.Bool.Bool LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Specs stdpp.gmap Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope bv_scope.
Local Open Scope bv_scope.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Local Open Scope bv_scope.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Definition HARNESS_STACK : Z := 16384.
End driver.

Module driver_2.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.MemImageType Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List
  Stdlib.micromega.Lia Stdlib.Bool.Bool LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Specs stdpp.gmap Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope bv_scope.
Local Open Scope bv_scope.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Local Open Scope bv_scope.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Local Open Scope Z_scope.
Definition PFUZZ_INIT : Z := 0.
End driver_2.
End driver_c_general.

Module RMalloc_iface_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from
   OrigPlain.RF_ntf_EAnd4More.RMalloc_iface (RMalloc_iface). *)

Module RMalloc_iface.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition RMALLOC_STACK : Z := 8192.
Definition RFREE_STACK : Z := 8192.
End RMalloc_iface.
End RMalloc_iface_general.

Module Malloc_fp_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from Malloc_fp (Malloc_fp). *)

Module Malloc_fp.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MallocAnd3More.Malloc.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition grp_hdr_cov (st : mstate) (rid : N) (off : Z) : Prop :=
  exists b gh, (s_groups st) !! b = Some gh /\ fst b = rid /\ snd b <= off < snd b + 12.
Record mrel (st st' : mstate) : Prop := mkMREL {
  mrel_regions : forall rid r, (s_regions st) !! rid = Some r ->
     exists r', (s_regions st') !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r';
  mrel_next : (s_next_rid st <= s_next_rid st')%N;
  mrel_reserved : s_reserved st' = s_reserved st
}.
End Malloc_fp.
End Malloc_fp_general.

Module ASlot_W9_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from ASlot_W9 (ASlot_W9). *)

Module ASlot_W9.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MallocAnd3More.Malloc.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Lemma active_upd_meta g f st i : active (upd_meta g f st) i = active st i.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
End ASlot_W9.
End ASlot_W9_general.
