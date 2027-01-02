(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: AdlAGlue.v (release lines 13-14, 16-22,
   25-32, 34-43, 45-54, 59-60, 63-64, 66-67, 69-70, 72-73, 75-79, 81-84, 86-87, 90-96, 98-104, 129-130, 132-134,
   136-137, 139-140, 142-143, 145-170, 172-176, 179-180, 182-186, 188, 190-191, 193-198, 200-201, 203-205, 207-213,
   215-216, 218-219, 221-223, 225-235, 237-242, 244-248), CrcAGlue.v (release lines 14-15, 17-18, 23-24, 26-27, 29-30,
   32-33, 43-44, 52-56, 58-59, 61-68, 70-74, 84-91, 93-94, 97-103, 105-108, 110-116, 118-124, 189-198, 206-215, 217-226,
   281, 283-284, 286-287, 308-312, 424-425, 427-437, 439-444, 450-458, 460-461, 463-464, 466-471), CrcAMirror.v (release
   lines 13, 15-22, 24, 26-32, 34-35, 37-39, 41-48, 51-54, 56-60, 62-67, 69-79, 81-85, 88-95, 97-106, 108-121, 123-124,
   126-127, 129-137, 142-143, 145-146, 148-149, 151-152, 154-161, 163, 165-166, 168-169, 172, 174-175, 177, 179,
   185-186, 188-189, 191-196, 198-202, 204-214, 216-217, 219-223, 226-229, 231-234, 245-246, 248-249, 251-262, 269-270,
   272-273, 275-276, 278-279, 281-282, 284-286, 289-296, 298-312), CrcATac.v (release lines 44-47), FuzzAGlue.v (release
   lines 11-12, 14-16, 18-19, 21-22, 24-27, 29-30, 32-33, 35-41, 43-51, 53-54, 56-62, 64-65, 67-68, 70-71, 73-76, 78-81,
   83-88); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/: WStr.v (release lines 49-55,
   57-65, 67-75, 77-81); projects/zlib/checksum_fuzzer/proofs/lib/zshared/: MemchrPShared.v (not in the release; that
   file was made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_memchr.v (lines
   16-333) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module leaves out 12 sentences of MemchrPShared.v
   (memchr_zimg and memchr_c_w and their proofs) and 2 of its Require or Import sentences), IsnPShared.v, sha256
   b96cedc99dc8391f8b5f10d04fb9be849e8107fc61f0ef1ad1f678e1adba3d67 (not in the release; in iprem, unland, BND_ok, LE,
   LC, SBND_ok, SE, SC, SJ and strnlen_i_body, a goal of numerals alone is closed by a boolean computation, zg5, not
   lia, as in that version; that file was made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: I_strnlen.v (lines 17-620) and
   RtCells.v (lines 21-23, 25-27) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module leaves out 1 Require or
   Import sentence of IsnPShared.v), PopPShared.v, sha256
   9c920dfd1b64bf1cfec921f22868f8b8fffbb35dff926c19d06e15a594c7803f (not in the release; that file was made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_apopulate.v (lines 20-1152), ARep.v
   (lines 63-66, 228-229), F_apoison.v (lines 20-28, 42-49, 133-145), F_ammap.v (lines 26-44, 91-108), F_aensure.v
   (lines 71-79, 81-82, 103-122, 127-157), ARepFrame.v (lines 163-164, 177-178, 191-192, 203-205, 258-259, 446-447,
   455), ARepKit.v (lines 81-82) and F_aalloc3.v (lines 25-43) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this
   module has, more than PopPShared.v, 4 Local redefinitions that set the tactic hooks zs_idioms, zs_idioms_in, zs_wrap
   and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C78.v;
   this module has 4 Require or Import sentences in place of 2 of PopPShared.v's); in a module SymLia, a copy of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymLia.v, sha256
   dc3408c8f9cef8c1ae10fc953cdd917ead885f77dbca163f98430cd4a99fc7ab (not in the release; that file holds LiaTuning's
   relevance pruning zify_prune_relevant without its guard, so that section hypotheses are pruned as local ones are, and
   was made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/LiaTuning.v (lines 471-490:
   rv4_ids, with its guard false and its result split into local and section hypotheses, as zs_ids; line 492: rv_prune0,
   as zs_prune, which clears the section hypotheses that it selects too, and only the local ones when clearing them all
   fails; line 493: zify_prune_relevant, as zify_prune_relevant_s) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; apart
   from leaving out SymLia.v's licence and Modified-by comments (its lines 1-7), this module differs from SymLia.v in
   two lines: its Set Default Proof Mode line has #[global], as LiaTuning.v line 9 has, where SymLia.v has #[export],
   and its first comment line calls it SymLia, not SymLia.v); the modules Defaults_Step and Defaults_ZBridge hold copies
   of the release bodies of tactic hooks, each renamed with _default, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Step.v (lines 251-257, 620-635, 637-661,
   663-667, 768-790) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ZBridge.v (lines
   313-328), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; each of these modules also has a Require of ZArithSel and a
   Require Import of the file it copies from; in the 6 modules made from release files, these sentences that the release
   texts do not have: 8 Local redefinitions of lia, lia3 and tlia that first run the hypothesis selection of ZArithSel
   (a Require of ZArithSel in all 6 modules); 12 Local redefinitions that set lia,
   zify_internal_to_euclidean_division_equations and zify_pre_hook to bodies that the standard library gives them; 7
   Local redefinitions that set the tactic hooks is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store,
   mem_after_store_opt, step_core and transport_chunks back to their release bodies, copied (renamed with _default) in
   the Defaults_ modules of ck/C78.v; 2 other Local redefinitions, of solve_load and zstep, each with the body that a
   release file gives that tactic, but with names in each body written with a longer module path in front (for example
   solve_load_base as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base);
   in those modules, besides the Requires of ZArithSel, 2 Require, Import and Export sentences that the release texts do
   not have (2 Import sentences of modules of the merged ck/ files (for example Import C78.CrcAGlue)), in place of 2 of
   theirs; besides the cited lines, the modules with cited lines copy word for word these lines of the same release
   files (each release line counted once): 69 lines of Require and Import sentences; 10 lines of Set and Unset
   sentences; 11 lines of Open Scope sentences; and 31 lines of Ltac definitions and Ltac redefinitions; outside the
   cited lines, the modules with cited lines hold 14 release lines whose only change is white space (line breaks or
   indentation). *)
(* Modified by Theorem Labs, 2026-12: 21 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before; 1 of them is in each of the modules MemchrPShared, IsnPShared and
   PopPShared; 1 of them is in a module made from release files (the release text does not have it); the
   module MemchrPShared leaves out 13 of the 14 Local redefinitions that this change adds to
   zshared/MemchrPShared.v (this file has the same 13 at its top level, before that module). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the disjointness goals of pop_map_spec use lia_d1 of that
   file, which first gives lia at most one "or" hypothesis, after its d1_flat has split the "and" hypotheses. *)
(* Modified by Theorem Labs, 2026-12: the local redefinition of Step.slia runs its body directly, without gdisp, as the
   body does more than lia; the module SymLia, its Import and the local redefinition of zify_prune_relevant that used it
   are removed, as no lia runs them now; 2 comments are removed. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C78.v, SHA-256
   421ccacc85a2fee66c10334d9805fb367fb471cd4d49eb43edfdde4708f2242e; the lists of instruction words of its source; names
   of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C78Code.v, SHA-256
   e9a11c1eb090888590b853328c0aa498e172372bb4e44abd2dc430d825bf4e2d; with the module paths of this target. *)
(** The instructions of the functions that C78.v walks, once for every build: the words that do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition memchr_items (d_88 d_96 : Z) : list item := [IW 0x0ff5f593; IW 0x00757693; IW 0x00c03733; IW 0x02068c63; IW
  0x02060a63; IW 0x00150793; IW 0x00100813;
  IW 0x00054703; IW 0x00060693; IW 0x06b70e63; IW 0x00150513; IW 0xfff68613; IW 0x0077f893; IW 0x00c03733;
  IW 0x00088663; IW 0x00178793; IW 0xfd069ee3; IW 0x06070863; IW 0x00054683; IW 0x04b68663; IW 0x00800693;
  IW 0x04d66263; IA 13 d_88; IL (load_word 3 13 13) d_88 4; IA 14 d_96; IL (load_word 3 14 14) d_96 4;
  IW 0x00168793; IW 0x02f587b3; IW 0x00700813; IW 0x00053883; IW 0x00f8c8b3; IW 0x411682b3; IW 0x0112e8b3;
  IW 0x00e8f8b3; IW 0x02e89a63; IW 0xff860613; IW 0x00850513; IW 0xfec860e3; IW 0x00060693; IW 0x00060c63;
  IW 0x00054603; IW 0x00b60a63; IW 0xfff68693; IW 0x00150513; IW 0xfe0698e3; IW 0x00000513; IW 0x00008067;
  IW 0x00060693; IW 0x00054603; IW 0xfeb612e3; IW 0xff1ff06f].

Definition __interceptor_memchr_items (s__ZN6__asan10AsanInitedEv s__ZN6__asan18TryAsanInitFromRtlEv d_64 d_128
  s__ZN11__sanitizer15internal_memchrEPKvim c_340 d_348 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
  d_512 s__ZN6__asan23IsInterceptorSuppressedEPKc c_536 c_632 d_664 s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z) :
  list item := [IW 0x81010113; IW 0x7e113423; IW 0x7e813023; IW 0x7c913c23; IW 0x7d213823; IW 0x7d313423; IW 0x7d413023;
  IW 0x7b513c23; IW 0x7f010413; IW 0xfa010113; IW 0x00060493; IW 0x00058993; IW 0x00050913;
  IJ 1 s__ZN6__asan10AsanInitedEv; IW 0x0a050663; IJ 1 s__ZN6__asan18TryAsanInitFromRtlEv; IA 11 d_64;
  IL (load_word 3 13 11) d_64 4; IW 0x00050a13; IW 0x00090513; IW 0x00098593; IW 0x00048613; IW 0x000680e7;
  IW 0x060a0063; IW 0x0a051c63; IW 0xfff94593; IW 0x80040a13; IW 0xfb0a0a13; IW 0x0c95e063; IW 0xfbf48593;
  IW 0xfbf00613; IW 0x12b67663; IA 11 d_128; IL (load_word 3 11 11) d_128 4; IW 0x009906b3; IW 0x0005b603;
  IW 0x00395593; IW 0xfff68693; IW 0x0036d713; IW 0x00b605b3; IW 0x00e60633; IW 0xff85f713; IW 0xff867793;
  IW 0x00073703; IW 0x0007b783; IW 0x00e7e733; IW 0x0e071c63; IW 0x06010113; IW 0x7e813083; IW 0x7e013403;
  IW 0x7d813483; IW 0x7d013903; IW 0x7c813983; IW 0x7c013a03; IW 0x7b813a83; IW 0x7f010113; IW 0x00008067;
  IW 0x00090513; IW 0x00098593; IW 0x00048613; IW 0x06010113; IW 0x7e813083; IW 0x7e013403; IW 0x7d813483;
  IW 0x7d013903; IW 0x7c813983; IW 0x7c013a03; IW 0x7b813a83; IW 0x7f010113;
  IJ 0 s__ZN11__sanitizer15internal_memchrEPKvim; IW 0x412504b3; IW 0x00148493; IW 0xfff94593; IW 0x80040a13;
  IW 0xfb0a0a13; IW 0xf495f4e3; IW 0x80040593; IW 0xfc058593; IW 0x80040613; IW 0xfb060613; IW 0x7ff60a93;
  IW 0x000ab4a3; IW 0x00ba3023; IW 0x000a3423; IW 0x00050993; IJ 1 c_340; IW 0x00050593; IA 10 d_348;
  IL (load_word 3 10 10) d_348 4; IW 0x02154703; IW 0x008ab4a3; IW 0x80040513; IW 0xfb050513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040613;
  IW 0xfb060613; IW 0x00090513; IW 0x00048593;
  IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0x00098513;
  IW 0xfbf48593; IW 0xfbf00613; IW 0xecb66ee3; IW 0x02049e63; IW 0xf11ff06f; IW 0x00060703; IW 0x0076f693;
  IW 0x00e037b3; IW 0x00e6a6b3; IW 0x0016c693; IW 0x00d7f6b3; IW 0x00c5fa63; IW 0x0005c703; IW 0x00158593;
  IW 0x00d766b3; IW 0xfec59ae3; IW 0x0ff6f593; IW 0xec058ee3; IW 0x00050a93; IW 0x00090513; IW 0x00048593;
  IJ 1 s___asan_region_is_poisoned; IW 0x00050913; IW 0x000a8513; IW 0xec0900e3; IA 10 d_512;
  IL (addi_word 10 10) d_512 4; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x00050593; IW 0x000a8513;
  IW 0xea0594e3; IJ 1 c_536; IW 0x06050a63; IW 0x80040513; IW 0xfc050513; IW 0x80040593; IW 0xfb058593;
  IW 0x7ff58993; IW 0x0009b4a3; IW 0x00aa3023; IW 0x000a3423; IJ 1 c_340; IW 0x00050593; IA 10 d_348;
  IL (load_word 3 10 10) d_348 4; IW 0x02154703; IW 0x0089b4a3; IW 0x80040513; IW 0xfb050513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
  IW 0xfb050513; IJ 1 c_632; IW 0x00050593; IW 0x00040993; IW 0x000a8513; IW 0xe2059ae3; IW 0x0080006f;
  IW 0x00040993; IJ 1 c_340; IA 11 d_664; IL (load_word 3 11 11) d_664 4; IW 0x00ba3023; IW 0x80040613;
  IW 0xfb060613; IW 0x00098593; IW 0x00090693; IW 0x00000713; IW 0x00048793; IW 0x00000813; IW 0x00000893;
  IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x000a8513; IW 0xdf1ff06f].

Definition __interceptor_strnlen_items (s__ZN6__asan18TryAsanInitFromRtlEv d_56 d_84 d_136 c_296
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
  d_460 s__ZN6__asan23IsInterceptorSuppressedEPKc c_484 c_572 d_604 s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z) :
  list item := [IW 0x81010113; IW 0x7e113423; IW 0x7e813023; IW 0x7c913c23; IW 0x7d213823; IW 0x7d313423; IW 0x7d413023;
  IW 0x7b513c23; IW 0x7b613823; IW 0x7f010413; IW 0xf9010113; IW 0x00058993; IW 0x00050913;
  IJ 1 s__ZN6__asan18TryAsanInitFromRtlEv; IA 11 d_56; IL (load_word 3 12 11) d_56 4; IW 0x00050493;
  IW 0x00090513; IW 0x00098593; IW 0x000600e7; IW 0x06048a63; IA 11 d_84; IL (load_word 3 21 11) d_84 4;
  IW 0x0fbac583; IW 0x06058263; IW 0x00150493; IW 0x0934f463; IW 0xfff94593; IW 0x80040a13; IW 0xfa8a0a13;
  IW 0x0895e663; IW 0xfbf48593; IW 0xfbf00613; IW 0x0eb67863; IA 11 d_136; IL (load_word 3 11 11) d_136 4;
  IW 0x009906b3; IW 0x0005b603; IW 0x00395593; IW 0xfff68693; IW 0x0036d713; IW 0x00b605b3; IW 0x00e60633;
  IW 0xff85f713; IW 0xff867793; IW 0x00073703; IW 0x0007b783; IW 0x00e7e733; IW 0x0a071e63; IW 0x07010113;
  IW 0x7e813083; IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983; IW 0x7c013a03; IW 0x7b813a83;
  IW 0x7b013b03; IW 0x7f010113; IW 0x00008067; IW 0x00098493; IW 0xfff94593; IW 0x80040a13; IW 0xfa8a0a13;
  IW 0xf735fee3; IW 0x80040593; IW 0xfb858593; IW 0x80040613; IW 0xfa860613; IW 0x7ff60b13; IW 0x000b34a3;
  IW 0x00ba3023; IW 0x000a3423; IW 0x00050993; IJ 1 c_296; IW 0x00050593; IW 0x021ac703; IW 0x008b34a3;
  IW 0x80040513; IW 0xfa850513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
  IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040613; IW 0xfa860613; IW 0x00090513;
  IW 0x00048593; IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
  IW 0x00098513; IW 0xfbf48593; IW 0xfbf00613; IW 0xf0b66ce3; IW 0x02049e63; IW 0xf4dff06f; IW 0x00060703;
  IW 0x0076f693; IW 0x00e037b3; IW 0x00e6a6b3; IW 0x0016c693; IW 0x00d7f6b3; IW 0x00c5fa63; IW 0x0005c703;
  IW 0x00158593; IW 0x00d766b3; IW 0xfec59ae3; IW 0x0ff6f593; IW 0xf0058ce3; IW 0x00050b13; IW 0x00090513;
  IW 0x00048593; IJ 1 s___asan_region_is_poisoned; IW 0x00050913; IW 0x000b0513; IW 0xee090ee3; IA 10 d_460;
  IL (addi_word 10 10) d_460 4; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x00050593; IW 0x000b0513;
  IW 0xee0592e3; IJ 1 c_484; IW 0x06050663; IW 0x80040513; IW 0xfb850513; IW 0x80040593; IW 0xfa858593;
  IW 0x7ff58993; IW 0x0009b4a3; IW 0x00aa3023; IW 0x000a3423; IJ 1 c_296; IW 0x00050593; IW 0x021ac703;
  IW 0x0089b4a3; IW 0x80040513; IW 0xfa850513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
  IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513; IW 0xfa850513; IJ 1 c_572;
  IW 0x00050593; IW 0x00040993; IW 0x000b0513; IW 0xe6059ce3; IW 0x0080006f; IW 0x00040993; IJ 1 c_296;
  IA 11 d_604; IL (load_word 3 11 11) d_604 4; IW 0x00ba3023; IW 0x80040613; IW 0xfa860613; IW 0x00098593;
  IW 0x00090693; IW 0x00000713; IW 0x00048793; IW 0x00000813; IW 0x00000893;
  IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x000b0513; IW 0xe35ff06f].

Definition strnlen_items (c_32 : Z) : list item := [IW 0xfe010113; IW 0x00113c23; IW 0x00813823; IW 0x00913423; IW
  0x00058413; IW 0x00050493; IW 0x00000593;
  IW 0x00040613; IJ 1 c_32; IW 0x00050463; IW 0x40950433; IW 0x00040513; IW 0x01813083; IW 0x01013403;
  IW 0x00813483; IW 0x02010113; IW 0x00008067].

Definition memchr_thunk_items (c_0 : Z) : list item := [IJ 0 c_0].

Definition
  _ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_items (d_264 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm s__ZN11__sanitizer17MonotonicNanoTimeEv d_664 d_668 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_692 d_712 d_732 s__ZN11__sanitizer6PrintfEPKcz d_780 d_848 : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
  IW 0x01513423; IW 0x01613023; IW 0x00068413; IW 0x00058493; IW 0x02053903; IW 0x01f00693; IW 0x02061593;
  IW 0x20d60263; IW 0x01000693; IW 0x02c6e263; IW 0x00561a93; IW 0x02043683; IW 0x03043a03; IW 0x02ea89b3;
  IW 0x013689b3; IW 0x00b90933; IW 0x053a6263; IW 0x1140006f; IW 0xff060693; IW 0x20000793; IW 0x03f61813;
  IW 0x0016d693; IW 0x00d79ab3; IW 0x001ad693; IW 0x43f85793; IW 0x00d7f6b3; IW 0x01568ab3; IW 0x02043683;
  IW 0x03043a03; IW 0x02ea89b3; IW 0x013689b3; IW 0x00b90933; IW 0x0d3a7c63; IW 0x1a0a0e63; IW 0xfffa4593;
  IW 0xfffc06b7; IW 0x00b985b3; IW 0x000409b7; IW 0x00d5f5b3; IW 0x03843683; IW 0x013589b3; IW 0x00700593;
  IW 0x01d59593; IW 0x014686b3; IW 0x013686b3; IW 0x00158593; IW 0x1ab6fa63; IW 0x03854583; IW 0x012a0a33;
  IW 0x02058463; IW 0x02053603; IW 0x00000593; IW 0x12ca6263; IW 0x013a0a33; IW 0x00100693; IW 0x02569693;
  IW 0x00d60633; IW 0x05467e63; IW 0x10c0006f; IA 11 d_264; IL (addi_word 13 11) d_264 4; IW 0x00050b13;
  IW 0x000a0593; IW 0x00098613; IJ 1 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; IW 0x16050863;
  IW 0x00050713; IW 0x1eaa1063; IW 0x0fa00613; IW 0x000a0513; IW 0x00098593; IJ 1 s__ZN6__asan12PoisonShadowEmmh;
  IJ 1 s__ZN6__asan21GetCurrentThreadStatsEv; IW 0x04853583; IW 0x05053603; IW 0x00158593; IW 0x01360633;
  IW 0x04b53423; IW 0x04c53823; IW 0x000b0513; IW 0x01848493; IW 0x0134b02f; IW 0x03043a03; IW 0x02043683;
  IW 0x013a0a33; IW 0x03443823; IW 0x01043483; IW 0x40da0a33; IW 0x035a59b3; IW 0x013484b3; IW 0x00040593;
  IW 0x00090613; IW 0x00048693;
  IJ 1 s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  IW 0x0e050e63; IW 0x02043683; IW 0x055a6063; IW 0x00000513; IW 0x00700593; IW 0x01d59593; IW 0x00b905b3;
  IW 0x00249493; IW 0x009585b3; IW 0x00068613; IW 0x00465713; IW 0xfff54793; IW 0x00150513; IW 0x00279793;
  IW 0x00f587b3; IW 0x00e7a023; IW 0x01560633; IW 0xff3562e3; IW 0x01043503; IW 0x035985b3; IW 0x03043703;
  IW 0x00b686b3; IW 0x01350533; IW 0x00a43823; IW 0x02d43023; IW 0x0ad76063; IW 0x02843683; IW 0x03843703;
  IW 0x0ad76663; IW 0x04040223; IW 0x00100593; IW 0x00058513; IW 0x03813083; IW 0x03013403; IW 0x02813483;
  IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x00013b03; IW 0x04010113; IW 0x00008067;
  IW 0x04000a93; IW 0x02043683; IW 0x03043a03; IW 0x02ea89b3; IW 0x013689b3; IW 0x00b90933; IW 0xe53a66e3;
  IW 0xf1dff06f; IW 0x02852583; IW 0x0c05c263; IW 0x00050b13; IW 0x00060a13;
  IJ 1 s__ZN11__sanitizer17MonotonicNanoTimeEv; IW 0x000a0613; IW 0x03043a03; IW 0x00050593; IW 0x000b0513;
  IW 0x06b43423; IW 0xe21ff06f; IW 0x04444503; IW 0x02050e63; IW 0x00000593; IW 0xf7dff06f; IA 10 d_664;
  IA 11 d_668; IL (addi_word 10 10) d_664 8; IL (addi_word 12 11) d_668 8; IW 0x35400593;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_664; IA 11 d_692; IL (addi_word 10 10) d_664 8;
  IL (addi_word 12 11) d_692 8; IW 0x35600593; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_712;
  IL (load_word 3 10 10) d_712 4; IW 0x00053583; IW 0x00100513; IW 0x04a40223; IA 10 d_732;
  IL (addi_word 10 10) d_732 4; IW 0x00060413; IJ 1 s__ZN11__sanitizer6PrintfEPKcz; IW 0x00040613; IW 0x01f00513;
  IW 0x06a40a63; IW 0x01000513; IW 0x02c56863; IW 0x00561693; IW 0x04c0006f; IA 10 d_664; IA 11 d_780;
  IL (addi_word 10 10) d_664 8; IL (addi_word 12 11) d_780 8; IW 0x2d400593; IW 0x000a0693;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00000a13; IW 0xd7dff06f; IW 0xff060513; IW 0x20000593;
  IW 0x03f61693; IW 0x00155513; IW 0x00a59533; IW 0x00155593; IW 0x43f6d693; IW 0x00b6f5b3; IW 0x00a586b3;
  IA 10 d_848; IL (addi_word 10 10) d_848 4; IW 0x000015b7; IJ 1 s__ZN11__sanitizer6PrintfEPKcz; IW 0x00000593;
  IW 0xeadff06f; IW 0x04000693; IW 0xfe5ff06f].
