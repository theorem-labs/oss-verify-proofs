(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: ABase.v (release lines 44-47, 79-84,
   87, 109, 135-151, 153-170; 3 names not in the release; addresses written as Symbols names), ADepot.v (release lines
   17-27, 29-31, 36-59, 70-78, 80-86, 90, 92-94, 96-104, 115-116, 118-125, 127-131, 133-136, 138-149, 151-161, 163-176,
   178-191, 193-200, 203-211, 213-219, 221-231, 233-288, 290-295, 297-305, 307-313, 315-316, 318-328, 330-333, 335-336,
   338-361; addresses written as Symbols names), ADepot_tabscan.v (release lines 21-28, 30-46, 49-51, 54-55, 57-58,
   60-68), AKitQ.v (release lines 29-58, 60-72, 75-88, 90-102, 105-110, 117-141, 143-146, 148-149, 151-152), AQConst.v
   (release lines 13-17, 19-24, 27, 29-43; addresses written as Symbols names), ARep.v (its Require, Import, Unset and
   Open Scope lines only), AFrameD.v (release lines 18-19, 21-26, 28-34, 36-44, 52-64, 66-78, 80-82), AHeapP.v (release
   lines 36-37, 39-45, 47-49, 51-52, 54-69, 71-88, 90-104, 106-115, 117-126, 128-134, 136-149, 151-152, 184-185),
   ARefill_iface.v (release lines 20-29, 31-35, 37-38, 42-43, 45-48, 51-58, 61-75, 77-93; addresses written as Symbols
   names), ARepQ.v (release lines 20, 22-26, 39-43, 45-47, 50-56, 58-64, 66-69, 71-73, 75-78, 81-85, 87-91, 96-104,
   106-109, 111-117, 119-120, 122), AFreeGeo.v (release lines 28-47, 49-56, 58-67, 70-82, 84-91, 93-97, 112-120,
   122-134), ARepQP.v (release lines 18-19, 21-26, 28-38, 40-55, 57-63, 65-70, 73-81, 83-85, 92-101, 103-113, 115-122,
   124-134, 136-142, 145-150, 152-198), AFreeRep.v (release lines 18-25, 27-35, 39, 43-47, 49-54, 56-66, 68-78, 80-81,
   83-87, 89-95, 97-105, 110-112, 116-120, 122-127, 129-133, 135-145, 147-157, 159-169, 171-172, 174-183, 185-191,
   193-200, 202-242, 247-250, 256-257, 259-268, 270-287, 289-292, 294-335, 338-339, 341-362, 364-416, 426-451, 453-477,
   479-512, 514-523, 526-556, 558-563, 565-574, 576-586, 588-597, 605-619, 621-624, 628-647), AFreeStoreK.v (release
   lines 20-25, 27-35, 55-66, 78-82, 84-86, 88-90, 92-95, 97-102, 104-109, 111-118, 120-124, 132-152, 154-173, 176-182;
   addresses written as Symbols names), F_aalloc_s.v (release lines 19-25, 27-50, 52-75, 77-89, 91-102, 104-119,
   121-146; 6 names not in the release; addresses written as Symbols names), F_acache.v (release lines 25-26, 29-39),
   F_acache2.v (release lines 24-25, 28-38; addresses written as Symbols names), F_acache3.v (release lines 19-20,
   38-42, 50-55, 62-68, 71-80, 82-89, 91-106), F_acache4.v (release lines 24-25, 28-104, 106-155, 157-207; 1 name not in
   the release; addresses written as Symbols names), F_aclass2.v (release lines 20-36), F_adepot1.v (release lines
   28-34, 40-41, 52, 54-89, 91-105, 109-115, 117-135, 137-150, 187-193, 195-217, 266-277, 279-387, 401-438, 459-461,
   463-500; addresses written as Symbols names), F_adepot.v (release lines 31-44, 46-57, 84-86, 89-135, 167, 169-347,
   350-351, 353; addresses written as Symbols names), F_aunwind.v (release lines 26-37, 39-70, 365-366, 369-380,
   382-462; 9 names not in the release; addresses written as Symbols names), F_aalloc1.v (release lines 25, 27-60,
   62-85, 87-93), F_aalloc1b.v (release lines 25-40, 42-114), F_aunwind2.v (release lines 27-28, 76-152; 9 names not in
   the release), F_extenddftf2.v (release lines 29-34, 42-93; 1 name not in the release), F_memset.v (release lines
   43-50, 187-200; 1 name not in the release; addresses written as Symbols names), F_apoison.v (release lines 30-40,
   42-49, 133-164; 1 name not in the release; addresses written as Symbols names); the modules Defaults_ShadowTac,
   Defaults_Step, Defaults_Tac and Defaults_ZBridge hold copies of the release bodies of tactic hooks, each renamed with
   _default, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ShadowTac.v (line 52),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Step.v (lines 251-257, 426-440, 620-635,
   637-661, 663-667, 768-790), projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Tac.v (lines
   904-907) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ZBridge.v (lines 313-328), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; each of these modules also has a Require of ZArithSel and a Require
   Import of the file it copies from; in the 29 modules made from release files, these sentences that the release texts
   do not have: 75 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis
   selection of ZArithSel (a Require of ZArithSel in 25 of the 29 modules); 8 Local redefinitions that set the tactic
   hooks zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in
   the Defaults_ modules of ck/C7_1.v; Proof using lines on 243 lemmas, each followed by ltac2:(PinC.pin_clear [...]),
   which clears from the proof's context the section variables that its list does not name, but not one that the goal
   depends on, nor a section Let whose hypotheses all stay; in those modules, besides the Requires of ZArithSel, 146
   Require, Import and Export sentences that the release texts do not have (56 Import sentences of modules of the merged
   ck/ files (for example Import C7_1.ABase); 47 release sentences with some of their names only; 14 Requires of
   lib/Symbols.v; 29 others (for example From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes)),
   in place of 21 of theirs; in the 29 modules made from release files, against the release texts, leaving out changes
   only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; Proof
   using lines; pin_clear steps; Local redefinitions of tactics; and Section CANSEC, Context and End CANSEC lines): 44
   new or changed proofs, in the modules F_aalloc_s, F_acache4, F_aunwind, F_aunwind2, F_extenddftf2, F_memset and
   F_apoison; 28 new or changed lemma statements, in the modules F_aalloc_s, F_acache4, F_aunwind, F_aunwind2,
   F_extenddftf2, F_memset and F_apoison; 20 other new or changed sentences, in the modules ABase, F_aalloc_s,
   F_acache3, F_acache4, F_aunwind, F_aunwind2, F_extenddftf2, F_memset and F_apoison; besides the cited lines, the
   modules with cited lines copy word for word these lines of the same release files (each release line counted once):
   274 lines of Require and Import sentences; 224 lines of Section, Variable, Variables, Hypothesis and End sentences; 9
   lines of Let definitions; 28 lines of Unset sentences; 32 lines of Open Scope sentences; 165 lines of Ltac
   definitions and Ltac redefinitions; and 5 lines of Arguments, Opaque and Transparent sentences; outside the cited
   lines, the modules with cited lines hold 40 release lines whose only change is white space (line breaks or
   indentation). *)
(* Modified by Theorem Labs, 2026-12: 46 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 27 of them are in the modules
   made from release files (the release texts do not have them). *)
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
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: AFreeMid.v (release lines 20-23,
   25-33, 51-64, 68-76, 84-117, 120-151, 153-184, 196-552; addresses written as Symbols names), AFreeStoreR.v (release
   lines 20-25, 28-41, 43-49, 51-55, 57-61, 63-67, 69-98, 110-138, 141-189, 201-1028; addresses written as Symbols
   names), F_amalloc_preS.v (release lines 25-46, 48-218), ARepStoreG.v (release lines 19-22, 25-41, 44-53, 60-62,
   64-66, 68-70, 72-75, 77-82, 84-89, 91-97, 99-103, 106-134, 136-145, 147-153, 158-177, 186-628), ASecSlog.v (its Ltac,
   Require, Import, Unset and Open Scope lines only), F_afreeC_iface.v (its Require, Import, Unset and Open Scope lines
   only), ASF_read.v (release lines 31-85, 87-88, 90-94, 96-207, 209-262, 264-273, 275-357), F_irt.v (release lines
   19-25, 70-79, 82-86, 88-89, 91-101, 103-109, 111-117, 224-234, 334-340, 342-358; istrlen_spec, istrchr_spec and
   imemset_specZ proved from the walks of internal_strlen, internal_strchr and internal_memset in zshared/P1.v,
   find_byte_Some and find_byte_None from their copies there; the sections Strlen, Strchr and Memset, list_all_repeat,
   lor_land15_ne and imemset_post removed; addresses written as Symbols names), I_printf_lib.v (release lines 36-37,
   77-79, 101-107, 110-112, 115-119, 121-123, 129-136, 142-149, 151-157, 159-185, 188-194), F_memchr.v (its Require,
   Import, Unset and Open Scope lines only), I_strnlen.v (release lines 49-50, 53-54, 69-72, 106-127, 130-135, 308,
   311-318, 327, 363-368, 376-391, 394-399, 604-618; 5 names not in the release; addresses written as Symbols names),
   Strnlen_proof.v (release lines 15-16, 18-40), F_printf_core_conv.v (release lines 100, 106, 122, 139, 156-157,
   160-162, 312-404, with a new proof at 312-404: exact of the walk in zshared/P2pc5.v; also the new lemma
   printf_core_code_A; removed: Fok, Fok_trans, env_now, fmt_rng, lo_cells14, lo_join, lo_split, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvd.v (release lines 91, 146-147,
   308-354, with a new proof at 308-354: exact of the walk in zshared/P2pc1.v; removed: env_now, fl_shl52, fmt_rng,
   lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names); in the 14 modules made
   from release files, these sentences that the release texts do not have: 51 Local redefinitions of lia, lia3, lia3_u,
   lia_tier0u, tlia and tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 12 of the
   14 modules); 56 Local redefinitions that set the tactic hooks acc_facts, addr_diff, transport_after_call, zs_idioms,
   zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_
   modules of ck/C7_1.v; 26 other Local redefinitions, of acc_facts, transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (12 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 95
   lemmas, 94 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in 12 sentences besides the Local redefinitions, names written with a longer module path in front (for example
   F_printf_core_common.ctx_all as C7_3.F_printf_core_common.ctx_all); in those modules, besides the Requires of
   ZArithSel, 132 Require, Import and Export sentences that the release texts do not have (59 Import sentences of
   modules of the merged ck/ files (for example Import C7_5.ASecFacts); 57 release sentences with some of their names
   only; 6 Requires of lib/Symbols.v; 1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 9 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore)), in place of 16 of
   theirs; in the 14 modules made from release files, against the release texts, leaving out changes only of white space
   or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names written with a
   longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics; and Section CANSEC, Context
   and End CANSEC lines): 17 new or changed proofs, in the modules F_irt, I_strnlen, F_printf_core_conv and
   F_printf_core_cvd; 9 new or changed lemma statements, in the modules F_irt, I_strnlen and F_printf_core_conv; 4 other
   new or changed sentences, in the modules F_memchr and I_strnlen; besides the cited lines, the modules with cited
   lines copy word for word these lines of the same release files (each release line counted once): 121 lines of Require
   and Import sentences; 214 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 3 lines of
   Let definitions; 13 lines of Set and Unset sentences; 15 lines of Open Scope sentences; 110 lines of Ltac definitions
   and Ltac redefinitions; and 3 lines of Notations; outside the cited lines, the modules with cited lines hold 17
   release lines whose only change is white space (line breaks or indentation), and 12 whose only change, apart from
   white space, is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 30 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 11 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: its links to the shared walk of printf_core name the renamed files
   zshared/PrintfCoreKit.v, PrintfCoreWalk1.v and PrintfCoreWalk5.v, and give the walk this family's record
   (zshared/PrintfCoreAsanEnv.v); the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: AFreeStore.v (release lines
   20-25, 28-41, 43-74, 76-84, 86-87, 89-102, 104-114, 116-133, 135-142, 144, 146-161, 163-176, 178-182, 184-185,
   187-193, 205-1200, 1202; addresses written as Symbols names), AFreeMid.v (release lines 20-23, 25-33, 51-64, 68-76,
   84-117, 120-151, 153-184, 196-552; addresses written as Symbols names), AFreeStoreR.v (release lines 20-25, 28-41,
   43-49, 51-55, 57-61, 63-67, 69-98, 110-138, 141-189, 201-1028; addresses written as Symbols names), F_amalloc_pre.v
   (release lines 25-46, 48-218), F_amalloc_preS.v (release lines 25-46, 48-218), F_amalloc_tailg.v (release lines
   18-26, 74-76, 90-94, 96-113, 115-295; addresses written as Symbols names), ARepStoreG.v (release lines 19-22, 25-41,
   44-53, 60-62, 64-66, 68-70, 72-75, 77-82, 84-89, 91-97, 99-103, 106-134, 136-145, 147-153, 158-177, 186-628),
   ARepInit_kit.v (release lines 16-38, 41-64, 85-89, 91-95, 97-105, 107-112, 114-119, 121-124, 126-135, 137-148,
   150-160, 162-163, 165-172, 174-186, 189, 191, 193-194, 196-207, 209-224, 226-236, 259-265, 267-268, 270-271, 273-282,
   284-290, 292-298, 300-306, 321-336, 344-353); in the 8 modules made from release files, these sentences that the
   release texts do not have: 30 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run
   the hypothesis selection of ZArithSel (a Require of ZArithSel in all 8 modules); 41 Local redefinitions that set the
   tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release
   bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 8 other Local redefinitions, of
   transport_chunks, each with the body that a release file gives that tactic, but with names in each body written with
   a longer module path in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 97
   lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section variables
   that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all stay; in
   those modules, besides the Requires of ZArithSel, 152 Require, Import and Export sentences that the release texts do
   not have (57 Import sentences of modules of the merged ck/ files (for example Import C8_5.ASecFacts); 52 release
   sentences with some of their names only; 32 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 7 release sentences (whole, or with
   only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 4 Requires of lib/Symbols.v), in place of 43 of theirs; besides the cited lines,
   the modules with cited lines copy word for word these lines of the same release files (each release line counted
   once): 39 lines of Require and Import sentences; 57 lines of Section, Variable, Variables, Hypothesis and End
   sentences; 3 lines of Let definitions; 8 lines of Unset sentences; 8 lines of Open Scope sentences; and 86 lines of
   Ltac definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 11 release lines
   whose only change is white space (line breaks or indentation), 9 whose only change, apart from white space, is that
   numbers are written as Symbols names, and 31 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (31 lines of Require
   sentences). *)
(* Modified by Theorem Labs, 2026-12: 23 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 8 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_arefill.v (release lines 21-29, 77,
   79, 82-91, 93-94, 99-114, 116-124, 126-127, 129-133, 135-139, 141-146, 148-152, 158-162, 164-254, 256-262, 264-265,
   267-310, 312-479, 481-485, 487-492, 494-632, 639-752; addresses written as Symbols names), ARefillP.v (release lines
   22, 24-25, 27-32, 34-38, 40-47, 49-57, 59-65, 67-74, 76-86, 88-93, 95-100, 102-103, 105-113, 115-116, 118-122,
   124-131, 134-141, 143-165, 171-186, 188-191, 193-194, 196-197, 201-208, 215-244, 249-254, 256-261, 263-337, 339-745,
   750-847, 850-851), ACallocG.v (release lines 22-23, 26-33, 40-57, 59-105, 107-221; addresses written as Symbols
   names), AFreeRefillP.v (release lines 30-31, 33-34, 36-79; addresses written as Symbols names), AMallocPG.v (release
   lines 26-39, 41-53, 55-83, 85-94, 96-106, 108-109, 113-120, 123-137, 148-579; addresses written as Symbols names),
   ASec.v (release lines 20-21, 24-34, 36-40, 42-43, 45-49, 51-67, 69-75, 77-83, 86-98, 100, 102-103, 105; addresses
   written as Symbols names), ASecFrame.v (release lines 19-30, 32-35, 55-65, 67-80, 82-93, 95-112, 114-125, 127-142,
   157-164, 166-187, 190-238, 241-243), AInstance.v (release lines 19-20, 22, 24-27, 29-37, 39-42), ASecStore.v (release
   lines 21-25, 27-31, 33-37, 48-57, 59-66, 68-73, 75-81, 83-88, 91-92, 94-111, 113-119, 121-133, 135-139, 141-160,
   162-185, 187-198, 200-212, 214-240, 242-250, 298-306, 308-389, 392-396, 398-401, 403-419, 444-450, 452-458, 460-466,
   468-476, 478-484, 487-488, 490-491, 493-494, 496-499, 501-502, 504-517, 529-803; addresses written as Symbols names),
   ASF_kit.v (release lines 21-27, 32-38, 40-47, 49-62, 64-89, 91-104, 106-113, 115-136, 138-151, 153-162, 165-175,
   177-199, 201-208, 210-219, 221-266, 268-294, 296-298, 300-339, 341-348, 352-399, 407-429, 431-458; addresses written
   as Symbols names), ASF_fast.v (release lines 34-61, 64-245; addresses written as Symbols names); the Require of
   APoisonR_iface removed, as another of its Requires already loads it (the Import of APoisonR_iface kept); in the 11
   modules made from release files, these sentences that the release texts do not have: 39 Local redefinitions of lia,
   lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis selection of ZArithSel (a Require of
   ZArithSel in all 11 modules); 56 Local redefinitions that set the tactic hooks acc_facts, transport_after_call,
   zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the
   Defaults_ modules of ck/C7_1.v; 22 other Local redefinitions, of transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (11 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 157
   lemmas, 154 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in 2 sentences besides the Local redefinitions, the name ARefill_iface.refill_ret written with a longer module
   path in front, as C7_1.ARefill_iface.refill_ret; in those modules, besides the Requires of ZArithSel, 142 Require,
   Import and Export sentences that the release texts do not have (67 Import sentences of modules of the merged ck/
   files (for example Import C78.WStr); 67 release sentences with some of their names only; 7 Requires of lib/Symbols.v;
   1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface)), in place of 14 of
   theirs; in the 11 modules made from release files, against the release texts, leaving out changes only of white space
   or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names written with a
   longer module path; Proof using lines; pin_clear steps; and Local redefinitions of tactics): 9 new or changed proofs,
   in the module F_arefill; 3 new or changed lemma statements, in the module F_arefill; besides the cited lines, the
   modules with cited lines copy word for word these lines of the same release files (each release line counted once):
   103 lines of Require and Import sentences; 136 lines of Section, Variable, Variables, Hypothesis and End sentences;
   14 lines of Let definitions; 11 lines of Unset sentences; 11 lines of Open Scope sentences; and 44 lines of Ltac
   definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 15 release lines whose
   only change is white space (line breaks or indentation), and 6 whose only change, apart from white space, is that
   numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 25 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 11 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: F_aensure.v (release lines 66,
   68, 71-79, 81-97, 99-101, 103-122, 124-125, 127-346; addresses written as Symbols names), F_apopulate.v (release
   lines 48-56, 132, 134, 137-143, 178-179, 183-184, 547-583, 970-1151; 1 name not in the release; addresses written as
   Symbols names), F_agetfrom.v (release lines 21-29, 95-99, 101-102, 104-111, 113-132, 134-148, 150-155, 157, 159,
   162-224, 226-236, 238-320, 322-323, 325-327, 329-333, 335-377, 379-741; addresses written as Symbols names),
   F_arefill.v (release lines 21-29, 77, 79, 82-91, 93-94, 99-114, 116-124, 126-127, 129-133, 135-139, 141-146, 148-152,
   158-162, 164-254, 256-262, 264-265, 267-310, 312-479, 481-485, 487-492, 494-632, 639-752; addresses written as
   Symbols names), ARefillP.v (release lines 22, 24-25, 27-32, 34-38, 40-47, 49-57, 59-65, 67-74, 76-86, 88-93, 95-100,
   102-103, 105-113, 115-116, 118-122, 124-131, 134-141, 143-165, 171-186, 188-191, 193-194, 196-197, 201-208, 215-244,
   249-254, 256-261, 263-337, 339-745, 750-847, 850-851), ACallocG.v (release lines 22-23, 26-33, 40-57, 59-105,
   107-221; addresses written as Symbols names), AFreeRefillP.v (release lines 30-31, 33-34, 36-79; addresses written as
   Symbols names), AMallocPG.v (release lines 26-39, 41-53, 55-83, 85-94, 96-106, 108-109, 113-120, 123-137, 148-579;
   addresses written as Symbols names), ASec.v (release lines 20-21, 24-34, 36-40, 42-43, 45-49, 51-67, 69-75, 77-83,
   86-98, 100, 102-103, 105; addresses written as Symbols names), ASecFrame.v (release lines 19-30, 32-35, 55-65, 67-80,
   82-93, 95-112, 114-125, 127-142, 157-164, 166-187, 190-238, 241-243), AInstance.v (release lines 19-20, 22, 24-27,
   29-37, 39-42); in the 11 modules made from release files, these sentences that the release texts do not have: 39
   Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis selection of
   ZArithSel (a Require of ZArithSel in all 11 modules); 56 Local redefinitions that set the tactic hooks acc_facts,
   transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed
   with _default) in the Defaults_ modules of ck/C8_1.v; 22 other Local redefinitions, of transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (11 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); 1 release sentence in
   which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (a Local redefinition); Proof
   using lines on 134 lemmas, 100 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's
   context the section variables that its list does not name, but not one that the goal depends on, nor a section Let
   whose hypotheses all stay; in 2 sentences besides the Local redefinitions, the name ARefill_iface.refill_ret written
   with a longer module path in front, as C8_1.ARefill_iface.refill_ret; in those modules, besides the Requires of
   ZArithSel, 204 Require, Import and Export sentences that the release texts do not have (73 Import sentences of
   modules of the merged ck/ files (for example Import C8_1.AProto); 69 release sentences with some of their names only;
   50 release sentences (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only is
   written asan_agrees_alloc_forced_only; 4 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only.BothW is written asan_agrees_alloc_forced_only.AsanW; 5 Requires of
   lib/Symbols.v; 3 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require ARepFrame ARepKit)), in
   place of 61 of theirs; in the 11 modules made from release files, against the release texts, leaving out changes only
   of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names
   written with a longer module path; module paths of asan_ubsan_agrees_alloc_forced_only written as paths of
   asan_agrees_alloc_forced_only; Proof using lines; pin_clear steps; Local redefinitions of tactics; and Section
   CANSEC, Context and End CANSEC lines): 45 new or changed proofs, in the modules F_aensure, F_apopulate, F_agetfrom
   and F_arefill; 35 new or changed lemma statements, in the modules F_aensure, F_apopulate, F_agetfrom and F_arefill; 3
   other new or changed sentences, in the module F_apopulate; besides the cited lines, the modules with cited lines copy
   word for word these lines of the same release files (each release line counted once): 62 lines of Require and Import
   sentences; 66 lines of Section, Variable, Variables, Hypothesis and End sentences; 4 lines of Let definitions; 11
   lines of Unset sentences; 11 lines of Open Scope sentences; and 101 lines of Ltac definitions and Ltac redefinitions;
   outside the cited lines, the modules with cited lines hold 18 release lines whose only change is white space (line
   breaks or indentation), 3 whose only change, apart from white space, is that numbers are written as Symbols names,
   and 46 whose only change, apart from white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are
   written as paths of asan_agrees_alloc_forced_only (45 lines of Require sentences and 1 line of Ltac redefinitions).
   *)
(* Modified by Theorem Labs, 2026-12: tactics for lia goals with many "or" hypotheses (d1_flat, d1_none, d1_one, lia_d1,
   kw, klst, kgl and kws), which are new; the first step of the disjointness lemmas of three calls: kpre_free,
   kpre_store and kpre_refill (the last two through kpre_open) follow the local tactic kind of
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_1.v, sha256
   230c3f5ef1efb796b48bbd2461d7635a9e2d1809bf72e7f470daef8aa2d99d9f
   and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_1.v, sha256
   e7cf4fd93bf2776d48e43b697fcb18ceb31ca0c1f9612c9fb1b6f39fb579c4d4
   (the free),
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_6.v, sha256
   f4e3ea1f6427487213a56841f3676e6e149df04eb1ec3b09885127a1c4eca33e
   and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_6.v, sha256
   25d626182fad83488e78a722646b8fa8df4a37fd8220879780d2e98c6e493fa8
   (the store),
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_11.v, sha256
   9f321a15a63f65239f564ad17aa4f044d44983de0458b1833286e02abda8cd98
   and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_11.v, sha256
   5bb36b88a79964d4377d6cdaedcc5bd9a1f8ec76e661af9ffac0575a636587df
   (the refill), with the names of the section's hypothesis, of its definition, of the build's address limits and of its
   tests that a range is outside the shadow and outside the image as arguments (for the free also the tactic that turns
   such a test into bounds); kfact_cases, which follows the inline tactic that proved the hypothesis KF in store_freeR
   of the two store files above, and splits the cases of the list block and of the global list only for the goals that
   name them; and krange, which follows the inline step for one range in mid_kit of the same two files, with the
   hypotheses to keep as its arguments in place of a try of each fixed set of them; its comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/CellLia.v, SHA-256
   057e1fb17c9723e4a1719c85107ce55072d113104b2b6c8e632e9fad28966573; only the target's name and the library's path;
   names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/CellLia.v, SHA-256
   bdf6e3061520d07f0b92a4ecaef1f3ec9c9d3b296da1f068ef684cd5272e0655; with the module paths of this target. *)
(* lia for goals with many "A or B" hypotheses, such as "this range meets none of the ranges that the call writes".
   lia tries both sides of every such hypothesis, so its time doubles with each; but one goal needs at most one of them.
   These tactics give it none, or the one that the goal needs.  Where they call lia, it is Stdlib's name (kfact_cases
   and krange call RunDraw's lia, which adds the range of ATOP and then calls Stdlib's), so a file's own Local
   redefinition of Stdlib's lia acts there too.  The first two tries of lia_d1 call gtail_lite of ZArithSel.v, which
   runs lia's solver after a shorter preparation. *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More.
Import RegsEquivAnd2More.Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.

(* d1_flat splits every "and" hypothesis; d1_none clears every hypothesis with an "or" in it; d1_one keeps one "or"
   hypothesis and clears the others, for each in turn until the solver closes the goal. *)
Ltac d1_flat := repeat match goal with X : _ /\ _ |- _ => destruct X end.
Ltac d1_none := repeat match goal with X : context [_ \/ _] |- _ => clear X end.
Ltac d1_one := match goal with H : _ \/ _ |- _ => solve [revert H; d1_none; intro H; gtail_lite] end.
(* gtail_lite with no "or" hypothesis, then with one of them; then lia with all. *)
Ltac lia_d1 := first [ solve [d1_none; gtail_lite] | d1_one | lia ].

(* [kw H]: lia with H as the only hypothesis that may have an "or" in it. *)
Ltac kw H := revert H; d1_none; intro H; lia.
(* The same for a range that is given by cases F: either at 0 (then H closes the goal) or inside a region (then D does).
   klst is for the list's block, whose first case has a second fact (its size), kgl for the global list's word. *)
Ltac klst F H D := destruct F as [[? ?]|?]; [kw H | kw D].
Ltac kgl F H D := destruct F as [?|?]; [kw H | kw D].
(* One conjunct after another, each by [kw] with the hypothesis that the tuple names for it. *)
Ltac kws l := lazymatch l with (?r, ?H) => kws r; split; [kw H|] | ?H => split; [kw H|] end.

(* One range of a list of ranges: cut it off the list and prove the parts of its condition one by one, with lia, from
   the named hypotheses only.  [hi] is the definition of the image's upper end. *)
Tactic Notation "krange" reference(hi) "with" ne_hyp_list(Hs) :=
  apply Forall_cons; [cbn [fst snd]; unfold hi in *; clear - Hs; repeat (split; [STRW_memsetAndRunDraw.RunDraw.lia|]);
    STRW_memsetAndRunDraw.RunDraw.lia|].

(* The facts that the proofs of the free and the store parts collect, one conjunct at a time.  The list's block [lst] is
   0 or inside a region, and so are the global list's word [gl] and the block [eb]; [LSTF], [GLF] and [EBF] state these
   cases, and [size0] and [size1] give the size of a block in its two.  Another hypothesis says that [eb] is not 0.  A
   conjunct that names neither [lst] nor [gl] is proved without their cases. *)
Ltac kfact_cases EBF LSTF GLF eb lst gl size0 size1 :=
  let fin := (repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split;
              first [assumption | STRW_memsetAndRunDraw.RunDraw.lia]) in
  let cas := (let Hz := fresh "Hz" in destruct LSTF as [Hz|(_ & FF)];
              [rewrite ?(size0 lst Hz) | rewrite ?(size1 lst) by STRW_memsetAndRunDraw.RunDraw.lia];
              destruct GLF as [[_ Z2]|(_ & _ & [Z2|(_ & FF2)])]; fin) in
  destruct EBF as [?|?]; [exfalso; clear LSTF GLF; STRW_memsetAndRunDraw.RunDraw.lia|]; rewrite ?(size1 eb) by
    STRW_memsetAndRunDraw.RunDraw.lia;
  repeat match goal with |- _ /\ _ => split end;
  first [ assumption
        | lazymatch goal with
            |- context [lst] => cas | |- context [gl] => cas | |- _ => clear LSTF GLF; fin
          end ].

(* The first step of the proofs that a range is disjoint from each range a call writes, for three calls.  [KF] is the
   section's hypothesis on the addresses, [facts] the definition that states it, [img_hi], [img_lo] and [shadow_lo] the
   build's address limits, and [sclr] and [iclr] its tests that a range lies outside the shadow and outside the image
   (each build has its own definitions).  A copy of the hypothesis is unfolded and split into the names that the proofs
   then give to [kw] (F_..: a group of facts; Ft, Fn, Fs, Fc: those on the thread's block, the node table, the store and
   the context), and the goal becomes a conjunction, one "or" for each written range. *)
(* The free of a chunk; [band] turns a "below or above" fact into bounds that hold in both cases. *)
Ltac kpre_free KF facts img_hi band :=
  pose proof KF as KF'; unfold facts, img_hi in *;
  destruct KF' as (F_lo & (Ft1 & Ft2 & Ft3 & Ft4) & F_res & F_slot & F_sh & (Fn1 & Fn2 & Fn3 & Fs1 & Fs2 & Fs3) &
                   (Fc1 & Fc2 & Fc3) & F_lst & F_eb & F_gl);
  band Ft1; band Ft2; band Fn1; band Fs1; band Fc1; clear Ft1 Ft2 Fn1 Fs1 Fc1; cbn [disjoint_from].
(* What the next two share: [KF'] becomes a copy of the hypothesis, unfolded down to the numbers. *)
Ltac kpre_open KF KF' facts sclr iclr shadow_lo img_lo img_hi :=
  pose proof KF as KF'; unfold facts, img_hi in *; unfold sclr, iclr, shadow_lo, img_lo, img_hi in KF'.
(* The writes of an allocation. *)
Ltac kpre_store KF facts sclr iclr shadow_lo img_lo img_hi :=
  let KF' := fresh "KF'" in kpre_open KF KF' facts sclr iclr shadow_lo img_lo img_hi;
  destruct KF' as (F_lo & F_t & F_c & F_res & F_slot & F_sh & F_ns & F_ctx);
  destruct F_t as (Ft1 & Ft2 & Ft3 & Ft4); destruct F_ns as (Fn1 & Fn2 & Fn3 & Fs1 & Fs2 & Fs3);
  destruct F_ctx as (Fc1 & Fc2 & Fc3); cbn [disjoint_from].
(* The refill of a size class. *)
Ltac kpre_refill KF facts sclr iclr shadow_lo img_lo img_hi :=
  let KF' := fresh "KF'" in kpre_open KF KF' facts sclr iclr shadow_lo img_lo img_hi;
  destruct KF' as (F_lo & F_t & F_c & F_sb & F_tsb & F_csb & F_mu & F_sh);
  destruct F_t as (Ft1 & Ft2 & Ft3 & Fc1 & Fc2 & Fc3 & Ftc); cbn [disjoint_from].
