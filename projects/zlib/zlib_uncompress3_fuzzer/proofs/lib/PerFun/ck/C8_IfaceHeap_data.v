(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: F_afree_null.v (release lines
   27-29, 31-57, 59-70, 72-241), F_amalloc_icpt.v (release lines 26-33, 38-42, 44-61), F_amalloc_arep.v (release lines
   23, 28-46), APrimFacts.v (release lines 16-17, 19-24, 26-31, 35-36, 38-44, 46-47, 49-50, 52-61, 63-69, 71-75, 77-80,
   82-83, 85-99, 101-105, 107-119, 121-133), ASecFacts.v (release lines 14-25, 27-28, 30-50), ARepExt.v (release lines
   19-24, 28-36, 38-39, 41-46, 48-64, 70-224, 228-229, 231-232, 234-261), ARepExt2.v (release lines 19-20, 22-35,
   41-173), ASecModel.v (release lines 17-19, 21-28, 30-33, 35-37, 39-43, 45-46, 48-59, 61-72, 74-75, 77-78, 80-84,
   86-95, 97-113, 115-123, 125-136, 138-148, 150-155, 157-164, 166-173), F_acache3.v (release lines 19-20, 23-26, 30-34,
   38-42, 46-48, 50-68, 70-80, 82-89, 91-106), F_acache4.v (release lines 24-25, 28-104, 106-155, 157-207; 1 name not in
   the release; addresses written as Symbols names), F_aclass2.v (release lines 20-36), F_aalloc1b.v (release lines
   25-40, 42-114), F_aalloc1s.v (release lines 25-40, 42-117), F_aalloc2g.v (release lines 18-26, 82, 84-87, 89-104,
   106-153, 157-364), F_aalloc3g.v (release lines 25-39, 41-52, 54-73, 75-89, 113-124, 126-292), F_aalloc3s.v (release
   lines 45-186), F_afree_arepR.v (release lines 31-32, 37, 46, 48-53, 55-69, 71-100, 106-114, 116-199, 201-547,
   549-720; addresses written as Symbols names), AFreeNull.v (release lines 21, 23-54, 56-57, 69-195, 197-298; addresses
   written as Symbols names), ARepStore.v (release lines 19-22, 75-78, 80-88, 93-146, 148-169, 171, 195-205); in the 19
   modules made from release files, these sentences that the release texts do not have: 52 Local redefinitions of lia,
   lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis selection of ZArithSel (a Require of
   ZArithSel in 18 of the 19 modules); 111 Local redefinitions that set the tactic hooks addr_diff, is_concrete_map,
   map_cbv_get, map_cbv_set, mem_after_store, mem_after_store_opt, step_core, transport_after_call, transport_chunks,
   zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the
   Defaults_ modules of ck/C8_1.v; 21 other Local redefinitions, of solve_load, transport_chunks, zify_pre_extra and
   zstep, each with the body that a release file gives that tactic (20 of them with names in the body written with a
   longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); 2 release sentences in
   which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them Local redefinitions);
   Proof using lines on 89 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context
   the section variables that its list does not name, but not one that the goal depends on, nor a section Let whose
   hypotheses all stay; in 6 sentences besides the Local redefinitions, names written with a longer module path in front
   (for example F_afree_arep.AHQ as C8_4.F_afree_arep.AHQ); in those modules, besides the Requires of ZArithSel, 268
   Require, Import and Export sentences that the release texts do not have (89 Import sentences of modules of the merged
   ck/ files (for example Import C8_1.AProto); 81 release sentences with some of their names only; 74 release sentences
   (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only is written
   asan_agrees_alloc_forced_only; 18 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only.BothW is written asan_agrees_alloc_forced_only.AsanW; 4 Requires of
   lib/Symbols.v; 2 others (for example From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt
   Acache4PShared)), in place of 103 of theirs; in the 19 modules made from release files, against the release texts,
   leaving out changes only of white space or of these kinds (Require, Import and Export sentences; numbers written as
   Symbols names; names written with a longer module path; module paths of asan_ubsan_agrees_alloc_forced_only written
   as paths of asan_agrees_alloc_forced_only; Proof using lines; pin_clear steps; Local redefinitions of tactics; and
   Section CANSEC, Context and End CANSEC lines): 4 new or changed proofs, in the module F_acache4; 1 new or changed
   lemma statement, in the module F_acache4; 4 other new or changed sentences, in the modules F_acache3 and F_acache4;
   besides the cited lines, the modules with cited lines copy word for word these lines of the same release files (each
   release line counted once): 79 lines of Require and Import sentences; 63 lines of Section, Variable, Variables,
   Hypothesis and End sentences; 19 lines of Unset sentences; 19 lines of Open Scope sentences; 140 lines of Ltac
   definitions and Ltac redefinitions; and 5 lines of Arguments, Opaque and Transparent sentences; outside the cited
   lines, the modules with cited lines hold 23 release lines whose only change is white space (line breaks or
   indentation), 6 whose only change, apart from white space, is that numbers are written as Symbols names, and 77 whose
   only change, apart from white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are written as paths
   of asan_agrees_alloc_forced_only (75 lines of Require sentences and 2 lines of Ltac redefinitions; BothW is written
   AsanW in 1 of them). *)
(* Modified by Theorem Labs, 2026-12: 31 Local redefinitions of tactics from Stdlib's Zify, PreOmega and Lia and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 16 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the disjointness goals of afree_refill use lia_d1 of that
   file, which first gives lia at most one "or" hypothesis, and its d1_flat in place of wf_split_hyps; the proof of
   class_ok_all gives the computed value to the kernel once, by a VM cast at Qed, instead of computing it twice; the
   local tactics wf_split_hyps, wf_prune_atoms and wf_lia, which nothing uses now, are removed. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: AD_target_run.v (release lines
   27-35, 86, 88-98, 104, 143-146, 148-152, 154-158, 160-161, 163-165, 167-173, 175-185, 187-190, 192-197, 199-208,
   210-211, 213-217, 219-265, 277-294, 296-328, 330-341, 344-387, 389-424, 426-438, 440-471, 473-624, 626-642, 644, 646,
   648-715, 717-719, 721-722, 724-727, 729-747, 749-755, 757-977, 980-1000; addresses written as Symbols names),
   AD_diag.v (release lines 50-53, 58-68, 70-84, 86-156, 159-163, 169-181, 183-255, 257-273, 275-288, 290-378, 380-431),
   AD_main_A.v (release lines 31-33, 38, 61-63, 65-69, 72-76, 78-85, 87-89, 91-92, 94-95, 97-109, 111-120, 122-133,
   136-150, 152-168, 170-176, 178-219, 221-233, 235-248, 250-301; addresses written as Symbols names), AD_main_B1.v
   (release lines 31-33, 38-39, 41-47, 49-61, 65, 92, 94-96, 107-109, 111, 113-117, 119, 121-122, 124-131, 133-139,
   141-146, 148-158, 160-169, 171-183, 185-224; addresses written as Symbols names), AD_main_B2.v (release lines 31-33,
   38-44, 46-58, 60-69, 73, 96, 98, 100, 102-104, 115-117, 120, 123, 128-332, 334-358; addresses written as Symbols
   names), AD_main_B3.v (release lines 31-33, 39-45, 47-53, 55-61, 65, 88, 90, 92-96, 107-109, 111-115, 118-132,
   134-150, 152-164, 166-343, 345-377, 379-383, 385-396; addresses written as Symbols names), AD_main_B4.v (release
   lines 32-34, 43, 66, 68, 70, 72-74, 85-87, 89-90, 93, 95-96, 99-105, 107-111, 113-263; addresses written as Symbols
   names), AD_main_C.v (release lines 31-33, 40-41, 43-51, 53-91, 93-112, 117, 140, 142, 144, 146-148, 163-165, 168,
   170-176, 178-189, 191-195, 197-201, 203-205, 207-213, 215-279, 281-370; addresses written as Symbols names),
   AD_main_D.v (release lines 31-33, 36-38, 42, 70-72, 90, 94-96, 98-100, 102-105, 107-109, 113-143, 146-187, 189-252;
   addresses written as Symbols names), PrimaryShadow0.v (release lines 14-36, 39, 41-86), RT_stubs.v (release lines
   20-21, 23-26, 28-29, 36-37, 48-63), F_ammap.v (release lines 21, 23, 26-32, 35-44, 46-47, 49-63, 65-79, 81-89,
   91-191; addresses written as Symbols names), F_aalloc2s.v (release lines 27-35, 89-94, 98-141, 143, 145-149, 159-166,
   168-175, 177-181, 187-190, 192-211, 213-579); in the 13 modules made from release files, these sentences that the
   release texts do not have: 65 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run
   the hypothesis selection of ZArithSel (a Require of ZArithSel in all 13 modules); 37 Local redefinitions that set the
   tactic hooks addr_diff, is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store, mem_after_store_opt, step_core,
   transport_after_call, transport_chunks, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies,
   copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 17 other Local redefinitions, of solve_load,
   transport_chunks, zify_convert_to_euclidean_division_equations_flag and zstep, each with the body that a release file
   gives that tactic (5 of them with names in the body written with a longer module path in front, for example
   solve_load_base as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base);
   2 release sentences in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of
   them Local redefinitions); Proof using lines on 102 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which
   clears from the proof's context the section variables that its list does not name, but not one that the goal depends
   on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, a name written with a
   longer module path in front (AF_atexit_proof.atexit_guard_proofA as C8_2.AF_atexit_proof.atexit_guard_proofA); in
   those modules, besides the Requires of ZArithSel, 273 Require, Import and Export sentences that the release texts do
   not have (100 Import sentences of modules of the merged ck/ files (for example Import C8_2.RtCells); 99 release
   sentences with some of their names only; 72 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 1 release sentence (whole, or with only
   some of its names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written asan_agrees_alloc_forced_only.AsanW;
   1 other (From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
   ACanary APoisonR_iface)), in place of 84 of theirs; in the 13 modules made from release files, against the release
   texts, leaving out changes only of white space or of these kinds (Require, Import and Export sentences; numbers
   written as Symbols names; names written with a longer module path; module paths of
   asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines; pin_clear
   steps; and Local redefinitions of tactics): 17 new or changed proofs, in the modules AD_target_run, AD_main_A,
   AD_main_B1, AD_main_B2, AD_main_B3, AD_main_B4, AD_main_C and AD_main_D; besides the cited lines, the modules with
   cited lines copy word for word these lines of the same release files (each release line counted once): 75 lines of
   Require and Import sentences; 272 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 15
   lines of Let definitions; 13 lines of Unset sentences; 22 lines of Open Scope sentences; and 197 lines of Ltac
   definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 13 release lines whose
   only change is white space (line breaks or indentation), 38 whose only change, apart from white space, is that
   numbers are written as Symbols names, and 73 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (71 lines of Require
   sentences and 2 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 32 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 13 of them are in the modules
   made from release files (the release texts do not have them). *)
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
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the lemmas KG_ctx, KG_t, KG_res and KG_obj name, for each
   written range, the one hypothesis that keeps it apart, with the tactics kpre_store and kws of that file; the tactic
   kind of the section KindsG starts with kpre_store too, through the new tactic kpre, in place of its own first step;
   the disjointness goals of store_prim use lia_d1 of that file, which first gives lia at most one "or" hypothesis,
   after its d1_flat has split the "and" hypotheses; in mid_kit the proof that the call's writes miss the fake stack
   names the hypotheses for each range, with krange of ck/CellLia.v, in place of trying five fixed sets of hypotheses in
   turn; each of store_free and store_freeR splits the cases of the list block and of the global list only for the goals
   that name them, after the goal is split, with kfact_cases of ck/CellLia.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are new. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ADepot_init.v (release lines
   18-40, 42-57, 59-81, 88-94, 96-100, 102-111, 113-117, 119-120, 122-133, 135-220; addresses written as Symbols names),
   ASecSlog.v (its Ltac, Require, Import, Unset and Open Scope lines only), F_afreeC_iface.v (its Require, Import, Unset
   and Open Scope lines only), ASF_read.v (release lines 31-85, 87-88, 90-94, 96-207, 209-262, 264-273, 275-357),
   F_irt.v (release lines 19-25, 70-79, 82-86, 88-89, 91-101, 103-109, 111-117, 224-234, 334-340, 342-358; istrlen_spec,
   istrchr_spec and imemset_specZ proved from the walks of internal_strlen, internal_strchr and internal_memset in
   zshared/P1.v, find_byte_Some and find_byte_None from their copies there; the sections Strlen, Strchr and Memset,
   list_all_repeat, lor_land15_ne and imemset_post removed; addresses written as Symbols names), I_printf_lib.v (release
   lines 36-37, 39-40, 42-46, 48-63, 77-79, 101-107, 110-112, 115-119, 121-123, 129-136, 142-149, 151-157, 159-185,
   188-194), F_memchr.v (its Require, Import, Unset and Open Scope lines only), I_strnlen.v (release lines 49-50, 53-54,
   69-72, 106-127, 308, 311-318, 327, 363-368, 376-391, 604-618; 5 names not in the release; addresses written as
   Symbols names), Strnlen_proof.v (release lines 15-16, 18-40), F_printf_core_conv.v (release lines 100, 106, 122, 139,
   156-157, 160-162, 312-404, with a new proof at 312-404: exact of the walk in zshared/P2pc5.v; also the new lemma
   printf_core_code_AU; removed: Fok, Fok_trans, env_now, fmt_rng, lo_cells14, lo_join, lo_split, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvd.v (release lines 91, 146-147,
   308-354, with a new proof at 308-354: exact of the walk in zshared/P2pc1.v; removed: env_now, fl_shl52, fmt_rng,
   lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvfp.v
   (release lines 91, 118, 153, 298-344, with a new proof at 298-344: exact of the walk in zshared/P2pc1.v; removed:
   Fok, Fok_trans, env_now, fmt_rng, fp_postq, lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses
   written as Symbols names), F_printf_core_cvs.v (release lines 91, 114, 132, 152, 307-384, with a new proof at
   307-384: exact of the walk in zshared/P2pc1.v; removed: body_loc, env_now, fmt_rng, lo_cells, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvu.v (release lines 91, 146, 148,
   299-310, with a new proof at 299-310: exact of the walk in zshared/P2pc1.v; removed: env_now, fmt_rng, lo_cells,
   out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvx.v (release
   lines 91, 142, 150-151, 300-359, with a new proof at 300-359: exact of the walk in zshared/P2pc1.v; removed: POST,
   env_now, fmt_rng, lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names),
   F_printf_core_dir.v (release lines 91, 121, 123, 125-127, 302-407, with a new proof at 302-407: exact of the walk in
   zshared/P2pc2.v; removed: SPv, env_now, fmt_rng, lo_cells, out_callq, rc_now, sfx, sink_call, sink_store, tinv;
   addresses written as Symbols names), F_printf_core_dloop.v (release lines 91, 144, 298-359, with a new proof at
   298-359: exact of the walk in zshared/P2pc4.v; removed: dloop_post, env_now, fmt_rng, out_callq, rc_now, sink_call,
   sink_store, tinv; addresses written as Symbols names), F_printf_core_end.v (release lines 91, 119, 128, 299-306, with
   a new proof at 299-306: exact of the walk in zshared/P2pc1.v; removed: env_now, fmt_rng, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names); in the 18 modules made from release files, these
   sentences that the release texts do not have: 77 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and
   tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 17 of the 18 modules); 49
   Local redefinitions that set the tactic hooks acc_facts, addr_diff, transport_after_call, zs_idioms, zs_idioms_in,
   zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_ modules of
   ck/C8_1.v; 33 other Local redefinitions, of acc_facts, transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (16 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); 2 release sentences in
   which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them Local redefinitions);
   Proof using lines on 74 lemmas, 73 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's
   context the section variables that its list does not name, but not one that the goal depends on, nor a section Let
   whose hypotheses all stay; in 37 sentences besides the Local redefinitions, names written with a longer module path
   in front (for example F_printf_core_common.ctx_all as C8_3.F_printf_core_common.ctx_all); in those modules, besides
   the Requires of ZArithSel, 356 Require, Import and Export sentences that the release texts do not have (84 Import
   sentences of modules of the merged ck/ files (for example Import C8_1.ABase); 81 release sentences with some of their
   names only; 151 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 15 release sentences (whole, or with
   only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 12 Requires of lib/Symbols.v; 1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 12 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt)), in place of 187 of theirs; in the 18 modules made
   from release files, against the release texts, leaving out changes only of white space or of these kinds (Require,
   Import and Export sentences; numbers written as Symbols names; names written with a longer module path; module paths
   of asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines;
   pin_clear steps; Local redefinitions of tactics; and Section CANSEC, Context and End CANSEC lines): 24 new or changed
   proofs, in the modules F_irt, I_strnlen, F_printf_core_conv, F_printf_core_cvd, F_printf_core_cvfp,
   F_printf_core_cvs, F_printf_core_cvu, F_printf_core_cvx, F_printf_core_dir, F_printf_core_dloop and
   F_printf_core_end; 9 new or changed lemma statements, in the modules F_irt, I_strnlen and F_printf_core_conv; 4 other
   new or changed sentences, in the modules F_memchr and I_strnlen; besides the cited lines, the modules with cited
   lines copy word for word these lines of the same release files (each release line counted once): 87 lines of Require
   and Import sentences; 500 lines of Section, Variables, Hypothesis, Context and End sentences; 24 lines of Set and
   Unset sentences; 33 lines of Open Scope sentences; 98 lines of Ltac definitions and Ltac redefinitions; and 3 lines
   of Notations; outside the cited lines, the modules with cited lines hold 22 release lines whose only change is white
   space (line breaks or indentation), 27 whose only change, apart from white space, is that numbers are written as
   Symbols names, and 143 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (141 lines of Require
   sentences and 2 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 35 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 15 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: its links to the shared walk of printf_core name the renamed files
   zshared/PrintfCoreKit.v, PrintfCoreWalk1.v, PrintfCoreWalk2.v, PrintfCoreWalk4.v and PrintfCoreWalk5.v, and give the
   walk this family's record (zshared/PrintfCoreAsanEnv.v); the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_5.v, SHA-256
   e14e7ab471c3a9d88a470c6461957d85697092caa527e0d302b6b55723dd7d03 and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_10.v, SHA-256
   b7d38a52fc7d8beb2a9507699a0a5cb5227ca09ea5bf359c0b74ae1d52abb307 and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_6.v, SHA-256
   8eff6b382c2bf360095792de45f630dcfbdb1beab0f49a3beca9a30d51dc29ec and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_7.v, SHA-256
   b85e969a2184c175ef2c02873bc3143116f90f882ce413de2624b9f10bcc87fe; the items that hold data of ck/C8_IfaceHeap.v; a
   name that holds an address says this target's symbol and offset; names of files that are joined now; comments added
   or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_IfaceHeap_data.v,
   SHA-256 fa176fbb01856afbac0fb0d661c412dcdf9e7ed0d9962065db0e00ad714fc8b1; with the module paths, addresses and sizes
   of this target. *)
(* 2 modules: data of the program that stood in C8_IfaceHeap (ARepInit_kit, ADepot_init). *)
From Ltac2 Require Ltac2.
From stdpp Require bitvector.definitions gmap.
From Stdlib Require ZArith.ZArith micromega.Lia Bool.Bool Lists.List NArith.NArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_IfaceHeap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require
  MainFactsBoth
  MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require ABase
  BImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells
  RegsEquivAnd2More Tac MachineSteps_MStateAndPropExec MachineStepsAndNumberGoals LiaTuning RunConst StoreFast
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require ADepotKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World Require
  Tgt_zlib_uncompress3_fuzzer_both.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothRuntimeState_general C8_IfaceHeap_general C8_Iface_general.

Module ARepInit_kit.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude MemAnd3More.Mem
  RegsEquivAnd2More.Frame asan_agrees_alloc_forced_only.Lib.Tac BImg STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_IfaceHeap.ARepInit_kit.
Definition SEG3 : Z := 0xd3000.
Lemma seg3_chunk_bytes : Z.to_N (Uint63.to_Z (PrimString.length Tgt_zlib_uncompress3_fuzzer_both_seg_bytes_003) / 2) =
  0x5ac000%N.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma a_find_segment_3 : forall i, 0xd3000 <= i < 0x67f000 -> find_segment bsegs i 1 = Some
  Tgt_zlib_uncompress3_fuzzer_both_segment_003.
Proof using . ltac2:(PinC.pin_clear []).
  intros i Hi. rewrite a_find_segment_1 by lia.
  destruct (Z.leb_spec0 0x10000 i); destruct (Z.leb_spec0 (i + 1) 0x3b000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0x3b000 i); destruct (Z.leb_spec0 (i + 1) 0xce000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xce000 i); destruct (Z.leb_spec0 (i + 1) 0xd3000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xd3000 i); destruct (Z.leb_spec0 (i + 1) 0x67f000); cbn [andb]; try lia. reflexivity.
Qed.
Lemma seg3_base : Z.of_N (seg_base Tgt_zlib_uncompress3_fuzzer_both_segment_003) = 0xd3000.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma img_zero_run : forall (off n : N) m lo,
  zscanN Tgt_zlib_uncompress3_fuzzer_both_seg_bytes_003 64 off n = true ->
  lo = 0xd3000 + Z.of_N off -> lo + Z.of_N n <= 0x67f000 ->
  (forall i, lo <= i < lo + Z.of_N n -> m (wa i) = None) ->
  forall i, 0 <= i < Z.of_N n -> mrd bsegs m (wa (lo + i)) = Some (Z_to_bv 8 0).
Proof using . ltac2:(PinC.pin_clear []).
  intros off n m lo SC -> Hhi Hnone i Hi.
  unfold mrd. rewrite (Hnone (0xd3000 + Z.of_N off + i)) by lia.
  unfold seg_rom, memory_read. rewrite wa_unsigned by lia. change (Z.of_N 1) with 1.
  rewrite (a_find_segment_3 (0xd3000 + Z.of_N off + i)) by lia. rewrite C8_IfaceHeap.ARepInit_kit.seg3_readable,
    seg3_base. change (N.to_nat 1)
    with 1%nat.
  cbn [segment_read_bytes seg_bytes Tgt_zlib_uncompress3_fuzzer_both_segment_003 segment_byte_at].
  rewrite seg3_chunk_bytes.
  replace (Z.to_N (0xd3000 + Z.of_N off + i - 0xd3000) <? 0x5ac000)%N with true by (symmetry; apply N.ltb_lt; lia).
  replace (Z.to_N (0xd3000 + Z.of_N off + i - 0xd3000)) with (off + Z.to_N i)%N by lia.
  rewrite (zscanN_sound _ 64 off n SC (Z.to_N i)) by lia. reflexivity.
Qed.
Lemma img_zero_stk : forall (off n : N) m lo,
  zscanN Tgt_zlib_uncompress3_fuzzer_both_seg_bytes_003 64 off n = true ->
  lo = 0xd3000 + Z.of_N off -> lo + Z.of_N n <= 0x67f000 ->
  (forall i, lo <= i < lo + Z.of_N n -> m (wa i) = None) -> wr_at bsegs m lo (Z.of_N n) ->
  stk bsegs m lo (lo + Z.of_N n).
Proof using . ltac2:(PinC.pin_clear []).
  intros off n m lo SC Hlo Hhi Hnone W. pose proof (img_zero_run off n m lo SC Hlo Hhi Hnone) as R.
  destruct W as (W1 & W2 & W3). split; [lia|]. split; [lia|]. intros a Ha.
  split; [replace a with (lo + (a - lo)) by lia; apply W3; lia|].
  exists (Z_to_bv 8 0). replace a with (lo + (a - lo)) by lia. apply R. lia.
Qed.
End ARepInit_kit.

Module ADepot_init.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude
  MachineSteps_MStateAndPropExec.PropExec MemAnd3More.Mem Cells MachineStepsAndNumberGoals.Step
  RegsEquivAnd2More.Frame BImg BothRuntimeState_general2And3More.ABase_general.ABase C8_Iface.ABase
    BothRuntimeState_general.ADepot C8_Iface_general.ADepot
  C8_Iface.ADepot ADepotKit AsanMainEntry.MainExport MainFactsBoth MainEntryBoth STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_IfaceHeap_general.ADepot_init C8_IfaceHeap.ADepot_init.
Definition bw0 (w : bool) : Z := if w then 600081 else
  850867.
Definition D0 (w : bool) : dstate :=
  mkD 1 (fun b => if b =? bw0 w then 1 else 0) (fun _ => C8_IfaceHeap.ADepot_init.hw0 w) (fun _ => 0) (fun _ => 1) (tf0
    w).
Lemma bw0_bkt : forall w, bkt (C8_IfaceHeap.ADepot_init.hw0 w) = bw0 w.
Proof using . ltac2:(PinC.pin_clear []). intros [|]; reflexivity. Qed.
Lemma D0_wf : forall w U, (length U <= 4096)%nat -> Forall (fun u => (length u <= 254)%nat) U -> dwf U (D0 w).
Proof using . ltac2:(PinC.pin_clear []).
  intros w U LU FU. pose proof (C8_IfaceHeap.ADepot_init.BUD_le U (fun _ => C8_IfaceHeap.ADepot_init.hw0 w) 1 FU) as B1.
    pose proof (C8_IfaceHeap.ADepot_init.CNT_le U (fun _ => C8_IfaceHeap.ADepot_init.hw0 w) 1) as C1.
  assert (HW : 0 <= C8_IfaceHeap.ADepot_init.hw0 w < 2^64) by (destruct w; cbn; lia).
  assert (TF : 0 <= tf0 w <= 3) by (destruct w; cbn; lia).
  unfold dwf, D0; cbn [dN dhd dhs dlk dsid dtf].
  split; [lia|]. split. { intros i Hi. lia. }
  split. { intros b Hb. destruct (Z.eqb_spec b (bw0 w)); [| lia]. split; [lia|]. intros _. rewrite bw0_bkt. lia. }
  split. { intros i Hi. split; [exact HW|]. split; [lia|]. intros C. exfalso. exact (C eq_refl). }
  split. { intros i Hi. rewrite bw0_bkt, Z.eqb_refl. assert (i = 1) by lia. subst i. cbn. left. reflexivity. }
  change (Z.to_nat 1) with 1%nat. lia.
Qed.
Section CANSEC2.
Context {rc : runConstT}.
Ltac mf := C8_IfaceHeap_general.ADepot_init.mf_with bsegs.
Theorem adepot_init : forall (V : nat -> Z) (w : bool) (U : list (list Z)) (m : amem),
  Forall (mfact_ok bsegs V m) both_mem_facts ->
  Forall (mfact_ok bsegs V m) (both_mem_facts_w w) ->
  Forall (pfact_ok V) both_pure_facts ->
  (length U <= 4096)%nat -> Forall (fun u => (length u <= 254)%nat) U ->
  32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
  ADEPOTi (mkALayout (C8_IfaceHeap.ARepInit_kit.LV V) w U) m.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros V w U m HM HMW HP LU FU HAT.
  set (L := mkALayout (C8_IfaceHeap.ARepInit_kit.LV V) w U).
  assert (EN : al_nodes L = 4096 * V 453%nat) by reflexivity.
  assert (ES : al_store L = 4096 * V 454%nat) by reflexivity.
  assert (EU : al_U L = U) by reflexivity.
  exists (D0 w). split; [rewrite EU; apply D0_wf; assumption|].
  pf_general V HP (PVar 453 1663 34359736064) P469. pf_general V HP (PVar 454 1663 34359734272) P470.
  pf_general V HP (PVar 0 4294901760 4294967295) P0. pf_general V HP (PVar 6 0 255) P6. pf_general V HP (PVar 10 0 7)
    P10.
  pf_general V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096)
    (ZV 10)))
    (ZLit (-8388608))) 140737496743936) DW469.
  pf_general V HP (PDisj (ZMul (ZLit 4096) (ZV 454)) 8388608 (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZMul (ZLit 4096)
    (ZV 10)))
    (ZLit (-8388608))) 140737496743936) DW470.
  pf_general V HP (PDisj (ZMul (ZLit 4096) (ZV 453)) 1048576 (ZMul (ZLit 4096) (ZV 454)) 8388608) D56.
  split.
  2:{ unfold dlayout. rewrite EN, ES. unfold ABase.AIMG_HI. repeat split; try (clear - P469 P470 P0 P6 P10 DW469 DW470
    D56 HAT; lia).
      all: rewrite Z.mul_comm; apply Z_mod_mult. }
  clear DW469 DW470.
  mf V m HM (MCell (ZLit 1752472) 8 (ZMul (ZLit 4096) (ZV 454))) CPTR.
  mf V m HM (MCell (ZLit 6012312) 4 (ZLit 1)) CNU.
  mf V m HM (MCell (ZLit 6012328) 8 (ZMul (ZLit 4096) (ZV 453))) CMAP.
  mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 24)) 4 (ZLit 0)) CN24.
  mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 28)) 4 (ZLit 1)) CN28.
  mf V m HM (MZero (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 32)) 1048544) ZN.
  mf V m HM (MWr (ZMul (ZLit 4096) (ZV 453)) 1048576) WN.
  mf V m HM (MWr (ZMul (ZLit 4096) (ZV 454)) 8388608) WS.
  mf V m HM (MCell (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 8)) 8 (ZLit Symbols.AsanUbsan.s___asan_register_globals_pd0))
    CS8.
  assert (WF : rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE [C8 (Z_to_bv 64 (tf0 w))]
            /\ rw_cells bsegs m 1752480 [C4 (Z_to_bv 64 (tf0 w))]
            /\ rw_cells bsegs m (Symbols.AsanUbsan.s__ZN11__sanitizerL8theDepotE + 4 * bw0 w) [C4 (Z_to_bv 64 1)]
            /\ (forall i, 1752488 <= i < Symbols.AsanUbsan.s__ZN11__sanitizerL8theDepotE + 4 * bw0 w -> m (wa i) = None)
            /\ (forall i, Symbols.AsanUbsan.s__ZN11__sanitizerL8theDepotE + 4 * bw0 w + 4 <= i < 6012312 -> m (wa i) =
              None)
            /\ rw_cells bsegs m (4096 * V 453%nat + 16) [C8 (Z_to_bv 64 (C8_IfaceHeap.ADepot_init.hw0 w))]
            /\ rw_cells bsegs m (4096 * V 454%nat) [C8 (Z_to_bv 64 (if w then 2 else 1))]
            /\ stk bsegs m (4096 * V 454%nat + 16) (4096 * V 454%nat + 8388608)).
  { destruct w; cbn [tf0 bw0 C8_IfaceHeap.ADepot_init.hw0] in *; unfold both_mem_facts_w in HMW.
    - mf V m HMW (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE) 8 (ZLit 3)) F1. mf V m HMW (MCell
      (ZLit 1752480) 4 (ZLit 3)) F2.
      mf V m HMW (MCell (ZLit 4218332) 4 (ZLit 1)) F3. mf V m HMW (MImg 1752488 4218332) F4. mf V m HMW (MImg 4218336
        6012312) F5.
      mf V m HMW (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) 8 (ZLit 2250785955031623697)) F6.
      mf V m HMW (MCell (ZMul (ZLit 4096) (ZV 454)) 8 (ZLit 2)) F7.
      mf V m HMW (MCell (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 16)) 8 (ZLit
        Symbols.AsanUbsan.s___asan_register_elf_globals_p38)) F8.
      mf V m HMW (MZero (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 24)) 8388584) F9.
      refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 _))))))).
      apply (stk_merge bsegs m _ (4096 * V 454%nat + 24)); [| | lia].
      + pose proof (stk_of_rw_cells bsegs m _ _ F8) as K. cbn [cells_size csize Nat.add] in K.
        replace (4096 * V 454%nat + 16 + Z.of_nat 8) with (4096 * V 454%nat + 24) in K by lia. exact K.
      + replace (4096 * V 454%nat + 8388608) with (4096 * V 454%nat + 24 + 8388584) by lia.
        apply C8_IfaceHeap.ADepot_init.stk_of_zero; [lia | exact F9 |]. eapply C8_IfaceHeap.ADepot_init.wr_at_sub';
          [exact WS | lia | lia | lia].
    - mf V m HMW (MCell (ZLit Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE) 8 (ZLit 2)) F1. mf V m HMW (MCell
      (ZLit 1752480) 4 (ZLit 2)) F2.
      mf V m HMW (MCell (ZLit 5221476) 4 (ZLit 1)) F3. mf V m HMW (MImg 1752488 5221476) F4. mf V m HMW (MImg 5221480
        6012312) F5.
      mf V m HMW (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) 8 (ZLit 9007820338535136179)) F6.
      mf V m HMW (MCell (ZMul (ZLit 4096) (ZV 454)) 8 (ZLit 1)) F7.
      mf V m HMW (MZero (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 16)) 8388592) F9.
      refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 _))))))).
      replace (4096 * V 454%nat + 8388608) with (4096 * V 454%nat + 16 + 8388592) by lia.
      apply C8_IfaceHeap.ADepot_init.stk_of_zero; [lia | exact F9 |]. eapply C8_IfaceHeap.ADepot_init.wr_at_sub'; [exact
        WS | lia | lia | lia]. }
  destruct WF as (CTF & CST & CBK & IM1 & IM2 & CN16 & CS0 & SKS16).
  unfold dcells, D0; cbn [dN dhd dhs dlk dsid dtf]. rewrite EN, ES. unfold SSTF, SSPTR, SSST, NUNIQ, MAP1.
  split; [exact CTF|]. split; [exact CPTR|]. split; [exact CST|]. split; [exact CNU|]. split; [exact CMAP|].
  split.
  { intros b Hb. destruct (Z.eqb_spec b (bw0 w)) as [->|NE]; [exact CBK|].
    apply C8_IfaceHeap.ADepot_init.tab_cell0; [exact Hb|]. unfold TAB. intros i Hi.
    assert (BW : 0 <= bw0 w < 1048576) by (destruct w; cbn; lia).
    destruct (Z.lt_ge_cases b (bw0 w)); [apply IM1; lia | apply IM2; lia]. }
  split.
  { intros i Hi. assert (i = 1) by lia. subst i.
    apply (proj2 (rw_cells_app bsegs m _ [_] _)). split; [exact CN16|]. cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app bsegs m _ [_] [_])). cbn [cells_size csize Nat.add]. split.
    - replace (4096 * V 453%nat + 16 * 1 + Z.of_nat 8) with (4096 * V 453%nat + 24) by lia. exact CN24.
    - replace (4096 * V 453%nat + 16 * 1 + Z.of_nat 8 + Z.of_nat 4) with (4096 * V 453%nat + 28) by lia. exact CN28. }
  split.
  { replace (4096 * V 453%nat + 1048576) with (4096 * V 453%nat + 32 + 1048544) by lia.
    replace (4096 * V 453%nat + 16 * (1 + 1)) with (4096 * V 453%nat + 32) by lia.
    apply C8_IfaceHeap.ADepot_init.stk_of_zero; [lia | exact ZN |]. eapply C8_IfaceHeap.ADepot_init.wr_at_sub'; [exact
      WN | lia | lia | lia]. }
  apply (stk_merge bsegs m _ (4096 * V 454%nat + 8)); [| | lia].
  { pose proof (stk_of_rw_cells bsegs m _ _ CS0) as K. cbn [cells_size csize Nat.add] in K.
    replace (4096 * V 454%nat + Z.of_nat 8) with (4096 * V 454%nat + 8) in K by lia. exact K. }
  apply (stk_merge bsegs m _ (4096 * V 454%nat + 16)); [| exact SKS16 | lia].
  pose proof (stk_of_rw_cells bsegs m _ _ CS8) as K. cbn [cells_size csize Nat.add] in K.
  replace (4096 * V 454%nat + 8 + Z.of_nat 8) with (4096 * V 454%nat + 16) in K by lia. exact K.
Qed.
End CANSEC2.
End ADepot_init.
