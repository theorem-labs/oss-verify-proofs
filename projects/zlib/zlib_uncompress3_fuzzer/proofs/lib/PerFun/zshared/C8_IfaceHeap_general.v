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
   b85e969a2184c175ef2c02873bc3143116f90f882ce413de2624b9f10bcc87fe; items without data of ck/C8_IfaceHeap.v; names of
   files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C8_IfaceHeap_general.v, SHA-256
   16c79de0f3ed42696909ff098b4a081d35bd256c9e4151db551e218c9f2dcc66; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from C8_IfaceHeap (ADepot_init,
   APrimFacts, ASecFacts). *)
From Ltac2 Require Ltac2.
From stdpp Require bitvector.definitions gmap.
From Stdlib Require ZArith.ZArith micromega.Lia Bool.Bool Lists.List NArith.NArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  StoreFast
  ZifyLit.

Module ADepot_init.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude AsanMainEntry.MainExport.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Definition dp_pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a1 n1 a2 n2, PDisj a1' n1' a2' n2' => zexp_eqb a1 a1' && Z.eqb n1 n1' && zexp_eqb a2 a2' && Z.eqb n2 n2'
  | _, _ => false
  end.
Lemma dp_pfact_eqb_eq : forall f g, dp_pfact_eqb f g = true -> f = g.
Proof using . ltac2:(PinC.pin_clear []).
  intros f g H. destruct f, g; cbn in H; try discriminate;
    repeat (apply andb_prop in H as [H ?X]);
    repeat match goal with
    | K : zexp_eqb _ _ = true |- _ => apply zexp_eqb_eq in K
    | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K
    | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K
    end; subst; reflexivity.
Qed.
Lemma dp_pfact_find : forall V (l : list pfact) f,
  Forall (pfact_ok V) l -> existsb (dp_pfact_eqb f) l = true -> pfact_ok V f.
Proof using . ltac2:(PinC.pin_clear []).
  intros V l f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply dp_pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.
Ltac mf_with bsegs V m HM f H := pose proof (mfact_find bsegs V m _ f HM ltac:(vm_compute; reflexivity)) as H; cbn
  [mfact_ok
  zv cellw] in H.
Ltac pf_general V HP f H := pose proof (dp_pfact_find V _ f HP ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok zv]
  in
  H.
End ADepot_init.

Module APrimFacts.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Lists.List stdpp.bitvector.definitions
  AsanCtrl AFreeModelAnd4More.AModelFacts stdpp.gmap STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra
  ::= idtac.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Fixpoint forallb_range (f : Z -> bool) (lo : Z) (n : nat) : bool :=
  match n with O => true | S k => if f lo then forallb_range f (lo + 1) k else false end.
Lemma forallb_range_spec : forall f n lo, forallb_range f lo n = true -> forall z, lo <= z < lo + Z.of_nat n -> f z =
  true.
Proof using . ltac2:(PinC.pin_clear []).
  intros f n. induction n as [|k IH]; intros lo H z Hz; [lia|].
  cbn [forallb_range] in H. destruct (f lo) eqn:E; [| discriminate].
  destruct (Z.eq_dec z lo) as [->|NE]; [exact E|]. apply (IH (lo + 1) H). lia.
Qed.
Lemma range_by_compute : forall (P : Z -> Prop) (f : Z -> bool) lo hi,
  (forall z, f z = true -> P z) -> forallb_range f lo (Z.to_nat (hi - lo + 1)) = true ->
  forall z, lo <= z <= hi -> P z.
Proof using . ltac2:(PinC.pin_clear []).
  intros P f lo hi Hf Hb z Hz. apply Hf. apply (forallb_range_spec f _ lo Hb). lia.
Qed.
Lemma rz_log_range : forall n, 0 <= rz_log n <= 7.
Proof using . ltac2:(PinC.pin_clear []). intros n. unfold rz_log. repeat (destruct (_ <=? _)); lia. Qed.
Lemma rz_size_cases : forall n,
  rz_size n = 16 \/ rz_size n = 32 \/ rz_size n = 64 \/ rz_size n = 128 \/ rz_size n = 256 \/ rz_size n = 512 \/ rz_size
    n = 1024 \/ rz_size n = 2048.
Proof using . ltac2:(PinC.pin_clear []).
  intros n. rewrite rz_size_eq. pose proof (rz_log_range n) as R.
  assert (E : rz_log n = 0 \/ rz_log n = 1 \/ rz_log n = 2 \/ rz_log n = 3 \/ rz_log n = 4 \/ rz_log n = 5 \/ rz_log n =
    6 \/ rz_log n = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; cbn; lia.
Qed.
Lemma rz_size_range : forall n, 16 <= rz_size n <= 2048 /\ rz_size n mod 16 = 0.
Proof using . ltac2:(PinC.pin_clear []). intros n. destruct (rz_size_cases n) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite
  E; (split; [lia| reflexivity]). Qed.
Lemma rounded_facts : forall n, Z.max n 8 <= rounded_size n <= Z.max n 8 + 7 /\ rounded_size n mod 8 = 0.
Proof using . ltac2:(PinC.pin_clear []). intros n. rewrite rounded_size_eq. Z.div_mod_to_equations. nia. Qed.
Definition class_ok (s : Z) : bool :=
  let c := class_id s in let S := size_of_class c in
  (1 <=? c) && (c <=? 30) && (s <=? S) && (S <=? 65536) && (S mod 16 =? 0) && (16 <=? S)
  && (implb (s <=? 512) (c =? Z.shiftr (s + 31) 5)) && (implb (512 <? s) (17 <=? c)).
Lemma class_ok_all : forallb_range class_ok 1 (Z.to_nat (65536 - 1 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_cast_no_check (eq_refl true). Qed.
Lemma class_facts : forall s, 1 <= s <= 65536 ->
  let c := class_id s in let S := size_of_class c in
  1 <= c <= 30 /\ s <= S <= 65536 /\ S mod 16 = 0 /\ 16 <= S
  /\ (s <= 512 -> c = Z.shiftr (s + 31) 5) /\ (512 < s -> 17 <= c).
Proof using . ltac2:(PinC.pin_clear []).
  intros s Hs. cbv zeta.
  pose proof (range_by_compute (fun s => let c := class_id s in let S := size_of_class c in
              1 <= c <= 30 /\ s <= S <= 65536 /\ S mod 16 = 0 /\ 16 <= S /\ (s <= 512 -> c = Z.shiftr (s + 31) 5) /\
                (512 < s -> 17 <= c))
              class_ok 1 65536) as R.
  apply R; [| exact class_ok_all | exact Hs].
  intros z Hz. unfold class_ok in Hz. cbv zeta.
  repeat (apply andb_prop in Hz; destruct Hz as [Hz ?H]).
  repeat match goal with H : implb _ _ = true |- _ => rewrite implb_true_iff in H end.
  repeat split; intros; lia.
Qed.
Definition cls_ok (c : Z) : bool :=
  let S := size_of_class c in (16 <=? S) && (S <=? 65536) && (S mod 16 =? 0) && (2 <=? max_cached c) && (max_cached c
    <=? 16)
  && (implb (17 <=? c) (S mod 256 =? 0)) && (implb (17 <=? c) (768 <=? S)).
Lemma cls_ok_all : forallb_range cls_ok 1 (Z.to_nat (30 - 1 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma cls_facts : forall c, 1 <= c <= 30 ->
  16 <= size_of_class c <= 65536 /\ size_of_class c mod 16 = 0 /\ 2 <= max_cached c <= 16
  /\ (17 <= c -> size_of_class c mod 256 = 0 /\ 768 <= size_of_class c).
Proof using . ltac2:(PinC.pin_clear []).
  intros c Hc.
  pose proof (range_by_compute (fun c => 16 <= size_of_class c <= 65536 /\ size_of_class c mod 16 = 0 /\ 2 <= max_cached
    c <= 16
              /\ (17 <= c -> size_of_class c mod 256 = 0 /\ 768 <= size_of_class c)) cls_ok 1 30) as R.
  apply R; [| exact cls_ok_all | exact Hc].
  intros z Hz. unfold cls_ok in Hz. cbv zeta in Hz.
  repeat (apply andb_prop in Hz; destruct Hz as [Hz ?H]).
  repeat match goal with H : implb _ _ = true |- _ => rewrite implb_true_iff in H end.
  repeat split; intros; lia.
Qed.
End APrimFacts.

Module ASecFacts.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia AsanCtrl
  STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Lemma rz_log_big : forall n, 64512 < n -> rz_log n = 7.
Proof using . ltac2:(PinC.pin_clear []). intros n N. unfold rz_log. repeat (rewrite (proj2 (Z.leb_gt _ _)) by lia).
  reflexivity. Qed.
End ASecFacts.
