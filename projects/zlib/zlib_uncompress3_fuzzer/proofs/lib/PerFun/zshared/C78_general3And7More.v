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
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_aalloc2g.v (release lines 18-26, 82,
   84-87, 89-104, 106-153, 157-364), F_afree_tail.v (release lines 19-27, 72-80, 105-111, 113-140, 142-156, 158-169,
   171-180, 182-198, 200-696; addresses written as Symbols names), F_afree_tailR.v (release lines 19-27, 72-80, 100-115,
   117-222, 224-504; addresses written as Symbols names), F_aalloc3.v (release lines 25-72, 96-107; thread_stats_spec
   proved from the walk of GetCurrentThreadStats in zshared/P1.v; its Ltac band_lin removed; addresses written as
   Symbols names), F_aalloc.v (release lines 24-53), F_aalloc3g.v (release lines 25-39, 41-52, 54-73, 75-89, 113-124,
   126-292), F_adealloc.v (release lines 46-57, 59-131; addresses written as Symbols names), F_afree_front.v (release
   lines 22-30, 54-57, 59-82, 84-331), F_afree_icpt.v (release lines 35-43, 68-75, 77-87, 89-100, 102-105, 107-123,
   125-142, 144-155, 183-200, 202-215, 221-227, 229-249, 251-418; addresses written as Symbols names), AFreeRead.v
   (release lines 23-32, 35, 37-46, 48-50, 52, 54-68, 73-74, 76, 78-80, 82-88, 90-103, 105-110, 113-117, 119-135,
   148-154, 156-187, 190-191, 204-207, 209-214, 216-224, 226-280, 282-283, 285-289, 291-404, 406-461, 463-472, 474-556),
   AFreeModelR.v (release lines 14-18, 20-40, 42-58), AFreeModelC.v (release lines 14-26, 28-50, 52-65, 67-74),
   F_afree_arep.v (release lines 21-22, 27, 35-59, 62-241; addresses written as Symbols names), F_afree_icptR.v (release
   lines 36-44, 68-79, 81-112, 114-277, 279-430; addresses written as Symbols names), F_afree_null.v (release lines
   27-29, 31-57, 59-70, 72-241); in the 15 modules made from release files, these sentences that the release texts do
   not have: 45 Local redefinitions of lia, lia3 and tlia that first run the hypothesis selection of ZArithSel (a
   Require of ZArithSel in all 15 modules); 75 Local redefinitions that set the tactic hooks transport_after_call,
   zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the
   Defaults_ modules of ck/C7_1.v; 30 other Local redefinitions, of transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (15 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 86
   lemmas, 66 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in those modules, besides the Requires of ZArithSel, 118 Require, Import and Export sentences that the release
   texts do not have (54 Import sentences of modules of the merged ck/ files (for example Import C7_1.ABase); 59 release
   sentences with some of their names only; 3 Requires of lib/Symbols.v; 1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 1 other (From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes)), in place of 24 of theirs; in the 15 modules
   made from release files, against the release texts, leaving out changes only of white space or of these kinds
   (Require, Import and Export sentences; numbers written as Symbols names; Proof using lines; pin_clear steps; and
   Local redefinitions of tactics): 28 new or changed proofs, in the modules F_afree_tail, F_afree_tailR, F_aalloc3 and
   F_adealloc; 23 new or changed lemma statements, in the modules F_afree_tail, F_aalloc3 and F_adealloc; besides the
   cited lines, the modules with cited lines copy word for word these lines of the same release files (each release line
   counted once): 121 lines of Require and Import sentences; 68 lines of Section, Variable, Variables, Hypothesis,
   Hypotheses and End sentences; 3 lines of Let definitions; 15 lines of Unset sentences; 15 lines of Open Scope
   sentences; and 227 lines of Ltac definitions and Ltac redefinitions; outside the cited lines, the modules with cited
   lines hold 18 release lines whose only change is white space (line breaks or indentation), and 5 whose only change,
   apart from white space, is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 27 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 13 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   3 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: walks of the ASan build's Quarantine Put (with its tail and refill paths),
   GetFromAllocator, EnsureFreeArraySpace, Refill, RunFreeHooks, QuarantineChunk and Deallocate (with asan_free) for any
   image and code address: each function stepped by the shared step from code hypotheses, its per-build addresses as
   section variables with range facts, the kit definitions as section variables and the kit facts that the walk uses as
   hypotheses with today's statements, its callees as bundled hypotheses that state their specs; today's proofs of these
   functions' specs moved into the walks (the names ending in _w are today's lemmas and definitions over the walk's
   variables); closing theorems for the 3 Put contracts over the symbol record; the code item lists computed from the
   program image; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); tlia likewise, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v
   (line 11: zify_pre_extra); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AQConst.v
   (lines 31-32, 35-36: qsz_eq0, qsz_pos);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 44-45: ablk_lin);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_tail.v (lines 19-64, 66-67,
   71-95, 113-140, 158-169, 171-177, 200-696: outside_In8, sub_fp_cover8, fp_cheap8, fp_find8c, fp_find8, fp_cover8,
   transport_after_call, band_lin, iclr_of, sclr_int, iclr_int, ablk_int, band_int, ek_pre (as ek_pre_w), dk_pre (as
   dk_pre_w), dk_post (as dk_post_w), put_tail_spec (as put_tail_w); the tactic ub of put_tail_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 20-28, 133-164:
   poison_cells (as poison_cells_w), the statement of poison_shadow_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aenqueue.v (lines 46-161, 176-224: the
   statement of enqueue_new_spec, the statement of enqueue_append_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aenqueueR.v (lines 41-91, 111-221: the
   statement of enqueue_to_refill_spec, the statement of enqueue_from_refill_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_adrain.v (lines 39-113: the statement
   of drain_norecycle_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aput.v
   (lines 33-66: putA_spec (as putA_w));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_tailR.v (lines 117-222, 224-504:
   put_to_refill_spec (as put_to_refill_w), put_from_refill_spec (as put_from_refill_w));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_agetfrom.v (lines 69-70, 95-99,
   101-102, 104-111, 113-132, 134-148, 150-155, 162-224, 226-236, 238-320, 325-327, 329-333, 335-377, 379-741:
   with_band, sx32_small, aclass_eta0, fvals_small (as fvals_small_w), u32arr_app (as u32arr_app_w), u32arr_skipn (as
   u32arr_skipn_w), firstn_S_snoc, copy_loop_spec (as copy_loop_w), gftail_post (as gftail_post_w), gf_tail_spec (as
   gf_tail_w), gfa_tree (as gfa_tree_w), the statement of cache_refill_tree_gfa, getfrom_ret (as getfrom_ret_w),
   getfrom_spec (as getfrom_w); the statement of getfrom_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepFrame.v (lines 82-83, 163-175,
   177-189, 258-266, 446-460: the statement of shad_add_shlen, the statement of junk_frame, the statement of fill_frame,
   the statement of azero_frame, the statement of azero_cb, the statement of azero_split);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepKit.v (lines 140-143: the statement
   of junk_of_cells); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aensure.v (lines
   20-37, 40-41, 45-63, 71-79, 81-97, 99-101, 103-122, 127-346: band_keep, Step.slia, with_band, aload, astore, the
   definition of m3_cells, the statement of m3_cells_frame, the statement of m3_cells_frame_rc, ensure_ret (as
   ensure_ret_w), ensure_spec (as ensure_w));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apopulate.v (lines 137-143, 183-184,
   547-583, 970-1151: the statement of size_of_class_pos, fvals_length, the definition of populate_ret, the statement of
   populate_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARep.v (lines 65-66,
   109: the definition of fill_at, the definition of acache_addr);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammap.v (lines 91-191: the statement
   of rmap_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aalloc3.v (lines 25-72:
   the statement of thread_stats_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_arefill.v (lines 69-70, 74, 82-91,
   93-94, 97, 99-114, 116-124, 126-127, 129-133, 135-139, 141-146, 148-152, 155, 158-162, 164-254, 256-262, 267-310,
   312-479, 481-485, 487-492, 494-632, 639-752: with_band, refresh, v_divuw_lit, arec_hdr (as arec_hdr_w), zfact,
   mc_le4, mc_mid, mc_big, mc_31, size_formula2, the definition of ic_W, munch_cons_trans, ic_W_disjoint_below (as
   ic_W_disjoint_below_w), ic_W_disjoint_gen (as ic_W_disjoint_gen_w), ic_W_disjoint_chunks (as ic_W_disjoint_chunks_w),
   icdj, ic_W_outside (as ic_W_outside_w), initcache_loop_spec (as initcache_loop_w), max_cached_range, refill_tail_ret
   (as refill_tail_ret_w), refill_tail_spec (as refill_tail_w), refill_ret (as refill_ret_w), init_cache_cinit,
   init_cache_cls, init_cache_space, refill_tailK (as refill_tailK_w), refill_spec (as refill_w); the tactic acc_hint of
   refill_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_afree_s.v (lines 19-46:
   run_free_hooks_spec (as run_free_hooks_w); the statement of run_free_hooks_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ADepot_iface.v (lines 26-35, 37-55,
   57-63: the definition of depot_put_post, the definition of depot_put_stmt, the definition of depot_frame_stmt);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABytes.v (lines 137-143: the statement
   of rw_cells_C4C4_to_C8); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind.v
   (lines 39-70: the statement of get_current_thread_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aqchunk.v (lines 40-127: qchunk_spec
   (as qchunk_w)); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_adealloc.v (lines
   25-43, 59-131: aload, astore, dealloc_spec (as dealloc_w));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKitQ.v (lines 43-58, 117-121, 139-141:
   the statement of rw_hdr_to_C4, the statement of rw_C4_to_hdr, the statement of byte0_of_word, the statement of
   byte0_cas), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; and copied from
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PopPShared.v, sha256
   9c920dfd1b64bf1cfec921f22868f8b8fffbb35dff926c19d06e15a594c7803f (lines 102-106, 166-169, 174-182: the shared step's
   hooks acc_hint, SymLd.ld_rng, StepF.solve_rng, StepF.post_call, StoreFast.transport_chunks_with, zstep,
   StrwF.cur_mem_addr, if_cases, StepF.step, if_lit, amo_stepA, in each section, with zentry first in zstep and
   StepF.step, land_align in zstep, and transport_chunks_with_sym in place of transport_chunks_with_sym2). *)
(* Modified by Theorem Labs, 2026-12: 13 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: in put_tail_w the walk up to the enqueue call is made once for all the cases; in
   put_tail_w and put_from_refill_w the enqueue is passed once for each enqueue case, and the split on the drain case
   comes just after it; the facts of each case are carried over the shared part; before, each case walked the whole
   path; in put_from_refill_w two bounds (RUP and SHL) are proved with only the hypotheses that they need; 2 comments
   are new. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; a qualified name that could also
   mean another module has more of its path in front; comments that gave a merged file's path give its new place; lines
   that got too long are broken; 9 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: large_spec of F_alarge.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 35 per-build addresses as section variables with range facts); the
   callee lemmas junk_split, junk_merge, fill_split, c8_of_junk, c8c8_of_junk, junk_of_cells, rw_cells_recast,
   poison_cells_frame, thread_stats_spec, mmapz_spec, rmapd_spec, poison_shadow_spec_k, poison_shadow_spec0_k as
   hypotheses; junk_at .. fill_at, poison_cells, rmap_cells .. rmap_post, mmapz_post, poison_post_k copied over the
   image variable, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_alarge.v (lines
   19-797: its definitions, tactics and lemmas, large_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARep.v (lines 63-66: junk_at, fill_at);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 20-28, 30-32:
   poison_cells, poison_cells_frame);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammap.v (lines 26-44: rmap_cells,
   rmap_post); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammapz.v (lines 27-35,
   37-56, 136-153: mmapz_post, mmapz_spec, rmapd_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison0.v (lines 134-141, 143-155,
   161-173: poison_post_k, poison_shadow_spec_k, poison_shadow_spec0_k);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepKit.v (lines 81-82, 91, 102-103,
   126, 128, 140: junk_split, junk_merge, fill_split, c8_of_junk, c8c8_of_junk, junk_of_cells);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdout_write.v (lines 49-51:
   rw_cells_recast); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aalloc3.v (lines
   25-43: thread_stats_spec), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the
   ASan image (AsanW/AImg, AsanW/AProto, AsanW/ABase, AsanW/ABytes, AsanW/AKit, AsanW/AKit2, AsanW/AKitQ,
   AsanW/ASecFacts, AsanW/ASecSlog, AsanW/RT_stubs, AsanW/ARep, AsanW/ARepKit, AsanW/F_memset, AsanW/F_apoison,
   AsanW/F_apoison0, AsanW/F_aalloc3, AsanW/F_acache3, AsanW/F_ammap, AsanW/F_ammapz) dropped, so that this file loads
   no image; imported at their places: the modules AImg, AProto, ABase, AKit, AKit2, AKitQ, ASecFacts, ASecSlog, ARep,
   F_acache3, F_ammap, F_ammapz of AsanW/KitCore; AsanW/KitCells (which hold the names this file used from them) and
   Prog/ATypes (which they exported); required there: Prog/AGen, zshared/SymZb (which they loaded, for the same
   effects); the tactics snapshot, xport and carry taken from the module WalkLtac of zshared/KitCore (imported with
   ZAKitQ and ZAKit), which read the image from the goal in place of AsanW/AKit2's ASan image; after the imports, a
   Local redefinition of zify_pre_extra as atop_facts, as the global one of AsanW/AImg (no longer loaded here) did;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 15 section lemmas; at 31 calls of lia that met
   goals with no variable, zlia (a Local Ltac: the goal is checked closed, then decided by a boolean that the vm
   computes, else lia) in place of lia, so the proofs of large_cells_frame, mtx_to_C4, mtx_of_C4, c8x4_of_junk,
   large_tail_spec and large_spec and the Local Ltac aload changed, and their statements did not; the tactic dlia is
   renamed p4_dlia. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega
   and from asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same
   tactic bodies as before; the redefinition of zify_pre_extra in AsanW/AImg.v is Local now. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ASF_storeR.v (release lines
   22-30, 48-61, 63-69, 82-1097; addresses written as Symbols names), ASF_all.v (release lines 47-48, 50-51, 53-96;
   addresses written as Symbols names), AFreeAll.v (release lines 32-50, 52-53, 55-66, 68-112, 114-157, 159-168;
   addresses written as Symbols names), F_ammapz.v (release lines 21, 23, 27-35, 37-133, 135-228), F_alarge.v (release
   lines 21-29, 95, 97, 116-122, 124-136, 157-185, 324-785; 1 name not in the release; addresses written as Symbols
   names), F_acallocS.v (release lines 27, 30-170), F_mmapfnr.v (its Ltac, Require, Import, Unset and Open Scope lines
   only), F_rsrvshadow.v (release lines 28-37), F_amalloc_tailS.v (release lines 19-27, 74-79, 83-101, 105-107, 109-111,
   117-119, 121-139, 141-436; addresses written as Symbols names), AMallocS.v (release lines 23-25, 32-52, 54-69, 71-72,
   83-468; addresses written as Symbols names), F_apoison_remap.v (release lines 19-33, 35-59), AInstanceM.v (release
   lines 22, 24-35, 38, 41-44, 46-53, 55-65, 67-70, 72-83, 85-86, 88-97, 99-128, 130-138, 140-149, 151-161, 163-233,
   235-249, 251-292, 294-306, 308-328, 330-425), AMalloc.v (release lines 28-34), AInstanceF.v (release lines 24, 30-31,
   33-34, 36-39, 53-66, 68-88, 90-112, 114-143, 145-151, 153-172, 174-185, 187-209, 211-228, 230-255, 257-261, 263-270,
   274-315, 317-358, 360-361, 363-503, 506-515, 517-521, 523-524, 526-527, 529-547, 549-556; addresses written as
   Symbols names); projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/CkB/: CkBKit.v (its
   Ltac, Tactic Notation, Require, Import, Unset and Open Scope lines only), AdlB_comb.v (release lines 18-98); the
   Requires of CkBShadow and CkBTables removed, as other Requires of this file already load them (the Imports of
   CkBShadow and CkBTables kept); in the 16 modules made from release files, these sentences that the release texts do
   not have: 57 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis
   selection of ZArithSel (a Require of ZArithSel in 12 of the 16 modules); 68 Local redefinitions that set the tactic
   hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies,
   copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 31 other Local redefinitions, of
   transport_chunks, zify_convert_to_euclidean_division_equations_flag and zify_pre_extra, each with the body that a
   release file gives that tactic (15 of them with names in the body written with a longer module path in front, for
   example store_ctx as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx);
   Local Unset Keyed Unification in 2 modules; Proof using lines on 89 lemmas, each followed by ltac2:(PinC.pin_clear
   [...]), which clears from the proof's context the section variables that its list does not name, but not one that the
   goal depends on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, a name
   written with a longer module path in front (ASec.granules_eq as C8_11.ASec.granules_eq); in those modules, besides
   the Requires of ZArithSel, 274 Require, Import and Export sentences that the release texts do not have (95 Import
   sentences of modules of the merged ck/ files (for example Import C8_1.AProto); 88 release sentences with some of
   their names only; 64 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 8 release sentences (whole, or with
   only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 7 Requires of lib/Symbols.v; 2 Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB.CkBTables); 10 others (for example
   From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require ARepKit F_apoison)),
   in place of 92 of theirs; in the 16 modules made from release files, against the release texts, leaving out changes
   only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names
   written with a longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics; Local Set and
   Unset Keyed Unification lines; and Section CANSEC, Context and End CANSEC lines): 3 new or changed proofs, in the
   modules F_alarge and AdlB_comb; 1 new or changed lemma statement, in the module F_alarge; 3 other new or changed
   sentences, in the module F_alarge; besides the cited lines, the modules with cited lines copy word for word these
   lines of the same release files (each release line counted once): 67 lines of Require and Import sentences; 75 lines
   of Section, Variable, Variables, Hypothesis and End sentences; 2 lines of Let definitions; 15 lines of Set and Unset
   sentences; 13 lines of Open Scope sentences; and 141 lines of Ltac definitions and Ltac redefinitions; outside the
   cited lines, the modules with cited lines hold 17 release lines whose only change is white space (line breaks or
   indentation), 9 whose only change, apart from white space, is that numbers are written as Symbols names, and 56 whose
   only change, apart from white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are written as paths
   of asan_agrees_alloc_forced_only (56 lines of Require sentences). *)
(* Modified by Theorem Labs, 2026-12: 34 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 13 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; in store_freeRS the proof that the call's writes miss the fake
   stack names the hypotheses for each range, with krange of ck/CellLia.v, in place of trying eight fixed sets of
   hypotheses in turn; store_freeRS splits the cases of the list block and of the global list only for the goals that
   name them, after the goal is split, with kfact_cases of ck/CellLia.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is new. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_kit.v, SHA-256
   f59286a80195315536eaf660a683304ade3768d7abf93e8f45adb427a2ecfb43 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_target_run.v, SHA-256
   c792e926caaced145848463fe03de27d243b885183ab74d42a2a0ace870cc69b and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C78.v, SHA-256
   421ccacc85a2fee66c10334d9805fb367fb471cd4d49eb43edfdde4708f2242e and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_4.v, SHA-256
   6abb5b3a020d4df9603d435f9e575fbedd825534398245038e5cdeffa5e5c68f and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P3.v, SHA-256
   aa8b0d1313988f8048eb9605e49a364ffede9b385045c1344ac29e7b14c633b0 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/AlrgPShared.v, SHA-256
   5e1d1ce4a5723955cc64261fd625f9cf6c2cf35ec5f46b74928ab1730c5f9a8d and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_13.v, SHA-256
   b56b6b9b02d491ef1ce0027a92dbc5a97b86c58e73fe9a32f7c7fbaf8ea728ba and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AInstanceF.v, SHA-256
   c834badb7cfc7fe658f3d72a50fa489a6cb95d9ce2779c837bd88838e7358c87; 8 files joined in one, each a module with its old
   name; items without data of asan_ubsan_agrees_alloc_forced_only/BothW/AD_kit.v; items without data of
   asan_agrees_alloc_forced_only/AsanW/AD_target_run.v; items without data of ck/C78.v; a name that holds an address
   says this target's symbol and offset; items without data of ck/C7_4.v; items without data of zshared/P3.v; items
   without data of zshared/AlrgPShared.v; items without data of ck/C8_13.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: with text from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C7_4_general.v, SHA-256
   d3f6af494dc9814f01ed06c7168e409d967f6bf0003d30460c9d0f7e945eaef9; modules added: C7_4_general, C7_4_general3; modules
   moved to other files: C7_4_general2, C8_13_general; one definition that nothing uses left out; loads and names of
   other files brought up to date; tactics called by another name; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C78_general3And7More.v, SHA-256
   d45c21ef562d02eabfe6609030c8f426ef2b39997029396f8b6c704df1e1a348; with the module paths of this target. *)
(* 8 modules, each named after the file that it was; other files name them C78_general3And7More.<module>:
   AD_kit_general, AD_target_run_general, C7_4_general, C78_general3, C7_4_general3, P3_general2, P3_general3,
   AlrgPShared_general. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation NArith.NArith.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem Riscv.Instr Riscv.Decode Riscv.DecodeC
  LinuxProcessSem.Specs.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  Printf_piecesAnd4More STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More
  AsanCtrl AsanEmbed AsanProgDepsAnd2More Prelim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit
  MachineSteps_MStateAndPropExec RunConst MachineStepsAndNumberGoals Arr RegsEquivAnd2More MemAnd3More StoreFast Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  AsanStatementsAndWalkKit_general C8_Iface_general SymStepAndSymAcc C8_1_general KitCore_general
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.

Module AD_kit_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from AsanW.AD_kit (AD_kit). *)

Module AD_kit.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.Riscv.Sem Printf_piecesAnd4More.Keeps StdioAnd5More.Stdio AsanCtrl AsanEmbed
    AsanProgDepsAnd2More.AsanProgDeps MachineSteps_MStateAndPropExec.MState
  Shadow BothRuntimeState_general2And3More.ABase_general.ABase AsanStatementsAndWalkKit_general.AMalloc_iface RunConst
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
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ATypes.
Lemma land3_range : forall c, 0 <= c -> 0 <= Z.land c 3 <= 3.
Proof.
  intros c Hc. split; [apply Z.land_nonneg; lia|].
  change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (Z.ones 2) with 3. pose proof (Z.mod_pos_bound c 4 ltac:(lia)). change (2^2) with 4. lia.
Qed.
Lemma Forall_skipn' : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n. induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|x l]; cbn; [constructor|].
  inversion H; subst. apply IH. assumption.
Qed.
Lemma unsigned_wz_mod32 : forall r, bv_unsigned (Z_to_bv 64 r) mod 2^32 = r mod 2^32.
Proof.
  intros r. rewrite unsigned_lit_wrap. apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.
Section CANSEC1.
Context {rc : runConstT}.
Definition dcli (CI : list (Z * Z)) (LB : list ablock) (SP : Z) (a : Z) : Prop :=
  aclient_addr CI LB SP a \/ (shad ATOP <= a < shad SP).
Lemma dcli_weaken : forall CI LB LB' SP SP' a,
  dcli CI LB' SP' a -> SP <= SP' -> SP' <= 2^47 -> SP mod 8 = 0 -> (forall b, In b LB' -> In b LB) -> dcli CI LB SP a.
Proof.
  intros CI LB LB' SP SP' a H HS HS' H8 HL. destruct H as [H | H].
  - left. revert H. unfold aclient_addr, in_block, in_fake. intros [X|[X|[(b & Hb & R)|(a' & X & E)]]].
    + left; lia. + right; left; exact X.
    + right; right; left. exists b. split; [apply HL; exact Hb| exact R].
    + right; right; right. exists a'. split; [| exact E].
      destruct X as [X|[X|(c & A & n & Hin & R)]]; [left; lia| right; left; exact X| right; right].
      exists c, A, n. split; [apply HL; exact Hin| exact R].
  -
    left. right; right; right. exists (8 * (a - ASHOFF)). split.
    + left. rewrite !shad_div in *. unfold ASHOFF in *. atop_facts. pose proof ATOP_al16. Z.div_mod_to_equations. lia.
    + rewrite shad_div. unfold ASHOFF. rewrite Z.mul_comm, Z.div_mul by lia. lia.
Qed.
End CANSEC1.
Definition aps_mra (s : APS) : astate * list (Z * Z) * Z := (aps_m s, aps_resv s, aps_atop s).
Section ApsKeeps.
Context {B : Type} (f : APS -> B).
Hypothesis FSO : forall v s, f (aset_so v s) = f s.
Lemma a_upd_so_k : forall g, keeps f (upd_so aps_so aset_so g).
  Proof using B f FSO. intros g. unfold upd_so. apply keeps_upd. intros s. apply FSO. Qed.
Lemma a_rd_so_k : keeps f (rd_so (St:=APS) aps_so).
  Proof using B f. unfold rd_so. keeps_tac. Qed.
Lemma a_stdout_towrite_k : keeps f (stdout_towrite aps_so aset_so).
  Proof. unfold stdout_towrite. apply a_upd_so_k. Qed.
End ApsKeeps.
End AD_kit.
End AD_kit_general.

Module AD_target_run_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from AsanW.AD_target_run
   (AD_target_run). *)

Module AD_target_run.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Arr Prelim C8_Iface_general.ABase AD_kit_general.AD_kit RegsEquivAnd2More.Frame
  MachineStepsAndNumberGoals.Step MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem
  asan_agrees_alloc_forced_only.Lib.StoreFast RunConst STRW_memsetAndRunDraw.RunDraw Stdlib.Lists.List.ListNotations.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof. induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ];
  Stdlib.micromega.Lia.lia.
Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; first [left; fp_cheap8 | right;
  fp_find8c | right; fp_find8] | ]); apply Forall_nil.
Ltac transport_after_call_of_AD_target_run segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  sf_hide_poison;
  (repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                [ first [ fp_cover8
                        | unfold sub_fp; cbn [outside]; intros; Zify.zify; xlia zchecker
                        | unfold sub_fp; cbn [outside]; sf_unhide; zify_prune_plain; intros; Zify.zify; xlia zchecker
                        | unfold sub_fp; cbn [outside]; intros; tslia ]
                | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end);
  transport_call_extra segs W m m' MU WM;
  sf_unhide.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
Import ATypes.
Definition oreg (own : option (AsanCtrl.aptr * Z)) : Z := match own with None => 0 | Some (_, D) => D end.
Definition omodel (own : option (AsanCtrl.aptr * Z)) : option AsanCtrl.aptr := match own with None => None | Some (q, _)
  => Some q end.
Section RUN.
Context {rc : runConstT}.
Variables (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB : list ablock) (A cap Lc : Z) (content : list Z).
Hypothesis FC : Forall (fun c => 0 <= c < 256) content.
Hypothesis LC : zlength content <= cap.
Hypothesis CAP : cap <= 2^26.
Hypothesis L0 : 0 <= Lc.
Hypothesis L6 : 6 + Lc <= zlength content.
Definition plen : Z := zlength content - 6 - Lc.
Definition PAY : Z := A + 6 + Lc.
Definition payload : list Z := skipn (Z.to_nat (6 + Lc)) content.
Definition cfg : Z := if 0 <? Lc then znth content 2 else 0.
Definition calls : Z := 1 + Z.land cfg 3.
Definition LBT (own : option (AsanCtrl.aptr * Z)) : list ablock :=
    match own with None => LB | Some (q, D) => HB q D plen :: LB end.
Lemma facts : 0 <= plen /\ plen < 2^26 /\ zlength payload = plen /\ 0 <= cfg < 256 /\ 1 <= calls <= 4 /\ PAY = A + 6 +
  Lc.
  Proof using rc sp A cap Lc content FC LC CAP L0 L6.
    unfold calls, cfg, plen, payload, PAY. unfold zlength in *. rewrite length_skipn.
    assert (CF : 0 <= (if 0 <? Lc then znth content 2 else 0) < 256).
    { destruct (0 <? Lc); [|lia]. unfold znth. destruct (Z.ltb_spec 2 0); [lia|].
      assert (LT : (Z.to_nat 2 < length content)%nat) by lia.
      pose proof (proj1 (Forall_forall _ _) FC _ (nth_In content 0 LT)) as X. cbn beta in X. lia. }
    pose proof (land3_range (if 0 <? Lc then znth content 2 else 0) ltac:(lia)).
    repeat split; lia.
  Qed.
End RUN.
End AD_target_run.
End AD_target_run_general.

Module C7_4_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C7_4 (F_aalloc2g). *)

Module F_aalloc2g.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Arr AsanEmbed RegsEquivAnd2More.Frame MachineStepsAndNumberGoals.Step
  MemAnd3More.Mem asan_agrees_alloc_forced_only.Lib.Tac StepFAndExecF.StepF STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import AD_target_run_general.AD_target_run.
Ltac fp_find8s X tac := first [ lazymatch goal with |- Exists _ ((?lo', _) :: _) => let Y := leftmost lo' in constr_eq X
  Y end; apply Exists_cons_hd; cbn [fst snd]; split; tac
                                    | apply Exists_cons_tl; fp_find8s X tac ].
Ltac fp_piece8 :=
  first [ lazymatch goal with |- (_ <= ?lo)%Z \/ _ => let X := leftmost lo in right; first [ fp_find8s X ltac:(fp_cheap8) | fp_find8s X ltac:(lia) ] end
        | left; fp_cheap8 | right; fp_find8c | right; fp_find8 ].
Ltac fp_cover8_general := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; fp_piece8 | ]); apply
  Forall_nil.
Ltac transport_after_call_of_F_aalloc2g segs m m' MU WM :=
  repeat match goal with E : shad _ = _ |- _ => rewrite E in MU end;
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [
              lazymatch W with context [(Z.sub (bv_unsigned ?s0) (Zpos _), bv_unsigned ?s0)] => assert_succeeds (assert (bv_unsigned s0 = hiq) by fp_cheap8) end; clear H
            | apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8_general |
        unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs;
        intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
Definition hdr_b1_mid (b1 : Z) : Z := Z.lor (Z.land (Z.lor (Z.land b1 18446744073709551612) 1) 143) 16.
End F_aalloc2g.
End C7_4_general.

Module C78_general3.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C78 (PopPShared). *)

Module PopPShared.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MachineStepsAndNumberGoals.Step
  RegsEquivAnd2More.Frame Arr asan_agrees_alloc_forced_only.Lib.Tac StepFAndExecF.ExecF StepFAndExecF.StepF
    asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast AsanCtrl AsanEmbed KitCore_general.ABase KitCore_general.ARepFrame
  RunConst STRW_memsetAndRunDraw.RunDraw SymStepAndSymAcc.SymStep.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import AD_target_run_general.AD_target_run C7_4_general.F_aalloc2g.
Ltac if_lit_of_PopPShared :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ assert_fails (idtac; match c with context [?x] => is_var x end);
            let v := eval vm_compute in c in replace c with v by (vm_compute; reflexivity); cbv iota; pcnorm
          | let K := fresh "ZK" in destruct c eqn:K; zify_cond K; try (exfalso; lia); pcnorm ]
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Stdlib.micromega.Lia.lia ::= C8_1_general.F_aunwind2.lia_of_F_aunwind2.
Ltac acc_hint_of_PopPShared :=
  lazymatch goal with
  | |- acc_in _ (Z_to_bv 64 (al_space_beg _ + 137438953472 + _ + _), _) =>
      lazymatch goal with RRI : rng _ (al_space_beg _ + 137438953472 + _) 128 |- _ => solve_acc_with RRI end
  end.
Ltac band_keep :=
  ltac2:(Ltac2.Control.enter (fun () =>
    let keep := [@CEIL; @LO; @SPR; @HC; @SP1; @SP2; @SP3; @MU; @MFA; @NF; @NF4; @BG1; @BG2; @BG3; @BG4; @BG5; @RU1; @RU2; @LSJ; @CX1; @CX2; @T1; @T2;
                 @SHB1; @SHB2; @SHB3; @SHB4; @SHB5; @Hsp; @H] in
    let ids := Ltac2.List.map_filter (fun h => let (id, body, ty) := h in
                 match body with
                 | Ltac2.Init.Some _ => Ltac2.Init.None
                 | Ltac2.Init.None =>
                     if Ltac2.List.exist (Ltac2.Ident.equal id) keep then Ltac2.Init.None
                     else match Ltac2.Env.get [id] with
                          | Ltac2.Init.Some _ => Ltac2.Init.None
                          | Ltac2.Init.None => if Ltac2.Constr.equal (Ltac2.Constr.type ty) constr:(Prop) then Ltac2.Init.Some id else Ltac2.Init.None
                          end
                 end) (Ltac2.Control.hyps ()) in
    Ltac2.Std.clear ids)).
Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof using . ltac2:(PinC.pin_clear [@d_264; @s_memcpy; @s_memset; @s_got_p40;
  @s__ZN14__interception11real_memcpyE; @AINSTANCE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
    @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZRG_d_264;
  @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s_got_p40; @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_AINSTANCE;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asanL17can_poison_memoryE;
    @ZRG_s___asan_shadow_memory_dynamic_address;
  @ZRG_s__ZN6__asan11kHighMemEndE; @ZRG_s__ZN11__sanitizer14PageSizeCachedE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_ATP88; @ZRG_ATSD; @W; @lo; @segs; @m; @za;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692; @d_732;
  @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @ZCA; @ZOK; @c; @v; @K; @m']). induction W as [|[a b] W IH]; cbn;
  intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof using . ltac2:(PinC.pin_clear [@d_264; @s_memcpy; @s_memset; @s_got_p40;
  @s__ZN14__interception11real_memcpyE; @AINSTANCE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE;
    @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZRG_d_264;
  @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s_got_p40; @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_AINSTANCE;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asanL17can_poison_memoryE;
    @ZRG_s___asan_shadow_memory_dynamic_address;
  @ZRG_s__ZN6__asan11kHighMemEndE; @ZRG_s__ZN11__sanitizer14PageSizeCachedE;
    @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_ATP88; @ZRG_ATSD; @W; @lo; @segs; @m; @za;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692; @d_732;
  @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @ZCA; @ZOK; @c; @v; @K; @m']).
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Ltac fp_cover8_general2 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; fp_piece8 | ]); apply
  Forall_nil.
Ltac transport_after_call_of_PopPShared segs m m' MU WM :=
  repeat match goal with E : shad _ = _ |- _ => rewrite E in MU end;
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [
              lazymatch W with context [(Z.sub (bv_unsigned ?s0) (Zpos _), bv_unsigned ?s0)] => assert_succeeds (assert (bv_unsigned s0 = hiq) by fp_cheap8) end; clear H
            | apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8_general2 |
        unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs;
        intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
Ltac by_GC GC := rewrite ?GC; cbn [c_mapped_user c_allocated_user c_num_freed c_mapped_free_array c_count
  cls_set_mapped_user].
Lemma aclass_eta1 : forall r x y,
  cls_set_allocated_user x (cls_set_num_freed y r) = mkAClass (c_mapped_user r) x y (c_mapped_free_array r) (c_count r).
Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @c; @v; @K; @lo; @m'; @W]).
    intros [] ? ?; reflexivity. Qed.
Lemma aclass_eta2 : forall r x y z,
  cls_set_allocated_user x (cls_set_num_freed y (cls_set_mapped_free_array z r)) = mkAClass (c_mapped_user r) x y z (c_count r).
Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @c; @v; @K; @lo; @m'; @W]).
    intros [] ? ? ?; reflexivity. Qed.
Definition fvals (au S : Z) (n : nat) : list word :=
  rev (map (fun j => Z_to_bv 64 (Z.shiftr (au + Z.of_nat j * S) 4)) (seq 0 n)).
Lemma fvals_S : forall au S n, fvals au S (Datatypes.S n) = Z_to_bv 64 (Z.shiftr (au + Z.of_nat n * S) 4) :: fvals au S n.
Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @c; @v; @K; @lo; @m'; @W]).
    intros. unfold fvals. rewrite seq_S, map_app,
  rev_app_distr. reflexivity. Qed.
Lemma fvals_length : forall au S n, length (fvals au S n) = n.
Proof using . ltac2:(PinC.pin_clear [@segs; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @c; @v; @K; @lo; @m'; @W]).
    intros. unfold fvals. rewrite length_rev,
  length_map, length_seq. reflexivity. Qed.
Definition pop_after {R} (c : Z) (k : astate -> bool -> AM R) (st1 : astate) : AM R :=
  let size := size_of_class c in
  let r1 := get_cls st1 c in
  let new_cnt := (c_mapped_user r1 - c_allocated_user r1) / size in
  let total_freed := c_num_freed r1 + new_cnt in
  ensure_free_array st1 c total_freed (fun st2 ok =>
    if negb ok then k st2 false else
    let r2 := get_cls st2 c in
    k (put_cls c (cls_set_allocated_user (c_allocated_user r2 + new_cnt * size) (cls_set_num_freed total_freed r2)) st2) true).
Section CANSEC2.
Context {rc : runConstT}.
Lemma size_of_class_pos : forall c, 1 <= c < K_NUM_CLASSES -> 32 <= size_of_class c <= 65536 /\ size_of_class c mod 32 = 0.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @c; @segs; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @v; @K; @lo; @m'; @W]).
  intros c Hc. unfold K_NUM_CLASSES in Hc.
  assert (E : c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7 \/ c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16
              \/ c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30 \/ c = 31) by lia.
  repeat (destruct E as [->|E]; [vm_compute; split; [split; discriminate| reflexivity] |]). subst. vm_compute. split; [split; discriminate| reflexivity].
Qed.
Lemma snoc_inv : forall {X} (l : list X) n, length l = Datatypes.S n -> exists l' x, l = l' ++ [x] /\ length l' = n.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @segs; @m; @za; @d_264;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm;
  @s__ZN11__sanitizer17MonotonicNanoTimeEv; @d_664; @d_668; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_692;
  @d_732; @s__ZN11__sanitizer6PrintfEPKcz; @d_780; @d_848; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @c; @v; @K; @lo; @m'; @W]).
  intros X l n HL. destruct l as [|y l0]; [cbn in HL; lia|].
  exists (removelast (y :: l0)), (last (y :: l0) y). split; [apply app_removelast_last; discriminate|].
  rewrite length_removelast by discriminate. rewrite HL. lia.
Qed.
End CANSEC2.
End PopPShared.
End C78_general3.

Module C7_4_general3.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C7_4 (F_afree_front). *)

Module F_afree_front.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu KitCore_general.ABase asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast C8_1_general.AKit STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
End F_afree_front.
End C7_4_general3.

Module P3_general2.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from P3 (P3). *)

Module P3.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Arr RegsEquivAnd2More.Frame MachineStepsAndNumberGoals.Step ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning MemAnd3More.Mem
  asan_agrees_alloc_forced_only.Lib.StoreFast asan_agrees_alloc_forced_only.Lib.Tac STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Ltac zify_pre_extra ::= atop_facts.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Arguments
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
  : simpl never.
Lemma qsz_eq0 : forall lst, lst = 0 ->
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
  lst = 8.
Proof. intros lst ->. reflexivity. Qed.
Lemma qsz_pos : forall lst, 0 < lst ->
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
  lst = 8192.
Proof. intros lst H. unfold
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz.
  destruct (Z.eqb_spec lst 0); [lia | reflexivity]. Qed.
Import AD_target_run_general.AD_target_run.
Ltac transport_after_call_of_P3 segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
End P3.
End P3_general2.

Module P3_general3.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from P3 (P3). *)

Module P3.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu AsanCtrl.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Open Scope Z_scope.
Lemma fvals_length : forall au S n, length (C78_general3.PopPShared.fvals au S n) = n.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold C78_general3.PopPShared.fvals. rewrite length_rev, length_map,
  length_seq.
  reflexivity.
  Qed.
Lemma aclass_eta0 : forall r, mkAClass (c_mapped_user r) (c_allocated_user r) (c_num_freed r) (c_mapped_free_array r) (c_count r) = r.
Proof using . ltac2:(PinC.pin_clear []). intros []; reflexivity. Qed.
Lemma firstn_S_snoc : forall {X} (l : list X) i x, nth_error l i = Some x -> firstn (Datatypes.S i) l = firstn i l ++ [x].
Proof using . ltac2:(PinC.pin_clear []).
  intros X l. induction l as [|y l IH]; intros [|i] x H; cbn in H |- *; try discriminate.
  - injection H as ->. reflexivity.
  - rewrite (IH i x H). reflexivity.
Qed.
End P3.
End P3_general3.

Module AlrgPShared_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from AlrgPShared (AlrgPShared). *)

Module AlrgPShared.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  MemAnd3More.Mem MachineStepsAndNumberGoals.Step RegsEquivAnd2More.Frame Arr
  asan_agrees_alloc_forced_only.Lib.Tac ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast KitCore_general.ABase AFreeModelAnd4More.APrimFacts
    STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Ltac zify_pre_extra ::= atop_facts.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import AD_target_run_general.AD_target_run.
Ltac eass_fast :=
  first [ match goal with H : ?T |- ?G => constr_eq T G; exact H end
        | lazymatch goal with
          | |- rw_cells _ ?m ?a _ => match goal with H : rw_cells _ m a _ |- _ => exact H end
          | |- bytes_at _ ?m ?a _ => match goal with H : bytes_at _ m a _ |- _ => exact H end
          | |- u64arr _ ?m ?a _ => match goal with H : u64arr _ m a _ |- _ => exact H end
          | |- u32arr _ ?m ?a _ => match goal with H : u32arr _ m a _ |- _ => exact H end
          | |- stk _ ?m _ _ => match goal with H : stk _ m _ _ |- _ => exact H end
          | |- mem_inv _ ?m => match goal with H : mem_inv _ m |- _ => exact H end
          end
        | eassumption ].
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof using . ltac2:(PinC.pin_clear [@s_memcpy; @s_memset; @s_got_p40;
  @s__ZN14__interception11real_memcpyE; @AINSTANCE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s__ZL11ioctl_table_p1908; @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address;
    @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ATP88; @ATSD;
  @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s_got_p40; @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_AINSTANCE;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZL11ioctl_table_p1908;
    @ZRG_s__ZN6__asanL17can_poison_memoryE;
  @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer14PageSizeCachedE; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_ATP88; @ZRG_ATSD;
    @lo; @segs; @m; @za; @d_140;
  @s__ZN11__sanitizer6ReportEPKcz; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  @ZCA; @ZOK; @ZNR; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v;
  @K]). induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros;
  subst; tauto| apply (IH x); tauto]. Qed.
Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof using . ltac2:(PinC.pin_clear [@s_memcpy; @s_memset; @s_got_p40;
  @s__ZN14__interception11real_memcpyE; @AINSTANCE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
    @s__ZL11ioctl_table_p1908; @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address;
    @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ATP88; @ATSD;
  @ZRG_s_memcpy; @ZRG_s_memset; @ZRG_s_got_p40; @ZRG_s__ZN14__interception11real_memcpyE; @ZRG_AINSTANCE;
    @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZL11ioctl_table_p1908;
    @ZRG_s__ZN6__asanL17can_poison_memoryE;
  @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s__ZN6__asan11kHighMemEndE;
    @ZRG_s__ZN11__sanitizer14PageSizeCachedE; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_ATP88; @ZRG_ATSD;
    @lo; @segs; @m; @za; @d_140;
  @s__ZN11__sanitizer6ReportEPKcz; @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992; @d_996;
  @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056; @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc;
  @ZCA; @ZOK; @ZNR; @ZOD_0; @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v;
  @K]).
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Ltac fp_cover8_general3 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; first [left; fp_cheap8 |
  right; fp_find8c | right; fp_find8] | ]); apply Forall_nil.
Ltac transport_after_call_of_AlrgPShared segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8_general3 |
        unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs;
        intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
Lemma lxor63 : forall k, 0 <= k <= 63 -> Z.lxor k 63 = 63 - k.
Proof using . ltac2:(PinC.pin_clear [@k; @segs; @m; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992;
  @d_996; @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056;
  @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @AINSTANCE;
  @s__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZL11ioctl_table_p1908; @s__ZN6__asanL17can_poison_memoryE;
    @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE;
    @s__ZN11__sanitizer21common_flags_dont_useE; @ATP88; @ATSD; @ZCA; @ZOK; @ZOD_0;
  @ZOD_1; @ZOD_2; @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]).
  apply (range_by_compute (fun k => Z.lxor k 63 = 63 - k) (fun k => Z.lxor k 63 =? 63 - k) 0 63); [| vm_compute; reflexivity].
  intros z Hz. apply Z.eqb_eq. exact Hz.
Qed.
Section CANSEC2.
Variable AINSTANCE : Z.
Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof using AINSTANCE. ltac2:(PinC.pin_clear [@AINSTANCE; @segs; @m; @za; @d_140; @s__ZN11__sanitizer6ReportEPKcz;
  @s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_784; @d_788; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_816;
  @s__ZN11__sanitizer8RawWriteEPKc; @s__ZN11__sanitizer3DieEv; @d_836; @d_868; @d_900; @d_932; @d_964; @d_992;
  @d_996; @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; @d_1056;
  @s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; @s_memcpy; @s_memset; @s_got_p40;
    @s__ZN14__interception11real_memcpyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s__ZL11ioctl_table_p1908; @s__ZN6__asanL17can_poison_memoryE; @s___asan_shadow_memory_dynamic_address;
    @s__ZN6__asan11kHighMemEndE; @s__ZN11__sanitizer14PageSizeCachedE; @s__ZN11__sanitizer21common_flags_dont_useE;
    @ATP88; @ATSD; @ZCA; @ZOK; @ZOD_0; @ZOD_1; @ZOD_2;
  @ZOD_3; @ZOD_4; @ZOD_5; @ZOD_6; @ZOD_7; @ZOD_8; @ZOD_9; @ZAL_AINSTANCE; @v; @K]). intros a n H G1 G2.
  unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
End CANSEC2.
End AlrgPShared.
End AlrgPShared_general.
