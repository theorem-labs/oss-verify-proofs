(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: memset_spec of F_memset.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; no per-build address), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_memset.v (lines 17-201: its
   definitions, tactics and lemmas, memset_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof
   using lines that clear unused section variables on 2 section lemmas; closing theorems memset_spec_c_w and
   memset_specZ_c_w (the contracts over the family's symbol record), the second's proof from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_memsetZ.v (lines 38-44: the proof of
   memset_specZ), at theorem-labs/oss-verify-proofs@07c9dc0b0c67, over the contracts' posts; a Local alias for the
   tactic ms_arr_store, renamed in StrwF. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   2 comments are reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: memcpy_i_spec of I_memcpy.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 28 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_memcpy.v (lines 20-386: its
   definitions, tactics and lemmas, memcpy_i_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-28: rt_got,
   rt_got_ric, rt_shbase, rt_inited, rt_layout, rt_real_mem), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address
   written out (the image's address range as section variables img_lo and img_hi, with the fact ZIMG that the image lies
   below ASan's low shadow; the callees' data addresses as section variables (d_808_rip, d_288_m2s_rip, d_156_miz_rip,
   d_160_miz_rip)); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); tlia likewise; Proof using lines that clear unused section variables on 12 section lemmas; closing
   theorem memcpy_c_w (the contract over the family's symbol record); in BND_ok, LWS, LW, LRS and LR, a goal of numerals
   alone is closed by a boolean computation (zg5), not lia (its proof changed). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: m2s_spec of F_m2s.v restated for any image and code address (1 function stepped by
   the shared step from code hypotheses; 8 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_m2s.v (lines 15-63: its definitions,
   tactics and lemmas, m2s_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-23, 25, 27: rt_got,
   rt_shbase, rt_layout), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address
   range as section variables img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow); lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 1 section lemma. *)
(* Modified by Theorem Labs, 2026-12: mem_is_zero_spec of F_mem_is_zero.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; 3 per-build addresses as section variables with range
   facts), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_mem_is_zero.v (lines
   16-192: its definitions, tactics and lemmas, mem_is_zero_spec among them), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's upper end as the section variable
   img_hi); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 9 section lemmas; closing theorem
   mem_is_zero_c_w (the contract over the family's symbol record); the tactic is_Zlit is renamed p1_is_Zlit. *)
(* Modified by Theorem Labs, 2026-12: rip_spec of F_rip.v restated for any image and code address (1 function stepped by
   the shared step from code hypotheses; 12 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_rip.v (lines 16-222: its definitions,
   tactics and lemmas, rip_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-23, 25, 27: rt_got,
   rt_shbase, rt_layout), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address
   range as section variables img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow; the
   callees' data addresses as section variables (d_288_m2s, d_156_miz, d_160_miz)); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 7 section lemmas; closing theorem rip_c_w (the contract over the family's symbol
   record). *)
(* Modified by Theorem Labs, 2026-12: memset_i_spec of I_memset.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 27 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_memset.v (lines 20-268: its
   definitions, tactics and lemmas, memset_i_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-28: rt_got,
   rt_got_ric, rt_shbase, rt_inited, rt_layout, rt_real_mem), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address
   written out (the image's address range as section variables img_lo and img_hi, with the fact ZIMG that the image lies
   below ASan's low shadow; the callees' data addresses as section variables (d_808_rip, d_288_m2s_rip, d_156_miz_rip,
   d_160_miz_rip)); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); tlia likewise; Proof using lines that clear unused section variables on 9 section lemmas; closing
   theorem memset_c_w (the contract over the family's symbol record). *)
(* Modified by Theorem Labs, 2026-12: stdio_write_spec of F_stdio_write.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses, __syscall_ret called through sysret_ok_spec of
   zshared/SysPShared.v in place of its steps and its items copy; 6 per-build addresses as section variables with range
   facts); file_cells, ssp_cells copied over the image variable, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdio_write.v (lines 18-468: its
   definitions, tactics and lemmas, stdio_write_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v (lines 23-28, 59-60:
   file_cells, ssp_cells), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan
   image (AsanW/AImg, AsanW/F_syscalls, AsanW/StdioFiles, AsanW/Stdio_kit, AsanW/MonadF) dropped, so that this file
   loads no image; imported at their places: the modules AImg, F_syscalls, StdioFiles, MonadF of AsanW/KitCore; the
   module SymMonadF of zshared/KitCore (which hold the names this file used from them) and Prog/ATypes (which they
   exported); required there: Prog/AGen (which they loaded, for the same effects); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 16 section lemmas; Local aliases for the tactics sys_mem_unmaps and sys_mem_write,
   renamed in SysStepF. *)
(* Modified by Theorem Labs, 2026-12: 18 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: poison_core, poison_shadow_spec, poison_core0, poison_shadow_spec0,
   poison_shadow_spec_k, poison_shadow_spec0_k of F_apoison.v, F_apoison0.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; 22 per-build addresses as section variables with range
   facts), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison.v (lines 17-165:
   its definitions, tactics and lemmas, poison_core, poison_shadow_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_apoison0.v (lines 18-178: its
   definitions, tactics and lemmas, poison_core0, poison_shadow_spec0, poison_shadow_spec_k, poison_shadow_spec0_k among
   them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan image
   (AsanW/AImg, AsanW/AProto, AsanW/ABase, AsanW/F_memset, AsanW/AKit) dropped, so that this file loads no image;
   imported at their places: the modules AImg, AProto, ABase, AKit of AsanW/KitCore (which hold the names this file used
   from them) and Spec/AsanEmbed, Prog/ATypes (which they exported); required there: LibA/SysStepF, Prog/AGen (which
   they loaded, for the same effects); lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 7 section
   lemmas; goals of numerals alone in poison_tail, poison_core, poison_shadow_spec, poison_core0 and
   poison_shadow_spec0 closed by a boolean computation (the tactic zcl_lia) in place of lia. *)
(* Modified by Theorem Labs, 2026-12: rz2log16_spec, rz2log2048_spec, rss_spec, can_poison_spec, lsan_disabled_spec,
   run_malloc_hooks_spec of F_aalloc_s.v restated for any image and code address (6 functions stepped by the shared step
   from code hypotheses; 14 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aalloc_s.v (lines 16-147: its
   definitions, tactics and lemmas, rz2log16_spec, rz2log2048_spec, rss_spec, can_poison_spec, lsan_disabled_spec,
   run_malloc_hooks_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that
   load the ASan image (AsanW/AImg, AsanW/AProto, AsanW/ABase, AsanW/AKit) dropped, so that this file loads no image;
   imported at their places: the modules AImg, AProto, ABase, AKit of AsanW/KitCore (which hold the names this file used
   from them) and Spec/AsanEmbed, Prog/ATypes (which they exported); required there: LibA/SysStepF, Prog/AGen (which
   they loaded, for the same effects); after the imports, a Local redefinition of zify_pre_extra as atop_facts, as the
   global one of AsanW/AImg (no longer loaded here) did; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 6
   section lemmas; closing theorems rz2log16_c_w, rz2log2048_c_w, rss_c_w, can_poison_c_w, lsan_disabled_c_w,
   run_malloc_hooks_c_w (the contracts over the family's symbol record). *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega
   and from asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same
   tactic bodies as before; the redefinition of zify_pre_extra in AsanW/AImg.v is Local now. *)
(* Modified by Theorem Labs, 2026-12: classblock_spec, calloc_hit_gen, calloc_pre_gen, calloc_popj_gen of F_acache3.v,
   F_acache4.v restated for any image and code address (1 function stepped by the shared step from code hypotheses; 15
   per-build addresses as section variables with range facts); cache_hit_post, calloc_pre_post copied over the image
   variable, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache3.v (lines
   17-126: its definitions, tactics and lemmas, classblock_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache4.v (lines 17-208: its
   definitions, tactics and lemmas, calloc_hit_gen, calloc_pre_gen, calloc_popj_gen among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache.v (lines 29-39:
   cache_hit_post); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache2.v (lines
   28-38: calloc_pre_post), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan
   image (AsanW/AImg, AsanW/AProto, AsanW/ABase, AsanW/AKit, AsanW/F_acache, AsanW/F_acache2) dropped, so that this file
   loads no image; imported at their places: the modules AImg, AProto, ABase, AKit of AsanW/KitCore (which hold the
   names this file used from them) and Spec/AsanEmbed, Prog/ATypes (which they exported); required there: LibA/SysStepF,
   Prog/AGen (which they loaded, for the same effects); after the imports, a Local redefinition of zify_pre_extra as
   atop_facts, as the global one of AsanW/AImg (no longer loaded here) did; lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused
   section variables on 15 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: uchain named from its one definition in lib/A/Prog/AGen.v; asan_inited_spec,
   get_current_thread_spec, stack_top_spec, stack_bottom_spec, uwf_loop, unwind_fast_spec, unwind_impl_spec,
   unwind_fast_spec0, unwind_impl_spec0 of F_aunwind.v, F_aunwind2.v restated for any image and code address (9
   functions stepped by the shared step from code hypotheses; 15 per-build addresses as section variables with range
   facts); uchain_frame copied over the image variable; asan_inited_spec in a section of its own, over the code and
   range facts of AsanInited only (other walks call it), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind.v (lines 17-463: its
   definitions, tactics and lemmas, asan_inited_spec, get_current_thread_spec, stack_top_spec, stack_bottom_spec,
   uwf_loop, unwind_fast_spec, unwind_impl_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aunwind2.v (lines 17-153: its
   definitions, tactics and lemmas, unwind_fast_spec0, unwind_impl_spec0 among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (lines 153-170: uchain_frame),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan image (AsanW/AImg,
   AsanW/AProto, AsanW/ABase, AsanW/AKit) dropped, so that this file loads no image; imported at their places: the
   modules AImg, AProto, ABase, AKit of AsanW/KitCore; the module ZAKit of zshared/KitCore (which hold the names this
   file used from them) and Spec/AsanEmbed, Prog/ATypes (which they exported); required there: LibA/SysStepF, Prog/AGen
   (which they loaded, for the same effects); after the imports, a Local redefinition of zify_pre_extra as atop_facts,
   as the global one of AsanW/AImg (no longer loaded here) did; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section
   variables on 11 section lemmas; closing theorems asan_inited_c_w, get_current_thread_c_w, stack_top_c_w,
   stack_bottom_c_w, unwind_fast_spec_c_w, unwind_fast_spec0_c_w, unwind_impl_spec_c_w, unwind_impl_spec0_c_w (the
   contracts over the family's symbol record). *)
(* Modified by Theorem Labs, 2026-12: read_i_spec of I_read.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 37 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_read.v (lines 22-322: its definitions,
   tactics and lemmas, read_i_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-23, 25-27, 30:
   rt_got, rt_shbase, rt_inited, rt_layout, rt_real_read), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the calls of
   TriPShared, SysPShared, RipPShared give their image range and data addresses by unification with the facts passed and
   the range fact by lia; the Requires of the files that load the ASan image (AsanW/AImg, AsanW/RtCells,
   AsanW/F_syscalls, AsanW/F_tryinit, AsanW/F_rip) dropped, so that this file loads no image; imported at their places:
   the modules AImg, F_syscalls of AsanW/KitCore (which hold the names this file used from them); required there:
   Prog/AGen (which they loaded, for the same effects); a Local alias for the tactic ipost, renamed in SysStepF. *)
(* Modified by Theorem Labs, 2026-12: tryinit_spec of F_tryinit.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 2 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_tryinit.v (lines 15-47: its
   definitions, tactics and lemmas, tryinit_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 26: rt_inited), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address range as section variables
   img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 2 section lemmas; closing theorem tryinit_c_w (the contract over the family's
   symbol record), from the walk tryinit_w that ends in a continuation (tryinit_spec now follows from it). *)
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
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: package 7's walks over the code hypothesis (each function's code words at a
   section variable, with its callees' contracts as hypotheses), one walk for both ASan builds where their masked code
   is the same, made from the walks at fixed addresses in
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CrcA_cop.v (lines 17-22, 24-32, 34-35,
   43-45, 48-57, 60-129, 132-144, 148-158: bstepA14, bstepA14_range, landM32A14, ST, cop14_exit, cop14_loop, cop14_run
   and the proof of crc32_combine_op_proofA);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlA_wrap.v (lines 20-28, 30-37: the
   proofs of adler32_proofA and adler32_null_proofA);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlA_comb.v (lines 17-97: the proof of
   adler32_combine_proofA); and copies of the arithmetic facts that these walks use, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/CrcAGlue.v (lines 61-68, 70-74, 84-91,
   93-94, 97-103, 105-108, 110-116, 118-124, 189-198, 206-215, 217-226: land_pow2_l, land_ones_l, mod_pow2_succ,
   pow2_le_31, mm_loop_unfold, mm_loop_skip, mm_loop_exit, mm_loop_go, sra63_odd, lxor_range64, lxor_range32);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlAGlue.v (lines 16-22, 25-32, 34-43,
   45-54, 59-60, 63-64, 66-67, 69-70, 72-73, 75-79, 81-84, 86-87: hi16_mach, land_negflag, csub_mach, csub16_mach,
   csub_le, amag_t, amag_q, amag_t_mach, amag_q_div, amag_t_range, amag_v_range, amag_q_range, amag_mod);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlACGlue.v (lines 16-30, 32-35, 40-41,
   43-44, 46-47, 49-50, 52-53, 55-56, 61-64, 66-67, 69-70, 72-86, 90-95, 97-101, 103-109: c_lo1, c_lo2, c_hi1, c_hi2,
   c_rem, c_pr, c_q2, c_s2m, c_S1, c_S2, c_c1, c_f1, c_c2, c_f2, adlc_val, c_lo1_range, c_lo2_range, c_hi1_range,
   c_hi2_range, c_rem_val, c_rem_range, c_pr_range, c_q2_val, c_s2m_val, c_s2m_range, c_q2_range, csub_if, csub2_if,
   adlc_val_model, zext_swrap32_small, add_neg_mach, csel_mach; with the Proof using lines of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/AdlACGlue.v, sha256
   aed029bb2a7474031905f5ed17003afa69c06bf8839a9d7e3d9d41c8d4a73e55, which are not in the release), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; in the arithmetic facts, the crc32_combine_op lemmas and walk and the
   adler32_combine_ walk, a goal of numerals alone (no variable, no evar) is closed by a boolean computation over its
   numerals (Local Ltac zg5), not by lia. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: drain_norecycle_spec of F_adrain.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; 6 per-build addresses as section variables with range
   facts), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_adrain.v (lines 17-115:
   its definitions, tactics and lemmas, drain_norecycle_spec among them), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan image (AsanW/AImg,
   AsanW/ABase, AsanW/AQConst, AsanW/ABytes, AsanW/AKit, AsanW/AKit2, AsanW/AKitQ) dropped, so that this file loads no
   image; imported at their places: the modules AImg, ABase, AKit, AKit2, AKitQ of AsanW/KitCore; the module ZAKitQ of
   zshared/KitCore; AsanW/KitCells (which hold the names this file used from them) and Prog/ATypes (which they
   exported); required there: LibA/SysStepF, Prog/AGen (which they loaded, for the same effects); after the imports, a
   Local redefinition of zify_pre_extra as atop_facts, as the global one of AsanW/AImg (no longer loaded here) did;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 1 section lemma; drain_norecycle_spec's proof no
   longer unfolds the kit name AINSTANCE. *)
(* Modified by Theorem Labs, 2026-12: enqueue_new_spec, enqueue_append_spec of F_aenqueue.v and enqueue_to_refill_spec,
   enqueue_from_refill_spec of F_aenqueueR.v restated for any image and code address (1 function stepped by the shared
   step from code hypotheses; 10 per-build addresses as section variables with range facts; the refill lemmas in a
   section of their own, with a range fact for d_104 - 0x20 and their own step tactics), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aenqueue.v (lines 17-225: its
   definitions, tactics and lemmas, enqueue_new_spec, enqueue_append_spec among them) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aenqueueR.v (lines 17-222: its
   definitions, tactics and lemmas, enqueue_to_refill_spec, enqueue_from_refill_spec among them), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; the Requires of the files that load the ASan image (AsanW/AImg,
   AsanW/ABase, AsanW/AQConst, AsanW/ABytes, AsanW/AKit, AsanW/AKit2, AsanW/AKitQ) dropped, so that this file loads no
   image; imported at their places: the modules AImg, ABase, AKit, AKit2, AKitQ of AsanW/KitCore; the module ZAKitQ of
   zshared/KitCore; AsanW/KitCells (which hold the names this file used from them) and Prog/ATypes (which they
   exported); required there: LibA/SysStepF, Prog/AGen (which they loaded, for the same effects); lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines
   that clear unused section variables on 4 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; comments that gave
   a merged file's path give its new place; lines that got too long are broken; 2 comments are reworded in the modules
   DrainPShared (1), EnqPShared (1); 2 comments are removed in the modules DrainPShared (1), EnqPShared (1); a new
   comment says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/DrainPShared.v,
   sha256 7c8b70a55cde91e31fa1e69519f3915443bac174cd22179851238b94b112a550;
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/EnqPShared.v,
   sha256 6021633c88207ed3fafe5ca7420063a1a0d0d4d8e2beb2579aea53709abd9af5. *)
(* Modified by Theorem Labs, 2026-12: the closing theorems over the ASan record of exit's prefix contract, of
   printf_common's two contracts and of __towrite's contract; the premises of the first restate
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AF_atexit.v (lines 56, 87-88: atx_addr
   and the statement of atx_exit_munch); pcw_side and the proofs of printf_common_d_w and printf_common_toobig_w follow
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_formats.v (lines 49-64, 80-89,
   91-100: pci and the proofs of printf_common_d_spec and printf_common_toobig_spec), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; in a module P5pc, the walk of printf_common for any build of the ASan
   family over code hypotheses, its callees (internal_strlen, internal_strchr, internal_memset, format_get_value_size
   and __asan_region_is_poisoned) as contract hypotheses and the strings it reads as one fact, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_lib.v (lines 28-33, 36-37,
   39-40, 42-46, 48-63, 66-74, 77-79, 82-98, 101-107, 110-112, 115-118, 121-123, 125-127, 129-132, 134-136, 138-140,
   142-149: norm_sub, zs, le1_unsigned8, unsigned_lit8, bytes_eq_of_unsigned, rw_cells_recell_mid, recell (cbn and
   reflexivity in place of cbv and vm_compute), rw_cells_join, chunk_split, chunk_join, u8arr_of_chunk, zcells0,
   B_FLAGS, B_JZT, B_CCSS, B_AEFG, B_CS, B_CSB and B_SS, these 19 not renamed, and flags_bytes, jzt_bytes, ccss_bytes,
   aefg_bytes, cs_bytes, csb_bytes and ss_bytes, these 7 renamed with pcw_, with addresses as parameters and the steps
   of img_str inline, noz_tac (cbn in place of cbv), flags_noz, jzt_noz, ccss_noz, aefg_noz, cs_noz, csb_noz, ss_noz
   and dioux_noz (over fgvs.B_DIOUX));
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg, written
   out with the image's bounds as parameters);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_common.v (lines 28-684: the
   sections CANSEC1 and PC, their definitions and lemmas renamed with pcw_, over code hypotheses for any build), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; and copied from
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer15internal_strlenEPKc_c.v (lines 50-59: the
   statement of istrlen_c), projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZN11__sanitizer15internal_strchrEPKci_c.v
   (lines 57-67: the statement of istrchr_c),
   projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/__sanitizer_internal_memset_c.v (lines 118-127: the statement of
   imemset_specZ_c), projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/_ZL21format_get_value_sizecPKcb_c.v (lines 71-80:
   the statement of fgvs_c) and projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/__asan_region_is_poisoned_c.v (lines
   48-50, 52, 54, 68-82: rt_got, rt_shbase, rt_layout and the statement of rip_c), over field Variables in place of
   the record's fields, the statements as contract hypotheses with rng_aimg written out; in the lemmas pcw_BL_ok,
   pcw_L_entry, pcw_L_head, pcw_cfacts, pcw_sfacts, pcw_L_dirB, pcw_L_last, pcw_BND_ok, pcw_LS_E, pcw_LS_C and
   pcw_L_dirS, the theorems pcw_printf_common_int1 and pcw_printf_common_str1 and the tactic unland, a goal of
   numerals alone closed by a boolean computation (zg5), not lia. *)
(* Modified by Theorem Labs, 2026-12: 20 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 4 comments are reworded. *)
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
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/MemsetShared.v, SHA-256
   00556ea88c796f54cbd1bd3a38bee73357c5ad215ee51944808fe2867cfa5139 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/ImcPShared.v, SHA-256
   17c1216086e53d1173cd8747fc718d3dbbf17de816860a50e20c9538a4ebfc79 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/M2sPShared.v, SHA-256
   1ae5b675c93f58046aa7ff4402abac1747996f650997a299a06ea5362fb4fa4f and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/MizPShared.v, SHA-256
   3dae3464c2e0f1fb512b8f7acbcbeada01dbdd3aa7c24811c4c7b80a1cbf440c and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/RipPShared.v, SHA-256
   41e540302f47098c0c6e34bfee9905b08aa1cec89d6a5ac10695365a0c221cdd and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/ImsPShared.v, SHA-256
   f84fdc72e83480da8f8fd33ebd861077e3b30f0a7478259b8358ec31a637b0f4 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/StwPShared.v, SHA-256
   832c9c9e692af203409a559485f8f901be917d73565194b96646ded89834da9f and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/PoisonQShared.v, SHA-256
   3e6ba04c6961e5978c0b7e721a078d77508cb54833356949de5b593773215f44 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/AalsPShared.v, SHA-256
   1b15389de0562f660fa1ffedb4aa7e3e8698aa71f5be0873606cc0cf699a585d and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/Acache4PShared.v, SHA-256
   b84a0b828a94694db50efe1001f9dcf7779a1db59df3ff11fc51782889b51ffa and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/UnwQShared.v, SHA-256
   d8a742e8421144a24da4a551d737f57bccb6a7da2bdbecee934c304c66969426 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/IrdPShared.v, SHA-256
   b254e36e8b4f3b9d77782cd7cabe3f2a473388ec9f8cf52d2c7283c49a5e8ee5 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/TriPShared.v, SHA-256
   436cd45e9880f5f84825c41a0980d1f00307559a4be5af66fc38c6885489793b and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P3.v, SHA-256
   aa8b0d1313988f8048eb9605e49a364ffede9b385045c1344ac29e7b14c633b0 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P7.v, SHA-256
   78b831461f2afebdfbdf5641c9df3baaae281e5c8907effbef39278b28e151b3 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SharedRuntimeWalks.v, SHA-256
   a4a53fc539f2ca1cfd9fd82b72bfe32b7ad238903d6e43ac5e15b5fc7a631112 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P5t.v, SHA-256
   5ee705f9260be4ae51577ac02c5a7fc09f91e15b374bdc4f49da5c4bd229db66 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/AlrgPShared.v, SHA-256
   5e1d1ce4a5723955cc64261fd625f9cf6c2cf35ec5f46b74928ab1730c5f9a8d; 18 files joined in one, each a module with its old
   name; the lists of instruction words of its source; without texts that nothing in this library uses; comments added
   or reworded. *)
(* Modified by Theorem Labs, 2026-12: comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P3CodeAnd17More.v, SHA-256
   f13e9ce2f637dbd671394bb244cc50c5c61f0942477c365366e8ef3cb6d7f4dd; with the module paths of this target. *)
(* 18 modules, each named after the file that it was; other files name them P3CodeAnd17More.<module>:
   MemsetSharedCode, ImcPSharedCode, M2sPSharedCode, MizPSharedCode, RipPSharedCode, ImsPSharedCode, StwPSharedCode,
   PoisonQSharedCode, AalsPSharedCode, Acache4PSharedCode, UnwQSharedCode, IrdPSharedCode, TriPSharedCode, P3Code,
   P7Code, SharedRuntimeWalksCode, P5tCode, AlrgPSharedCode. *)
From Stdlib Require ZArith.ZArith Lists.List.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More.

Module MemsetSharedCode.
(** The instructions of the functions that MemsetShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition memset_items : list item := [IW 0x0e060a63; IW 0x00b50023; IW 0x00c506b3; IW 0x00300713; IW 0xfeb68fa3; IW
  0x0ee66063; IW 0x00b500a3;
  IW 0x00b50123; IW 0x00700713; IW 0xfeb68ea3; IW 0xfeb68f23; IW 0x0ce66463; IW 0x00b501a3; IW 0x00900793;
  IW 0xfeb68e23; IW 0x0af66c63; IW 0x40a006bb; IW 0x03859813; IW 0x101015b7; IW 0x0036f693; IW 0x00459713;
  IW 0x40d60633; IW 0x00d505b3; IW 0x10070693; IW 0xffc67713; IW 0x02d83633; IW 0x00c5a023; IW 0x00e586b3;
  IW 0xfec6ae23; IW 0x08f76063; IW 0x00c5a223; IW 0x00c5a423; IW 0x01900793; IW 0xfec6aa23; IW 0xfec6ac23;
  IW 0x06f76463; IW 0x00c5a623; IW 0x00c5a823; IW 0x00c5aa23; IW 0x00c5ac23; IW 0x0045f793; IW 0x02000813;
  IW 0x01878793; IW 0x40f70733; IW 0xfec6a223; IW 0xfec6a423; IW 0xfec6a623; IW 0xfec6a823; IW 0x03076a63;
  IW 0x02061613; IW 0x00f585b3; IW 0x02065693; IW 0x00d66633; IW 0x01f00693; IW 0x00c5b023; IW 0x00c5b423;
  IW 0x00c5b823; IW 0x00c5bc23; IW 0xfe070713; IW 0x02058593; IW 0xfee6e4e3; IW 0x00008067].
End MemsetSharedCode.

Module ImcPSharedCode.
(** The instructions of the functions that ImcPShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __interceptor_memcpy_items (d_52 d_116 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440
  d_448 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
  s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
  s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
  s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z) : list item := [IW 0x81010113; IW
  0x7e113423; IW 0x7e813023; IW 0x7c913c23; IW 0x7d213823; IW 0x7d313423; IW 0x7d413023;
  IW 0x7b513c23; IW 0x7b613823; IW 0x7b713423; IW 0x7b813023; IW 0x7f010413; IW 0xf8010113; IA 13 d_52;
  IL (load_word 3 13 13) d_52 4; IW 0x0006c683; IW 0x0e068a63; IW 0x80040a93; IW 0xf98a8a93; IW 0x00c589b3;
  IW 0x00c50a33; IW 0x00b50663; IW 0x0145f463; IW 0x1b356e63; IW 0xfff5c693; IW 0x26c6e863; IW 0xfbf60b13;
  IW 0xfbf00693; IW 0x2f66f663; IA 13 d_116; IL (load_word 3 13 13) d_116 4; IW 0x0006b703; IW 0xfff98993;
  IW 0x0035d693; IW 0x0039d793; IW 0x00d706b3; IW 0x00f70733; IW 0xff86f793; IW 0xff877813; IW 0x0007b783;
  IW 0x00083803; IW 0x00f867b3; IW 0x2a079e63; IW 0xfff54693; IW 0x0cc6ee63; IW 0xfbf00693; IW 0x1566fc63;
  IA 13 d_116; IL (load_word 3 13 13) d_116 4; IW 0x0006b703; IW 0xfffa0a13; IW 0x00355693; IW 0x003a5793;
  IW 0x00d706b3; IW 0x00f70733; IW 0xff86f793; IW 0xff877813; IW 0x0007b783; IW 0x00083803; IW 0x00f867b3;
  IW 0x36079a63; IA 13 d_244; IL (load_word 3 13 13) d_244 4; IW 0x000680e7; IW 0x08010113; IW 0x7e813083;
  IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983; IW 0x7c013a03; IW 0x7b813a83; IW 0x7b013b03;
  IW 0x7a813b83; IW 0x7a013c03; IW 0x7f010113; IW 0x00008067; IW 0x00060913; IW 0x00058993; IW 0x00050493;
  IJ 1 s__ZN6__asan10AsanInitedEv; IW 0x00098593; IW 0x00090613; IW 0x00050693; IW 0x00048513; IW 0xfa0690e3;
  IW 0x08010113; IW 0x7e813083; IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983; IW 0x7c013a03;
  IW 0x7b813a83; IW 0x7b013b03; IW 0x7a813b83; IW 0x7a013c03; IW 0x7f010113; IJ 0 s___sanitizer_internal_memcpy;
  IW 0x80040693; IW 0xfa868693; IW 0x80040713; IW 0xf9870713; IW 0x7ff70b93; IW 0x000bb4a3; IW 0x00dab023;
  IW 0x000ab423; IW 0x00060493; IW 0x00058993; IW 0x00050913; IJ 1 c_440; IW 0x00050593; IA 10 d_448;
  IL (load_word 3 10 10) d_448 4; IW 0x02154703; IW 0x008bb4a3; IW 0x80040513; IW 0xf9850513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040613;
  IW 0xf9860613; IW 0x00090513; IW 0x00048593;
  IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0x00090513;
  IW 0x00098593; IW 0x00048613; IW 0xfbf00693; IW 0xeb66e8e3; IW 0x28061463; IW 0xee1ff06f; IW 0x00050493;
  IW 0x00058913; IW 0x00060b13; IW 0x80040513; IW 0xfa850513; IW 0x80040593; IW 0xf9858593; IW 0x7ff58b93;
  IW 0x000bb4a3; IW 0x00aab023; IW 0x000ab423; IJ 1 c_440; IW 0x00050593; IA 10 d_448;
  IL (load_word 3 10 10) d_448 4; IW 0x02154703; IW 0x008bb4a3; IW 0x80040513; IW 0xf9850513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IA 10 d_628;
  IL (addi_word 10 10) d_628 4; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x04051063; IJ 1 c_644;
  IW 0x00050a63; IW 0x80040513; IW 0xf9850513; IJ 1 c_660; IW 0x02051463; IA 10 d_628;
  IL (addi_word 10 10) d_628 4; IW 0x80040793; IW 0xf9878793; IW 0x00048593; IW 0x000b0613; IW 0x00090693;
  IW 0x000b0713;
  IJ 1 s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
  IW 0x000b0613; IW 0x00090593; IW 0x00048513; IW 0xfff94693; IW 0xd966fce3; IW 0x80040693; IW 0xfa868693;
  IW 0x80040713; IW 0xf9870713; IW 0x7ff70b93; IW 0x000bb4a3; IW 0x00dab023; IW 0x000ab423; IW 0x00060493;
  IW 0x00058913; IW 0x00050b13; IJ 1 c_440; IW 0x00050593; IA 10 d_448; IL (load_word 3 10 10) d_448 4;
  IW 0x02154703; IW 0x008bb4a3; IW 0x80040513; IW 0xf9850513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
  IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040613; IW 0xf9860613; IW 0x00090513;
  IW 0x00048593; IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
  IW 0x000b0513; IW 0x00090593; IW 0x00048613; IW 0xfbf48b13; IW 0xfbf00693; IW 0xd166eee3; IW 0x02061e63;
  IW 0xd4dff06f; IW 0x00070783; IW 0x0079f813; IW 0x00f038b3; IW 0x00f827b3; IW 0x0017c793; IW 0x00f8f7b3;
  IW 0x00e6fa63; IW 0x0006c803; IW 0x00168693; IW 0x00f867b3; IW 0xfee69ae3; IW 0x0ff7f693; IW 0xd0068ce3;
  IW 0x00050b93; IW 0x00058513; IW 0x00058c13; IW 0x00060593; IW 0x00060493; IJ 1 s___asan_region_is_poisoned;
  IW 0x000c0593; IW 0x00048613; IW 0x00050913; IW 0x000b8513; IW 0xce0906e3; IA 10 d_628;
  IL (addi_word 10 10) d_628 4; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x000c0593; IW 0x00048613;
  IW 0x00050693; IW 0x000b8513; IW 0xcc0696e3; IJ 1 c_644; IW 0x16050c63; IW 0x80040513; IW 0xfa850513;
  IW 0x80040593; IW 0xf9858593; IW 0x7ff58993; IW 0x0009b4a3; IW 0x00aab023; IW 0x000ab423; IJ 1 c_440;
  IW 0x00050593; IA 10 d_448; IL (load_word 3 10 10) d_448 4; IW 0x02154703; IW 0x0089b4a3; IW 0x80040513;
  IW 0xf9850513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
  IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513; IW 0xf9850513; IJ 1 c_660;
  IW 0x00050693; IW 0x00040993; IW 0x00048613; IW 0x000c0593; IW 0x000b8513; IW 0xc40698e3; IW 0x1040006f;
  IW 0x00070783; IW 0x007a7813; IW 0x00f038b3; IW 0x00f827b3; IW 0x0017c793; IW 0x00f8f7b3; IW 0x00e6fa63;
  IW 0x0006c803; IW 0x00168693; IW 0x00f867b3; IW 0xfee69ae3; IW 0x0ff7f693; IW 0xc60680e3; IW 0x00050493;
  IW 0x00058b13; IW 0x00060593; IW 0x00060913; IJ 1 s___asan_region_is_poisoned; IW 0x000b0593; IW 0x00090613;
  IW 0x00050993; IW 0x00048513; IW 0xc2098ce3; IA 10 d_628; IL (addi_word 10 10) d_628 4;
  IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x000b0593; IW 0x00090613; IW 0x00050693; IW 0x00048513;
  IW 0xc0069ce3; IJ 1 c_644; IW 0x0c050263; IW 0x80040513; IW 0xfa850513; IW 0x80040593; IW 0xf9858593;
  IW 0x7ff58a13; IW 0x000a34a3; IW 0x00aab023; IW 0x000ab423; IJ 1 c_440; IW 0x00050593; IA 10 d_448;
  IL (load_word 3 10 10) d_448 4; IW 0x02154703; IW 0x008a34a3; IW 0x80040513; IW 0xf9850513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
  IW 0xf9850513; IJ 1 c_660; IW 0x00050693; IW 0x00040a13; IW 0x00090613; IW 0x000b0593; IW 0x00048513;
  IW 0xb8069ee3; IW 0x0500006f; IW 0x00040993; IJ 1 c_440; IA 11 d_1384; IL (load_word 3 11 11) d_1384 4;
  IW 0x00bab023; IW 0x80040613; IW 0xf9860613; IW 0x00098593; IW 0x00090693; IW 0x00000713; IW 0x00048793;
  IW 0x00000813; IW 0x00000893; IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x000b8513; IW 0x000c0593;
  IW 0x00048613; IW 0xb09ff06f; IW 0x00040a13; IJ 1 c_440; IA 11 d_1384; IL (load_word 3 11 11) d_1384 4;
  IW 0x00bab023; IW 0x80040613; IW 0xf9860613; IW 0x00100713; IW 0x000a0593; IW 0x00098693; IW 0x00090793;
  IW 0x00000813; IW 0x00000893; IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x00048513; IW 0x000b0593;
  IW 0x00090613; IW 0xb09ff06f].
End ImcPSharedCode.

Module M2sPSharedCode.
(** The instructions of the functions that M2sPShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition m2s_items (d_0 d_32 d_40 d_68 d_108 d_284 d_288 c_312 : Z) : list item := [IA 11 d_0; IL (load_word 3 11 11)
  d_0 4; IW 0x0005b583; IW 0xfff58613; IW 0x00c5b6b3; IW 0xfff68693;
  IW 0x00c6f6b3; IW 0x04a6f263; IA 13 d_32; IL (load_word 3 13 13) d_32 4; IA 14 d_40;
  IL (load_word 3 14 14) d_40 4; IW 0x0006b803; IW 0x00073683; IW 0xfff80793; IW 0x00a7f463; IW 0x02a6f063;
  IA 14 d_68; IL (load_word 3 14 14) d_68 4; IW 0x00073283; IW 0x0032d713; IW 0x00b708b3; IW 0x00a2ea63;
  IW 0x00a8f863; IW 0x00355513; IW 0x00a58533; IW 0x00008067; IA 5 d_108; IL (load_word 3 5 5) d_108 4;
  IW 0x04e2c283; IW 0x08029e63; IW 0x04080063; IW 0x00385813; IW 0x00c80833; IW 0x06a87063; IW 0x00158813;
  IW 0x00a7e863; IW 0x0036d793; IW 0x010787b3; IW 0xfcf572e3; IW 0x00168693; IW 0x06d56863; IW 0x01070733;
  IW 0x00375713; IW 0x00c70633; IW 0xfaa676e3; IW 0x05c0006f; IW 0x04058463; IW 0x00365693; IW 0x00b686b3;
  IW 0x00068663; IW 0x00168693; IW 0x04d56263; IW 0x00188893; IW 0x0038d693; IW 0x00c68633; IW 0xf8a670e3;
  IW 0x0300006f; IW 0xf6058ce3; IW 0x00365613; IW 0x00b60633; IW 0xf60606e3; IW 0x00160613; IW 0xf6c572e3;
  IW 0x0140006f; IW 0x00170713; IW 0x00375713; IW 0xfff70713; IW 0xf4a778e3; IW 0xff010113; IW 0x00113423;
  IA 10 d_284; IA 11 d_288; IL (addi_word 10 10) d_284 8; IL (addi_word 12 11) d_288 8; IW 0x17700593;
  IW 0x00000693; IW 0x00000713; IJ 1 c_312].
End M2sPSharedCode.

Module MizPSharedCode.
(** The instructions of the functions that MizPSharedAnd2More.v (module MizPShared) walks, once for every build: the
    words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition _ZN11__sanitizer11mem_is_zeroEPKcm_items (d_156 d_160 s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z) : list
  item := [IW 0xff010113; IW 0x00113423; IW 0x00058693; IW 0x00100713; IW 0x02871713; IW 0x00170593; IW 0x08b6f263;
  IW 0x00000593; IW 0x00d50733; IW 0x00750793; IW 0xff87f793; IW 0xff877613; IW 0x02f57463; IW 0x02068263;
  IW 0x00000593; IW 0x00150693; IW 0x00068813; IW 0xfff6c683; IW 0x00d5e5b3; IW 0x00f87663; IW 0x00180693;
  IW 0xfee866e3; IW 0x00c7fa63; IW 0x0007b683; IW 0x00878793; IW 0x00b6e5b3; IW 0xfec7eae3; IW 0x02a66063;
  IW 0x00e67e63; IW 0x40c70733; IW 0x00064503; IW 0xfff70713; IW 0x00a5e5b3; IW 0x00160613; IW 0xfe0718e3;
  IW 0x0015b513; IW 0x00813083; IW 0x01010113; IW 0x00008067; IA 10 d_156; IA 11 d_160;
  IL (addi_word 10 10) d_156 8; IL (addi_word 12 11) d_160 8; IW 0x12b00593;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].
End MizPSharedCode.

Module RipPSharedCode.
(** The instructions of the functions that ImsPSharedAndRipPShared.v (module RipPShared) walks, once for every build:
    the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __asan_region_is_poisoned_items (d_44 d_76 d_84 d_112 c_228 s__ZN11__sanitizer11mem_is_zeroEPKcm d_420 d_772
  d_776 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_808 : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW
  0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
  IW 0x01513423; IW 0x14058c63; IW 0x00058493; IW 0x00050413; IA 10 d_44; IL (load_word 3 21 10) d_44 4;
  IW 0x000ab583; IW 0xfff58513; IW 0x00a5b633; IW 0xfff60613; IW 0x00a67633; IW 0x04867263; IA 13 d_76;
  IL (load_word 3 13 13) d_76 4; IA 14 d_84; IL (load_word 3 14 14) d_84 4; IW 0x0006b803; IW 0x00073683;
  IW 0xfff80793; IW 0x0087f463; IW 0x0286f063; IA 14 d_112; IL (load_word 3 14 14) d_112 4; IW 0x00073283;
  IW 0x0032d713; IW 0x00b708b3; IW 0x1282e063; IW 0x1088fe63; IW 0x00848933; IW 0x05267263; IA 12 d_76;
  IL (load_word 3 12 12) d_76 4; IA 13 d_84; IL (load_word 3 13 13) d_84 4; IW 0x00063783; IW 0x0006b603;
  IW 0xfff78713; IW 0x01277463; IW 0x03267063; IA 13 d_112; IL (load_word 3 13 13) d_112 4; IW 0x0006b883;
  IW 0x0038d693; IW 0x00b68833; IW 0x1328e463; IW 0x13287263; IW 0x23247863; IW 0x00740513; IW 0xff857513;
  IW 0xff897a13; IJ 1 c_228; IW 0x00050993; IW 0x000a0513; IJ 1 c_228; IW 0x000ab583; IW 0x00345613;
  IW 0x00c58633; IW 0x00060603; IW 0x00060663; IW 0x00747693; IW 0x02c6d063; IW 0xfff90913; IW 0x00395613;
  IW 0x00c585b3; IW 0x00058583; IW 0x04058263; IW 0x00797613; IW 0x02b64e63; IW 0x000ab503; IW 0x00040593;
  IW 0x0140006f; IW 0x00140413; IW 0xfff48493; IW 0x00158593; IW 0x1e048063; IW 0x00345613; IW 0x00c50633;
  IW 0x00060603; IW 0xfe0602e3; IW 0x0075f693; IW 0xfcc6cee3; IW 0x01c0006f; IW 0x00a9fa63; IW 0x413505b3;
  IW 0x00098513; IJ 1 s__ZN11__sanitizer11mem_is_zeroEPKcm; IW 0xfa050ce3; IW 0x00000413; IW 0x00040513;
  IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83;
  IW 0x04010113; IW 0x00008067; IA 5 d_420; IL (load_word 3 5 5) d_420 4; IW 0x04e2c283; IW 0xfc0296e3;
  IW 0x08080c63; IW 0x00385813; IW 0x00a80833; IW 0x0e887263; IW 0x00158813; IW 0x0087e863; IW 0x0036d793;
  IW 0x010787b3; IW 0xeaf47ce3; IW 0x00168693; IW 0xfad460e3; IW 0x01070733; IW 0x00375713; IW 0x00a70733;
  IW 0xea8770e3; IW 0xf8dff06f; IA 17 d_420; IL (load_word 3 17 17) d_420 4; IW 0x04e8c883; IW 0x00088663;
  IW 0x00090413; IW 0xf75ff06f; IW 0x06078663; IW 0x0037d793; IW 0x00a787b3; IW 0x0b27f463; IW 0x00158593;
  IW 0x01276863; IW 0x00365713; IW 0x00b70733; IW 0xeae974e3; IW 0x00160613; IW 0xfcc968e3; IW 0x00b685b3;
  IW 0x0035d593; IW 0x00a58533; IW 0xe92578e3; IW 0xfbdff06f; IW 0x08058863; IW 0x00355693; IW 0x00b686b3;
  IW 0x00068663; IW 0x00168693; IW 0xf0d46ee3; IW 0x00188893; IW 0x0038d693; IW 0x00a686b3; IW 0xe086fee3;
  IW 0xf09ff06f; IW 0x06058c63; IW 0x00355613; IW 0x00b605b3; IW 0x00058663; IW 0x00158593; IW 0xf6b96ce3;
  IW 0x00180813; IW 0x00385593; IW 0x00a58533; IW 0xe3257ce3; IW 0xf65ff06f; IW 0xde0584e3; IW 0x00355693;
  IW 0x00b686b3; IW 0xdc068ee3; IW 0x00168693; IW 0xecd462e3; IW 0xdd1ff06f; IW 0xe0058ae3; IW 0x00355513;
  IW 0x00b505b3; IW 0xe00584e3; IW 0x00158593; IW 0xf2b968e3; IW 0xdfdff06f; IW 0x00170713; IW 0x00375713;
  IW 0xfff70713; IW 0xda8772e3; IW 0xe91ff06f; IW 0x00168693; IW 0x0036d693; IW 0xfff68693; IW 0xdd26fce3;
  IW 0xf05ff06f; IA 10 d_772; IA 11 d_776; IL (addi_word 10 10) d_772 8; IL (addi_word 12 11) d_776 8;
  IW 0x0be00593; IW 0x00040693; IW 0x00090713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_772;
  IA 11 d_808; IL (addi_word 10 10) d_772 8; IL (addi_word 12 11) d_808 8; IW 0x0d000593; IW 0x00000693;
  IW 0x00000713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].
End RipPSharedCode.

Module ImsPSharedCode.
(** The instructions of the functions that ImsPSharedAndRipPShared.v (module ImsPShared) walks, once for every build:
    the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __interceptor_memset_items (d_44 d_88 d_148 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memset c_328
  d_336 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
  d_520 s__ZN6__asan23IsInterceptorSuppressedEPKc c_552 c_648 d_688 s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z) :
  list item := [IW 0x81010113; IW 0x7e113423; IW 0x7e813023; IW 0x7c913c23; IW 0x7d213823; IW 0x7d313423; IW 0x7d413023;
  IW 0x7b513c23; IW 0x7b613823; IW 0x7f010413; IW 0xf9010113; IA 13 d_44; IL (load_word 3 13 13) d_44 4;
  IW 0x0006c683; IW 0x08068a63; IW 0xfff54693; IW 0x80040a93; IW 0xfa8a8a93; IW 0x0cc6ea63; IW 0xfbf60693;
  IW 0xfbf00713; IW 0x14d77863; IA 13 d_88; IL (load_word 3 13 13) d_88 4; IW 0x00c507b3; IW 0x0006b703;
  IW 0x00355693; IW 0xfff78793; IW 0x0037d813; IW 0x00d706b3; IW 0x01070733; IW 0xff86f813; IW 0xff877893;
  IW 0x00083803; IW 0x0008b883; IW 0x0108e833; IW 0x10081e63; IA 13 d_148; IL (load_word 3 13 13) d_148 4;
  IW 0x000680e7; IW 0x07010113; IW 0x7e813083; IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983;
  IW 0x7c013a03; IW 0x7b813a83; IW 0x7b013b03; IW 0x7f010113; IW 0x00008067; IW 0x00060913; IW 0x00058993;
  IW 0x00050493; IJ 1 s__ZN6__asan10AsanInitedEv; IW 0x00098593; IW 0x00090613; IW 0x00050693; IW 0x00048513;
  IW 0xfa0694e3; IW 0x07010113; IW 0x7e813083; IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983;
  IW 0x7c013a03; IW 0x7b813a83; IW 0x7b013b03; IW 0x7f010113; IJ 0 s___sanitizer_internal_memset; IW 0x80040693;
  IW 0xfb868693; IW 0x80040713; IW 0xfa870713; IW 0x7ff70a13; IW 0x000a34a3; IW 0x00dab023; IW 0x000ab423;
  IW 0x00060493; IW 0x00058993; IW 0x00050913; IJ 1 c_328; IW 0x00050593; IA 10 d_336;
  IL (load_word 3 10 10) d_336 4; IW 0x02154703; IW 0x008a34a3; IW 0x80040513; IW 0xfa850513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040613;
  IW 0xfa860613; IW 0x00090513; IW 0x00048593;
  IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0x00090513;
  IW 0x00098593; IW 0x00048613; IW 0xfbf48693; IW 0xfbf00713; IW 0xead76ce3; IW 0x02061e63; IW 0xeedff06f;
  IW 0x00070803; IW 0x0077f793; IW 0x010038b3; IW 0x0107a7b3; IW 0x0017c793; IW 0x00f8f7b3; IW 0x00e6fa63;
  IW 0x0006c803; IW 0x00168693; IW 0x00f867b3; IW 0xfee69ae3; IW 0x0ff7f693; IW 0xea068ce3; IW 0x00050493;
  IW 0x00058b13; IW 0x00060593; IW 0x00060913; IJ 1 s___asan_region_is_poisoned; IW 0x000b0593; IW 0x00090613;
  IW 0x00050993; IW 0x00048513; IW 0xe80988e3; IA 10 d_520; IL (addi_word 10 10) d_520 4;
  IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x000b0593; IW 0x00090613; IW 0x00050693; IW 0x00048513;
  IW 0xe60698e3; IJ 1 c_552; IW 0x06050e63; IW 0x80040513; IW 0xfb850513; IW 0x80040593; IW 0xfa858593;
  IW 0x7ff58a13; IW 0x000a34a3; IW 0x00aab023; IW 0x000ab423; IJ 1 c_328; IW 0x00050593; IA 10 d_336;
  IL (load_word 3 10 10) d_336 4; IW 0x02154703; IW 0x008a34a3; IW 0x80040513; IW 0xfa850513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
  IW 0xfa850513; IJ 1 c_648; IW 0x00050693; IW 0x00040a13; IW 0x00090613; IW 0x000b0593; IW 0x00048513;
  IW 0xde069ae3; IW 0x0080006f; IW 0x00040a13; IJ 1 c_328; IA 11 d_688; IL (load_word 3 11 11) d_688 4;
  IW 0x00bab023; IW 0x80040613; IW 0xfa860613; IW 0x00100713; IW 0x000a0593; IW 0x00098693; IW 0x00090793;
  IW 0x00000813; IW 0x00000893; IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x00048513; IW 0x000b0593;
  IW 0x00090613; IW 0xda9ff06f].
End ImsPSharedCode.

Module StwPSharedCode.
(** The instructions of the functions that StwPShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __stdio_write_items (d_44 s___syscall_ret c_396 : Z) : list item := [IW 0xf9010113; IW 0x06113423; IW
  0x06813023; IW 0x04913c23; IW 0x05213823; IW 0x05313423; IW 0x05413023;
  IW 0x03513c23; IW 0x03613823; IW 0x00060413; IW 0x00050493; IA 10 d_44; IL (load_word 3 21 10) d_44 4;
  IW 0x000ab503; IW 0x02a13423; IW 0x0284b503; IW 0x0384b603; IW 0x40c50b33; IW 0x00c546b3; IW 0x00c13423;
  IW 0x01613823; IW 0x00b13c23; IW 0x02813023; IW 0x008b0b33; IW 0x00d03933; IW 0x00c50663; IW 0x00810993;
  IW 0x0080006f; IW 0x01810993; IW 0x0784a503; IW 0x00190913; IW 0x04200893; IW 0x00098593; IW 0x00090613;
  IW 0x00000073; IJ 1 s___syscall_ret; IW 0x09651863; IW 0x0584b503; IW 0x0604b583; IW 0x00b505b3; IW 0x02b4b023;
  IW 0x02a4b423; IW 0x02a4bc23; IW 0x00040513; IW 0x000ab583; IW 0x02813603; IW 0x0cc59a63; IW 0x06813083;
  IW 0x06013403; IW 0x05813483; IW 0x05013903; IW 0x04813983; IW 0x04013a03; IW 0x03813a83; IW 0x03013b03;
  IW 0x07010113; IW 0x00008067; IW 0x00800713; IW 0x000a0593; IW 0x00e98733; IW 0x00073783; IW 0x40ab0b33;
  IW 0x0784a503; IW 0x40c9093b; IW 0x40d787b3; IW 0x00f73023; IW 0x04200893; IW 0x00090613; IW 0x00000073;
  IJ 1 s___syscall_ret; IW 0x000a0993; IW 0xf7650ce3; IW 0x02054c63; IW 0x0089b583; IW 0x00a5b633; IW 0x00461a13;
  IW 0x01498a33; IW 0x000a3703; IW 0x40c006b3; IW 0x00b6f6b3; IW 0x40d506b3; IW 0x00d70733; IW 0x00ea3023;
  IW 0xf8a5fce3; IW 0x01800713; IW 0xf95ff06f; IW 0x00000513; IW 0x0004a583; IW 0x0009091b; IW 0x00200613;
  IW 0x0205e593; IW 0x00b4a023; IW 0x0204b023; IW 0x0204b423; IW 0x0204bc23; IW 0xf2c90ae3; IW 0x0089b503;
  IW 0x40a40533; IW 0xf29ff06f; IJ 1 c_396].
End StwPSharedCode.

Module PoisonQSharedCode.
(** The instructions of the functions that PoisonQShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition _ZN6__asan12PoisonShadowEmmh_items (d_36 d_60 d_92 d_100 d_128 d_156 d_512 d_516
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_644 d_684 d_700 c_720 s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb
  d_1100 d_1132 d_1160 d_1172 d_1196 d_1228 d_1256 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv
  s__ZN11__sanitizer5AbortEv : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW
  0x03213023; IW 0x01313c23; IW 0x01413823;
  IW 0x01513423; IW 0x00060a63; IA 13 d_36; IL (load_word 0 13 13) d_36 4; IW 0x0230000f; IW 0x0a068a63;
  IW 0x00757693; IW 0x42069863; IA 13 d_60; IL (load_word 3 13 13) d_60 4; IW 0x0006b483; IW 0xfff48693;
  IW 0x00d4b733; IW 0xfff70713; IW 0x00d77733; IW 0x1ca77c63; IA 15 d_92; IL (load_word 3 15 15) d_92 4;
  IA 16 d_100; IL (load_word 3 16 16) d_100 4; IW 0x0007b883; IW 0x00083783; IW 0xfff88813; IW 0x00a87463;
  IW 0x1aa7fa63; IA 5 d_128; IL (load_word 3 5 5) d_128 4; IW 0x0002be03; IW 0x003e5313; IW 0x009303b3;
  IW 0x00ae6463; IW 0x0ca3e463; IA 28 d_156; IL (load_word 3 28 28) d_156 4; IW 0x04ee4e03; IW 0x3e0e1063;
  IW 0x04088e63; IW 0x0038d393; IW 0x00d383b3; IW 0x06a3fe63; IW 0x00148393; IW 0x00a86863; IW 0x0037de13;
  IW 0x007e0e33; IW 0x09c57a63; IW 0x00178e13; IW 0x3bc56a63; IW 0x00730333; IW 0x00335313; IW 0x0480006f;
  IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83;
  IW 0x04010113; IW 0x00008067; IW 0x04048463; IW 0x0036d313; IW 0x00930333; IW 0x00030663; IW 0x00130313;
  IW 0x36656663; IW 0x00138393; IW 0x0033d313; IW 0x00d30333; IW 0x02a37a63; IW 0x3580006f; IW 0x02048663;
  IW 0x0036d313; IW 0x00930333; IW 0x02030063; IW 0x00130313; IW 0x00657c63; IW 0x33c0006f; IW 0x00130313;
  IW 0x00335313; IW 0xfff30313; IW 0x32a36663; IW 0x0002b383; IW 0x0033d293; IW 0x00928333; IW 0x00a3e463;
  IW 0x0ca36063; IA 7 d_156; IL (load_word 3 7 7) d_156 4; IW 0x04e3c383; IW 0x08039063; IW 0x02088c63;
  IW 0x0038d893; IW 0x00d888b3; IW 0x04a8fc63; IW 0x00148893; IW 0x00a86863; IW 0x0037d813; IW 0x01180833;
  IW 0x09057663; IW 0x00178793; IW 0x04f56a63; IW 0x011288b3; IW 0x0038d793; IW 0x0240006f; IW 0x06048263;
  IW 0x0036d793; IW 0x009787b3; IW 0x00078663; IW 0x00178793; IW 0x02f56863; IW 0x00130313; IW 0x00335793;
  IW 0x00d787b3; IW 0x04a7f863; IW 0x01c0006f; IW 0x04048463; IW 0x0036d793; IW 0x009787b3; IW 0x02078e63;
  IW 0x00178793; IW 0x02f57a63; IA 10 d_512; IA 11 d_516; IL (addi_word 10 10) d_512 8;
  IL (addi_word 12 11) d_516 8; IW 0x02f00593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00128293; IW 0x0032d793; IW 0xfff78793; IW 0xfca7eae3;
  IW 0x0075f793; IW 0x26079a63; IW 0x00b505b3; IW 0xff858593; IW 0x04b77263; IA 14 d_92;
  IL (load_word 3 14 14) d_92 4; IA 15 d_100; IL (load_word 3 15 15) d_100 4; IW 0x00073883; IW 0x0007b703;
  IW 0xfff88813; IW 0x00b87463; IW 0x02b77063; IA 15 d_128; IL (load_word 3 15 15) d_128 4; IW 0x0007b303;
  IW 0x00335793; IW 0x009782b3; IW 0x12b36263; IW 0x12b2f063; IA 13 d_644; IL (load_word 3 19 13) d_644 4;
  IW 0x0009b303; IW 0x22030c63; IW 0x00355693; IW 0x0035d593; IW 0x00d48533; IW 0x00158913; IW 0x40d90433;
  IW 0x0c061063; IA 11 d_684; IL (load_word 3 11 11) d_684 4; IW 0x0785b583; IW 0x0ab46863; IA 11 d_700;
  IL (load_word 3 20 11) d_700 4; IW 0x000a3583; IW 0x00059c63; IW 0x00050a93; IJ 1 c_720; IW 0x00050593;
  IW 0x000a8513; IW 0x00ba3023; IW 0xfff58613; IW 0x00c5f633; IW 0x20061063; IW 0x00990a33; IW 0x00b50633;
  IW 0x40b005b3; IW 0xfff60613; IW 0x00b674b3; IW 0x00ba7933; IW 0x0724f663; IW 0x00a48a63; IW 0x0009b683;
  IW 0x40a48633; IW 0x00000593; IW 0x000680e7; IW 0x012a0c63; IW 0x0009b683; IW 0x412a0633; IW 0x00090513;
  IW 0x00000593; IW 0x000680e7; IW 0xfff90593; IW 0x00100693; IW 0x00048513; IW 0x00000613; IW 0x03813083;
  IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113;
  IJ 0 s__ZN11__sanitizer24ReserveShadowMemoryRangeEmmPKcb; IW 0x00060593; IW 0x00c0006f; IW 0x0009b303;
  IW 0x00000593; IW 0x00040613; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983;
  IW 0x01013a03; IW 0x00813a83; IW 0x04010113; IW 0x00030067; IA 6 d_156; IL (load_word 3 6 6) d_156 4;
  IW 0x04e34303; IW 0x08031e63; IW 0x04088063; IW 0x0038d893; IW 0x00d888b3; IW 0x06b8f063; IW 0x00148893;
  IW 0x00b86863; IW 0x00375813; IW 0x01180833; IW 0xeb05fae3; IW 0x00170713; IW 0x06e5e863; IW 0x011787b3;
  IW 0x0037d793; IW 0x00d786b3; IW 0xe8b6fee3; IW 0x05c0006f; IW 0x04048463; IW 0x0036d713; IW 0x00970733;
  IW 0x00070663; IW 0x00170713; IW 0x04e5e263; IW 0x00128293; IW 0x0032d713; IW 0x00d706b3; IW 0xe6b6f8e3;
  IW 0x0300006f; IW 0xe60484e3; IW 0x0036d693; IW 0x009686b3; IW 0xe4068ee3; IW 0x00168693; IW 0xe4d5fae3;
  IW 0x0140006f; IW 0x00178793; IW 0x0037d793; IW 0xfff78793; IW 0xe4b7f0e3; IA 10 d_512; IA 11 d_1100;
  IL (addi_word 10 10) d_512 8; IL (addi_word 12 11) d_1100 8; IW 0x03100593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_512; IA 11 d_1132; IL (addi_word 10 10) d_512 8;
  IL (addi_word 12 11) d_1132 8; IW 0x02700593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 6 d_1160; IL (load_word 3 6 6) d_1160 4; IW 0xcc0308e3;
  IA 10 d_1172; IL (load_word 3 10 10) d_1172 4; IW 0x00052503; IW 0x04051c63; IW 0x0000006f; IA 10 d_512;
  IA 11 d_1196; IL (addi_word 10 10) d_512 8; IL (addi_word 12 11) d_1196 8; IW 0x03000593; IW 0x00000693;
  IW 0x00000713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_512; IA 11 d_1228;
  IL (addi_word 10 10) d_512 8; IL (addi_word 12 11) d_1228 8; IW 0x03200593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_1256; IL (addi_word 10 10) d_1256 4;
  IJ 1 s__ZN11__sanitizer8RawWriteEPKc; IJ 1 s__ZN11__sanitizer3DieEv; IJ 1 s__ZN11__sanitizer5AbortEv].
End PoisonQSharedCode.

Module AalsPSharedCode.
(** The instructions of the functions that AalsPShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition _ZN6__asanL10RZSize2LogEj_items (d_52 d_60 d_128 d_132 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_160 d_192
  d_232 d_260 : Z) : list item := [IW 0xff010113; IW 0x00113423; IW 0x02051693; IW 0x00f00593; IW 0x0206d693; IW
  0x06a5f663; IW 0x000015b7;
  IW 0x8015859b; IW 0x06b57e63; IW 0xfff68593; IW 0x00b6f5b3; IW 0x08059863; IW 0x40d005b3; IA 12 d_52;
  IL (load_word 3 12 12) d_52 4; IA 14 d_60; IW 0x00b6f5b3; IL (addi_word 14 14) d_60 8; IW 0x02c585b3;
  IW 0x03a5d593; IW 0x00b705b3; IW 0x0005c603; IW 0xffc60593; IW 0x00800713; IW 0x06e5fe63; IW 0x00100713;
  IW 0x00c7173b; IW 0x08e51a63; IW 0x00058513; IW 0x00813083; IW 0x01010113; IW 0x00008067; IA 10 d_128;
  IA 12 d_132; IW 0x03000593; IL (addi_word 10 10) d_128 12; IL (addi_word 12 12) d_132 12; IW 0x01000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_128; IA 11 d_160; IW 0x00100713;
  IL (addi_word 10 10) d_128 12; IL (addi_word 12 11) d_160 12; IW 0x00b71713; IW 0x03100593;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_128; IA 11 d_192; IL (addi_word 10 10) d_128 8;
  IL (addi_word 12 11) d_192 8; IW 0x03200593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x02059593; IW 0x0205d693; IA 10 d_128; IA 12 d_232;
  IW 0x02b00593; IL (addi_word 10 10) d_128 12; IL (addi_word 12 12) d_232 12; IW 0x00800713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_128; IA 11 d_260; IL (addi_word 10 10) d_128 8;
  IL (addi_word 12 11) d_260 8; IW 0x03400593; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].

Definition rss_limit_exceeded_items (d_0 : Z) : list item := [IA 10 d_0; IL (load_word 0 10 10) d_0 4; IW 0x00a03533; IW
  0x00008067].

Definition _ZN6__asan15CanPoisonMemoryEv_items (d_0 : Z) : list item := [IA 10 d_0; IL (load_word 0 10 10) d_0 4; IW
  0x0230000f; IW 0x00a03533; IW 0x00008067].

Definition _ZN6__lsan20DisabledInThisThreadEv_items (d_0 : Z) : list item := [IA 10 d_0; IL (load_word 3 10 10) d_0 4;
  IW 0x00450533; IW 0x00052503; IW 0x00a02533; IW 0x00008067].

Definition _ZN11__sanitizer14RunMallocHooksEPvm_items (c_28 d_32 : Z) : list item := [IW 0xfe010113; IW 0x00113c23; IW
  0x00813823; IW 0x00913423; IW 0x01213023; IW 0x00058413; IW 0x00050493;
  IJ 1 c_28; IA 10 d_32; IL (addi_word 18 10) d_32 4; IW 0x00093603; IW 0x06060a63; IW 0x00048513; IW 0x00040593;
  IW 0x000600e7; IW 0x01093603; IW 0x06060063; IW 0x00048513; IW 0x00040593; IW 0x000600e7; IW 0x02093603;
  IW 0x04060663; IW 0x00048513; IW 0x00040593; IW 0x000600e7; IW 0x03093603; IW 0x02060c63; IW 0x00048513;
  IW 0x00040593; IW 0x000600e7; IW 0x04093303; IW 0x02030263; IW 0x00048513; IW 0x00040593; IW 0x01813083;
  IW 0x01013403; IW 0x00813483; IW 0x00013903; IW 0x02010113; IW 0x00030067; IW 0x01813083; IW 0x01013403;
  IW 0x00813483; IW 0x00013903; IW 0x02010113; IW 0x00008067].

Definition malloc_hook_stub_items : list item := [IW 0x00008067].
End AalsPSharedCode.

Module Acache4PSharedCode.
(** The instructions of the functions that Acache4PShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition
  _ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm_items (d_44 d_56 s__ZN11__sanitizer6ReportEPKcz s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm d_548 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_564 d_568 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_596 d_600 d_628 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m : Z) : list item := [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IW 0x01413023;
  IW 0x00163713; IW 0x00e60633; IW 0xfff64713; IW 0x02d77263; IA 10 d_44; IL (load_word 3 10 10) d_44 4;
  IW 0x00053583; IA 10 d_56; IL (addi_word 10 10) d_56 4; IJ 1 s__ZN11__sanitizer6ReportEPKcz; IW 0x00000513;
  IW 0x1bc0006f; IW 0x00900793; IW 0x00060713; IW 0x02f6e063; IW 0xfff68713; IW 0x00e6f733; IW 0x1c071263;
  IW 0x00c68733; IW 0xfff70713; IW 0x40d007b3; IW 0x00f77733; IW 0x000107b7; IW 0x00d7ee63; IW 0x00e7ec63;
  IW 0x20000613; IW 0x02e66a63; IW 0x01f70713; IW 0x00575413; IW 0x1040006f; IW 0x04050713; IW 0x2b050593;
  IW 0x00070513; IW 0x00068413;
  IJ 1 s__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm;
  IW 0x00040693; IW 0x00900593; IW 0x14b47463; IW 0x1500006f; IW 0x00175613; IW 0x555557b7; IW 0x33333837;
  IW 0x0f0f18b7; IW 0x010102b7; IW 0x00c76633; IW 0x5557879b; IW 0x3338081b; IW 0xf0f8889b; IW 0x1012829b;
  IW 0x00265313; IW 0x00666633; IW 0x02079313; IW 0x006787b3; IW 0x02081313; IW 0x00680833; IW 0x02089313;
  IW 0x006888b3; IW 0x02029313; IW 0x006282b3; IW 0x00465313; IW 0x00666633; IW 0x00865313; IW 0x00666633;
  IW 0x01065313; IW 0x00666633; IW 0x02065313; IW 0x00666633; IW 0xfff64613; IW 0x00165313; IW 0x00f377b3;
  IW 0x40f60633; IW 0x010677b3; IW 0x00265613; IW 0x01067633; IW 0x00c78633; IW 0x00465793; IW 0x00f60633;
  IW 0x03e00793; IW 0x01167633; IW 0xfff00813; IW 0x02560633; IW 0x03865613; IW 0x40c787bb; IW 0x00161613;
  IW 0x00f758b3; IW 0x00f817bb; IW 0x07e64613; IW 0x0018f813; IW 0xfff7c793; IW 0x00f77733; IW 0x01066633;
  IW 0x00e03733; IW 0x00e60633; IW 0xffe60413; IW 0x0a040063; IW 0x02000613; IW 0x0cc47a63; IW 0x05000613;
  IW 0x02c404b3; IW 0x009584b3; IW 0x0004a603; IW 0x0e060063; IW 0xfff60613; IW 0x7ff58593; IW 0x02061713;
  IW 0x00c4a023; IW 0x21158593; IW 0x0084b603; IW 0x01e75713; IW 0x00e48733; IW 0x01076703; IW 0x00c5b02f;
  IW 0x02053503; IW 0x02041413; IW 0x00471713; IW 0x00a40533; IW 0x00a70533; IW 0x00900593; IW 0x00b6e863;
  IW 0xfff68693; IW 0x00a6f6b3; IW 0x04069a63; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903;
  IW 0x00813983; IW 0x00013a03; IW 0x03010113; IW 0x00008067; IA 10 d_548; IL (addi_word 10 10) d_548 4;
  IJ 1 s__ZN11__sanitizer8RawWriteEPKc; IJ 1 s__ZN11__sanitizer3DieEv; IA 10 d_564; IA 11 d_568;
  IL (addi_word 10 10) d_564 8; IL (addi_word 12 11) d_568 8; IW 0x02300593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_596; IA 11 d_600; IL (addi_word 10 10) d_596 8;
  IL (addi_word 12 11) d_600 8; IW 0x04900593; IW 0x00000713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy;
  IA 10 d_564; IA 12 d_628; IW 0x02400593; IL (addi_word 10 10) d_564 12; IL (addi_word 12 12) d_628 12;
  IW 0x02000713; IW 0x00040693; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00068913; IW 0x00050613;
  IW 0x00058993; IW 0x00058513; IW 0x00048593; IW 0x00060a13; IW 0x00040693;
  IJ 1 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  IW 0x00050c63; IW 0x0004a603; IW 0x00090693; IW 0x000a0513; IW 0x00098593; IW 0xef1ff06f; IW 0x00090693;
  IW 0x00900593; IW 0xf2b974e3; IW 0xf31ff06f].
End Acache4PSharedCode.

Module UnwQSharedCode.
(** The instructions of the functions that UnwQShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition _ZN6__asan10AsanInitedEv_items (d_0 : Z) : list item := [IA 10 d_0; IL (load_word 0 10 10) d_0 4; IW
  0x0230000f; IW 0xfff50513; IW 0x00153513; IW 0x00008067].

Definition _ZN6__asan16GetCurrentThreadEv_items (s__ZN6__asan10AsanTSDGetEv : Z) : list item := [IW 0xff010113; IW
  0x00113423; IJ 1 s__ZN6__asan10AsanTSDGetEv; IW 0x00050463; IW 0x09853503; IW 0x00813083;
  IW 0x01010113; IW 0x00008067].

Definition _ZN6__asan10AsanThread9stack_topEv_items : list item := [IW 0x02850583; IW 0x0230000f; IW 0x02058c63; IW
  0xff010113; IW 0x02053603; IW 0x01853583; IW 0x00f10693;
  IW 0x00c6b633; IW 0xfff64613; IW 0x00b6b6b3; IW 0x00d67633; IW 0x01010113; IW 0x00061463; IW 0x00853583;
  IW 0x00058513; IW 0x00008067; IW 0x00853583; IW 0x01053503; IW 0x00b53533; IW 0x40a00533; IW 0x00b57533;
  IW 0x00008067].

Definition _ZN6__asan10AsanThread12stack_bottomEv_items : list item := [IW 0x02850583; IW 0x0230000f; IW 0x02058c63; IW
  0xff010113; IW 0x02053583; IW 0x01853603; IW 0x00f10693;
  IW 0x00b6b733; IW 0xfff74713; IW 0x00c6b633; IW 0x00c77633; IW 0x01010113; IW 0x00061463; IW 0x01053583;
  IW 0x00058513; IW 0x00008067; IW 0x00853583; IW 0x01053503; IW 0x00b535b3; IW 0x40b005b3; IW 0x00a5f533;
  IW 0x00008067].

Definition _ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj_items (d_56 c_112 d_292 d_296
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_328 : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW
  0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
  IW 0x01513423; IW 0x01613023; IW 0x00068493; IW 0x02079413; IW 0x00100693; IW 0x02045413; IW 0x0ef6f863;
  IA 13 d_56; IL (load_word 3 18 13) d_56 4; IW 0x00093683; IW 0x00068e63; IW 0x00100793; IW 0x00c4d813;
  IW 0x00f52423; IW 0x00b53823; IW 0x04081463; IW 0x0a00006f; IW 0x00058a13; IW 0x00050993; IW 0x00060a93;
  IW 0x00070b13; IJ 1 c_112; IW 0x000b0713; IW 0x000a8613; IW 0x000a0593; IW 0x00050693; IW 0x00098513;
  IW 0x00d93023; IW 0x00100793; IW 0x00c4d813; IW 0x00f9a423; IW 0x0149b823; IW 0x06080063; IW 0x0a977263;
  IW 0x04c77c63; IW 0xff048493; IW 0x04967863; IW 0x00767713; IW 0x04071463; IW 0x01050713; IW 0x00100793;
  IW 0x0287fe63; IW 0xff863803; IW 0x02d86a63; IW 0x00b80c63; IW 0x00379893; IW 0x00178793; IW 0x011708b3;
  IW 0x00f52423; IW 0x0108b023; IW 0xff063803; IW 0x01067a63; IW 0x00987863; IW 0x00787893; IW 0x00080613;
  IW 0xfc0884e3; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03;
  IW 0x00813a83; IW 0x00013b03; IW 0x04010113; IW 0x00008067; IA 10 d_292; IA 12 d_296; IW 0x06400593;
  IL (addi_word 10 10) d_292 12; IL (addi_word 12 12) d_296 12; IW 0x00200713; IW 0x00040693;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_292; IA 11 d_328; IL (addi_word 10 10) d_292 8;
  IL (addi_word 12 11) d_328 8; IW 0x04e00593; IW 0x00048693; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].

Definition _ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_items (s__ZN6__asan10AsanInitedEv
  s__ZN6__asan16GetCurrentThreadEv s__ZN6__asan10AsanThread9stack_topEv s__ZN6__asan10AsanThread12stack_bottomEv
  s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb : Z) : list item := [IW 0xfb010113; IW 0x04113423; IW
  0x04813023; IW 0x02913c23; IW 0x03213823; IW 0x03313423; IW 0x03413023;
  IW 0x01513c23; IW 0x01613823; IW 0x01713423; IW 0x01813023; IW 0x00078493; IW 0x00070a93; IW 0x00068a13;
  IW 0x00060413; IW 0x00058913; IW 0x00050993; IW 0x00052423; IJ 1 s__ZN6__asan10AsanInitedEv; IW 0x0c050a63;
  IJ 1 s__ZN6__asan16GetCurrentThreadEv; IW 0x04050a63; IW 0x7ff50c13; IW 0x461c4583; IW 0x00100613;
  IW 0x46cc00a3; IW 0x0a059a63; IW 0x00050b93; IJ 1 s__ZN6__asan10AsanThread9stack_topEv; IW 0x00050b13;
  IW 0x000b8513; IJ 1 s__ZN6__asan10AsanThread12stack_bottomEv; IW 0x00050813; IW 0x060a8c63; IW 0x00100893;
  IW 0x00098513; IW 0x00048593; IW 0x00090613; IW 0x00040693; IW 0x00000713; IW 0x000b0793; IW 0x0740006f;
  IW 0x060a9c63; IW 0x00098513; IW 0x00048593; IW 0x00090613; IW 0x00040693; IW 0x000a0713; IW 0x00000793;
  IW 0x00000813; IW 0x00000893; IW 0x04813083; IW 0x04013403; IW 0x03813483; IW 0x03013903; IW 0x02813983;
  IW 0x02013a03; IW 0x01813a83; IW 0x01013b03; IW 0x00813b83; IW 0x00013c03; IW 0x05010113;
  IJ 0 s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb; IW 0x00098513; IW 0x00048593; IW 0x00090613;
  IW 0x00040693; IW 0x000a0713; IW 0x000b0793; IW 0x00000893;
  IJ 1 s__ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb; IW 0x460c00a3; IW 0x04813083; IW 0x04013403;
  IW 0x03813483; IW 0x03013903; IW 0x02813983; IW 0x02013a03; IW 0x01813a83; IW 0x01013b03; IW 0x00813b83;
  IW 0x00013c03; IW 0x05010113; IW 0x00008067].

Definition _ZN11__sanitizer18BufferedStackTrace6UnwindEjmmPvmmb_items
  (s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj
  s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW
  0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
  IW 0x01513423; IW 0x00058413; IW 0x0015b593; IW 0x7ff50293; IW 0xfff58593; IW 0x00d5f333; IW 0x00100593;
  IW 0x0062b4a3; IW 0x00b40863; IW 0x02041c63; IW 0x00052423; IW 0x00c0006f; IW 0x00b52423; IW 0x00c53823;
  IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83;
  IW 0x04010113; IW 0x00008067; IW 0x06089463; IW 0x00068493; IW 0x00078913; IW 0x00080993; IW 0x00050a93;
  IW 0x00060a13; IW 0x00060593; IW 0x02070063; IW 0x00070613; IW 0x00040693;
  IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmPvj; IW 0x008aa583; IW 0x00200713; IW 0x00b77e63;
  IW 0xfa5ff06f; IW 0x00040613; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindSlowEmj; IW 0x008aa583;
  IW 0x00200713; IW 0xf8b768e3; IW 0x000a8513; IW 0x00098813; IW 0x00090793; IW 0x000a0613; IW 0x00048693;
  IW 0xf685fce3; IW 0x00060593; IW 0x00068613; IW 0x00078693; IW 0x00080713; IW 0x00040793; IW 0x03813083;
  IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113;
  IJ 0 s__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj].

Definition _ZN6__asan10AsanTSDGetEv_items (d_0 s_tss_get d_32 d_36 s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z) : list
  item := [IA 10 d_0; IL (addi_word 10 10) d_0 4; IW 0x00054583; IW 0x00058663; IW 0x00452503; IJ 0 s_tss_get;
  IW 0xff010113; IW 0x00113423; IA 10 d_32; IA 11 d_36; IL (addi_word 10 10) d_32 8; IL (addi_word 12 11) d_36 8;
  IW 0x08600593; IW 0x00000693; IW 0x00000713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].

Definition tss_get_items : list item := [IW 0x00020593; IW 0xfa85b583; IW 0x02051513; IW 0x01d55513; IW 0x00a58533; IW
  0x00053503; IW 0x00008067].
End UnwQSharedCode.

Module IrdPSharedCode.
(** The instructions of the functions that IrdPShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __interceptor_read_items (s__ZN6__asan18TryAsanInitFromRtlEv d_52 d_116 c_248 d_256
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned
  d_360 s__ZN6__asan23IsInterceptorSuppressedEPKc c_384 c_480 d_568 s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z) :
  list item := [IW 0x81010113; IW 0x7e113423; IW 0x7e813023; IW 0x7c913c23; IW 0x7d213823; IW 0x7d313423; IW 0x7d413023;
  IW 0x7f010413; IW 0xfa010113; IW 0x00060913; IW 0x00058493; IW 0x00050993;
  IJ 1 s__ZN6__asan18TryAsanInitFromRtlEv; IA 11 d_52; IL (load_word 3 13 11) d_52 4; IW 0x00050a13;
  IW 0x00098513; IW 0x00048593; IW 0x00090613; IW 0x000680e7; IW 0x060a0063; IW 0x04a05e63; IW 0xfff4c593;
  IW 0x80040a13; IW 0xfb8a0a13; IW 0x06a5e863; IW 0xfbf50593; IW 0xfc000613; IW 0x0cc5ee63; IA 11 d_116;
  IL (load_word 3 11 11) d_116 4; IW 0x00a486b3; IW 0x0005b603; IW 0x0034d593; IW 0xfff68693; IW 0x0036d713;
  IW 0x00b605b3; IW 0x00e60633; IW 0xff85f713; IW 0xff867793; IW 0x00073703; IW 0x0007b783; IW 0x00e7e733;
  IW 0x14071663; IW 0x06010113; IW 0x7e813083; IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983;
  IW 0x7c013a03; IW 0x7f010113; IW 0x00008067; IW 0x80040593; IW 0xfc858593; IW 0x80040613; IW 0xfb860613;
  IW 0x7ff60993; IW 0x0009b4a3; IW 0x00ba3023; IW 0x000a3423; IW 0x00050913; IJ 1 c_248; IW 0x00050593;
  IA 10 d_256; IL (load_word 3 10 10) d_256 4; IW 0x02154703; IW 0x0089b4a3; IW 0x80040513; IW 0xfb850513;
  IW 0x0ff00793; IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
  IW 0x80040613; IW 0xfb860613; IW 0x00048513; IW 0x00090593;
  IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0x00090513;
  IW 0xfbf90593; IW 0xfc000613; IW 0xf2c5f6e3; IW 0x00050913; IW 0x00048513; IW 0x00090593;
  IJ 1 s___asan_region_is_poisoned; IW 0x00050493; IW 0x00090513; IW 0xf40486e3; IA 10 d_360;
  IL (addi_word 10 10) d_360 4; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x00050593; IW 0x00090513;
  IW 0xf2059ae3; IJ 1 c_384; IW 0x0a050663; IW 0x80040513; IW 0xfc850513; IW 0x80040593; IW 0xfb858593;
  IW 0x7ff58993; IW 0x0009b4a3; IW 0x00aa3023; IW 0x000a3423; IJ 1 c_248; IW 0x00050593; IA 10 d_256;
  IL (load_word 3 10 10) d_256 4; IW 0x02154703; IW 0x0089b4a3; IW 0x80040513; IW 0xfb850513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
  IW 0xfb850513; IJ 1 c_480; IW 0x00050593; IW 0x00040993; IW 0x00090513; IW 0xec0590e3; IW 0x0400006f;
  IW 0x00060703; IW 0x0076f693; IW 0x00e037b3; IW 0x00e6a6b3; IW 0x0016c693; IW 0x00d7f6b3; IW 0x00c5fa63;
  IW 0x0005c703; IW 0x00158593; IW 0x00d766b3; IW 0xfec59ae3; IW 0x0ff6f593; IW 0xe80584e3; IW 0xf21ff06f;
  IW 0x00040993; IJ 1 c_248; IA 11 d_568; IL (load_word 3 11 11) d_568 4; IW 0x00ba3023; IW 0x80040613;
  IW 0xfb860613; IW 0x00100713; IW 0x00098593; IW 0x00048693; IW 0x00090793; IW 0x00000813; IW 0x00000893;
  IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x00090513; IW 0xe45ff06f].
End IrdPSharedCode.

Module TriPSharedCode.
(** The instructions of the functions that MizPSharedAnd2More.v (module TriPShared) walks, once for every build: the
    words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition _ZN6__asan18TryAsanInitFromRtlEv_items (d_12 c_128 : Z) : list item := [IW 0xff010113; IW 0x00113423; IW
  0x00813023; IA 10 d_12; IL (addi_word 8 10) d_12 4; IW 0x00040583;
  IW 0x00100513; IW 0x0230000f; IW 0x00a59a63; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067;
  IW 0x00240513; IW 0x00ff05b7; IW 0xffc57513; IW 0x00010637; IW 0x140526af; IW 0x00060713; IW 0x00e6c733;
  IW 0x00b77733; IW 0x00e6c733; IW 0x18e5272f; IW 0xfe0714e3; IW 0x02869693; IW 0x0386d693; IW 0x00068c63;
  IW 0x00000513; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067; IJ 1 c_128; IW 0x00100513;
  IW 0x0310000f; IW 0x00040123; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067].
End TriPSharedCode.

Module P3Code.
(** The instructions of the functions that P3.v walks, once for every build: the words that do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition
_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
  (d_68 d_96 d_156 s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
  s__ZN6__asan12PoisonShadowEmmh s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm : Z)
  : list item :=
  [IW 0xfb010113; IW 0x04113423; IW 0x04813023; IW 0x02913c23; IW 0x03213823; IW 0x03313423; IW 0x03413023;
  IW 0x01513c23; IW 0x01613823; IW 0x00050413; IW 0x00c13023; IW 0x00d13423; IW 0x05053b03; IW 0x00058493;
  IW 0x000b0663; IW 0x04043503; IW 0x0cf57263; IA 10 d_68; IL (load_word 3 10 10) d_68 4; IW 0x06a76463;
  IW 0x00100593; IW 0x02559593; IW 0x00b50533; IW 0x04a77c63; IA 10 d_96; IL (load_word 3 11 10) d_96 4;
  IW 0x0305a683; IW 0x04d05463; IW 0x00275503; IW 0x00476603; IW 0x02051513; IW 0x00c56633; IW 0x00800513;
  IW 0x02a66863; IW 0xff860613; IW 0x00070913; IW 0x01870513; IW 0x00d66463; IW 0x00068613; IA 13 d_156;
  IL (load_word 3 13 13) d_156 4; IW 0x0006b683; IW 0x0385a583; IW 0x000680e7; IW 0x00090713; IW 0x00010513;
  IW 0x00070593; IJ 1 s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE; IW 0x0184b503; IW 0x00ab7c63;
  IW 0x00013603; IW 0x00813683; IW 0x00040513; IW 0x00048593;
  IJ 1
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_;
  IW 0x04813083; IW 0x04013403; IW 0x03813483; IW 0x03013903; IW 0x02813983; IW 0x02013a03; IW 0x01813a83;
  IW 0x01013b03; IW 0x05010113; IW 0x00008067; IW 0x00060a13; IW 0x00068993; IW 0x00078913; IA 10 d_96;
  IL (load_word 3 11 10) d_96 4; IW 0x0305a683; IW 0x04d05463; IW 0x00275503; IW 0x00476603; IW 0x02051513;
  IW 0x00c56633; IW 0x00800513; IW 0x02a66863; IW 0xff860613; IW 0x00070a93; IW 0x01870513; IW 0x00d66463;
  IW 0x00068613; IA 13 d_156; IL (load_word 3 13 13) d_156 4; IW 0x0006b683; IW 0x0385a583; IW 0x000680e7;
  IW 0x000a8713; IW 0x00275583; IW 0x00476603; IW 0x01070513; IW 0x02059593; IW 0x00c5e5b3; IW 0x00758593;
  IW 0xff85f593; IW 0x0fd00613; IW 0x00070a93; IJ 1 s__ZN6__asan12PoisonShadowEmmh; IW 0x00048513; IW 0x000a0593;
  IW 0x00098613; IW 0x000a8693; IW 0x00090713;
  IJ 1 s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm; IW 0x0184b503;
  IW 0xf2ab60e3; IW 0xf31ff06f].

Definition
_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm_items
  (s__ZN11__sanitizer9Semaphore4WaitEv d_424 s__ZN11__sanitizer9Semaphore4PostEj
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  d_748 d_752 s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z) : list item :=
  [IW 0xf8010113; IW 0x06113c23; IW 0x06813823; IW 0x06913423; IW 0x07213023; IW 0x05313c23; IW 0x05413823;
  IW 0x05513423; IW 0x05613023; IW 0x03713c23; IW 0x03813823; IW 0x03913423; IW 0x03a13023; IW 0x01b13c23;
  IW 0x00050493; IW 0x00000793; IW 0x00100b93; IW 0x02053a03; IW 0x03053403; IW 0x00761513; IW 0x02061893;
  IW 0x00700293; IW 0xfff00813; IW 0x03db9993; IW 0x01d29293; IW 0x028b9a93; IW 0x005888b3; IW 0x001a8293;
  IW 0x01429293; IW 0x00a40433; IW 0x011a0a33; IW 0xfff28b13; IW 0x00043883; IW 0x00840513; IW 0x03cb9b93;
  IW 0x5dc00c13; IW 0x03d81c93; IW 0xfffc8c93; IW 0x0168f2b3; IW 0x02029663; IW 0x0178e2b3; IW 0x00587333;
  IW 0x160432af; IW 0x01129663; IW 0x1a6433af; IW 0xfe039ae3; IW 0x09128c63; IW 0x00178793; IW 0x00028893;
  IW 0xfd5ff06f; IW 0x04fc7863; IW 0x015882b3; IW 0x00587333; IW 0x160432af; IW 0xff1292e3; IW 0x1a6433af;
  IW 0xfe039ae3; IW 0x00050913; IW 0x00070d93; IW 0x00d13423; IW 0x00c13823; IW 0x00058d13;
  IJ 1 s__ZN11__sanitizer9Semaphore4WaitEv; IW 0x000d0593; IW 0x01013603; IW 0x00813683; IW 0x000d8713;
  IW 0x00090513; IW 0x00000793; IW 0x0200006f; IW 0x0138f2b3; IW 0x02029463; IW 0x0138e333; IW 0x160432af;
  IW 0xf9129ae3; IW 0x1a6433af; IW 0xfe039ae3; IW 0x00043883; IW 0x00178793; IW 0x000c8813; IW 0xf59ff06f;
  IW 0x00043883; IW 0x00178793; IW 0xf4dff06f; IW 0x01043783; IW 0x14e7e663; IW 0x40e787b3; IW 0x00f43823;
  IW 0x02070463; IW 0x00279793; IW 0x00fa0a33; IW 0x00271593; IW 0x00b685b3; IW 0x000a2603; IW 0x00c6a023;
  IW 0x00468693; IW 0x004a0a13; IW 0xfeb698e3; IW 0x04843583; IW 0x00e585b3; IW 0x04b43423; IW 0x00100493;
  IW 0x00043603; IW 0xfff00893; IW 0x00300693; IW 0x001005b7; IA 14 d_424; IW 0x03c89793; IW 0x03d69693;
  IW 0xfff58593; IL (load_word 3 14 14) d_424 16; IW 0xfff78793; IW 0x02859813; IW 0x02889893; IW 0x00100293;
  IW 0x03e29293; IW 0x01c0006f; IW 0x160433af; IW 0x00c39663; IW 0x1a643e2f; IW 0xfe0e1ae3; IW 0x06c38463;
  IW 0x00038613; IW 0x00d675b3; IW 0x00f67333; IW 0x02059663; IW 0x010675b3; IW 0x02058263; IW 0x01130333;
  IW 0x013365b3; IW 0x160433af; IW 0xfcc39ee3; IW 0x1ab4332f; IW 0xfe031ae3; IW 0xfcc398e3; IW 0x03c0006f;
  IW 0x013675b3; IW 0x00b035b3; IW 0x01465393; IW 0xfff58593; IW 0x00b3f5b3; IW 0x02c59593; IW 0x02c5d593;
  IW 0xf8058ce3; IW 0x00e67333; IW 0x00536333; IW 0xf8dff06f; IW 0x00058a63; IW 0x00c40513; IW 0x0080006f;
  IW 0x00100593; IJ 1 s__ZN11__sanitizer9Semaphore4PostEj; IW 0x00048513; IW 0x07813083; IW 0x07013403;
  IW 0x06813483; IW 0x06013903; IW 0x05813983; IW 0x05013a03; IW 0x04813a83; IW 0x04013b03; IW 0x03813b83;
  IW 0x03013c03; IW 0x02813c83; IW 0x02013d03; IW 0x01813d83; IW 0x08010113; IW 0x00008067; IW 0x00068a93;
  IW 0x00050913; IW 0x00070b13; IW 0x40f70733; IW 0x00048513; IW 0x00040693;
  IJ 1
  s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm;
  IW 0x02050263; IW 0x01043783; IW 0x000b0713; IW 0x0367e263; IW 0x000a8693; IW 0x40e787b3; IW 0x00f43823;
  IW 0x00090513; IW 0xe89ff06f; IW 0x00000493; IW 0x00090513; IW 0xeb1ff06f; IA 10 d_748; IA 11 d_752;
  IL (addi_word 10 10) d_748 8; IL (addi_word 12 11) d_752 8; IW 0x0e500593; IW 0x00078693;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].

Definition
_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm_items
  (d_140 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv d_260 d_264 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_304 : Z) : list item :=
  [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IW 0x0185b703;
  IW 0x00269793; IW 0x00100693; IW 0x0cf77063; IW 0x000406b7; IW 0xfff6869b; IW 0x00d786b3; IW 0xfffc0437;
  IW 0x0086f433; IW 0x200006b7; IW 0x0016869b; IW 0x0cd47063; IW 0x03854683; IW 0x00700793; IW 0x01d79793;
  IW 0x00f60633; IW 0x00c704b3; IW 0x02068463; IW 0x02053503; IW 0x00000693; IW 0x06a4ee63; IW 0x00c40633;
  IW 0x00100713; IW 0x02571713; IW 0x00e50533; IW 0x06c57063; IW 0x0640006f; IW 0x00058993; IW 0x40e40933;
  IA 11 d_140; IL (addi_word 13 11) d_140 4; IW 0x00048593; IW 0x00090613;
  IJ 1 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; IW 0x08050263; IW 0x00050713; IW 0x08a49263;
  IW 0x0fa00613; IW 0x00048513; IW 0x00090593; IJ 1 s__ZN6__asan12PoisonShadowEmmh;
  IJ 1 s__ZN6__asan21GetCurrentThreadStatsEv; IW 0x05053583; IW 0x04853603; IW 0x012585b3; IW 0x00160613;
  IW 0x04c53423; IW 0x04b53823; IW 0x00098593; IW 0x0085bc23; IW 0x00100693; IW 0x00068513; IW 0x02813083;
  IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x03010113; IW 0x00008067; IA 10 d_260;
  IA 12 d_264; IW 0x2ef00593; IL (addi_word 10 10) d_260 12; IL (addi_word 12 12) d_264 12; IW 0x20000737;
  IW 0x00040693; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00000693; IW 0xfbdff06f; IA 10 d_260;
  IA 11 d_304; IL (addi_word 10 10) d_260 8; IL (addi_word 12 11) d_304 8; IW 0x2d400593; IW 0x00048693;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].

Definition
_ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m_items
  (c_60 : Z) : list item :=
  [IW 0xfe010113; IW 0x00113c23; IW 0x00813823; IW 0x00913423; IW 0x00068713; IW 0x00058413; IW 0x0045a583;
  IW 0x04058063; IW 0x0015d49b; IW 0x7ff50513; IW 0x20150593; IW 0x01040693; IW 0x00060513; IW 0x00070613;
  IW 0x00048713; IJ 1 c_60; IW 0x00050463; IW 0x00942023; IW 0x01813083; IW 0x01013403; IW 0x00813483;
  IW 0x02010113; IW 0x00008067; IW 0x05850593; IW 0x02000693; IW 0xff100793; IW 0x00f00813; IW 0x40000893;
  IW 0x01000293; IW 0x01100313; IW 0x20000393; IW 0x0280006f; IW 0x001ebf13; IW 0x02068693; IW 0x00178793;
  IW 0x01ee8eb3; IW 0x001e9e93; IW 0xffd5ae23; IW 0x01c5b023; IW 0x05058593; IW 0x04578c63; IW 0x05078063;
  IW 0x01078e93; IW 0x00068e13; IW 0x026ee063; IW 0x0017de13; IW 0x03fe9e93; IW 0x01c39e33; IW 0x001e5f13;
  IW 0x43fede93; IW 0x01eefeb3; IW 0x01ce8e33; IW 0x03c8debb; IW 0x00800f13; IW 0xfbeee4e3; IW 0x00800e93;
  IW 0xfa1ff06f; IW 0x04000e13; IW 0x03c8debb; IW 0x00800f13; IW 0xf9eee8e3; IW 0xfe9ff06f; IW 0x00442583;
  IW 0xf25ff06f].

Definition _ZN11__sanitizer12RunFreeHooksEPv_items (c_20 c_56 d_60 : Z) : list item :=
  [IW 0xfe010113; IW 0x00113c23; IW 0x00813823; IW 0x00913423; IW 0x00050413; IJ 1 c_20; IW 0x00050e63;
  IW 0x00100513; IW 0x01813083; IW 0x01013403; IW 0x00813483; IW 0x02010113; IW 0x00008067; IW 0x00040513;
  IJ 1 c_56; IA 10 d_60; IL (addi_word 9 10) d_60 4; IW 0x0084b583; IW 0x04058663; IW 0x00040513; IW 0x000580e7;
  IW 0x0184b583; IW 0x02058e63; IW 0x00040513; IW 0x000580e7; IW 0x0284b583; IW 0x02058663; IW 0x00040513;
  IW 0x000580e7; IW 0x0384b583; IW 0x00058e63; IW 0x00040513; IW 0x000580e7; IW 0x0484b583; IW 0x00058663;
  IW 0x00040513; IW 0x000580e7; IW 0x00000513; IW 0x01813083; IW 0x01013403; IW 0x00813483; IW 0x02010113;
  IW 0x00008067].

Definition __sanitizer_ignore_free_hook_items : list item := [IW 0x00000513; IW 0x00008067].

Definition _ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE_items
  (s__ZN6__asan16GetCurrentThreadEv s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  d_340 d_344 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv : Z) : list item
  :=
  [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IW 0x01413023;
  IW 0x00058413; IW 0x00058583; IW 0x00300613; IW 0x12c59463; IW 0x00068493; IW 0x00050913;
  IJ 1 s__ZN6__asan16GetCurrentThreadEv; IW 0x06050c63; IW 0x00053683; IW 0x0004b603; IW 0x0084b583;
  IW 0x0086a983; IW 0x00050a13; IW 0x00060513; IJ 1 s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE;
  IW 0x02099993; IW 0x02051513; IW 0x02055513; IW 0x00a9e533; IW 0x00a43823; IW 0x050a0593; IW 0x00245683;
  IW 0x00446703; IW 0x0d0a0613; IW 0x2d890513; IW 0x02069693; IW 0x00e6e7b3; IW 0x00048693; IW 0x00040713;
  IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x00013a03; IW 0x03010113;
  IJ 0
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m;
  IW 0x0004b503; IW 0x0084b583; IJ 1 s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE; IW 0x02051593;
  IW 0x3d890513; IW 0x0ff00613; IW 0x0205d593; IW 0xffc57693; IW 0x00b43823; IW 0x00100593; IW 0x1406a72f;
  IW 0x00058793; IW 0x00f747b3; IW 0x00c7f7b3; IW 0x00f747b3; IW 0x18f6a7af; IW 0xfe0794e3; IW 0x0ff77593;
  IW 0x06059c63; IW 0x3e090613; IW 0x2d890513; IW 0x00245683; IW 0x00446703; IW 0x7ff90593; IW 0x60158593;
  IW 0x02069693; IW 0x00e6e7b3; IW 0x00048693; IW 0x00040713;
  IJ 1
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m;
  IW 0x0310000f; IW 0x3c090c23; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983;
  IW 0x00013a03; IW 0x03010113; IW 0x00008067; IW 0x0ff5f693; IA 10 d_340; IA 12 d_344; IW 0x2b600593;
  IL (addi_word 10 10) d_340 12; IL (addi_word 12 12) d_344 12; IW 0x00300713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IJ 1 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv;
  IW 0xf89ff06f].

Definition _ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_items (d_8
  s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE : Z) : list item :=
  [IW 0x00060793; IW 0x00058713; IA 11 d_8; IL (addi_word 11 11) d_8 4; IW 0x00050613; IW 0x00058513;
  IW 0x00060593; IW 0x00000613; IW 0x00000693;
  IJ 0 s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE].

Definition _ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_items
  (s__ZN11__sanitizer12RunFreeHooksEPv d_236 s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE
  s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_
  s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE d_496 d_516
  s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan21GetCurrentThreadStatsEv
  s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE d_664 d_668
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z) : list item :=
  [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
  IW 0x01513423; IW 0x01613023; IW 0x02058e63; IW 0x00078a13; IW 0x00070413; IW 0x00058493; IW 0x00050993;
  IW 0x00060a93; IW 0x00068b13; IW 0xff058913; IW 0x00058513; IJ 1 s__ZN11__sanitizer12RunFreeHooksEPv;
  IW 0x02050e63; IW 0x00194503; IW 0x0fc57513; IW 0x00150513; IW 0x00a900a3; IW 0x03813083; IW 0x03013403;
  IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x00013b03; IW 0x04010113;
  IW 0x00008067; IW 0xffc97693; IW 0x00391513; IW 0x0ff00613; IW 0x00200713; IW 0x00300593; IW 0x00a617bb;
  IW 0x00a7173b; IW 0x00a5983b; IW 0x1606a62f; IW 0x00f678b3; IW 0x08e89063; IW 0x010648b3; IW 0x00f8f8b3;
  IW 0x011648b3; IW 0x1b16a8af; IW 0xfe0892e3; IW 0xfff00513; IW 0x02051513; IW 0x00a93823; IW 0x00194503;
  IW 0x00357593; IW 0x08ba1863; IW 0xffea7693; IW 0x00200713; IW 0x14e69663; IA 13 d_236;
  IL (load_word 3 13 13) d_236 4; IW 0x0586c683; IW 0x0016f693; IW 0x12068c63; IW 0x000b0613; IW 0x000a8593;
  IW 0x000a8c63; IW 0x00295683; IW 0x00496703; IW 0x02069693; IW 0x00e6e6b3; IW 0x10d59663; IW 0x00800693;
  IW 0x0ad67863; IW 0x00000693; IW 0x0f00006f; IW 0x00a6553b; IW 0x0ff57513; IW 0x06b51663; IW 0x00048513;
  IW 0x00040593; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03;
  IW 0x00813a83; IW 0x00013b03; IW 0x04010113;
  IJ 0 s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE; IW 0x7ff98513; IW 0x62d50503;
  IW 0x0230000f; IW 0x0a050e63; IW 0x00040513;
  IJ 1 s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE; IW 0x0a051863; IW 0xff14c603;
  IW 0x00367613; IW 0x00048513; IW 0x00040593; IW 0x000a0693;
  IJ 1 s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_;
  IW 0x0940006f; IW 0x00048513; IW 0x00040593; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903;
  IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x00013b03; IW 0x04010113;
  IJ 0 s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE; IW 0x20000713; IW 0x00060693;
  IW 0x00e66463; IW 0x20000693; IW 0xfff68713; IW 0x00e6f733; IW 0x0a071663; IA 14 d_496;
  IL (load_word 3 14 14) d_496 4; IW 0x40d007b3; IW 0x00f6f6b3; IW 0x02e686b3; IA 14 d_516; IW 0x03a6d693;
  IL (addi_word 14 14) d_516 8; IW 0x00d706b3; IW 0x0006c683; IW 0xffe68693; IW 0x03951513; IW 0x03d55513;
  IW 0x00a68863; IW 0x00048513; IW 0x00040693;
  IJ 1 s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE;
  IJ 1 s__ZN6__asan21GetCurrentThreadStatsEv; IW 0xff24d583; IW 0xff44e603; IW 0x02053683; IW 0x01853703;
  IW 0x02059593; IW 0x00c5e5b3; IW 0x00d585b3; IW 0x00170713; IW 0x00e53c23; IW 0x02b53023; IW 0x00098513;
  IW 0x00090593; IW 0x00048613; IW 0x00040693; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903;
  IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x00013b03; IW 0x04010113;
  IJ 0 s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE; IA 10 d_664;
  IA 11 d_668; IL (addi_word 10 10) d_664 8; IL (addi_word 12 11) d_668 8; IW 0x1e300593; IW 0x00000693;
  IW 0x00000713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].
End P3Code.

Module P7Code.
(** The instructions of the functions that MizPSharedAnd2More.v (module P7) walks, once for every build: the words that
    do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition zext_jump_items (s_tgt : Z) : list item :=
  [IW 0x02061613; IW 0x02065613; IJ 0 s_tgt].
End P7Code.

Module SharedRuntimeWalksCode.
(** The instructions of the functions that SharedRuntimeWalks.v walks, once for every build: the words that do not
  depend on addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__items
  (s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_
  s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_388 d_392 s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z) : list item
  := [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IW 0x09850713;
  IW 0x0ff00793; IW 0xffc77813; IW 0x00100893; IW 0x140822af; IW 0x00088313; IW 0x0062c333; IW 0x00f37333;
  IW 0x0062c333; IW 0x1868232f; IW 0xfe0314e3; IW 0x0ff2f793; IW 0x10079663; IW 0x0a050713; IW 0x12b70a63;
  IW 0x0005b783; IW 0x04078863; IW 0x00073803; IW 0x02080263; IW 0x0b053703; IW 0x0085b883; IW 0x0105b283;
  IW 0x00f807b3; IW 0x01173023; IW 0x0af53023; IW 0x0a553823; IW 0x01c0006f; IW 0x0105b783; IW 0x00f73823;
  IW 0x0085b783; IW 0x00f73423; IW 0x0005b783; IW 0x00f73023; IW 0x0005b023; IW 0x0005b423; IW 0x0005b823;
  IW 0x0185b703; IW 0x0b853783; IW 0x00e78733; IW 0x0ae53c23; IW 0x0005bc23; IW 0x0310000f; IW 0x08050c23;
  IW 0x0b853583; IW 0x04053703; IW 0x04b77663; IW 0x09950593; IW 0x0ff00713; IW 0x00100793; IW 0xffc5f813;
  IW 0x0035f593; IW 0x00359593; IW 0x00b7173b; IW 0x00b797bb; IW 0x140828af; IW 0x00078293; IW 0x0058c2b3;
  IW 0x00e2f2b3; IW 0x0058c2b3; IW 0x185822af; IW 0xfe0294e3; IW 0x00b8d5bb; IW 0x0ff5f593; IW 0x02058063;
  IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x03010113; IW 0x00008067;
  IW 0x04853583; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x03010113;
  IJ 0 s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_; IW 0x00050413;
  IW 0x00070513; IW 0x00068493; IW 0x00060993; IW 0x00058913; IJ 1 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv;
  IW 0x00090593; IW 0x00040513; IW 0x00098613; IW 0x00048693; IW 0x0a040713; IW 0xed271ae3; IA 10 d_388;
  IA 12 d_392; IL (addi_word 10 10) d_388 8; IL (addi_word 12 12) d_392 8; IW 0x00058693; IW 0x06700593;
  IW 0x00068713; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy].

Definition _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_items (d_104 d_292
  s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m d_372 d_384 d_404 d_408 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE d_452 s__ZN11__sanitizer5AbortEv : Z) : list item := [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
  IW 0x01513423; IW 0x00053783; IW 0x00078a63; IW 0x01053803; IW 0x01083783; IW 0x3fd00893; IW 0x09179463;
  IW 0x7805a783; IW 0x0e078263; IW 0xfff78793; IW 0x02079813; IW 0x78f5a023; IW 0x01e85793; IW 0x00f587b3;
  IW 0x7885b803; IW 0x7ff58593; IW 0x21158593; IW 0x7907e783; IW 0x0105b02f; IA 11 d_104;
  IL (load_word 3 11 11) d_104 4; IW 0x00300813; IW 0x00479793; IW 0x02381813; IW 0x010585b3; IW 0x00b785b3;
  IW 0x0e058863; IW 0x00100613; IW 0x000027b7; IW 0x00f70733; IW 0x00053783; IW 0x0005b023; IW 0x00e5b423;
  IW 0x00c5b823; IW 0x00d5bc23; IW 0x02078e63; IW 0x01053603; IW 0x00b63023; IW 0x00178613; IW 0x0300006f;
  IW 0x0d17fc63; IW 0x00883583; IW 0x00379613; IW 0x00178793; IW 0x00c80633; IW 0x00e585b3; IW 0x00b83423;
  IW 0x00f83823; IW 0x00d63c23; IW 0x0100006f; IW 0x00b53423; IW 0x00c53023; IW 0x00b53823; IW 0x01853583;
  IW 0x00e585b3; IW 0x00b53c23; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983;
  IW 0x01013a03; IW 0x00813a83; IW 0x04010113; IW 0x00008067; IW 0x78058413; IA 15 d_292;
  IL (addi_word 15 15) d_292 4; IW 0x00068913; IW 0x01800693; IW 0x00050993; IW 0x00058493; IW 0x00058513;
  IW 0x00040593; IW 0x00060a13; IW 0x00078613; IW 0x00070a93;
  IJ 1 s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  IW 0x000a0613; IW 0x00050e63; IW 0x00090693; IW 0x000a8713; IW 0x00098513; IW 0x00042783; IW 0x00048593;
  IW 0xed1ff06f; IA 10 d_372; IL (load_word 3 10 10) d_372 4; IW 0x02050c63; IA 10 d_384;
  IL (load_word 3 10 10) d_384 4; IW 0x00052503; IW 0x04051a63; IW 0x0000006f; IA 10 d_404; IA 12 d_408;
  IW 0x02e00593; IL (addi_word 10 10) d_404 12; IL (addi_word 12 12) d_408 12; IW 0x3fd00713; IW 0x00078693;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00002537; IW 0x00060593;
  IJ 1 s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE; IA 10 d_404; IA 11 d_452;
  IL (addi_word 10 10) d_404 8; IL (addi_word 12 11) d_452 8; IW 0x0dc00593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IJ 1 s__ZN11__sanitizer5AbortEv].
End SharedRuntimeWalksCode.

Module P5tCode.
(** The instructions of the functions that P5t.v walks, once for every build: the words that do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition printf_common_items (s__ZN11__sanitizer15internal_strlenEPKc d_112 d_200 d_220 s___sanitizer_internal_memset
  s__ZN11__sanitizer14internal_atollEPKc s__ZN11__sanitizer15internal_strchrEPKci d_652 d_724 d_792 d_812
  s__ZL21format_get_value_sizecPKcb c_920 d_980 d_1044 s__ZN11__sanitizer16internal_strnlenEPKcm c_1312
  s___asan_region_is_poisoned s__ZN6__asan23IsInterceptorSuppressedEPKc s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  s__ZN11__sanitizer10StackTrace12GetCurrentPcEv d_1548 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan18ReportGenericErrorEmmmmbmjb d_2160 d_2164 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_2188
  s__ZN11__sanitizer6ReportEPKcz c_2204 : Z) : list item :=
  [IW 0x81010113; IW 0x7e113423; IW 0x7e813023; IW 0x7c913c23; IW 0x7d213823; IW 0x7d313423; IW 0x7d413023;
  IW 0x7b513c23; IW 0x7b613823; IW 0x7b713423; IW 0x7b813023; IW 0x79913c23; IW 0x79a13823; IW 0x79b13423;
  IW 0x7f010413; IW 0xf3010113; IW 0x00060a93; IW 0x00058993; IW 0x00050b93; IW 0x80040c13; IW 0xf78c0c13;
  IW 0x00058513; IJ 1 s__ZN11__sanitizer15internal_strlenEPKc; IW 0x00150913; IW 0xfff9c593; IW 0x0d25e4e3;
  IW 0x04000593; IW 0x12b57ae3; IA 11 d_112; IL (load_word 3 11 11) d_112 4; IW 0x0005b583; IW 0x01350633;
  IW 0x0039d513; IW 0x00365693; IW 0x00a58533; IW 0x00d585b3; IW 0xff857693; IW 0xff85f713; IW 0x0006b683;
  IW 0x00073703; IW 0x00d766b3; IW 0x100692e3; IW 0x00001537; IW 0x40a40533; IW 0x75753823; IW 0x0009c503;
  IW 0x02050ae3; IW 0x00001537; IW 0x80040593; IW 0xf8058593; IA 12 d_200; IW 0xfff00d13; IW 0x02500d93;
  IW 0x00900b93; IW 0x00a00913; IA 13 d_220; IW 0x8085051b; IL (load_word 3 25 12) d_200 28;
  IL (addi_word 20 13) d_220 12; IW 0x00a58533; IW 0x000015b7; IW 0x40b405b3; IW 0x74a5b423; IW 0x0180006f;
  IW 0x00800513; IW 0x16ab14e3; IW 0x008a8a93; IW 0x0009c503; IW 0x7c050e63; IW 0x019c3023; IW 0xff9c3023;
  IW 0xff9c3423; IW 0xff9c3823; IW 0xff9c3c23; IW 0x80040513; IW 0xf5850513; IW 0x02800613; IW 0x00000593;
  IJ 1 s___sanitizer_internal_memset; IW 0xffac3423; IW 0x0009c503; IW 0x01b50a63; IW 0x0a050063; IW 0x00100513;
  IW 0x00a989b3; IW 0xfedff06f; IW 0xff3c3823; IW 0x0019c503; IW 0x01b51863; IW 0x00200513; IW 0x00a989b3;
  IW 0xfd5ff06f; IW 0x76050e63; IW 0xfd050513; IW 0x00198993; IW 0x02abe863; IW 0x00098513;
  IJ 1 s__ZN11__sanitizer14internal_atollEPKc; IW 0x00098593; IW 0x0005c603; IW 0xfd060693; IW 0x00158593;
  IW 0xff26eae3; IW 0x02400693; IW 0x00d61663; IW 0xfeac2623; IW 0x00058993; IW 0xfff98613; IW 0x0009c583;
  IW 0x00060493; IW 0x000a0513; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x00198993; IW 0x00148613;
  IW 0xfe0514e3; IW 0xfff9c503; IW 0x02a00593; IW 0x02b51063; IW 0x00100513; IW 0x00ac0023; IW 0x0009c503;
  IW 0x0440006f; IW 0x004c4503; IW 0x0c051863; IW 0x6780006f; IW 0xfff98993; IW 0x000c0023; IW 0x0009c503;
  IW 0xfd050593; IW 0x02bbe263; IW 0x00098513; IJ 1 s__ZN11__sanitizer14internal_atollEPKc; IW 0xfeac2023;
  IW 0x0014c503; IW 0x00148993; IW 0xfd050593; IW 0x00098493; IW 0xff25e8e3; IW 0x02e00593; IW 0x04b51c63;
  IW 0x0019c503; IW 0x02a00593; IW 0x16b51263; IW 0x00100513; IW 0x00ac00a3; IW 0x0029c503; IW 0xfd050513;
  IW 0x00298b13; IW 0x02abec63; IW 0x000b0513; IJ 1 s__ZN11__sanitizer14internal_atollEPKc; IW 0x000b0593;
  IW 0x0005c603; IW 0xfd060693; IW 0x00158593; IW 0xff26eae3; IW 0x02400693; IW 0x00d61a63; IW 0xfeac2623;
  IW 0x00058b13; IW 0x0080006f; IW 0x00098b13; IW 0x000b4583; IA 10 d_652; IL (addi_word 10 10) d_652 4;
  IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x000b4583; IW 0x0a050a63; IW 0x00bc0123; IW 0x001b0b13;
  IW 0x000b4503; IW 0x001b0993; IW 0xff3c3c23; IW 0x00ac0223; IW 0x5a050863; IW 0xfe8c2503; IW 0x63a51663;
  IW 0xfecc2503; IW 0x63a51263; IW 0x000c4503; IW 0x00050e63; IA 10 d_724; IL (addi_word 10 10) d_724 4;
  IW 0x06400593; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x5a051463; IW 0x008a8a93; IW 0x001c4503;
  IW 0x00050e63; IA 10 d_724; IL (addi_word 10 10) d_724 4; IW 0x06400593;
  IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x58051e63; IW 0x008a8a93; IW 0x004c4583; IW 0x06d00513;
  IW 0xdea58ce3; IA 10 d_792; IL (addi_word 10 10) d_792 4; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci;
  IW 0x004c4b83; IW 0x04050863; IA 10 d_812; IL (addi_word 10 10) d_812 4; IW 0x000b8593;
  IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x00400b13; IW 0xffe00493; IW 0x08050863; IW 0x00900b93;
  IW 0x0c40006f; IW 0x06c00613; IW 0x00c58663; IW 0x06800613; IW 0xf4c596e3; IW 0x00cc0123; IW 0x001b4503;
  IW 0xf2c51ee3; IW 0x00cc01a3; IW 0x002b0b13; IW 0xf35ff06f; IW 0x00100613; IW 0x000b8513; IW 0x80040593;
  IW 0xf7a58593; IJ 1 s__ZL21format_get_value_sizecPKcb; IW 0x00050b13; IW 0x00900b93; IW 0x08051a63; IJ 0 c_920;
  IW 0x00198b13; IW 0x000c00a3; IW 0x000b4503; IW 0xfd050513; IW 0xecabeee3; IW 0x000b0513;
  IJ 1 s__ZN11__sanitizer14internal_atollEPKc; IW 0xfeac2223; IW 0x0019c503; IW 0x00198b13; IW 0xfd050513;
  IW 0x000b0993; IW 0xff2568e3; IW 0xeb9ff06f; IA 10 d_980; IL (addi_word 10 10) d_980 4; IW 0x000b8593;
  IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x00900b93; IW 0x4c050663; IW 0x002c4503; IW 0x00050c63;
  IW 0x06c00593; IW 0x4ab51e63; IW 0x003c4503; IW 0x00050863; IJ 0 c_920; IW 0x00100b13; IW 0xfff00493;
  IW 0x004c4583; IA 10 d_1044; IL (addi_word 10 10) d_1044 4; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci;
  IW 0x00050463; IW 0x00048b13; IW 0x004c4583; IW 0x06e00513; IW 0x06a59263; IW 0x000abb83; IW 0xfffbc513;
  IW 0x21656863; IW 0xfbfb0513; IW 0x008a8a93; IW 0xfc000593; IW 0x26b56a63; IA 10 d_112;
  IL (load_word 3 10 10) d_112 4; IW 0x017b0633; IW 0x00053583; IW 0x003bd513; IW 0xfff60613; IW 0x00365693;
  IW 0x00a58533; IW 0x00d585b3; IW 0xff857693; IW 0xff85f713; IW 0x0006b683; IW 0x00073703; IW 0x00d766b3;
  IW 0x2c069863; IW 0x00900b93; IW 0xc7dff06f; IW 0xffe00513; IW 0xc6ab08e3; IW 0x03ab1c63; IW 0x000abb03;
  IW 0x008a8a93; IW 0xc60b02e3; IW 0x001c4503; IW 0xc4051ee3; IW 0xfe4c2583; IW 0x06b05663; IW 0x000b0513;
  IJ 1 s__ZN11__sanitizer16internal_strnlenEPKcm; IW 0xfe4c2583; IW 0x00b53bb3; IW 0x01750bb3; IW 0x0600006f;
  IA 10 d_724; IL (addi_word 10 10) d_724 4; IJ 1 s__ZN11__sanitizer15internal_strchrEPKci; IW 0x02050263;
  IW 0x01000513; IW 0x00ab0663; IW 0x00c00513; IW 0xc0ab18e3; IW 0x00fa8a93; IW 0xff0afa93; IW 0x010a8a93;
  IW 0xc0dff06f; IW 0xfffb0513; IW 0x00200593; IW 0xbeb56ee3; IW 0x00800513; IW 0xbeab0ae3; IW 0x00400513;
  IW 0xbeab06e3; IJ 0 c_1312; IW 0x000b0513; IJ 1 s__ZN11__sanitizer15internal_strlenEPKc; IW 0x00150b93;
  IW 0xfffb4513; IW 0x25756e63; IW 0xfbfb8513; IW 0xfbf00593; IW 0x2ca5f063; IA 10 d_112;
  IL (load_word 3 10 10) d_112 4; IW 0x017b0633; IW 0x00053583; IW 0x003b5513; IW 0xfff60613; IW 0x00365693;
  IW 0x00a58533; IW 0x00d585b3; IW 0xff857693; IW 0xff85f713; IW 0x0006b683; IW 0x00073703; IW 0x00d766b3;
  IW 0xf00688e3; IW 0x00058683; IW 0x00767613; IW 0x00d03733; IW 0x00d62633; IW 0x00164613; IW 0x00c77633;
  IW 0x00b57a63; IW 0x00054683; IW 0x00150513; IW 0x00c6e633; IW 0xfeb51ae3; IW 0x0ff67513; IW 0xec050ee3;
  IW 0x000b0513; IW 0x000b8593; IJ 1 s___asan_region_is_poisoned; IW 0xec0506e3; IW 0x00050b13; IW 0x00001537;
  IW 0x40a40533; IW 0x75053503; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0xea051ae3;
  IJ 1 s__ZN6__asan31HaveStackTraceBasedSuppressionsEv; IW 0x26050063; IW 0x00001537; IW 0x40a40533;
  IW 0x74853483; IW 0x0004b023; IW 0x80040513; IW 0xf9050513; IW 0x00ac3423; IW 0x000c3823;
  IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593; IA 10 d_1548;
  IL (load_word 3 10 10) d_1548 4; IW 0x02154703; IW 0x0084b023; IW 0x80040513; IW 0xf8050513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
  IW 0xf8050513; IJ 1 s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE; IW 0x00040493;
  IW 0xe40514e3; IW 0x1fc0006f; IW 0x00001537; IW 0x40a40533; IW 0x74853483; IW 0x0004b023; IW 0x80040513;
  IW 0xf9050513; IW 0x00ac3423; IW 0x000c3823; IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593;
  IA 10 d_1548; IL (load_word 3 10 10) d_1548 4; IW 0x02154703; IW 0x0084b023; IW 0x80040513; IW 0xf8050513;
  IW 0x0ff00793; IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
  IW 0x80040613; IW 0xf8060613; IW 0x000b8513; IW 0x000b0593;
  IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0xfbfb0513;
  IW 0x008a8a93; IW 0xfc000593; IW 0xd8b57ae3; IW 0x000b8513; IW 0x000b0593; IJ 1 s___asan_region_is_poisoned;
  IW 0xdc0500e3; IW 0x00050b93; IW 0x00001537; IW 0x40a40533; IW 0x75053503;
  IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0xda0514e3;
  IJ 1 s__ZN6__asan31HaveStackTraceBasedSuppressionsEv; IW 0x10050e63; IW 0x00001537; IW 0x40a40533;
  IW 0x74853483; IW 0x0004b023; IW 0x80040513; IW 0xf9050513; IW 0x00ac3423; IW 0x000c3823;
  IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593; IA 10 d_1548;
  IL (load_word 3 10 10) d_1548 4; IW 0x02154703; IW 0x0084b023; IW 0x80040513; IW 0xf8050513; IW 0x0ff00793;
  IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
  IW 0xf8050513; IJ 1 s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE; IW 0x00040493;
  IW 0xd2051ee3; IW 0x0b80006f; IW 0x00058683; IW 0x00767613; IW 0x00d03733; IW 0x00d62633; IW 0x00164613;
  IW 0x00c77633; IW 0x00b57a63; IW 0x00054683; IW 0x00150513; IW 0x00c6e633; IW 0xfeb51ae3; IW 0x0ff67513;
  IW 0xd00502e3; IW 0xf35ff06f; IW 0x00001537; IW 0x40a40533; IW 0x74853483; IW 0x0004b023; IW 0x80040513;
  IW 0xf9050513; IW 0x00ac3423; IW 0x000c3823; IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593;
  IA 10 d_1548; IL (load_word 3 10 10) d_1548 4; IW 0x02154703; IW 0x0084b023; IW 0x80040513; IW 0xf8050513;
  IW 0x0ff00793; IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
  IW 0x80040613; IW 0xf8060613; IW 0x000b0513; IW 0x000b8593;
  IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0xfbfb8513;
  IW 0xfbf00593; IW 0xd4a5e4e3; IW 0xda0b9ae3; IW 0xc89ff06f; IW 0x00040493;
  IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x019c3423; IW 0x80040613; IW 0xf8060613; IW 0x00100713;
  IW 0x00048593; IW 0x000b8693; IW 0x000b0793; IW 0x00000813; IW 0x00000893;
  IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x00900b93; IW 0x8d1ff06f; IW 0x00040493;
  IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x019c3423; IW 0x80040613; IW 0xf8060613; IW 0x00048593;
  IW 0x000b0693; IW 0x00000713; IW 0x000b8793; IW 0xfc9ff06f; IW 0x0009c683; IW 0x08068063; IA 10 d_2160;
  IA 11 d_2164; IL (addi_word 10 10) d_2160 8; IL (addi_word 12 11) d_2164 8; IW 0x20300593; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_2188; IL (addi_word 10 10) d_2188 4; IW 0x00400593;
  IJ 1 s__ZN11__sanitizer6ReportEPKcz; IJ 0 c_2204; IA 10 d_2188; IL (addi_word 10 10) d_2188 4; IW 0x00400593;
  IJ 1 s__ZN11__sanitizer6ReportEPKcz; IJ 0 c_2204].

Definition printf_common_tail_items (s__ZN11__sanitizer10StackTrace12GetCurrentPcEv d_108
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE c_184
  s___asan_region_is_poisoned s__ZN6__asan23IsInterceptorSuppressedEPKc s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE c_380 : Z) : list item :=
  [IW 0x0d010113; IW 0x7e813083; IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983; IW 0x7c013a03;
  IW 0x7b813a83; IW 0x7b013b03; IW 0x7a813b83; IW 0x7a013c03; IW 0x79813c83; IW 0x79013d03; IW 0x78813d83;
  IW 0x7f010113; IW 0x00008067; IW 0x80040593; IW 0xf9058593; IW 0x80040613; IW 0xf8060613; IW 0x7ff60a13;
  IW 0x000a34a3; IW 0x00bc3423; IW 0x000c3823; IW 0x00050493; IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv;
  IW 0x00050593; IA 10 d_108; IL (load_word 3 10 10) d_108 4; IW 0x02154703; IW 0x008a34a3; IW 0x80040513;
  IW 0xf8050513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
  IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040613; IW 0xf8060613; IW 0x00098513;
  IW 0x00090593; IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
  IW 0x00048513; IW 0x04000593; IW 0xecb4ea63; IW 0x02091e63; IJ 0 c_184; IW 0x00058683; IW 0x00767613;
  IW 0x00d03733; IW 0x00d62633; IW 0x00164613; IW 0x00c77633; IW 0x00b57a63; IW 0x00054683; IW 0x00150513;
  IW 0x00c6e633; IW 0xfeb51ae3; IW 0x0ff67513; IW 0xec050863; IW 0x00098513; IW 0x00090593;
  IJ 1 s___asan_region_is_poisoned; IW 0xec050063; IW 0x00050a13; IW 0x000b8513;
  IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0xea051863;
  IJ 1 s__ZN6__asan31HaveStackTraceBasedSuppressionsEv; IW 0x08050663; IW 0x80040513; IW 0xf9050513;
  IW 0x80040593; IW 0xf8058593; IW 0x7ff58493; IW 0x0004b4a3; IW 0x00ac3423; IW 0x000c3823;
  IJ 1 s__ZN11__sanitizer10StackTrace12GetCurrentPcEv; IW 0x00050593; IA 10 d_108; IL (load_word 3 10 10) d_108 4;
  IW 0x02154703; IW 0x0084b4a3; IW 0x80040513; IW 0xf8050513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
  IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513; IW 0xf8050513;
  IJ 1 s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE; IW 0x00040b13; IW 0xe4051263;
  IJ 0 c_380].
End P5tCode.

Module AlrgPSharedCode.
(** The instructions of the functions that AlrgPShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition
  _ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE8AllocateEPNS_14AllocatorStatsEmm_items (d_128 d_140 s__ZN11__sanitizer6ReportEPKcz d_168 s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv d_784 d_788 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_816 s__ZN11__sanitizer8RawWriteEPKc s__ZN11__sanitizer3DieEv d_836 d_868 d_900 d_932 d_964 d_992 d_996 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv d_1056 s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc : Z) : list item := [IW 0xfa010113; IW 0x04113c23; IW 0x04813823; IW 0x04913423; IW 0x05213023; IW 0x03313c23; IW 0x03413823;
  IW 0x03513423; IW 0x03613023; IW 0x01713c23; IW 0x01813823; IW 0x01913423; IW 0x00058413; IW 0xfff68c13;
  IW 0x0186f5b3; IW 0x2c059a63; IW 0x00050493; IW 0x00053503; IW 0xfff50593; IW 0x00b575b3; IW 0x2e059063;
  IW 0x00060993; IW 0x00a605b3; IW 0x40a00633; IW 0xfff58593; IW 0x00c5f5b3; IW 0x00d53633; IW 0x40c00633;
  IW 0x00a58533; IW 0x00d67633; IW 0x00c50933; IW 0x03397463; IA 10 d_128; IL (load_word 3 10 10) d_128 4;
  IW 0x00053583; IA 10 d_140; IL (addi_word 10 10) d_140 4; IW 0x00090613; IJ 1 s__ZN11__sanitizer6ReportEPKcz;
  IW 0x00000513; IW 0x23c0006f; IW 0x00068a93; IA 10 d_168; IL (load_word 3 10 10) d_168 4; IW 0x00053583;
  IW 0x00090513; IJ 1 s__ZN11__sanitizer21MmapOrDieOnFatalErrorEmPKc; IW 0x22050063; IW 0x00050a13; IW 0x0004b503;
  IW 0xfff50593; IW 0x0145f5b3; IW 0x26059863; IW 0x01490b33; IW 0x01450533; IW 0x018575b3; IW 0x0015b613;
  IW 0x40ba85b3; IW 0xfff60613; IW 0x00b675b3; IW 0x00a58cb3; IW 0x013c8ab3; IW 0x007c8513; IW 0xff8afb93;
  IW 0xff857513; IW 0x414505b3; IW 0x0fa00613; IW 0x000a0513; IJ 1 s__ZN6__asan12PoisonShadowEmmh; IW 0x417b05b3;
  IW 0x0fa00613; IW 0x000b8513; IJ 1 s__ZN6__asan12PoisonShadowEmmh; IJ 1 s__ZN6__asan21GetCurrentThreadStatsEv;
  IW 0x04853603; IW 0x05053683; IW 0x018cf733; IW 0x00160613; IW 0x012686b3; IW 0x04c53423; IW 0x04d53823;
  IW 0x20071e63; IW 0x000c8513; IW 0x0004b583; IW 0xfff58613; IW 0x01967633; IW 0x22061463; IW 0x254ae263;
  IW 0x275b6063; IW 0x40b50ab3; IW 0x014ab023; IW 0x012ab423; IW 0x013ab823; IW 0x26090663; IW 0x26848593;
  IW 0x0ff00613; IW 0xffc5f693; IW 0x00100713; IW 0x1406a7af; IW 0x00070813; IW 0x0107c833; IW 0x00c87833;
  IW 0x0107c833; IW 0x1906a82f; IW 0xfe0814e3; IW 0x0ff7f613; IW 0x24061c63; IW 0x0384b683; IW 0x0146d593;
  IW 0x26059463; IW 0x00195593; IW 0x55555637; IW 0x33333737; IW 0x0f0f17b7; IW 0x00b965b3; IW 0x5556061b;
  IW 0x3337071b; IW 0xf0f7879b; IW 0x0025d813; IW 0x0105e5b3; IW 0x02061813; IW 0x01060633; IW 0x02071813;
  IW 0x01070733; IW 0x02079813; IW 0x010787b3; IW 0x0045d813; IW 0x0105e5b3; IW 0x0085d813; IW 0x0105e5b3;
  IW 0x0105d813; IW 0x0105e5b3; IW 0x0205d813; IW 0x0105e5b3; IW 0xfff5c593; IW 0x0015d813; IW 0x00c87633;
  IW 0x01010837; IW 0x40c585b3; IW 0x0025d613; IW 0x00e5f5b3; IW 0x00e67633; IW 0x0304b703; IW 0x1018081b;
  IW 0x00c585b3; IW 0x0045d613; IW 0x00c585b3; IW 0x02081613; IW 0x00f5f5b3; IW 0x00c80633; IW 0x02c585b3;
  IW 0x0385d993; IW 0x1ce68c63; IW 0x0084b603; IW 0x03f9c593; IW 0x00dabc23; IW 0x00369713; IW 0x00e60633;
  IW 0x01563023; IW 0x0484b703; IW 0x0584b783; IW 0x00168813; IW 0x0604b603; IW 0x00170713; IW 0x012786b3;
  IW 0x0304bc23; IW 0x04048023; IW 0x04e4b423; IW 0x04d4bc23; IW 0x00c6e463; IW 0x00068613; IW 0x00359593;
  IW 0x00b485b3; IW 0x0685b683; IW 0x00168693; IW 0x06c4b023; IW 0x06d5b423; IW 0x01040593; IW 0x0125b02f;
  IW 0x01840413; IW 0x0124302f; IW 0x0310000f; IW 0x26048423; IW 0x05813083; IW 0x05013403; IW 0x04813483;
  IW 0x04013903; IW 0x03813983; IW 0x03013a03; IW 0x02813a83; IW 0x02013b03; IW 0x01813b83; IW 0x01013c03;
  IW 0x00813c83; IW 0x06010113; IW 0x00008067; IA 10 d_784; IA 11 d_788; IL (addi_word 10 10) d_784 8;
  IL (addi_word 12 11) d_788 8; IW 0x05600593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_816; IL (addi_word 10 10) d_816 4;
  IJ 1 s__ZN11__sanitizer8RawWriteEPKc; IJ 1 s__ZN11__sanitizer3DieEv; IA 10 d_784; IA 11 d_836;
  IL (addi_word 10 10) d_784 8; IL (addi_word 12 11) d_836 8; IW 0x06500593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_784; IA 11 d_868; IL (addi_word 10 10) d_784 8;
  IL (addi_word 12 11) d_868 8; IW 0x06b00593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_784; IA 11 d_900; IL (addi_word 10 10) d_784 8;
  IL (addi_word 12 11) d_900 8; IW 0x06c00593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_784; IA 11 d_932; IL (addi_word 10 10) d_784 8;
  IL (addi_word 12 11) d_932 8; IW 0x06d00593; IW 0x000a8693; IW 0x000a0713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_784; IA 11 d_964; IL (addi_word 10 10) d_784 8;
  IL (addi_word 12 11) d_964 8; IW 0x06e00593; IW 0x000a8693; IW 0x000b0713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IA 10 d_992; IA 11 d_996; IL (addi_word 10 10) d_992 8;
  IL (addi_word 12 11) d_996 8; IW 0x1a800593; IW 0x00000693; IW 0x00000713;
  IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x00050993; IW 0x00058513;
  IJ 1 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; IW 0x00098513; IW 0x0384b683; IW 0x0146d593; IW 0xda0580e3;
  IA 10 d_784; IA 12 d_1056; IW 0x02a00593; IL (addi_word 10 10) d_784 12; IL (addi_word 12 12) d_1056 12;
  IW 0x00100737; IJ 1 s__ZN11__sanitizer11CheckFailedEPKciS1_yy; IW 0x0104b583; IW 0x01048713; IW 0x00369693;
  IW 0x00b685b3; IW 0x00020637; IW 0x00050a13; IW 0x00070513; IW 0x00000693;
  IJ 1 s__ZN11__sanitizer20ReservedAddressRange8MapOrDieEmmPKc; IW 0x000a0513; IW 0x0304b583; IW 0x0384b683;
  IW 0x00004637; IW 0x00c585b3; IW 0x02b4b823; IW 0xdf1ff06f].
End AlrgPSharedCode.
