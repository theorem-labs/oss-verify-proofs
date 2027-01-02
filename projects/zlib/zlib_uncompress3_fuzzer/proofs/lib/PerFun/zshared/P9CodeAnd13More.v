(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: sysret_spec, read_spec, close_spec, open_spec of F_syscalls.v restated for any
   image and code address (8 functions stepped by the shared step from code hypotheses; 3 per-build addresses as section
   variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_syscalls.v (lines 18-291: its
   definitions, tactics and lemmas, sysret_spec, read_spec, close_spec, open_spec among them), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address range as section variables
   img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow); sysret_ok_spec added: the success
   path of __syscall_ret (sysret_spec's first case), in a section of its own over that function's code facts only, so
   that zshared/StwPShared.v calls it; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 6 section
   lemmas; sysret_spec's walk moved to section SRET over the code facts of __syscall_ret and __errno_location only
   (sysret_spec_s, over the contract's sysret_post; sysret_spec applies it); closing theorem sysret_c_w (the contract
   over the family's symbol record); closing theorem sysret_cP_w (the plain build's contract over its own symbol
   record, from the same walk with every address allowed); Local aliases for the tactics sys_mem_unmaps and
   sys_mem_write, renamed in SysStepF. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; a qualified name that could also
   mean another module has more of its path in front; lines that got too long are broken; 2 comments are reworded; 1
   comment is removed. *)
(* Modified by Theorem Labs, 2026-12: memcpy_spec of F_memcpy.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; no per-build address), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_memcpy.v (lines 17-471: its
   definitions, tactics and lemmas, memcpy_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof
   using lines that clear unused section variables on 1 section lemma; closing theorem memcpy_c_w (the contract over
   the family's symbol record); Local aliases for the tactics ld1, ld4, st4 and window, renamed in StrwF. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: walks of exit, __libc_exit_fini, __do_fini and __towrite over code hypotheses for
   any build, and exit's prefix statements of today over field Variables (the ASan and the plain family), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AExit.v (lines 93-95, 97-104, 106-115,
   117-118, 121-134, 137-140, 143-213: MDTOR_DEPTH, MDTOR_W, module_dtor_post, module_dtor_stmt, AEXIT_W1 and
   aexit_prefix_post, renamed with p5_ and with addresses as parameters, and the statement of aexit_prefix_spec with its
   section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108:
   rng_aimg, written out); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AF_atexit.v
   (lines 56, 87-88, 125-131, 133-145: atx_addr, the statement of atx_exit_munch, funcs_on_exitA_post and
   funcs_on_exit_specA_stmt, as section hypotheses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Exit.v (lines 51-63, 65-113:
   pexit_prefix_post, renamed p5_pexit_prefix_post with addresses as parameters, and the statement of
   pexit_prefix_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_atexit.v (lines
   44, 66-69, 126-132, 134-174: atx_addr, the statements of atx_cells0_munch and atx_cellsR_munch, funcs_on_exit_post
   and the statement of funcs_on_exit_spec, as section hypotheses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_vfprintf.v (lines 40-44, 51-65, 67-84:
   gfile_cells, written as tw_cells with every field a parameter, and towrite_g_stmt and towrite_g_proof, generalised as
   towrite_walk over code hypotheses and a FILE with any rest), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; and
   copied from projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/exit_c.v (lines 56, 122-158, 164-186: the field names in
   place of the addresses and the parameters k1 to k6, in the p5_ definitions and the statement of aexit_prefix_spec);
   and, written new into Plain/Exit.v's text above, the field names in place of the addresses and the parameter k1,
   in p5_pexit_prefix_post and the statement of pexit_prefix_spec. *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 6 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: extenddftf2_spec of F_extenddftf2.v restated for any image and code address (1
   function stepped by the shared step from code hypotheses; no per-build address), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_extenddftf2.v (lines 17-94: its
   definitions, tactics and lemmas, extenddftf2_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67;
   SFModel Required here, whose tactics it used through SFW1_lemmas before; its description comment names no ticket or
   script now; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires);
   tlia likewise; Proof using lines that clear unused section variables on 1 section lemma; closing theorem
   extenddftf2_c_w (the contract over the family's symbol record); Local copies of the Tactic Notations model_reg and
   name_reg, made Local in StepF. *)
(* Modified by Theorem Labs, 2026-12: 18 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the local redefinitions of flia and blia run flia_fast and blia_fast directly,
   without gdisp, as these do more than lia. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: walks of internal_strlen, internal_strchr, internal_memset and internal_allocator
   of the sanitizer runtime, and of pop_arg and GetCurrentThreadStats, one module for each
   family of functions: each walk stated for any image and code address over code hypotheses, its callees as
   contract hypotheses, ending in a continuation, with closing theorems over the ASan record; made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_irt.v (lines 27-68, 91-109,
   119-222, 237-249, 259-320: the sections Strlen, Strchr and Memset, find_byte_Some, find_byte_None, list_all_repeat,
   lor_land15_ne); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aintal.v (lines
   28-117, 153-261: the section IMemset, internal_allocator_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_pop_arg.v (lines 49-50, 52-64,
   66-78, 86-90, 93-159: firstn4_le8, va_read8, va_read4, if_lit, pop_arg_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aalloc3.v (lines 25-72:
   thread_stats_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKitQ.v (lines 59-71, 74-87:
   stk_cb, stk_of_cb, stk_merge3, cb_zero_le8), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; in the modules Irt and
   IAlloc, a goal of numerals alone closed by a boolean computation (zg5), not lia; removed: the module Atexit, with the
   walks of atexit and __funcs_on_exit, their closing theorems atexit_guard_c_w and funcs_on_exit_c_w, made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AF_atexit_proof.v (atexit_guard_proofA,
   funcs_on_exit_proofA), the tactics z8 and istep, and the Require lines of DrvAgree, Shadow, atexit_c and
   __funcs_on_exit_c. *)
(* Modified by Theorem Labs, 2026-12: 20 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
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
(* Modified by Theorem Labs, 2026-12: the tactics fwx_side and fwx_bounds of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_1a.v, sha256
   afb8ba2bed01ac5ea977777df9db53de44b423e0023cd06c685e3c07b8519c7d,
   are now here, for the plain and the UBSan build; fwx_bounds takes the build's file_cells as an argument, and fwx_side
   writes lia as Lia.lia; their comment is reworded; it loads SymPlain.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   7 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: the walks of ptarget_run_proof (Plain/RF_target_run.v), main (Plain/RF_main*.v),
   stdout_writefn_spec (Plain/F_stdout_write.v) and stdio_write_spec (Plain/F_stdio_write.v), each once for the plain
   and UBSan images over the code hypothesis, by the shared stepper over the footprint of every access (SymPlain.v); one
   Section per function; from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_target_run.v (lines 47-57, 149-185:
   bad_test; the statement of trun_init, adapted as the walk step tr_init over field addresses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_C.v (lines 27-28, 30-38, 49-63,
   80-99: byte_range, sx8, signed_byte, land15_mod, land_shiftl_small, lor_shiftl_add, lor_mul_add and cfg15_Z, outside
   their section, with their Proof using lines and pin_clear steps dropped, sx8 and lor_mul_add renamed with p12_);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_main_A.v (lines 114-130: the
   statement of main_prologue, adapted as the walk step mw_pro over field addresses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_stdio_write.v (lines 34-45, 87-88,
   90-93, 95-96, 98-104, 106-115, 117-130, 132-138, 140-159, 161-182, 189-319, 321-416: zlength_to_bytes,
   length_to_bytes, zlength_skipn, to_bytes_skipn, iov_total_1 and iov_total_2; the section Body's frame, data_ok,
   data_ok_task, iov_rel, data_ok_now, data_ok_skipn, data_ok_skipn_w, frame_iov2, frame_iov1, ok_path, loop_L2 and
   stdio_write_body with its context, renamed with sw_ (ok_path as sw_ok, loop_L2 as sw_loop, stdio_write_body as
   sw_body) and adapted to field addresses and the walk's code hypotheses), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; and copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_stdio_write.v (lines 222-242, 366-386:
   the tactics cont and cont0 in the proofs of loop_L2 and stdio_write_body, renamed sw_cont and sw_cont0). *)
(* Modified by Theorem Labs, 2026-12: the proofs of sw_data_ok_now, sw_data_ok_skipn, sw_data_ok_skipn_w, sw_ok and
   sw_body have a Proof using line (sw_ok also a pin_clear step), so that their closed statements stay as they were; a
   comment is added. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   8 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: the walks of __unlock, get_meta, enframe and alloc_slot written once for the plain
   and UBSan builds, over each function's code facts (each build's addresses and kit definitions as section variables,
   each kit theorem that a walk uses as a section hypothesis with its statement, lemmas and definitions renamed with the
   prefix p9_, each walk ending in a continuation), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_get_meta.v (lines 24-33, 35-36,
   45-59, 61-141, 218-228: land_pow2_testbit, sllw1_word', rget_meta_tail, rget_meta_walk; the proof of runlock_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_enframe.v (lines 24-30, 40-52, 55-62,
   65-155, 157-160, 162-215, 217-223, 225-290, 311-450: renframe_tail_mem, lor_shl5, read_k, sok, renframe_tail_walk,
   renframe_off_mem, renframe_off_walk, swrap32_add_2p64, renframe_fold_walk, renframe_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 62-68, 73-79, 81-86,
   97-102, 104-110, 119-131, 133-134, 147-155, 161-170, 197-208, 211-221, 223-233, 283-288, 411-419, 421-429, 431-475,
   595-643, 698-705, 709-748, 762-781: the bodies of rsecw, rctx_head_cells; parts of the bodies of rmrep_ctx,
   rmrep_globals, rgroup_rep, rmrep_groups, rshadow_rep, rmrep_shadow, rregions_wf, rmrep; the statements of
   rregions_wf_restatics, rmrep_shadow_read, rsize_classes_read, rmrep_meta_chunk, rmrep_group_read, rarea_lr_lo,
   rarea_conc, rgroup_conc, rmrep_wr8, rmrep_set_active, rmrep_hdr_havoc, rmrep_transport_high, rwr_at_bytes_exist);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W3.v (lines 25-37, 42-48, 51-56,
   58-59, 61-76, 78-184, 189, 191-224, 226-237, 242-243, 246-250, 252-264, 266-288, 290-375, 377-458:
   lw_slli52_srli58_sc, mr, f, ai, act, mask, st4, st5, AV0, Hmem, Hgh, AI, FR32, MW, BNC, SC0, ravz_pre_walk,
   ravz_walk, SZ, rspan_loop_walk, ai_byte_land224, ai0, SC, AI0, MASKR, ract_prefix, ract_skip_walk, ract_next_walk,
   rspan_tail_walk, ract_span_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W11.v (lines 34-47, 49-57, 61,
   64-65, 67-96, 98-109, 113, 116-151, 153-172, 178-181, 183-191, 193-249, 254-256, 258-297: the statements of
   rsmall_cnt_read, rmed_cnt_read; UR, rcnt_regs, rhalve_big_walk, land2_half_parity, rhalve_even_loop,
   rhalve_even_walk, u, size, cnt0, rcnt0_range, rcount_walk, C0, cnt1, big, rcnt2_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W13.v (lines 27-30, 32-33, 37-40,
   42-152, 154-338: stride, B, P, N, UA, J, SCg, STR, SO, TK, rnenf_walk, lor_192, renfD_walk, rzero_loop_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W14.v (lines 24-29, 31-37, 39-64,
   70-71, 73, 75-86, 88, 91-92, 94-288: sx32_congr, unsigned_mod32_pred_sxv, unsigned_mod32_add_not,
   unsigned_mod32_swrap_add_not, land224_m32, AV, FR, CNT, ML, MST, REC, Hr, Hk, P0, P16, PEND, GNONE, NOGRP, OLD12,
   ACT, rtailW, rtail_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W2.v
   (lines 24-25, 27-55, 59-63, 65-123: rta_frame, ras_ret, G, MR, MSL, MASK, CLO, rfin_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_entry.v (lines 25, 28-29,
   37-48, 50-60, 62-68, 72-78: the bodies of rDB32, rclz_v4, rclz_pow; the statements of rdbi_range, rdebruijn_read,
   mul_srliw27, rclz_pow_eq);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B.v (lines 26-32, 74-116,
   118-204, 274-279, 281-286, 288-293, 295-300, 347-357, 359-367, 457-481: the body of rrepfoot; the statements of
   rmrep_transport_unowned, rmrep_put_meta_frame, rmrep_active_read, rmrep_usage_read, rmrep_bounces_read,
   rmrep_seq_read, rmeta_slot_bounds, rgroup_bounds, rmrep_ctx_frameW);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_A3.v (lines 24-42, 64-79,
   82-97, 100-108, 110-117, 166-175: the statements of rmrep_set_bounce, rconc_meta_inj, rmrep_set_group_ai; adapted
   from the Ltacs rraw_store_finish0, rmeta_close2, rmchunk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_fp.v (lines 128-207, 267-294,
   296-306, 330-392: the statements of renframe_mrep, rmeta_chunk_facts, rregion_facts, rslot_facts);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B3.v (lines 25-44, 46-65: the
   statements of rmrep_set_usage, rmrep_set_seq);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_A2.v (lines 385-403, 406-433:
   the statements of rmrep_put_group_new, rmrep_set_mmap_counter);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W18.v (lines 24-47, 49-64, 67-83,
   90-91, 93-99, 101-479: the statements of rmrep_set_free_head, rmrep_extW; rraw_store_finishF, FL, rfailW,
   rfailm1_walk, rfailm2_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_small.v (lines 273-282: the
   statement of mul_srliw27_sxv);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_A.v (lines 27-30: adapted from
   the Ltac rmeta_open); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W4.v (lines
   30, 32-73, 83-84, 86-88, 90-109, 111-129, 131-164, 174, 176, 178-214, 216-288, 299, 302-328, 330-371: AMS,
   ras_entry_walk, AVR, FRR, rt1_regs, rt1_fin_walk, rt1_deq_walk, rt1_next_walk, HA, FR0, rdeq_self_walk,
   rdeq_other_walk, rm_act_walk, rm_skip_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W12.v (lines 28-45, 48-61, 65-69,
   71-74, 77-196, 198-216: rag_entry_walk, rag_ret_walk, SZC, CR, SMALL, n', j, rstc_q_eq, rnest_call_walk,
   rnest_ret_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W15.v (lines 28,
   30-236: rseqW, rbounce_walk, rseq_walk, rmm_seq_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W16.v (lines 28, 30-34, 36-229,
   231-252: RQ, rmmc_post, rj2c_walk, rred_walk, rusage1_walk, rmmc_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W17.v (lines 24-36, 38-48, 56-59,
   62, 65-167: rmm_call_walk, rmm_ret_fail_walk, ND, NDA, XA, XA2, HC, rmm_ret_ok_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_W19.v (lines 24-44: ras_ret0), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia on goals with no variable and no evar replaced by a boolean
   computation over their numerals (Local Ltac zg9). *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded: they name modules of the builds' Link files in the place of
   files that are gone. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 18 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: the walks of __libc_free and nontrivial_free written once over each function's
   code facts (each function's code as an item list computed from the plain image; the build's addresses and kit
   definitions as section variables; each kit theorem that a walk uses as a section hypothesis with its statement, and
   the parts of the representation that the walks read as section hypotheses closed by projection; ___errno_location's
   effect as a section hypothesis; the definitions that the walks' statements use renamed with the prefix p10_; lemmas
   renamed with the prefix fw_; helper lemmas carried or adapted to the form that the walk's steps leave; a boolean
   computation (p10_zl) in place of lia on goals with no variable),
   from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_D.v (lines 24-29, 31-39,
   41-56, 58-66, 68-136: testbit_false_ge, lor_lxor_ones64, rfg_post, rntf_fg; adapted from usage_sub_word);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_E.v (lines 22-39, 42-50, 52-88,
   90-186, 188-193, 195-206, 208-216, 218-331: land_mod_pow2, act_mask_le4, rat9c_post, rntf_deqself, rntf_deq,
   rat00_post, rntf_postdeq; adapted from the Ltac rraw_store_finish);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_F.v (lines 23-111, 113-114,
   116-180: zeros32_cells, rntf_seq, rntf_top);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_H.v (lines 33, 36-37, 39-59,
   62-69, 71-81, 83-89, 94-104, 111-113, 115-118, 120-121, 124-144, 146-186, 188-319, 321-372: meta_word_mod32, mr, sc,
   mask, maskw, sp', G, G28, SELF, HD, GUARD, CTXW, PHEAD, POST, RAT, rentry_cases, rentry_post, rmid_ctx, rmaskw_range,
   rpost_common, rntf_notall, rntf_fge, rntf_okchk, rntf_entry; adapted from meta_word_sc52, rmaskw_zero);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 62-70, 73-79, 81-86,
   97-102, 104-110, 119-131, 133-134, 161-170, 197-208, 211-221, 223-233, 235-242, 244-249, 411-419, 421-429, 431-475,
   478-502, 595-643, 709-748: the bodies of rsecw, rctx_head_cells; parts of the bodies of rmrep_ctx, rmrep_globals,
   rgroup_rep, rmrep_groups, rshadow_rep, rmrep_shadow, rregions_wf, rmrep; the statements of rctx_head_cells_tl,
   rmrep_meta_chunk, rmrep_wr8, rmrep_wr16, rmrep_shadow_read, rmrep_transport_high, rsize_classes_read, rarea_conc,
   rmrep_set_active, rmrep_group_read, rgroup_conc, rmrep_area_check_read, rmrep_ctx_secret_read);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B.v (lines 118-204, 295-300,
   347-357, 371-377, 379-382, 386-387, 389-398, 400-414, 425-427, 457-481, 484-491: the body of rntf_ret_post; part of
   the body of rfree_fp; the statements of rmeta_slot_bounds, rpres_except_of_munch_cov, rfree_fp_stack,
   rmrep_put_meta_frame, rfree_fp_meta, rfree_fp_ctx, rmrep_ctx_frameW, rmrep_seq_read, rfree_fp_mono, rfree_fp_group);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 363-366: the
   statements of rpres_except_trans, rpres_except_mono);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_get_meta.v (lines 35-36, 143-210,
   218-228: the statements of sllw1_word', rget_meta_spec, runlock_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_B.v (lines 23-32, 34-41, 43-123,
   125-180: rftriv_post, rfree_triv, rfree_tocall; the statement of rfree_fp_meta0);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_A.v (lines 24-25, 27-40, 42-48,
   50-60, 62-143, 145-222, 224-359: zx32_wz, meta_word_sc2, meta_word_pg, rfhead_post, rfree_head3, rfree_head2,
   rfree_head); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_free_C.v (lines 23-31,
   33-66, 68-78, 80-114, 136-156, 158-186: rffin_post, rfree_fin0, rfmun_post, rfree_tomunmap, rfree_fin1; the statement
   of rmrep_transport_frame_errno);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_A.v (lines 23-24, 27-30, 32-37,
   39-46, 49-76, 78-126, 128-137, 139-283: rntf_frame, rntf_ret, rntf_aor, rntf_frame_remerge, rntf_fm; adapted from the
   Ltacs rmeta_open, rmeta_close, rmeta_chunk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B3.v (lines 25-44, 46-65,
   67-85, 87-130, 132-133: the statements of rmrep_set_usage, rmrep_set_seq, rmrep_set_unmap_seq, rmrep_group_hdr_zero,
   rmrep_grp_del_eq); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_C.v (lines
   22-30, 33-41, 43-58, 60-201: rqpath_post, rntf_qpath; the statement of rconc_meta_inj; adapted from the Ltac
   rmeta_close2); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_ntf_F.v (lines 28-30,
   32-43, 45-46: the statements of fm_facts_ctx, seq_range_test, unmap_seqs_empty);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_ntf_H.v (lines 37-51, 73-75, 77-85:
   part of the body of entry_hyps; the statements of ntf_cond_unfold, okf_unfold);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_G.v (lines 23-32, 34-162,
   164-182: rnest_call_post, rntf_nest_call, rntf_nest_ret), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; and the
   statement of p9_get_meta_walk from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 13 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: the walk of __lock on its need_locks = 0 path for any build over code hypotheses,
   ending in a continuation, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdio_exit.v (lines 33-36, 54-171: the
   body of if_lit, inline, and the steps over __lock in the proof of stdio_exit_proof, which lock_walk follows over code
   hypotheses), at theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 13 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: the walk of __stdio_exit, with __ofl_lock and the need_locks = 0 path of __lock,
   for any build over code hypotheses, the write function of stdout as a contract hypothesis, ending in a continuation,
   from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v (lines 23-28, 39-53,
   55-57, 65-76: file_cells, written as fh_cells with every field a parameter, stdout_file and stderr_file, written out
   in the premises of stdio_exit_walk, and stdio_exit_post, written out in its continuations);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdout_write.v (lines 27-28, 114-124,
   126-236: stdout_cells, as the notation so_cells with addresses as parameters, and the statement of
   stdout_writefn_spec with stdout_writefn_post written out, for an empty string and in continuation form, as the
   hypothesis ZH_write); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdio_exit.v
   (lines 24-25, 28-31, 33-36, 54-171: if_refl with the proof of bv_eqb_refl inline, and if_lit, each ending in pcnorm,
   and the proof of stdio_exit_proof, whose steps stdio_exit_walk follows over code hypotheses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AExit.v (lines 27-30, 34-55: stdin_cells
   and the statement of stdio_exit_spec_stmt2, as the premises of stdio_exit_walk with addresses as parameters);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg, written out
   with the image's bounds as parameters), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; in the lemma bv_nz, a goal of
   numerals alone closed by a boolean computation (zg5), not lia. *)
(* Modified by Theorem Labs, 2026-12: the walks of __libc_malloc_impl written once for the plain and UBSan builds, over
   its code facts (each build's addresses and kit definitions as section variables, each kit theorem that the walks use
   as a section hypothesis with its statement, lemmas and definitions renamed with the prefix p9_), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_bigw.v (lines 35-52, 55-63,
   65-76, 78-91, 108-124, 126-141, 143-158, 160-170, 172-243, 247-259, 261-384: adapted from the Ltac raw_store_finishR;
   rzeros_bytes_at, lor_land_2048_4064, rbig_word_eq, rbig_fail1_walk, rbig_fail2b_walk, rbig_fail2a_walk, rseq_post,
   rbig_seq_walk, G, MR, TK, G0, MSL, RR, GN, AN, SHN, HC, CR, NR, CLO, rbig_succ_walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_entry.v (lines 25-26, 28-29,
   37-48, 50-60, 62-68, 72-78, 89-97, 99-228, 230-238, 240-261: the bodies of rDB32, rdbi, rclz_v4, rclz_pow; the
   statements of rdbi_range, rdebruijn_read, mul_srliw27, rclz_pow_eq; rentry_post, rmalloc_entry_walk, rentry_big_post,
   rentry_big_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines
   62-68, 73-79, 81-86, 104-110, 119-131, 133-134, 197-208, 283-288, 411-419, 421-429, 698-705: the bodies of rsecw,
   rctx_head_cells; parts of the bodies of rmrep_ctx, rmrep_globals, rshadow_rep, rmrep_shadow, rregions_wf, rmrep; the
   statements of rsize_classes_read, rarea_lr_lo, rarea_conc, rgroup_conc, rmrep_hdr_havoc);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B.v (lines 26-32, 74-116,
   118-204, 457-481: the body of rrepfoot; the statements of rmrep_transport_unowned, rmrep_put_meta_frame,
   rmrep_ctx_frameW); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_fp.v (lines
   24-26, 267-294, 296-306, 399-414: the statements of rreserved_disjoint2, rmeta_chunk_facts, rregion_facts,
   rmalloc_fp_mono); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_A2.v (lines
   385-403, 406-433: the statements of rmrep_put_group_new, rmrep_set_mmap_counter);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B3.v (lines 46-65: the
   statement of rmrep_set_seq);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_join.v (lines 26-46, 48-58,
   78-85, 87-90, 92-93, 118-127: the bodies of renf_hyp, rfail_hyp; the statements of rframe_after_call,
   rmalloc_fp_sp_mono, rmalloc_fp_st_mono, rauxv_ok_malloc_fp);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RAllocSlot_iface.v (lines 24-25, 28-29,
   33-53, 55-73: the statements of RAS_STACK_ge, RAS_STACK_mono; the bodies of ras_post, ralloc_slot_stmt);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 136-138, 317-321,
   363-366: the statements of rimplT_from_evt, rauxv_ok_weaken, rpres_except_trans, rpres_except_mono);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_get_meta.v (lines 218-228: the
   statement of runlock_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_enf.v (lines 25-48:
   renf_glue_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_small.v
   (lines 26-31, 35-36, 38, 40-54, 58-234, 239-270, 273-282, 284-292, 294-341, 344-374, 377-387, 395-397, 399, 401-402,
   404, 507-512, 514, 516-517, 519, 521-611, 621-626, 628, 630-631, 633: rcoarse_post, st1, MF, MI, ractive_ptr_facts,
   rcoarse_walk, mul_srliw27_sxv, rfc_post, rfast_walk, rcore0_walk, HENF, TP, LO, NT, BL, RAS, HFAIL, MR0,
   ras_call_implT; adapted from the Ltac mem_after_store), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia on
   goals with no variable and no evar replaced by a boolean computation over their numerals (Local Ltac zg9). *)
(* Modified by Theorem Labs, 2026-12: 12 comments reworded: they name modules of the builds' Link files in the place of
   files that are gone. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   13 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: the walk of __malloc_alloc_meta, and the walks of __munmap, __mprotect and __mmap
   with the brk nodes of __malloc_alloc_meta, written once for the plain and UBSan builds, over their code facts (each
   build's addresses and kit definitions as section variables, each kit theorem that a walk uses as a section hypothesis
   with its statement, memcpy_spec and sysret_spec over their contract files' posts, lemmas and definitions renamed
   with the prefix p9_), from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_A.v
   (lines 23-26, 30-36, 44-63, 65-72, 74-75, 77-165: ram_fp, ram_fp_stack, ram_fp_ctx, ram_fp_region, ram_fp_meta,
   ram_fp_area, ram_fp_same, ram_ret_post, ram_frame, ram_tail, ram_b0);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocRep.v (lines 62-68, 73-79, 81-86,
   88-95, 119-131, 133-134, 211-221, 283-288, 411-419, 709-748: the bodies of rsecw, rctx_head_cells; parts of the
   bodies of rmrep_ctx, rmrep_globals, rarea_rep, rmrep_areas, rregions_wf, rmrep; the statements of rmrep_meta_chunk,
   rarea_lr_lo, rarea_conc, rmrep_transport_high);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_B.v (lines 26-32, 55-61,
   74-116, 118-204, 347-357, 425-427, 457-481: the body of rrepfoot; the statements of rrw_cells_agree,
   rmrep_transport_unowned, rmrep_put_meta_frame, rmeta_slot_bounds, rpres_except_of_munch_cov, rmrep_ctx_frameW);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocTree.v (lines 300-307, 309-315,
   363-366: the bodies of rauxv_list, rauxv_ok; the statements of rpres_except_trans, rpres_except_mono);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMallocKit_A3.v (lines 82-97: the
   statement of rconc_meta_inj); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_memcpy.v
   (lines 450-466: the statement of memcpy_spec);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_fp.v (lines 296-306: the
   statement of rregion_facts); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_K.v
   (lines 30-39, 42-107, 110-140, 143-175: the statements of rrw_cells_of_zeros, rmrep_set_area_next, rmrep_new_area,
   rfresh_page_avoids); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_A.v (lines
   27-30, 32-37, 39-46: adapted from the Ltacs rmeta_open, rmeta_close, rmeta_chunk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_C.v (lines 22-30: adapted from
   the Ltac rmeta_close2); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_F.v (lines
   25-55, 57-68, 70-80: ram_disp_fin, ram_to_mprotect, ram_mp_ok0);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_G.v (lines 24-42, 44-65, 67-93,
   95-156: ram_disp_dead, ram_to_mmap, ram_mm_fail, ram_mm_ok);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_E.v (lines 24-49, 51-63, 65-74,
   76-86, 88-97, 99-312: rmemcpy_callZ3, ru64s_read, rrw_cells_app_split, rrw_cells_app_join, ram_entry_post,
   ram_entry); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_H.v (lines 25-44,
   46-73, 76-100, 102-118, 120-141, 143-161, 163-201, 203-221, 223-243: ram_disp_untried, ram_disp_live, ram_bu_mid,
   ram_bu_ok, ram_b_store, ram_bl_ok, ram_brk_dead, ram_bl_fail, ram_bu_fail);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_C.v (lines 28-121, 123-266:
   ram_carve2, ram_carve_walk); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_D.v
   (lines 22-24, 27-167, 169-198, 200-214: ctx_cells_cbn, ram_deq, ram_take_walk, ram_disp0);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/SysStepF.v (lines 164-173: adapted from
   the Ltac sys_nret_raw); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_mm_syscalls.v
   (lines 33-78, 80-90, 109-159, 161-162, 188-271, 287-337, 346-354, 356-369: rmunmap_spec, rmprotect_args,
   rmprotect_spec, land_ones64, rmmap_anon_spec, rmmap_fixed_spec, ram_brk0_node, ram_brk_node_at);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PImg.v (lines 84-86: the statement of
   ref_ro_addr_false); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_syscalls.v (lines
   31-56: the statement of sysret_spec), at theorem-labs/oss-verify-proofs@07c9dc0b0c67;
   and copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_am_C.v (lines 23-27:
   the Local redefinition of simpl_sizes); projects/zlib/checksum_fuzzer/proofs/lib/zshared/SysPShared.v (the Local
   redefinitions of StepF.post_call, StepF.step, step_ecall, sys_nret and
   if_cases; the statement of sysret_ok_spec); lia on goals with no variable and no evar replaced by a boolean
   computation over their numerals (Local Ltac zg9); Local aliases for the tactics sys_mem_unmaps, sys_mem_write and
   sys_nret_raw, renamed in SysStepF; its Local ::= of sys_nret_raw now names sys_nret_raw_SysStepF. *)
(* Modified by Theorem Labs, 2026-12: 19 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: in p9_ram_entry the walk is made once for both kernels up to the entry after
   AT_RANDOM, and the case split on the CONFIG_RSEQ pair comes there; before, the whole walk was made twice; 1 comment
   is removed. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   22 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: memchr_spec of F_memchr.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 2 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_memchr.v (lines 16-333: its
   definitions, tactics and lemmas, memchr_spec among them), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address
   written out (the image's address range as section variables img_lo and img_hi, with the fact ZIMG that the image lies
   below ASan's low shadow); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after
   its Requires); tlia likewise; Proof using lines that clear unused section variables on 22 section lemmas; closing
   theorem memchr_c_w (the contract over the family's symbol record). *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/SysPShared.v, SHA-256
   3a3475efa5a7a068451426477dfdf60caed941c6d2fa4f481fcfef1368e0dbd7 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/MemcpyShared.v, SHA-256
   5a6f591063fa60a5490d98374992c9c3251dd8283a362809f78feb2e01e274bd and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P5w.v, SHA-256
   a8aeabbe5cc0ad538cd626b6d400392ac707046f1dfd652e485b96a0cf33ff9d and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/ExtendShared.v, SHA-256
   ae737b7a77b20850e9f2f8c756078244bedb7f7a573a4c3c063f402b7dbf1c65 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P1.v, SHA-256
   f380e924cf3a7db2ba90a383bc5a6fd8513e677b1f90a8e6483fefc917c699c9 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2.v, SHA-256
   b0e5ad36d2ce477f0bf2ad936ea98d9b3e0817e3937ad57bfbbda8a6f653f61d and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P12w.v, SHA-256
   73a44ab1c2e6b9097d12a57db6d0467de9c91c3d952003d31a7bd9e6688df106 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9.v, SHA-256
   64144909b341509a79c2d093281f64c62711b59b73e565b80bde269b51fe7000 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P10.v, SHA-256
   10eed817a74b40822036db7f67851427ac38c779d827069984f41303f2aa3a9b and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P5lock.v, SHA-256
   4d599bd046cc5fe1f99cbbd3bef299dbc88296041ce0d06792414a8e4c4215f4 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P5se2.v, SHA-256
   d678fcf90bffeda932a7c08a3ff666b7d87e29ee3c010926364e679700dc3eb5 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9c.v, SHA-256
   b69a0cedeb1cef84e1e5285ec4b1d7a3edf964a0e6c38ad92f2851db02a7d9d2 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9b.v, SHA-256
   62d687cadc1a653834c74cb0f7129ba725b0038044fdeb555336dc8fe90fb24f and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/MemchrPShared.v, SHA-256
   a17a107afd8d639612e69154bd81a756b5037db0ed0a21d304aa66d34159bec8; 14 files joined in one, each a module with its old
   name; the lists of instruction words of its source; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P9CodeAnd13More.v, SHA-256
   2f8987ee9700ae0e819bc6f33352c88cf799a56375f55231517f6bef2bd836b5; with the module paths of this target. *)
(* 14 modules, each named after the file that it was; other files name them P9CodeAnd13More.<module>: SysPSharedCode,
   MemcpySharedCode, P5wCode, ExtendSharedCode, P1Code, P2Code, P12wCode, P9Code, P10Code, P5lockCode, P5se2Code,
   P9cCode, P9bCode, MemchrPSharedCode. *)
From Stdlib Require ZArith.ZArith Lists.List.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More.

Module SysPSharedCode.
(** The instructions of the functions that SysPShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __syscall_ret_items (c_28 : Z) : list item := [IW 0xfffff5b7; IW 0x0015859b; IW 0x02b56663; IW 0xff010113; IW
  0x00113423; IW 0x00813023; IW 0x40a0043b;
  IJ 1 c_28; IW 0x00852023; IW 0xfff00513; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067].

Definition read_items (c_36 s___syscall_ret : Z) : list item := [IW 0xff010113; IW 0x00113423; IW 0x00060693; IW
  0x00058613; IW 0x00050593; IW 0x03f00513; IW 0x00000713;
  IW 0x00000793; IW 0x00000813; IJ 1 c_36; IW 0x00813083; IW 0x01010113; IJ 0 s___syscall_ret].

Definition close_items (c_8 c_40 s___syscall_ret : Z) : list item := [IW 0xff010113; IW 0x00113423; IJ 1 c_8; IW
  0x00050593; IW 0x03900513; IW 0x00000613; IW 0x00000693;
  IW 0x00000713; IW 0x00000793; IW 0x00000813; IJ 1 c_40; IW 0x0005051b; IW 0x00450593; IW 0x0015b593;
  IW 0xfff58593; IW 0x00a5f533; IJ 1 s___syscall_ret; IW 0x0005051b; IW 0x00813083; IW 0x01010113; IW 0x00008067].

Definition open_items (d_32 c_124 s___syscall_ret c_224 : Z) : list item := [IW 0xfa010113; IW 0x02113423; IW
  0x02813023; IW 0x00913c23; IW 0x00058413; IW 0x00050293; IW 0x05013823;
  IW 0x05113c23; IA 10 d_32; IL (load_word 3 9 10) d_32 4; IW 0x02c13823; IW 0x02d13c23; IW 0x04e13023;
  IW 0x04f13423; IW 0x0004b503; IW 0x0405f593; IW 0x00a13823; IW 0x00059c63; IW 0x00410537; IW 0x00a475b3;
  IW 0x00a58663; IW 0x00000713; IW 0x0080006f; IW 0x03016703; IW 0x000086b7; IW 0x00d466b3; IW 0x03800513;
  IW 0xf9c00593; IW 0x00028613; IW 0x00000793; IW 0x00000813; IJ 1 c_124; IW 0x02c41413; IW 0x00050693;
  IW 0x02045663; IW 0x80000537; IW 0xfff5051b; IW 0x00150593; IW 0x00b6f5b3; IW 0x00059c63; IW 0x00a6f533;
  IW 0x01900893; IW 0x00200593; IW 0x00100613; IW 0x00000073; IW 0x0006851b; IJ 1 s___syscall_ret; IW 0x0004b583;
  IW 0x01013603; IW 0x00c59e63; IW 0x0005051b; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x06010113;
  IW 0x00008067; IJ 1 c_224].

Definition syscall_cp_items (s_sccp : Z) : list item := [IJ 0 s_sccp].

Definition sccp_items : list item := [IW 0x00050893; IW 0x00058513; IW 0x00060593; IW 0x00068613; IW 0x00070693; IW
  0x00078713; IW 0x00080793;
  IW 0x00000073; IW 0x00008067].

Definition errno_location_items : list item := [IW 0x00020513; IW 0xf5c50513; IW 0x00008067].

Definition aio_close_items : list item := [IW 0x00008067].
End SysPSharedCode.

Module MemcpySharedCode.
(** The instructions of the functions that MemcpyShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition memcpy_items : list item := [IW 0x0035f693; IW 0x10068863; IW 0x02060e63; IW 0x00158713; IW 0x00100793; IW
  0x00050693; IW 0x0005c883;
  IW 0x00060813; IW 0x00158593; IW 0x00377293; IW 0x01168023; IW 0x00168693; IW 0xfff60613; IW 0x00028a63;
  IW 0x00170713; IW 0xfcf81ee3; IW 0x0080006f; IW 0x00050693; IW 0x0036f793; IW 0x0c078a63; IW 0x02000713;
  IW 0x02e67063; IW 0x01000713; IW 0x24e67863; IW 0x00867713; IW 0x2c071e63; IW 0x00467713; IW 0x32071463;
  IW 0x3500006f; IW 0x0005a703; IW 0x00300813; IW 0x11078e63; IW 0x00200813; IW 0x19079c63; IW 0x00875793;
  IW 0xffe60613; IW 0x00e68023; IW 0x00f680a3; IW 0x00268693; IW 0x01058593; IW 0x01100793; IW 0x0107581b;
  IW 0xff45a883; IW 0xff85a283; IW 0xffc5a303; IW 0x0005a703; IW 0x01089393; IW 0x0108d89b; IW 0x0103e833;
  IW 0x01029393; IW 0x0102d29b; IW 0x0113e8b3; IW 0x01031393; IW 0x0103531b; IW 0x0053e2b3; IW 0x01071393;
  IW 0x0063e333; IW 0xff060613; IW 0x0106a023; IW 0x0116a223; IW 0x0056a423; IW 0x0066a623; IW 0x01068693;
  IW 0x01058593; IW 0xfac7e2e3; IW 0xff258593; IW 0x01000713; IW 0xf4e66ae3; IW 0x19c0006f; IW 0x00050693;
  IW 0x00357793; IW 0xf2079ae3; IW 0x01000713; IW 0x02e66c63; IW 0x00f00713; IW 0x0005a783; IW 0x0045a803;
  IW 0x0085a883; IW 0x00c5a283; IW 0x01058593; IW 0xff060613; IW 0x00f6a023; IW 0x0106a223; IW 0x0116a423;
  IW 0x0056a623; IW 0x01068693; IW 0xfcc76ae3; IW 0x00800713; IW 0x00e66e63; IW 0x0005a703; IW 0x0045a783;
  IW 0x00e6a023; IW 0x00f6a223; IW 0x00868693; IW 0x00858593; IW 0x00467713; IW 0x24070063; IW 0x0005a703;
  IW 0x00458593; IW 0x00e6a023; IW 0x00468693; IW 0x22c0006f; IW 0x00e68023; IW 0x00168693; IW 0xfff60613;
  IW 0x01058593; IW 0x01200793; IW 0x0087581b; IW 0xff45a883; IW 0xff85a283; IW 0xffc5a303; IW 0x0005a703;
  IW 0x01889393; IW 0x0088d89b; IW 0x0103e833; IW 0x01829393; IW 0x0082d29b; IW 0x0113e8b3; IW 0x01831393;
  IW 0x0083531b; IW 0x0053e2b3; IW 0x01871393; IW 0x0063e333; IW 0xff060613; IW 0x0106a023; IW 0x0116a223;
  IW 0x0056a423; IW 0x0066a623; IW 0x01068693; IW 0x01058593; IW 0xfac7e2e3; IW 0xff158593; IW 0x01000713;
  IW 0xe4e666e3; IW 0x0940006f; IW 0x00875793; IW 0x01075813; IW 0xffd60613; IW 0x00e68023; IW 0x00f680a3;
  IW 0x01068123; IW 0x00368693; IW 0x01058593; IW 0x01000793; IW 0x0187581b; IW 0xff45a883; IW 0xff85a283;
  IW 0xffc5a303; IW 0x0005a703; IW 0x00889393; IW 0x0188d89b; IW 0x0103e833; IW 0x00829393; IW 0x0182d29b;
  IW 0x0113e8b3; IW 0x00831393; IW 0x0183531b; IW 0x0053e2b3; IW 0x00871393; IW 0x0063e333; IW 0xff060613;
  IW 0x0106a023; IW 0x0116a223; IW 0x0056a423; IW 0x0066a623; IW 0x01068693; IW 0x01058593; IW 0xfac7e2e3;
  IW 0xff358593; IW 0x01000713; IW 0xdae66ce3; IW 0x0005c703; IW 0x0015c783; IW 0x0025c803; IW 0x0035c883;
  IW 0x0045c283; IW 0x0055c303; IW 0x0065c383; IW 0x0075ce03; IW 0x00e68023; IW 0x00f680a3; IW 0x01068123;
  IW 0x011681a3; IW 0x0085c703; IW 0x0095c783; IW 0x00a5c803; IW 0x00b5c883; IW 0x00568223; IW 0x006682a3;
  IW 0x00768323; IW 0x01c683a3; IW 0x00c5c283; IW 0x00d5c303; IW 0x00e5c383; IW 0x00f5ce03; IW 0x01058593;
  IW 0x00e68423; IW 0x00f684a3; IW 0x01068523; IW 0x011685a3; IW 0x01068713; IW 0x00568623; IW 0x006686a3;
  IW 0x00768723; IW 0x01c687a3; IW 0x00070693; IW 0x00867713; IW 0xd20706e3; IW 0x0005c703; IW 0x0015c783;
  IW 0x0025c803; IW 0x0035c883; IW 0x0045c283; IW 0x0055c303; IW 0x0065c383; IW 0x0075ce03; IW 0x00858593;
  IW 0x00e68023; IW 0x00f680a3; IW 0x01068123; IW 0x011681a3; IW 0x00868713; IW 0x00568223; IW 0x006682a3;
  IW 0x00768323; IW 0x01c683a3; IW 0x00070693; IW 0x00467713; IW 0x02070863; IW 0x0005c703; IW 0x0015c783;
  IW 0x0025c803; IW 0x0035c883; IW 0x00458593; IW 0x00468293; IW 0x00e68023; IW 0x00f680a3; IW 0x01068123;
  IW 0x011681a3; IW 0x00028693; IW 0x00267713; IW 0x00071863; IW 0x00167613; IW 0x02061663; IW 0x00008067;
  IW 0x0005c703; IW 0x0015c783; IW 0x00258593; IW 0x00268813; IW 0x00e68023; IW 0x00f680a3; IW 0x00080693;
  IW 0x00167613; IW 0xfc060ee3; IW 0x0005c583; IW 0x00b68023; IW 0x00008067].
End MemcpySharedCode.

Module P5wCode.
(** The instructions of the functions that P5w.v walks, once for every build: the words that do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __do_fini_items (d_16 d_60 d_76 c_88 d_96 d_112 : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IW 0x00813023; IW 0x01010413; IA 10 d_16; IL (addi_word 10 10) d_16 4;
  IW 0x00054503; IW 0x00157513; IW 0x00050663; IW 0x0040006f; IW 0x0580006f; IA 10 d_16;
  IL (addi_word 11 10) d_16 4; IW 0x00100513; IW 0x00a58023; IA 10 d_60; IL (load_word 3 10 10) d_60 4;
  IW 0x00050e63; IW 0x0040006f; IA 10 d_76; IL (addi_word 10 10) d_76 4; IW 0x00053503; IJ 1 c_88; IW 0x0040006f;
  IA 10 d_96; IL (load_word 3 10 10) d_96 4; IW 0x00050c63; IW 0x0040006f; IA 10 d_112;
  IL (addi_word 10 10) d_112 4; IW 0x000000ef; IW 0x0040006f; IW 0x00813083; IW 0x00013403; IW 0x01010113;
  IW 0x00008067].

Definition exit_items (d_24 s___funcs_on_exit s_libc_exit_fini s___stdio_exit_needed s__Exit : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IW 0x00813023; IW 0x00000593; IW 0x00020613; IW 0xf5862603; IA 13 d_24;
  IL (addi_word 13 13) d_24 4; IW 0x1606a72f; IW 0x00b71663; IW 0x1ec6a7af; IW 0xfe079ae3; IW 0x0007059b;
  IW 0x02c58263; IW 0x02058263; IW 0x04900893; IW 0x00000593; IW 0x00000613; IW 0x00000693; IW 0x00000513;
  IW 0x00000073; IW 0xff9ff06f; IW 0x00000023; IW 0x00050413; IJ 1 s___funcs_on_exit; IJ 1 s_libc_exit_fini;
  IJ 1 s___stdio_exit_needed; IW 0x00040513; IJ 1 s__Exit].

Definition __libc_exit_fini_items (d_16 d_20 c_72 : Z) : list item :=
  [IW 0xfe010113; IW 0x00113c23; IW 0x00813823; IW 0x00913423; IA 10 d_16; IA 11 d_20;
  IL (load_word 3 10 10) d_16 8; IL (load_word 3 8 11) d_20 8; IW 0x00a47c63; IW 0xff853583; IW 0xff850493;
  IW 0x000580e7; IW 0x00048513; IW 0xfe9468e3; IW 0x01813083; IW 0x01013403; IW 0x00813483; IW 0x02010113;
  IJ 0 c_72].

Definition __towrite_items : list item :=
  [IW 0x08852603; IW 0x00056583; IW 0xfff60693; IW 0x00c6e633; IW 0x0085f693; IW 0x08c52423; IW 0x02069663;
  IW 0x05853603; IW 0x06053683; IW 0x02c53c23; IW 0x00d606b3; IW 0x00053423; IW 0x00053823; IW 0x02d53023;
  IW 0x02c53423; IW 0x00000513; IW 0x00008067; IW 0x0205e593; IW 0x00b52023; IW 0xfff00513; IW 0x00008067].
End P5wCode.

Module ExtendSharedCode.
(** The instructions of the functions that ExtendShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __extenddftf2_items : list item := [IW 0xe20505d3; IW 0x00159613; IW 0x03565613; IW 0x00c59513; IW
  0x00c55513; IW 0x02060a63; IW 0x7ff00693;
  IW 0x0ed61863; IW 0x00455693; IW 0x03c51513; IW 0x00008637; IW 0xfff60613; IW 0x03f5d593; IW 0x03061613;
  IW 0x03f59593; IW 0x00d66633; IW 0x00b665b3; IW 0x00008067; IW 0x0e050863; IW 0x00155613; IW 0x555556b7;
  IW 0x33333737; IW 0x0f0f17b7; IW 0x01010837; IW 0x00c568b3; IW 0x5556869b; IW 0x3337071b; IW 0xf0f7879b;
  IW 0x1018081b; IW 0x0028d293; IW 0x0058e8b3; IW 0x02069293; IW 0x005686b3; IW 0x02071293; IW 0x00570733;
  IW 0x02079293; IW 0x005787b3; IW 0x02081293; IW 0x00580833; IW 0x0048d293; IW 0x0058e8b3; IW 0x0088d293;
  IW 0x0058e8b3; IW 0x0108d293; IW 0x0058e8b3; IW 0x0208d293; IW 0x0058e8b3; IW 0xfff8c893; IW 0x0018d293;
  IW 0x00d2f6b3; IW 0x40d886b3; IW 0x00e6f8b3; IW 0x0026d693; IW 0x00e6f6b3; IW 0x00d886b3; IW 0x0046d713;
  IW 0x00e686b3; IW 0x00004737; IW 0x00f6f6b3; IW 0x030686b3; IW 0x0386d693; IW 0xc0c70713; IW 0xff168813;
  IW 0x03168793; IW 0x04084863; IW 0x010518b3; IW 0x0540006f; IW 0x00f00693; IW 0x00a69693; IW 0x00d60633;
  IW 0x00455693; IW 0x03c51513; IW 0x03f5d593; IW 0x03061613; IW 0x03f59593; IW 0x00d66633; IW 0x00b665b3;
  IW 0x00008067; IW 0x03f5d593; IW 0x03001613; IW 0x03f59593; IW 0x00066633; IW 0x00b665b3; IW 0x00008067;
  IW 0x00e00893; IW 0x40d888bb; IW 0x011658b3; IW 0x40d70633; IW 0x43f85693; IW 0x00f51533; IW 0x00100713;
  IW 0x00a6f533; IW 0x03071713; IW 0x00e8c6b3; IW 0x03f5d593; IW 0x03061613; IW 0x03f59593; IW 0x00d66633;
  IW 0x00b665b3; IW 0x00008067].
End ExtendSharedCode.

Module P1Code.
(** The instructions of the functions that P1.v walks, once for every build: the words that do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition istrlen_items : list item :=
  [IW 0x00000593; IW 0x00b50633; IW 0x00064603; IW 0x00158593; IW 0xfe061ae3; IW 0xfff58513; IW 0x00008067].

Definition istrchr_items : list item :=
  [IW 0x00054683; IW 0x0ff5f613; IW 0x00c69463; IW 0x00008067; IW 0x00068e63; IW 0x00154683; IW 0x00150593;
  IW 0x00058513; IW 0xfec698e3; IW 0x00058513; IW 0x00008067; IW 0x00000513; IW 0x00008067].

Definition imemset_items : list item :=
  [IW 0x00a666b3; IW 0x00f6f693; IW 0x02068063; IW 0x04060863; IW 0x00c50633; IW 0x00050693; IW 0x00b68023;
  IW 0x00168693; IW 0xfec69ce3; IW 0x0380006f; IW 0x02060a63; IW 0x00c50633; IW 0x00859693; IW 0x00b6e5b3;
  IW 0x01059693; IW 0x00b6e5b3; IW 0x02059693; IW 0x00b6e5b3; IW 0x00050693; IW 0x00b6b023; IW 0x00b6b423;
  IW 0x01068693; IW 0xfec6eae3; IW 0x00008067].

Definition pop_arg_items (d_16 s___extenddftf2 : Z) : list item :=
  [IW 0xff758593; IW 0x01100693; IW 0x0eb6ec63; IW 0x00259593; IA 13 d_16; IL (addi_word 13 13) d_16 4;
  IW 0x00d585b3; IW 0x0005a583; IW 0x00d585b3; IW 0x00058067; IW 0x00063583; IW 0x00858693; IW 0x00d63023;
  IW 0x0005b583; IW 0x00b53023; IW 0x00008067; IW 0xff010113; IW 0x00113423; IW 0x00813023; IW 0x00063583;
  IW 0x00858693; IW 0x00d63023; IW 0x0005b507; IW 0x00050413; IJ 1 s___extenddftf2; IW 0x00a43023; IW 0x00b43423;
  IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023;
  IW 0x00058583; IW 0x00b53023; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x0005e583;
  IW 0x00b53023; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x00059583; IW 0x00b53023;
  IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x0005c583; IW 0x00b53023; IW 0x00008067;
  IW 0x00063583; IW 0x00f58593; IW 0xff05f593; IW 0x01058693; IW 0x00d63023; IW 0x0005b603; IW 0x0085b583;
  IW 0x00c53023; IW 0x00b53423; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x0005d583;
  IW 0x00b53023; IW 0x00008067; IW 0x00063583; IW 0x00858693; IW 0x00d63023; IW 0x0005a583; IW 0x00b53023;
  IW 0x00008067].

Definition _ZN6__asan21GetCurrentThreadStatsEv_items (s__ZN6__asan16GetCurrentThreadEv d_36 : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IJ 1 s__ZN6__asan16GetCurrentThreadEv; IW 0x00050c63; IW 0x7ff50513;
  IW 0x2f150513; IW 0x00813083; IW 0x01010113; IW 0x00008067; IA 10 d_36; IL (addi_word 10 10) d_36 4;
  IW 0x00813083; IW 0x01010113; IW 0x00008067].

Definition _ZN11__sanitizer18internal_allocatorEv_items (d_24 d_124 s___sanitizer_internal_memset d_228 c_244
  s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv : Z) : list item :=
  [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IA 10 d_24;
  IL (addi_word 8 10) d_24 4; IW 0x00040503; IW 0x0230000f; IW 0x0e051e63; IW 0x00140513; IW 0x0ff00593;
  IW 0x00100613; IW 0xffc57693; IW 0x00357713; IW 0x00371713; IW 0x00e595bb; IW 0x00e6163b; IW 0x1406a7af;
  IW 0x00060813; IW 0x0107c833; IW 0x00b87833; IW 0x0107c833; IW 0x1906a82f; IW 0xfe0814e3; IW 0x00e7d5bb;
  IW 0x0ff5f593; IW 0x0c059c63; IW 0x00040503; IW 0x0a051263; IA 10 d_124; IW 0x000815b7;
  IL (addi_word 9 10) d_124 8; IW 0x0085851b; IW 0x00a48533; IW 0x02800613; IW 0x00000593;
  IJ 1 s___sanitizer_internal_memset; IW 0x00048023; IW 0x00848513; IW 0x00040637; IW 0x000409b7; IW 0x00000593;
  IJ 1 s___sanitizer_internal_memset; IW 0x0409851b; IW 0x00a48533; IW 0x01b00613; IW 0x00761613; IW 0x00000593;
  IJ 1 s___sanitizer_internal_memset; IW 0x00041937; IW 0xdc09051b; IW 0x00a48533; IW 0x2489861b; IW 0x00000593;
  IJ 1 s___sanitizer_internal_memset; IA 10 d_228; IL (load_word 3 19 10) d_228 4; IW 0x0009b503; IW 0x00051663;
  IJ 1 c_244; IW 0x00a9b023; IW 0x012485b3; IW 0xdd09061b; IW 0x00c48633; IW 0x00100693; IW 0xdca5b023;
  IW 0xdcc5b423; IW 0x0310000f; IW 0x00d40023; IW 0x0310000f; IW 0x000400a3; IA 10 d_124;
  IL (addi_word 10 10) d_124 4; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983;
  IW 0x03010113; IW 0x00008067; IJ 1 s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv; IW 0x00040503; IW 0xfc0516e3;
  IW 0xf29ff06f].
End P1Code.

Module P2Code.
(** The instructions of the functions that P2.v walks, once for every build: the words that do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __fwritex_items (s___towrite c_256 : Z) : list item :=
  [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
  IW 0x01513423; IW 0x00060413; IW 0x00058493; IW 0x02063583; IW 0x00050913; IW 0x08058263; IW 0x02843503;
  IW 0x40a585b3; IW 0x0295fc63; IW 0x04843303; IW 0x00040513; IW 0x00090593; IW 0x00048613; IW 0x03813083;
  IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113;
  IW 0x00030067; IW 0x09042583; IW 0x00000993; IW 0x0605ce63; IW 0x06048c63; IW 0x00000a13; IW 0x00990ab3;
  IW 0xfff00593; IW 0x00a00613; IW 0x00ba86b3; IW 0x0006c683; IW 0x02c68a63; IW 0x001a0a13; IW 0xfff58593;
  IW 0xff4496e3; IW 0x00000993; IW 0x0480006f; IW 0x00040513; IJ 1 s___towrite; IW 0x00050663; IW 0x00000513;
  IW 0x0500006f; IW 0x02043583; IW 0xf69ff06f; IW 0x04843683; IW 0x414489b3; IW 0x00040513; IW 0x00090593;
  IW 0x00098613; IW 0x000680e7; IW 0x03356663; IW 0x02843503; IW 0x414a8933; IW 0x000a0493; IW 0x00090593;
  IW 0x00048613; IJ 1 c_256; IW 0x02843503; IW 0x00950533; IW 0x02a43423; IW 0x00998533; IW 0x03813083;
  IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113;
  IW 0x00008067].

Definition fwrite_items (s___lockfile s___fwritex s___unlockfile : Z) : list item :=
  [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
  IW 0x01513423; IW 0x00068993; IW 0x00060413; IW 0x00058493; IW 0x08c6a583; IW 0x02960933; IW 0x0405c463;
  IW 0x00050a13; IW 0x00098513; IJ 1 s___lockfile; IW 0x00050a93; IW 0x000a0513; IW 0x00090593; IW 0x00098613;
  IJ 1 s___fwritex; IW 0x00050a13; IW 0x000a8663; IW 0x00098513; IJ 1 s___unlockfile; IW 0x032a1463;
  IW 0x0014b513; IW 0xfff50513; IW 0x00857533; IW 0x01c0006f; IW 0x00090593; IW 0x00098613; IJ 1 s___fwritex;
  IW 0x00050a13; IW 0xff2500e3; IW 0x029a5533; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903;
  IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113; IW 0x00008067].
End P2Code.

Module P12wCode.
(** The instructions of the functions that P12w.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition target_run_items (d_52 c_96 c_116 s_oft_exit_guard s_atexit c_200 s_emit_printf c_244 d_304 d_316 : Z)
  : list item :=
  [IW 0xfb010113; IW 0x04113423; IW 0x04813023; IW 0x02913c23; IW 0x03213823; IW 0x03313423; IW 0x03413023;
  IW 0x01513c23; IW 0x01613823; IW 0x01713423; IW 0x00068413; IW 0x00060493; IW 0x00058913; IA 11 d_52;
  IL (addi_word 20 11) d_52 4; IW 0x000a4583; IW 0x00050993; IW 0x02058e63; IW 0x04090c63; IW 0x0009c503;
  IW 0x00357513; IW 0x00150a93; IW 0x04040863; IW 0x00040513; IJ 1 c_96; IW 0x02050a63; IW 0x00050913;
  IW 0x00048593; IW 0x00040613; IJ 1 c_116; IW 0x00090493; IW 0x0340006f; IW 0x00100513; IW 0x00aa0023;
  IA 10 s_oft_exit_guard; IL (addi_word 10 10) s_oft_exit_guard 4; IJ 1 s_atexit; IW 0x08050e63; IW 0x00200513;
  IW 0x0680006f; IW 0x00100a93; IW 0xfa041ce3; IW 0x00000913; IW 0x010a0493; IW 0x00000b13; IW 0xffe00b93;
  IW 0x00100513; IW 0x00aa0223; IW 0x00048513; IW 0x00040593; IJ 1 c_200; IW 0x00050993; IW 0x000a0223;
  IW 0x00050593; IJ 1 s_emit_printf; IW 0xfff9899b; IW 0x0179f463; IW 0x00100b13; IW 0xfffa8a9b; IW 0xfc0a96e3;
  IW 0x00090513; IJ 1 c_244; IW 0x001b3513; IW 0xfff50513; IW 0x04e57513; IW 0x04813083; IW 0x04013403;
  IW 0x03813483; IW 0x03013903; IW 0x02813983; IW 0x02013a03; IW 0x01813a83; IW 0x01013b03; IW 0x00813b83;
  IW 0x05010113; IW 0x00008067; IA 10 d_304; IL (load_word 3 10 10) d_304 4; IW 0xf00508e3; IA 10 d_316;
  IL (addi_word 10 10) d_316 4; IW 0x00850593; IW 0x00b13023; IW 0x00010593; IW 0x000000ef; IW 0xef5ff06f].

Definition main_items (s_open c_80 d_96 c_124 c_200 c_228 s_close c_348 s_target_run c_384 d_408 d_424 c_432 d_452
  d_480 c_496 d_568 d_596 d_628 s_exit d_668 : Z) : list item :=
  [IW 0xfb010113; IW 0x04113423; IW 0x04813023; IW 0x02913c23; IW 0x03213823; IW 0x03313423; IW 0x03413023;
  IW 0x01513c23; IW 0x01613823; IW 0x01713423; IW 0x00200413; IW 0x16851663; IW 0x0085b903; IW 0x00090513;
  IW 0x00000593; IJ 1 s_open; IW 0x24054863; IW 0x00050a13; IW 0x00010537; IW 0x00010ab7; IJ 1 c_80;
  IW 0x24050a63; IW 0x00050b93; IW 0x00000993; IA 10 d_96; IL (addi_word 22 10) d_96 4; IW 0x03501263;
  IW 0x0280006f; IW 0x01348533; IW 0x000b0593; IW 0x000b8613; IJ 1 c_124; IW 0x013b89b3; IW 0x00048b93;
  IW 0x01598663; IW 0x000b8493; IW 0x03c0006f; IW 0x01a9d513; IW 0x1a051863; IW 0x00199a93; IW 0x000a8513;
  IJ 1 c_80; IW 0x1c050063; IW 0x00050493; IW 0x00098a63; IW 0x00048513; IW 0x000b8593; IW 0x00098613; IJ 1 c_124;
  IW 0x000b8513; IJ 1 c_200; IW 0x413a8633; IW 0x00010537; IW 0x00a66463; IW 0x00010637; IW 0x000a0513;
  IW 0x000b0593; IJ 1 c_228; IW 0x14054263; IW 0x00050b93; IW 0xf80510e3; IW 0x000a0513; IJ 1 s_close;
  IW 0x00500513; IW 0x0b357c63; IW 0x00148a83; IW 0x0004c503; IW 0x039a9593; IW 0x0315d593; IW 0x00a5e933;
  IW 0x00690513; IW 0x0aa9ec63; IW 0x00248413; IW 0x01240533; IW 0x00154583; IW 0x00054603; IW 0x00254683;
  IW 0x00354703; IW 0x00859593; IW 0x00c5e5b3; IW 0x41298a33; IW 0x00450993; IW 0x01069693; IW 0x0187151b;
  IW 0x00a6e533; IW 0x00a5e533; IW 0xffaa0a13; IJ 1 c_348; IW 0x00040513; IW 0x00090593; IW 0x00098613;
  IW 0x000a0693; IJ 1 s_target_run; IW 0x000ac663; IW 0x00050413; IW 0x0780006f; IJ 1 c_384; IW 0x0fb00593;
  IW 0x00050413; IW 0x06b56463; IW 0x0fb00413; IW 0x0600006f; IA 10 d_408; IL (load_word 3 10 10) d_408 4;
  IW 0x00053503; IW 0x0005b603; IA 11 d_424; IL (addi_word 11 11) d_424 4; IJ 1 c_432; IW 0x0480006f; IA 10 d_408;
  IL (load_word 3 10 10) d_408 4; IW 0x00053683; IA 10 d_452; IW 0x01f00593; IL (addi_word 10 10) d_452 8;
  IW 0x01c0006f; IA 10 d_408; IL (load_word 3 10 10) d_408 4; IW 0x00053683; IA 10 d_480; IW 0x01f00593;
  IL (addi_word 10 10) d_480 8; IW 0x00100613; IJ 1 c_496; IW 0x00048513; IJ 1 c_200; IW 0x00040513;
  IW 0x04813083; IW 0x04013403; IW 0x03813483; IW 0x03013903; IW 0x02813983; IW 0x02013a03; IW 0x01813a83;
  IW 0x01013b03; IW 0x00813b83; IW 0x05010113; IW 0x00008067; IA 10 d_408; IL (load_word 3 10 10) d_408 4;
  IW 0x00053503; IA 11 d_568; IL (addi_word 11 11) d_568 4; IW 0x00090613; IW 0x01c0006f; IA 10 d_408;
  IL (load_word 3 10 10) d_408 4; IW 0x00053503; IA 11 d_596; IL (addi_word 11 11) d_596 4; IW 0x04000637;
  IJ 1 c_432; IW 0x0240006f; IA 10 d_408; IL (load_word 3 10 10) d_408 4; IW 0x00053683; IA 10 d_628;
  IW 0x01300593; IL (addi_word 10 10) d_628 8; IW 0x00100613; IJ 1 c_496; IW 0x00200513; IJ 1 s_exit; IA 10 d_408;
  IL (load_word 3 10 10) d_408 4; IW 0x00053503; IA 11 d_668; IL (addi_word 11 11) d_668 4; IW 0xf9dff06f;
  IA 10 d_408; IL (load_word 3 10 10) d_408 4; IW 0x00053683; IA 10 d_628; IW 0x01300593;
  IL (addi_word 10 10) d_628 8; IW 0xfc1ff06f].

Definition __stdout_write_items (g___stack_chk_guard s___stdio_write s___stack_chk_fail_local : Z) : list item :=
  [IW 0xfe010113; IW 0x00113c23; IW 0x00813823; IA 13 g___stack_chk_guard;
  IL (load_word 3 8 13) g___stack_chk_guard 4; IW 0x00043683; IW 0x00d13423; IW 0x00054683;
  IA 14 s___stdio_write; IL (addi_word 14 14) s___stdio_write 4; IW 0x0406f693;
  IW 0x04e53423; IW 0x04069663; IW 0x07852683; IW 0x00005737; IW 0x4137071b; IW 0x01d00893; IW 0x00060793;
  IW 0x00010613; IW 0x00050813; IW 0x00068513; IW 0x00058693; IW 0x00070593; IW 0x00000073; IW 0x00068593;
  IW 0x00078613; IW 0x00050693; IW 0x00080513; IW 0x00068663; IW 0xfff00693; IW 0x08d52823; IJ 1 s___stdio_write;
  IW 0x00043583; IW 0x00813603; IW 0x00c59a63; IW 0x01813083; IW 0x01013403; IW 0x02010113; IW 0x00008067;
  IJ 1 s___stack_chk_fail_local].

Definition __stdio_write_items (g___stack_chk_guard s___syscall_ret s___stack_chk_fail_local : Z) : list item :=
  [IW 0xf9010113; IW 0x06113423; IW 0x06813023; IW 0x04913c23; IW 0x05213823; IW 0x05313423; IW 0x05413023;
  IW 0x03513c23; IW 0x03613823; IW 0x00060413; IW 0x00050493; IA 10 g___stack_chk_guard; IL
  (load_word 3 21 10) g___stack_chk_guard 4;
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
  IW 0x40a40533; IW 0xf29ff06f; IJ 1 s___stack_chk_fail_local].
End P12wCode.

Module P9Code.
(** The instructions of the functions that P9.v walks, once for every build: the words that do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition p9_unlock_items : list item :=
  [IW 0x00052583; IW 0x0005c463; IW 0x00008067; IW 0x80000637; IW 0xfff60613; IW 0x00052583; IW 0x00c586bb;
  IW 0x1605272f; IW 0x00b71663; IW 0x1ed527af; IW 0xfe079ae3; IW 0x0007071b; IW 0xfeb712e3; IW 0x80000637;
  IW 0x0016061b; IW 0xfcc586e3; IW 0x06200893; IW 0x08100593; IW 0x00100613; IW 0xfda00713; IW 0x00050693;
  IW 0x00000073; IW 0xfae518e3; IW 0x06200893; IW 0x00100593; IW 0x00100613; IW 0x00068513; IW 0x00000073;
  IW 0x00008067].

Definition p9_get_meta_items (s___malloc_context s___malloc_size_classes : Z) : list item :=
  [IW 0x00f57593; IW 0x00058463; IW 0x00000023; IW 0xffc54603; IW 0xffd54683; IW 0xffe55583; IW 0x00060e63;
  IW 0x00058463; IW 0x00000023; IW 0xff856583; IW 0x0105d613; IW 0x00061463; IW 0x00000023; IW 0x00459613;
  IW 0x40c50633; IW 0xff063503; IW 0x01053703; IW 0xff060613; IW 0x01f6f693; IW 0x00c70463; IW 0x00000023;
  IW 0x02053603; IW 0x01f67713; IW 0x00d77463; IW 0x00000023; IW 0x01852783; IW 0x00100713; IW 0x00d7173b;
  IW 0x00e7f7b3; IW 0x00078463; IW 0x00000023; IW 0x01c52783; IW 0x00e7f733; IW 0x00070463; IW 0x00000023;
  IW 0xfffff737; IA 15 s___malloc_context; IW 0x00e57733; IW 0x00073703;
  IL (load_word 3 15 15) s___malloc_context 12; IW 0x00f70463;
  IW 0x00000023; IW 0x03461713; IW 0x03a75713; IW 0x02f00793; IW 0x02e7ea63; IW 0x00171713;
  IA 15 s___malloc_size_classes; IL (addi_word 15 15) s___malloc_size_classes 4; IW 0x00e78733; IW 0x00075703;
  IW 0x02d707b3; IW 0x00f5f463; IW 0x00000023;
  IW 0x00168693; IW 0x02e686b3; IW 0x00d5f863; IW 0x0100006f; IW 0x03f00693; IW 0x00d70463; IW 0x00000023;
  IW 0x00c65613; IW 0x00060a63; IW 0x00861613; IW 0xfff60613; IW 0x00b67463; IW 0x00000023; IW 0x00008067].

Definition p9_enframe_items (s___malloc_size_classes : Z) : list item :=
  [IW 0x02053703; IW 0x00c75793; IW 0x00078e63; IW 0x01f77793; IW 0x00079a63; IW 0xfffff7b7; IW 0x00f77733;
  IW 0xff070713; IW 0x0200006f; IW 0x00575713; IA 15 s___malloc_size_classes; IW 0x07e77713;
  IL (addi_word 15 15) s___malloc_size_classes 8;
  IW 0x00e78733; IW 0x00075703; IW 0x00471713; IW 0x01053803; IW 0x02b707b3; IW 0x00f807b3; IW 0x00d7c883;
  IW 0x40c702b3; IW 0xffc28293; IW 0x01078793; IW 0x00088663; IW 0xffe7d683; IW 0x00168693; IW 0xffc7c383;
  IW 0x0042d313; IW 0x0ff6f893; IW 0x00038463; IW 0x00000023; IW 0x03137e63; IW 0x0052d693; IW 0x00d366b3;
  IW 0x0026d293; IW 0x00d2e6b3; IW 0x0046d293; IW 0x00d2e6b3; IW 0x00d8f6b3; IW 0x00d338b3; IW 0xfff34293;
  IW 0x411008bb; IW 0x0058f8b3; IW 0x00d888bb; IW 0x01137463; IW 0x00000023; IW 0x00078693; IW 0x02088063;
  IW 0xfe000813; IW 0x0048969b; IW 0x00d786b3; IW 0xff078ea3; IW 0xff179f23; IW 0xfe068e23; IW 0x01053803;
  IW 0x00e78733; IW 0x410687bb; IW 0x00d60633; IW 0xffc70513; IW 0xff078793; IW 0x0047d793; IW 0x40c5083b;
  IW 0xfeb68ea3; IW 0xfef69f23; IW 0x02080463; IW 0x40c505bb; IW 0x40b0063b; IW 0x00c50633; IW 0x00500513;
  IW 0x00060023; IW 0x00a5cc63; IW 0xfe070ba3; IW 0xfeb72c23; IW 0x0100006f; IW 0x00000513; IW 0x0080006f;
  IW 0x00058513; IW 0xffd6c583; IW 0x01f5f593; IW 0x00551513; IW 0x00b56533; IW 0xfea68ea3; IW 0x00068513;
  IW 0x00008067].

Definition alloc_slot_items (g___stack_chk_guard s___malloc_lock d_456 s___malloc_size_classes s___malloc_alloc_meta
  d_520 s_small_cnt_tab s_med_cnt_tab s_enframe s___mmap s___stack_chk_fail_local : Z) : list item :=
  [IW 0xf7010113; IW 0x08113423; IW 0x08813023; IW 0x06913c23; IW 0x07213823; IW 0x07313423; IW 0x07413023;
  IW 0x05513c23; IW 0x05613823; IW 0x05713423; IW 0x05813023; IW 0x03913c23; IW 0x00058913; IW 0x00050413;
  IA 10 g___stack_chk_guard; IL (load_word 3 20 10) g___stack_chk_guard 4; IW 0x000a3503; IW 0x00341b93;
  IA 11 s___malloc_lock; IL (addi_word 22 11) s___malloc_lock 4; IW 0x02a13823; IW 0x017b0bb3; IW 0x058bb603;
  IW 0x058b8a93; IW 0x18060063;
  IW 0x01862583; IW 0x00058663; IW 0x00060513; IW 0x1300006f; IW 0x01c62583; IW 0x00863503; IW 0x00058663;
  IW 0x00aab023; IW 0x0440006f; IW 0x02c50463; IW 0x00063583; IW 0x00a5b423; IW 0x00063503; IW 0x00863583;
  IW 0x00a5b023; IW 0x000ab503; IW 0x00c51a63; IW 0x00863503; IW 0x0080006f; IW 0x00000513; IW 0x00aab023;
  IW 0x00063023; IW 0x00063423; IW 0x000ab503; IW 0x10050e63; IW 0x01c52683; IW 0x02053583; IW 0x0205f613;
  IW 0x00200713; IW 0x00060e63; IW 0x00b715bb; IW 0xfff5859b; IW 0x00b69863; IW 0x00853503; IW 0x00aab023;
  IW 0x01c52683; IW 0x01053583; IW 0x0085c603; IW 0x00c7173b; IW 0xfff7071b; IW 0x00d776b3; IW 0x00069a63;
  IW 0x00853683; IW 0x3ca68263; IW 0x00dab023; IW 0x00068513; IW 0x01852583; IW 0x00058463; IW 0x00000023;
  IW 0x01053583; IW 0x0085c583; IW 0x00200613; IW 0x00b615bb; IW 0x01c50613; IW 0x40b006bb; IW 0x00062703;
  IW 0x00d777b3; IW 0x1606282f; IW 0x00e81663; IW 0x1ef628af; IW 0xfe089ae3; IW 0x0008081b; IW 0xfee812e3;
  IW 0xfff5859b; IW 0x00b775b3; IW 0x00b52c23; IW 0x00059463; IW 0x00000023; IW 0x02052603; IW 0x03461613;
  IW 0x03a65613; IW 0xff960613; IW 0x01f00693; IW 0x00c6ec63; IW 0x00cb0633; IW 0x37864683; IW 0x00068663;
  IW 0xfff68693; IW 0x36d60c23; IW 0x40b0063b; IW 0x00c5f633; IW 0x40c586bb; IW 0x00d52c23; IW 0x02060863;
  IW 0x40b0053b; IW 0x00a5f533; IW 0x077cb5b7; IW 0x53158593; IW 0x02b50533; IA 11 d_456; IW 0x01b5551b;
  IL (addi_word 11 11) d_456 8; IW 0x00a58533; IW 0x00054503; IW 0x6840006f; IW 0x00141993;
  IA 10 s___malloc_size_classes; IL (addi_word 25 10) s___malloc_size_classes 4; IW 0x013c8533; IW 0x00055c03;
  IJ 1 s___malloc_alloc_meta; IW 0x00050493;
  IW 0xfff00513; IW 0x66048063; IW 0x1d8bb503; IA 11 d_520; IL (load_word 3 11 11) d_520 4; IW 0x00800613;
  IW 0x004c1c13; IW 0x02864a63; IW 0x00898633; IA 13 s_small_cnt_tab; IL (addi_word 13 13) s_small_cnt_tab 4;
  IW 0x00c68633;
  IW 0x00064983; IW 0x00299693; IW 0x06d57863; IW 0x00164983; IW 0x00299693; IW 0x06d57263; IW 0x00264983;
  IW 0x05c0006f; IW 0x00347613; IA 13 s_med_cnt_tab; IL (addi_word 13 13) s_med_cnt_tab 4; IW 0x00c68633;
  IW 0x00064683;
  IW 0x0016f613; IW 0x02061063; IW 0x0026961b; IW 0x02c57063; IW 0x0016d61b; IW 0x0026f713; IW 0x00060693;
  IW 0xfe0706e3; IW 0x0100006f; IW 0x00068613; IW 0x0080006f; IW 0x00068613; IW 0x00060993; IW 0x02cc0633;
  IW 0x01465693; IW 0x0019d61b; IW 0xfe0698e3; IW 0x010c0613; IW 0x00100713; IW 0x0015d693; IW 0x00e99863;
  IW 0x00c6b733; IW 0x00200793; IW 0x40e789bb; IW 0x033c0733; IW 0x01070793; IW 0x04f6f463; IW 0xff94079b;
  IW 0x01f00693; IW 0x0cf6ec63; IW 0x00fb07b3; IW 0x3787c883; IW 0x3587c283; IW 0x0648b693; IW 0x0016c693;
  IW 0x28028863; IW 0x398b4803; IW 0x405802b3; IW 0x00900313; IW 0x28534263; IW 0x06300813; IW 0x2708e863;
  IW 0x09600893; IW 0x26c0006f; IW 0x00c70593; IW 0x09d00513; IW 0x00475713; IW 0x0aa5ec63; IW 0x00170513;
  IW 0x077cb637; IW 0x0025569b; IW 0x00a6e6b3; IW 0x0015551b; IW 0x00a6e6b3; IW 0x0026d69b; IW 0x00a6e533;
  IW 0x00455693; IW 0x00a6e533; IW 0x00855693; IW 0x00a6e533; IW 0x02151693; IW 0x0316d693; IW 0x00a6e533;
  IW 0x00150693; IW 0xfff54513; IW 0x00a6f533; IA 13 d_456; IW 0x53160613; IL (addi_word 13 13) d_456 8;
  IW 0x02c50533; IW 0x01b5551b; IW 0x00a68533; IW 0x00054503; IW 0x00251513; IW 0x07c54513; IW 0x07900613;
  IW 0x40a60633; IW 0x00161613; IW 0x00cc8633; IW 0x00065603; IW 0x00c76a63; IW 0x07a00613; IW 0x0100006f;
  IW 0x00000693; IW 0x1cc0006f; IW 0x07800613; IW 0x40a60633; IW 0x00161513; IW 0x00ac8533; IW 0x00055503;
  IW 0x00a73533; IW 0x00154713; IW 0x00e66733; IW 0x0007091b; IW 0x00090513; IW 0xc25ff0ef; IW 0x06054c63;
  IW 0x00050593; IW 0x00391513; IW 0x00191913; IW 0x00ab0533; IW 0x012c8933; IW 0x00095603; IW 0x05853503;
  IW 0x014b2683; IW 0x00461613; IW 0xffc60613; IJ 1 s_enframe; IW 0x0204b583; IW 0x03459593; IW 0x0345d593;
  IW 0x02b4b023; IW 0xffd54603; IW 0x0019859b; IW 0x01f67613; IW 0x0c060613; IW 0xfec50ea3; IW 0x00c50613;
  IW 0x00060023; IW 0xfff58593; IW 0x01860633; IW 0xfe059ae3; IW 0xfff98593; IW 0x00098c93; IW 0x00058613;
  IW 0x2b40006f; IW 0x02013423; IW 0x00013423; IW 0x00013823; IW 0x00013c23; IW 0x02013023; IW 0x01013503;
  IW 0x00a4b423; IW 0x02813503; IW 0x02a4b023; IW 0x02013503; IW 0x00a4bc23; IW 0x01813503; IW 0x00a4b823;
  IW 0x00813503; IW 0x00a4b023; IW 0x0084b503; IW 0x00050463; IW 0x00000023; IW 0x0004b583; IW 0xfff00513;
  IW 0x00058463; IW 0x00000023; IW 0x018b3583; IW 0x0a058663; IW 0x00b4b423; IW 0x0005b583; IW 0x00b4b023;
  IW 0x0095b423; IW 0x0084bb03; IW 0x009b3023; IW 0x3900006f; IW 0x01f67793; IW 0x02053683;
  IA 14 s___malloc_size_classes;
  IW 0x00278813; IL (addi_word 14 14) s___malloc_size_classes 8; IW 0x0056d893; IW 0x07e8f893; IW 0x01170733;
  IW 0x00075883;
  IW 0x00178713; IW 0x00479793; IW 0x03078293; IW 0x00489793; IW 0x031288b3; IW 0x030782b3; IW 0x00f8881b;
  IW 0x0102829b; IW 0x000018b7; IW 0x00584333; IW 0x00f282bb; IW 0x0017071b; IW 0x00f8083b; IW 0xff1348e3;
  IW 0x01f6f693; IW 0x00168693; IW 0x00d76463; IW 0x00068713; IW 0xfff70713; IW 0x01f77713; IW 0x0e067613;
  IW 0x00c76633; IW 0x00c58423; IW 0x01852583; IW 0xbc0596e3; IW 0xbcdff06f; IW 0x0094b023; IW 0x0094b423;
  IW 0x018b0b13; IW 0x009b3023; IW 0x2f00006f; IW 0x00188893; IW 0x37178c23; IW 0x398b4803; IW 0x0ff00793;
  IW 0x00f81e63; IW 0x340b3c23; IW 0x360b3023; IW 0x360b3423; IW 0x360b3823; IW 0x00100813; IW 0x0080006f;
  IW 0x00180813; IW 0x01f00793; IW 0x390b0c23; IW 0x0087ca63; IW 0x00147793; IW 0x00079663; IW 0x1e0bb783;
  IW 0x00a78533; IW 0x0029979b; IW 0x06f57663; IW 0x06069463; IW 0x00347793; IW 0x00100893; IW 0x00359813;
  IW 0x01179863; IW 0x00e87663; IW 0x00200c93; IW 0x0500006f; IW 0x00200893; IW 0x01179a63; IW 0x00259893;
  IW 0x00e8f663; IW 0x00300c93; IW 0x0380006f; IW 0x00e838b3; IW 0x0017b293; IW 0x0112f8b3; IW 0x00089663;
  IW 0x00098c93; IW 0x0080006f; IW 0x00300c93; IW 0x00079c63; IW 0x00e86a63; IW 0x00159793; IW 0x00e7f463;
  IW 0x00500993; IW 0x00098c93; IW 0x039c07b3; IW 0xff000713; IW 0x40f70833; IW 0xfff58713; IW 0x00e87833;
  IW 0x010787b3; IW 0x01078993; IW 0x04069063; IW 0x00700693; IW 0x0396ec63; IW 0xfec00693; IW 0x412686b3;
  IW 0x00d776b3; IW 0x00d906b3; IW 0x01468693; IW 0x00c6f863; IW 0x00100c93; IW 0x00068993; IW 0x0140006f;
  IW 0x00259593; IW 0x00b6e663; IW 0x001c959b; IW 0xfeb564e3; IW 0x00300613; IW 0x02200693; IW 0xfff00713;
  IW 0xfff00913; IW 0x00000513; IW 0x00098593; IW 0x00000793; IJ 1 s___mmap; IW 0x13250463; IW 0xfffff5b7;
  IW 0x0204b603; IW 0x00b9f6b3; IW 0x000015b7; IW 0xff05859b; IW 0x0385d5b3; IW 0x014b2703; IW 0x03461613;
  IW 0x03465613; IW 0x00d66633; IW 0x00170713; IW 0x02c4b023; IW 0x00eb2a23; IW 0x000c8613; IW 0x00bce463;
  IW 0x00058613; IW 0xfff60593; IW 0x00b63633; IW 0xfff60613; IW 0x00b67633; IW 0xfffc8593; IW 0x1d8bb683;
  IW 0x019686b3; IW 0x00200713; IW 0x1cdbbc23; IW 0x00c716bb; IW 0xfff68693; IW 0x00d4ac23; IW 0x0184a683;
  IW 0x00b7173b; IW 0xfff6c693; IW 0x00d706b3; IW 0x00d4ae23; IW 0x00a4b823; IW 0x00953023; IW 0x0104b503;
  IW 0x00854683; IW 0x01f67613; IW 0x01f5f593; IW 0x0e06f693; IW 0x00c6e633; IW 0x00c50423; IW 0x0204b503;
  IW 0xfffff637; IW 0x03a41413; IW 0x03445413; IW 0x00c57533; IW 0x00b465b3; IW 0x00a5e533; IW 0x02050513;
  IW 0x02a4b023; IW 0x0184a503; IW 0xfff50513; IW 0x00a4ac23; IW 0x0084b503; IW 0x00050463; IW 0x00000023;
  IW 0x0004b503; IW 0x00050463; IW 0x00000023; IW 0x000ab503; IW 0x00050e63; IW 0x00a4b423; IW 0x00053503;
  IW 0x00a4b023; IW 0x00953423; IW 0x0084ba83; IW 0x00c0006f; IW 0x0094b023; IW 0x0094b423; IW 0x00000513;
  IW 0x009ab023; IW 0x08c0006f; IW 0x02013423; IW 0x00013423; IW 0x00013823; IW 0x00013c23; IW 0x02013023;
  IW 0x01013503; IW 0x00a4b423; IW 0x02813503; IW 0x02a4b023; IW 0x02013503; IW 0x00a4bc23; IW 0x01813503;
  IW 0x00a4b823; IW 0x00813503; IW 0x00a4b023; IW 0x0084b503; IW 0x00050463; IW 0x00000023; IW 0x0004b503;
  IW 0x00050463; IW 0x00000023; IW 0x018b3503; IW 0x00050e63; IW 0x00a4b423; IW 0x00053503; IW 0x00a4b023;
  IW 0x00953423; IW 0x0084bb03; IW 0x0100006f; IW 0x0094b023; IW 0x0094b423; IW 0x018b0b13; IW 0x009b3023;
  IW 0xfff00513; IW 0x000a3583; IW 0x03013603; IW 0x02c59c63; IW 0x08813083; IW 0x08013403; IW 0x07813483;
  IW 0x07013903; IW 0x06813983; IW 0x06013a03; IW 0x05813a83; IW 0x05013b03; IW 0x04813b83; IW 0x04013c03;
  IW 0x03813c83; IW 0x09010113; IW 0x00008067; IJ 1 s___stack_chk_fail_local].
End P9Code.

Module P10Code.
(** The instructions of the functions that P10.v walks, once for every build: the words that do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __libc_free_items (s_get_meta s___malloc_size_classes s___libc_p3 s___malloc_lock s___lock
  s_nontrivial_free s___unlock s____errno_location s___munmap : Z) : list item :=
  [IW 0x1c050463; IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423;
  IW 0x00050493; IJ 1 s_get_meta; IW 0x02053583; IW 0xffd4c683; IW 0x00c5d613; IW 0x01f6f413; IW 0x00060e63;
  IW 0x01f5f613; IW 0x00061a63; IW 0xfffff637; IW 0x00c5f633; IW 0xff060613; IW 0x0200006f; IW 0x0055d613;
  IA 14 s___malloc_size_classes; IW 0x07e67613; IL (addi_word 14 14) s___malloc_size_classes 8; IW 0x00c70633;
  IW 0x00065603; IW 0x00461613; IW 0x01053703; IW 0x028607b3; IW 0x0a000813; IW 0x00c70633; IW 0x00f607b3;
  IW 0x00c78613; IW 0x0056d713; IW 0x0306e663; IW 0x00500693; IW 0x00d70463; IW 0x00000023; IW 0x0087e703;
  IW 0x00400693; IW 0x00e6e463; IW 0x00000023; IW 0x0077c683; IW 0x00068463; IW 0x00000023; IW 0x409606b3;
  IW 0x00e6f463; IW 0x00000023; IW 0x40e606b3; IW 0x0006c683; IW 0x00068463; IW 0x00000023; IW 0x00064603;
  IW 0x00060463; IW 0x00000023; IW 0x00100613; IW 0x00200693; IW 0xfff00713; IW 0x00b696bb; IW 0x01c50593;
  IW 0x0086163b; IW 0xfee48ea3; IW 0xfe049f23; IW 0xfff6869b; IA 14 s___libc_p3; IW 0x01c52783; IW 0x01852803;
  IW 0x00f86833; IW 0x00c878b3; IW 0x00088463; IW 0x00000023; IL (load_word 4 17 14) s___libc_p3 28;
  IW 0x02078863; IW 0x00c8083b; IW 0x02d80463; IW 0x00c7883b; IW 0x06088e63; IW 0x1605a8af; IW 0x00f89663;
  IW 0x1f05a2af; IW 0xfe029ae3; IW 0x0008889b; IW 0xfaf89ee3; IW 0x0640006f; IW 0x00088e63; IA 11 s___malloc_lock;
  IL (addi_word 11 11) s___malloc_lock 4; IW 0x00050493; IW 0x00058513; IJ 1 s___lock; IW 0x00048513;
  IW 0x00040593; IJ 1 s_nontrivial_free; IW 0x00050413; IW 0x00058493; IA 10 s___malloc_lock;
  IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___unlock; IW 0x02048463; IJ 1 s____errno_location; IW 0x00050913;
  IW 0x00052983; IW 0x00040513; IW 0x00048593; IJ 1 s___munmap; IW 0x01392023; IW 0x0080006f; IW 0x0105a023;
  IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x03010113; IW 0x00008067].

Definition nontrivial_free_items (d_24 s___malloc_context s___malloc_size_classes s_get_meta
  s___stack_chk_fail_local : Z) : list item :=
  [IW 0xfa010113; IW 0x04113c23; IW 0x04813823; IW 0x04913423; IW 0x05213023; IW 0x03313c23; IA 12 d_24;
  IL (load_word 3 9 12) d_24 4; IW 0x0004b603; IW 0x02c13823; IW 0x02053783; IW 0x01c52603; IW 0x01852683;
  IW 0x00100713; IW 0x00b715bb; IW 0x03479713; IW 0x00c6e6b3; IW 0x0207f813; IW 0x03a75613; IW 0x10080863;
  IW 0x00b6873b; IW 0x00200813; IW 0x00f8183b; IW 0xfff8081b; IW 0x0f071e63; IW 0x02f00713;
  IA 16 s___malloc_context; IL (addi_word 18 16) s___malloc_context 4; IW 0x0ac76263; IW 0x01f7f713;
  IW 0x00c7d893; IA 16 s___malloc_size_classes; IL (addi_word 16 16) s___malloc_size_classes 4; IW 0x00088e63;
  IW 0x00071c63; IW 0xfffff2b7; IW 0x0057f7b3; IW 0xff078793; IW 0x02089063; IW 0x0780006f; IW 0x0057d793;
  IW 0x07e7f793; IW 0x00f807b3; IW 0x0007d783; IW 0x00479793; IW 0x06088063; IW 0x00161893; IW 0x01180833;
  IW 0x00085803; IW 0x00481813; IW 0x0507e663; IW 0x00853783; IW 0x04a79263; IW 0xff960793; IW 0x01f00813;
  IW 0x02f86c63; IW 0x00f907b3; IW 0x3707c783; IW 0x06400813; IW 0x0307e463; IW 0x00361793; IW 0x00f907b3;
  IW 0x1d07b783; IW 0x00371813; IW 0x00e80833; IW 0x00980813; IW 0x0507ea63; IW 0x01200793; IW 0x04e7e663;
  IW 0x00853683; IW 0x10068863; IW 0x03000593; IW 0x00b66463; IW 0x00000023; IW 0x00361593; IW 0x00b905b3;
  IW 0x0505b603; IW 0x08a68463; IW 0x00053703; IW 0x00d73423; IW 0x00053683; IW 0x00853703; IW 0x00d73023;
  IW 0x0505b683; IW 0x06a69a63; IW 0x00853683; IW 0x0680006f; IW 0x01c50713; IW 0x22069063; IW 0x03000693;
  IW 0x00d66463; IW 0x00000023; IW 0x00361613; IA 13 s___malloc_context;
  IL (addi_word 13 13) s___malloc_context 4; IW 0x00c686b3; IW 0x0506b603; IW 0x1ea60e63; IW 0x00853783;
  IW 0x00078463; IW 0x00000023; IW 0x00053783; IW 0x00078463; IW 0x00000023; IW 0x1c060863; IW 0x00c53423;
  IW 0x00063603; IW 0x00c53023; IW 0x00a63423; IW 0x00853603; IW 0x1c40006f; IW 0x00000693; IW 0x04d5b823;
  IW 0x00053023; IW 0x00053423; IW 0x04a61e63; IW 0x0505b583; IW 0x04058a63; IW 0x0185a603; IW 0x00060463;
  IW 0x00000023; IW 0x0105b603; IW 0x00864603; IW 0x00200693; IW 0x00c6963b; IW 0x01c58693; IW 0x40c0073b;
  IW 0x0006a783; IW 0x00e7f833; IW 0x1606a8af; IW 0x00f89663; IW 0x1f06a2af; IW 0xfe029ae3; IW 0x0008889b;
  IW 0xfef892e3; IW 0xfff60613; IW 0x00c7f633; IW 0x00c5ac23; IW 0x02053603; IW 0x03461593; IW 0x03a5d593;
  IW 0x02f00693; IW 0x02b6e263; IW 0x00359693; IW 0x00d906b3; IW 0x1d06b703; IW 0xfff64613; IW 0xfe066613;
  IW 0x00c70633; IW 0x1cc6b823; IW 0x02053603; IW 0x00c65613; IW 0x02061a63; IW 0x01053403; IW 0x00050993;
  IW 0x00040513; IJ 1 s_get_meta; IW 0x0109b583; IW 0xffd44603; IW 0x0005b023; IW 0x01f67593; IW 0xd7dff0ef;
  IW 0x00050613; IW 0x00098513; IW 0x0540006f; IW 0x39094603; IW 0x0ff00693; IW 0x00d61e63; IW 0x34093823;
  IW 0x34093c23; IW 0x36093023; IW 0x36093423; IW 0x00100613; IW 0x0080006f; IW 0x00160613; IW 0xff958593;
  IW 0x01f00693; IW 0x38c90823; IW 0x00b6e663; IW 0x00b905b3; IW 0x34c58823; IW 0x02053583; IW 0x01053603;
  IW 0xfffff6b7; IW 0x00d5f5b3; IW 0x00013423; IW 0x00013823; IW 0x00013c23; IW 0x02013023; IW 0x02013423;
  IW 0x01013683; IW 0x00d53423; IW 0x00813683; IW 0x00d53023; IW 0x01813683; IW 0x00d53823; IW 0x02013683;
  IW 0x00d53c23; IW 0x02813683; IW 0x02d53023; IW 0x00853683; IW 0x00068463; IW 0x00000023; IW 0x00053683;
  IW 0x00068463; IW 0x00000023; IW 0x01093683; IW 0x02068063; IW 0x00d53423; IW 0x0006b683; IW 0x00d53023;
  IW 0x00a6b423; IW 0x00853903; IW 0x00a93023; IW 0x0500006f; IW 0x00a53023; IW 0x00a53423; IW 0x01090913;
  IW 0x00a93023; IW 0x03c0006f; IW 0x05068613; IW 0x00a53023; IW 0x00a53423; IW 0x00a63023; IW 0x00072503;
  IW 0x00b56633; IW 0x160726af; IW 0x00a69663; IW 0x1ec727af; IW 0xfe079ae3; IW 0x0006869b; IW 0xfea692e3;
  IW 0x00000613; IW 0x00000593; IW 0x0004b503; IW 0x03013683; IW 0x02d51263; IW 0x00060513; IW 0x05813083;
  IW 0x05013403; IW 0x04813483; IW 0x04013903; IW 0x03813983; IW 0x06010113; IW 0x00008067;
  IJ 1 s___stack_chk_fail_local].
End P10Code.

Module P5lockCode.
(** The instructions of the functions that P5lock.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __lock_items (d_0 : Z) : list item :=
  [IA 11 d_0; IL (load_word 0 13 11) d_0 4; IW 0x1e068863; IW 0x00000613; IW 0x80000737; IW 0x0017071b;
  IW 0x160527af; IW 0x00c79663; IW 0x1ee5282f; IW 0xfe081ae3; IW 0x0007861b; IW 0x0006d463].

Definition __lock_ret_items : list item := [IW 0x00008067].
End P5lockCode.

Module P5se2Code.
(** The instructions of the functions that P5se2.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition __stdio_exit_items (s___ofl_lock d_24 s___lockfile d_116 d_208 : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IW 0x00813023; IJ 1 s___ofl_lock; IW 0x00053403; IW 0x12041663; IA 10 d_24;
  IL (load_word 3 8 10) d_24 4; IW 0x04040a63; IW 0x08c42503; IW 0x00054663; IW 0x00040513; IJ 1 s___lockfile;
  IW 0x02843503; IW 0x03843583; IW 0x00b50c63; IW 0x04843683; IW 0x00040513; IW 0x00000593; IW 0x00000613;
  IW 0x000680e7; IW 0x00843503; IW 0x01043583; IW 0x00b50c63; IW 0x05043683; IW 0x40b505b3; IW 0x00100613;
  IW 0x00040513; IW 0x000680e7; IA 10 d_116; IL (load_word 3 8 10) d_116 4; IW 0x04040a63; IW 0x08c42503;
  IW 0x00054663; IW 0x00040513; IJ 1 s___lockfile; IW 0x02843503; IW 0x03843583; IW 0x00b50c63; IW 0x04843683;
  IW 0x00040513; IW 0x00000593; IW 0x00000613; IW 0x000680e7; IW 0x00843503; IW 0x01043583; IW 0x00b50c63;
  IW 0x05043683; IW 0x40b505b3; IW 0x00100613; IW 0x00040513; IW 0x000680e7; IA 10 d_208;
  IL (load_word 3 8 10) d_208 4; IW 0x0a040e63; IW 0x08c42503; IW 0x00054663; IW 0x00040513; IJ 1 s___lockfile;
  IW 0x02843503; IW 0x03843583; IW 0x00b50c63; IW 0x04843683; IW 0x00040513; IW 0x00000593; IW 0x00000613;
  IW 0x000680e7; IW 0x00843503; IW 0x01043583; IW 0x08b50063; IW 0x05043303; IW 0x40b505b3; IW 0x00100613;
  IW 0x00040513; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00030067; IW 0x07043403; IW 0xec040ee3;
  IW 0x08c42503; IW 0x00054663; IW 0x00040513; IJ 1 s___lockfile; IW 0x02843503; IW 0x03843583; IW 0x00b50c63;
  IW 0x04843683; IW 0x00040513; IW 0x00000593; IW 0x00000613; IW 0x000680e7; IW 0x00843503; IW 0x01043583;
  IW 0xfcb500e3; IW 0x05043683; IW 0x40b505b3; IW 0x00100613; IW 0x00040513; IW 0x000680e7; IW 0xfa9ff06f;
  IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067].

Definition __ofl_lock_items (d_12 c_24 : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IW 0x00813023; IA 10 d_12; IL (addi_word 8 10) d_12 4; IW 0x00040513; IJ 1 c_24;
  IW 0x00840513; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067].
End P5se2Code.

Module P9cCode.
(** The instructions of the functions that P9c.v walks, once for every build: the words that do not depend on addresses,
  and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition p9_malloc_impl_items (s____errno_location s___malloc_lock s___mmap s___libc_p3 s___lock d_228
  s___malloc_size_classes s___malloc_alloc_meta s___unlock s___munmap s_alloc_slot s_enframe : Z) : list item :=
  [IW 0xfd010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x01213823; IW 0x01313423; IW 0x01413023;
  IW 0xffffe5b7; IW 0xfff5859b; IW 0x0015d593; IW 0x02b56a63; IJ 1 s____errno_location; IW 0x00c00593;
  IW 0x00b52023; IW 0x00000513; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983;
  IW 0x00013a03; IW 0x03010113; IW 0x00008067; IW 0x00050413; IW 0x00020537; IW 0xfec5051b; IA 11 s___malloc_lock;
  IL (addi_word 9 11) s___malloc_lock 4; IW 0x06a46663; IW 0x01440993; IW 0x00300613; IW 0x02200693;
  IW 0xfff00713; IW 0xfff00913; IW 0x00000513; IW 0x00098593; IW 0x00000793; IJ 1 s___mmap; IW 0xfb2500e3;
  IW 0x00050a13; IA 10 s___libc_p3; IL (load_word 4 10 10) s___libc_p3 4; IW 0x00050863; IA 10 s___malloc_lock;
  IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___lock; IW 0x3984c503; IW 0x0ff00593; IW 0x0cb51063;
  IW 0x3404bc23; IW 0x3604b023; IW 0x3604b423; IW 0x3604b823; IW 0x00100513; IW 0x0ac0006f; IW 0x00340513;
  IW 0x09d00593; IA 12 d_228; IW 0x00455a13; IL (addi_word 19 12) d_228 8; IW 0x10b46263; IW 0x001a0513;
  IW 0x077cb5b7; IW 0x0025561b; IW 0x00a66633; IW 0x0015551b; IW 0x53158593; IW 0x00a66633; IW 0x0026561b;
  IW 0x00a66533; IW 0x00455613; IW 0x00a66533; IW 0x00855613; IW 0x00a66533; IW 0x02151613; IW 0x03165613;
  IW 0x00a66533; IW 0x00150613; IW 0xfff54513; IW 0x00a67533; IW 0x02b50533; IW 0x01b5551b; IW 0x00a98533;
  IW 0x00054503; IW 0x07900593; IA 12 s___malloc_size_classes; IW 0x00251513; IW 0x07c54513; IW 0x40a585b3;
  IW 0x00159693; IL (addi_word 11 12) s___malloc_size_classes 20; IW 0x00d586b3; IW 0x0006d603; IW 0x06ca6063;
  IW 0x07a00613; IW 0x05c0006f; IW 0x00150513; IW 0x38a48c23; IJ 1 s___malloc_alloc_meta; IW 0x0c050063;
  IW 0x00050913; IW 0x00000993; IW 0x01453823; IW 0x00aa3023; IW 0x00001537; IW 0xfe05051b; IW 0x00a405b3;
  IW 0x03358593; IW 0x8005f593; IW 0x00a5e533; IW 0x02a93023; IW 0x00092e23; IW 0x00092c23; IW 0x0144a503;
  IW 0x00150513; IW 0x00a4aa23; IW 0x1540006f; IW 0x07800613; IW 0x40a60633; IW 0x00161513; IW 0x00a58533;
  IW 0x00055503; IW 0x00aa3533; IW 0x00154513; IW 0x00a66a33; IA 10 s___libc_p3;
  IL (load_word 4 10 10) s___libc_p3 4; IW 0x00050863; IA 10 s___malloc_lock;
  IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___lock; IW 0x000a059b; IW 0x00359513; IW 0x00a48533;
  IW 0x05853903; IW 0x08091e63; IW 0x00600613; IW 0x08c58a63; IW 0xffca059b; IW 0x01b00613; IW 0x08b66463;
  IW 0x001a7593; IW 0x00059663; IW 0x1d853503; IW 0x02050463; IW 0x00000913; IW 0x07c0006f; IA 10 s___malloc_lock;
  IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___unlock; IW 0x000a0513; IW 0x00098593; IJ 1 s___munmap;
  IW 0xdd5ff06f; IW 0x001a6513; IW 0x0005059b; IW 0x00359593; IW 0x00b485b3; IW 0x0585b603; IW 0x1d85b583;
  IW 0x00060a63; IW 0x01862683; IW 0x00069863; IW 0x01c62603; IW 0x00061463; IW 0x00358593; IW 0x00d00613;
  IW 0x00c5e463; IW 0x000a0513; IW 0x0005059b; IW 0x00359593; IW 0x00b485b3; IW 0x0585b903; IW 0x00050a13;
  IW 0x00090663; IW 0x01892503; IW 0x0080006f; IW 0x00000513; IW 0x40a005bb; IW 0x00b575b3; IW 0x02058863;
  IW 0x40a0063b; IW 0x077cb6b7; IW 0x00c57633; IW 0x53168693; IW 0x02d60633; IW 0x01b6561b; IW 0x00c98633;
  IW 0x00064983; IW 0x40b5053b; IW 0x00a92c23; IW 0x0280006f; IW 0x000a091b; IW 0x00090513; IW 0x00040593;
  IJ 1 s_alloc_slot; IW 0x04054863; IW 0x00050993; IW 0x00391913; IW 0x01248933; IW 0x05893903; IW 0x0144aa03;
  IW 0x00048513; IJ 1 s___unlock; IW 0x00090513; IW 0x00098593; IW 0x00040613; IW 0x000a0693; IW 0x02813083;
  IW 0x02013403; IW 0x01813483; IW 0x01013903; IW 0x00813983; IW 0x00013a03; IW 0x03010113; IJ 0 s_enframe;
  IA 10 s___malloc_lock; IL (addi_word 10 10) s___malloc_lock 4; IJ 1 s___unlock; IW 0xccdff06f].
End P9cCode.

Module P9bCode.
(** The instructions of __malloc_alloc_meta, which P9b.v walks, once for every build: the words that do not depend on
   addresses, and the instructions that hold the offset of another function or of data, with the address of that
   function or data as a parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt.
Import ListNotations.
Open Scope Z_scope.

Definition p9_alloc_meta_items (g___stack_chk_guard s___malloc_lock s___libc s_memcpy s___mmap s___mprotect
  s____errno_location s___stack_chk_fail_local : Z) : list item :=
  [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
  IA 10 g___stack_chk_guard; IL (load_word 3 18 10) g___stack_chk_guard 4; IW 0x00093503; IA 11 s___malloc_lock;
  IW 0x00a13423; IL (addi_word 19 11) s___malloc_lock 8; IW 0x0109a503; IA 11 s___libc;
  IL (addi_word 8 11) s___libc 4; IW 0x06051263;
  IW 0x00000493; IW 0x41c655b7; IW 0x00010613; IW 0x00843503; IW 0xe6d5859b; IW 0x02b605b3; IW 0x00b13023;
  IW 0x01900a13; IW 0x0200006f; IW 0x00863583; IW 0x00858593; IW 0x00010513; IW 0x00800613; IJ 1 s_memcpy;
  IW 0x00843503; IW 0x01048493; IW 0x00950633; IW 0x00063583; IW 0xfd458ee3; IW 0xfe0598e3; IW 0x00013503;
  IW 0x00100593; IW 0x00a9b423; IW 0x00b9a823; IW 0x03043403; IW 0x00001537; IW 0x00856463; IW 0x00001437;
  IW 0x0189b503; IW 0x02050a63; IW 0x00853583; IW 0x04a58063; IW 0x00053603; IW 0x00b63423; IW 0x00053583;
  IW 0x00853603; IW 0x00b63023; IW 0x0189b583; IW 0x18a59c63; IW 0x00853583; IW 0x00b9bc23; IW 0x18c0006f;
  IW 0x0289b583; IW 0x00058c63; IW 0x0209b503; IW 0xfff58593; IW 0x16c0006f; IW 0x0009bc23; IW 0x1700006f;
  IW 0x0309b503; IW 0x0a051063; IW 0x3a09b483; IW 0xfff00593; IW 0x08b48a63; IW 0x00048e63; IW 0x008484b3;
  IW 0x0d600893; IW 0x00048513; IW 0x00000073; IW 0x04950e63; IW 0x06c0006f; IW 0x00000513; IW 0x0d600893;
  IW 0xfff40593; IW 0x00000073; IW 0x40a00633; IW 0x00c5f5b3; IW 0x00141493; IW 0x00a58533; IW 0x3aa9b023;
  IW 0x009504b3; IW 0x0d600893; IW 0x00048513; IW 0x00000073; IW 0x02951a63; IW 0x3a09b503; IW 0x03200693;
  IW 0xfff00713; IW 0x00040593; IW 0x00000613; IW 0x00000793; IJ 1 s___mmap; IW 0x3a99b023; IW 0x408484b3;
  IW 0x00c45413; IW 0x0289b823; IW 0x07c0006f; IW 0x0309b503; IW 0xfff00593; IW 0x3ab9b023; IW 0x00050663;
  IW 0x0509b483; IW 0x0580006f; IW 0x0389b503; IW 0x00200593; IW 0x00a594b3; IW 0x028485b3; IW 0x02200693;
  IW 0xfff00713; IW 0xfff00a13; IW 0x00000513; IW 0x00000613; IW 0x00000793; IJ 1 s___mmap; IW 0x0f450463;
  IW 0xfff48493; IW 0x0389b583; IW 0x00c45613; IW 0x02c48633; IW 0x008504b3; IW 0x00158593; IW 0x02c9b823;
  IW 0x02b9bc23; IW 0x0499b823; IW 0xfff40513; IW 0x00957533; IW 0x08050a63; IW 0x0309b583; IW 0x00001637;
  IW 0x0489b503; IW 0x00c48633; IW 0xfff58593; IW 0x02b9b823; IW 0x04c9b823; IW 0x00050663; IW 0x00953423;
  IW 0x0080006f; IW 0x0499b023; IW 0x0089b503; IW 0x0499b423; IW 0x00a4b023; IW 0x0489b503; IW 0x06500593;
  IW 0x00b52823; IW 0x0489b503; IW 0x01850513; IW 0x06400593; IW 0x02850613; IW 0x02c9b023; IW 0x02b9b423;
  IW 0x00053423; IW 0x00053023; IW 0x00093583; IW 0x00813603; IW 0x04c59863; IW 0x03813083; IW 0x03013403;
  IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x04010113; IW 0x00008067; IW 0x00300613;
  IW 0x00048513; IW 0x00040593; IJ 1 s___mprotect; IW 0xf60500e3; IJ 1 s____errno_location; IW 0x00052503;
  IW 0x02600593; IW 0xf4b508e3; IW 0x00000513; IW 0xfadff06f; IJ 1 s___stack_chk_fail_local].
End P9bCode.

Module MemchrPSharedCode.
(** The instructions of the functions that MemchrPShared.v walks, once for every build: the words that do not depend on
  addresses, and the
    instructions that hold the offset of another function or of data, with the address of that function or data as a
      parameter. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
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
End MemchrPSharedCode.
