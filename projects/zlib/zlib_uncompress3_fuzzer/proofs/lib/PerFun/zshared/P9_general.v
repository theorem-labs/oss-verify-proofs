(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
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
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded: they name modules of the builds' Link files in the place of
   files that are gone. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 18 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9.v, SHA-256
   64144909b341509a79c2d093281f64c62711b59b73e565b80bde269b51fe7000; items without data of zshared/P9.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P9_general.v,
   SHA-256 8a10d18f6587d6e038ae77ab92434dcbbdbba8895dbf1d51dd5c4e6677a599bc; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from zshared.P9 (P9, P9_2). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals LiaTuning MemAnd3More ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require F_malloc_free
  MallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module P9.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineStepsAndNumberGoals.ZBridge F_malloc_free MallocRep Plain.RunDraw ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning MemAnd3More.Mem.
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
(* A goal with no evar and no variable is closed by a boolean computation over its numerals (Z.leb, Z.ltb, Z.eqb,
   Nat.leb, Nat.ltb), not by lia; any other goal goes to lia. *)
Ltac zg9_go :=
  lazymatch goal with
  | |- _ /\ _ => split; zg9_go
  | |- (_ <= _)%Z => apply (proj1 (Z.leb_le _ _)); reflexivity
  | |- (_ < _)%Z => apply (proj1 (Z.ltb_lt _ _)); reflexivity
  | |- ~ (@eq Z _ _) => apply (proj1 (Z.eqb_neq _ _)); reflexivity
  | |- @eq Z _ _ => apply (proj1 (Z.eqb_eq _ _)); reflexivity
  | |- (_ <= _)%nat => apply (proj1 (Nat.leb_le _ _)); reflexivity
  | |- (_ < _)%nat => apply (proj1 (Nat.ltb_lt _ _)); reflexivity
  end.
Ltac zg9 :=
  lazymatch goal with |- ?g =>
    tryif (assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end))
    then zg9_go else lia
  end.
Lemma p9_land_pow2_testbit a i : 0 <= a -> 0 <= i -> Z.land a (2 ^ i) = 0 <-> Z.testbit a i = false.
Proof.
  intros Ha Hi. split.
  - intros H. destruct (Z.testbit a i) eqn:E; [|reflexivity]. exfalso.
    assert (T : Z.testbit (Z.land a (2 ^ i)) i = true) by (rewrite Z.land_spec, E, Z.pow2_bits_true by lia; reflexivity).
    rewrite H, Z.bits_0 in T. discriminate.
  - intros H. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec n i) as [->|NE]; [rewrite H; reflexivity|].
    rewrite (Z.pow2_bits_false i n) by lia. apply andb_false_r.
Qed.
Lemma p9_sllw1_word i : 0 <= i < 32 -> Z_to_bv 64 (bv_swrap 32 (Z.shiftl 1 (i mod 32))) = wz (sxv (2 ^ i)).
Proof. intros Hi. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l. unfold wz, sxv.
  rewrite Z_to_bv_mod64. reflexivity. Qed.
Lemma p9_swrap32_add_2p64 d : -2^31 <= d < 2^31 -> bv_swrap 32 (18446744073709551616 + d) = d.
Proof.
  intros Hd. unfold bv_swrap, bv_wrap.
  change (bv_modulus 32) with 4294967296. change (bv_half_modulus 32) with 2147483648.
  replace (18446744073709551616 + d + 2147483648) with ((d + 2147483648) + 4294967296 * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.
Ltac sok_with segs off len addr := lazymatch goal with W : wr_at segs ?mc (?P - 3) _ |- _ =>
    let H := fresh "SO" in
    pose proof (wr_at_store_ok segs mc _ _ off len W ltac:(zg9) ltac:(lia)) as H;
    replace (P - 3 + off) with addr in H by lia; change (wa addr) with (Z_to_bv 64 addr) in H end.
End P9.

Module P9_2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Plain.RunDraw ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning.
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
Import P9.
Lemma p9_land2_half_parity cnt : 0 <= cnt -> Z.even (cnt / 2) = (Z.land cnt 2 =? 0).
Proof.
  intros H.
  assert (E : Z.land cnt 2 = (if Z.testbit cnt 1 then 2 else 0)).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec.
    destruct (Z.eq_dec n 1) as [->|NE].
    - change (Z.testbit 2 1) with true. rewrite andb_true_r. destruct (Z.testbit cnt 1); reflexivity.
    - replace (Z.testbit 2 n) with false by (symmetry; change 2 with (2^1); rewrite Z.pow2_bits_eqb by zg9; apply
      Z.eqb_neq; lia).
      rewrite andb_false_r. destruct (Z.testbit cnt 1); [| rewrite Z.bits_0; reflexivity]. symmetry. change 2 with
        (2^1). rewrite Z.pow2_bits_eqb by zg9. apply Z.eqb_neq. lia. }
  rewrite E. change 1 with (Z.succ 0) at 1. rewrite <- Z.div2_bits, Z.bit0_odd by zg9.
  rewrite <- Z.negb_odd. destruct (Z.odd (cnt / 2)); reflexivity.
Qed.
End P9_2.
