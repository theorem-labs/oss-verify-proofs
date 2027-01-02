(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_entry.v
   (lines 80-82, 84-87: lxor_4k_124, lor_even_1);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_bigw.v
   (lines 101-106: le4_swrap_succ);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_enframe.v
   (lines 292-309: land_m4096) at theorem-labs/oss-verify-proofs@07c9dc0b0c67: each lemma word for word under a
   p9_ name, outside any Section, and one new lemma (p9_land_ones_bv), for the walk files zshared/P9.v, P9b.v and
   P9c.v. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is reworded. *)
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
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 comments reworded: they name modules of the builds' Link files in the place of
   files that are gone. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 13 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 5 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and Lib/ZBridge.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 18 section lemmas; its Require of a
   forwarding file that is deleted dropped (it imports asan_agrees_alloc_forced_only/Lib/SysStep.v itself, and
   asan_agrees_alloc_forced_only/Common/MM_syscalls.v through asan_agrees_alloc_forced_only/Malloc/F_am_H.v, which
   Require Exports it). *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P9h.v, SHA-256
   b1661830b94dff4bfd4e4d2cd9aa6d6fd1274e442ff97da404a5ee376eb87ec0 and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P10.v, SHA-256
   10eed817a74b40822036db7f67851427ac38c779d827069984f41303f2aa3a9b and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_E.v, SHA-256
   45008946dcc12c4c157bd513c9908efdd68ec727a85559588e9b1a08e0a49e26 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_am_A.v, SHA-256
   eb51bd6a6d02378d3ddd1e0f2497c0f660160c03c9c81ddca138972ef3a0f771 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Malloc/F_alloc_meta.v, SHA-256
   39059fb726e9c038b138778573a79e33bbf1200cd3b11a3d1f7171da54cfefe7; 5 files joined in one, each a module with its old
   name; the target's name and the library's path; items without data of zshared/P10.v; items without data of
   asan_agrees_alloc_forced_only/OrigPlain/RF_ntf_E.v; items without data of
   asan_agrees_alloc_forced_only/Malloc/F_am_A.v; items without data of
   asan_agrees_alloc_forced_only/Malloc/F_alloc_meta.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; items that other files
   hold now left out; loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P10_generalAnd4More.v, SHA-256
   63dcd0008f018ab7c0a8ffba8324f4957a11649f605fd166efc393e8dd289f51; with the module paths of this target. *)
(* 5 modules, each named after the file that it was; other files name them P10_generalAnd4More.<module>: P9h,
   P10_general, RF_ntf_E_general, F_am_A_general, F_alloc_meta_general. *)
From Stdlib Require ZArith.ZArith micromega.Lia Bool.Bool ZArith.ZArith NArith.NArith Lists.List micromega.Lia
  Bool.Bool.
From stdpp Require bitvector.definitions gmap.
From Ltac2 Require Ltac2.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More LiaTuning Cells ZifyLit RegsEquivAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require F_malloc_free
  MallocRep MallocKit_B3And4More MallocTree MallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.

Module P9h.
(* Small arithmetic lemmas that the malloc walks (P9.v, P9b.v and P9c.v) share;
   no step call. *)
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.bitvector.definitions.
Import MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem LiaTuning.
Import F_malloc_free
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc.MallocRep.
Import MallocAnd3More.Malloc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

Lemma p9_land_ones_bv : forall z, Z.land z 18446744073709551615 = bv_unsigned (Z_to_bv 64 z).
Proof.
  intros z. rewrite Z_to_bv_unsigned. unfold bv_wrap. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma p9_land_m4096 a : 0 <= a < 2^64 -> Z.land a 18446744073709547520 = a - a mod 4096.
Proof.
  intros Ha.
  replace (a - a mod 4096) with (Z.shiftl (Z.shiftr a 12) 12)
    by (rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia; change (2^12) with 4096; Z.div_mod_to_equations; lia).
  change 18446744073709547520 with (Z.ldiff (Z.ones 64) (Z.ones 12)).
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.ldiff_spec, !Z.testbit_ones by lia.
  destruct (Z.lt_ge_cases i 12).
  - rewrite Z.shiftl_spec_low by lia. replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
    replace (i <? 12) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb negb]. rewrite !andb_false_r. reflexivity.
  - rewrite Z.shiftl_spec_high, Z.shiftr_spec by lia. replace (i - 12 + 12) with i by lia.
    replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
    replace (i <? 12) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (Z.lt_ge_cases i 64).
    + replace (i <? 64) with true by (symmetry; apply Z.ltb_lt; lia). cbn. rewrite andb_true_r. reflexivity.
    + replace (Z.testbit a i) with false; [reflexivity|]. symmetry.
      destruct (Z.eq_dec a 0) as [->|]; [apply Z.bits_0|]. apply Z.bits_above_log2; [lia|].
      apply (Z.lt_le_trans _ 64); [apply Z.log2_lt_pow2; lia|lia].
Qed.

Lemma p9_lor_even_1 a : 0 <= a -> Z.even a = true -> Z.lor a 1 = a + 1.
Proof using . ltac2:(PinC.pin_clear []). intros Ha He.
  assert (D : Z.land a 1 = 0). { change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2^1) with 2. rewrite Zeven_mod in He. apply Z.eqb_eq in He. exact He. }
  rewrite <- Z.lxor_lor by exact D. rewrite <- Z.add_nocarry_lxor by exact D. reflexivity. Qed.

Lemma p9_le4_swrap_succ c0 : 0 <= c0 < 2^32 -> le4 (Z_to_bv 64 (bv_swrap 32 c0 + 1)) = le4 (wz (u32 (c0 + 1))).
Proof using . ltac2:(PinC.pin_clear [@m]).
  intros Hc. apply le4_congr. rewrite unsigned_lit_wrap. rewrite (wz_unsigned (u32 (c0 + 1))) by (unfold u32; Z.div_mod_to_equations; lia).
  unfold u32, bv_swrap, bv_wrap. change (bv_modulus 32) with (2^32). change (bv_half_modulus 32) with (2^31).
  Z.div_mod_to_equations. lia.
Qed.
End P9h.

Module P10_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from P10 (P10). *)

Module P10.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Cells ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning MallocRep
    MallocKit_B3And4More.MallocKit_B3
  MallocAnd3More.Malloc STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
(* p10_zb closes a goal with no variable and no evar by a boolean over its numerals (stdpp's bool_decide); p10_zl sends
   every other goal to lia. *)
Ltac p10_zb :=
  lazymatch goal with
  | |- ?G =>
      tryif (match G with context [?x] => is_var x end) then fail else
      tryif has_evar G then fail else
      let D := constr:(_ : Decision G) in refine (@bool_decide_eq_true_1 G D _); vm_compute; reflexivity
  end.
Ltac p10_zl := first [ p10_zb | lia ].
(* Module RF_ntf_F's helper lemma zeros32_cells, carried word for word (it names no section variable) *)
Lemma zeros32_cells : cells_bytes [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    = zeros 32.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma meta_word_pg mr : mw_ok mr -> meta_word mr - meta_word mr mod 4096 = 4096 * m_maplen mr.
Proof using . ltac2:(PinC.pin_clear []).
  intros (LI & FB & SCR & ML). unfold meta_word.
  replace (m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr + 4096 * m_maplen mr)
    with ((m_last_idx mr + 32 * m_freeable mr + 64 * m_sizeclass mr) + m_maplen mr * 4096) by lia.
  rewrite Z.mod_add, Z.mod_small by p10_zl. lia.
Qed.
End P10.
End P10_general.

Module RF_ntf_E_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from OrigPlain.RF_ntf_EAnd4More.RF_ntf_E
   (RF_ntf_E). *)

Module RF_ntf_E.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineSteps_MStateAndPropExec.MState ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning MemAnd3More.Mem F_malloc_free Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Import MallocKit_B3And4More.MallocKit_B3 MallocRep.
Lemma land_mod_pow2 a b n : 0 <= n -> (Z.land a b) mod 2^n = Z.land (a mod 2^n) (b mod 2^n).
Proof using .
  intros Hn. rewrite <- !Z.land_ones by lia.
  apply Z.bits_inj'. intros k Hk. rewrite !Z.land_spec.
  destruct (Z.testbit a k), (Z.testbit b k), (Z.testbit (Z.ones n) k); reflexivity.
Qed.
Lemma act_mask_le4 f y z : 0 <= f < 2^32 -> 1 <= y <= 2^32 -> z mod 2^32 = (y - 1) mod 2^32 ->
  le4 (Z_to_bv 64 (Z.land (sxv f) (bv_unsigned (Z_to_bv 64 z)))) = le4 (wz (Z.land f (y - 1))).
Proof using .
  intros Hf Hy Hz. apply le4_congr.
  pose proof (sxv_range f). rewrite (unsigned_lit_wrap z). pose proof (Z.mod_pos_bound z (2^64) ltac:(lia)).
  assert (R1 : 0 <= Z.land (sxv f) (z mod 2^64) < 2^64) by (apply land_range64; lia).
  assert (R2 : 0 <= Z.land f (y - 1) < 2^32).
  { split; [apply Z.land_nonneg; lia|]. pose proof (land_upper f (y - 1) ltac:(lia) ltac:(lia)). lia. }
  rewrite unsigned_lit, wz_unsigned by lia.
  rewrite land_mod_pow2, sxv_mod32, mod64_mod32, Hz by lia.
  rewrite !Z.mod_small by lia. reflexivity.
Qed.
End RF_ntf_E.
End RF_ntf_E_general.

Module F_am_A_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program (F_am_A). *)

Module F_am_A.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MallocAnd3More.Malloc MallocKit_B3And4More.MallocModel_B.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Definition am_took (st : mstate) (q : aptr) (cnt : Z) : mstate :=
  upd_meta q clr_links (upd_ctx (fun c => set_avail_meta (Some (aadd q META_SIZE)) (set_avail_meta_count cnt c)) st).
End F_am_A.
End F_am_A_general.

Module F_alloc_meta_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program (F_alloc_meta). *)

Module F_alloc_meta.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu RegsEquivAnd2More.Frame ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem MallocTree MallocKit_B STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Definition magree (C : Z -> Prop) (m m' : mem) : Prop := forall a, 0 <= a < 2^64 -> ~ C a -> m' (wa a) = m (wa a).
Lemma magree_trans (C1 C2 C3 : Z -> Prop) m1 m2 m3 :
  magree C1 m1 m2 -> magree C2 m2 m3 -> (forall a, C1 a -> C3 a) -> (forall a, C2 a -> C3 a) -> magree C3 m1 m3.
Proof using . ltac2:(PinC.pin_clear []). intros A B I1 I2 a Ha Hc. rewrite (B a Ha) by (intros X; apply Hc, I2, X).
  apply A; [exact Ha|]. intros X; apply Hc, I1, X. Qed.
Lemma magree_of_munch C W m m' : munch W m m' -> ivs_covered C W -> magree C m m'.
Proof using . ltac2:(PinC.pin_clear [@lo]).
  intros MU COV a Ha Hc. apply MU. rewrite wa_unsigned by lia.
  revert COV Hc. clear. induction W as [|[lo hi] W IH]; cbn; intros COV Hc; [exact I|].
  destruct COV as [C1 COV]. split; [| apply IH; assumption]. intros Hin. apply Hc. apply C1. exact Hin.
Qed.
End F_alloc_meta.
End F_alloc_meta_general.
