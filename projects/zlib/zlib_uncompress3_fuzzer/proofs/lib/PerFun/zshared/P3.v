(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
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
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P3.v, SHA-256
   aa8b0d1313988f8048eb9605e49a364ffede9b385045c1344ac29e7b14c633b0; the end of the image is a variable or a field, not
   a number; without its lists of instruction words, which have a file of their own; names of files that are joined now.
   *)
(* Modified by Theorem Labs, 2026-12: one repeated tactic left out; loads and names of other files brought up to date;
   tactics called by another name; one tactic under another name. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P3.v, SHA-256
   e6890144cba2ae57db72e5bb201e5f27eafba608f484e9723636bcb18edaa57a; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl_data.
Import AsanCtrl_data.AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import ATypes AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase AsanW.KitCore.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
Import AFreeModelAnd4More.KitCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_1_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general2.
Import C8_1_general.AKit KitCore_general.AKit AsanW.KitCore.AKit KitCore_general2.AKit2 AsanW.KitCore.AKit2
  AsanW.KitCore.AKitQ.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymAmo.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit zshared.KitCore.WalkLtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymZh SymPlainAnd3More SymRet.
Import SymZh SymPlainAnd3More.SymTab SymRet SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import
_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm_c.
Import SymPlainAnd3More.SymData.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C78_general3And7More P3_general
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require RetWord.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Ltac zify_pre_extra ::= atop_facts.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P3CodeAnd17More.
Export P3CodeAnd17More.P3Code.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Arguments
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
  : simpl never.
Import C78_general3And7More.P3_general2.P3.
Section ABLK. Context {ZT : imgTopT}. Context {rc : runConstT}.
Lemma ablk_lin : forall lo hi, ablk lo hi -> AIMG_HI <= lo /\ 0 <= lo /\ hi <= ATOP /\ hi + 8 <= 2^47.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros lo hi H. atop_facts. unfold ablk, AIMG_HI, KLS in *. lia. Qed.
End ABLK.



Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac iclr_of H := clear -H; unfold iclr, AIMG_LO, AIMG_HI in *; lia.
Import C78_general3And7More.C7_4_general3.F_afree_front.
Local Lemma iclr_int {ZT : imgTopT} : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= 65536 + k * 18446744073709551616 /\ img_top - 2147446784 * (1 - k) <=
    a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_int {ZT : imgTopT} {rc : runConstT} : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ img_top <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\
    hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Ltac band_int H :=
  let k := fresh "k" H in let A := fresh "KA" H in let B := fresh "KB" H in let C := fresh "KC" H in let D := fresh "KD" H in
  let G1 := fresh "G" in let G2 := fresh "G" in
  lazymatch type of H with
  | sclr ?a ?n =>
      assert (G1 : 0 <= a) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia); assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (sclr_int a n H G1 G2) as (k & A & B & C); clear G1 G2
  | iclr ?a ?n =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | 4096 <= ?a /\ (?a + ?n <= _ \/ _ <= ?a) =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | ablk ?lo ?hi => let E := fresh "KE" H in destruct (ablk_int lo hi H) as (k & A & B & E & C & D)
  end.

Section Put. Context {ZT : imgTopT}.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE : Z.
Variable
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_ : Z.
Variable s__ZN6__asan12PoisonShadowEmmh : Z.
Variable s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm : Z.
Variable s__ZN6__asanL8instanceE : Z.
Variable g__ZN6__asan28asan_flags_dont_use_directlyE : Z.
Variable s__ZN6__asan28asan_flags_dont_use_directlyE : Z.
Variable g__ZN14__interception11real_memsetE : Z.
Variable
s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  : Z.
Variable g__ZN11__sanitizer21common_flags_dont_useE : Z.
Variable s__ZN11__sanitizer21common_flags_dont_useE : Z.
Variable s___asan_shadow_memory_dynamic_address : Z.
Variable s__ZN6__asan10kMidMemBegE : Z.
Variable s__ZN6__asan10kMidMemEndE : Z.
Variable s__ZN6__asan11kHighMemEndE : Z.
Variable s__ZN14__interception11real_memsetE : Z.
Variable s__ZN14__interception11real_memcpyE : Z.
Variable s_memcpy : Z.
Variable s_memset : Z.
Variable s__ZN6__asanL17can_poison_memoryE : Z.
Hypothesis ZCA : code_at segs za (fill za
(_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
  (s__ZN6__asanL8instanceE + 0x20) g__ZN6__asan28asan_flags_dont_use_directlyE g__ZN14__interception11real_memsetE
  s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
  s__ZN6__asan12PoisonShadowEmmh s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm)).
Hypothesis ZOK : items_okb za 0
(_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
  (s__ZN6__asanL8instanceE + 0x20) g__ZN6__asan28asan_flags_dont_use_directlyE g__ZN14__interception11real_memsetE
  s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
  s__ZN6__asan12PoisonShadowEmmh s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm) =
  true.
Hypothesis ZRG_s__ZN6__asanL8instanceE : (img_lo <= s__ZN6__asanL8instanceE /\ s__ZN6__asanL8instanceE + 0x1000 <=
  img_hi)%Z.
Hypothesis ZRG_g__ZN6__asan28asan_flags_dont_use_directlyE : (img_lo <= g__ZN6__asan28asan_flags_dont_use_directlyE /\
  g__ZN6__asan28asan_flags_dont_use_directlyE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE : (img_lo <= s__ZN6__asan28asan_flags_dont_use_directlyE /\
  s__ZN6__asan28asan_flags_dont_use_directlyE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_g__ZN14__interception11real_memsetE : (img_lo <= g__ZN14__interception11real_memsetE /\
  g__ZN14__interception11real_memsetE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_g__ZN11__sanitizer21common_flags_dont_useE : (img_lo <= g__ZN11__sanitizer21common_flags_dont_useE /\
  g__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN11__sanitizer21common_flags_dont_useE : (img_lo <= s__ZN11__sanitizer21common_flags_dont_useE /\
  s__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address : (img_lo <= s___asan_shadow_memory_dynamic_address /\
  s___asan_shadow_memory_dynamic_address + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asan11kHighMemEndE : (img_lo <= s__ZN6__asan11kHighMemEndE /\ s__ZN6__asan11kHighMemEndE + 0x1000
  <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL17can_poison_memoryE : (img_lo <= s__ZN6__asanL17can_poison_memoryE /\
  s__ZN6__asanL17can_poison_memoryE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN14__interception11real_memcpyE : (img_lo <= s__ZN14__interception11real_memcpyE /\
  s__ZN14__interception11real_memcpyE + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0x10000 <= img_lo /\ img_lo + (img_hi - img_lo) <= img_top)%Z.
Local Ltac zentry := try lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 za) _ _ _ _) =>
  replace (Z_to_bv 64 za) with (Z_to_bv 64 (za + 0)) by (rewrite Z.add_0_r; reflexivity) end.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Local Ltac zstep ::= zentry; land_align; pcnorm; first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments
_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
  : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= zentry; pcnorm; first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK ].
Local Ltac amo_step ::= zstep.
Local Tactic Notation "callk" uconstr(SPEC) :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ eapply SPEC; [ idtac .. | exact (fun _ H => H) ] | post_call segs m ];
      try (lazymatch goal with |- rng _ _ _ => solve_rng end)
  end.
Local Ltac if_lit ::= C78_general3And7More.C78_general3.PopPShared.if_lit_of_PopPShared.
Local Ltac transport_after_call segs m m' MU WM ::= C78_general3And7More.P3_general2.P3.transport_after_call_of_P3 segs
  m m' MU WM.

Section CANSEC1. Context {rc : runConstT}.
Definition poison_cells_w (m : amem) : Prop :=
     rw_cells segs m g__ZN11__sanitizer21common_flags_dont_useE [C8 (Z_to_bv 64
       s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
       s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
       s___asan_shadow_memory_dynamic_address);
                               C8 (Z_to_bv 64 s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                 s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                 s__ZN6__asan11kHighMemEndE)]
  /\ rw_cells segs m g__ZN14__interception11real_memsetE [C8 (Z_to_bv 64 s__ZN14__interception11real_memsetE)]
  /\ rw_cells segs m s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 s_memcpy); C8
    (Z_to_bv 64 s_memset)]
  /\ rw_cells segs m s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells segs m s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8
    (Z_to_bv 64 0)]
  /\ rw_cells segs m s__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]
  /\ rw_cells segs m (s__ZN11__sanitizer21common_flags_dont_useE + 0x78) [C8 (Z_to_bv 64
    18446744073709551615)].

Definition ZHP_T : Prop := zhb (zhyp 0 (forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
  s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells_w m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat (shlen size)) (repeat (Z_to_bv 8 v) (Z.to_nat (shlen size)))])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs)))).
Hypothesis ZHP : ZHP_T.
Definition ZHE_T : Prop := zhb (zhyp 0 (forall (C lst cnt : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (hs : list word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 C -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells segs m C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> qb + n < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 ->
  rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 cnt)] ->
  0 <= cnt < Q_BATCH -> 0 <= bsz -> bsz + n < 2^63 -> 0 <= nx < 2^64 ->
  u64arr segs m (lst + 24) hs -> length hs = Z.to_nat cnt ->
  (exists bs, rw_cells segs m (lst + 24 + 8 * cnt) [CB (Z.to_nat (Q_BATCH_BYTES - 24 - 8 * cnt)) bs]) ->
  iclr C 32 -> C + 32 <= ATOP -> AIMG_HI <= lst -> lst + Q_BATCH_BYTES <= ATOP ->
  (C + 32 <= lst \/ lst + Q_BATCH_BYTES <= C) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG C 32 -> rng RNG lst Q_BATCH_BYTES ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (C + 24, C + 32); (lst + 8, lst + 24); (lst + 24 + 8 * cnt, lst +
      24 + 8 * cnt + 8)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 (qb + n))]
    /\ rw_cells segs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (bsz + n)); C8 (Z_to_bv 64 (cnt + 1))]
    /\ u64arr segs m' (lst + 24) (hs ++ [Z_to_bv 64 hm])
    /\ (exists bs, rw_cells segs m' (lst + 24 + 8 * (cnt + 1)) [CB (Z.to_nat (8192 - 24 - 8 * (cnt + 1))) bs]))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm) fc None m
          (seg_rom segs))) /\ zhyp 1 (forall (full : bool) (t lst b : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
          a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt24 spacebeg lo : Z) (maxc csz stj idxw : word) (chunks :
      list word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst
    < 2^64 ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells segs m ((t + 2128)) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] ->
  u32arr segs m ((t + 2128) + 16) chunks -> length chunks = 16%nat ->
  0 < cnt24 <= 16 -> nth_error chunks (Z.to_nat (cnt24 - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells segs m ((t + 2784)) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells segs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b +
    Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES ->
    (if full then rng RNG lst Q_BATCH_BYTES else True) ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (t + 80, t + 112); ((t + 2128), (t + 2128) + 4); ((t + 2784), (t +
      2784) + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64
      b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells segs m' ((t + 2128)) [C4 (Z_to_bv 64 (cnt24 - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells segs m' ((t + 2784)) [C8 stj'])
    /\ rw_cells segs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr segs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells segs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm) fc None m
          (seg_rom segs))) /\ zhyp 2 (forall (full : bool) (t lst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5
          a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (maxc csz : word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP /\ rng RNG lst Q_BATCH_BYTES
   else nb = 0) ->
  rw_cells segs m ((t + 2128)) [C4 (Z_to_bv 64 0); C4 maxc; C8 csz] ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 ->
  (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m' (j0 : list byte),
    ms' = MS (mkR (Z_to_bv 64
      (s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm + 0x154)) (Z_to_bv 64
      (bv_unsigned sp + -64)) gp tp t0 t1 t2
                  (Z_to_bv 64 ((t + 2128))) (Z_to_bv 64 (t + 208))
                  (Z_to_bv 64 (t + 208)) (Z_to_bv 64 ((t + 2128))) (Z_to_bv 64 s__ZN6__asanL8instanceE)
                    (Z_to_bv 64 K_BATCH_CLASS) a4 a5 a6 a7
                  (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) a2 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
               s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m)
               fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -64)
    /\ rw_cells segs m' (bv_unsigned sp + -64) [CB 8 j0; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm) fc
          None m (seg_rom segs))) /\ zhyp 3 (forall (full : bool) (t lst b : Z) RNG
    (ra0 sp gp tp t0 t1 t2 vra v0 v1 v2 v3 v4 v5 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt spacebeg lo : Z) (maxc csz stj idxw : word) (chunks :
      list word) (j0 : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp -> bv_unsigned sp + 64 < 2^64 ->
  mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp) [CB 8 j0; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 vra] ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst
    < 2^64 ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells segs m ((t + 2128)) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr segs m ((t + 2128) + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells segs m ((t + 2784)) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells segs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b +
    Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG (bv_unsigned sp) 64 -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES -> (if
    full then rng RNG lst Q_BATCH_BYTES else True) ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR vra (Z_to_bv 64 (bv_unsigned sp + 64)) gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc vra) fc None m' (seg_rom segs)
    /\ munch [(t + 80, t + 112); ((t + 2128), (t + 2128) + 4); ((t + 2784), (t + 2784) + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + 64)
    /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64
      b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells segs m' ((t + 2128)) [C4 (Z_to_bv 64 (cnt - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells segs m' ((t + 2784)) [C8 stj'])
    /\ rw_cells segs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr segs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells segs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True))
    (MS (mkR ra0 sp gp tp t0 t1 t2 (Z_to_bv 64 ((t + 2128))) (Z_to_bv 64 (t + 208))
             (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) s4 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
          (s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm + 0x154)) fc None m
          (seg_rom segs)))).
Hypothesis ZHE : ZHE_T.
Definition ZHD_T : Prop := zhb (zhyp 0 (forall (gfull : bool) (t glst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
  a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst lst qb gnb gfst gqb gnx lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (s__ZN6__asanL8instanceE + 0x2d8) -> a1 = Z_to_bv 64 (t + 80) ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8
    0)] ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 gnb); C8 (Z_to_bv 64 gfst); C8 (Z_to_bv 64 glst); C8
    (Z_to_bv 64 gqb)] ->
  0 <= gnb < 2^62 -> 0 <= gqb -> gqb + qb <= Q_MAX -> 0 <= gfst < 2^64 -> 0 <= glst < 2^64 ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX)] ->
  (if gfull then 0 < gnb /\ rw_cells segs m glst [C8 (Z_to_bv 64 gnx)] /\ AIMG_HI <= glst /\ glst + Q_BATCH_BYTES <= ATOP
                 /\ (t + 4096 <= glst \/ glst + Q_BATCH_BYTES <= t)
   else gnb = 0) ->
  iclr t 4096 -> t + 4096 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> (if gfull then rng RNG glst
    Q_BATCH_BYTES else True) ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (t + 80, t + 112); ((s__ZN6__asanL8instanceE + 0x370),
      (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
      32); (glst, glst + 8)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m' (s__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1
      (Z_to_bv 8 0)]
    /\ rw_cells segs m' (s__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (gnb + nb)); C8 (Z_to_bv 64 (if gfull then
      gfst else fst)); C8 (Z_to_bv 64 lst);
                                   C8 (Z_to_bv 64 (gqb + qb))]
    /\ (if gfull then rw_cells segs m' glst [C8 (Z_to_bv 64 fst)] else True))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
        s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_)
          fc None m (seg_rom segs)))).
Hypothesis ZHD : ZHD_T.
Definition ZH_poison_shadow_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells_w m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat (shlen size)) (repeat (Z_to_bv 8 v) (Z.to_nat (shlen size)))])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs)) := ZHP.
Definition ZH_enqueue_append_spec : forall (C lst cnt : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
  s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (hs : list word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 C -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells segs m C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> qb + n < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 ->
  rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 cnt)] ->
  0 <= cnt < Q_BATCH -> 0 <= bsz -> bsz + n < 2^63 -> 0 <= nx < 2^64 ->
  u64arr segs m (lst + 24) hs -> length hs = Z.to_nat cnt ->
  (exists bs, rw_cells segs m (lst + 24 + 8 * cnt) [CB (Z.to_nat (Q_BATCH_BYTES - 24 - 8 * cnt)) bs]) ->
  iclr C 32 -> C + 32 <= ATOP -> AIMG_HI <= lst -> lst + Q_BATCH_BYTES <= ATOP ->
  (C + 32 <= lst \/ lst + Q_BATCH_BYTES <= C) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG C 32 -> rng RNG lst Q_BATCH_BYTES ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (C + 24, C + 32); (lst + 8, lst + 24); (lst + 24 + 8 * cnt, lst +
      24 + 8 * cnt + 8)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 (qb + n))]
    /\ rw_cells segs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (bsz + n)); C8 (Z_to_bv 64 (cnt + 1))]
    /\ u64arr segs m' (lst + 24) (hs ++ [Z_to_bv 64 hm])
    /\ (exists bs, rw_cells segs m' (lst + 24 + 8 * (cnt + 1)) [CB (Z.to_nat (8192 - 24 - 8 * (cnt + 1))) bs]))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm) fc None m
          (seg_rom segs)) := proj1 ZHE.
Definition ZH_enqueue_new_spec : forall (full : bool) (t lst b : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
  a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt24 spacebeg lo : Z) (maxc csz stj idxw : word) (chunks :
      list word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst
    < 2^64 ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells segs m ((t + 2128)) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] ->
  u32arr segs m ((t + 2128) + 16) chunks -> length chunks = 16%nat ->
  0 < cnt24 <= 16 -> nth_error chunks (Z.to_nat (cnt24 - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells segs m ((t + 2784)) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells segs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b +
    Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES ->
    (if full then rng RNG lst Q_BATCH_BYTES else True) ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (t + 80, t + 112); ((t + 2128), (t + 2128) + 4); ((t + 2784), (t +
      2784) + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64
      b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells segs m' ((t + 2128)) [C4 (Z_to_bv 64 (cnt24 - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells segs m' ((t + 2784)) [C8 stj'])
    /\ rw_cells segs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr segs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells segs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm) fc None m
          (seg_rom segs)) := proj1 (proj2 ZHE).
Definition ZH_enqueue_to_refill_spec : forall (full : bool) (t lst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5
  a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (maxc csz : word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP /\ rng RNG lst Q_BATCH_BYTES
   else nb = 0) ->
  rw_cells segs m ((t + 2128)) [C4 (Z_to_bv 64 0); C4 maxc; C8 csz] ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 ->
  (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m' (j0 : list byte),
    ms' = MS (mkR (Z_to_bv 64
      (s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm + 0x154)) (Z_to_bv 64
      (bv_unsigned sp + -64)) gp tp t0 t1 t2
                  (Z_to_bv 64 ((t + 2128))) (Z_to_bv 64 (t + 208))
                  (Z_to_bv 64 (t + 208)) (Z_to_bv 64 ((t + 2128))) (Z_to_bv 64 s__ZN6__asanL8instanceE)
                    (Z_to_bv 64 K_BATCH_CLASS) a4 a5 a6 a7
                  (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) a2 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
               s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m)
               fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -64)
    /\ rw_cells segs m' (bv_unsigned sp + -64) [CB 8 j0; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm) fc
          None m (seg_rom segs)) := proj1 (proj2 (proj2 ZHE)).
Definition ZH_enqueue_from_refill_spec : forall (full : bool) (t lst b : Z) RNG
    (ra0 sp gp tp t0 t1 t2 vra v0 v1 v2 v3 v4 v5 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt spacebeg lo : Z) (maxc csz stj idxw : word) (chunks :
      list word) (j0 : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp -> bv_unsigned sp + 64 < 2^64 ->
  mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp) [CB 8 j0; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 vra] ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst
    < 2^64 ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells segs m ((t + 2128)) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr segs m ((t + 2128) + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells segs m ((t + 2784)) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells segs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b +
    Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG (bv_unsigned sp) 64 -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES -> (if
    full then rng RNG lst Q_BATCH_BYTES else True) ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR vra (Z_to_bv 64 (bv_unsigned sp + 64)) gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc vra) fc None m' (seg_rom segs)
    /\ munch [(t + 80, t + 112); ((t + 2128), (t + 2128) + 4); ((t + 2784), (t + 2784) + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + 64)
    /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64
      b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells segs m' ((t + 2128)) [C4 (Z_to_bv 64 (cnt - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells segs m' ((t + 2784)) [C8 stj'])
    /\ rw_cells segs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr segs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells segs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True))
    (MS (mkR ra0 sp gp tp t0 t1 t2 (Z_to_bv 64 ((t + 2128))) (Z_to_bv 64 (t + 208))
             (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) s4 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
          (s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm + 0x154)) fc None m
          (seg_rom segs)) := proj2 (proj2 (proj2 ZHE)).
Definition ZH_drain_norecycle_spec : forall (gfull : bool) (t glst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5
  a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst lst qb gnb gfst gqb gnx lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (s__ZN6__asanL8instanceE + 0x2d8) -> a1 = Z_to_bv 64 (t + 80) ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8
    0)] ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 gnb); C8 (Z_to_bv 64 gfst); C8 (Z_to_bv 64 glst); C8
    (Z_to_bv 64 gqb)] ->
  0 <= gnb < 2^62 -> 0 <= gqb -> gqb + qb <= Q_MAX -> 0 <= gfst < 2^64 -> 0 <= glst < 2^64 ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX)] ->
  (if gfull then 0 < gnb /\ rw_cells segs m glst [C8 (Z_to_bv 64 gnx)] /\ AIMG_HI <= glst /\ glst + Q_BATCH_BYTES <= ATOP
                 /\ (t + 4096 <= glst \/ glst + Q_BATCH_BYTES <= t)
   else gnb = 0) ->
  iclr t 4096 -> t + 4096 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> (if gfull then rng RNG glst
    Q_BATCH_BYTES else True) ->
  evtF segs RNG (fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (t + 80, t + 112); ((s__ZN6__asanL8instanceE + 0x370),
      (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
      32); (glst, glst + 8)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (t + 80) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m' (s__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1
      (Z_to_bv 8 0)]
    /\ rw_cells segs m' (s__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (gnb + nb)); C8 (Z_to_bv 64 (if gfull then
      gfst else fst)); C8 (Z_to_bv 64 lst);
                                   C8 (Z_to_bv 64 (gqb + qb))]
    /\ (if gfull then rw_cells segs m' glst [C8 (Z_to_bv 64 fst)] else True))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
        s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_)
          fc None m (seg_rom segs)) := ZHD.

Lemma putA_w : forall (t hm n : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
  s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo stb b1 ctx : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 80 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (s__ZN6__asanL8instanceE + 0x2d8) -> a1 = Z_to_bv 64 (t + 80) -> a4 = Z_to_bv 64 hm -> a5 = Z_to_bv 64
    n ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64
    Q_CACHE)] ->
  rw_cells segs m g__ZN6__asan28asan_flags_dont_use_directlyE [C8 (Z_to_bv 64
    s__ZN6__asan28asan_flags_dont_use_directlyE)] ->
  rw_cells segs m (s__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c) [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4
    (Z_to_bv 64 0xbe)] ->
  rw_cells segs m hm [C1 (Z_to_bv 8 stb); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 ctx)]
    ->
  0 <= n <= Q_MAX -> AIMG_HI <= hm -> hm + 16 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG hm 16 ->
  forall KQ : machine_state -> Prop, (forall ms' : machine_state, (exists (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
    ms' = MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
                  (Z_to_bv 64 (s__ZN6__asanL8instanceE + 0x2d8)) (Z_to_bv 64 (t + 80))
                  (Z_to_bv 64 (hm + 16)) (Z_to_bv 64 (rup n 8)) (Z_to_bv 64 253) (Z_to_bv 64 0) a4 a5 a6 a7
                  (Z_to_bv 64 n) a3 a2 (Z_to_bv 64 hm) (Z_to_bv 64 0x100000) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (za + 0x188)) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -80)
    /\ rw_cells segs m' (bv_unsigned sp + -80) [C8 a2; C8 a3; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
      -> KQ ms') ->
  evtF segs RNG KQ
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
  s__ZN6__asan12PoisonShadowEmmh s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
  s__ZN6__asanL8instanceE g__ZN6__asan28asan_flags_dont_use_directlyE s__ZN6__asan28asan_flags_dont_use_directlyE
  g__ZN14__interception11real_memsetE ZCA ZOK ZRG_s__ZN6__asanL8instanceE
  ZRG_g__ZN6__asan28asan_flags_dont_use_directlyE ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
  ZRG_g__ZN14__interception11real_memsetE ZIMG rc. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za;
  @s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE;
  @s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm;
  @s__ZN6__asanL8instanceE; @g__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @g__ZN14__interception11real_memsetE; @ZCA; @ZOK; @ZRG_s__ZN6__asanL8instanceE;
  @ZRG_g__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
  @ZRG_g__ZN14__interception11real_memsetE; @ZIMG; @rc]). 
  intros until ctx. intros ST CEIL LO MI -> -> -> -> QK GF FL HD N H0 H1 RIMG RSTK RH. intros KQ HKQ. revert HKQ.
    lazymatch goal with |- ?T -> _ => set (KB := T) end. intro HKQ.
  unfold AIMG_HI, Q_MAX, Q_MIN, Q_CACHE in *.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  carve_frame 80%nat ST.
  do 9 step.
  step. step. step.
  step. step. step. if_lit.
  step. step. if_cases K0; zify_cond K0; [|exfalso; lia].
  step. step. step.
  step. step. lstep. step. if_lit.
  lstep. lstep. zstep. zstep. zstep.
  rewrite Z.lor_0_l.
  zstep. zstep.
  change 18446744073709551608 with (2^64 - 2^3). rewrite land_align_down by lia.
  setreg 11%Z (Z_to_bv 64 (rup n 8)) ltac:(f_equal; unfold rup; Z.div_mod_to_equations; lia).
  step. step.
  apply evtF_done; apply HKQ. finish.
Qed.



Definition ek_pre_w (ek : enq_kind) (RNG : footprint) (t nb lst n hm : Z) (m : amem) : Prop :=
  match ek with
  | EkAppend nx bsz cnt hs cnt24 maxc csz stj =>
         0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 cnt)]
      /\ 0 <= cnt < 1021 /\ 0 <= bsz /\ bsz + n < 2^63 /\ 0 <= nx < 2^64
      /\ u64arr segs m (lst + 24) hs /\ length hs = Z.to_nat cnt
      /\ (exists bs, rw_cells segs m (lst + 24 + 8 * cnt) [CB (Z.to_nat (8192 - 24 - 8 * cnt)) bs])
      /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP /\ (t + 4096 <= lst \/ lst + 8192 <= t) /\ (hm + 16 <= lst \/ lst + 8192 <= hm)
      /\ rw_cells segs m (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] /\ rw_cells segs m (t + 2784) [C8 stj]
      /\ rng RNG lst 8192
  | EkNew full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs =>
         (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)]
                    /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP
                    /\ u64arr segs m (lst + 24) hs /\ length hs = 1021%nat
                    /\ rng RNG lst 8192
          else nb = 0 /\ lst = 0)
      /\ rw_cells segs m (s__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 spacebeg)]
      /\ rw_cells segs m (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz]
      /\ u32arr segs m (t + 2128 + 16) chunks /\ length chunks = 16%nat
      /\ 0 < cnt24 <= 16 /\ nth_error chunks (Z.to_nat (cnt24 - 1)) = Some idxw /\ bv_unsigned idxw < 2^32
      /\ rw_cells segs m (t + 2784) [C8 stj]
      /\ b = spacebeg + 24 * 2^32 + 16 * bv_unsigned idxw
      /\ (exists bs, rw_cells segs m b [CB (Z.to_nat 8192) bs])
      /\ 0 < spacebeg /\ 0x10007fff8000 <= b /\ b + 8192 <= ATOP
      /\ (t + 4096 <= b \/ b + 8192 <= t) /\ (t + 4096 <= lst \/ lst + 8192 <= t \/ lst = 0) /\ (b + 8192 <= lst \/ lst + 8192 <= b)
      /\ (hm + 16 <= b \/ b + 8192 <= hm) /\ (hm + 16 <= lst \/ lst + 8192 <= hm)
      /\ rng RNG b 8192
  end.

Definition dk_pre_w (ek : enq_kind) (g : gqd) (RNG : footprint) (t lst hm qb' : Z) (m : amem) : Prop :=
     rw_cells segs m (s__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1
       (Z_to_bv 8 0)]
  /\ rw_cells segs m (s__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8 (Z_to_bv
    64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))]
  /\ 0 <= g_nb g < 2^62 /\ 0 <= g_qb g /\ 0 <= g_fst g < 2^64 /\ 0 <= g_lst g < 2^64
  /\ if g_drain g then
          Q_CACHE < qb' /\ g_qb g + qb' <= Q_MAX
       /\ (if g_full g then 0 < g_nb g /\ rw_cells segs m (g_lst g) [C8 (Z_to_bv 64 (g_nx g))] /\ 0x10007fff8000 <=
         g_lst g /\ g_lst g + 8192 <= ATOP
                          /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ (hm + 16 <= g_lst g \/ g_lst g + 8 <= hm)
                          /\ (lst + 8192 <= g_lst g \/ g_lst g + 8192 <= lst) /\
                            (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
                            ek lst + 8192 <= g_lst g
                            \/ g_lst g + 8192 <=
                              _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
                              ek lst)
                          /\ rng RNG (g_lst g) 8192
           else g_nb g = 0 /\ g_lst g = 0)
     else qb' <= Q_CACHE.

Definition dk_post_w (g : gqd) (nb' fst' lst' qb' : Z) (m' : amem) : Prop :=
     rw_cells segs m' (s__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1
       (Z_to_bv 8 0)]
  /\ if g_drain g then
          rw_cells segs m' (s__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (g_nb g + nb')); C8 (Z_to_bv 64 (if g_full
            g then g_fst g else fst'));
                                C8 (Z_to_bv 64 lst'); C8 (Z_to_bv 64 (g_qb g + qb'))]
       /\ (if g_full g then rw_cells segs m' (g_lst g) [C8 (Z_to_bv 64 fst')] else True)
     else rw_cells segs m' (s__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8
       (Z_to_bv 64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))].
Lemma put_tail_w : forall (ek : enq_kind) (g : gqd) (t hm lst : Z) RNG
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n nb fst0 qb b1 actx lo : Z) (sjunk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (s__ZN6__asanL8instanceE + 0x2d8) -> a1 = Z_to_bv 64 (t + 80) -> a2 = Z_to_bv 64 (t + 208) -> a4 =
    Z_to_bv 64 hm -> a5 = Z_to_bv 64 n ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64
    Q_CACHE)] ->
  rw_cells segs m g__ZN6__asan28asan_flags_dont_use_directlyE [C8 (Z_to_bv 64
    s__ZN6__asan28asan_flags_dont_use_directlyE)] ->
  rw_cells segs m (s__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c) [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4
    (Z_to_bv 64 0xbe)] ->
  poison_cells_w m ->
  rw_cells segs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
    ->
  1 <= n <= Q_MAX -> 0 <= b1 < 256 -> hm mod 16 = 0 -> ablk hm (hm + 16 + rup n 8) -> hm + 16 + rup n 8 <= ATOP -> hm + 16 <= ATOP ->
  rw_cells segs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) sjunk] ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst0); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + 8192 < 2^62 -> 0 <= fst0 < 2^64 -> 0 <= lst < 2^64 ->
  sclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> (hm + 16 <= t \/ t + 4096 <= hm) ->
  ek_pre_w ek RNG t nb lst n hm m ->
  dk_pre_w ek g RNG t lst hm (qb +
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
    ek n) m ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG hm 16 -> rng RNG
    (shad (hm + 16)) (shlen (rup n 8)) ->
  iclr t 4096 ->
  forall KQ : machine_state -> Prop, (forall ms' : machine_state, (exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    : word) m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
              (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
              (lst, lst +
                _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
                lst); (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
                ek lst,
                _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
                ek lst + 8192);
              ((s__ZN6__asanL8instanceE + 0x370), (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE +
                0x378), (s__ZN6__asanL8instanceE + 0x378) + 32);
                  (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
                  g lst, _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
                  g lst + 8)]%Z
                m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup
      n 8))))]
    /\ rw_cells segs m' hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64
      actx)]
    /\ rw_cells segs m' (t + 80)
      (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post
      g (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
      ek nb) (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
      ek fst0)
      (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
        ek lst) (qb +
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        ek n))
    /\ (put_tail.ek_post segs) ek t lst hm n m'
    /\ dk_post_w g
      (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
      ek nb) (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
      ek fst0)
      (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
      ek lst) (qb +
      _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
      ek
      n) m') -> KQ ms') ->
  evtF segs RNG KQ
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 za) fc None m (seg_rom segs)).

Proof using segs img_lo img_hi za s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
  s__ZN6__asan12PoisonShadowEmmh s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
  s__ZN6__asanL8instanceE g__ZN6__asan28asan_flags_dont_use_directlyE s__ZN6__asan28asan_flags_dont_use_directlyE
  g__ZN14__interception11real_memsetE
s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  g__ZN11__sanitizer21common_flags_dont_useE s__ZN11__sanitizer21common_flags_dont_useE
  s___asan_shadow_memory_dynamic_address s__ZN6__asan10kMidMemBegE s__ZN6__asan10kMidMemEndE s__ZN6__asan11kHighMemEndE
  s__ZN14__interception11real_memsetE s__ZN14__interception11real_memcpyE s_memcpy s_memset
  s__ZN6__asanL17can_poison_memoryE ZCA ZOK ZRG_s__ZN6__asanL8instanceE ZRG_g__ZN6__asan28asan_flags_dont_use_directlyE
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_g__ZN14__interception11real_memsetE ZIMG
  ZRG_g__ZN11__sanitizer21common_flags_dont_useE ZRG_s__ZN11__sanitizer21common_flags_dont_useE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN6__asanL17can_poison_memoryE
  ZRG_s__ZN14__interception11real_memcpyE ZHP ZHE ZHD rc. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za;
  @s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE;
  @s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm;
  @s__ZN6__asanL8instanceE; @g__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @g__ZN14__interception11real_memsetE;
@s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @g__ZN11__sanitizer21common_flags_dont_useE; @s__ZN11__sanitizer21common_flags_dont_useE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan10kMidMemBegE; @s__ZN6__asan10kMidMemEndE;
  @s__ZN6__asan11kHighMemEndE; @s__ZN14__interception11real_memsetE; @s__ZN14__interception11real_memcpyE; @s_memcpy;
  @s_memset; @s__ZN6__asanL17can_poison_memoryE; @ZCA; @ZOK; @ZRG_s__ZN6__asanL8instanceE;
  @ZRG_g__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
  @ZRG_g__ZN14__interception11real_memsetE; @ZIMG; @ZRG_g__ZN11__sanitizer21common_flags_dont_useE;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_s___asan_shadow_memory_dynamic_address;
  @ZRG_s__ZN6__asan11kHighMemEndE; @ZRG_s__ZN6__asanL17can_poison_memoryE; @ZRG_s__ZN14__interception11real_memcpyE;
  @ZHP; @ZHE; @ZHD; @rc]). 
  intros until sjunk. intros ST CEIL LO MI -> -> -> -> -> QK GF FLG PC HD N B1 AL HLO HHI HCE SH QC NB QB QBN FST LST T0
    T1 TAL DHT EK DK RIMG RSTK RT RH RSH TI. intros KQ HKQ. revert HKQ. lazymatch goal with |- ?T -> _ => set (KB := T)
    end. intro HKQ.
  band_int TI. pose proof (ablk_lin _ _ HLO) as (HL1 & HL2 & HL3 & HL4). unfold AIMG_HI in HL1. band_int HLO. band_lin. band_int T0.
  assert (SHB : 2147459072 <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= 0x10007fff8000).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold Q_MAX in N. Z.div_mod_to_equations. lia. }
  assert (RUP : n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0) by (unfold rup; Z.div_mod_to_equations; lia).
  assert (SHL : 0 < shlen (rup n 8) < 0x10000000) by (unfold shlen; rewrite Z.shiftr_div_pow2 by lia; unfold Q_MAX in N; Z.div_mod_to_equations; lia).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
              (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
              (lst, lst +
                _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
                lst); (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
                ek lst,
                _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
                ek lst + 8192);
              ((s__ZN6__asanL8instanceE + 0x370), (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE +
                0x378), (s__ZN6__asanL8instanceE + 0x378) + 32);
                  (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
                  g lst, _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
                  g lst + 8)]%Z
                m) as MU.
  pose proof (wmono_refl segs m) as WM.
  destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  pose proof QK as QK0. rw_split QK0 1%nat QMX QK2. clear QK2.
  box DHT.
  (* The walk up to the enqueue call is the same in every case, and the call depends on ek only: the split on ek comes
     just before the call and the split on g just after it. MU1 and WM1 carry the cells of the cases to the call. *)
  destruct DK as (MX & GC & GNB & GQB & GFST & GLST & DK').
  snapshot [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8))]%Z MU1 WM1.
  box ST.
  callk (putA_w t hm n); try unboxed ST; try eassumption; try reflexivity; try (unfold Q_MAX, AIMG_HI in *; lia).
  try clear ST.
  rename POST into FRP.
  match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end. try rename MI0
    into MI.
  box SH.
  box ST.
  step. call_sp (ZH_poison_shadow_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (hm +
    16) (rup n 8) 253 lo sjunk);
    [unboxed ST| exact CEIL| lia| exact MI| repeat (split; [assumption|]);
      assumption| reflexivity| reflexivity| reflexivity
    | Z.div_mod_to_equations; lia| lia| lia| first [assumption | (eapply ablk_sub; [exact HLO| clear; lia| clear; lia])
      | unfold ablk; right; lia | unfold ablk; left; lia]| lia| lia| lia| unboxed SH|].
  try clear ST.
  clear SH.
  try rename MI0 into MI. clear P1 P2 P3 P4 P5 P6 P7.
  match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
  match goal with H : rw_cells segs ?mm (shad (hm + 16)) _ |- _ => rename H into SH' end.
  do 5 step.
  step.
  destruct ek as [nx bsz cnt hs cnt24' maxc' csz' stj' | full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs0];
  [ destruct EK as (NB1 & LB & CNT & BSZ & BSZN & NX & LA & LEN & [junkt LJ] & L0 & L1 & DTL & DHL & CR' & STS' & RL); box DTL; box DHL
  | destruct EK as (FULL & SB & CR & CH & LCH & CNT & NTH & IXS & STS & HB & [junkb BJ] & SBP & B0 & BL1 & DTB & DTL & DBL & DHB & DHL & RB);
    box DTB; box DTL; box DBL; box DHB; box DHL;
    destruct full; [destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1 & LA0 & LEN0 & RL) | destruct FULL as [NB0 LST0]] ].
  all: unfold
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
    in *; cbn [ek_pre_w dk_pre_w
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
      _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst]
      in *; unfold AIMG_HI in *.
  all: first [assert (QZE :
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
    lst = 8192) by (apply qsz_pos; generalize L0; clear; intros; lia) | assert (QZE
    : _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
      lst = 8) by (apply qsz_eq0; exact LST0)]; rewrite QZE in *.
  -
    xport LB MU1 WM1 ltac:(lia). xport LA MU1 WM1 ltac:(lia). xport LJ MU1 WM1 ltac:(lia). xport CR' MU1 WM1 ltac:(lia).
    xport STS' MU1 WM1 ltac:(lia).
    box MU1. box WM1.
    box HD. box SH'. box CR'. box STS'.
    snapshot [(bv_unsigned sp + -80 - 64, bv_unsigned sp + -80); (t + 80 + 24, t + 80 + 32); (lst + 8, lst + 24); (lst + 24 + 8 * cnt, lst + 24 + 8 * cnt + 8)]%Z MUe WMe.
    box LJ. box LB. box QC. box LA.
    box ST.
    call_sp (ZH_enqueue_append_spec (t + 80) lst cnt RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F
      fc _ nb fst0 qb hm n nx bsz lo hs);
      [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| reflexivity| unboxed QC| lia| lia| unfold Q_MAX in *; lia| lia| lia| lia
      | unboxed LB| exact CNT| lia| unfold Q_MAX in *; lia| lia| unboxed LA| exact LEN| exists junkt; unboxed LJ
      | iclr_of TI| atop_facts; lia| unfold AIMG_HI; lia| unfold Q_BATCH_BYTES; lia| ub DTL; unfold Q_BATCH_BYTES; lia|].
    try clear ST.
    clear LJ LB QC LA.
    try rename MI0 into MI.
    match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUe WMe ltac:(ub DHT; ub DHL; lia_keep2). carry SH' MUe WMe ltac:(lia).
    carry CR' MUe WMe ltac:(ub DTL; lia_keep1). carry STS' MUe WMe ltac:(ub DTL; lia_keep1).
    destruct (g_drain g) eqn:EGD;
      [ destruct DK' as (QB1 & GQ & GFULL); destruct (g_full g) eqn:EGF;
        [ destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9);
          unbox MU1; unbox WM1; xport GLB MU1 WM1 ltac:(lia);
            xport GLB MUe WMe ltac:(pose proof G5; pose proof G7; lia_keep2);
          box G5; box G6; box G7; box G8
        | destruct GFULL as [GNB0 GLST0] ]
      | rename DK' into QB1 ];
      rewrite ?EGD in *; cbn [ek_pre_w dk_pre_w
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
      _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst]
        in *; unfold AIMG_HI in *; clear MUe WMe.
    +
      rename POST into LJ'. rename PC1 into LB'. rename PC2 into LA'. rename PC0 into QC'. destruct LJ' as [junkt' LJ'].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box LB'. box LA'. box LJ'. box CR'. box STS'.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GLB. box GC. box MX.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec true t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ nb fst0 lst (qb + n) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| split; [lia|]; split; [unboxed GLB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try lia; ub G5;
          lia_keep1| exact TI| atop_facts; lia|].
      try clear ST.
      clear QC' GLB GC MX.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT; ub G6; lia_keep2).
      carry LB' MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2).
      carry LA' MUd WMd ltac:(rewrite length_app, LEN; cbn [length]; ub DTL; first [ub G7 | pose proof GLST0];
        lia_keep2).
      carry LJ' MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2).
      carry CR' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename POST into LJ'. rename PC1 into LB'. rename PC2 into LA'. rename PC0 into QC'. destruct LJ' as [junkt' LJ'].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box LB'. box LA'. box LJ'. box CR'. box STS'.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GC. box MX.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec false t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ nb fst0 lst (qb + n) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| exact GNB0| exact TI| atop_facts; lia| exact I|].
      try clear ST.
      clear QC' GC MX.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT;  lia_keep1). carry LB' MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0];
        lia_keep2).
      carry LA' MUd WMd ltac:(rewrite length_app, LEN; cbn [length]; ub DTL;
        first [ub G7 | pose proof GLST0]; lia_keep2).
      carry LJ' MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0];
        lia_keep2).
      carry CR' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename POST into LJ'. rename PC1 into LB'. rename PC2 into LA'. rename PC0 into QC'. destruct LJ' as [junkt' LJ'].
      step.
      step. if_cases KD; zify_cond KD; [exfalso; unfold Q_CACHE in *; lia|].
      step.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
  -
    xport LB MU1 WM1 ltac:(lia). xport LA0 MU1 WM1 ltac:(lia). xport SB MU1 WM1 ltac:(lia). xport CR MU1 WM1 ltac:(lia).
    xport CH MU1 WM1 ltac:(lia). xport STS MU1 WM1 ltac:(lia). xport BJ MU1 WM1 ltac:(lia).
    box MU1. box WM1.
    box HD. box CH. box SH'. box LA0.
    snapshot [(bv_unsigned sp + -80 - 64, bv_unsigned sp + -80); (t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8); (lst, lst + 8); (b, b + 8192)]%Z MUe WMe.
    box BJ. box STS. box CR. box LB. box QC.
    box ST.
    call_sp (ZH_enqueue_new_spec true t lst b RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _
      nb fst0 qb hm n nx bsz cnt24 spacebeg lo maxc csz stj idxw chunks);
      [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| reflexivity| reflexivity| unboxed QC| lia| lia| unfold Q_BATCH_BYTES, Q_MAX in *; lia
      | lia| lia| lia| lia
      | split; [lia|]; split; [unboxed LB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try assumption; lia
      | exact SB| unboxed CR| ub CH; exact Y| exact LCH| exact CNT| exact NTH| exact IXS| unboxed STS| unfold K_BATCH_CLASS; lia| exists junkb; unboxed BJ
      | exact TI| atop_facts; lia| exact TAL| lia| unfold AIMG_HI; lia| unfold Q_BATCH_BYTES; lia
      | ub DTB; unfold Q_BATCH_BYTES; lia| ub DTL; unfold Q_BATCH_BYTES; lia| ub DBL; unfold Q_BATCH_BYTES; lia|].
    try clear ST.
    clear BJ STS CR LB QC.
    try rename MI0 into MI.
    match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUe WMe ltac:(ub DHT; ub DHL; ub DHB; lia_keep3).
    carry CH MUe WMe ltac:(rewrite LCH; ub DTL; ub DTB; lia_keep2). carry SH' MUe WMe ltac:(lia).
    carry LA0 MUe WMe ltac:(rewrite LEN0; ub DTL; ub DBL; lia_keep2).
    destruct (g_drain g) eqn:EGD;
      [ destruct DK' as (QB1 & GQ & GFULL); destruct (g_full g) eqn:EGF;
        [ destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9);
          unbox MU1; unbox WM1; xport GLB MU1 WM1 ltac:(lia);
            xport GLB MUe WMe ltac:(pose proof G5; pose proof G7; pose proof G8; lia_keep3);
          box G5; box G6; box G7; box G8
        | destruct GFULL as [GNB0 GLST0] ]
      | rename DK' into QB1 ];
      rewrite ?EGD in *; cbn [ek_pre_w dk_pre_w
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
      _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst]
        in *; unfold AIMG_HI in *; clear MUe WMe.
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box PC3. box PC4. box PC5. box POST. box PC1. box STS'. box LA0.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GLB. box GC. box MX. box CH.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec true t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ (nb + 1) fst0 b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| split; [lia|]; split; [unboxed GLB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try lia; ub G5;
          lia_keep1| exact TI| atop_facts; lia|].
      try clear ST.
      clear QC' GLB GC MX CH.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT; ub G6; lia_keep2).
      carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry POST MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2).
      carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry LA0 MUd WMd ltac:(rewrite LEN0; ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box PC3. box PC4. box PC5. box POST. box PC1. box STS'. box LA0.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GC. box MX.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec false t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ (nb + 1) fst0 b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| exact GNB0| exact TI| atop_facts; lia| exact I|].
      try clear ST.
      clear QC' GC MX.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT;  lia_keep1). carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0];
        lia_keep2).
      carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry POST MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2).
      carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry LA0 MUd WMd ltac:(rewrite LEN0; ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [exfalso; unfold Q_CACHE in *; lia|].
      step.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
  -
    xport SB MU1 WM1 ltac:(lia). xport CR MU1 WM1 ltac:(lia). xport CH MU1 WM1 ltac:(lia). xport STS MU1 WM1 ltac:(lia).
    xport BJ MU1 WM1 ltac:(lia).
    box MU1. box WM1.
    box HD. box CH. box SH'.
    snapshot [(bv_unsigned sp + -80 - 64, bv_unsigned sp + -80); (t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8); (lst, lst + 8); (b, b + 8192)]%Z MUe WMe.
    box BJ. box STS. box CR. box QC.
    box ST.
    call_sp (ZH_enqueue_new_spec false t lst b RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _
      nb fst0 qb hm n nx bsz cnt24 spacebeg lo maxc csz stj idxw chunks);
      [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| reflexivity| reflexivity| unboxed QC| lia| lia| unfold Q_BATCH_BYTES, Q_MAX in *; lia
      | lia| lia| lia| lia
      | exact NB0
      | exact SB| unboxed CR| ub CH; exact Y| exact LCH| exact CNT| exact NTH| exact IXS| unboxed STS| unfold K_BATCH_CLASS; lia| exists junkb; unboxed BJ
      | exact TI| atop_facts; lia| exact TAL| lia| unfold AIMG_HI; lia| unfold Q_BATCH_BYTES; lia
      | ub DTB; unfold Q_BATCH_BYTES; lia| ub DTL; unfold Q_BATCH_BYTES; lia| ub DBL; unfold Q_BATCH_BYTES; lia| exact I|].
    try clear ST.
    clear BJ STS CR QC.
    try rename MI0 into MI.
    match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUe WMe ltac:(ub DHT; ub DHL; ub DHB; lia_keep3).
    carry CH MUe WMe ltac:(rewrite LCH; ub DTL; ub DTB; lia_keep2). carry SH' MUe WMe ltac:(lia).
    destruct (g_drain g) eqn:EGD;
      [ destruct DK' as (QB1 & GQ & GFULL); destruct (g_full g) eqn:EGF;
        [ destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9);
          unbox MU1; unbox WM1; xport GLB MU1 WM1 ltac:(lia);
            xport GLB MUe WMe ltac:(pose proof G5; pose proof G7; pose proof G8; lia_keep3);
          box G5; box G6; box G7; box G8
        | destruct GFULL as [GNB0 GLST0] ]
      | rename DK' into QB1 ];
      rewrite ?EGD in *; cbn [ek_pre_w dk_pre_w
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
      _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst]
        in *; unfold AIMG_HI in *; clear MUe WMe.
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box PC3. box PC4. box PC5. box PC1. box STS'.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GLB. box GC. box MX. box CH.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec true t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ (nb + 1) b b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| split; [lia|]; split; [unboxed GLB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try lia; ub G5;
          lia_keep1| exact TI| atop_facts; lia|].
      try clear ST.
      clear QC' GLB GC MX CH.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT; ub G6; lia_keep2).
      carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box PC3. box PC4. box PC5. box PC1. box STS'.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GC. box MX.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec false t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ (nb + 1) b b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| exact GNB0| exact TI| atop_facts; lia| exact I|].
      try clear ST.
      clear QC' GC MX.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT;  lia_keep1). carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0];
        lia_keep2).
      carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [exfalso; unfold Q_CACHE in *; lia|].
      step.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
Qed.

Lemma put_to_refill_w : forall (full : bool) (t hm lst : Z) RNG
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n nb fst0 qb b1 actx lo nx bsz : Z) (maxc csz : word) (hs : list word) (sjunk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 (s__ZN6__asanL8instanceE + 0x2d8) -> a1 = Z_to_bv 64 (t + 80) -> a2 = Z_to_bv 64 (t + 208) -> a4 =
    Z_to_bv 64 hm -> a5 = Z_to_bv 64 n ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64
    Q_CACHE)] ->
  rw_cells segs m g__ZN6__asan28asan_flags_dont_use_directlyE [C8 (Z_to_bv 64
    s__ZN6__asan28asan_flags_dont_use_directlyE)] ->
  rw_cells segs m (s__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c) [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4
    (Z_to_bv 64 0xbe)] ->
  poison_cells_w m ->
  rw_cells segs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
    ->
  1 <= n <= Q_MAX -> 0 <= b1 < 256 -> hm mod 16 = 0 -> ablk hm (hm + 16 + rup n 8) -> hm + 16 + rup n 8 <= ATOP -> hm + 16 <= ATOP ->
  rw_cells segs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) sjunk] ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst0); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= lst < 2^64 ->
  sclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> (hm + 16 <= t \/ t + 4096 <= hm) ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)]
             /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP
             /\ u64arr segs m (lst + 24) hs /\ length hs = 1021%nat /\ rng RNG lst 8192
   else nb = 0 /\ lst = 0) ->
  rw_cells segs m (t + 2128) [C4 (Z_to_bv 64 0); C4 maxc; C8 csz] ->
  (t + 4096 <= lst \/ lst + 8192 <= t \/ lst = 0) -> (hm + 16 <= lst \/ lst + 8192 <= hm) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG hm 16 -> rng RNG
    (shad (hm + 16)) (shlen (rup n 8)) ->
  iclr t 4096 ->
  forall KQ : machine_state -> Prop, (forall ms' : machine_state, (exists (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) m'
    (j0 : list byte),
    ms' = MS (mkR (Z_to_bv 64 (s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm +
      0x154)) (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2
                  (Z_to_bv 64 (t + 2128)) (Z_to_bv 64 (t + 208))
                  (Z_to_bv 64 (t + 208)) (Z_to_bv 64 (t + 2128)) (Z_to_bv 64 s__ZN6__asanL8instanceE) (Z_to_bv 64
                    K_BATCH_CLASS) a4 a5 a6 a7
                  (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) a3 (Z_to_bv 64 n) (Z_to_bv 64 Q_CACHE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
             s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m)
               fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8))]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -144)
    /\ rw_cells segs m' (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup
      n 8))))]
    /\ rw_cells segs m' (bv_unsigned sp + -80) [C8 a2; C8 a3; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ rw_cells segs m' (bv_unsigned sp + -144)
         [CB 8 j0; C8 (Z_to_bv 64 hm); C8 a2; C8 a3; C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 (t + 80)); C8 (Z_to_bv 64
           (s__ZN6__asanL8instanceE + 0x2d8)); C8 (Z_to_bv 64 (za + 0x1a4))]
    /\ (if full then rw_cells segs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] /\ u64arr segs
      m' (lst + 24) hs else True)) -> KQ ms') ->
  evtF segs RNG KQ
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
  s__ZN6__asan12PoisonShadowEmmh s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
  s__ZN6__asanL8instanceE g__ZN6__asan28asan_flags_dont_use_directlyE s__ZN6__asan28asan_flags_dont_use_directlyE
  g__ZN14__interception11real_memsetE
s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  g__ZN11__sanitizer21common_flags_dont_useE s__ZN11__sanitizer21common_flags_dont_useE
  s___asan_shadow_memory_dynamic_address s__ZN6__asan10kMidMemBegE s__ZN6__asan10kMidMemEndE s__ZN6__asan11kHighMemEndE
  s__ZN14__interception11real_memsetE s__ZN14__interception11real_memcpyE s_memcpy s_memset
  s__ZN6__asanL17can_poison_memoryE ZCA ZOK ZRG_s__ZN6__asanL8instanceE ZRG_g__ZN6__asan28asan_flags_dont_use_directlyE
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_g__ZN14__interception11real_memsetE ZIMG
  ZRG_g__ZN11__sanitizer21common_flags_dont_useE ZRG_s__ZN11__sanitizer21common_flags_dont_useE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN6__asanL17can_poison_memoryE
  ZRG_s__ZN14__interception11real_memcpyE ZHP ZHE ZHD rc. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za;
  @s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE;
  @s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm;
  @s__ZN6__asanL8instanceE; @g__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @g__ZN14__interception11real_memsetE;
@s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @g__ZN11__sanitizer21common_flags_dont_useE; @s__ZN11__sanitizer21common_flags_dont_useE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan10kMidMemBegE; @s__ZN6__asan10kMidMemEndE;
  @s__ZN6__asan11kHighMemEndE; @s__ZN14__interception11real_memsetE; @s__ZN14__interception11real_memcpyE; @s_memcpy;
  @s_memset; @s__ZN6__asanL17can_poison_memoryE; @ZCA; @ZOK; @ZRG_s__ZN6__asanL8instanceE;
  @ZRG_g__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
  @ZRG_g__ZN14__interception11real_memsetE; @ZIMG; @ZRG_g__ZN11__sanitizer21common_flags_dont_useE;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_s___asan_shadow_memory_dynamic_address;
  @ZRG_s__ZN6__asan11kHighMemEndE; @ZRG_s__ZN6__asanL17can_poison_memoryE; @ZRG_s__ZN14__interception11real_memcpyE;
  @ZHP; @ZHE; @ZHD; @rc]). 
  intros until sjunk. intros ST CEIL LO MI -> -> -> -> -> QK GF FLG PC HD N B1 AL HLO HHI HCE SH QC NB LST T0 T1 TAL DHT
    FULL CR DTL DHL RIMG RSTK RT RH RSH TI. intros KQ HKQ. revert HKQ. lazymatch goal with |- ?T -> _ => set (KB := T)
    end. intro HKQ.
  band_int TI. pose proof (ablk_lin _ _ HLO) as (HL1 & HL2 & HL3 & HL4). unfold AIMG_HI in HL1. band_int HLO. band_lin. band_int T0.
  assert (SHB : 2147459072 <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= 0x10007fff8000).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold Q_MAX in N. Z.div_mod_to_equations. lia. }
  assert (RUP : n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0) by (unfold rup; Z.div_mod_to_equations; lia).
  assert (SHL : 0 < shlen (rup n 8) < 0x10000000) by (unfold shlen; rewrite Z.shiftr_div_pow2 by lia; unfold Q_MAX in N; Z.div_mod_to_equations; lia).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8))]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  box DHT. box DTL. box DHL.
  destruct full; [destruct FULL as (NB1 & LB & L0 & L1 & LA0 & LEN0 & RL) | destruct FULL as [NB0 LST0]];
  unfold AIMG_HI in *.
  -
    box ST.
    callk (putA_w t hm n); try unboxed ST; try eassumption; try reflexivity; try (unfold Q_MAX, AIMG_HI in *; lia).
    try clear ST.
    rename POST into FRP.
    match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end. try rename MI0
      into MI.
    box SH.
    box ST.
    step. call_sp (ZH_poison_shadow_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (hm +
      16) (rup n 8) 253 lo sjunk);
      [unboxed ST| exact CEIL| lia| exact MI| repeat (split; [assumption|]); assumption| reflexivity| reflexivity| reflexivity
      | Z.div_mod_to_equations; lia| lia| lia| first [assumption | (eapply ablk_sub; [exact HLO| clear; lia| clear; lia]) | unfold ablk; right; lia | unfold ablk; left; lia]| lia| lia| lia| unboxed SH|].
    try clear ST.
    clear SH.
    try rename MI0 into MI. clear P1 P2 P3 P4 P5 P6 P7.
    match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    match goal with H : rw_cells segs ?mm (shad (hm + 16)) _ |- _ => rename H into SH' end.
    do 5 step.
    step.
    box HD. box SH'. box LA0. box LB. box FRP.
    snapshot [(bv_unsigned sp + -80 - 64, bv_unsigned sp + -80)]%Z MUe WMe.
    box ST.
    call_sp (ZH_enqueue_to_refill_spec true t lst RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc
      _ nb fst0 qb hm n nx bsz lo maxc csz);
      [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| reflexivity| reflexivity| exact QC| lia| lia
      | split; [lia|]; split; [ub LB; exact Y|]; split; [unfold AIMG_HI; lia|]; split; [unfold Q_BATCH_BYTES; lia| exact RL]
      | exact CR| exact TI| atop_facts; lia| exact TAL| ub DTL; unfold Q_BATCH_BYTES; lia|].
    try clear ST.
    try rename MI0 into MI.
    match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUe WMe ltac:(lia). carry SH' MUe WMe ltac:(lia). carry LA0 MUe WMe ltac:(rewrite LEN0; lia). carry LB MUe WMe ltac:(lia). carry FRP MUe WMe ltac:(lia). clear MUe WMe.
    replace (bv_unsigned sp + -80 + -64) with (bv_unsigned sp + -144) in * by lia.
    apply evtF_done; apply HKQ. finish.
    all: try assumption. all: try eassumption. all: try exact I. all: try (split; assumption).
  -
    box ST.
    callk (putA_w t hm n); try unboxed ST; try eassumption; try reflexivity; try (unfold Q_MAX, AIMG_HI in *; lia).
    try clear ST.
    rename POST into FRP.
    match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end. try rename MI0
      into MI.
    box SH.
    box ST.
    step. call_sp (ZH_poison_shadow_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (hm +
      16) (rup n 8) 253 lo sjunk);
      [unboxed ST| exact CEIL| lia| exact MI| repeat (split; [assumption|]); assumption| reflexivity| reflexivity| reflexivity
      | Z.div_mod_to_equations; lia| lia| lia| first [assumption | (eapply ablk_sub; [exact HLO| clear; lia| clear; lia]) | unfold ablk; right; lia | unfold ablk; left; lia]| lia| lia| lia| unboxed SH|].
    try clear ST.
    clear SH.
    try rename MI0 into MI. clear P1 P2 P3 P4 P5 P6 P7.
    match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    match goal with H : rw_cells segs ?mm (shad (hm + 16)) _ |- _ => rename H into SH' end.
    do 5 step.
    step.
    box HD. box SH'. box FRP.
    snapshot [(bv_unsigned sp + -80 - 64, bv_unsigned sp + -80)]%Z MUe WMe.
    box ST.
    call_sp (ZH_enqueue_to_refill_spec false t lst RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F
      fc _ nb fst0 qb hm n nx bsz lo maxc csz);
      [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| reflexivity| reflexivity| exact QC| lia| lia
      | exact NB0
      | exact CR| exact TI| atop_facts; lia| exact TAL| ub DTL; unfold Q_BATCH_BYTES; lia|].
    try clear ST.
    try rename MI0 into MI.
    match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
    carry HD MUe WMe ltac:(lia). carry SH' MUe WMe ltac:(lia). carry FRP MUe WMe ltac:(lia). clear MUe WMe.
    replace (bv_unsigned sp + -80 + -64) with (bv_unsigned sp + -144) in * by lia.
    apply evtF_done; apply HKQ. finish.
    all: try assumption. all: try eassumption. all: try exact I.
Qed.

Lemma put_from_refill_w : forall (full : bool) (g : gqd) (t hm lst b : Z) RNG
    (ra sp gp tp s0 s1 a2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra0 t0 t1 t2 a1 a2' a3' a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (n nb fst0 qb b1 actx lo nx bsz cnt spacebeg : Z) (maxc csz stj idxw : word) (chunks hs : list word)
    (j0 : list byte),
  let ek := EkNew full nx bsz cnt maxc csz stj idxw chunks spacebeg b hs in
  stk segs m lo (bv_unsigned sp + -144) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
  mem_inv segs m ->
  a2 = Z_to_bv 64 (t + 208) ->
  rw_cells segs m (bv_unsigned sp + -80) [C8 a2; C8 a3; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells segs m (bv_unsigned sp + -144)
     [CB 8 j0; C8 (Z_to_bv 64 hm); C8 a2; C8 a3; C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 (t + 80)); C8 (Z_to_bv 64
       (s__ZN6__asanL8instanceE + 0x2d8)); C8 (Z_to_bv 64 (za + 0x1a4))] ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64
    Q_CACHE)] ->
  rw_cells segs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
    ->
  1 <= n <= Q_MAX -> hm mod 16 = 0 -> ablk hm (hm + 16 + rup n 8) -> hm + 16 + rup n 8 <= ATOP -> hm + 16 <= ATOP ->
  rw_cells segs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup n
    8))))] ->
  rw_cells segs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst0); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + 8192 < 2^62 -> 0 <= fst0 < 2^64 -> 0 <= lst < 2^64 ->
  sclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> (hm + 16 <= t \/ t + 4096 <= hm) ->
  (if full then 0 < nb /\ rw_cells segs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP
             /\ u64arr segs m (lst + 24) hs /\ length hs = 1021%nat
             /\ rng RNG lst 8192
   else nb = 0 /\ lst = 0) ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells segs m (t + 2128) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr segs m (t + 2128 + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells segs m (t + 2784) [C8 stj] ->
  b = spacebeg + 24 * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells segs m b [CB (Z.to_nat 8192) bs]) ->
  0 < spacebeg -> 0x10007fff8000 <= b -> b + 8192 <= ATOP ->
  (t + 4096 <= b \/ b + 8192 <= t) -> (t + 4096 <= lst \/ lst + 8192 <= t \/ lst = 0) -> (b + 8192 <= lst \/ lst + 8192 <= b) ->
  (hm + 16 <= b \/ b + 8192 <= hm) -> (hm + 16 <= lst \/ lst + 8192 <= hm) ->
  rng RNG b 8192 ->
  dk_pre_w ek g RNG t lst hm (qb +
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
    ek n) m ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG hm 16 -> rng RNG
    (shad (hm + 16)) (shlen (rup n 8)) ->
  iclr t 4096 ->
  forall KQ : machine_state -> Prop, (forall ms' : machine_state, (exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    : word) m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
              (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
              (lst, lst +
                _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
                lst); (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
                ek lst,
                _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
                ek lst + 8192);
              ((s__ZN6__asanL8instanceE + 0x370), (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE +
                0x378), (s__ZN6__asanL8instanceE + 0x378) + 32);
                  (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
                  g lst, _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
                  g lst + 8)]%Z
                m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup
      n 8))))]
    /\ rw_cells segs m' hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64
      actx)]
    /\ rw_cells segs m' (t + 80)
      (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post
      g (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
      ek nb) (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
      ek fst0)
      (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
        ek lst) (qb +
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        ek n))
    /\ (put_tail.ek_post segs) ek t lst hm n m'
    /\ dk_post_w g
      (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
      ek nb) (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
      ek fst0)
      (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
      ek lst) (qb +
      _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
      ek
      n) m') -> KQ ms') ->
  evtF segs RNG KQ
    (MS (mkR ra0 (Z_to_bv 64 (bv_unsigned sp + -144)) gp tp t0 t1 t2 (Z_to_bv 64 (t + 2128)) (Z_to_bv 64 (t + 208))
             (Z_to_bv 64 1) a1 a2' a3' a4 a5 a6 a7
             (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) a3 (Z_to_bv 64 n) (Z_to_bv 64 Q_CACHE) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm + 0x154)) fc
          None m (seg_rom segs)).
Proof using segs img_lo img_hi za s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
  s__ZN6__asan12PoisonShadowEmmh s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
  s__ZN6__asanL8instanceE g__ZN6__asan28asan_flags_dont_use_directlyE s__ZN6__asan28asan_flags_dont_use_directlyE
  g__ZN14__interception11real_memsetE
s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
  g__ZN11__sanitizer21common_flags_dont_useE s__ZN11__sanitizer21common_flags_dont_useE
  s___asan_shadow_memory_dynamic_address s__ZN6__asan10kMidMemBegE s__ZN6__asan10kMidMemEndE s__ZN6__asan11kHighMemEndE
  s__ZN14__interception11real_memsetE s__ZN14__interception11real_memcpyE s_memcpy s_memset
  s__ZN6__asanL17can_poison_memoryE ZCA ZOK ZRG_s__ZN6__asanL8instanceE ZRG_g__ZN6__asan28asan_flags_dont_use_directlyE
  ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE ZRG_g__ZN14__interception11real_memsetE ZIMG
  ZRG_g__ZN11__sanitizer21common_flags_dont_useE ZRG_s__ZN11__sanitizer21common_flags_dont_useE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s__ZN6__asan11kHighMemEndE ZRG_s__ZN6__asanL17can_poison_memoryE
  ZRG_s__ZN14__interception11real_memcpyE ZHP ZHE ZHD rc. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za;
  @s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE;
  @s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_;
  @s__ZN6__asan12PoisonShadowEmmh; @s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm;
  @s__ZN6__asanL8instanceE; @g__ZN6__asan28asan_flags_dont_use_directlyE; @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @g__ZN14__interception11real_memsetE;
@s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m;
  @g__ZN11__sanitizer21common_flags_dont_useE; @s__ZN11__sanitizer21common_flags_dont_useE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN6__asan10kMidMemBegE; @s__ZN6__asan10kMidMemEndE;
  @s__ZN6__asan11kHighMemEndE; @s__ZN14__interception11real_memsetE; @s__ZN14__interception11real_memcpyE; @s_memcpy;
  @s_memset; @s__ZN6__asanL17can_poison_memoryE; @ZCA; @ZOK; @ZRG_s__ZN6__asanL8instanceE;
  @ZRG_g__ZN6__asan28asan_flags_dont_use_directlyE; @ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE;
  @ZRG_g__ZN14__interception11real_memsetE; @ZIMG; @ZRG_g__ZN11__sanitizer21common_flags_dont_useE;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE; @ZRG_s___asan_shadow_memory_dynamic_address;
  @ZRG_s__ZN6__asan11kHighMemEndE; @ZRG_s__ZN6__asanL17can_poison_memoryE; @ZRG_s__ZN14__interception11real_memcpyE;
  @ZHP; @ZHE; @ZHD; @rc]). 
  intros until j0. cbv zeta. intros ST CEIL LO MI -> FRP FRE QK HD N AL HLO HHI HCE SH' QC NB QB QBN FST LST T0 T1 TAL DHT
    FULL SB CR CH LCH CNT NTH IXS STS HB BJ SBP B0 BL1 DTB DTL DBL DHB DHL RB DK RIMG RSTK RT RH RSH TI. intros KQ HKQ.
      revert HKQ. lazymatch goal with |- ?T -> _ => set (KB := T) end. intro HKQ.
  band_int TI. pose proof (ablk_lin _ _ HLO) as (HL1 & HL2 & HL3 & HL4). unfold AIMG_HI in HL1. band_int HLO. band_lin. band_int T0.
  assert (SHB : 2147459072 <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= 0x10007fff8000).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold Q_MAX in N. Z.div_mod_to_equations. lia. }
  assert (RUP : n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0) by (clear -N; unfold rup; Z.div_mod_to_equations; lia).
  assert (SHL : 0 < shlen (rup n 8) < 0x10000000) by (clear -N RUP; unfold shlen; rewrite Z.shiftr_div_pow2 by lia;
    unfold Q_MAX in N; Z.div_mod_to_equations; lia).
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
              (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
              (lst, lst +
                _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
                lst); (b, b + 8192);
              ((s__ZN6__asanL8instanceE + 0x370), (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE +
                0x378), (s__ZN6__asanL8instanceE + 0x378) + 32);
                  (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
                  g lst, _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
                  g lst + 8)]%Z
                m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof QK as QK0. rw_split QK0 1%nat QMX QK2. clear QK2.
  box DHT. box DTB. box DTL. box DBL. box DHB. box DHL.
  destruct BJ as [junkb BJ].
  (* The enqueue is the same walk in each case of g: the split on g comes after it. *)
  destruct DK as (MX & GC & GNB & GQB & GFST & GLST & DK').
  destruct full; [destruct FULL as (NB1 & LB & NX & BSZ & L0 & L1 & LA0 & LEN0 & RL) | destruct FULL as [NB0 LST0]].
  all: unfold
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst
    in *; cbn [ek_pre_w dk_pre_w
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
      _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst]
      in *; unfold AIMG_HI in *.
  all: first [assert (QZE :
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
    lst = 8192) by (apply qsz_pos; generalize L0; clear; intros; lia) | assert (QZE
    : _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail.qsz
      lst = 8) by (apply qsz_eq0; exact LST0)]; rewrite QZE in *.
  -
    box HD. box CH. box SH'. box LA0. box FRP.
    snapshot [(t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8); (lst, lst + 8); (b, b + 8192)]%Z MUe WMe.
    box BJ. box STS. box CR. box LB. box QC.
    box ST.
    call_sp (ZH_enqueue_from_refill_spec true t lst b RNG _ _ _ _ _ _ _
               (Z_to_bv 64 (za + 0x1a4)) (Z_to_bv 64 (s__ZN6__asanL8instanceE + 0x2d8)) (Z_to_bv 64 (t + 80)) (Z_to_bv
                 64 n) a3 (Z_to_bv 64 (t + 208)) (Z_to_bv 64 hm)
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ nb fst0 qb hm n nx bsz cnt spacebeg lo maxc csz stj idxw chunks j0);
      [unboxed ST| exact CEIL| lia| lia| exact MI| exact FRE| unboxed QC| lia| lia| unfold Q_BATCH_BYTES, Q_MAX in *; lia
      | lia| lia| lia| lia
      | split; [lia|]; split; [unboxed LB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try assumption; lia
      | exact SB| unboxed CR| ub CH; exact Y| exact LCH| exact CNT| exact NTH| exact IXS| unboxed STS| unfold K_BATCH_CLASS; lia| exists junkb; unboxed BJ
      | exact TI| atop_facts; lia| exact TAL| lia| unfold AIMG_HI; lia| unfold Q_BATCH_BYTES; lia
      | ub DTB; unfold Q_BATCH_BYTES; lia| ub DTL; unfold Q_BATCH_BYTES; lia| ub DBL; unfold Q_BATCH_BYTES; lia|].
    clear BJ STS CR LB QC.
    try rename MI0 into MI.
    replace (bv_unsigned sp + -144 + 64) with (bv_unsigned sp + -80) in * by lia.
    clear ST. match goal with H : stk segs ?mm lo (bv_unsigned sp + -80) |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H
      into ST end.
    carry HD MUe WMe ltac:(ub DHT; ub DHL; ub DHB; lia_keep3).
    carry CH MUe WMe ltac:(rewrite LCH; ub DTL; ub DTB; lia_keep2). carry SH' MUe WMe ltac:(lia).
    carry LA0 MUe WMe ltac:(rewrite LEN0; ub DTL; ub DBL; lia_keep2). carry FRP MUe WMe ltac:(lia).
    destruct (g_drain g) eqn:EGD;
      [ destruct DK' as (QB1 & GQ & GFULL); destruct (g_full g) eqn:EGF;
        [ destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9);
          xport GLB MUe WMe ltac:(pose proof G5; pose proof G7; pose proof G8; lia_keep3);
          box G5; box G6; box G7; box G8
        | destruct GFULL as [GNB0 GLST0] ]
      | rename DK' into QB1 ];
      rewrite ?EGD in *; cbn [ek_pre_w dk_pre_w
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
      _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst]
        in *; unfold AIMG_HI in *; clear MUe WMe.
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box PC3. box PC4. box PC5. box POST. box PC1. box STS'. box LA0.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GLB. box GC. box MX. box FRE. box CH.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec true t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ (nb + 1) fst0 b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| split; [lia|]; split; [unboxed GLB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try lia; ub G5;
          lia_keep1| exact TI| atop_facts; lia|].
      try clear ST.
      clear QC' GLB GC MX FRE CH.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT; ub G6; lia_keep2).
      carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry POST MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2).
      carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry LA0 MUd WMd ltac:(rewrite LEN0; ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box PC3. box PC4. box PC5. box POST. box PC1. box STS'. box LA0.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GC. box MX. box FRE.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec false t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ (nb + 1) fst0 b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| exact GNB0| exact TI| atop_facts; lia| exact I|].
      try clear ST.
      clear QC' GC MX FRE.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT;  lia_keep1). carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0];
        lia_keep2).
      carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry POST MUd WMd ltac:(ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2).
      carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry LA0 MUd WMd ltac:(rewrite LEN0; ub DTL; first [ub G7 | pose proof GLST0]; lia_keep2). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [exfalso; unfold Q_CACHE in *; lia|].
      step.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
  -
    box HD. box CH. box SH'. box FRP.
    snapshot [(t + 80, t + 112); (t + 2128, t + 2128 + 4); (t + 2784, t + 2784 + 8); (lst, lst + 8); (b, b + 8192)]%Z MUe WMe.
    box BJ. box STS. box CR. box QC.
    box ST.
    call_sp (ZH_enqueue_from_refill_spec false t lst b RNG _ _ _ _ _ _ _
               (Z_to_bv 64 (za + 0x1a4)) (Z_to_bv 64 (s__ZN6__asanL8instanceE + 0x2d8)) (Z_to_bv 64 (t + 80)) (Z_to_bv
                 64 n) a3 (Z_to_bv 64 (t + 208)) (Z_to_bv 64 hm)
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ nb fst0 qb hm n nx bsz cnt spacebeg lo maxc csz stj idxw chunks j0);
      [unboxed ST| exact CEIL| lia| lia| exact MI| exact FRE| unboxed QC| lia| lia| unfold Q_BATCH_BYTES, Q_MAX in *; lia
      | lia| lia| lia| lia
      | exact NB0
      | exact SB| unboxed CR| ub CH; exact Y| exact LCH| exact CNT| exact NTH| exact IXS| unboxed STS| unfold K_BATCH_CLASS; lia| exists junkb; unboxed BJ
      | exact TI| atop_facts; lia| exact TAL| lia| unfold AIMG_HI; lia| unfold Q_BATCH_BYTES; lia
      | ub DTB; unfold Q_BATCH_BYTES; lia| ub DTL; unfold Q_BATCH_BYTES; lia| ub DBL; unfold Q_BATCH_BYTES; lia| exact I|].
    clear BJ STS CR QC.
    try rename MI0 into MI.
    replace (bv_unsigned sp + -144 + 64) with (bv_unsigned sp + -80) in * by lia.
    clear ST. match goal with H : stk segs ?mm lo (bv_unsigned sp + -80) |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H
      into ST end.
    carry HD MUe WMe ltac:(ub DHT; ub DHL; ub DHB; lia_keep3).
    carry CH MUe WMe ltac:(rewrite LCH; ub DTL; ub DTB; lia_keep2). carry SH' MUe WMe ltac:(lia).
    carry FRP MUe WMe ltac:(lia).
    destruct (g_drain g) eqn:EGD;
      [ destruct DK' as (QB1 & GQ & GFULL); destruct (g_full g) eqn:EGF;
        [ destruct GFULL as (G1 & GLB & G3 & G4 & G5 & G6 & G7 & G8 & G9);
          xport GLB MUe WMe ltac:(pose proof G5; pose proof G7; pose proof G8; lia_keep3);
          box G5; box G6; box G7; box G8
        | destruct GFULL as [GNB0 GLST0] ]
      | rename DK' into QB1 ];
      rewrite ?EGD in *; cbn [ek_pre_w dk_pre_w
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
      _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst]
        in *; unfold AIMG_HI in *; clear MUe WMe.
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box PC3. box PC4. box PC5. box PC1. box STS'.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GLB. box GC. box MX. box FRE. box CH.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec true t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ (nb + 1) b b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| split; [lia|]; split; [unboxed GLB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; try lia; ub G5;
          lia_keep1| exact TI| atop_facts; lia|].
      try clear ST.
      clear QC' GLB GC MX FRE CH.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT; ub G6; lia_keep2).
      carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [|exfalso; unfold Q_CACHE in *; lia].
      step. step. step. step.
      box HD.  box PC3. box PC4. box PC5. box PC1. box STS'.
      snapshot [(bv_unsigned sp + -80 - 48, bv_unsigned sp + -80); (t + 80, t + 112);
        ((s__ZN6__asanL8instanceE + 0x370),
        (s__ZN6__asanL8instanceE + 0x370) + 4); ((s__ZN6__asanL8instanceE + 0x378), (s__ZN6__asanL8instanceE + 0x378) +
        32); (g_lst g, g_lst g + 8)]%Z MUd WMd.
      box QC'. box GC. box MX. box FRE.
      box ST.
      step. call_sp (ZH_drain_norecycle_spec false t (g_lst g) RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _
        _ _ _ F fc _ (nb + 1) b b (qb + (n + 8192)) (g_nb g) (g_fst g) (g_qb g) (g_nx g) lo);
        [unboxed ST| exact CEIL| lia| exact MI| reflexivity| reflexivity| unboxed QC'| lia| lia| lia| lia| unboxed MX|
          unboxed GC| lia| lia| unfold Q_MAX in *; lia| lia| lia
        | exact QMX| exact GNB0| exact TI| atop_facts; lia| exact I|].
      try clear ST.
      clear QC' GC MX FRE.
      try rename MI0 into MI.
      match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
      carry HD MUd WMd ltac:(ub DHT;  lia_keep1). carry PC3 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0];
        lia_keep2).
      carry PC4 MUd WMd ltac:(cbn [length]; ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC5 MUd WMd ltac:(ub DTB; first [ub G8 | pose proof GLST0]; lia_keep2).
      carry PC1 MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1).
      carry STS' MUd WMd ltac:(first [ub G5 | pose proof GLST0]; lia_keep1). clear MUd WMd.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
    +
      rename PC0 into QC'. destruct PC2 as [stj' STS']. destruct PC5 as [junkb' PC5].
      step.
      step. if_cases KD; zify_cond KD; [exfalso; unfold Q_CACHE in *; lia|].
      step.
      do 10 step.
      release_frame FRP ST (bv_unsigned sp).
      apply evtF_done; apply HKQ. rewrite ?QZE. unfold
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.tcache_post,
        dk_post_w,
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.dk_glst.
        rewrite ?EGD.
        rewrite ?EGF. cbn [put_tail.ek_post
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_nb
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_fst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_lst
          _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_delta
        _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_c_general.put_tail_2.ek_b].
          finish.
      all: try assumption. all: try exact I.
      all: try (lazymatch goal with |- exists _, rw_cells _ ?mq ?Aq _ =>
                  match goal with Hq : rw_cells _ mq Aq _ |- _ => eexists; exact Hq end end).
      all: try (eexists; eassumption).
Qed.

End CANSEC1.
End Put.

(* The contracts over the symbol record: each walk at the record's fields, its continuation the contract's
   own post; where a contract's definition and the walk's meet, a closed lemma per pair. *)
Lemma box_img {ZT : imgTopT} : (0x10000 <= 0x10000 /\ 0x10000 + (img_top - 0x10000) <= img_top)%Z.
Proof. split; [apply Z.leb_le; reflexivity | rewrite Z.add_comm, Z.sub_add; apply Z.le_refl]. Qed.
Lemma putA_AIMG_HI_eq (SY : AsanS.t) : putA.AIMG_HI SY = AIMG_HI.
Proof. unfold putA.AIMG_HI, AIMG_HI. reflexivity. Qed.
Theorem putA_c_proof (segs : list Segment) (SY : AsanS.t) {rc : runConstT}
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? (@img_top (AsanS.top SY) - 0x10000)) = true)
    (ZCA : code_at segs
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      SY) (fill
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      SY)
    (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
      (AsanS.s__ZN6__asanL8instanceE SY + 0x20) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY)
      (AsanS.g__ZN14__interception11real_memsetE SY) (AsanS.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
      SY)
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
      SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
      (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY))))
    (ZOK : items_okb
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      SY) 0
    (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
      (AsanS.s__ZN6__asanL8instanceE SY + 0x20) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY)
      (AsanS.g__ZN14__interception11real_memsetE SY) (AsanS.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
      SY)
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
      SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
      (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY)) = true)
  : putA.putA_c segs SY.
Proof.
  apply Z.eqb_eq in IMG.
  unfold putA.putA_c, putA.AQUAR_Q, putA.AQ_MAX, putA.AFLAGS. rewrite IMG.
  rewrite putA_AIMG_HI_eq.
  intros t hm n RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m lo stb b1 ctx P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18.
  refine (@putA_w _ segs 0x10000 (@img_top (AsanS.top SY))
  (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
    SY) (AsanS.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE SY)
  (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
    SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
    (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY)
    (AsanS.s__ZN6__asanL8instanceE SY) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.g__ZN14__interception11real_memsetE SY) ZCA ZOK
    (AsanS.s__ZN6__asanL8instanceE_rng SY) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE_rng SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE_rng SY) (AsanS.g__ZN14__interception11real_memsetE_rng SY)
    box_img rc
    t hm n RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      stb b1 ctx P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 _ _).
  intros ms' HB. unfold putA.putA_post. exact HB.
Qed.
Lemma put_tail_ablk_eq (SY : AsanS.t) {rc : runConstT} : put_tail.ablk SY = ablk.
Proof. unfold put_tail.ablk, ablk. reflexivity. Qed.
Lemma put_tail_sclr_eq : BothRuntimeState_general2And3More.ABase_general.ABase.sclr = sclr.
Proof. unfold BothRuntimeState_general2And3More.ABase_general.ABase.sclr, sclr. reflexivity. Qed.
Lemma put_tail_iclr_eq (SY : AsanS.t) : put_tail.iclr SY = iclr.
Proof. unfold put_tail.iclr, iclr. reflexivity. Qed.
Lemma put_tail_poison_cells_eq (segs : list Segment) (SY : AsanS.t) : put_tail.poison_cells segs SY = poison_cells_w
  segs (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.g__ZN14__interception11real_memsetE SY)
  (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)
  (AsanS.s___asan_shadow_memory_dynamic_address SY) (AsanS.s__ZN6__asan10kMidMemBegE SY)
  (AsanS.s__ZN6__asan10kMidMemEndE SY) (AsanS.s__ZN6__asan11kHighMemEndE SY) (AsanS.s__ZN14__interception11real_memsetE
  SY) (AsanS.s__ZN14__interception11real_memcpyE SY) (AsanS.s_memcpy SY) (AsanS.s_memset SY)
  (AsanS.s__ZN6__asanL17can_poison_memoryE SY).
Proof. unfold put_tail.poison_cells, poison_cells_w. reflexivity. Qed.
Lemma put_tail_ek_pre_eq (segs : list Segment) (SY : AsanS.t) {rc : runConstT} : put_tail.ek_pre segs SY = ek_pre_w segs
  (AsanS.s__ZN6__asanL8instanceE SY).
Proof. unfold put_tail.ek_pre, ek_pre_w. reflexivity. Qed.
Lemma put_tail_dk_pre_eq (segs : list Segment) (SY : AsanS.t) {rc : runConstT} : put_tail.dk_pre segs SY = dk_pre_w segs
  (AsanS.s__ZN6__asanL8instanceE SY).
Proof. unfold put_tail.dk_pre, dk_pre_w. reflexivity. Qed.
Lemma put_tail_dk_post_eq (segs : list Segment) (SY : AsanS.t) : put_tail.dk_post segs SY = dk_post_w segs
  (AsanS.s__ZN6__asanL8instanceE SY).
Proof. unfold put_tail.dk_post, dk_post_w. reflexivity. Qed.
Theorem put_tail_c_proof (segs : list Segment) (SY : AsanS.t) {rc : runConstT}
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? (@img_top (AsanS.top SY) - 0x10000)) = true)
    (ZCA : code_at segs
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      SY) (fill
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      SY)
    (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
      (AsanS.s__ZN6__asanL8instanceE SY + 0x20) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY)
      (AsanS.g__ZN14__interception11real_memsetE SY) (AsanS.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
      SY)
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
      SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
      (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY))))
    (ZOK : items_okb
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      SY) 0
    (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
      (AsanS.s__ZN6__asanL8instanceE SY + 0x20) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY)
      (AsanS.g__ZN14__interception11real_memsetE SY) (AsanS.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
      SY)
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
      SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
      (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY)) = true)
    (ZHP : ZHP_T segs 0x10000 (@img_top (AsanS.top SY)) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
      (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.g__ZN14__interception11real_memsetE SY)
      (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)
      (AsanS.s___asan_shadow_memory_dynamic_address SY) (AsanS.s__ZN6__asan10kMidMemBegE SY)
      (AsanS.s__ZN6__asan10kMidMemEndE SY) (AsanS.s__ZN6__asan11kHighMemEndE SY)
      (AsanS.s__ZN14__interception11real_memsetE SY) (AsanS.s__ZN14__interception11real_memcpyE SY) (AsanS.s_memcpy SY)
      (AsanS.s_memset SY) (AsanS.s__ZN6__asanL17can_poison_memoryE SY))
    (ZHE : ZHE_T segs 0x10000 (@img_top (AsanS.top SY))
      (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY)
      (AsanS.s__ZN6__asanL8instanceE SY)
    (AsanS.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
      SY))
    (ZHD : ZHD_T segs 0x10000 (@img_top (AsanS.top SY))
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
      SY) (AsanS.s__ZN6__asanL8instanceE SY))
  : put_tail.put_tail_c segs SY.
Proof.
  apply Z.eqb_eq in IMG.
  unfold put_tail.put_tail_c, put_tail.AFLAGS. rewrite IMG.
  rewrite put_tail_ablk_eq, put_tail_sclr_eq, put_tail_iclr_eq, put_tail_poison_cells_eq, put_tail_ek_pre_eq,
    put_tail_dk_pre_eq.
  intros ek g t hm lst RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 F fc m n nb fst0 qb b1 actx lo sjunk P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 P21
    P22 P23 P24 P25 P26 P27 P28 P29 P30 P31 P32 P33 P34 P35 P36 P37 P38 P39.
  refine (@put_tail_w _ segs 0x10000 (@img_top (AsanS.top SY))
  (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
    SY) (AsanS.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE SY)
  (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
    SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
    (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY)
    (AsanS.s__ZN6__asanL8instanceE SY) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.g__ZN14__interception11real_memsetE SY)
  (AsanS.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
    SY) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)
    (AsanS.s___asan_shadow_memory_dynamic_address SY) (AsanS.s__ZN6__asan10kMidMemBegE SY)
    (AsanS.s__ZN6__asan10kMidMemEndE SY) (AsanS.s__ZN6__asan11kHighMemEndE SY)
    (AsanS.s__ZN14__interception11real_memsetE SY) (AsanS.s__ZN14__interception11real_memcpyE SY) (AsanS.s_memcpy SY)
    (AsanS.s_memset SY) (AsanS.s__ZN6__asanL17can_poison_memoryE SY) ZCA ZOK (AsanS.s__ZN6__asanL8instanceE_rng SY)
    (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE_rng SY) (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE_rng
    SY) (AsanS.g__ZN14__interception11real_memsetE_rng SY) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE_rng SY)
    (AsanS.s__ZN11__sanitizer21common_flags_dont_useE_rng SY) (AsanS.s___asan_shadow_memory_dynamic_address_rng SY)
    (AsanS.s__ZN6__asan11kHighMemEndE_rng SY) (AsanS.s__ZN6__asanL17can_poison_memoryE_rng SY)
    (AsanS.s__ZN14__interception11real_memcpyE_rng SY) box_img rc ZHP ZHE ZHD
    ek g t hm lst RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
      fc m n nb fst0 qb b1 actx lo sjunk P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 P21 P22
      P23 P24 P25 P26 P27 P28 P29 P30 P31 P32 P33 P34 P35 P36 P37 P38 P39 _ _).
  intros ms' HB. unfold put_tail.put_tail_post. rewrite put_tail_dk_post_eq. exact HB.
Qed.
Lemma put_to_refill_ablk_eq (SY : AsanS.t) {rc : runConstT} : put_to_refill.ablk SY = ablk.
Proof. unfold put_to_refill.ablk, ablk. reflexivity. Qed.
Lemma put_to_refill_sclr_eq : BothRuntimeState_general2And3More.ABase_general.ABase.sclr = sclr.
Proof. unfold BothRuntimeState_general2And3More.ABase_general.ABase.sclr, sclr. reflexivity. Qed.
Lemma put_to_refill_iclr_eq (SY : AsanS.t) : put_to_refill.iclr SY = iclr.
Proof. unfold put_to_refill.iclr, iclr. reflexivity. Qed.
Lemma put_to_refill_poison_cells_eq (segs : list Segment) (SY : AsanS.t) : put_to_refill.poison_cells segs SY =
  poison_cells_w segs (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.g__ZN14__interception11real_memsetE
  SY) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)
  (AsanS.s___asan_shadow_memory_dynamic_address SY) (AsanS.s__ZN6__asan10kMidMemBegE SY)
  (AsanS.s__ZN6__asan10kMidMemEndE SY) (AsanS.s__ZN6__asan11kHighMemEndE SY) (AsanS.s__ZN14__interception11real_memsetE
  SY) (AsanS.s__ZN14__interception11real_memcpyE SY) (AsanS.s_memcpy SY) (AsanS.s_memset SY)
  (AsanS.s__ZN6__asanL17can_poison_memoryE SY).
Proof. unfold put_to_refill.poison_cells, poison_cells_w. reflexivity. Qed.
Theorem put_to_refill_c_proof (segs : list Segment) (SY : AsanS.t) {rc : runConstT}
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? (@img_top (AsanS.top SY) - 0x10000)) = true)
    (ZCA : code_at segs
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      SY) (fill
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      SY)
    (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
      (AsanS.s__ZN6__asanL8instanceE SY + 0x20) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY)
      (AsanS.g__ZN14__interception11real_memsetE SY) (AsanS.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
      SY)
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
      SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
      (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY))))
    (ZOK : items_okb
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
      SY) 0
    (_ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
      (AsanS.s__ZN6__asanL8instanceE SY + 0x20) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY)
      (AsanS.g__ZN14__interception11real_memsetE SY) (AsanS.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
      SY)
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
      SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
      (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY)) = true)
    (ZHP : ZHP_T segs 0x10000 (@img_top (AsanS.top SY)) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
      (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.g__ZN14__interception11real_memsetE SY)
      (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)
      (AsanS.s___asan_shadow_memory_dynamic_address SY) (AsanS.s__ZN6__asan10kMidMemBegE SY)
      (AsanS.s__ZN6__asan10kMidMemEndE SY) (AsanS.s__ZN6__asan11kHighMemEndE SY)
      (AsanS.s__ZN14__interception11real_memsetE SY) (AsanS.s__ZN14__interception11real_memcpyE SY) (AsanS.s_memcpy SY)
      (AsanS.s_memset SY) (AsanS.s__ZN6__asanL17can_poison_memoryE SY))
    (ZHE : ZHE_T segs 0x10000 (@img_top (AsanS.top SY))
      (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY)
      (AsanS.s__ZN6__asanL8instanceE SY)
    (AsanS.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
      SY))
    (ZHD : ZHD_T segs 0x10000 (@img_top (AsanS.top SY))
    (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
      SY) (AsanS.s__ZN6__asanL8instanceE SY))
  : put_to_refill.put_to_refill_c segs SY.
Proof.
  apply Z.eqb_eq in IMG.
  unfold put_to_refill.put_to_refill_c, put_to_refill.AFLAGS. rewrite IMG.
  rewrite put_to_refill_ablk_eq, put_to_refill_sclr_eq, put_to_refill_iclr_eq, put_to_refill_poison_cells_eq.
  intros full t hm lst RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 F fc m n nb fst0 qb b1 actx lo nx bsz maxc csz hs sjunk P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16
    P17 P18 P19 P20 P21 P22 P23 P24 P25 P26 P27 P28 P29 P30 P31 P32 P33 P34 P35 P36 P37 P38.
  refine (@put_to_refill_w _ segs 0x10000 (@img_top (AsanS.top SY))
  (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
    SY) (AsanS.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE SY)
  (AsanS.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
    SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY)
    (AsanS.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm SY)
    (AsanS.s__ZN6__asanL8instanceE SY) (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY) (AsanS.g__ZN14__interception11real_memsetE SY)
  (AsanS.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
    SY) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY)
    (AsanS.s___asan_shadow_memory_dynamic_address SY) (AsanS.s__ZN6__asan10kMidMemBegE SY)
    (AsanS.s__ZN6__asan10kMidMemEndE SY) (AsanS.s__ZN6__asan11kHighMemEndE SY)
    (AsanS.s__ZN14__interception11real_memsetE SY) (AsanS.s__ZN14__interception11real_memcpyE SY) (AsanS.s_memcpy SY)
    (AsanS.s_memset SY) (AsanS.s__ZN6__asanL17can_poison_memoryE SY) ZCA ZOK (AsanS.s__ZN6__asanL8instanceE_rng SY)
    (AsanS.g__ZN6__asan28asan_flags_dont_use_directlyE_rng SY) (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE_rng
    SY) (AsanS.g__ZN14__interception11real_memsetE_rng SY) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE_rng SY)
    (AsanS.s__ZN11__sanitizer21common_flags_dont_useE_rng SY) (AsanS.s___asan_shadow_memory_dynamic_address_rng SY)
    (AsanS.s__ZN6__asan11kHighMemEndE_rng SY) (AsanS.s__ZN6__asanL17can_poison_memoryE_rng SY)
    (AsanS.s__ZN14__interception11real_memcpyE_rng SY) box_img rc ZHP ZHE ZHD
    full t hm lst RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
      fc m n nb fst0 qb b1 actx lo nx bsz maxc csz hs sjunk P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17
      P18 P19 P20 P21 P22 P23 P24 P25 P26 P27 P28 P29 P30 P31 P32 P33 P34 P35 P36 P37 P38 _ _).
  intros ms' HB. unfold put_to_refill.put_to_refill_post. exact HB.
Qed.

(* For the link files: a range premise of the walks from a boolean test, and a tactic that applies a walk lemma to the
   build's statement (it introduces the statement's binders and lets, then gives the post as the continuation). *)
Lemma zrg_leb : forall lo hi r x : Z,
  ((lo <=? x) && (x + r <=? hi))%Z = true -> (lo <= x /\ x + r <= hi)%Z.
Proof. intros lo hi r x H. apply andb_prop in H. destruct H as [H1 H2]. split; apply Z.leb_le; assumption. Qed.
Ltac apply_walk t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x; apply_walk constr:(t x)
  | |- let _ := _ in _ => let x := fresh "x" in intro x; apply_walk t
  | |- evtF _ _ ?Q _ => exact (t Q (fun _ H => H))
  end.

Import NodesAAndSysStepF.SysStepF KitCore_general.AProto AsanW.KitCore.AProto
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep KitCore_general2.ARep
  AsanW.KitCore.ARep KitCore_general.ARepFrame AsanW.KitCore.ARepFrame.
Open Scope Z_scope.
(* This file's own lia settings, stated again after the Import. *)
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import C78_general3And7More.P3_general3.P3.
Section GetFrom. Context {ZT : imgTopT}.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable zg : Z.
Variable s__ZN11__sanitizer9Semaphore4WaitEv : Z.
Variable d_424 : Z.
Variable s__ZN11__sanitizer9Semaphore4PostEj : Z.
Variable
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  : Z.
Variable d_748 : Z.
Variable d_752 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable s__ZN6__asanL8instanceE : Z.
Variable s____environ : Z.
Variable azero : amem -> Z -> Z -> Prop.
Variable fill_at : amem -> Z -> Z -> Z -> Prop.
Variable junk_at : amem -> Z -> Z -> Prop.
Variable m3_cells : alayout -> amem -> Prop.
Variable populate_ret : alayout -> footprint -> word -> astate -> Z -> Z -> Z -> list word -> amem -> astate ->
  footprint -> amem -> Prop.
Hypothesis ZCA : code_at segs zg (fill zg
(_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm_items
  s__ZN11__sanitizer9Semaphore4WaitEv d_424 s__ZN11__sanitizer9Semaphore4PostEj
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  d_748 d_752 s__ZN11__sanitizer11CheckFailedEPKciS1_yy)).
Hypothesis ZOK : items_okb zg 0
(_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm_items
  s__ZN11__sanitizer9Semaphore4WaitEv d_424 s__ZN11__sanitizer9Semaphore4PostEj
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  d_748 d_752 s__ZN11__sanitizer11CheckFailedEPKciS1_yy) = true.
Hypothesis ZRO_d_424 : ro_bytes_b segs d_424 (cbytes (C8 (Z_to_bv 64 0xafffff00000fffff%Z))) = true.
Hypothesis ZRG_d_424 : (img_lo <= d_424 /\ d_424 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL8instanceE : (img_lo <= s__ZN6__asanL8instanceE /\ s__ZN6__asanL8instanceE + 0x1000 <=
  img_hi)%Z.
Hypothesis ZIMG : (0x10000 <= img_lo /\ img_lo + (img_hi - img_lo) <= img_top)%Z.
Local Ltac zentry := try lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 zg) _ _ _ _) =>
  replace (Z_to_bv 64 zg) with (Z_to_bv 64 (zg + 0)) by (rewrite Z.add_0_r; reflexivity) end.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Local Ltac zstep ::= zentry; land_align; pcnorm;
  first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK | sym_ro d_424 0xafffff00000fffff%Z ZRO_d_424; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments
_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm_items
  : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= zentry; pcnorm;
  first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK | sym_ro d_424 0xafffff00000fffff%Z ZRO_d_424; sstep8_1 ZCA ZOK ].
Local Ltac amo_step ::= zstep.
Local Ltac if_lit ::= C78_general3And7More.C78_general3.PopPShared.if_lit_of_PopPShared.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.

Section CANSEC1. Context {rc : runConstT}.
(* The facts of the kit definitions that the walk uses: each link gives its build's lemma, or
   the defining equation for populate_ret_eq. *)
Hypothesis azero_frame : forall (W : list (Z * Z)) (m m' : amem) (A n : Z), azero m A n -> munch W m m' -> wmono segs m
  m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n.
Hypothesis fill_frame : forall W m m' A n v, fill_at m A n v -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v.
Hypothesis junk_frame : forall W m m' A n, junk_at m A n -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n.
Hypothesis junk_of_cells : forall m A cs, rw_cells segs m A cs -> junk_at m A (Z.of_nat (cells_size cs)).
Hypothesis m3_cells_frame : forall L m m' W, m3_cells L m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> m3_cells L m'.
Hypothesis m3_cells_inst : forall L m, m3_cells L m ->
  rw_cells segs m (s__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 (al_space_beg L))]
  /\ rw_cells segs m (s__ZN6__asanL8instanceE + 0x28) [C4 (Z_to_bv 64 4294967295)]
  /\ rw_cells segs m (s__ZN6__asanL8instanceE + 0x30) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]
  /\ rw_cells segs m (s__ZN6__asanL8instanceE + 0x38) [C1 (Z_to_bv 8 0)].
Hypothesis size_of_class_pos : forall c, 1 <= c < K_NUM_CLASSES -> 32 <= size_of_class c <= 65536 /\ size_of_class c mod
  32 = 0.
Hypothesis populate_ret_eq : populate_ret = fun (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c req lo : Z)
  (sj : list word) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) =>
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  fp_le RNG RNG' /\
  exists mu' mfa' ncnt sj' (stm' : word),
     (   (au + req * S <= mu /\ mu' = mu)
      \/ ((mu < au + req * S /\ mu' + 64 <= UWIN) /\ mu' = mu + rup (au + req * S - mu) K_USER_MAP
          /\ rw_cells segs m' (RB + mu) [CB (Z.to_nat (mu' - mu)) (repeat (Z_to_bv 8 0) (Z.to_nat (mu' - mu)))]
          /\ fill_at m' (shad (RB + mu)) (shlen (mu' - mu)) 0xfa
          /\ rng RNG' (RB + mu) (mu' - mu) /\ rng RNG' (shad (RB + mu)) (shlen (mu' - mu)) /\ fp_bw RNG'))
  /\ mu <= mu' <= K_FREEARR_OFF /\ mu' mod K_USER_MAP = 0
  /\ ncnt = (mu' - au) / S /\ 0 <= ncnt
  /\ (   (4 * (nf + ncnt) <= mfa /\ mfa' = mfa)
      \/ (mfa < 4 * (nf + ncnt) /\ mfa' = rup (4 * (nf + ncnt)) K_FREEARR_MAP
          /\ fill_at m' (shad (FA + mfa)) (shlen (mfa' - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (mfa' - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (mfa' - mfa)) /\ fp_bw RNG'))
  /\ 4 * (nf + ncnt) <= mfa' <= K_FREEARR_MAX /\ mfa <= mfa' /\ mfa' mod K_FREEARR_MAP = 0
  /\ u32arr segs m' (FA + 4 * nf) (C78_general3And7More.C78_general3.PopPShared.fvals au S (Z.to_nat ncnt))
  /\ junk_at m' (FA + 4 * (nf + ncnt)) (mfa' - 4 * (nf + ncnt))
  /\ st2 = put_cls c (mkAClass mu' (au + ncnt * S) (nf + ncnt) mfa' (c_count r)) st
  /\ munch [(bv_unsigned sp - 512, bv_unsigned sp);
            (RB + mu, RB + mu'); (shad (RB + mu), shad (RB + mu) + shlen (mu' - mu));
            (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
            (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
            (RI + 16, RI + 56); (RI + 68, RI + 69)]%Z m m'
  /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' (RI + 16)
       [C8 (Z_to_bv 64 (nf + ncnt)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 (au + ncnt * S)); C8 (Z_to_bv 64 0);
        C8 (Z_to_bv 64 mu'); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m' (RI + 68) [C1 (Z_to_bv 8 0)]
  /\ u64arr segs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ rw_cells segs m' (al_t L + 2792) [C8 stm']
  /\ azero m' (shad (RB + mu')) (shlen (K_FREEARR_OFF - mu'))
  /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ m3_cells L m'.
Definition ZHPOP_T : Prop := zhb (zhyp 0 (forall RNG R (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state
  -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c req lo : Z) (sj : list word) (stm : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 512 ->
  mem_inv segs m -> tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 s__ZN6__asanL8instanceE -> a1 = Z_to_bv 64 (al_t L + 2768) -> a2 = Z_to_bv 64 c -> a3 = Z_to_bv 64 RI
    -> a4 = Z_to_bv 64 req ->
  m3_cells L m ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (al_t L + 2792) [C8 stm] ->
  rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0 <= req < 2^31 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L)
    4096 -> rng RNG RI 128 ->
  rng RNG (FA + 4 * nf) (mfa - 4 * nf) ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      populate_ret L RNG sp st c req lo sj m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (populate_free_array st c req k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64
            s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm)
              fc None m (seg_rom segs)))).
Hypothesis ZHPOP : ZHPOP_T.
Definition ZH_populate_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c req lo : Z) (sj : list word) (stm : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 512 ->
  mem_inv segs m -> tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 s__ZN6__asanL8instanceE -> a1 = Z_to_bv 64 (al_t L + 2768) -> a2 = Z_to_bv 64 c -> a3 = Z_to_bv 64 RI
    -> a4 = Z_to_bv 64 req ->
  m3_cells L m ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (al_t L + 2792) [C8 stm] ->
  rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0 <= req < 2^31 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L)
    4096 -> rng RNG RI 128 ->
  rng RNG (FA + 4 * nf) (mfa - 4 * nf) ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      populate_ret L RNG sp st c req lo sj m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (populate_free_array st c req k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64
            s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm)
              fc None m (seg_rom segs)) := ZHPOP.

Local Lemma amoD_mod8 : forall a, 0 <= a < 2^64 -> amo_aligned AD (Z_to_bv 64 a) = true -> a mod 8 = 0.
Proof using . ltac2:(PinC.pin_clear []). intros a Ha H. unfold amo_aligned, amo_bytes in H. rewrite unsigned_lit in H by
  lia.
  apply Z.eqb_eq in H. exact H. Qed.
Lemma sx32_small : forall w : word, bv_unsigned w < 2^31 -> sx32 w = w.
Proof using . ltac2:(PinC.pin_clear []).
  intros w Hw. pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R.
  rewrite <- (Z_to_bv_bv_unsigned w). rewrite sx32_lit by lia. reflexivity.
Qed.

Lemma fvals_small_w : forall au S k, 0 <= au -> 0 <= S -> au + Z.of_nat k * S <= 2^32 ->
  Forall (fun w : word => bv_unsigned w < 2^31) (C78_general3And7More.C78_general3.PopPShared.fvals au S k).
Proof using . ltac2:(PinC.pin_clear []).
  intros au S k AU SZ B. unfold C78_general3And7More.C78_general3.PopPShared.fvals. apply Forall_rev. apply Forall_map.
    apply Forall_forall.
    intros j Hj.
  apply in_seq in Hj. rewrite Z.shiftr_div_pow2 by lia.
  assert (J : 0 <= Z.of_nat j * S <= Z.of_nat k * S) by nia.
  rewrite unsigned_lit; [| change (2^4) with 16; Z.div_mod_to_equations; lia]. change (2^4) with 16. Z.div_mod_to_equations; lia.
Qed.

Lemma u32arr_app_w : forall m A ws1 ws2,
  u32arr segs m A ws1 -> u32arr segs m (A + 4 * Z.of_nat (length ws1)) ws2 -> u32arr segs m A (ws1 ++ ws2).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A ws1 ws2 [[B0 [B1 B]] [W0 [W1 W]]] [[C0 [C1 C]] [V0 [V1 V]]].
  rewrite u32s_length in B1. rewrite u32s_length in C1.
  split.
  - split; [exact B0|]. split; [rewrite u32s_app, length_app, !u32s_length; lia|].
    intros i Hi. rewrite u32s_app in Hi |- *. rewrite length_app, !u32s_length in Hi.
    destruct (Nat.lt_ge_cases i (4 * length ws1)) as [LT|GE].
    + rewrite nth_error_app1 by (rewrite u32s_length; exact LT). apply B. rewrite u32s_length. exact LT.
    + rewrite nth_error_app2 by (rewrite u32s_length; exact GE). rewrite u32s_length.
      specialize (C (i - 4 * length ws1)%nat ltac:(rewrite u32s_length; lia)).
      replace (A + 4 * Z.of_nat (length ws1) + Z.of_nat (i - 4 * length ws1)) with (A + Z.of_nat i) in C by lia. exact C.
  - split; [exact W0|]. split; [rewrite length_app; lia|].
    intros i Hi. rewrite length_app in Hi.
    destruct (Z_lt_le_dec i (4 * Z.of_nat (length ws1))) as [LT|GE].
    + apply W. lia.
    + specialize (V (i - 4 * Z.of_nat (length ws1)) ltac:(lia)).
      replace (A + 4 * Z.of_nat (length ws1) + (i - 4 * Z.of_nat (length ws1))) with (A + i) in V by lia. exact V.
Qed.

Lemma u32arr_skipn_w : forall m A ws k, u32arr segs m A ws -> (k <= length ws)%nat ->
  u32arr segs m (A + 4 * Z.of_nat k) (skipn k ws).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A ws k [[B0 [B1 B]] [W0 [W1 W]]] K. rewrite u32s_length in B1.
  split.
  - split; [lia|]. split; [rewrite u32s_length, length_skipn; lia|].
    intros i Hi. rewrite u32s_length, length_skipn in Hi.
    specialize (B (4 * k + i)%nat ltac:(rewrite u32s_length; lia)).
    replace (A + Z.of_nat (4 * k + i)) with (A + 4 * Z.of_nat k + Z.of_nat i) in B by lia. rewrite B.
    rewrite <- (firstn_skipn k ws) at 1. rewrite u32s_app, nth_error_app2 by (rewrite u32s_length, length_firstn; lia).
    rewrite u32s_length, length_firstn. f_equal. lia.
  - split; [lia|]. split; [rewrite length_skipn; lia|].
    intros i Hi. rewrite length_skipn in Hi. specialize (W (4 * Z.of_nat k + i) ltac:(lia)).
    replace (A + (4 * Z.of_nat k + i)) with (A + 4 * Z.of_nat k + i) in W by lia. exact W.
Qed.

Lemma copy_loop_w : forall RNG (d : nat) (i n SRC DST : Z) (src ws0 : list word)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : amem),
  d = Z.to_nat (n - i) ->
  0 <= i < n -> length src = Z.to_nat n -> (n <= Z.of_nat (length ws0))%Z ->
  u32arr segs m SRC src -> Forall (fun w : word => bv_unsigned w < 2^31) src ->
  u32arr segs m DST (firstn (Z.to_nat i) src ++ skipn (Z.to_nat i) ws0) ->
  mem_inv segs m ->
  0 <= SRC -> SRC + 4 * n < 2^47 -> 0 <= DST -> DST + 4 * Z.of_nat (length ws0) < 2^47 ->
  (SRC + 4 * n <= DST \/ DST + 4 * Z.of_nat (length ws0) <= SRC) ->
  (forall k, 0 <= k < n -> rng RNG (SRC + 4 * k) 4) -> rng RNG DST (4 * n) ->
  evtF segs RNG (fun ms' => exists a2' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (DST + 4 * n)) a2' (Z_to_bv 64 (DST + 4 * n)) a4 a5 a6 a7
                    s2 s3 (Z_to_bv 64 (SRC + 4 * n)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (zg + 0x188)) fc
                      None m' (seg_rom segs)
      /\ munch [(DST, DST + 4 * n)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ u32arr segs m' SRC src /\ u32arr segs m' DST (src ++ skipn (Z.to_nat n) ws0))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (DST + 4 * n)) a2 (Z_to_bv 64 (DST + 4 * i)) a4 a5 a6 a7
             s2 s3 (Z_to_bv 64 (SRC + 4 * i)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (zg + 0x174)) fc None m
               (seg_rom segs)).
Proof using segs img_lo img_hi zg s__ZN11__sanitizer9Semaphore4WaitEv d_424 s__ZN11__sanitizer9Semaphore4PostEj
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  d_748 d_752 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN6__asanL8instanceE s____environ azero fill_at junk_at
  m3_cells populate_ret ZCA ZOK ZRO_d_424 ZRG_d_424 ZRG_s__ZN6__asanL8instanceE ZIMG rc azero_frame fill_frame
  junk_frame junk_of_cells m3_cells_frame m3_cells_inst size_of_class_pos populate_ret_eq ZHPOP. ltac2:(PinC.pin_clear
  [@segs; @img_lo; @img_hi; @zg; @s__ZN11__sanitizer9Semaphore4WaitEv; @d_424; @s__ZN11__sanitizer9Semaphore4PostEj;
@s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm;
  @d_748; @d_752; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @s__ZN6__asanL8instanceE; @s____environ; @azero; @fill_at;
  @junk_at; @m3_cells; @populate_ret; @ZCA; @ZOK; @ZRO_d_424; @ZRG_d_424; @ZRG_s__ZN6__asanL8instanceE; @ZIMG; @rc;
  @azero_frame; @fill_frame; @junk_frame; @junk_of_cells; @m3_cells_frame; @m3_cells_inst; @size_of_class_pos;
  @populate_ret_eq; @ZHPOP]).
  intros RNG d. induction d as [|d IH]; intros until m; intros HD I LS LW SRCA SM DSTA MI S0 S1 D0 D1 DJ RS RDS; [lia|].
  pose proof (munch_refl [(DST, DST + 4 * n)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  destruct (nth_error src (Z.to_nat i)) as [w|] eqn:NTH; [| apply nth_error_None in NTH; exfalso; lia].
  pose proof (proj1 (Forall_forall _ _) SM w (nth_error_In _ _ NTH)) as W31. cbv beta in W31.
  assert (LD : length (firstn (Z.to_nat i) src ++ skipn (Z.to_nat i) ws0) = length ws0) by (rewrite length_app, length_firstn, length_skipn; lia).
  pose proof (u32arr_read segs _ _ src i w (wa (SRC + 4 * i)) SRCA NTH ltac:(lia) eq_refl) as RD.
  pose proof (RS i ltac:(lia)) as RS1.
  step. clear RD RS1.
  rewrite (sx32_small w W31).
  pose proof (u32arr_store_ok segs m DST _ i (wa (DST + 4 * i)) DSTA ltac:(rewrite LD; lia) eq_refl) as SOK.
  step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ ?a (le4 ?v)) _) =>
    let E := lazymatch a with wa ?E => E | Z_to_bv _ ?E => E end in
    pose proof (u32arr_write segs m DST _ i v DSTA ltac:(rewrite LD; lia)) as DST2;
    replace (DST + 4 * i)%Z with E in DST2 by lia
  end.
  replace (upd (firstn (Z.to_nat i) src ++ skipn (Z.to_nat i) ws0) (Z.to_nat i) w)
     with (firstn (Z.to_nat (i + 1)) src ++ skipn (Z.to_nat (i + 1)) ws0) in DST2.
  2:{ rewrite upd_firstn_skipn by (rewrite LD; lia).
      rewrite firstn_app, firstn_firstn, Nat.min_id, length_firstn.
      replace (Z.to_nat i - Nat.min (Z.to_nat i) (length src))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
      rewrite skipn_app, length_firstn. replace (Datatypes.S (Z.to_nat i) - Nat.min (Z.to_nat i) (length src))%nat with 1%nat by lia.
      rewrite skipn_skipn. replace (1 + Z.to_nat i)%nat with (Z.to_nat (i + 1)) by lia.
      replace (Z.to_nat (i + 1)) with (Datatypes.S (Z.to_nat i)) at 1 by lia.
      rewrite (firstn_S_snoc _ _ _ NTH), (skipn_all2 (firstn (Z.to_nat i) src)) by (rewrite length_firstn; lia).
      rewrite <- app_assoc. reflexivity. }
  clear DSTA. store_done. try clear SOK.
  zstep. zstep.
  setreg 13 (Z_to_bv 64 (DST + 4 * (i + 1))) ltac:(f_equal; clear; lia).
  setreg 20 (Z_to_bv 64 (SRC + 4 * (i + 1))) ltac:(f_equal; clear; lia).
  step. if_cases K; zify_cond K.
  -
    rewrite ?unsigned_lit in K by lia.
    eapply evtF_mono.
    { eapply (IH (i + 1) n SRC DST src ws0); try eassumption; try lia. }
    cbv beta. intros ms' (a2' & m' & -> & MU2 & WM2 & MI2 & SR3 & DS3).
    eexists _, _. split; [cbv delta [mkR]; reflexivity|].
    split; [eapply munch_trans; [exact MU| exact MU2]|]. split; [eapply wmono_trans; [exact WM| exact WM2]|].
    split; [exact MI2|]. split; [exact SR3| exact DS3].
  -
    rewrite ?unsigned_lit in K by lia. assert (EI : i + 1 = n) by lia.
    apply evtF_done. rewrite EI in DST2 |- *. eexists _, _. split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [assumption|]. rewrite firstn_all2 in DST2 by lia. exact DST2.
Qed.

Definition gftail_post_w (rav sp gp tp s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v : word) (F : bvmap 5 word) (fc
  : bv 32)
    (RI FA CHK n base lo : Z) (fl2 chunks0 : list word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (stn' : word) m',
    ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
             F (ret_pc rav) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 128, bv_unsigned sp); (RI, RI + 8); (RI + 72, RI + 80); (CHK, CHK + 4 * n)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' RI [C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m' (RI + 72) [C8 stn']
    /\ u32arr segs m' FA fl2
    /\ u32arr segs m' CHK (skipn (Z.to_nat base) fl2 ++ skipn (Z.to_nat n) chunks0).

Lemma gf_tail_w : forall RNG (rav sp gp tp s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v : word)
    (rax t0 t1 t2 s1x a0x a1x a2x a6 a7 s2x s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (RI FA CHK n base lo : Z) (fl2 chunks0 : list word) (stn : word) (fr0 : list byte),
  stk segs m lo (bv_unsigned sp + -128) -> ATOP <= lo -> lo <= bv_unsigned sp - 128 -> mem_inv segs m ->
  rw_cells segs m (bv_unsigned sp + -128)
     [CB 24 fr0; C8 s11v; C8 s10v; C8 s9v; C8 s8v; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  rw_cells segs m RI [C8 (Z_to_bv 64 1152921504606846976)] ->
  rw_cells segs m (RI + 72) [C8 stn] ->
  u32arr segs m FA fl2 -> length fl2 = Z.to_nat (base + n) -> Forall (fun w : word => bv_unsigned w < 2^31) fl2 ->
  u32arr segs m CHK chunks0 -> length chunks0 = 16%nat ->
  amo_aligned AD (Z_to_bv 64 RI) = true ->
  0 <= base -> 1 <= n <= 16 ->
  0x10007fff8000 <= FA -> FA + 4 * (base + n) <= ATOP -> 4096 <= CHK -> CHK + 64 <= ATOP -> (FA + 4 * (base + n) <= CHK \/ CHK + 64 <= FA) ->
  0x10007fff8000 <= RI -> RI + 128 <= ATOP -> (RI + 128 <= CHK \/ CHK + 64 <= RI) -> (RI + 128 <= FA \/ FA + 4 * (base + n) <= RI) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG RI 128 -> (forall k, 0 <= k < base + n
    -> rng RNG (FA + 4 * k) 4) -> rng RNG CHK 64 ->
  evtF segs RNG (gftail_post_w rav sp gp tp s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v F fc RI FA CHK n base lo
    fl2 chunks0 m)
    (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -128)) gp tp t0 t1 t2 (Z_to_bv 64 RI) s1x a0x a1x a2x (Z_to_bv 64 CHK) (Z_to_bv 64 n) (Z_to_bv 64 base) a6 a7
             s2x (Z_to_bv 64 2305843009213693952) (Z_to_bv 64 FA) s5x s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
        F (Z_to_bv 64 (zg + 0x164)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi zg s__ZN11__sanitizer9Semaphore4WaitEv d_424 s__ZN11__sanitizer9Semaphore4PostEj
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  d_748 d_752 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN6__asanL8instanceE s____environ azero fill_at junk_at
  m3_cells populate_ret ZCA ZOK ZRO_d_424 ZRG_d_424 ZRG_s__ZN6__asanL8instanceE ZIMG rc azero_frame fill_frame
  junk_frame junk_of_cells m3_cells_frame m3_cells_inst size_of_class_pos populate_ret_eq ZHPOP. ltac2:(PinC.pin_clear
  [@segs; @img_lo; @img_hi; @zg; @s__ZN11__sanitizer9Semaphore4WaitEv; @d_424; @s__ZN11__sanitizer9Semaphore4PostEj;
@s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm;
  @d_748; @d_752; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @s__ZN6__asanL8instanceE; @s____environ; @azero; @fill_at;
  @junk_at; @m3_cells; @populate_ret; @ZCA; @ZOK; @ZRO_d_424; @ZRG_d_424; @ZRG_s__ZN6__asanL8instanceE; @ZIMG; @rc;
  @azero_frame; @fill_frame; @junk_frame; @junk_of_cells; @m3_cells_frame; @m3_cells_inst; @size_of_class_pos;
  @populate_ret_eq; @ZHPOP]).
  intros until fr0. intros ST CEIL LO MI FR MTX STN FL LFL FL31 CH LCH AMO B0 N FA0 FA1 CH0 CH1 DJ RI0 RI1 DJ2 DJ3 RIMG RSTK RRI RFA RCH.
  unfold AIMG_HI in *. word_range sp SPR.
  assert (RIM : RI mod 8 = 0) by (apply (amoD_mod8 RI); [lia | exact AMO]).
  pose proof (munch_refl [(bv_unsigned sp - 128, bv_unsigned sp); (RI, RI + 8); (RI + 72, RI + 80); (CHK, CHK + 4 * n)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  zstep. zstep. zstep. zstep.
  setreg 11 (Z_to_bv 64 (CHK + 4 * n)) ltac:(rewrite Z.shiftl_mul_pow2 by (clear; lia); f_equal; clear; lia).
  setreg 20 (Z_to_bv 64 (FA + 4 * Z.of_nat (Z.to_nat base) + 4 * 0)) ltac:(rewrite Z.shiftl_mul_pow2 by (clear; lia); f_equal; clear -B0; lia).
  setreg 13 (Z_to_bv 64 (CHK + 4 * 0)) ltac:(f_equal; clear; lia).
  pose proof (u32arr_skipn_w m FA fl2 (Z.to_nat base) FL ltac:(rewrite LFL; clear -B0 N; lia)) as SRCA.
  eapply evtF_cut.
  { eapply (copy_loop_w RNG _ 0 n (FA + 4 * Z.of_nat (Z.to_nat base)) CHK (skipn (Z.to_nat base) fl2) chunks0); try
    reflexivity.
    - clear -N; lia.
    - rewrite length_skipn, LFL. clear -B0 N; lia.
    - rewrite LCH. clear -N; lia.
    - exact SRCA.
    - apply Forall_forall. intros w Hw. apply (proj1 (Forall_forall _ _) FL31 w). rewrite <- (firstn_skipn (Z.to_nat base) fl2). apply in_or_app. right. exact Hw.
    - cbn [Z.to_nat firstn skipn app]. exact CH.
    - exact MI.
    - clear -FA0 B0; lia.
    - clear -FA1 B0 N; lia.
    - clear -CH0; lia.
    - rewrite LCH; clear -CH1; lia.
    - rewrite LCH. clear -DJ B0 N; lia.
    - intros kk Hkk. replace (FA + 4 * Z.of_nat (Z.to_nat base) + 4 * kk) with (FA + 4 * (base + kk)) by (clear -B0; lia). apply RFA. clear -B0 Hkk; lia.
    - eapply rng_sub'; [exact RCH|]. clear -N; lia. }
  cbv beta. intros ms' (a2' & m2 & -> & MU2 & WM2 & MI2 & SR2 & CH2).
  xport FR MU2 WM2 ltac:(clear -SPR CEIL LO CH0 CH1 N; lia).
  xport MTX MU2 WM2 ltac:(clear -DJ2 N; lia).
  xport STN MU2 WM2 ltac:(clear -DJ2 N; lia).
  xport FL MU2 WM2 ltac:(rewrite LFL; clear -DJ N B0; lia).
  pose proof (stk_transport_disjoint segs _ m m2 _ _ ST MU2 WM2 ltac:(cbn [disjoint_from]; clear -SPR CEIL LO CH0 CH1 N;
    lia)) as ST2.
  clear ST MI SRCA.
  assert (MUF : munch [(bv_unsigned sp - 128, bv_unsigned sp); (RI, RI + 8); (RI + 72, RI + 80); (CHK, CHK + 4 * n)]%Z m m2).
  { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  clear MU MU2.
  step. zstep.
  snapshot [(RI, RI + 8); (RI + 72, RI + 80)]%Z MUb WMb.
  box CH2. box FL. clear SR2.
  step.
  step.
  step.
  do 7 zstep. step. do 5 zstep.
  step.
  zstep. zstep. step. if_lit.
  zstep. step. if_lit.
  do 7 zstep. step. if_lit.
  zstep.
  step. if_lit.
  zstep.
  step. if_lit.
  step. if_lit.
  step. if_lit.
  step.
  do 15 step.
  carry CH2 MUb WMb ltac:(rewrite length_app, !length_skipn, LFL, LCH; clear -DJ2 N B0; lia).
  carry FL MUb WMb ltac:(rewrite LFL; clear -DJ3 N B0; lia).
  lazymatch goal with FRM : rw_cells segs ?mm (bv_unsigned sp + -128) _, STK : stk segs _ lo _ |- _ => release_frame FRM
    STK (bv_unsigned sp) end.
  apply evtF_done. unfold gftail_post_w.
  do 16 eexists. split; [cbv delta [mkR]; reflexivity|].
  split; [exact MUF|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [exact MTX|]. split; [exact STN|]. split; [exact FL|].
  exact CH2.
Qed.

Definition gfa_tree_w {R} (st1 : astate) (c n : Z) (k : astate -> bool -> AM R) (KK : astate -> AM R) : AM R :=
  if n <=? c_num_freed (get_cls st1 c)
  then (if c_num_freed (get_cls st1 c) <? n then aundef_ (UCheck 229) (k st1 false) else KK st1)
  else populate_free_array st1 c (n - c_num_freed (get_cls st1 c))
    (fun st2 ok => if ok then (if c_num_freed (get_cls st2 c) <? n then aundef_ (UCheck 229) (k st2 false) else KK st2)
                   else k st2 false).

Definition getfrom_ret_w (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c n CHK lo : Z) (fl chunks0 : list
  word) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  fp_le RNG RNG' /\
  exists mu' mfa' ncnt sj' (stm' stn' : word),
  let nf2 := nf + ncnt in let au2 := au + ncnt * S in
     (   mu' = mu
      \/ (nf < n /\ (mu < au + (n - nf) * S /\ mu' + 64 <= UWIN) /\ mu' = mu + rup (au + (n - nf) * S - mu) K_USER_MAP
          /\ rw_cells segs m' (RB + mu) [CB (Z.to_nat (mu' - mu)) (repeat (Z_to_bv 8 0) (Z.to_nat (mu' - mu)))]
          /\ fill_at m' (shad (RB + mu)) (shlen (mu' - mu)) 0xfa
          /\ rng RNG' (RB + mu) (mu' - mu) /\ rng RNG' (shad (RB + mu)) (shlen (mu' - mu)) /\ fp_bw RNG'))
  /\ mu <= mu' <= K_FREEARR_OFF /\ mu' mod K_USER_MAP = 0
  /\ ((n <= nf /\ ncnt = 0) \/ (nf < n /\ ncnt = (mu' - au) / S)) /\ 0 <= ncnt /\ au2 <= mu'
  /\ (   mfa' = mfa
      \/ (mfa < 4 * nf2 /\ mfa' = rup (4 * nf2) K_FREEARR_MAP
          /\ fill_at m' (shad (FA + mfa)) (shlen (mfa' - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (mfa' - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (mfa' - mfa)) /\ fp_bw RNG'))
  /\ 4 * nf2 <= mfa' <= K_FREEARR_MAX /\ mfa <= mfa' /\ mfa' mod K_FREEARR_MAP = 0
  /\ n <= nf2
  /\ u32arr segs m' FA (fl ++ C78_general3And7More.C78_general3.PopPShared.fvals au S (Z.to_nat ncnt))
  /\ junk_at m' (FA + 4 * nf2) (mfa' - 4 * nf2)
  /\ get_cls st2 c = mkAClass mu' au2 nf2 mfa' (c_count r)
  /\ (st2 = st \/ st2 = put_cls c (get_cls st2 c) st)
  /\ munch [(bv_unsigned sp - 640, bv_unsigned sp);
            (RB + mu, RB + mu'); (shad (RB + mu), shad (RB + mu) + shlen (mu' - mu));
            (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
            (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
            (RI, RI + 8); (RI + 16, RI + 56); (RI + 68, RI + 69); (RI + 72, RI + 80);
            (CHK, CHK + 4 * n)]%Z m m'
  /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' RI [C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m' (RI + 16)
       [C8 (Z_to_bv 64 (nf2 - n)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 au2); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu'); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m' (RI + 68) [C1 (Z_to_bv 8 0)]
  /\ rw_cells segs m' (RI + 72) [C8 stn']
  /\ u64arr segs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ rw_cells segs m' (al_t L + 2792) [C8 stm']
  /\ u32arr segs m' CHK (skipn (Z.to_nat (nf2 - n)) (fl ++ C78_general3And7More.C78_general3.PopPShared.fvals au S
    (Z.to_nat ncnt)) ++ skipn
    (Z.to_nat n)
    chunks0)
  /\ azero m' (shad (RB + mu')) (shlen (K_FREEARR_OFF - mu'))
  /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ m3_cells L m'.

Lemma getfrom_w : forall RNG {R} (k : astate -> bool -> AM R) (KK : astate -> AM R) (Q : R -> footprint -> machine_state
  -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c n CHK lo : Z) (sj fl chunks0 : list word) (stm stn : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 640 ->
  mem_inv segs m -> tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 s__ZN6__asanL8instanceE -> a1 = Z_to_bv 64 (al_t L + 2768) -> a2 = Z_to_bv 64 c -> a3 = Z_to_bv 64 CHK
    -> a4 = Z_to_bv 64 n ->
  m3_cells L m ->
  rw_cells segs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (RI + 72) [C8 stn] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (al_t L + 2792) [C8 stm] ->
  u32arr segs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  u32arr segs m CHK chunks0 -> length chunks0 = 16%nat ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES -> 1 <= n <= 16 ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  al_t L + 208 <= CHK -> CHK + 64 <= al_t L + 2768 ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L)
    4096 -> rng RNG RI 128 ->
  rng RNG FA mfa ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      getfrom_ret_w L RNG sp st c n CHK lo fl chunks0 m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (KK st2)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (gfa_tree_w st c n k KK)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 zg) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi zg s__ZN11__sanitizer9Semaphore4WaitEv d_424 s__ZN11__sanitizer9Semaphore4PostEj
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm
  d_748 d_752 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN6__asanL8instanceE s____environ azero fill_at junk_at
  m3_cells populate_ret ZCA ZOK ZRO_d_424 ZRG_d_424 ZRG_s__ZN6__asanL8instanceE ZIMG rc azero_frame fill_frame
  junk_frame junk_of_cells m3_cells_frame m3_cells_inst size_of_class_pos populate_ret_eq ZHPOP. ltac2:(PinC.pin_clear
  [@segs; @img_lo; @img_hi; @zg; @s__ZN11__sanitizer9Semaphore4WaitEv; @d_424; @s__ZN11__sanitizer9Semaphore4PostEj;
@s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17PopulateFreeArrayEPNS_14AllocatorStatsEmPNS5_10RegionInfoEm;
  @d_748; @d_752; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @s__ZN6__asanL8instanceE; @s____environ; @azero; @fill_at;
  @junk_at; @m3_cells; @populate_ret; @ZCA; @ZOK; @ZRO_d_424; @ZRG_d_424; @ZRG_s__ZN6__asanL8instanceE; @ZIMG; @rc;
  @azero_frame; @fill_frame; @junk_frame; @junk_of_cells; @m3_cells_frame; @m3_cells_inst; @size_of_class_pos;
  @populate_ret_eq; @ZHPOP]).
  intros until fj. cbv zeta.
  intros ST CEIL LO MI TP -> -> -> -> -> MC MTX REG EXH STN STATS LSJ STM FL LFL FL31 FJ CH LCH AZU AZF SBE HC N MU MUX MUM AUM NF NFA MFA MFAM
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP CHK0 CHK1 RIMG RSTK RCTX RT RRI RFA CXI TIC KONT. band_lin.
  pose proof T0 as TB. unfold sclr, KLS in TB.
  box TCX. box SCX. box TSP.
  destruct (m3_cells_inst L m MC) as (ISB & IREL & ISE & IPRE).
  unfold AIMG_HI, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  pose proof (size_of_class_pos c ltac:(unfold K_NUM_CLASSES; exact HC)) as [SZ SZ32].
  set (S := size_of_class c) in *.
  set (mu := c_mapped_user (get_cls st c)) in *. set (au := c_allocated_user (get_cls st c)) in *.
  set (nf := c_num_freed (get_cls st c)) in *. set (mfa := c_mapped_free_array (get_cls st c)) in *.
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (RBE : aregion L c = al_space_beg L + c * 4294967296) by (unfold aregion, K_REGION; change (2^32) with 4294967296; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp - 640, bv_unsigned sp)]%Z m) as MUN.
  pose proof (wmono_refl segs m) as WM.
  rewrite RBE in AZU. rewrite FAE in FL, FJ, AZF, RFA.
  NodesAAndSysStepF.SysStepF.iprefix.
  carve_frame 128%nat ST.
  snapshot [(bv_unsigned sp - 128, bv_unsigned sp)]%Z MUp WMp.
  box MTX. box REG. box EXH. box STN. box STATS. box STM. box FL. box FJ. box CH.
  box ISB. box IREL. box ISE. box IPRE.
  do 14 step.
  carry MTX MUp WMp ltac:(clear -SPR CEIL LO SP1 SP2 HC RIE; lia).
  carry REG MUp WMp ltac:(clear -SPR CEIL LO SP1 SP2 HC RIE; lia).
  carry EXH MUp WMp ltac:(clear -SPR CEIL LO SP1 SP2 HC RIE; lia).
  carry STN MUp WMp ltac:(clear -SPR CEIL LO SP1 SP2 HC RIE; lia).
  carry STATS MUp WMp ltac:(rewrite LSJ; clear -SPR CEIL LO T0 T1 TIC TB; lia).
  carry STM MUp WMp ltac:(clear -SPR CEIL LO T0 T1 TIC TB; lia).
  carry FL MUp WMp ltac:(rewrite LFL; clear -SPR CEIL LO SP1 SP2 HC NF MFA; lia).
  carry FJ MUp WMp ltac:(clear -SPR CEIL LO SP1 SP2 HC NF MFA; lia).
  carry CH MUp WMp ltac:(rewrite LCH; clear -SPR CEIL LO T0 T1 CHK0 CHK1 TIC TB; lia).
  carry ISB MUp WMp ltac:(clear -SPR CEIL LO ZRG_s__ZN6__asanL8instanceE ZIMG; lia).
  carry IREL MUp WMp ltac:(clear -SPR CEIL LO ZRG_s__ZN6__asanL8instanceE ZIMG; lia). carry ISE MUp WMp ltac:(clear -SPR
    CEIL LO ZRG_s__ZN6__asanL8instanceE ZIMG; lia). carry IPRE MUp WMp ltac:(clear -SPR CEIL LO
    ZRG_s__ZN6__asanL8instanceE ZIMG; lia).
  clear MUp WMp.
  step. step. step.
  step. step.
  do 9 zstep.
  do 4 zstep.
  setreg 8 (Z_to_bv 64 (aregion_info L c)) ltac:(rewrite RIE; apply Z_to_bv_eqm; rewrite ?Z.shiftl_mul_pow2 by (clear; lia); clear; Z.div_mod_to_equations; lia).
  setreg 20 (Z_to_bv 64 (al_space_beg L + c * 4294967296 + 3758096384)) ltac:(apply Z_to_bv_eqm; rewrite ?Z.shiftl_mul_pow2 by (clear; lia); clear; Z.div_mod_to_equations; lia).
  step.
  do 5 zstep.
  zstep. step. if_lit.
  zstep. zstep.
  assert (AMO : amo_aligned AD (Z_to_bv 64 (aregion_info L c)) = true)
    by (apply amo_alignedD_intro; [rewrite RIE; clear -SP1 SP2 HC; lia| rewrite RIE; clear -SP3; Z.div_mod_to_equations; lia]).
  assert (RIM : aregion_info L c mod 8 = 0) by (rewrite RIE; clear -SP3; Z.div_mod_to_equations; lia).
  assert (RIR : 0 <= aregion_info L c < 2^64) by (rewrite RIE; clear -SP1 SP2 HC; lia).
  zstep.
  step. if_lit.
  box MUN. snapshot [(aregion_info L c, aregion_info L c + 8)]%Z MUl WMl.
  box CH. box STATS. box STM.
  zstep.
  carry CH MUl WMl ltac:(rewrite LCH; ub TSP; clear -T0 T1 SP1 SP2 HC RIE CHK0 CHK1 Y TIC TB; lia).
  carry STATS MUl WMl ltac:(rewrite LSJ; ub TSP; clear -T0 T1 SP1 SP2 HC RIE Y TIC TB; lia).
  carry STM MUl WMl ltac:(ub TSP; clear -T0 T1 SP1 SP2 HC RIE Y TIC TB; lia).
  step. if_lit.
  step. if_lit.
  unbox MUN.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
    assert (MU01 : munch [(bv_unsigned sp - 640, bv_unsigned sp); (aregion_info L c, aregion_info L c + 8)]%Z m m1)
      by (eapply munch_trans; [eapply munch_weaken; [| exact MUN] | eapply munch_weaken; [| exact MUl]]; unfold sub_fp; cbn [outside]; clear; intros x Hx; lia)
  end.
  rename WM into WM01. clear MUN MUl WMl.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
    assert (AZU1 : azero m1 (shad (al_space_beg L + c * 4294967296 + mu)) (shlen (3758096384 - mu)));
    [ eapply azero_frame; [exact AZU | exact MU01 | exact WM01 |]; intros _; cbn [disjoint_from];
      rewrite shad_div, shlen_div; unfold ASHOFF; clear -SPR CEIL LO SP1 SP2 HC MU MUX RIE; Z.div_mod_to_equations; lia |];
    assert (AZF1 : azero m1 (shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)) (shlen (536870912 - mfa)));
    [ eapply azero_frame; [exact AZF | exact MU01 | exact WM01 |]; intros _; cbn [disjoint_from];
      rewrite shad_div, shlen_div; unfold ASHOFF; clear -SPR CEIL LO SP1 SP2 HC MFA NF RIE; Z.div_mod_to_equations; lia |];
    assert (MC1 : m3_cells L m1);
    [ eapply m3_cells_frame; [exact MC | exact MU01 | exact WM01 |]; ub SCX; unfold AIMG_HI, AIMG_LO;
      do 2 (apply Forall_cons; [cbn [fst snd]; clear -SPR CEIL LO CX0 CX1 SP1 SP2 HC RIE Y CXI; lia |]); apply Forall_nil |]
  end.
  clear AZU AZF.
  box MU01.
  step.
  step. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by (clear -NF NFA MU MUX N; lia).
  all: cycle 1.
  {
    zstep.
    snapshot [(aregion_info L c + 16, aregion_info L c + 56)]%Z MUr WMr.
    box CH. box STATS. box STM.
    step.
    carry CH MUr WMr ltac:(rewrite LCH; ub TSP; clear -T0 T1 SP1 SP2 HC RIE CHK0 CHK1 Y TIC TB; lia).
    carry STATS MUr WMr ltac:(rewrite LSJ; ub TSP; clear -T0 T1 SP1 SP2 HC RIE Y TIC TB; lia).
    carry STM MUr WMr ltac:(ub TSP; clear -T0 T1 SP1 SP2 HC RIE Y TIC TB; lia).
    step. if_cases KN; zify_cond KN. { exfalso. clear -KN N. rewrite ?unsigned_lit in KN by lia. lia. }
    unbox MU01.
    eapply evtF_cut.
    { eapply (gf_tail_w RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) with (lo := lo) (base := nf - n) (fl2 :=
      fl) (chunks0 := chunks0);
      try lazymatch goal with
       | |- stk _ _ _ _ => exact ST
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- mem_inv _ _ => assumption
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR
       | |- rw_cells _ _ (aregion_info _ _) _ => exact MTX
       | |- rw_cells _ _ (aregion_info _ _ + 72) _ => exact STN
       | |- u32arr _ _ CHK _ => exact CH
       | |- u32arr _ _ _ _ => exact FL
       | |- Forall _ _ => exact FL31
       | |- amo_aligned _ _ = true => exact AMO
       | |- length _ = _ => first [exact LCH | rewrite LFL; clear -KP N; lia]
       | |- rng _ img_lo (img_hi - img_lo) => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => exact RRI
       | |- rng _ CHK _ => eapply rng_sub'; [exact RT|]; clear -CHK0 CHK1 N; lia
       | |- forall _, _ => intros kk Hkk; eapply rng_sub'; [exact RFA|]; clear -KP N NF MFA Hkk; lia
       | |- _ <= CHK \/ _ => ub TSP; clear -Y T0 T1 SP1 SP2 HC KP N NF MFA RIE CHK0 CHK1 TIC TB; destruct Y as [Y|Y]; [right; lia| left; lia]
       | |- _ \/ _ => right; clear -SP1 SP2 HC KP N NF MFA RIE; lia
       end;
      atop_facts; clear -SPR CEIL LO KP N NF MFA SP1 SP2 HC RIE T0 T1 CHK0 CHK1 TIC TB; lia. }
    cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & stn' & m3 & -> & MU3 & WM3 & MI3 & ST3 & MTX3 & STN3 & FL3 & CH3).
    lazymatch type of MUr with munch _ ?m1 ?m2 =>
    assert (MU13 : munch [(bv_unsigned sp - 128, bv_unsigned sp); (aregion_info L c, aregion_info L c + 8); (aregion_info L c + 16, aregion_info L c + 56);
                          (aregion_info L c + 72, aregion_info L c + 80); (CHK, CHK + 4 * n)]%Z m1 m3)
      by (eapply munch_trans; [eapply munch_weaken; [| exact MUr] | eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; clear; intros x Hx; lia)
    end.
    pose proof (wmono_trans _ _ _ _ WMr WM3) as WM13. clear MUr WMr.
    xport REG MU3 WM3 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N Y TIC TB; lia).
    xport EXH MU3 WM3 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N Y TIC TB; lia).
    xport STATS MU3 WM3 ltac:(rewrite LSJ; ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N Y TIC TB; lia).
    xport STM MU3 WM3 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N Y TIC TB; lia).
    xport FJ MU3 WM3 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N NF MFA Y TIC TB; lia).
    apply evtF_done. unfold gfa_tree_w. fold nf.
    replace (n <=? nf) with true by (symmetry; apply Z.leb_le; exact KP).
    replace (nf <? n) with false by (symmetry; apply Z.ltb_ge; exact KP).
    eapply KONT.
    unfold getfrom_ret_w, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP. cbv zeta. fold S mu au nf mfa.
      rewrite FAE, RBE.
    split; [apply fp_le_refl|].
    exists mu, mfa, 0, sj, stm, stn'.
    replace (nf + 0) with nf by (clear; lia). replace (au + 0 * S) with au by (clear; lia).
    split; [left; reflexivity|]. split; [clear -MU MUX; lia|]. split; [exact MUM|].
    split; [left; split; [exact KP| reflexivity]|]. split; [clear; lia|]. split; [clear -MU; lia|].
    split; [left; reflexivity|]. split; [clear -MFA; lia|]. split; [clear; lia|]. split; [exact MFAM|]. split; [exact KP|].
    split; [cbn [Z.to_nat C78_general3And7More.C78_general3.PopPShared.fvals seq map rev]; rewrite app_nil_r; exact
      FL3|].
    split; [pose proof (junk_of_cells _ _ _ FJ) as FJ'; cbn [cells_size csize] in FJ'; rewrite Nat.add_0_r, Z2Nat.id in
      FJ' by (clear -MFA NF; lia); exact FJ'|].
    split; [symmetry; apply aclass_eta0|| (destruct (get_cls st c); reflexivity)|].
    split; [left; reflexivity|].
    split. { eapply munch_trans; [eapply munch_weaken; [| exact MU01] | eapply munch_weaken; [| exact MU13]]; unfold sub_fp; cbn [outside]; clear -N MFA NF; intros x Hx; lia. }
    split; [eapply wmono_trans; [exact WM01| exact WM3]|]. split; [exact MI3|]. split; [exact ST3|].
    split; [exact MTX3|]. split; [exact REG|]. split; [exact EXH|]. split; [exact STN3|]. split; [exact STATS|]. split; [exact LSJ|]. split; [exact STM|].
    split; [cbn [Z.to_nat C78_general3And7More.C78_general3.PopPShared.fvals seq map rev]; rewrite app_nil_r; replace
      (nf - n) with (nf - n)
      by reflexivity;
      exact CH3|].
    split. { eapply azero_frame; [exact AZU1 | exact MU13 | exact WM13 |]. intros _; cbn [disjoint_from].
             rewrite shad_div, shlen_div; unfold ASHOFF; ub TSP; clear -SPR CEIL LO SP1 SP2 HC MU MUX RIE T0 T1 CHK0 CHK1 N Y TIC TB; Z.div_mod_to_equations; lia. }
    split. { eapply azero_frame; [exact AZF1 | exact MU13 | exact WM13 |]. intros _; cbn [disjoint_from].
             rewrite shad_div, shlen_div; unfold ASHOFF; ub TSP; clear -SPR CEIL LO SP1 SP2 HC MFA NF RIE T0 T1 CHK0 CHK1 N Y TIC TB; Z.div_mod_to_equations; lia. }
    eapply m3_cells_frame; [exact MC1 | exact MU13 | exact WM13 |]. ub SCX; ub TCX; unfold AIMG_HI, AIMG_LO.
    do 5 (apply Forall_cons; [cbn [fst snd]; clear -SPR CEIL LO CX0 CX1 SP1 SP2 HC RIE T0 T1 TIC CHK0 CHK1 N Y Y0 CXI TB; with_band CX0 ltac:(lia) |]). apply Forall_nil. }
  step. step. step. zstep. step. step.
  step.
  apply evtF_done. unfold gfa_tree_w. fold nf.
  replace (n <=? nf) with false by (symmetry; apply Z.leb_gt; exact KP).
  unbox MU01. name_sp sp (-128).
  eapply ZH_populate_spec with (lo := lo) (L := L);
  try lazymatch goal with
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- AIMG_HI <= al_ctx _ => assumption
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => rewrite Hsp; exact ST
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => rewrite Hsp; clear -LO; lia
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => exact MC1
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => exact EXH
       | |- rw_cells _ _ (afreearr _ _ + _) _ => rewrite FAE; exact FJ
       | |- rw_cells _ _ (al_t _ + 2792) _ => exact STM
       | |- u64arr _ _ _ _ => exact STATS
       | |- length _ = _ => exact LSJ
       | |- azero _ (shad (aregion _ _ + _)) _ => rewrite RBE; exact AZU1
       | |- azero _ (shad (afreearr _ _ + _)) _ => rewrite FAE; exact AZF1
       | |- a_space_beg _ = _ => exact SBE
       | |- rng _ img_lo (img_hi - img_lo) => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => rewrite Hsp; solve_rng
       | |- rng _ (aregion_info _ _) _ => exact RRI
       | |- rng _ (afreearr _ _ + _) _ => rewrite FAE; eapply rng_sub'; [exact RFA|]; clear -NF MFA; lia
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => first [reflexivity | exact TP | f_equal; clear; lia]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       end.
  all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
            clear KONT; fold S mu au nf mfa; first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM N KP HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC CXI TB; lia]).
  intros st2 RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' PR.
  rewrite populate_ret_eq in PR. unfold K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP in PR. cbv beta zeta in
    PR. fold S mu au nf mfa in PR. rewrite FAE, RBE in PR.
  destruct PR as (FPLE & mu' & mfa' & ncnt & sj' & stm' & UD & MUB & MUM' & NCE & NC0 & FD & NEWB & NEWM & NEWMOD & AR & JR & ST2E
                  & MU2 & WM2 & MI2 & ST2 & REG2 & EXH2 & STATS2 & LSJ2 & STM2 & AZU2 & AZF2 & MC2).
  box UD. box FD. unname_sp.
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RCTX.
  apply (rng_fp_le _ _ _ _ FPLE) in RT. apply (rng_fp_le _ _ _ _ FPLE) in RRI. apply (rng_fp_le _ _ _ _ FPLE) in RFA.
  assert (GC2 : get_cls st2 c = mkAClass mu' (au + ncnt * S) (nf + ncnt) mfa' (c_count (get_cls st c))) by (rewrite ST2E; apply get_cls_put_cls_eq).
  assert (NCS : au + ncnt * S <= mu' /\ 0 <= ncnt * S).
  { split; [| clear -NC0 SZ; nia]. pose proof NCE as E. clear -E MUB MU NC0 SZ. subst ncnt. Z.div_mod_to_equations. nia. }
  destruct NCS as [NCS1 NCS2].
  assert (SHF : shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) + shlen (mfa' - mfa) <= 0x10007fff8000
                /\ shad (al_space_beg L + c * 4294967296 + mu) + shlen (mu' - mu) <= 0x10007fff8000
                /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)
                /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + mu)).
  { rewrite !shad_div, !shlen_div. unfold ASHOFF. clear -SP1 SP2 HC MU MUB MFA NF NEWB NEWM. Z.div_mod_to_equations. lia. }
  destruct SHF as (SHF1 & SHF2 & SHF3 & SHF4).
  xport FR MU2 WM2 ltac:(clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 MU MUB NF MFA NEWB NEWM SHF1 SHF2 TIC TB SHF3 SHF4; lia).
  xport MTX MU2 WM2 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 MU MUB NF MFA NEWB NEWM SHF1 SHF2 Y TIC TB SHF3 SHF4; lia).
  xport STN MU2 WM2 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 MU MUB NF MFA NEWB NEWM SHF1 SHF2 Y TIC TB SHF3 SHF4; lia).
  xport CH MU2 WM2 ltac:(rewrite LCH; ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 MU MUB NF MFA NEWB NEWM SHF1 SHF2 CHK0 CHK1 Y TIC TB SHF3 SHF4; lia).
  xport FL MU2 WM2 ltac:(rewrite LFL; ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 MU MUB NF MFA NEWB NEWM SHF1 SHF2 Y TIC TB SHF3 SHF4; lia).
  clear ST MI REG EXH STATS STM FJ MC1 AZU1 AZF1 ISB IREL ISE IPRE.
  pose proof (u32arr_app_w _ _ _ _ FL ltac:(rewrite LFL, Z2Nat.id by (clear -NF; lia); exact AR)) as FL2.
  assert (LFL2 : length (fl ++ C78_general3And7More.C78_general3.PopPShared.fvals au S (Z.to_nat ncnt)) = Z.to_nat (nf +
    ncnt)) by (rewrite
    length_app,
    fvals_length, LFL; clear -NF NC0; lia).
  assert (FL231 : Forall (fun w : word => bv_unsigned w < 2^31) (fl ++
    C78_general3And7More.C78_general3.PopPShared.fvals au S (Z.to_nat
    ncnt))).
  { apply Forall_app. split; [exact FL31|]. apply fvals_small_w; [clear -MU; lia | clear -SZ; lia |]. rewrite Z2Nat.id
    by (clear -NC0; lia). clear -NCS1 MUB; lia. }
  NodesAAndSysStepF.SysStepF.iprefix. ret_norm.
  step. if_lit.
  step. step.
  step. if_cases KQ; zify_cond KQ; rewrite ?unsigned_lit in KQ by (clear -NF NC0 N MFA NEWB; lia).
  {
    apply evtF_done. rewrite GC2. cbn [c_num_freed].
    replace (nf + ncnt <? n) with true by (symmetry; apply Z.ltb_lt; exact KQ).
    rewrite aembed_aundef_. apply implF_ret_unr. }
  step. zstep.
  snapshot [(aregion_info L c + 16, aregion_info L c + 56)]%Z MUr WMr.
  box CH. box STATS2. box STM2. box FL2. clear FL AR.
  step.
  carry CH MUr WMr ltac:(rewrite LCH; ub TSP; clear -T0 T1 SP1 SP2 HC RIE CHK0 CHK1 Y TIC TB; lia).
  carry STATS2 MUr WMr ltac:(rewrite LSJ2; ub TSP; clear -T0 T1 SP1 SP2 HC RIE Y TIC TB; lia).
  carry STM2 MUr WMr ltac:(ub TSP; clear -T0 T1 SP1 SP2 HC RIE Y TIC TB; lia).
  carry FL2 MUr WMr ltac:(rewrite LFL2; clear -SP1 SP2 HC RIE NF NC0 MFA NEWB; lia).
  step. step.
  eapply evtF_cut.
  { eapply (gf_tail_w RNG' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) with (lo := lo) (base := nf + ncnt - n)
    (fl2 := fl ++ C78_general3And7More.C78_general3.PopPShared.fvals au S (Z.to_nat ncnt)) (chunks0 := chunks0);
    try lazymatch goal with
       | |- stk _ _ _ _ => exact ST2
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- mem_inv _ _ => assumption
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR
       | |- rw_cells _ _ (aregion_info _ _) _ => exact MTX
       | |- rw_cells _ _ (aregion_info _ _ + 72) _ => exact STN
       | |- u32arr _ _ CHK _ => exact CH
       | |- u32arr _ _ _ _ => exact FL2
       | |- Forall _ _ => exact FL231
       | |- amo_aligned _ _ = true => exact AMO
       | |- length _ = _ => first [exact LCH | rewrite LFL2; clear -KQ N; f_equal; lia]
       | |- rng _ img_lo (img_hi - img_lo) => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => exact RRI
       | |- rng _ CHK _ => eapply rng_sub'; [exact RT|]; clear -CHK0 CHK1 N; lia
       | |- forall _, _ => (
             intros kk Hkk; assert (M4 : exists q, mfa = 4 * q) by (exists (mfa / 4); clear -MFAM; Z.div_mod_to_equations; lia); destruct M4 as [q Hq];
             with_box FD ltac:(destruct DX as [Enew|(LT & Enew & _ & GR1 & _)];
               [ eapply rng_sub'; [exact RFA|]; clear -Hkk Enew MFA NF NC0 NEWB; lia
               | destruct (Z_lt_le_dec (4 * kk + 3) mfa) as [LO4|HI4];
                 [ eapply rng_sub'; [exact RFA|]; clear -Hkk LO4 MFA NF NC0; lia
                 | eapply rng_sub'; [exact GR1|]; clear -Hkk HI4 MFA NF NC0 NEWB Hq; lia ] ]))
       | |- _ <= CHK \/ _ => ub TSP; clear -Y T0 T1 SP1 SP2 HC KQ N NF NC0 MFA NEWB RIE CHK0 CHK1 TIC TB; destruct Y as [Y|Y]; [right; lia| left; lia]
       | |- _ \/ _ => right; clear -SP1 SP2 HC KQ N NF NC0 MFA NEWB RIE; lia
       | |- u32arr _ _ _ _ => exact FL2
       | |- Forall _ _ => exact FL231
       | |- @eq word _ _ => f_equal; clear; lia
       end;
    try (atop_facts; clear -SPR CEIL LO KQ N NF NC0 MFA NEWB SP1 SP2 HC RIE T0 T1 CHK0 CHK1 TIC TB; lia). }
  cbv beta. intros ms' (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & stn' & m4 & -> & MU3 & WM3 & MI3 & ST3 & MTX3 & STN3 & FL3 & CH3).
  lazymatch type of MUr with munch _ ?ma ?mb =>
  assert (MU24 : munch [(bv_unsigned sp - 128, bv_unsigned sp); (aregion_info L c, aregion_info L c + 8); (aregion_info L c + 16, aregion_info L c + 56);
                        (aregion_info L c + 72, aregion_info L c + 80); (CHK, CHK + 4 * n)]%Z ma m4)
    by (eapply munch_trans; [eapply munch_weaken; [| exact MUr] | eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; clear; intros x Hx; lia)
  end.
  pose proof (wmono_trans _ _ _ _ WMr WM3) as WM24. clear MUr WMr.
  xport REG2 MU3 WM3 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N Y TIC TB; lia).
  xport EXH2 MU3 WM3 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N Y TIC TB; lia).
  xport STATS2 MU3 WM3 ltac:(rewrite LSJ2; ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N Y TIC TB; lia).
  xport STM2 MU3 WM3 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N Y TIC TB; lia).
  apply evtF_done. rewrite GC2. cbn [c_num_freed].
  replace (nf + ncnt <? n) with false by (symmetry; apply Z.ltb_ge; exact KQ).
  eapply KONT.
  unfold getfrom_ret_w, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP. cbv zeta. fold S mu au nf mfa. rewrite
    FAE, RBE.
  split; [exact FPLE|].
  exists mu', mfa', ncnt, sj', stm', stn'.
  assert (SHU : 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + mu) /\ shad (al_space_beg L + c * 4294967296 + mu') + shlen (3758096384 - mu') <= 0x10007fff8000
                /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa') + shlen (536870912 - mfa') <= 0x10007fff8000
                /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)).
  { rewrite !shad_div, !shlen_div. unfold ASHOFF. clear -SP1 SP2 HC MU MUB MFA NF NEWB NEWM. Z.div_mod_to_equations. lia. }
  destruct SHU as (SHU1 & SHU2 & SHU3 & SHU4).
  split. { with_box UD ltac:(destruct DX as [(LE & Emu)|(LT & Emu & ZN & FI & G1 & G2 & BW)];
           [ left; exact Emu
           | right; split; [exact KP|]; split; [exact LT|]; split; [exact Emu|];
             split; [| split; [| split; [exact G1| split; [exact G2| exact BW]]]];
             [ eapply rw_cells_transport; [exact ZN | exact MU24 | exact WM24 |]; cbn [disjoint_from cells_size csize
               Nat.add]; rewrite ?Z2Nat.id by (clear -MUB; lia)
             | eapply fill_frame; [exact FI | exact MU24 | exact WM24 |]; intros _; cbn [disjoint_from] ];
             ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N MU MUB SHU1 SHF2 Y TIC TB SHF3 SHF4; lia ]). }
  split; [exact MUB|]. split; [exact MUM'|].
  split; [right; split; [exact KP| exact NCE]|]. split; [exact NC0|]. split; [exact NCS1|].
  split. { with_box FD ltac:(destruct DX as [(LE & Emfa)|(LT & Emfa & FI & G1 & G2 & BW)];
           [ left; exact Emfa
           | right; split; [exact LT|]; split; [exact Emfa|]; split; [| split; [exact G1| split; [exact G2| exact BW]]];
             eapply fill_frame; [exact FI | exact MU24 | exact WM24 |]; intros _; cbn [disjoint_from];
             ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N MFA NF NEWB NEWM SHF1 SHU4 Y TIC TB; lia ]). }
  split; [exact NEWB|]. split; [exact NEWM|]. split; [exact NEWMOD|]. split; [exact KQ|].
  split; [exact FL3|].
  split. { eapply junk_frame; [exact JR | exact MU24 | exact WM24 |]. intros _; cbn [disjoint_from].
           ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE T0 T1 CHK0 CHK1 N MFA NF NC0 NEWB NEWM Y TIC TB; lia. }
  split; [exact GC2|].
  split; [right; rewrite GC2; exact ST2E|].
  split. { eapply munch_trans; [eapply munch_weaken; [| exact MU01] | eapply munch_trans; [eapply munch_weaken; [| exact MU2] | eapply munch_weaken; [| exact MU3]]];
           unfold sub_fp; cbn [outside]; clear -N MFA NF NC0 NEWB NEWM MUB KP KQ; intros x Hx; lia. }
  split; [eapply wmono_trans; [exact WM01| eapply wmono_trans; [exact WM2 | exact WM3]]|]. split; [exact MI3|]. split; [exact ST3|].
  split; [exact MTX3|]. split; [exact REG2|]. split; [exact EXH2|]. split; [exact STN3|]. split; [exact STATS2|]. split; [exact LSJ2|]. split; [exact STM2|].
  split; [exact CH3|].
  split. { eapply azero_frame; [exact AZU2 | exact MU24 | exact WM24 |]. intros _; cbn [disjoint_from].
           ub TSP; clear -SPR CEIL LO SP1 SP2 HC MU MUB RIE T0 T1 CHK0 CHK1 N SHU1 SHU2 Y TIC TB; rewrite ?shad_div, ?shlen_div in *; unfold ASHOFF in *; Z.div_mod_to_equations; lia. }
  split. { eapply azero_frame; [exact AZF2 | exact MU24 | exact WM24 |]. intros _; cbn [disjoint_from].
           ub TSP; clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM RIE T0 T1 CHK0 CHK1 N SHU3 SHU4 Y TIC TB; rewrite ?shad_div, ?shlen_div in *; unfold ASHOFF in *; Z.div_mod_to_equations; lia. }
  eapply m3_cells_frame; [exact MC2 | exact MU24 | exact WM24 |]. ub SCX; ub TCX; unfold AIMG_HI, AIMG_LO.
  do 5 (apply Forall_cons; [cbn [fst snd]; clear -SPR CEIL LO CX0 CX1 SP1 SP2 HC RIE T0 T1 TIC CHK0 CHK1 N Y Y0 CXI TB; with_band CX0 ltac:(lia) |]). apply Forall_nil.
Qed.
End CANSEC1.
End GetFrom.

Import P3_general.P3_2.
Section Ensure. Context {ZT : imgTopT}.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable ze : Z.
Variable d_140 : Z.
Variable s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc : Z.
Variable s__ZN6__asan12PoisonShadowEmmh : Z.
Variable s__ZN6__asan21GetCurrentThreadStatsEv : Z.
Variable d_260 : Z.
Variable d_264 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable d_304 : Z.
Variable s__ZN6__asanL8instanceE : Z.
Variable s____environ : Z.
Variable s___pthread_tsd_main : Z.
Variable s__ZN6__asanL14tsd_key_initedE : Z.
Variable s__ZN6__asanL7tsd_keyE : Z.
Variable azero : amem -> Z -> Z -> Prop.
Variable fill_at : amem -> Z -> Z -> Z -> Prop.
Variable poison_cells : amem -> Prop.
Variable rmap_cells : amem -> Prop.
Variable m3_cells : alayout -> amem -> Prop.
Hypothesis ZCA : code_at segs ze (fill ze
(_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm_items
  d_140 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv d_260 d_264 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_304)).
Hypothesis ZOK : items_okb ze 0
(_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm_items
  d_140 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc s__ZN6__asan12PoisonShadowEmmh
  s__ZN6__asan21GetCurrentThreadStatsEv d_260 d_264 s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_304) = true.
Hypothesis ZRG_d_140 : (img_lo <= d_140 /\ d_140 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL8instanceE : (img_lo <= s__ZN6__asanL8instanceE /\ s__ZN6__asanL8instanceE + 0x1000 <=
  img_hi)%Z.
Hypothesis ZRG_s____environ : (img_lo <= s____environ /\ s____environ + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___pthread_tsd_main : (img_lo <= s___pthread_tsd_main /\ s___pthread_tsd_main + 0x800 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL14tsd_key_initedE : (img_lo <= s__ZN6__asanL14tsd_key_initedE /\
  s__ZN6__asanL14tsd_key_initedE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL7tsd_keyE : (img_lo <= s__ZN6__asanL7tsd_keyE /\ s__ZN6__asanL7tsd_keyE + 0x1000 <=
  img_hi)%Z.
Hypothesis ZIMG : (0x10000 <= img_lo /\ img_lo + (img_hi - img_lo) <= img_top)%Z.
Local Ltac zentry := try lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ze) _ _ _ _) =>
  replace (Z_to_bv 64 ze) with (Z_to_bv 64 (ze + 0)) by (rewrite Z.add_0_r; reflexivity) end.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Local Ltac zstep ::= zentry; land_align; pcnorm;
  first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments
_ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE20EnsureFreeArraySpaceEPNS5_10RegionInfoEmm_items
  : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= zentry; pcnorm;
  first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK ].
Local Ltac amo_step ::= zstep.
Local Ltac if_lit ::= C78_general3And7More.C78_general3.PopPShared.if_lit_of_PopPShared.
Local Ltac MachineStepsAndNumberGoals.Step.slia ::=
  first [ exact I
        | lazymatch goal with |- context [shad _] => idtac | |- ~ _ /\ _ => idtac end; band_keep; lia
        | lia | split; [lia|exact I] ].
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read segs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok segs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write segs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

Section CANSEC1. Context {rc : runConstT}.
(* The facts of other modules' definitions that the walk uses: each link gives its build's lemma, or the defining
   equation for m3_cells_eq and fill_at_eq. *)
Hypothesis azero_frame : forall (W : list (Z * Z)) (m m' : amem) (A n : Z), azero m A n -> munch W m m' -> wmono segs m
  m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n.
Hypothesis azero_cb : forall m A n k, azero m A n -> 0 <= k <= n ->
  rw_cells segs m A [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))].
Hypothesis azero_split : forall m A n k, azero m A n -> 0 <= k <= n -> azero m (A + k) (n - k).
Hypothesis shad_add_shlen : forall a d, a mod 8 = 0 -> shad (a + d) = shad a + shlen d.
Hypothesis m3_cells_frame : forall L m m' W, m3_cells L m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> m3_cells L m'.
Hypothesis m3_cells_frame_rc : forall L m m' W, m3_cells L m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> rmap_cells m'.
Hypothesis m3_cells_eq : m3_cells = fun (L : alayout) (m : amem) =>
  poison_cells m /\ rmap_cells m
  /\ rw_cells segs m s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] /\ rw_cells segs m s__ZN6__asanL7tsd_keyE [C4
    (Z_to_bv 64 0)]
  /\ rw_cells segs m (s____environ + 0x78) [C8 (Z_to_bv 64 s___pthread_tsd_main)] /\ rw_cells segs m
    s___pthread_tsd_main [C8 (Z_to_bv 64 (al_ctx L))]
  /\ rw_cells segs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))]
  /\ rw_cells segs m (s__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 (al_space_beg L))]
  /\ rw_cells segs m (s__ZN6__asanL8instanceE + 0x28) [C4 (Z_to_bv 64 4294967295)]
  /\ rw_cells segs m (s__ZN6__asanL8instanceE + 0x30) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]
  /\ rw_cells segs m (s__ZN6__asanL8instanceE + 0x38) [C1 (Z_to_bv 8 0)].
Hypothesis fill_at_eq : fill_at = fun (m : amem) (A len v : Z) =>
  rw_cells segs m A [CB (Z.to_nat len) (repeat (Z_to_bv 8 v) (Z.to_nat len))].
Definition ZHRM_T : Prop := zhb (zhyp 0 (forall RNG R (K : Z -> ITree.itree Nodes.node (ITree.Exc.exc R)) (Q : R ->
  footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - AsanW.KitCore.F_ammap.RMAP_STACK ->
  mem_inv segs m ->
  a1 = Z_to_bv 64 addr -> a2 = Z_to_bv 64 size -> 0x10000 <= bv_unsigned a3 < 2^47 ->
  addr mod 4096 = 0 -> size mod 4096 = 0 -> 0 < size -> AIMG_HI <= addr -> addr + size < 2^63 ->
  rmap_cells m ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall a RNG' ms', a <> addr -> 0 < a -> a + size <= ATOP -> implS segs RNG' (K a) (epostF Q) ms') ->
  (forall RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      (fp_le RNG RNG'
  /\ addr + size <= ATOP
  /\ munch [(bv_unsigned sp - AsanW.KitCore.F_ammap.RMAP_STACK, bv_unsigned sp); (addr, addr + size)]%Z m m' /\ wmono
    segs m
    m'
  /\ mem_inv segs m'
  /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' addr [CB (Z.to_nat size) (repeat (Z_to_bv 8 0) (Z.to_nat size))]
  /\ rng RNG' addr size /\ rng RNG' (shad addr) (shlen size)
  /\ fp_bw RNG'
  /\ rmap_cells m') ->
      implS segs RNG' (K addr) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 addr) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (ITree.ebind (ITree.enode (Nodes.NMmap addr size 3 50) (adec_mmap ATOP size 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc) fc None m (seg_rom segs)))).
Hypothesis ZHRM : ZHRM_T.
Definition ZH_rmap_spec : forall RNG {R} (K : Z -> ITree.itree Nodes.node (ITree.Exc.exc R)) (Q : R -> footprint ->
  machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - AsanW.KitCore.F_ammap.RMAP_STACK ->
  mem_inv segs m ->
  a1 = Z_to_bv 64 addr -> a2 = Z_to_bv 64 size -> 0x10000 <= bv_unsigned a3 < 2^47 ->
  addr mod 4096 = 0 -> size mod 4096 = 0 -> 0 < size -> AIMG_HI <= addr -> addr + size < 2^63 ->
  rmap_cells m ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  (forall a RNG' ms', a <> addr -> 0 < a -> a + size <= ATOP -> implS segs RNG' (K a) (epostF Q) ms') ->
  (forall RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      (fp_le RNG RNG'
  /\ addr + size <= ATOP
  /\ munch [(bv_unsigned sp - AsanW.KitCore.F_ammap.RMAP_STACK, bv_unsigned sp); (addr, addr + size)]%Z m m' /\ wmono
    segs m
    m'
  /\ mem_inv segs m'
  /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' addr [CB (Z.to_nat size) (repeat (Z_to_bv 8 0) (Z.to_nat size))]
  /\ rng RNG' addr size /\ rng RNG' (shad addr) (shlen size)
  /\ fp_bw RNG'
  /\ rmap_cells m') ->
      implS segs RNG' (K addr) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 addr) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (ITree.ebind (ITree.enode (Nodes.NMmap addr size 3 50) (adec_mmap ATOP size 3)) K) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc) fc None m (seg_rom segs)) := ZHRM.
Definition ZHPS_T : Prop := zhb (zhyp 0 (forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
  s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG ((fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat (shlen size)) (repeat (Z_to_bv 8 v) (Z.to_nat (shlen size)))]))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs)))).
Hypothesis ZHPS : ZHPS_T.
Definition ZH_poison_shadow_spec_e : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
  s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (addr size v lo : Z) (junk : list byte),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv segs m ->
  poison_cells m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 v ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> ablk addr (addr + size) -> addr + size <= 2^47 ->
  0 <= v < 256 -> (v = 0 -> shlen size < 18446744073709551615) ->
  rw_cells segs m (shad addr) [CB (Z.to_nat (shlen size)) junk] ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (shad addr) (shlen size) ->
  evtF segs RNG ((fun ms' : machine_state => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (shad addr, shad addr + shlen size)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (shad addr) [CB (Z.to_nat (shlen size)) (repeat (Z_to_bv 8 v) (Z.to_nat (shlen size)))]))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan12PoisonShadowEmmh) fc None m (seg_rom segs)) := ZHPS.
Definition ZHTS_T : Prop := zhb (zhyp 0 (forall RNG (ctx t lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 0xd0) ->
  rw_cells segs m s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m s__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m (s____environ + 0x78) [C8 (Z_to_bv 64 s___pthread_tsd_main)] ->
  rw_cells segs m s___pthread_tsd_main [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (t + 2800)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan21GetCurrentThreadStatsEv) fc None m (seg_rom segs)))).
Hypothesis ZHTS : ZHTS_T.
Definition ZH_thread_stats_spec : forall RNG (ctx t lo : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 0xd0) ->
  rw_cells segs m s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m s__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m (s____environ + 0x78) [C8 (Z_to_bv 64 s___pthread_tsd_main)] ->
  rw_cells segs m s___pthread_tsd_main [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (t + 2800)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan21GetCurrentThreadStatsEv) fc None m (seg_rom segs)) := ZHTS.

Definition ensure_ret_w (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c nf lo : Z) (sj : list word) (m :
  amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r := get_cls st c in let FA := afreearr L c in let mfa := c_mapped_free_array r in
  fp_le RNG RNG' /\
  exists new sj',
     (   (4 * nf <= mfa /\ new = mfa /\ st2 = st /\ RNG' = RNG)
      \/ (mfa < 4 * nf /\ new = rup (4 * nf) K_FREEARR_MAP /\ st2 = put_cls c (cls_set_mapped_free_array new r) st
          /\ rw_cells segs m' (FA + mfa) [CB (Z.to_nat (new - mfa)) (repeat (Z_to_bv 8 0) (Z.to_nat (new - mfa)))]
          /\ fill_at m' (shad (FA + mfa)) (shlen (new - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (new - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (new - mfa)) /\ fp_bw RNG'))
  /\ 4 * nf <= new <= K_FREEARR_MAX /\ mfa <= new /\ new mod K_FREEARR_MAP = 0
  /\ munch [(bv_unsigned sp - AsanW.KitCore.F_aensure.ENSURE_STACK, bv_unsigned sp); (FA + mfa, FA + new); (shad (FA +
    mfa),
    shad (FA + mfa) + shlen (new - mfa));
            (al_t L + 2800, al_t L + 3168); (aregion_info L c + 24, aregion_info L c + 32)]%Z m m'
  /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' (aregion_info L c + 16)
       [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 new); C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0);
        C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0)]
  /\ u64arr segs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ azero m' (shad (FA + new)) (shlen (K_FREEARR_MAX - new))
  /\ m3_cells L m'.

Lemma ensure_w : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c nf lo : Z) (sj : list word),
  let r := get_cls st c in let RI := aregion_info L c in let FA := afreearr L c in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - AsanW.KitCore.F_aensure.ENSURE_STACK ->
  mem_inv segs m -> tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 s__ZN6__asanL8instanceE -> a1 = Z_to_bv 64 RI -> a2 = Z_to_bv 64 (aregion L c) -> a3 = Z_to_bv 64 nf
    ->
  m3_cells L m ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0);
      C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0)] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 -> 0 <= nf -> 4 * nf <= K_FREEARR_MAX ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L)
    4096 -> rng RNG RI 128 ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      ensure_ret_w L RNG sp st c nf lo sj m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (ensure_free_array st c nf k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ze) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi ze d_140 s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc
  s__ZN6__asan12PoisonShadowEmmh s__ZN6__asan21GetCurrentThreadStatsEv d_260 d_264
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy d_304 s__ZN6__asanL8instanceE s____environ s___pthread_tsd_main
  s__ZN6__asanL14tsd_key_initedE s__ZN6__asanL7tsd_keyE azero fill_at poison_cells rmap_cells m3_cells ZCA ZOK ZRG_d_140
  ZRG_s__ZN6__asanL8instanceE ZRG_s____environ ZRG_s___pthread_tsd_main ZRG_s__ZN6__asanL14tsd_key_initedE
  ZRG_s__ZN6__asanL7tsd_keyE ZIMG rc azero_frame azero_cb azero_split shad_add_shlen m3_cells_frame m3_cells_frame_rc
  m3_cells_eq fill_at_eq ZHRM ZHPS ZHTS. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @ze; @d_140;
  @s__ZN11__sanitizer20ReservedAddressRange3MapEmmPKc; @s__ZN6__asan12PoisonShadowEmmh;
  @s__ZN6__asan21GetCurrentThreadStatsEv; @d_260; @d_264; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @d_304;
  @s__ZN6__asanL8instanceE; @s____environ; @s___pthread_tsd_main; @s__ZN6__asanL14tsd_key_initedE;
  @s__ZN6__asanL7tsd_keyE; @azero; @fill_at; @poison_cells; @rmap_cells; @m3_cells; @ZCA; @ZOK; @ZRG_d_140;
  @ZRG_s__ZN6__asanL8instanceE; @ZRG_s____environ; @ZRG_s___pthread_tsd_main; @ZRG_s__ZN6__asanL14tsd_key_initedE;
  @ZRG_s__ZN6__asanL7tsd_keyE; @ZIMG; @rc; @azero_frame; @azero_cb; @azero_split; @shad_add_shlen; @m3_cells_frame;
  @m3_cells_frame_rc; @m3_cells_eq; @fill_at_eq; @ZHRM; @ZHPS; @ZHTS]).
  intros until sj. cbv zeta.
  intros ST CEIL LO MI TP -> -> -> -> MC REG STATS LSJ AZ SBE HC MFA MFAM NF NF4 SP1 SP2 SP3 CX0 CX1 T0 T1 TCX SCX TSP RIMG RSTK RCTX RT RRI CXI TIC KONT. band_lin.
  box TCX. box SCX. box TSP.
  pose proof MC as MC0. rewrite m3_cells_eq in MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL &
    ISE & IPRE).
  unfold AIMG_HI, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  set (mfa := c_mapped_free_array (get_cls st c)) in *.
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp - AsanW.KitCore.F_aensure.ENSURE_STACK, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  NodesAAndSysStepF.SysStepF.iprefix.
  carve_frame 48%nat ST.
  step. step. step. step. step. step.
  rewrite RIE in REG |- *. rewrite FAE in AZ.
  step.
  zstep. step.
  step. if_cases KE; zify_cond KE.
  {
    assert (KE' : 4 * nf <= mfa) by (rewrite Z.shiftl_mul_pow2, Z.mod_small in KE by (clear -NF NF4; lia); clear -KE; lia). clear KE.
    step. step. step. step. step. step. step. step.
    lazymatch goal with FRM : rw_cells segs ?mm (bv_unsigned sp + -48) _, STK : stk segs _ lo _ |- _ => release_frame
      FRM STK (bv_unsigned sp) end.
    apply evtF_done. unfold ensure_free_array.
    replace (nf * 4 <=? c_mapped_free_array (get_cls st c)) with true by (symmetry; apply Z.leb_le; fold mfa; clear -KE'; lia).
    eapply KONT. unfold ensure_ret_w, K_FREEARR_MAX, K_FREEARR_MAP. cbv zeta. fold mfa. split; [apply fp_le_refl|].
    exists mfa, sj. split; [left; split; [exact KE'| split; [reflexivity| split; reflexivity]]|].
    split; [clear -KE' MFA NF4; lia|]. split; [clear; lia|]. split; [exact MFAM|].
    rewrite FAE, RIE.
    split. { eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. clear. intros x Hx. tauto. } split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [assumption|]. split; [exact LSJ|].
    split.
    - eapply azero_frame; [exact AZ | exact MU | exact WM |]. intros Hp. cbn [disjoint_from].
      assert (SHR : 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)
                    /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) + shlen (536870912 - mfa) <= 0x10007fff8000).
      { rewrite shad_div, shlen_div. unfold ASHOFF. clear -SP1 SP2 HC MFA. Z.div_mod_to_equations. lia. }
      clear -SHR CEIL LO. split; [lia| exact I].
    - eapply m3_cells_frame; [exact MC | exact MU | exact WM |].
      apply Forall_cons; [cbn [fst snd]; clear -CEIL LO CX1; unfold AIMG_HI, AIMG_LO; lia | apply Forall_nil]. }
  assert (KE' : mfa < 4 * nf) by (rewrite Z.shiftl_mul_pow2, Z.mod_small in KE by (clear -NF NF4; lia); clear -KE; lia). clear KE.
  pose proof (AsanW.KitCore.F_aensure.rup18_facts (4 * nf) ltac:(clear -NF; lia)) as (RU1 & RU2 & RU3).
  set (new := rup (4 * nf) 262144) in *.
  zstep. zstep. zstep. zstep. zstep.
  setreg 8 (Z_to_bv 64 new) ltac:(rewrite Z.shiftl_mul_pow2, AsanW.KitCore.F_ammap.land_align2p18 by (clear -NF NF4;
    lia);
    f_equal;
                                   subst new; unfold rup; clear -NF NF4; Z.div_mod_to_equations; lia).
  zstep. zstep. step. if_cases KC; zify_cond KC. { exfalso. clear -KC RU1 RU2 NF4. Z.div_mod_to_equations. lia. }
  lstep.
  zstep. zstep. zstep. zstep.
  unfold aregion, K_REGION. change (2^32) with 4294967296.
  setreg 9 (Z_to_bv 64 (al_space_beg L + c * 4294967296 + 3758096384 + mfa)) ltac:(f_equal; clear; lia).
  step. if_lit.
  step. zstep. step. step. step. step.
  step.
  apply evtF_done. unfold ensure_free_array.
  replace (nf * 4 <=? c_mapped_free_array (get_cls st c)) with false by (symmetry; apply Z.leb_gt; fold mfa; clear -KE'; lia).
  replace (rup (nf * 4) K_FREEARR_MAP) with new by (subst new; unfold K_FREEARR_MAP; f_equal; clear; lia).
  replace (K_FREEARR_MAX <? new) with false by (symmetry; apply Z.ltb_ge; unfold K_FREEARR_MAX; clear -KC; lia).
  cbv iota. unfold ev. rewrite aembed_vis. cbn [aev_tree]. unfold PROT_RW, F_FIXED.
  unfold region_beg, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296. rewrite SBE. fold mfa.
  set (FAM := al_space_beg L + c * 4294967296 + 3758096384 + mfa) in *.
  assert (FAM8 : FAM mod 4096 = 0 /\ 0x10007fff8000 <= FAM /\ FAM + (new - mfa) <= al_space_beg L + 137438953472 /\ (new - mfa) mod 4096 = 0 /\ 0 < new - mfa).
  { subst FAM. clear -SP1 SP3 HC MFA MFAM KE' RU1 RU2 KC NF. Z.div_mod_to_equations. lia. }
  destruct FAM8 as (FA1 & FA2 & FA3 & FA4 & FA5).
  assert (FA0 : al_space_beg L + 4096 <= FAM) by (unfold FAM; clear -HC MFA; lia).
  name_sp sp (-48).
  eapply ZH_rmap_spec with (addr := FAM) (size := new - mfa) (lo := lo).
  all: try lazymatch goal with
       | |- stk _ _ _ _ => rewrite Hsp; eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => rewrite Hsp; clear -LO; lia
       | |- mem_inv _ _ => assumption
       | |- rmap_cells _ => eapply m3_cells_frame_rc; [exact MC | exact MU | exact WM | apply Forall_cons; [cbn [fst snd]; clear -CEIL LO CX1; unfold AIMG_HI, AIMG_LO; lia | apply Forall_nil]]
       | |- rng _ img_lo (img_hi - img_lo) => exact RIMG
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => reflexivity
       | |- _ mod 4096 = 0 => assumption
       | |- 0 < _ - _ => exact FA5
       end.
  all: try (unfold AIMG_HI; clear -FA1 FA2 FA3 FA4 FA5 SP2 CEIL LO ZRG_d_140 ZIMG; rewrite ?unsigned_lit by lia; lia).
  {
    intros a RNG' ms' NE P1 P2. unfold fixed_answer_ok, is_err, TWO64.
    replace (2 ^ 64 - 4096 <? a) with false by (symmetry; apply Z.ltb_ge; clear -P2 FA5; atop_facts; lia).
    replace (a =? FAM) with false by (symmetry; apply Z.eqb_neq; exact NE). cbn [negb orb]. rewrite aembed_aundef_. apply implF_ret_unr. }
  intros RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' RP.
  destruct RP as (FPLE & _ & MU2 & WM2 & MI2 & ST2 & ZNEW & GR1 & GR2 & BW & RC2). unname_sp.
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RCTX.
  apply (rng_fp_le _ _ _ _ FPLE) in RT. apply (rng_fp_le _ _ _ _ FPLE) in RRI.
  xport FR MU2 WM2 ltac:(clear -SPR CEIL LO FA2 FA3 SP2; lia).
  xport REG MU2 WM2 ltac:(clear -SPR CEIL LO FA2 FA3 SP2 HC; lia).
  xport STATS MU2 WM2 ltac:(rewrite LSJ; ub TSP; clear -SPR CEIL LO FA0 FA2 FA3 SP2 T0 T1 Y; lia).
  clear ST. rename ST2 into ST.
  assert (AZ2 : azero m2 (shad FAM) (shlen (536870912 - mfa))).
  { eapply azero_frame; [eapply azero_frame; [exact AZ | exact MU | exact WM |] | exact MU2 | exact WM2 |];
      intros _; cbn [disjoint_from]; subst FAM; rewrite ?shad_div, ?shlen_div; unfold ASHOFF;
      clear -SPR CEIL LO SP1 SP2 HC MFA KC RU1 KE'; Z.div_mod_to_equations; lia. }
  assert (MUF : munch [(bv_unsigned sp - AsanW.KitCore.F_aensure.ENSURE_STACK, bv_unsigned sp); (FAM, FAM + (new -
    mfa));
    (shad FAM, shad FAM + shlen (new - mfa));
                       (al_t L + 2800, al_t L + 3168); (al_space_beg L + 137438953472 + c * 128 + 24, al_space_beg L + 137438953472 + c * 128 + 32)]%Z m m2).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU] | eapply munch_weaken; [| exact MU2]]; unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  clear MU MU2. pose proof (wmono_trans _ _ _ _ WM WM2) as WMF. clear WM WM2.
  assert (WOK : Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv))
           [(bv_unsigned sp - AsanW.KitCore.F_aensure.ENSURE_STACK, bv_unsigned sp); (FAM, FAM + (new - mfa)); (shad
             FAM, shad
             FAM + shlen (new - mfa));
            (al_t L + 2800, al_t L + 3168); (al_space_beg L + 137438953472 + c * 128 + 24, al_space_beg L + 137438953472 + c * 128 + 32)]%Z).
  { ub TCX. ub SCX. unfold AIMG_HI, AIMG_LO.
    do 5 (apply Forall_cons; [cbn [fst snd]; clear -CEIL LO CX0 CX1 T0 T1 TIC SP1 SP2 HC MFA FA0 FA2 FA3 KC Y Y0;
                              with_band CX0 ltac:(rewrite ?shad_div, ?shlen_div; unfold ASHOFF; split; Z.div_mod_to_equations; lia) |]). apply Forall_nil. }
  pose proof (m3_cells_frame L m m2 _ MC MUF WMF WOK) as MC2.
  clear TI TK T88 TSD CT ISB IREL ISE IPRE.
  pose proof MC2 as MC2'. rewrite m3_cells_eq in MC2'. destruct MC2' as (PC2 & _ & TI & TK & T88 & TSD & CT & ISB & IREL
    & ISE & IPRE).
  NodesAAndSysStepF.SysStepF.iprefix. ret_norm.
  step. if_cases K1; zify_cond K1. { exfalso. clear -K1 FA2 FA3 SP2. rewrite ?unsigned_lit in K1 by lia. lia. }
  step. step. if_cases K2; zify_cond K2. { exfalso. clear -K2. lia. }
  step. step. step.
  pose proof (azero_cb m2 _ _ (shlen (new - mfa)) AZ2 ltac:(rewrite !shlen_div; clear -MFA KC KE' RU1; Z.div_mod_to_equations; lia)) as SHCB.
  clear AZ2.
  assert (SHF : 0x2008fff7000 <= shad FAM /\ shad FAM + shlen (new - mfa) <= 0x10007fff8000 /\ 0 < shlen (new - mfa)).
  { rewrite shad_div, shlen_div. unfold ASHOFF. clear -FA2 FA3 FA4 FA5 SP2. Z.div_mod_to_equations. lia. }
  destruct SHF as (SHF1 & SHF2 & SHF3).
  step. with_band CX0 ltac:(with_band T0 ltac:(call_sp (ZH_poison_shadow_spec_e RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FAM (new - mfa) 250 lo))).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => first [assumption | unfold ablk; right; clear -FA2 FA3 SP2; lia]
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => exact PC2
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => exact SHCB
       | |- rng _ (shad _) _ => exact GR2
       | |- rng _ _ _ => solve_rng
       end.
  all: try (atop_facts; clear -FA1 FA2 FA3 FA4 FA5 SP2 CEIL LO KC RU1 KE' MFA; rewrite ?shlen_div; first [lia | Z.div_mod_to_equations; lia]).
  step. with_band T0 ltac:(call_sp (ZH_thread_stats_spec RNG' (al_ctx L) (al_t L) lo)).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- rw_cells _ _ _ _ => assumption
       | |- rng _ _ _ => solve_rng
       end.
  all: try (unfold AIMG_HI; clear -CEIL LO CX0 CX1 T0 T1 CXI TIC; lia).
  all: match goal with |- ?G => idtac "REMT" G end.
  aload STATS 10 (al_t L + 2800 + 80). aload STATS 9 (al_t L + 2800 + 72).
  zstep. zstep.
  snapshot [(al_t L + 2800, al_t L + 3168)]%Z MUs WMs.
  box CT. box ZNEW. box REG.
  lazymatch goal with P : rw_cells segs _ (shad FAM) _ |- _ => rename P into SHPO end. box SHPO.
  astore STATS 9. astore STATS 10.
  carry SHPO MUs WMs ltac:(with_band T0 ltac:(lia)).
  carry REG MUs WMs ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 Y; lia).
  carry CT MUs WMs ltac:(ub TCX; clear -HC CX0 CX1 T0 T1 Y; lia).
  carry ZNEW MUs WMs ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 FA0 FA2 FA3 FA5 Y; lia).
  clear MUs WMs.
  snapshot [(al_space_beg L + 137438953472 + c * 128 + 24, al_space_beg L + 137438953472 + c * 128 + 32)]%Z MUr WMr.
  box CT. box ZNEW. box STATS.
  step. step.
  carry CT MUr WMr ltac:(ub SCX; clear -HC CX0 CX1 SP1 SP2 Y; lia).
  carry ZNEW MUr WMr ltac:(clear -HC SP1 SP2 FA0 FA2 FA3 FA5; lia).
  carry STATS MUr WMr ltac:(rewrite ?upd_length, LSJ; ub TSP; clear -HC T0 T1 SP1 SP2 Y; lia).
  clear MUr WMr.
  step. step.
  step. step. step. step. step. step. step.
  lazymatch goal with FRM : rw_cells segs ?mm (bv_unsigned sp + -48) _, STK : stk segs _ lo _ |- _ => release_frame FRM
    STK (bv_unsigned sp) end.
  apply evtF_done.
  unfold fixed_answer_ok, is_err, TWO64. rewrite Z.eqb_refl.
  replace (2 ^ 64 - 4096 <? FAM) with false by (symmetry; apply Z.ltb_ge; clear -FA3 FA5 SP2; lia). cbn [negb orb].
  eapply KONT. unfold ensure_ret_w, K_FREEARR_MAX, K_FREEARR_MAP. cbv zeta. fold mfa. split; [exact FPLE|].
  lazymatch goal with |- context [u64arr segs _ _ ?ws] => idtac | H : u64arr segs _ (al_t L + 2800) ?ws |- _ => exists
    new, ws end.
  rewrite FAE, RIE. fold FAM.
  split. { right. split; [exact KE'|]. split; [subst new; f_equal; clear; lia|]. split; [reflexivity|].
           split; [exact ZNEW|]. split; [rewrite fill_at_eq; assumption|]. split; [exact GR1|]. split; [exact GR2| exact
             BW]. }
  split; [clear -RU1 KC; lia|]. split; [clear -RU1 KE'; lia|]. split; [exact RU2|].
  split. { eapply munch_weaken; [| exact MUF]. unfold sub_fp, FAM. cbn [outside]. clear. intros x Hx. lia. }
  split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [assumption|]. split; [rewrite ?upd_length; exact LSJ|].
  split.
  { pose proof (azero_split m _ _ (shlen (new - mfa)) AZ ltac:(rewrite !shlen_div; clear -MFA KC KE' RU1; Z.div_mod_to_equations; lia)) as AZT.
    replace (shad FAM + shlen (new - mfa)) with (shad (FAM + (new - mfa))) in AZT by (apply shad_add_shlen; clear -FA1; Z.div_mod_to_equations; lia).
    replace (shlen (536870912 - mfa) - shlen (new - mfa)) with (shlen (536870912 - new)) in AZT by (rewrite !shlen_div; clear -FA4 MFAM RU2 MFA; Z.div_mod_to_equations; lia).
    replace (al_space_beg L + c * 4294967296 + 3758096384 + new) with (FAM + (new - mfa)) by (unfold FAM; clear; lia).
    eapply azero_frame; [exact AZT | exact MUF | exact WMF |]. intros Hp. cbn [disjoint_from].
    pose proof (shad_add_shlen FAM (new - mfa) ltac:(clear -FA1; Z.div_mod_to_equations; lia)) as SE.
    assert (SHT : shad (FAM + (new - mfa)) + shlen (536870912 - new) <= 0x10007fff8000).
    { rewrite shad_div, shlen_div. unfold ASHOFF, FAM. clear -SP2 KC RU1 MFA HC KE'. Z.div_mod_to_equations. lia. }
    clear -SE SHT SHF1 SHF2 SHF3 CEIL LO FA2 FA3 FA5 T0 SP1 SP2 HC. with_band T0 ltac:(repeat split; lia). }
  eapply m3_cells_frame; [exact MC | eassumption | eassumption | exact WOK].
Qed.
End CANSEC1.
End Ensure.

Import P3_general.P3.
Section Refill. Context {ZT : imgTopT}.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable zr : Z.
Variable
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
  : Z.
Variable s__ZN6__asanL8instanceE : Z.
Variable s____environ : Z.
Variable azero : amem -> Z -> Z -> Prop.
Variable fill_at : amem -> Z -> Z -> Z -> Prop.
Variable junk_at : amem -> Z -> Z -> Prop.
Variable m3_cells : alayout -> amem -> Prop.
Variable cache_refill_tree : forall {R}, astate -> Z -> (astate -> bool -> AM R) -> AM R.
Variable acache_addr : alayout -> Z -> Z.
Variable ic_W : alayout -> Z -> nat -> list (Z * Z).
Hypothesis ZCA : code_at segs zr (fill zr
(_ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m_items
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm)).
Hypothesis ZOK : items_okb zr 0
(_ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m_items
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm)
  = true.
Local Ltac zentry := try lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 zr) _ _ _ _) =>
  replace (Z_to_bv 64 zr) with (Z_to_bv 64 (zr + 0)) by (rewrite Z.add_0_r; reflexivity) end.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Local Ltac zstep ::= zentry; land_align; pcnorm;
  first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments
_ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m_items
  : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= zentry; pcnorm;
  first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK ].
Local Ltac amo_step ::= zstep.
Local Ltac if_lit ::= C78_general3And7More.C78_general3.PopPShared.if_lit_of_PopPShared.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.

Section CANSEC1. Context {rc : runConstT}.
(* The facts of other modules' definitions that the walk uses: each link gives its build's lemma, or the defining
   equation for cache_refill_tree, acache_addr and the Section's ic_W. *)
Hypothesis azero_frame : forall (W : list (Z * Z)) (m m' : amem) (A n : Z), azero m A n -> munch W m m' -> wmono segs m
  m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n.
Hypothesis fill_frame : forall W m m' A n v, fill_at m A n v -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v.
Hypothesis junk_frame : forall W m m' A n, junk_at m A n -> munch W m m' -> wmono segs m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n.
Hypothesis m3_cells_frame : forall L m m' W, m3_cells L m -> munch W m m' -> wmono segs m m' ->
  Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv)) W -> m3_cells L m'.
Hypothesis cache_refill_tree_gfa : forall {R} st c (k : astate -> bool -> AM R),
  cache_refill_tree st c k =
  (let st1 := init_cache st in let n := max_count st1 c / 2 in
   gfa_tree_w st1 c n k (fun st2 => k (put_cls c (cls_set_count (n - 1) (cls_set_num_freed (c_num_freed (get_cls st2 c)
     - n) (get_cls st2 c))) st2) true)).
Hypothesis acache_addr_eq : forall L c, acache_addr L c = al_t L + 208 + c * 80.
Hypothesis ic_W_nil : forall L i, ic_W L i O = [].
Hypothesis ic_W_cons : forall L i d,
  ic_W L i (Datatypes.S d) = (acache_addr L i + 4, acache_addr L i + 16) :: ic_W L (i + 1) d.
Definition ZHGF_T : Prop := zhb (zhyp 0 (forall RNG R (k : astate -> bool -> AM R) (KK : astate -> AM R) (Q : R ->
  footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c n CHK lo : Z) (sj fl chunks0 : list word) (stm stn : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 640 ->
  mem_inv segs m -> tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 s__ZN6__asanL8instanceE -> a1 = Z_to_bv 64 (al_t L + 2768) -> a2 = Z_to_bv 64 c -> a3 = Z_to_bv 64 CHK
    -> a4 = Z_to_bv 64 n ->
  m3_cells L m ->
  rw_cells segs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (RI + 72) [C8 stn] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (al_t L + 2792) [C8 stm] ->
  u32arr segs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  u32arr segs m CHK chunks0 -> length chunks0 = 16%nat ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES -> 1 <= n <= 16 ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  al_t L + 208 <= CHK -> CHK + 64 <= al_t L + 2768 ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L)
    4096 -> rng RNG RI 128 ->
  rng RNG FA mfa ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      getfrom_ret_w segs azero fill_at junk_at m3_cells L RNG sp st c n CHK lo fl chunks0 m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (KK st2)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (gfa_tree_w st c n k KK)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64
            s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm)
              fc None m (seg_rom segs)))).
Hypothesis ZHGF : ZHGF_T.
Definition ZH_getfrom_spec : forall RNG {R} (k : astate -> bool -> AM R) (KK : astate -> AM R) (Q : R -> footprint ->
  machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c n CHK lo : Z) (sj fl chunks0 : list word) (stm stn : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 640 ->
  mem_inv segs m -> tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 s__ZN6__asanL8instanceE -> a1 = Z_to_bv 64 (al_t L + 2768) -> a2 = Z_to_bv 64 c -> a3 = Z_to_bv 64 CHK
    -> a4 = Z_to_bv 64 n ->
  m3_cells L m ->
  rw_cells segs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (RI + 72) [C8 stn] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (al_t L + 2792) [C8 stm] ->
  u32arr segs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  u32arr segs m CHK chunks0 -> length chunks0 = 16%nat ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES -> 1 <= n <= 16 ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  al_t L + 208 <= CHK -> CHK + 64 <= al_t L + 2768 ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L)
    4096 -> rng RNG RI 128 ->
  rng RNG FA mfa ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      getfrom_ret_w segs azero fill_at junk_at m3_cells L RNG sp st c n CHK lo fl chunks0 m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (KK st2)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (gfa_tree_w st c n k KK)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64
            s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm)
              fc None m (seg_rom segs)) := ZHGF.

Definition arec_hdr_w (L : alayout) (m : amem) (j cnt mc cs : Z) : Prop :=
  rw_cells segs m (acache_addr L j) [C4 (Z_to_bv 64 cnt); C4 (Z_to_bv 64 mc); C8 (Z_to_bv 64 cs)].


Lemma ic_W_disjoint_below_w : forall L i d A n, A + n <= acache_addr L i + 4 -> disjoint_from (ic_W L i d) A n.
Proof using acache_addr ic_W acache_addr_eq ic_W_nil ic_W_cons. ltac2:(PinC.pin_clear [@acache_addr; @ic_W;
  @acache_addr_eq; @ic_W_nil; @ic_W_cons]).
  intros L i d. revert i. induction d as [|d IH]; intros i A n H; rewrite ?ic_W_nil, ?ic_W_cons; cbn [disjoint_from];
    [exact I|].
  split; [rewrite ?acache_addr_eq in *; lia|]. apply IH. rewrite ?acache_addr_eq in *; lia.
Qed.

Local Abbreviation ic_W_disjoint_gen_w := (P3_general.P3.ic_W_disjoint_gen_w acache_addr ic_W acache_addr_eq ic_W_nil
  ic_W_cons).
Local Abbreviation ic_W_disjoint_chunks_w := (P3_general.P3.ic_W_disjoint_chunks_w acache_addr ic_W acache_addr_eq
  ic_W_nil ic_W_cons).
Local Ltac icdj tac := cbn [disjoint_from cells_size csize Nat.add length]; split; [tac | first [apply
  ic_W_disjoint_chunks_w | apply ic_W_disjoint_gen_w; [tac | clear; cbn; lia | clear; lia]]].

Lemma initcache_loop_w : forall RNG (d : nat) (i : Z) (L : alayout) (cnt : Z -> Z)
    ra sp gp tp s0 s1 a0 a2 a4 t3 t4 t5 t6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (F : bvmap 5 word) fc (m : amem),
  d = Z.to_nat (32 - i) -> 1 <= i <= 31 ->
  (forall j, i <= j <= 31 -> arec_hdr_w L m j (cnt j) 0 0) ->
  mem_inv segs m -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  rng RNG (al_t L) 4096 ->
  iclr (al_t L) 4096 ->
  evtF segs RNG (fun ms' => exists a1' a3' a5' t3' t4' t5' m',
      ms' = MS (mkR ra sp gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) s0 s1 a0 a1' a2 a3' a4 a5' (Z_to_bv 64 15) (Z_to_bv 64 1024)
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6) F (Z_to_bv 64 (zr + 0xf8)) fc None m' (seg_rom segs)
      /\ munch (ic_W L i d) m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ (forall j, i <= j <= 31 -> arec_hdr_w L m' j (cnt j) (max_cached j) (size_of_class j)))
    (MS (mkR ra sp gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) s0 s1 a0 (Z_to_bv 64 (acache_addr L i + 8)) a2 (Z_to_bv 64 (32 * i)) a4
             (Z_to_bv 64 (i - 16)) (Z_to_bv 64 15) (Z_to_bv 64 1024) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (zr + 0xa4)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi zr
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
  s__ZN6__asanL8instanceE s____environ azero fill_at junk_at m3_cells cache_refill_tree acache_addr ic_W ZCA ZOK rc
  azero_frame fill_frame junk_frame m3_cells_frame cache_refill_tree_gfa acache_addr_eq ic_W_nil ic_W_cons ZHGF.
  ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @zr;
@s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm;
  @s__ZN6__asanL8instanceE; @s____environ; @azero; @fill_at; @junk_at; @m3_cells; @cache_refill_tree; @acache_addr;
  @ic_W; @ZCA; @ZOK; @rc; @azero_frame; @fill_frame; @junk_frame; @m3_cells_frame; @cache_refill_tree_gfa;
  @acache_addr_eq; @ic_W_nil; @ic_W_cons; @ZHGF]).
  intros RNG d. induction d as [|d IH]; intros until m; intros HD I RECS MI T0 T1 RT TIC; [lia|]. band_lin.
  atop_facts.
  pose proof (RECS i ltac:(lia)) as REC. unfold arec_hdr_w in REC.
  assert (ACE : acache_addr L i = al_t L + 208 + i * 80) by apply acache_addr_eq.
  pose proof (munch_refl [(acache_addr L i + 4, acache_addr L i + 16)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  lazymatch goal with |- evtF _ _ ?P _ =>
  assert (TAILI : forall (q : Z) (t5x : word) (mm : amem), 0 <= q <= 8 -> 2 * Z.max 1 q = max_cached i ->
    rw_cells segs mm (acache_addr L i) [C4 (Z_to_bv 64 (cnt i)); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
    (forall j, i + 1 <= j <= 31 -> arec_hdr_w L mm j (cnt j) 0 0) -> mem_inv segs mm -> munch [(acache_addr L i + 4,
      acache_addr L i + 16)]%Z m mm -> wmono segs m mm ->
    evtF segs RNG P
      (MS (mkR ra sp gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) s0 s1 a0 (Z_to_bv 64 (acache_addr L i + 8)) a2 (Z_to_bv 64 (32 * i)) a4
               (Z_to_bv 64 (i - 16)) (Z_to_bv 64 15) (Z_to_bv 64 1024) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 (size_of_class i)) (Z_to_bv 64 q) t5x t6)
          F (Z_to_bv 64 (zr + 0x80)) fc None mm (seg_rom segs)))
  end.
  { intros q t5x mm Q QM RECi RECS' MI' MU' WM'. clear REC MI MU WM.
    zstep. zstep. zstep. zstep. zstep.
    setreg 29 (Z_to_bv 64 (max_cached i))
      ltac:(apply Z_to_bv_eqm; rewrite <- QM; clear -Q; destruct (Z.ltb_spec q 1); cbn [Z.b2z]; rewrite Z.shiftl_mul_pow2 by lia; rewrite Z.mod_small by lia;
            change (2^1) with 2; lia).
    snapshot [(acache_addr L i + 4, acache_addr L i + 16)]%Z MUs WMs.
    step. step.
    zstep.
    setreg 11 (Z_to_bv 64 (acache_addr L (i + 1) + 8)) ltac:(rewrite ?acache_addr_eq; f_equal; clear; lia).
    setreg 13 (Z_to_bv 64 (32 * (i + 1))) ltac:(f_equal; clear; lia).
    setreg 15 (Z_to_bv 64 (i + 1 - 16)) ltac:(f_equal; clear; lia).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m2 _) => assert (RECS2 : forall j, i + 1 <= j <= 31 -> arec_hdr_w L
      m2 j (cnt j) 0 0) end.
    { intros j Hj. unfold arec_hdr_w. eapply rw_cells_transport; [exact (RECS' j Hj) | exact MUs | exact WMs |]. cbn
      [disjoint_from cells_size csize Nat.add]. rewrite ?acache_addr_eq. clear -Hj; lia. }
    step. if_cases KX; zify_cond KX; rewrite ?unsigned_lit in KX by (clear -I; lia).
    - assert (I31 : i = 31) by (clear -KX I; lia). assert (D0 : d = 0%nat) by (clear -KX I HD; lia). subst d.
      apply evtF_done. do 7 eexists. split; [cbv delta [mkR]; reflexivity|].
      split; [rewrite ic_W_cons, ic_W_nil; exact MU'|]. split; [exact WM'|]. split; [assumption|].
      intros j Hj. assert (J : j = i) by (clear -Hj I31 I; lia). subst j. unfold arec_hdr_w.
      lazymatch goal with H : rw_cells segs _ (acache_addr L i) _ |- _ => exact H end.
    - eapply evtF_mono.
      { eapply (IH (i + 1) L cnt); try eassumption; clear -KX I HD T0 T1 TIC; lia. }
      cbv beta. intros ms' (a1' & a3' & a5' & t3' & t4' & t5' & m' & -> & MU2 & WM2 & MI2 & RECS3).
      do 7 eexists. split; [cbv delta [mkR]; reflexivity|].
      split; [rewrite ic_W_cons; eapply munch_cons_trans; [exact MU' | exact MU2]|].
      split; [eapply wmono_trans; [exact WM' | exact WM2]|]. split; [exact MI2|].
      intros j Hj. destruct (Z.eq_dec j i) as [->|NE].
      + unfold arec_hdr_w. eapply rw_cells_transport; [| exact MU2 | exact WM2 |]; [lazymatch goal with H : rw_cells
        segs _ (acache_addr L i) _ |- _ => exact H end|].
        cbn [cells_size csize Nat.add]. apply ic_W_disjoint_below_w. rewrite ?acache_addr_eq. clear -I; lia.
      + apply RECS3. clear -Hj NE; lia. }
  assert (RECS' : forall j, i + 1 <= j <= 31 -> arec_hdr_w L m j (cnt j) 0 0) by (intros j Hj; apply RECS; clear -Hj;
    lia).
  step. if_cases K31; zify_cond K31; rewrite ?unsigned_lit in K31 by (clear -I; lia).
  {
    assert (I31 : i = 31) by (clear -K31 I; lia).
    step. step. step. step. if_lit.
    step. step. step.
    replace (Z_to_bv 64 64) with (Z_to_bv 64 (size_of_class i) : word) by (rewrite I31; reflexivity).
    eapply (TAILI 8); [clear; lia | rewrite I31, mc_31; reflexivity | exact REC | exact RECS' | exact MI | exact MU | exact WM]. }
  zstep. setreg 29 (Z_to_bv 64 i) ltac:(f_equal; clear; lia).
  step.
  step. if_cases K17; zify_cond K17; rewrite ?unsigned_lit in K17 by (clear -I; lia).
  -
    step.
    setreg 29 (Z_to_bv 64 (1024 / (32 * i))) ltac:(symmetry; apply v_divuw_lit; clear -I; lia).
    assert (SZE : size_of_class i = 32 * i) by (unfold size_of_class; replace (i <=? 16) with true by (symmetry; apply Z.leb_le; clear -K17; lia); reflexivity).
    pose proof TAILI as TL. rewrite SZE in TL. clear TAILI.
    step. step. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by (clear -I; Z.div_mod_to_equations; nia).
    + destruct (mc_mid i ltac:(clear -I K17 K8; assert (5 <= i) by (destruct (Z_lt_le_dec i 5); [exfalso; pose proof (proj2 (mc_le4 i ltac:(lia))); lia| lia]); lia)) as [MC Q8].
      eapply (TL (1024 / (32 * i))); [clear -Q8; lia | rewrite MC; clear -Q8; lia | exact REC | exact RECS' | exact MI | exact MU | exact WM].
    + step. step.
      destruct (mc_le4 i ltac:(clear -I K8; assert (i <= 4) by (destruct (Z_lt_le_dec 4 i); [exfalso; pose proof (proj2 (mc_mid i ltac:(lia))); lia| lia]); lia)) as [MC Q8].
      eapply (TL 8); [clear; lia | rewrite MC; reflexivity | exact REC | exact RECS' | exact MI | exact MU | exact WM].
  -
    do 7 zstep.
    setreg 28 (Z_to_bv 64 (size_of_class i)) ltac:(symmetry; apply size_formula2; clear -I K17 K31; lia).
    destruct (mc_big i ltac:(clear -I K17 K31; lia)) as (MC & SB & Q1).
    step.
    setreg 29 (Z_to_bv 64 (1024 / size_of_class i)) ltac:(symmetry; apply v_divuw_lit; clear -SB; lia).
    step. step. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by (clear -SB Q1; Z.div_mod_to_equations; nia).
    2: { exfalso. clear -K8 Q1. lia. }
    eapply (TAILI (1024 / size_of_class i)); [clear -Q1 SB; Z.div_mod_to_equations; nia | rewrite MC; clear -Q1 SB; Z.div_mod_to_equations; nia | exact REC | exact RECS' | exact MI | exact MU | exact WM].
Qed.

Definition refill_tail_ret_w (L : alayout) (RNG : footprint) (sp : word) (st1 : astate) (c lo : Z) (fl chunks0 : list
  word) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r := get_cls st1 c in let S := size_of_class c in let n := max_cached c / 2 in let CHK := acache_addr L c + 16 in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  fp_le RNG RNG' /\
  exists mu' mfa' ncnt sj' (stm' stn' : word),
  let nf2 := nf + ncnt in let au2 := au + ncnt * S in
     (   mu' = mu
      \/ (nf < n /\ (mu < au + (n - nf) * S /\ mu' + 64 <= UWIN) /\ mu' = mu + rup (au + (n - nf) * S - mu) K_USER_MAP
          /\ rw_cells segs m' (RB + mu) [CB (Z.to_nat (mu' - mu)) (repeat (Z_to_bv 8 0) (Z.to_nat (mu' - mu)))]
          /\ fill_at m' (shad (RB + mu)) (shlen (mu' - mu)) 0xfa
          /\ rng RNG' (RB + mu) (mu' - mu) /\ rng RNG' (shad (RB + mu)) (shlen (mu' - mu)) /\ fp_bw RNG'))
  /\ mu <= mu' <= K_FREEARR_OFF /\ mu' mod K_USER_MAP = 0
  /\ ((n <= nf /\ ncnt = 0) \/ (nf < n /\ ncnt = (mu' - au) / S)) /\ 0 <= ncnt /\ au2 <= mu'
  /\ (   mfa' = mfa
      \/ (mfa < 4 * nf2 /\ mfa' = rup (4 * nf2) K_FREEARR_MAP
          /\ fill_at m' (shad (FA + mfa)) (shlen (mfa' - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (mfa' - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (mfa' - mfa)) /\ fp_bw RNG'))
  /\ 4 * nf2 <= mfa' <= K_FREEARR_MAX /\ mfa <= mfa' /\ mfa' mod K_FREEARR_MAP = 0
  /\ n <= nf2
  /\ u32arr segs m' FA (fl ++ C78_general3And7More.C78_general3.PopPShared.fvals au S (Z.to_nat ncnt))
  /\ junk_at m' (FA + 4 * nf2) (mfa' - 4 * nf2)
  /\ get_cls st2 c = mkAClass mu' au2 nf2 mfa' (c_count r)
  /\ (st2 = st1 \/ st2 = put_cls c (get_cls st2 c) st1)
  /\ munch [(bv_unsigned sp - 672, bv_unsigned sp);
            (RB + mu, RB + mu'); (shad (RB + mu), shad (RB + mu) + shlen (mu' - mu));
            (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
            (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
            (RI, RI + 8); (RI + 16, RI + 56); (RI + 68, RI + 69); (RI + 72, RI + 80);
            (acache_addr L c, acache_addr L c + 4); (CHK, CHK + 4 * n)]%Z m m'
  /\ wmono segs m m' /\ mem_inv segs m' /\ stk segs m' lo (bv_unsigned sp)
  /\ rw_cells segs m' RI [C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m' (RI + 16)
       [C8 (Z_to_bv 64 (nf2 - n)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 au2); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu'); C8 (Z_to_bv 64 0)]
  /\ rw_cells segs m' (RI + 68) [C1 (Z_to_bv 8 0)]
  /\ rw_cells segs m' (RI + 72) [C8 stn']
  /\ u64arr segs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ rw_cells segs m' (al_t L + 2792) [C8 stm']
  /\ rw_cells segs m' (acache_addr L c) [C4 (Z_to_bv 64 n); C4 (Z_to_bv 64 (max_cached c)); C8 (Z_to_bv 64 S)]
  /\ u32arr segs m' CHK (skipn (Z.to_nat (nf2 - n)) (fl ++ C78_general3And7More.C78_general3.PopPShared.fvals au S
    (Z.to_nat ncnt)) ++ skipn
    (Z.to_nat n)
    chunks0)
  /\ azero m' (shad (RB + mu')) (shlen (K_FREEARR_OFF - mu'))
  /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ m3_cells L m'.

Lemma refill_tail_w : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (rav sp gp tp t0 t1 t2 s0v s1v a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (rax a1x a3x : word)
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st1 : astate) (c lo cntc : Z) (sj fl chunks0 : list word) (stm stn : word) (fj fr0 : list byte),
  let r := get_cls st1 c in let S := size_of_class c in let n := max_cached c / 2 in let CHK := acache_addr L c + 16 in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp + -32) -> ATOP <= lo -> lo <= bv_unsigned sp - 672 ->
  mem_inv segs m -> tp = Z_to_bv 64 (s____environ + 0xd0) ->
  rw_cells segs m (bv_unsigned sp + -32) [CB 8 fr0; C8 s1v; C8 s0v; C8 rav] ->
  m3_cells L m ->
  rw_cells segs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (RI + 72) [C8 stn] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (al_t L + 2792) [C8 stm] ->
  u32arr segs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  rw_cells segs m (acache_addr L c) [C4 (Z_to_bv 64 cntc); C4 (Z_to_bv 64 (max_cached c)); C8 (Z_to_bv 64 S)] ->
  u32arr segs m CHK chunks0 -> length chunks0 = 16%nat ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st1 = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L)
    4096 -> rng RNG RI 128 ->
  rng RNG FA mfa ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      refill_tail_ret_w L RNG sp st1 c lo fl chunks0 m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k (put_cls c (cls_set_count (n - 1) (cls_set_num_freed (c_num_freed (get_cls st2 c)
        - n) (get_cls st2 c))) st2) true)) (epostF Q)
            (MS (mkR rav sp gp tp t0' t1' t2' s0v s1v (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc rav) fc None m' (seg_rom segs))) ->
  evtF segs RNG (fun ms' => implS segs RNG (aembed ATOP (gfa_tree_w st1 c n k (fun st2 => k (put_cls c (cls_set_count (n
    - 1) (cls_set_num_freed (c_num_freed (get_cls st2 c) - n) (get_cls st2 c))) st2) true))) (epostF Q) ms')
    (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 (acache_addr L c)) s1v
             (Z_to_bv 64 (al_t L + 208)) (Z_to_bv 64 (max_cached c)) (Z_to_bv 64 s__ZN6__asanL8instanceE) a3x (Z_to_bv
               64 c) a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (zr + 0x20)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi zr
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
  s__ZN6__asanL8instanceE s____environ azero fill_at junk_at m3_cells cache_refill_tree acache_addr ic_W ZCA ZOK rc
  azero_frame fill_frame junk_frame m3_cells_frame cache_refill_tree_gfa acache_addr_eq ic_W_nil ic_W_cons ZHGF.
  ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @zr;
@s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm;
  @s__ZN6__asanL8instanceE; @s____environ; @azero; @fill_at; @junk_at; @m3_cells; @cache_refill_tree; @acache_addr;
  @ic_W; @ZCA; @ZOK; @rc; @azero_frame; @fill_frame; @junk_frame; @m3_cells_frame; @cache_refill_tree_gfa;
  @acache_addr_eq; @ic_W_nil; @ic_W_cons; @ZHGF]).
  intros until fr0. cbv zeta.
  intros ST CEIL LO MI TP FR MC MTX REG EXH STN STATS LSJ STM FL LFL FL31 FJ REC CH LCH AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFA CXI TIC KONT. band_lin.
  pose proof T0 as TB. unfold sclr, KLS in TB.
  unfold AIMG_HI, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR. box TCX. box SCX. box TSP.
  pose proof (max_cached_range c ltac:(clear -HC; lia)) as [MCR MCE].
  set (n := max_cached c / 2) in *.
  assert (N : 1 <= n <= 8 /\ 2 * n = max_cached c) by (subst n; clear -MCR MCE; Z.div_mod_to_equations; lia). destruct N as [N N2].
  assert (ACE : acache_addr L c = al_t L + 208 + c * 80) by apply acache_addr_eq.
  pose proof (munch_refl [(bv_unsigned sp - 672, bv_unsigned sp)]%Z m) as MUN. pose proof (wmono_refl segs m) as WM.
  zstep.
  setreg 9 (Z_to_bv 64 n) ltac:(subst n; f_equal; unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 32) with 4294967296;
                                replace (Z.of_N (32-1)) with 31 by reflexivity; change (2^31) with 2147483648;
                                rewrite Z.shiftr_div_pow2 by (clear; lia); change (2^1) with 2; clear -MCR; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep.
  setreg 11 (Z_to_bv 64 (al_t L + 2768)) ltac:(f_equal; clear; lia).
  step. step. step.
  step.
  apply evtF_done. name_sp sp (-32).
  eapply ZH_getfrom_spec with (lo := lo) (L := L);
  try lazymatch goal with
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- AIMG_HI <= al_ctx _ => assumption
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => rewrite Hsp; exact ST
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => rewrite Hsp; clear -LO; lia
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => exact MC
       | |- rw_cells _ _ (aregion_info _ _) _ => exact MTX
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => exact EXH
       | |- rw_cells _ _ (aregion_info _ _ + 72) _ => exact STN
       | |- rw_cells _ _ (afreearr _ _ + _) _ => exact FJ
       | |- rw_cells _ _ (al_t _ + 2792) _ => exact STM
       | |- u64arr _ _ _ _ => exact STATS
       | |- u32arr _ _ (afreearr _ _) _ => exact FL
       | |- u32arr _ _ _ _ => exact CH
       | |- Forall _ _ => exact FL31
       | |- length _ = _ => first [exact LSJ | exact LFL | exact LCH]
       | |- azero _ (shad (aregion _ _ + _)) _ => exact AZU
       | |- azero _ (shad (afreearr _ _ + _)) _ => exact AZF
       | |- a_space_beg _ = _ => exact SBE
       | |- rng _ img_lo (img_hi - img_lo) => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => rewrite Hsp; eapply rng_sub'; [exact RSTK|]; clear -LO SPR CEIL; lia
       | |- rng _ (aregion_info _ _) _ => exact RRI
       | |- rng _ (afreearr _ _) _ => exact RFA
       | |- rng _ (al_ctx _) _ => exact RCTX
       | |- rng _ (al_t _) _ => exact RT
       | |- @eq word _ _ => first [reflexivity | exact TP | rewrite ACE; f_equal; clear; lia]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       end.
  all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
            clear KONT; rewrite ?ACE; first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM N HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC TB CXI; lia]).
  intros st2 RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' GR.
  unfold getfrom_ret_w, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP in GR. cbv zeta in GR.
  destruct GR as (FPLE & mu' & mfa' & ncnt & sj' & stm' & stn' & UD & MUB & MUM' & NCE & NC0 & NCS & FD & NEWB & NEWM & NEWMOD & NLE & AR & JR & GC2 & ST2E
                  & MU2 & WM2 & MI2 & ST2 & MTX2 & REG2 & EXH2 & STN2 & STATS2 & LSJ2 & STM2 & CH2 & AZU2 & AZF2 & MC2).
  box UD. box FD. box NCE. box ST2E. unname_sp.
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RT.
  assert (SHF : shad (afreearr L c + c_mapped_free_array (get_cls st1 c)) + shlen (mfa' - c_mapped_free_array (get_cls st1 c)) <= 0x10007fff8000
                /\ shad (aregion L c + c_mapped_user (get_cls st1 c)) + shlen (mu' - c_mapped_user (get_cls st1 c)) <= 0x10007fff8000
                /\ 0x2008fff7000 <= shad (afreearr L c + c_mapped_free_array (get_cls st1 c))
                /\ 0x2008fff7000 <= shad (aregion L c + c_mapped_user (get_cls st1 c))).
  { unfold afreearr, aregion, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296. rewrite !shad_div, !shlen_div. unfold ASHOFF.
    clear -SP1 SP2 HC MU MUB MFA NF NEWB NEWM. Z.div_mod_to_equations. lia. }
  destruct SHF as (SHF1 & SHF2 & SHF3 & SHF4).
  assert (GEO : aregion_info L c = al_space_beg L + 137438953472 + c * 128 /\ aregion L c = al_space_beg L + c * 4294967296 /\ afreearr L c = al_space_beg L + c * 4294967296 + 3758096384).
  { unfold aregion_info, afreearr, aregion, K_REGION, K_FREEARR_OFF, K_SPACE_SIZE, ARI_STRIDE. change (2^32) with 4294967296. change (2^37) with 137438953472. repeat split; reflexivity. }
  destruct GEO as (RIE & RBE & FAE).
  xport FR MU2 WM2 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE RBE FAE ACE T0 T1 MU MUB NF MFA NEWB NEWM SHF1 SHF2 N Y TIC TB SHF3 SHF4; lia).
  xport REC MU2 WM2 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE RBE FAE ACE T0 T1 MU MUB NF MFA NEWB NEWM SHF1 SHF2 N Y TIC TB SHF3 SHF4; lia).
  clear ST MI MC MTX REG EXH STN STATS STM FL FJ CH AZU AZF.
  NodesAAndSysStepF.SysStepF.iprefix. ret_norm.
  step. if_lit.
  snapshot [(acache_addr L c, acache_addr L c + 4)]%Z MUc WMc.
  box MTX2. box REG2. box EXH2. box STN2. box CH2. box STATS2. box STM2. box AR. box MU2. clear MUN WM.
  step.
  unbox MU2.
  carry AR MUc WMc ltac:(rewrite length_app, fvals_length, LFL, FAE, ACE; ub TSP; clear -SP1 SP2 HC T0 T1 NF NC0 NEWB Y TIC TB; lia).
  carry MTX2 MUc WMc ltac:(ub TSP; clear -SP1 SP2 HC RIE ACE T0 T1 Y TIC TB; lia).
  carry REG2 MUc WMc ltac:(ub TSP; clear -SP1 SP2 HC RIE ACE T0 T1 Y TIC TB; lia).
  carry EXH2 MUc WMc ltac:(ub TSP; clear -SP1 SP2 HC RIE ACE T0 T1 Y TIC TB; lia).
  carry STN2 MUc WMc ltac:(ub TSP; clear -SP1 SP2 HC RIE ACE T0 T1 Y TIC TB; lia).
  carry CH2 MUc WMc ltac:(rewrite length_app, !length_skipn, length_app, fvals_length, LFL, LCH, ACE; clear -HC NC0 N NLE NF; lia).
  carry STATS2 MUc WMc ltac:(rewrite LSJ2, ACE; clear -HC; lia).
  carry STM2 MUc WMc ltac:(rewrite ACE; clear -HC; lia).
  lazymatch goal with |- evtF _ _ ?P _ => remember P as PP eqn:HPP end.
  refresh RSTK. do 5 step.
  lazymatch goal with FRM : rw_cells segs ?mm (bv_unsigned sp + -32) _, STK : stk segs _ lo _ |- _ => release_frame FRM
    STK (bv_unsigned sp) end.
  subst PP. apply evtF_done. eapply KONT.
  unfold refill_tail_ret_w, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP. cbv zeta. fold n.
  split; [exact FPLE|]. exists mu', mfa', ncnt, sj', stm', stn'.
  split. { with_box UD ltac:(destruct DX as [Emu|(LT1 & LT & Emu & ZN & FI & G1 & G2 & BW)];
           [ left; exact Emu
           | right; split; [exact LT1|]; split; [exact LT|]; split; [exact Emu|]; split; [| split; [| split; [exact G1| split; [exact G2| exact BW]]]];
             [ eapply rw_cells_transport; [exact ZN | exact MUc | exact WMc |]; cbn [disjoint_from cells_size csize
               Nat.add]; rewrite ?Z2Nat.id by (clear -MUB; lia)
             | eapply fill_frame; [exact FI | exact MUc | exact WMc |]; intros _; cbn [disjoint_from] ];
             ub TSP; rewrite RBE, ACE in *; clear -SPR CEIL LO SP1 SP2 HC T0 T1 MU MUB SHF2 Y TIC TB SHF3 SHF4; rewrite ?shad_div, ?shlen_div in *; unfold ASHOFF in *; Z.div_mod_to_equations; lia ]). }
  split; [exact MUB|]. split; [exact MUM'|]. split; [unboxed NCE|]. split; [exact NC0|]. split; [exact NCS|].
  split. { with_box FD ltac:(destruct DX as [Emfa|(LT & Emfa & FI & G1 & G2 & BW)];
           [ left; exact Emfa
           | right; split; [exact LT|]; split; [exact Emfa|]; split; [| split; [exact G1| split; [exact G2| exact BW]]];
             eapply fill_frame; [exact FI | exact MUc | exact WMc |]; intros _; cbn [disjoint_from];
             ub TSP; rewrite FAE, ACE in *; clear -SPR CEIL LO SP1 SP2 HC T0 T1 MFA NF NEWB NEWM SHF1 Y TIC TB; rewrite ?shad_div, ?shlen_div in *; unfold ASHOFF in *; Z.div_mod_to_equations; lia ]). }
  split; [exact NEWB|]. split; [exact NEWM|]. split; [exact NEWMOD|]. split; [exact NLE|].
  split; [exact AR|].
  split. { eapply junk_frame; [exact JR | exact MUc | exact WMc |]. intros _; cbn [disjoint_from]. rewrite FAE, ACE. ub TSP; clear -SP1 SP2 HC T0 T1 NF NC0 MFA NEWB NEWM Y TIC TB; lia. }
  split; [exact GC2|]. split; [unboxed ST2E|].
  split. { eapply munch_trans; [eapply munch_weaken; [| exact MU2] | eapply munch_weaken; [| exact MUc]]; unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  split; [exact WM2|]. split; [assumption|]. split; [assumption|].
  split; [exact MTX2|]. split; [exact REG2|]. split; [exact EXH2|]. split; [exact STN2|]. split; [exact STATS2|]. split; [exact LSJ2|]. split; [exact STM2|].
  split; [assumption|]. split; [exact CH2|].
  split. { eapply azero_frame; [exact AZU2 | exact MUc | exact WMc |]. intros _; cbn [disjoint_from]. rewrite RBE, ACE. rewrite shad_div, shlen_div. unfold ASHOFF.
           ub TSP; clear -SP1 SP2 HC T0 T1 MU MUB Y TIC TB; Z.div_mod_to_equations; lia. }
  split. { eapply azero_frame; [exact AZF2 | exact MUc | exact WMc |]. intros _; cbn [disjoint_from]. rewrite FAE, ACE. rewrite shad_div, shlen_div. unfold ASHOFF.
           ub TSP; clear -SP1 SP2 HC T0 T1 MFA NF NEWB NEWM Y TIC TB; Z.div_mod_to_equations; lia. }
  eapply m3_cells_frame; [exact MC2 | exact MUc | exact WMc |]. ub TCX. unfold AIMG_HI, AIMG_LO.
  apply Forall_cons; [cbn [fst snd]; rewrite ACE; clear -CX0 CX1 T0 T1 TIC HC Y TB CXI; with_band CX0 ltac:(lia) | apply Forall_nil].
Qed.

Definition refill_ret_w (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c lo : Z) (fl chunks0 : list word)
  (cnt : Z -> Z) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  exists m1, munch ((bv_unsigned sp - 672, bv_unsigned sp) :: ic_W L 1 31)%Z m m1 /\ wmono segs m m1
  /\ refill_tail_ret_w L RNG sp (init_cache st) c lo fl chunks0 m1 st2 RNG' m'
  /\ (forall j, 1 <= j <= 31 -> j <> c -> arec_hdr_w L m' j (cnt j) (max_cached j) (size_of_class j)).


Lemma refill_tailK_w : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a5x a6x a7x s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3x t4x t5x t6 (a3x : word)
    (F : bvmap 5 word) fc (m m1 : amem) (L : alayout) (st st1 : astate) (c lo cntc : Z) (cnt : Z -> Z) (sj fl chunks0 : list word) (stm stn : word) (fj fr0 : list byte),
  let r := get_cls st c in let S := size_of_class c in let n := max_cached c / 2 in let CHK := acache_addr L c + 16 in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  st1 = init_cache st ->
  ATOP <= lo -> lo <= bv_unsigned sp - 672 -> tp = Z_to_bv 64 (s____environ + 0xd0) ->
  m3_cells L m ->
  rw_cells segs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (RI + 72) [C8 stn] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (al_t L + 2792) [C8 stm] ->
  u32arr segs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  u32arr segs m CHK chunks0 -> length chunks0 = 16%nat ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L)
    4096 -> rng RNG RI 128 ->
  rng RNG FA mfa ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      refill_ret_w L RNG sp st c lo fl chunks0 cnt m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k (put_cls c (cls_set_count (n - 1) (cls_set_num_freed (c_num_freed (get_cls st2 c)
        - n) (get_cls st2 c))) st2) true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  munch ((bv_unsigned sp - 672, bv_unsigned sp) :: ic_W L 1 31)%Z m m1 -> wmono segs m m1 -> mem_inv segs m1 ->
  stk segs m1 lo (bv_unsigned sp + -32) ->
  rw_cells segs m1 (bv_unsigned sp + -32) [CB 8 fr0; C8 s1; C8 s0; C8 ra] ->
  rw_cells segs m1 (acache_addr L c) [C4 (Z_to_bv 64 cntc); C4 (Z_to_bv 64 (max_cached c)); C8 (Z_to_bv 64 S)] ->
  (forall j, 1 <= j <= 31 -> j <> c -> arec_hdr_w L m1 j (cnt j) (max_cached j) (size_of_class j)) ->
  evtF segs RNG (fun ms' => implS segs RNG (aembed ATOP (gfa_tree_w st1 c n k (fun st2 => k (put_cls c (cls_set_count (n
    - 1) (cls_set_num_freed (c_num_freed (get_cls st2 c) - n) (get_cls st2 c))) st2) true))) (epostF Q) ms')
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 (acache_addr L c)) s1
             (Z_to_bv 64 (al_t L + 208)) (Z_to_bv 64 (max_cached c)) (Z_to_bv 64 s__ZN6__asanL8instanceE) a3x (Z_to_bv
               64 c) a5x a6x a7x
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3x t4x t5x t6)
        F (Z_to_bv 64 (zr + 0x20)) fc None m1 (seg_rom segs)).
Proof using segs img_lo img_hi zr
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
  s__ZN6__asanL8instanceE s____environ azero fill_at junk_at m3_cells cache_refill_tree acache_addr ic_W ZCA ZOK rc
  azero_frame fill_frame junk_frame m3_cells_frame cache_refill_tree_gfa acache_addr_eq ic_W_nil ic_W_cons ZHGF.
  ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @zr;
@s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm;
  @s__ZN6__asanL8instanceE; @s____environ; @azero; @fill_at; @junk_at; @m3_cells; @cache_refill_tree; @acache_addr;
  @ic_W; @ZCA; @ZOK; @rc; @azero_frame; @fill_frame; @junk_frame; @m3_cells_frame; @cache_refill_tree_gfa;
  @acache_addr_eq; @ic_W_nil; @ic_W_cons; @ZHGF]).
  intros until fr0. cbv zeta.
  intros E1 CEIL LO TP MC MTX REG EXH STN STATS LSJ STM FL LFL FL31 FJ CH LCH AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFA CXI TIC KONT MU1 WM1 MI1 ST1 FR1 REC1 RECS1. band_lin.
  pose proof T0 as TB. unfold sclr, KLS in TB.
  unfold AIMG_HI, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR. box TCX. box SCX. box TSP.
  pose proof (max_cached_range c ltac:(clear -HC; lia)) as [MCR MCE].
  assert (ACE : acache_addr L c = al_t L + 208 + c * 80) by apply acache_addr_eq.
  assert (GEO : aregion_info L c = al_space_beg L + 137438953472 + c * 128 /\ aregion L c = al_space_beg L + c * 4294967296 /\ afreearr L c = al_space_beg L + c * 4294967296 + 3758096384).
  { unfold aregion_info, afreearr, aregion, K_REGION, K_FREEARR_OFF, K_SPACE_SIZE, ARI_STRIDE. change (2^32) with 4294967296. change (2^37) with 137438953472. repeat split; reflexivity. }
  destruct GEO as (RIE & RBE & FAE).
  assert (WOK1 : Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv))
                  ((bv_unsigned sp - 672, bv_unsigned sp) :: ic_W L 1 31)%Z).
  { ub TCX. unfold AIMG_HI, AIMG_LO. apply Forall_cons; [cbn [fst snd]; clear -SPR CEIL LO CX0 CX1 T0 T1 TIC Y TB CXI; with_band CX0 ltac:(lia) |].
    rewrite !ic_W_cons, ic_W_nil. rewrite ?acache_addr_eq. repeat (apply Forall_cons; [cbn [fst snd]; clear -CX0 CX1 T0
      T1 TIC Y TB CXI; with_band CX0 ltac:(lia) |]). apply Forall_nil. }
  assert (GC1 : get_cls st1 c = get_cls st c) by (rewrite E1; apply init_cache_cls).
  assert (SB1 : a_space_beg st1 = al_space_beg L) by (rewrite E1, init_cache_space; exact SBE).
  eapply rw_cells_transport in MTX; [| exact MU1 | exact WM1 | icdj ltac:(ub TSP; rewrite ?RIE; rewrite ?acache_addr_eq;
    clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y TIC TB; lia)].
  eapply rw_cells_transport in REG; [| exact MU1 | exact WM1 | icdj ltac:(ub TSP; rewrite ?RIE; rewrite ?acache_addr_eq;
    clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y TIC TB; lia)].
  eapply rw_cells_transport in EXH; [| exact MU1 | exact WM1 | icdj ltac:(ub TSP; rewrite ?RIE; rewrite ?acache_addr_eq;
    clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y TIC TB; lia)].
  eapply rw_cells_transport in STN; [| exact MU1 | exact WM1 | icdj ltac:(ub TSP; rewrite ?RIE; rewrite ?acache_addr_eq;
    clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y TIC TB; lia)].
  eapply u64arr_transport in STATS; [| exact MU1 | exact WM1 | rewrite LSJ; icdj ltac:(rewrite ?acache_addr_eq; clear
    -SPR CEIL LO T0 T1 TIC TB; lia)].
  eapply rw_cells_transport in STM; [| exact MU1 | exact WM1 | icdj ltac:(rewrite ?acache_addr_eq; clear -SPR CEIL LO T0
    T1 TIC TB; lia)].
  eapply u32arr_transport in FL; [| exact MU1 | exact WM1 | rewrite LFL, FAE; icdj ltac:(ub TSP; rewrite
    ?acache_addr_eq; clear -SPR CEIL LO SP1 SP2 HC T0 T1 NF MFA Y TIC TB; lia)].
  eapply rw_cells_transport in FJ; [| exact MU1 | exact WM1 | rewrite FAE; icdj ltac:(ub TSP; rewrite ?acache_addr_eq;
    rewrite ?Z2Nat.id by (clear -NF MFA; lia); clear -SPR CEIL LO SP1 SP2 HC T0 T1 NF MFA Y TIC TB; lia)].
  eapply u32arr_transport in CH; [| exact MU1 | exact WM1 | rewrite LCH; icdj ltac:(rewrite ACE; clear -SPR CEIL LO T0
    T1 HC TIC TB; lia)].
  assert (MC1 : m3_cells L m1) by (eapply m3_cells_frame; [exact MC | exact MU1 | exact WM1 | exact WOK1]).
  assert (AZU1 : azero m1 (shad (aregion L c + c_mapped_user (get_cls st c))) (shlen (3758096384 - c_mapped_user (get_cls st c)))).
  { eapply azero_frame; [exact AZU | exact MU1 | exact WM1 |]. intros _. rewrite RBE.
    assert (B : shad (al_space_beg L + c * 4294967296 + c_mapped_user (get_cls st c)) + shlen (3758096384 - c_mapped_user (get_cls st c)) <= 17594333495296
                /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + c_mapped_user (get_cls st c)))
      by (rewrite shad_div, shlen_div; unfold ASHOFF; clear -SP1 SP2 HC MU MUX; Z.div_mod_to_equations; lia).
    icdj ltac:(rewrite ?acache_addr_eq; clear -SPR CEIL LO T0 T1 B TIC TB; lia). }
  assert (AZF1 : azero m1 (shad (afreearr L c + c_mapped_free_array (get_cls st c))) (shlen (536870912 - c_mapped_free_array (get_cls st c)))).
  { eapply azero_frame; [exact AZF | exact MU1 | exact WM1 |]. intros _. rewrite FAE.
    assert (B : shad (al_space_beg L + c * 4294967296 + 3758096384 + c_mapped_free_array (get_cls st c)) + shlen (536870912 - c_mapped_free_array (get_cls st c)) <= 17594333495296
                /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + c_mapped_free_array (get_cls st c)))
      by (rewrite shad_div, shlen_div; unfold ASHOFF; clear -SP1 SP2 HC MFA NF; Z.div_mod_to_equations; lia).
    icdj ltac:(rewrite ?acache_addr_eq; clear -SPR CEIL LO T0 T1 B TIC TB; lia). }
  clear MC AZU AZF.
  rewrite <- GC1 in REG, LFL, FJ, AZU1, AZF1, MU, MUX, MUM, AUM, NF, NFA, MFA, MFAM, RFA.
  eapply (refill_tail_w RNG k Q ra sp gp tp) with (lo := lo) (L := L);
  try lazymatch goal with
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- AIMG_HI <= al_ctx _ => assumption
       | |- stk _ _ _ _ => exact ST1
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- mem_inv _ _ => exact MI1
       | |- m3_cells _ _ => exact MC1
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR1
       | |- rw_cells _ _ (acache_addr _ _) _ => exact REC1
       | |- rw_cells _ _ (aregion_info _ _) _ => exact MTX
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => exact EXH
       | |- rw_cells _ _ (aregion_info _ _ + 72) _ => exact STN
       | |- rw_cells _ _ (afreearr _ _ + _) _ => exact FJ
       | |- rw_cells _ _ (al_t _ + 2792) _ => exact STM
       | |- u64arr _ _ _ _ => exact STATS
       | |- u32arr _ _ (afreearr _ _) _ => exact FL
       | |- u32arr _ _ _ _ => exact CH
       | |- Forall _ _ => exact FL31
       | |- length _ = _ => first [exact LSJ | exact LFL | exact LCH]
       | |- azero _ (shad (aregion _ _ + _)) _ => exact AZU1
       | |- azero _ (shad (afreearr _ _ + _)) _ => exact AZF1
       | |- a_space_beg _ = _ => exact SB1
       | |- rng _ img_lo (img_hi - img_lo) => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => exact RRI
       | |- rng _ (afreearr _ _) _ => exact RFA
       | |- rng _ (al_ctx _) _ => exact RCTX
       | |- rng _ (al_t _) _ => exact RT
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       | |- forall st2, _ => idtac
       end.
  all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
            first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC TB CXI; lia]).
  intros * TR. eapply KONT. exists m1. split; [exact MU1|]. split; [exact WM1|]. split; [rewrite <- E1; exact TR|].
  intros j Hj Hjc. unfold refill_tail_ret_w, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP in TR. cbv zeta in
    TR.
  destruct TR as (_ & mu' & mfa' & ncnt & sj' & stm' & stn' & _ & MUB & _ & _ & NC0 & _ & _ & NEWB & NEWM & _ & NLE & _ & _ & _ & _ & MUT & WMT & _).
  eapply rw_cells_transport; [exact (RECS1 j Hj Hjc) | exact MUT | exact WMT |]. cbn [disjoint_from cells_size csize
    Nat.add].
  rewrite RIE, RBE, FAE. rewrite ?acache_addr_eq.
  assert (B1 : shad (al_space_beg L + c * 4294967296 + c_mapped_user (get_cls st1 c)) + shlen (mu' - c_mapped_user (get_cls st1 c)) <= 17594333495296
             /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + c_mapped_free_array (get_cls st1 c)) + shlen (mfa' - c_mapped_free_array (get_cls st1 c)) <= 17594333495296
             /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + c_mapped_user (get_cls st1 c))
             /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + c_mapped_free_array (get_cls st1 c)))
    by (rewrite !shad_div, !shlen_div; unfold ASHOFF; clear -SP1 SP2 HC MU MUB MFA NF NEWB NEWM; Z.div_mod_to_equations; lia).
  destruct B1 as (B1 & B2 & B3 & B4).
  ub TSP; clear -SPR CEIL LO SP1 SP2 HC T0 T1 MU MUB NF NC0 MFA NEWB NEWM NLE MCR Hj Hjc B1 B2 B3 B4 Y TIC TB. lia.
Qed.

Local Ltac acc_hint ::=
  lazymatch goal with
  | |- acc_in _ (Z_to_bv 64 (acache_addr _ _ + _), _) =>
      lazymatch goal with RTH : rng _ (al_t _) 4096 |- _ => solve_acc_with RTH end
  end.
Lemma refill_w : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c lo : Z) (cnt : Z -> Z) (sj fl chunks0 : list word) (stm stn : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in let n := max_cached c / 2 in let CHK := acache_addr L c + 16 in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 672 ->
  mem_inv segs m -> tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 (al_t L + 208) -> a1 = Z_to_bv 64 (acache_addr L c) -> a2 = Z_to_bv 64 s__ZN6__asanL8instanceE -> a3 =
    Z_to_bv 64 c ->
  m3_cells L m ->
  rw_cells segs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m (RI + 72) [C8 stn] ->
  u64arr segs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells segs m (al_t L + 2792) [C8 stm] ->
  u32arr segs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells segs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  u32arr segs m CHK chunks0 -> length chunks0 = 16%nat ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L)
    4096 -> rng RNG RI 128 ->
  rng RNG FA mfa ->
  (forall j, 1 <= j <= 31 -> arec_hdr_w L m j (cnt j) (max_count st j) (if a_cinit st then size_of_class j else 0)) ->
  AIMG_HI <= al_ctx L ->
  iclr (al_t L) 4096 ->
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      refill_ret_w L RNG sp st c lo fl chunks0 cnt m st2 RNG' m' ->
      implS segs RNG' (aembed ATOP (k (put_cls c (cls_set_count (n - 1) (cls_set_num_freed (c_num_freed (get_cls st2 c)
        - n) (get_cls st2 c))) st2) true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom segs))) ->
  implS segs RNG (aembed ATOP (cache_refill_tree st c k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 zr) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi zr
s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm
  s__ZN6__asanL8instanceE s____environ azero fill_at junk_at m3_cells cache_refill_tree acache_addr ic_W ZCA ZOK rc
  azero_frame fill_frame junk_frame m3_cells_frame cache_refill_tree_gfa acache_addr_eq ic_W_nil ic_W_cons ZHGF.
  ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @zr;
@s__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16GetFromAllocatorEPNS_14AllocatorStatsEmPjm;
  @s__ZN6__asanL8instanceE; @s____environ; @azero; @fill_at; @junk_at; @m3_cells; @cache_refill_tree; @acache_addr;
  @ic_W; @ZCA; @ZOK; @rc; @azero_frame; @fill_frame; @junk_frame; @m3_cells_frame; @cache_refill_tree_gfa;
  @acache_addr_eq; @ic_W_nil; @ic_W_cons; @ZHGF]).
  intros until fj. cbv zeta.
  intros ST CEIL LO MI TP -> -> -> -> MC MTX REG EXH STN STATS LSJ STM FL LFL FL31 FJ CH LCH AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFA RECS CXI TIC KONT. band_lin.
  pose proof T0 as TB. unfold sclr, KLS in TB.
  rewrite cache_refill_tree_gfa. cbv zeta.
  replace (max_count (init_cache st) c) with (max_cached c) by (unfold max_count; rewrite init_cache_cinit; reflexivity).
  pose proof (@refill_tailK_w RNG R k Q ra sp gp tp) as TK.
  unfold AIMG_HI, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  pose proof (RECS c ltac:(clear -HC; lia)) as REC. unfold arec_hdr_w in REC.
  pose proof (max_cached_range c ltac:(clear -HC; lia)) as [MCR MCE].
  assert (ACE : acache_addr L c = al_t L + 208 + c * 80) by apply acache_addr_eq.
  pose proof (munch_refl [(bv_unsigned sp - 672, bv_unsigned sp)]%Z m) as MUN. pose proof (wmono_refl segs m) as WM.
  NodesAAndSysStepF.SysStepF.iprefix.
  carve_frame 32%nat ST.
  refresh RSTK.
  box MTX. box REG. box EXH. box STN. box STATS. box STM. box FL. box FJ. box CH.
  step. step. step. step.
  step. step. step.
  unfold max_count in REC, RECS |- *. revert REC RECS. destruct (a_cinit st) eqn:CI; intros REC RECS.
  -
    rewrite sx32_lit by (clear -MCR; lia).
    step. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by (clear -MCR; lia); [exfalso; clear -K0 MCR; lia|].
    unbox MTX. unbox REG. unbox EXH. unbox STN. unbox STATS. unbox STM. unbox FL. unbox FJ. unbox CH.
    eapply TK with (st := st) (lo := lo) (cnt := cnt); try eassumption.
    all: try lazymatch goal with
         | |- _ = init_cache _ => unfold init_cache; rewrite CI; reflexivity
         | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
         | |- munch _ _ _ => eapply munch_weaken; [| exact MUN]; unfold sub_fp; cbn [outside]; clear; intros x Hx; tauto
         | |- forall j, _ => intros j Hj Hjc; pose proof (RECS j Hj) as RJ; unfold arec_hdr_w in RJ |- *;
               eapply rw_cells_transport; [exact RJ | exact MUN | exact WM |]; cbn [disjoint_from cells_size csize
                 Nat.add]; rewrite ?acache_addr_eq; clear -SPR CEIL LO T0 T1 Hj TIC TB; lia
         end.
    all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
              first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL LO CEIL TIC TB CXI; lia]).
  -
    rewrite sx32_lit by (clear; lia).
    step. if_lit.
    zstep.
    setreg 11 (Z_to_bv 64 (acache_addr L 1 + 8)) ltac:(rewrite ?acache_addr_eq; f_equal; clear; lia).
    do 7 step.
    replace (Z_to_bv 64 32) with (Z_to_bv 64 (32 * 1) : word) by reflexivity.
    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 (1 - 16) : word) by reflexivity.
    step.
    eapply evtF_cut.
    { eapply (initcache_loop_w RNG 31%nat 1 L cnt); try reflexivity; try eassumption; try (clear -T0 T1 TIC TB;
      atop_facts; lia).
      intros j Hj. pose proof (RECS j Hj) as RJ. unfold arec_hdr_w in RJ |- *. cbn [negb] in RJ.
      eapply rw_cells_transport; [exact RJ | exact MUN | exact WM |]. cbn [disjoint_from cells_size csize Nat.add].
        rewrite ?acache_addr_eq. clear -SPR CEIL LO T0 T1 Hj TIC TB; lia. }
    cbv beta. intros ms' (a1' & a3' & a5' & t3' & t4' & t5' & m2 & -> & MUL & WML & MI2 & RECS2).
    pose proof (RECS2 c ltac:(clear -HC; lia)) as REC2. unfold arec_hdr_w in REC2.
    step. rewrite sx32_lit by (clear -MCR; lia).
    step.
    unbox MTX. unbox REG. unbox EXH. unbox STN. unbox STATS. unbox STM. unbox FL. unbox FJ. unbox CH.
    eapply TK with (st := st) (lo := lo) (cnt := cnt); try eassumption.
    all: try lazymatch goal with
         | |- _ = init_cache _ => unfold init_cache; rewrite CI; reflexivity
         | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
         | |- munch _ _ _ => eapply munch_cons_trans; [exact MUN | exact MUL]
         | |- wmono _ _ _ => eapply wmono_trans; [exact WM | exact WML]
         | |- stk _ _ _ _ => eapply stk_transport_disjoint; [exact ST | exact MUL | exact WML |]; apply
           ic_W_disjoint_gen_w; [rewrite ?acache_addr_eq; clear -SPR CEIL LO T0 T1 TIC TB; lia | clear; cbn; lia |
           clear; lia]
         | |- rw_cells _ _ (bv_unsigned _ + _) _ => eapply rw_cells_transport; [exact FR | exact MUL | exact WML |]; cbn
           [cells_size csize Nat.add];
               apply ic_W_disjoint_gen_w; [rewrite ?acache_addr_eq; clear -SPR CEIL LO T0 T1 TIC TB; lia | clear; cbn;
                 lia | clear; lia]
         | |- forall j, _ => intros j Hj Hjc; apply RECS2; exact Hj
         end.
    all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
              first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL LO CEIL TIC TB CXI; lia]).
Qed.
End CANSEC1.
End Refill.

(* The words of __sanitizer_ignore_free_hook, a hook stub that RunFreeHooks calls, the same in both builds;
   the other stub, __sanitizer_free_hook, is one `ret`, written in place in ZCA2 and ZOK2. *)

Section FreeHooks. Context {ZT : imgTopT}.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable zf : Z.
Variable s___sanitizer_ignore_free_hook : Z.
Variable s___sanitizer_free_hook : Z.
Variable s__ZN11__sanitizerL7MFHooksE : Z.
Hypothesis ZCA : code_at segs zf (fill zf (_ZN11__sanitizer12RunFreeHooksEPv_items s___sanitizer_ignore_free_hook
  s___sanitizer_free_hook s__ZN11__sanitizerL7MFHooksE)).
Hypothesis ZOK : items_okb zf 0 (_ZN11__sanitizer12RunFreeHooksEPv_items s___sanitizer_ignore_free_hook
  s___sanitizer_free_hook s__ZN11__sanitizerL7MFHooksE) = true.
Hypothesis ZCA1 : code_at segs s___sanitizer_ignore_free_hook (fill s___sanitizer_ignore_free_hook
  __sanitizer_ignore_free_hook_items).
Hypothesis ZOK1 : items_okb s___sanitizer_ignore_free_hook 0 __sanitizer_ignore_free_hook_items = true.
Hypothesis ZCA2 : code_at segs s___sanitizer_free_hook (fill s___sanitizer_free_hook RetWord.ret_code).
Hypothesis ZOK2 : items_okb s___sanitizer_free_hook 0 RetWord.ret_code = true.
Hypothesis ZRG_s__ZN11__sanitizerL7MFHooksE : (img_lo <= s__ZN11__sanitizerL7MFHooksE /\ s__ZN11__sanitizerL7MFHooksE +
  0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0x10000 <= img_lo /\ img_lo + (img_hi - img_lo) <= img_top)%Z.
Local Ltac zentry := try ret_norm; try lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 zf) _ _ _ _) =>
      replace (Z_to_bv 64 zf) with (Z_to_bv 64 (zf + 0)) by (rewrite Z.add_0_r; reflexivity)
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 s___sanitizer_ignore_free_hook) _ _ _ _) =>
      replace (Z_to_bv 64 s___sanitizer_ignore_free_hook) with (Z_to_bv 64 (s___sanitizer_ignore_free_hook + 0)) by
        (rewrite Z.add_0_r; reflexivity)
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 s___sanitizer_free_hook) _ _ _ _) =>
      replace (Z_to_bv 64 s___sanitizer_free_hook) with (Z_to_bv 64 (s___sanitizer_free_hook + 0)) by (rewrite
        Z.add_0_r; reflexivity)
  end.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Local Ltac zstep ::= zentry; land_align; pcnorm;
  first [ sstep8c ZCA ZOK | sstep8c ZCA1 ZOK1 | sstep8c ZCA2 ZOK2 | zswap; first [ sstep8c ZCA ZOK | sstep8c ZCA1 ZOK1 |
    sstep8c ZCA2 ZOK2 ] ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN11__sanitizer12RunFreeHooksEPv_items : simpl never.
Local Arguments __sanitizer_ignore_free_hook_items : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= zentry; pcnorm;
  first [ sstep8_1 ZCA ZOK | sstep8_1 ZCA1 ZOK1 | sstep8_1 ZCA2 ZOK2 | zswap; first [ sstep8_1 ZCA ZOK | sstep8_1 ZCA1
    ZOK1 | sstep8_1 ZCA2 ZOK2 ] ].
Local Ltac amo_step ::= zstep.
Local Ltac if_lit ::= C78_general3And7More.C78_general3.PopPShared.if_lit_of_PopPShared.

Section CANSEC1. Context {rc : runConstT}.
Lemma run_free_hooks_w : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  rw_cells segs m (s__ZN11__sanitizerL7MFHooksE + 0x8) [C8 (Z_to_bv 64 0)] ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF segs RNG (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 zf) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi zf s___sanitizer_ignore_free_hook s___sanitizer_free_hook s__ZN11__sanitizerL7MFHooksE
  ZCA ZOK ZCA1 ZOK1 ZCA2 ZOK2 ZRG_s__ZN11__sanitizerL7MFHooksE ZIMG rc. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi;
  @zf; @s___sanitizer_ignore_free_hook; @s___sanitizer_free_hook; @s__ZN11__sanitizerL7MFHooksE; @ZCA; @ZOK; @ZCA1;
  @ZOK1; @ZCA2; @ZOK2; @ZRG_s__ZN11__sanitizerL7MFHooksE; @ZIMG; @rc]).
  intros until lo. intros ST CEIL LO MI HK RIMG RSTK.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  carve_frame 32%nat ST.
  do 4 step.
  step.
  step. step. step.
  step. if_lit.
  step. step. step.
  step. zstep. step. step. if_lit.
  step.
  do 5 step.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
End CANSEC1.
End FreeHooks.

Section QChunk. Context {ZT : imgTopT}.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable zq : Z.
Variable s__ZN6__asan16GetCurrentThreadEv : Z.
Variable s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE : Z.
Variable
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m :
  Z.
Variable d_340 : Z.
Variable d_344 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv : Z.
Variable s__ZN6__asanL8instanceE : Z.
Variable s____environ : Z.
Variable s___pthread_tsd_main : Z.
Variable s__ZN6__asanL14tsd_key_initedE : Z.
Variable s__ZN6__asanL7tsd_keyE : Z.
Variable s__ZN11__sanitizerL10stackStoreE : Z.
Variable depot_hi : Z.
(* The build's kit definitions al_nodes and al_store (its ABase.v): the depot's two regions. *)
Variables al_nodes al_store : alayout -> Z.
(* The build's depot interface: its predicate (adi_put and adi_frame below state its two facts). *)
Variable ADEPOT : alayout -> amem -> Prop.
Hypothesis ZCA : code_at segs zq (fill zq
  (_ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE_items
  s__ZN6__asan16GetCurrentThreadEv s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  d_340 d_344 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv)).
Hypothesis ZOK : items_okb zq 0
  (_ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE_items
  s__ZN6__asan16GetCurrentThreadEv s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  d_340 d_344 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv) = true.
Hypothesis ZRG_s__ZN6__asanL8instanceE : (img_lo <= s__ZN6__asanL8instanceE /\ s__ZN6__asanL8instanceE + 0x1000 <=
  img_hi)%Z.
Hypothesis ZRG_s____environ : (img_lo <= s____environ /\ s____environ + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___pthread_tsd_main : (img_lo <= s___pthread_tsd_main /\ s___pthread_tsd_main + 0x800 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL14tsd_key_initedE : (img_lo <= s__ZN6__asanL14tsd_key_initedE /\
  s__ZN6__asanL14tsd_key_initedE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL7tsd_keyE : (img_lo <= s__ZN6__asanL7tsd_keyE /\ s__ZN6__asanL7tsd_keyE + 0x1000 <=
  img_hi)%Z.
Hypothesis ZRG_s__ZN11__sanitizerL10stackStoreE : (img_lo <= s__ZN11__sanitizerL10stackStoreE /\
  s__ZN11__sanitizerL10stackStoreE + 0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0x10000 <= img_lo /\ img_lo + (img_hi - img_lo) <= img_top)%Z.
(* Order facts between address Variables: the depot's end lies in the image box. *)
Hypothesis ZORD : (depot_hi <=? img_hi)%Z = true.
Local Ltac zentry := try lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 zq) _ _ _ _) =>
  replace (Z_to_bv 64 zq) with (Z_to_bv 64 (zq + 0)) by (rewrite Z.add_0_r; reflexivity) end.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Local Ltac zstep ::= zentry; land_align; pcnorm;
  first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE_items :
  simpl never.
Local Ltac StepFAndExecF.StepF.step ::= zentry; pcnorm;
  first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK ].
Local Ltac amo_step ::= zstep.
Local Ltac if_lit ::= C78_general3And7More.C78_general3.PopPShared.if_lit_of_PopPShared.
Local Ltac kq_end := apply evtF_done; lazymatch goal with HQ : boxed (forall ms' : machine_state, _ -> ?K ms') |- ?K _
  =>
  let H := fresh "HK" in pose proof HQ as H; unbox H; apply H end.

Section CANSEC1. Context {rc : runConstT}.
(* The two facts of the build's depot interface (module ADepot_iface: depot_put_stmt with depot_put_post's body,
   depot_frame_stmt): each link gives adi_put DI and adi_frame DI of its interface DI. *)
Hypothesis adi_put : forall (L : alayout) RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
  s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo T sz pc : Z) (tb : list word) (tr : list Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 1024 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 T -> a1 = Z_to_bv 64 sz ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  u64arr segs m T tb -> length tb = 255%nat ->
  map bv_unsigned (firstn (S (length tr)) tb) = pc :: tr ->
  In (pc :: tr) (al_U L) ->
  bv_unsigned sp <= T -> T + 2040 <= 2^47 ->
  ADEPOT L m ->
  AIMG_HI <= al_nodes L -> al_nodes L + 1048576 <= ATOP -> AIMG_HI <= al_store L -> al_store L + 8388608 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG T 2040 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 ->
  evtF segs RNG (fun ms' : machine_state => exists (id : Z) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 id) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch ([((bv_unsigned sp) - 1024, (bv_unsigned sp)); (s__ZN11__sanitizerL10stackStoreE, depot_hi);
    (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z) m m' /\ wmono segs m m' /\ mem_inv segs
      m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ 0 < id < 2^31
    /\ ADEPOT L m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE) fc None m (seg_rom segs)).
Hypothesis adi_frame : forall L m m' (W : list (Z * Z)),
    ADEPOT L m -> munch W m m' -> wmono segs m m' ->
    Forall (fun iv => forall a, fst iv <= a < snd iv ->
                         ~ (s__ZN11__sanitizerL10stackStoreE <= a < depot_hi) /\ ~ (al_nodes L <= a < al_nodes L +
                           1048576)
                         /\ ~ (al_store L <= a < al_store L + 8388608)) W ->
    ADEPOT L m'.
(* The fact of the build's ABytes.v that the walk uses: each link gives its build's lemma. *)
Hypothesis rw_cells_C4C4_to_C8 : forall m A z,
  0 <= z < 2^32 ->
  rw_cells segs m A [C4 (Z_to_bv 64 z); C4 (Z_to_bv 64 0)] -> rw_cells segs m A [C8 (Z_to_bv 64 z)].
Definition ZHGCT_T : Prop := zhb (zhyp 0 (forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
  s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ctx t lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 0xd0) ->
  rw_cells segs m s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m s__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m (s____environ + 0x78) [C8 (Z_to_bv 64 s___pthread_tsd_main)] ->
  rw_cells segs m s___pthread_tsd_main [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 t) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
        t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan16GetCurrentThreadEv) fc None m (seg_rom segs)))).
Hypothesis ZHGCT : ZHGCT_T.
Definition ZH_get_current_thread_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
  s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ctx t lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 0xd0) ->
  rw_cells segs m s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] ->
  rw_cells segs m s__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m (s____environ + 0x78) [C8 (Z_to_bv 64 s___pthread_tsd_main)] ->
  rw_cells segs m s___pthread_tsd_main [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF segs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 t) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
        t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN6__asan16GetCurrentThreadEv) fc None m (seg_rom segs)) := ZHGCT.

Lemma qchunk_w : forall (L : alayout) (t hm S : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
  s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n ctx b1 actx lo sz pc : Z) (uw top bot : word) (tb : list word) (tr : list Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 - 1024 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 s__ZN6__asanL8instanceE -> a1 = Z_to_bv 64 hm -> a3 = Z_to_bv 64 S ->
  rw_cells segs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
    ->
  rw_cells segs m (hm + 16) [C8 uw] -> 0 <= b1 < 256 -> 0 <= n < 2^32 ->
  AIMG_HI <= hm -> hm + 24 <= ATOP ->
  rw_cells segs m s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] -> rw_cells segs m s__ZN6__asanL7tsd_keyE [C4
    (Z_to_bv 64 0)] ->
  rw_cells segs m (s____environ + 0x78) [C8 (Z_to_bv 64 s___pthread_tsd_main)] -> rw_cells segs m s___pthread_tsd_main
    [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] -> rw_cells segs m (ctx + 8) [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m t [C8 (Z_to_bv 64 ctx); C8 top; C8 bot] ->
  0 < ctx -> AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  rw_cells segs m S [C8 (Z_to_bv 64 (S + 16)); C4 (Z_to_bv 64 sz); C4 (Z_to_bv 64 0)] ->
  u64arr segs m (S + 16) tb -> length tb = 255%nat ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  map bv_unsigned (firstn (Datatypes.S (length tr)) tb) = pc :: tr -> In (pc :: tr) (al_U L) ->
  bv_unsigned sp <= S -> S + 2056 <= 2^47 ->
  ADEPOT L m ->
  AIMG_HI <= al_nodes L -> al_nodes L + 1048576 <= ATOP -> AIMG_HI <= al_store L -> al_store L + 8388608 <= ATOP ->
  (hm + 24 <= al_nodes L \/ al_nodes L + 1048576 <= hm) -> (hm + 24 <= al_store L \/ al_store L + 8388608 <= hm) ->
  (hm + 24 <= t \/ t + 4096 <= hm) -> (hm + 24 <= ctx \/ ctx + 4096 <= hm) ->
  (t + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= t) -> (t + 4096 <= al_store L \/ al_store L + 8388608 <= t) ->
  (ctx + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= ctx) -> (ctx + 4096 <= al_store L \/ al_store L + 8388608 <= ctx) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG S 2056 -> rng RNG ctx 4096 -> rng RNG
    t 4096 -> rng RNG hm 24 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 ->
  forall KQ : machine_state -> Prop, (forall ms' : machine_state, (exists (id : Z) t0 t1 t2 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (s__ZN6__asanL8instanceE + 0x2d8)) (Z_to_bv 64 (t + 80))
      (Z_to_bv 64 (t + 208)) (Z_to_bv 64 S)
                  (Z_to_bv 64 hm) (Z_to_bv 64 n) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
             s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m)
               fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 1072, bv_unsigned sp); (hm + 16, hm + 24); (s__ZN11__sanitizerL10stackStoreE, depot_hi);
      (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (hm + 16) [C8 (Z_to_bv 64 id)] /\ 0 < id < 2^31
    /\ ADEPOT L m') -> KQ ms') ->
  evtF segs RNG KQ
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 zq) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi zq s__ZN6__asan16GetCurrentThreadEv s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE
  s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  d_340 d_344 s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv
  s__ZN6__asanL8instanceE s____environ s___pthread_tsd_main s__ZN6__asanL14tsd_key_initedE s__ZN6__asanL7tsd_keyE
  s__ZN11__sanitizerL10stackStoreE depot_hi al_nodes al_store ADEPOT ZCA ZOK ZRG_s__ZN6__asanL8instanceE
  ZRG_s____environ ZRG_s___pthread_tsd_main ZRG_s__ZN6__asanL14tsd_key_initedE ZRG_s__ZN6__asanL7tsd_keyE
  ZRG_s__ZN11__sanitizerL10stackStoreE ZIMG ZORD rc adi_put adi_frame rw_cells_C4C4_to_C8 ZHGCT. ltac2:(PinC.pin_clear
  [@segs; @img_lo; @img_hi; @zq; @s__ZN6__asan16GetCurrentThreadEv; @s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE;
  @s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m;
  @d_340; @d_344; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv;
  @s__ZN6__asanL8instanceE; @s____environ; @s___pthread_tsd_main; @s__ZN6__asanL14tsd_key_initedE;
  @s__ZN6__asanL7tsd_keyE; @s__ZN11__sanitizerL10stackStoreE; @depot_hi; @al_nodes; @al_store; @ADEPOT; @ZCA; @ZOK;
  @ZRG_s__ZN6__asanL8instanceE; @ZRG_s____environ; @ZRG_s___pthread_tsd_main; @ZRG_s__ZN6__asanL14tsd_key_initedE;
  @ZRG_s__ZN6__asanL7tsd_keyE; @ZRG_s__ZN11__sanitizerL10stackStoreE; @ZIMG; @ZORD; @rc; @adi_put; @adi_frame;
  @rw_cells_C4C4_to_C8; @ZHGCT]).
  intros until tr. intros ST CEIL LO MI TP -> -> -> HD UW B1 N H0 H1 TI TK T88 TSD CT CT8 TT CX0 C0 C1 T0 T1 SO TB LTB SZ SZB TR TU SPS STOP
         DEP N0 N1 R0 R1 DHN DHR DHT DHC DTN DTS DCN DCS RIMG RSTK RS RCTX RT RH RND RSR. intros KQ HKQ. box HKQ.
           band_lin.
  pose proof ZORD as ZO. apply Z.leb_le in ZO.
  unfold AIMG_HI in *.
  pose proof (munch_refl [(bv_unsigned sp - 1072, bv_unsigned sp); (hm + 16, hm + 24);
    (s__ZN11__sanitizerL10stackStoreE, depot_hi); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L +
    8388608)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 1072, bv_unsigned sp)]%Z m) as MU0. pose proof (wmono_refl segs m) as WM0.
  carve_frame 48%nat ST.
  do 7 step.
  step. lstep. step. step. if_lit.
  step. step.
  box RT. box RH. box RS.
  box DHN. box DHR. box DHT. box DHC. box DTN. box DTS. box DCN. box DCS.
  step. call_sp ZH_get_current_thread_spec;
    [exact ST | exact CEIL | lia | exact MI | exact TP | exact TI | exact TK | exact T88 | exact TSD | exact CT | lia | exact C1 | solve_rng | ].
  unbox RT. unbox RH. unbox RS. rename POST into ST. try rename MI0 into MI.
  step. if_cases K0; zify_cond K0; [exfalso; lia|].
  step. step.
  rw_split SO 1%nat SOa SOb. apply rw_cells_C4C4_to_C8 in SOb; [|lia].
  step. lstep. step. step.
  box RT. box RH. box RCTX.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (DEP1 : ADEPOT L mm)
      by (eapply (adi_frame); [exact DEP| exact MU0| exact WM0|];
          constructor; [| constructor]; cbn [fst snd]; intros a Ha; unfold AIMG_HI in *; lia) end.
  clear MU0 WM0 DEP.
  snapshot [(bv_unsigned sp - 1072, bv_unsigned sp); (s__ZN11__sanitizerL10stackStoreE, depot_hi); (al_nodes L, al_nodes
    L + 1048576); (al_store L, al_store L + 8388608)]%Z MUs WMs.
  box HD. box UW. box CT. box CT8. box TT.
  step. call_sp (adi_put L);
    [exact ST | exact CEIL | lia | exact MI | exact TP | reflexivity | reflexivity | exact SZ | exact SZB | exact TB | exact LTB | exact TR | exact TU
    | lia | lia | exact DEP1 | exact N0 | exact N1 | exact R0 | exact R1 | solve_rng | solve_rng | ].
  unbox RT. unbox RH. unbox RCTX. try rename MI0 into MI. clear DEP1.
  unbox DHN. unbox DHR. unbox DHT. unbox DHC. unbox DTN. unbox DTS. unbox DCN. unbox DCS.
  carry HD MUs WMs ltac:(clear -DHN DHR H0 H1 CEIL LO SPR ZO ZIMG ZRG_s__ZN11__sanitizerL10stackStoreE; lia).
  carry UW MUs WMs ltac:(clear -DHN DHR H0 H1 CEIL LO SPR ZO ZIMG ZRG_s__ZN11__sanitizerL10stackStoreE; lia).
  carry CT MUs WMs ltac:(clear -DCN DCS C0 C1 CEIL LO SPR ZO ZIMG ZRG_s__ZN11__sanitizerL10stackStoreE; lia).
  carry CT8 MUs WMs ltac:(clear -DCN DCS C0 C1 CEIL LO SPR ZO ZIMG ZRG_s__ZN11__sanitizerL10stackStoreE; lia).
  carry TT MUs WMs ltac:(clear -DTN DTS T0 T1 CEIL LO SPR ZO ZIMG ZRG_s__ZN11__sanitizerL10stackStoreE; lia).
  clear MUs WMs.
  match goal with H : stk segs ?mm lo _ |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into ST end.
  match goal with H : ADEPOT L ?mm |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into DEP2 end.
  match goal with H : 0 < ?i < 2 ^ 31 |- _ => rename H into ID; rename i into id end.
  zstep. zstep. zstep. zstep.
  rewrite Z.lor_0_l. rewrite (Z.mod_small id 4294967296) by lia.
  snapshot [(hm + 16, hm + 24)]%Z MU1 WM1.
  step.
  zstep. lstep. lstep. zstep. zstep.
  zstep. zstep. rewrite Z.lor_0_l.
  step. step.
  do 8 step.
  release_frame FR ST (bv_unsigned sp).
  kq_end. finish.
  - exact UW.
  - lia.
  - lia.
  - eapply (adi_frame); [exact DEP2| exact MU1| exact WM1|].
    constructor; [|constructor]. cbn [fst snd]. intros a Ha. unfold AIMG_HI in *. lia.
Qed.
End CANSEC1.
End QChunk.

Section Dealloc. Context {ZT : imgTopT}.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable zd : Z.
Variable s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE : Z.
Variable s__ZN11__sanitizer12RunFreeHooksEPv : Z.
Variable d_236 : Z.
Variable s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE : Z.
Variable s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE : Z.
Variable s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_ : Z.
Variable s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE : Z.
Variable d_496 : Z.
Variable d_516 : Z.
Variable s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE : Z.
Variable s__ZN6__asan21GetCurrentThreadStatsEv : Z.
Variable s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE : Z.
Variable d_664 : Z.
Variable d_668 : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy : Z.
Variable s__ZN6__asanL8instanceE : Z.
Variable s____environ : Z.
Variable s___pthread_tsd_main : Z.
Variable s__ZN6__asanL14tsd_key_initedE : Z.
Variable s__ZN6__asanL7tsd_keyE : Z.
Variable s__ZN11__sanitizerL7MFHooksE : Z.
Hypothesis ZCAF : code_at segs zd (fill zd
  (_ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_items s__ZN6__asanL8instanceE
  s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE)).
Hypothesis ZOKF : items_okb zd 0 (_ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_items
  s__ZN6__asanL8instanceE s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE) =
  true.
Hypothesis ZCA : code_at segs s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE
  (fill s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE
  (_ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_items
  s__ZN11__sanitizer12RunFreeHooksEPv d_236 s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE
  s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_
  s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE d_496 d_516
  s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan21GetCurrentThreadStatsEv
  s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE d_664 d_668
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy)).
Hypothesis ZOK : items_okb s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE 0
  (_ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_items
  s__ZN11__sanitizer12RunFreeHooksEPv d_236 s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE
  s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_
  s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE d_496 d_516
  s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan21GetCurrentThreadStatsEv
  s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE d_664 d_668
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy) = true.
Hypothesis ZRG_s__ZN6__asanL8instanceE : (img_lo <= s__ZN6__asanL8instanceE /\ s__ZN6__asanL8instanceE + 0x1000 <=
  img_hi)%Z.
Hypothesis ZRG_s____environ : (img_lo <= s____environ /\ s____environ + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___pthread_tsd_main : (img_lo <= s___pthread_tsd_main /\ s___pthread_tsd_main + 0x800 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL14tsd_key_initedE : (img_lo <= s__ZN6__asanL14tsd_key_initedE /\
  s__ZN6__asanL14tsd_key_initedE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL7tsd_keyE : (img_lo <= s__ZN6__asanL7tsd_keyE /\ s__ZN6__asanL7tsd_keyE + 0x1000 <=
  img_hi)%Z.
Hypothesis ZRG_s__ZN11__sanitizerL7MFHooksE : (img_lo <= s__ZN11__sanitizerL7MFHooksE /\ s__ZN11__sanitizerL7MFHooksE +
  0x1000 <= img_hi)%Z.
Hypothesis ZIMG : (0x10000 <= img_lo /\ img_lo + (img_hi - img_lo) <= img_top)%Z.
Local Ltac zentry := try lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 zd) _ _ _ _) =>
      replace (Z_to_bv 64 zd) with (Z_to_bv 64 (zd + 0)) by (rewrite Z.add_0_r; reflexivity)
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64
    s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE) _ _ _ _) =>
      replace (Z_to_bv 64 s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE)
        with (Z_to_bv 64 (s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE +
        0)) by (rewrite Z.add_0_r; reflexivity)
  end.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Local Ltac zstep ::= zentry; land_align; pcnorm;
  first [ sstep8c ZCA ZOK | sstep8c ZCAF ZOKF | zswap; first [ sstep8c ZCA ZOK | sstep8c ZCAF ZOKF ] ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments _ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_items : simpl
  never.
Local Arguments _ZN6__asan9asan_freeEPvPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE_items : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= zentry; pcnorm;
  first [ sstep8_1 ZCA ZOK | sstep8_1 ZCAF ZOKF | zswap; first [ sstep8_1 ZCA ZOK | sstep8_1 ZCAF ZOKF ] ].
Local Ltac amo_step ::= zstep.
Local Ltac if_lit ::= C78_general3And7More.C78_general3.PopPShared.if_lit_of_PopPShared.
Local Ltac kq_end := apply evtF_done; lazymatch goal with HQ : boxed (forall ms' : machine_state, _ -> ?K ms') |- ?K _
  =>
  let H := fresh "HK" in pose proof HQ as H; unbox H; apply H end.
Local Ltac amo_stepA AMO ::= land_align; pcnorm; let HF := fresh "HF" in sfetchq ZCA ZOK HF; first [ sstep_amoadd HF | sstep_lr HF | sstep_sc HF ]; zsimp; pcnorm.
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read segs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok segs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write segs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

Section CANSEC1. Context {rc : runConstT}.
(* The facts of the build's module AKitQ (ck/C7_1.v, ck/C8_1.v) that the walk uses: each link gives its build's
   lemma. *)
Hypothesis rw_hdr_to_C4 : forall m A (b0 b1 : Z) cs, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  rw_cells segs m A (C1 (Z_to_bv 8 b0) :: C1 (Z_to_bv 8 b1) :: C2 (Z_to_bv 64 0) :: cs) ->
  rw_cells segs m A (C4 (Z_to_bv 64 (b0 + 256 * b1)) :: cs).
Hypothesis rw_C4_to_hdr : forall m A (b0 b1 : Z) cs, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  rw_cells segs m A (C4 (Z_to_bv 64 (b0 + 256 * b1)) :: cs) ->
  rw_cells segs m A (C1 (Z_to_bv 8 b0) :: C1 (Z_to_bv 8 b1) :: C2 (Z_to_bv 64 0) :: cs).
Hypothesis byte0_of_word : forall s0 hi, 0 <= s0 < 256 -> 0 <= hi -> Z.land (s0 + 256 * hi) 255 = s0.
Hypothesis byte0_cas : forall s0 s1 hi, 0 <= s0 < 256 -> 0 <= s1 < 256 -> 0 <= hi ->
  Z.lxor (s0 + 256 * hi) (Z.land (Z.lxor (s0 + 256 * hi) s1) 255) = s1 + 256 * hi.
Definition ZHRF_T : Prop := zhb (zhyp 0 (forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
  s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  rw_cells segs m (s__ZN11__sanitizerL7MFHooksE + 0x8) [C8 (Z_to_bv 64 0)] ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF segs RNG (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer12RunFreeHooksEPv) fc None m (seg_rom segs)))).
Hypothesis ZHRF : ZHRF_T.
Definition ZH_run_free_hooks_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
  s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv segs m ->
  rw_cells segs m (s__ZN11__sanitizerL7MFHooksE + 0x8) [C8 (Z_to_bv 64 0)] ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF segs RNG (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 s__ZN11__sanitizer12RunFreeHooksEPv) fc None m (seg_rom segs)) := ZHRF.
Hypothesis ZHTS_D : ZHTS_T segs img_lo img_hi s__ZN6__asan21GetCurrentThreadStatsEv s____environ s___pthread_tsd_main
  s__ZN6__asanL14tsd_key_initedE s__ZN6__asanL7tsd_keyE.

Lemma dealloc_w : forall (t hm S : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
  s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n b1 actx ctx lo : Z) (uw : word) (sj : list word),
  stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 0xd0) ->
  a0 = Z_to_bv 64 (hm + 16) -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 1 ->
  rw_cells segs m hm [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
    ->
  rw_cells segs m (hm + 16) [C8 uw] -> 0 <= b1 < 256 -> Z.land b1 3 = 1 -> 0 <= n < 2^32 -> hm mod 16 = 0 ->
  AIMG_HI <= hm -> hm + 24 <= ATOP ->
  rw_cells segs m (s__ZN11__sanitizerL7MFHooksE + 0x8) [C8 (Z_to_bv 64 0)] ->
  rw_cells segs m s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] -> rw_cells segs m s__ZN6__asanL7tsd_keyE [C4
    (Z_to_bv 64 0)] ->
  rw_cells segs m (s____environ + 0x78) [C8 (Z_to_bv 64 s___pthread_tsd_main)] -> rw_cells segs m s___pthread_tsd_main
    [C8 (Z_to_bv 64 ctx)] ->
  rw_cells segs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  u64arr segs m (t + 2800) sj -> length sj = 46%nat ->
  (hm + 24 <= t \/ t + 4096 <= hm) -> (hm + 24 <= ctx \/ ctx + 4096 <= hm) -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 -> rng RNG
    hm 24 ->
  forall KQ : machine_state -> Prop, (forall ms' : machine_state, (exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m' (sj' :
    list word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s__ZN6__asanL8instanceE) (Z_to_bv 64 hm) (Z_to_bv 64 (hm + 16))
      (Z_to_bv 64 S)
                  a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
               s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE) fc None m'
               (seg_rom segs)
    /\ munch [(bv_unsigned sp - 96, bv_unsigned sp); (hm, hm + 4); (hm + 16, hm + 24); (t + 2800, t + 2800 + 368)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64
      actx)]
    /\ rw_cells segs m' (hm + 16) [C8 (Z_to_bv 64 18446744069414584320)]
    /\ u64arr segs m' (t + 2800) sj' /\ length sj' = 46%nat) -> KQ ms') ->
  evtF segs RNG KQ
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 zd) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi zd
  s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE
  s__ZN11__sanitizer12RunFreeHooksEPv d_236 s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE
  s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_
  s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE d_496 d_516
  s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE
  s__ZN6__asan21GetCurrentThreadStatsEv
  s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE d_664 d_668
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy s__ZN6__asanL8instanceE s____environ s___pthread_tsd_main
  s__ZN6__asanL14tsd_key_initedE s__ZN6__asanL7tsd_keyE s__ZN11__sanitizerL7MFHooksE ZCAF ZOKF ZCA ZOK
  ZRG_s__ZN6__asanL8instanceE ZRG_s____environ ZRG_s___pthread_tsd_main ZRG_s__ZN6__asanL14tsd_key_initedE
  ZRG_s__ZN6__asanL7tsd_keyE ZRG_s__ZN11__sanitizerL7MFHooksE ZIMG rc rw_hdr_to_C4 rw_C4_to_hdr byte0_of_word byte0_cas
  ZHRF ZHTS_D. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @zd;
  @s__ZN6__asan9Allocator10DeallocateEPvmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeE;
  @s__ZN11__sanitizer12RunFreeHooksEPv; @d_236; @s__ZN6__asan16ReportDoubleFreeEmPN11__sanitizer18BufferedStackTraceE;
  @s__ZN6__asan32IsAllocDeallocMismatchSuppressedEPKN11__sanitizer10StackTraceE;
  @s__ZN6__asan23ReportAllocTypeMismatchEmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeES3_;
  @s__ZN6__asan21ReportFreeNotMallocedEmPN11__sanitizer18BufferedStackTraceE; @d_496; @d_516;
  @s__ZN6__asan27ReportNewDeleteTypeMismatchEmmmPN11__sanitizer18BufferedStackTraceE;
  @s__ZN6__asan21GetCurrentThreadStatsEv;
  @s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE; @d_664; @d_668;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy; @s__ZN6__asanL8instanceE; @s____environ; @s___pthread_tsd_main;
  @s__ZN6__asanL14tsd_key_initedE; @s__ZN6__asanL7tsd_keyE; @s__ZN11__sanitizerL7MFHooksE; @ZCAF; @ZOKF; @ZCA; @ZOK;
  @ZRG_s__ZN6__asanL8instanceE; @ZRG_s____environ; @ZRG_s___pthread_tsd_main; @ZRG_s__ZN6__asanL14tsd_key_initedE;
  @ZRG_s__ZN6__asanL7tsd_keyE; @ZRG_s__ZN11__sanitizerL7MFHooksE; @ZIMG; @rc; @rw_hdr_to_C4; @rw_C4_to_hdr;
  @byte0_of_word; @byte0_cas; @ZHRF; @ZHTS_D]).
  intros until sj. intros ST CEIL LO MI TP -> -> -> HD UW B1 B13 N AL H0 H1 HK TI TK T88 TSD CT CX0 C0 C1 T0 T1 STATS
    LSJ DHT DHC CT2 RIMG RSTK RCTX RT RH. intros KQ HKQ. box HKQ. band_lin.
  unfold AIMG_HI in *.
  pose proof (munch_refl [(bv_unsigned sp - 96, bv_unsigned sp); (hm, hm + 4); (hm + 16, hm + 24); (t + 2800, t + 2800 + 368)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  word_range sp SPR.
  do 4 step. zstep. do 5 step.
  carve_frame 64%nat ST.
  do 9 step.
  step. if_cases K0; zify_cond K0; [exfalso; lia|].
  do 6 step. zstep. step.
  replace (hm + 16 + -16) with hm by lia.
  box RT. box RCTX. box RH.
  step. call_sp ZH_run_free_hooks_spec; [exact ST| exact CEIL| lia| exact MI| exact HK| solve_rng|].
  unbox RT. unbox RCTX. unbox RH. rename POST into ST. try rename MI0 into MI.
  step. if_lit.
  zstep. zstep. step. step. step.
  zstep. zstep. zstep.
  replace ((Z.shiftl hm 3 mod 18446744073709551616) mod 32) with 0 by (rewrite Z.shiftl_mul_pow2 by lia; Z.div_mod_to_equations; lia).
  change (bv_swrap 32 (Z.shiftl 255 0)) with 255. change (bv_swrap 32 (Z.shiftl 3 0)) with 3. change (bv_swrap 32 (Z.shiftl 2 0)) with 2.
  apply (rw_hdr_to_C4 _ _ 2 b1 _ ltac:(lia) ltac:(lia)) in HD.
  assert (AMO : amo_aligned AW (Z_to_bv 64 hm) = true) by (apply amo_alignedW_intro; [lia| Z.div_mod_to_equations; lia]).
  amo_stepA AMO. rewrite sx32_lit by lia.
  zstep. rewrite (byte0_of_word 2 b1) by lia.
  step. if_lit.
  zstep. zstep. zstep.
  rewrite (byte0_cas 2 3 b1) by lia.
  amo_stepA AMO.
  step. if_lit.
  apply (rw_C4_to_hdr _ _ 3 b1 _ ltac:(lia) ltac:(lia)) in HD.
  step. zstep. step.
  lstep. rewrite (Z_to_bv_unsigned 8 b1), (bv_wrap_small 8 b1) by (unfold bv_modulus; cbn; lia).
  zstep. rewrite B13.
  step. if_lit.
  zstep. step. step. if_lit.
  box RT. box RH.
  step. call_sp (ZH_thread_stats_spec segs img_lo img_hi s__ZN6__asan21GetCurrentThreadStatsEv s____environ
    s___pthread_tsd_main s__ZN6__asanL14tsd_key_initedE s__ZN6__asanL7tsd_keyE ZHTS_D);
    [exact ST| exact CEIL| lia| exact MI| exact TP| exact TI| exact TK| exact T88| exact TSD| exact CT| lia| exact C1| exact T0| exact T1| solve_rng|].
  unbox RT. unbox RH. rename POST into ST. try rename MI0 into MI.
  lstep. lstep.
  aload STATS 4 (t + 2800 + 32).
  aload STATS 3 (t + 2800 + 24).
  zstep. zstep. rewrite Z.lor_0_l. zstep. zstep.
  astore STATS 3.
  astore STATS 4.
  step. step. step. step.
  do 10 step.
  release_frame FR ST (bv_unsigned sp).
  kq_end. finish.
  - exact STATS.
  - rewrite !upd_length. exact LSJ.
Qed.
End CANSEC1.
End Dealloc.
