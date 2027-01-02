(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Startup_glue Z_kit Z_dview Zp_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState ZProg DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZGp_dinit_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wq := (Z_to_bv 64).
Local Notation b0 := (Z_to_bv 8 0).

From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_dinit_kit.
Lemma zgk_le1_orc : forall junk off, 0 <= off -> off + 1 <= Z.of_nat (length junk) ->
  [Z_to_bv 8 (init_u8 (orc junk) off 0)] = sub junk (Z.to_nat off) 1.
Proof. exact P.Zp_dinit_kit.le1_orc. Qed.
Lemma zgk_le2_orc : forall junk off, 0 <= off -> off + 2 <= Z.of_nat (length junk) ->
  le2 (Z_to_bv 64 (init_u16 (orc junk) off 0)) = sub junk (Z.to_nat off) 2.
Proof. exact P.Zp_dinit_kit.le2_orc. Qed.
Lemma zgk_le4_orc_s : forall junk off, 0 <= off -> off + 4 <= Z.of_nat (length junk) ->
  le4 (Z_to_bv 64 (swrap32 (init_u32 (orc junk) off 0))) = sub junk (Z.to_nat off) 4.
Proof. exact P.Zp_dinit_kit.le4_orc_s. Qed.
Lemma zgk_le8_orc_s : forall junk off, 0 <= off -> off + 8 <= Z.of_nat (length junk) ->
  le8 (Z_to_bv 64 (swrap64 (init_u64 (orc junk) off 0))) = sub junk (Z.to_nat off) 8.
Proof. exact P.Zp_dinit_kit.le8_orc_s. Qed.
Lemma zgk_avct_orc : forall junk (fc dl : arr) off n, 0 <= off -> 0 <= n -> off + 4 * n <= Z.of_nat (length junk) ->
  (forall i, 0 <= i < n -> arr_get fc i = ole (orc junk) (off + 4 * i) 2) ->
  (forall i, 0 <= i < n -> arr_get dl i = ole (orc junk) (off + 4 * i + 2) 2) ->
  u16s (avct fc dl n) = sub junk (Z.to_nat off) (Z.to_nat (4 * n)).
Proof. exact P.Zp_dinit_kit.avct_orc. Qed.
Lemma zgk_av32_orc_s : forall junk (a : arr) off n, 0 <= off -> 0 <= n -> off + 4 * n <= Z.of_nat (length junk) ->
  (forall i, 0 <= i < n -> arr_get a i = swrap32 (ole (orc junk) (off + 4 * i) 4)) ->
  u32s (av32 a n) = sub junk (Z.to_nat off) (Z.to_nat (4 * n)).
Proof. exact P.Zp_dinit_kit.av32_orc_s. Qed.
Lemma zgk_arr_u8_of_get : forall junk off n i, arr_get (arr_u8_of (orc junk) off 1 n) i = orc junk (off + i).
Proof. exact P.Zp_dinit_kit.arr_u8_of_get. Qed.
Lemma zgk_arr_u16_of_get : forall junk off stride n i, arr_get (arr_u16_of (orc junk) off stride n) i = ole (orc junk) (off + stride * i) 2.
Proof. exact P.Zp_dinit_kit.arr_u16_of_get. Qed.
Lemma zgk_arr_s32_of_get : forall junk off stride n i, arr_get (arr_s32_of (orc junk) off stride n) i = swrap32 (ole (orc junk) (off + stride * i) 4).
Proof. exact P.Zp_dinit_kit.arr_s32_of_get. Qed.

Section S.
Variable segs : list Segment.

Section Recast.
Variable I : dimg.
Variable m : mem.
Variable As : Z.
Variable junk : list byte.
Variable b : blk.
Variable cs : cstrm.
Hypothesis H : rw_cells segs m As [CB (Z.to_nat 5968) junk].
Local Notation g := (orc junk).
Local Notation s0 := (ds_of_oracle (orc junk) b cs).
Local Notation L0 := (mkDL 0 As 0 0 0 0 0 0 0 0 0).

Lemma recast_len : length junk = Z.to_nat 5968.
Proof.
 exact (proj1 (proj1 (proj1 H))).
Qed.

Lemma recast_lenZ : Z.of_nat (length junk) = 5968.
Proof.
 rewrite recast_len. lia.
Qed.

Local Ltac prep GA off n :=
  pose proof recast_len as LEN; pose proof recast_lenZ as LENZ;
  pose proof H as H'; rewrite <- LEN in H';
  pose proof (cb_subZ segs m As junk off n H' ltac:(lia) ltac:(lia) ltac:(lia)) as GA; clear H' LEN.

Lemma recast_A :
  rw_cells segs m As (dsA_raw (jw junk 0) (jw junk 16) (jw junk 32) (jw junk 56) (jw junk 96) (jw junk 112) (jw junk 120) s0
                         (jp junk 12 4) (jp junk 52 4) (jp junk 73 3) (jp junk 92 4) (jp junk 148 4)).
Proof.
  prep GA 0 212. rewrite Z.add_0_r in GA.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsA_raw, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsA_raw, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match].
    rewrite ?zgk_le1_orc by lia.
    rewrite ?zgk_le8_orc_s, ?le8_orc, ?zgk_le4_orc_s, ?le4_orc by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 0) (Z.to_nat 212))).
    change (sub junk (Z.to_nat 0) (Z.to_nat 212)) with (sub junk (Z.to_nat 0) (sum_nat [8;4;4;8;8;8;8;4;4;8;8;1;3;4;4;4;4;4;8;8;8;8;4;4;4;4;4;4;8;4;4;4;4;4;4;4;4;4;4;4;4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_Bi :
  rw_cells segs m (As + 2904) (dsBi_cells s0 (jw junk 2904) (jw junk 2920) (jw junk 2928) (jw junk 2944) (jw junk 2952) (jw junk 2968)
                                  (jp junk 2916 4) (jp junk 2940 4) (jp junk 2964 4)).
Proof.
  prep GA 2904 72.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsBi_cells, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsBi_cells, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_l_max_code ds_d_max_code ds_bl_max_code].
    rewrite ?le8_orc, ?zgk_le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 2904) (Z.to_nat 72))).
    change (sub junk (Z.to_nat 2904) (Z.to_nat 72)) with (sub junk (Z.to_nat 2904) (sum_nat [8;4;4;8;8;4;4;8;8;4;4;8]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Lemma recast_C : rw_cells segs m (As + 5300) (dsC_cells s0).
Proof.
  prep GA 5300 8.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsC_cells. cbn [cells_wf cell_wf]. auto.
  - unfold dsC_cells.
    cbn [cells_bytes cbytes ds_of_oracle ds_heap_len ds_heap_max].
    rewrite ?zgk_le4_orc_s by lia.
    rewrite (app_nil_r (sub junk (Z.to_nat 5300) (Z.to_nat 8))).
    change (sub junk (Z.to_nat 5300) (Z.to_nat 8)) with (sub junk (Z.to_nat 5300) (sum_nat [4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Hypothesis HZ : forall k, 8 <= Z.of_nat k < 5968 -> nth k junk b0 = b0.

Lemma sub_zero : forall n off, 8 <= Z.of_nat off -> Z.of_nat off + Z.of_nat n <= 5968 -> sub junk off n = repeat b0 n.
Proof.
  induction n as [|n IH]; intros off H8 Hn; [reflexivity|].
  pose proof recast_lenZ as LEN.
  rewrite sub_S by lia. rewrite HZ by lia. cbn [repeat]. f_equal. apply IH; lia.
Qed.

Lemma sub_zeroZ : forall off n, 8 <= off -> off + Z.of_nat n <= 5968 -> sub junk (Z.to_nat off) n = repeat b0 n.
Proof. intros off n H8 Hn. apply sub_zero; lia. Qed.

Lemma recast_D :
  rw_cells segs m (As + 5881) (dsD_raw (jw junk 5888) s0 (jp junk 5881 7) (jp junk 5908 4) (jp junk 5938 2) (jp junk 5944 4) (jp junk 5960 4)).
Proof.
  prep GA 5881 87.
  eapply rw_cells_recastG; [exact GA| |].
  - unfold dsD_raw, jp. cbn [cells_wf cell_wf]. repeat split; apply sub_length; lia.
  - unfold dsD_raw, jw, jp.
    cbn [cells_bytes cbytes ds_of_oracle ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water].
    rewrite ?le8_orc, ?zgk_le4_orc_s, ?le4_orc, ?zgk_le2_orc by lia.
    assert (ZA : le4 (Z_to_bv 64 0) = sub junk (Z.to_nat 5948) 4) by (rewrite sub_zeroZ by lia; reflexivity).
    assert (ZB : le4 (Z_to_bv 64 0) = sub junk (Z.to_nat 5964) 4) by (rewrite sub_zeroZ by lia; reflexivity).
    assert (ZH : sub junk (Z.to_nat 5944) 8 = sub junk (Z.to_nat 5952) 8) by (rewrite !sub_zeroZ by lia; reflexivity).
    rewrite ZA at 1. rewrite ZB. rewrite ZH.
    rewrite (app_nil_r (sub junk (Z.to_nat 5881) (Z.to_nat 87))).
    change (sub junk (Z.to_nat 5881) (Z.to_nat 87)) with (sub junk (Z.to_nat 5881) (sum_nat [7;8;4;4;4;4;8;8;4;4;2;2;4;4;4;8;4;4]%nat)).
    rewrite <- concat_subs_eq by lia. reflexivity.
Qed.

Local Ltac arr_prep GA off n :=
  prep GA off n; apply u8arr_of_rw_cells in GA.

Lemma recast_lt : dlt segs m L0 s0.
Proof.
  arr_prep GA 212 2292.
  unfold dlt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_ltree_fc ds_dyn_ltree_dl].
  rewrite (zgk_avct_orc junk _ _ 212 573) by (try lia; intros i Hi; rewrite zgk_arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_dt : ddt segs m L0 s0.
Proof.
  arr_prep GA 2504 244.
  unfold ddt, u16arr. cbn [dl_As ds_of_oracle ds_dyn_dtree_fc ds_dyn_dtree_dl].
  rewrite (zgk_avct_orc junk _ _ 2504 61) by (try lia; intros i Hi; rewrite zgk_arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_bt : dbt segs m L0 s0.
Proof.
  arr_prep GA 2748 156.
  unfold dbt, u16arr. cbn [dl_As ds_of_oracle ds_bl_tree_fc ds_bl_tree_dl].
  rewrite (zgk_avct_orc junk _ _ 2748 39) by (try lia; intros i Hi; rewrite zgk_arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_blc : dblc segs m L0 s0.
Proof.
  arr_prep GA 2976 32.
  unfold dblc, u16arr. cbn [dl_As ds_of_oracle ds_bl_count].
  rewrite (av16_orc junk _ 2976 16) by (try lia; intros i Hi; rewrite zgk_arr_u16_of_get; f_equal; lia). exact GA.
Qed.
Lemma recast_heap : dheap segs m L0 s0.
Proof.
  prep GA 3008 2292. apply u8arr_of_rw_cells in GA.
  unfold dheap, u32arr. cbn [dl_As ds_of_oracle ds_heap].
  destruct GA as [GB GW]. split.
  - rewrite (zgk_av32_orc_s junk _ 3008 573) by (try lia; intros i Hi; rewrite zgk_arr_s32_of_get; f_equal; f_equal; lia). exact GB.
  - rewrite av32_length. rewrite sub_length in GW by lia. exact GW.
Qed.
Lemma recast_dep : ddep segs m L0 s0.
Proof.
  arr_prep GA 5308 573.
  unfold ddep. cbn [dl_As ds_of_oracle ds_depth].
  rewrite (zgk_av8_orc junk _ 5308 573) by (try lia; intros i Hi; rewrite zgk_arr_u8_of_get; reflexivity). exact GA.
Qed.
End Recast.
End S.
