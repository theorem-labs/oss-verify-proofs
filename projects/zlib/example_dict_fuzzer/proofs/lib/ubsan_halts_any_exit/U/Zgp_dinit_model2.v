(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from part of projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_dinit_modelG.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with lemmas of its own, for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst
  ZTaint.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Lemma RK0_set_po : forall s po, RK0 (set_pending_out s po) = RK0 s.
Proof. intros s po. reflexivity. Qed.
Definition s_raw (G : N -> Z -> Z) : deflate_state := ds_of_oracle (G 0%N) 0%N dinit_cs.
Definition dinit2G_of (G : N -> Z -> Z) (wb ml lv st : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 wb ml lv st 8.
Definition zsG : zstrm := mkZS 0 0 1 2 MSG_NULL.
Definition spre2G (G : N -> Z -> Z) (po : Z) (wb ml lv st : Z) : deflate_state :=
  set_pending_out (s_fin (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 wb ml) lv st 8) po.
Lemma dinit2G_state_eq : forall G po wb ml lv st, LM (tr_init (RK0 (spre2G G po wb ml lv st))) = dinit2G_of G wb ml lv st.
Proof.
  intros. unfold spre2G. rewrite RK0_set_po. unfold dinit2G_of.
  apply (dFg_eq 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 wb ml lv st 8).
Qed.
Lemma spre2G_facts : forall G po wb ml lv st,
  deflateStateCheck (spre2G G po wb ml lv st) = false /\ ds_wrap (spre2G G po wb ml lv st) = 1 /\ ds_level (spre2G G po wb ml lv st) = lv
  /\ ds_w_size (spre2G G po wb ml lv st) = Z.shiftl 1 wb /\ ds_hash_size (spre2G G po wb ml lv st) = Z.shiftl 1 (ml + 7).
Proof. intros. repeat split; reflexivity. Qed.
Lemma spre2G_dlens : forall G po wb ml lv st (L : dlay), 0 <= wb -> 0 <= ml ->
  dl_ws L = Z.shiftl 1 wb -> dl_hs L = Z.shiftl 1 (ml + 7) -> dl_lb L = Z.shiftl 1 (ml + 6) -> dlens L (spre2G G po wb ml lv st).
Proof.
  intros G po wb ml lv st L Hwb Hml E1 E2 E3.
  assert (P1 : 0 <= Z.shiftl 1 wb) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  assert (P2 : 0 <= Z.shiftl 1 (ml + 7)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  assert (P3 : 0 <= Z.shiftl 1 (ml + 6)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  constructor; cbn -[Z.shiftl Z.add Z.sub Z.mul]; rewrite ?E1, ?E2, ?E3;
    rewrite ?arr_len_fill, ?arr_len_set, ?blk_bytes_len, ?blk_ush_len, ?arr_u16_of_len, ?arr_s32_of_len, ?arr_u8_of_len; try reflexivity; try lia.
Qed.
Lemma dinit2G_sizes : forall wb ml, 9 <= wb <= 15 -> 1 <= ml <= 9 ->
  512 <= Z.shiftl 1 wb <= 32768 /\ 256 <= Z.shiftl 1 (ml + 7) <= 65536 /\ 128 <= Z.shiftl 1 (ml + 6) <= 32768
  /\ Z.shiftl 1 wb mod 8 = 0 /\ Z.shiftl 1 (ml + 7) mod 8 = 0 /\ Z.shiftl 1 (ml + 6) mod 8 = 0.
Proof.
  intros wb ml Hwb Hml. rewrite !Z.shiftl_1_l.
  assert (A : 2 ^ 9 <= 2 ^ wb <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (B : 2 ^ 8 <= 2 ^ (ml + 7) <= 2 ^ 16) by (split; apply Z.pow_le_mono_r; lia).
  assert (C : 2 ^ 7 <= 2 ^ (ml + 6) <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (MA : 2 ^ wb mod 8 = 0).
  { replace wb with (wb - 3 + 3) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8. apply Z_mod_mult. }
  assert (MB : 2 ^ (ml + 7) mod 8 = 0).
  { replace (ml + 7) with (ml + 4 + 3) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8. apply Z_mod_mult. }
  assert (MC : 2 ^ (ml + 6) mod 8 = 0).
  { replace (ml + 6) with (ml + 3 + 3) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8. apply Z_mod_mult. }
  change (2 ^ 9) with 512 in A. change (2 ^ 15) with 32768 in A. change (2 ^ 8) with 256 in B. change (2 ^ 16) with 65536 in B.
  change (2 ^ 7) with 128 in C. change (2 ^ 15) with 32768 in C.
  repeat split; lia.
Qed.
Local Notation wz := (Z_to_bv 64).
Lemma spre2G_A_cells : forall G po wb ml lv st L h1 h2 h3 h4 h5,
  dsA_cells L (spre2G G po wb ml lv st) h1 h2 h3 h4 h5 =
  [C8 (wz (dl_S L)); C4 (wz INIT_STATE); CB 4 h1;
   C8 (wz (dl_Ab L)); C8 (wz (Z.shiftl 1 (ml + 6) * 4)); C8 (wz (dl_Ab L + po));
   C8 (wz (init_u64 (G 0%N) 40 0)); C4 (wz 1); CB 4 h2; C8 (wz 0); C8 (wz (init_u64 (G 0%N) 64 0));
   C1 (Z_to_bv 8 8); CB 3 h3;
   C4 (wz (swrap32 (init_u32 (G 0%N) 76 0)));
   C4 (wz (Z.shiftl 1 wb)); C4 (wz wb); C4 (wz (Z.shiftl 1 wb - 1)); CB 4 h4;
   C8 (wz (dl_Aw L)); C8 (wz (init_u64 (G 0%N) 104 0));
   C8 (wz (dl_Ap L)); C8 (wz (dl_Ah L)); C4 (wz (init_u32 (G 0%N) 128 0));
   C4 (wz (Z.shiftl 1 (ml + 7))); C4 (wz (ml + 7)); C4 (wz (Z.shiftl 1 (ml + 7) - 1)); C4 (wz ((ml + 7 + 3 - 1) / 3)); CB 4 h5;
   C8 (wz (swrap64 (init_u64 (G 0%N) 152 0)));
   C4 (wz (init_u32 (G 0%N) 160 0));
   C4 (wz (init_u32 (G 0%N) 164 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 168 0)));
   C4 (wz (init_u32 (G 0%N) 172 0));
   C4 (wz (init_u32 (G 0%N) 176 0));
   C4 (wz (init_u32 (G 0%N) 180 0));
   C4 (wz (init_u32 (G 0%N) 184 0));
   C4 (wz (init_u32 (G 0%N) 188 0));
   C4 (wz (init_u32 (G 0%N) 192 0)); C4 (wz lv);
   C4 (wz st); C4 (wz (init_u32 (G 0%N) 204 0));
   C4 (wz (swrap32 (init_u32 (G 0%N) 208 0)))].
Proof. intros. reflexivity. Qed.
Lemma spre2G_D_cells : forall G po wb ml lv st L h0 h1 h2 h3 h4,
  dsD_cells L (spre2G G po wb ml lv st) h0 h1 h2 h3 h4 =
  [CB 7 h0; C8 (wz (dl_Ab L + Z.shiftl 1 (ml + 6)));
   C4 (wz (Z.shiftl 1 (ml + 6))); C4 (wz (init_u32 (G 0%N) 5900 0));
   C4 (wz ((Z.shiftl 1 (ml + 6) - 1) * 3)); CB 4 h1;
   C8 (wz (init_u64 (G 0%N) 5912 0));
   C8 (wz (init_u64 (G 0%N) 5920 0));
   C4 (wz (init_u32 (G 0%N) 5928 0));
   C4 (wz (init_u32 (G 0%N) 5932 0));
   C2 (wz (init_u16 (G 0%N) 5936 0)); CB 2 h2;
   C4 (wz (swrap32 (init_u32 (G 0%N) 5940 0)));
   CB 4 h3; C4 (wz 0);
   C8 (wz 0);
   CB 4 h4; C4 (wz 0)].
Proof. intros. reflexivity. Qed.
Lemma spre2G_Bi_cells : forall G po wb ml lv st, dsBi_cells (spre2G G po wb ml lv st) = dsBi_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spre2G_C_cells : forall G po wb ml lv st, dsC_cells (spre2G G po wb ml lv st) = dsC_cells (s_raw G).
Proof. intros. reflexivity. Qed.
Lemma spre2G_lt : forall G po wb ml lv st m L, dlt m L (s_raw G) -> dlt m L (spre2G G po wb ml lv st).   Proof. intros until L. intros H. exact H. Qed.
Lemma spre2G_dt : forall G po wb ml lv st m L, ddt m L (s_raw G) -> ddt m L (spre2G G po wb ml lv st).   Proof. intros until L. intros H. exact H. Qed.
Lemma spre2G_bt : forall G po wb ml lv st m L, dbt m L (s_raw G) -> dbt m L (spre2G G po wb ml lv st).   Proof. intros until L. intros H. exact H. Qed.
Lemma spre2G_blc : forall G po wb ml lv st m L, dblc m L (s_raw G) -> dblc m L (spre2G G po wb ml lv st). Proof. intros until L. intros H. exact H. Qed.
Lemma spre2G_heap : forall G po wb ml lv st m L, dheap m L (s_raw G) -> dheap m L (spre2G G po wb ml lv st). Proof. intros until L. intros H. exact H. Qed.
Lemma spre2G_dep : forall G po wb ml lv st m L, ddep m L (s_raw G) -> ddep m L (spre2G G po wb ml lv st). Proof. intros until L. intros H. exact H. Qed.
Lemma spre2G_win : forall G po wb ml lv st m L, dl_ws L = Z.shiftl 1 wb ->
  u8arr usegs m (dl_Aw L) (av8 (blk_bytes (G 1%N) (2 * dl_ws L)) (2 * dl_ws L)) -> dwin m L (spre2G G po wb ml lv st).
Proof. intros until L. intros E H. unfold dwin. cbn -[Z.shiftl Z.mul Z.add]. rewrite <- E. exact H. Qed.
Lemma spre2G_prev : forall G po wb ml lv st m L, dl_ws L = Z.shiftl 1 wb ->
  u16arr usegs m (dl_Ap L) (av16 (blk_ush (G 2%N) (dl_ws L)) (dl_ws L)) -> dprev m L (spre2G G po wb ml lv st).
Proof. intros until L. intros E H. unfold dprev. cbn -[Z.shiftl Z.mul Z.add]. rewrite <- E. exact H. Qed.
Lemma spre2G_head : forall G po wb ml lv st m L, dl_hs L = Z.shiftl 1 (ml + 7) ->
  u16arr usegs m (dl_Ah L) (av16 (blk_ush (G 3%N) (dl_hs L)) (dl_hs L)) -> dhead m L (spre2G G po wb ml lv st).
Proof. intros until L. intros E H. unfold dhead. cbn -[Z.shiftl Z.mul Z.add]. rewrite <- E. exact H. Qed.
Lemma spre2G_pend : forall G po wb ml lv st m L, dl_lb L = Z.shiftl 1 (ml + 6) ->
  u8arr usegs m (dl_Ab L) (av8 (blk_bytes (G 4%N) (dl_lb L * 4)) (dl_lb L * 4)) -> dpend m L (spre2G G po wb ml lv st).
Proof. intros until L. intros E H. unfold dpend. cbn -[Z.shiftl Z.mul Z.add]. rewrite <- E. exact H. Qed.
