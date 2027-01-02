(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AR.A.ZAr_fwmodelG — fill_window's model at every geometry, for the ASan deflate body twin
      (mmap-port,                  ; image-free copies of the plain tree's W5R/P/Zg_fw_modelG (slide_condG, fwAG,
      moreAG, fw_more_eqgG, fwA_factsgG, fill_window_eqgG) and W5R/P/Z_fw_slideG (fw_slide4G, ins_clampG,
      fw_slide_eqgG), over c13's              /               /              (the texts the twin's sources load), so
      the twin loads no plain-image W5R text)

    c13's P/Zg_fw_model pins these at 32768 / 32768 (Section ONE's [FW : fw_wf 32768 32768 d]); Z/FillWinModel's
    fw_wf / fw_slide / read_buf_wf / fw_insert_wf are generic in the sizes, so the G statements are the old ones with
    WS / HS for the sizes.  The [_old] lemmas tie each to c13's at 32768.  NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Asan.P.Z_fw_model Asan.P.Z_fw_slide Asan.P.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** The model split of fw_slide at any geometry *)
Definition fw_slide4G (s : deflate_state) (W more : Z) : deflate_state :=
  set_block_start (set_strstart (set_match_start
    (set_window s (arr_blit (ds_window s) 0 (ds_window s) W (W - more)))
    (wrap32 (ds_match_start s - W))) (ds_strstart s - W)) (ds_block_start s - W).

Definition ins_clampG (s : deflate_state) (W : Z) : Z :=
  if ds_strstart s - W <? ds_insert s then ds_strstart s - W else ds_insert s.

Lemma fw_slide_eqgG : forall s W H more, W <= ds_strstart s -> ds_w_size s = W -> ds_hash_size s = H ->
  0 <= more <= W -> W < 2 ^ 32 ->
  fw_slide s W more
  = set_prev (set_head (set_insert (fw_slide4G s W more) (ins_clampG s W)) (slide_hash_loop (Z.to_nat H) (ds_head s) H W))
             (slide_hash_loop (Z.to_nat W) (ds_prev s) W W).
Proof.
  intros s W H more SS WS HS HM W32. unfold fw_slide, fw_slide4G, ins_clampG. cbv zeta. dsred.
  destruct (ds_strstart s - W <? ds_insert s); unfold slide_hash; dsred; rewrite WS, HS, (wrap32_id (W - more)) by lia;
    [reflexivity|].
  destruct s; reflexivity.
Qed.

Lemma fw_slide4G_old : forall s more, fw_slide4G s 32768 more = fw_slide4 s more.
Proof. reflexivity. Qed.
Lemma ins_clampG_old : forall s, ins_clampG s 32768 = ins_clamp s.
Proof. reflexivity. Qed.

Definition slide_condG (WS : Z) (d : deflate_state) : bool := WS + (WS - 262) <=? ds_strstart d.
Definition fwAG (WS : Z) (d : deflate_state) : deflate_state := if slide_condG WS d then fw_slide d WS (fw_more d) else d.
Definition moreAG (WS : Z) (d : deflate_state) : Z := if slide_condG WS d then fw_more0 d + WS else fw_more0 d.

Lemma fwAG_old : forall d, fwAG 32768 d = fwA d. Proof. reflexivity. Qed.
Lemma moreAG_old : forall d, moreAG 32768 d = moreA d. Proof. reflexivity. Qed.

Section ONEG.
  Variables (WS HS : Z) (d : deflate_state).
  Hypothesis FW : fw_wf WS HS d.

  Lemma fw_more_eqgG : fw_more d = fw_more0 d /\ 0 <= fw_more0 d <= 2 * WS.
  Proof using WS HS d FW.
    pose proof (wf_wsz _ _ _ FW) as W2. pose proof (wf_sl _ _ _ FW) as SL. pose proof (wf_look _ _ _ FW) as LK.
    pose proof (wf_ins _ _ _ FW) as IN. pose proof (wf_wsr _ _ _ FW) as WR.
    unfold fw_more, fw_more0. rewrite W2 in *. split; [apply wrap32_id; lia| lia].
  Qed.

  Lemma fwA_factsgG : fw_wf WS HS (fwAG WS d) /\ ds_wrap (fwAG WS d) = ds_wrap d /\ ds_strm (fwAG WS d) = ds_strm d
    /\ ds_high_water (fwAG WS d) = ds_high_water d
    /\ moreAG WS d = ds_window_size (fwAG WS d) - ds_lookahead (fwAG WS d) - ds_strstart (fwAG WS d) /\ 0 <= moreAG WS d < 2 ^ 32
    /\ (moreAG WS d = 0 -> 262 < ds_lookahead (fwAG WS d))
    /\ (cs_avail_in (ds_strm (fwAG WS d)) <> 0 -> 262 <= ds_lookahead (fwAG WS d) + moreAG WS d).
  Proof using WS HS d FW.
    destruct fw_more_eqgG as [EM RM].
    pose proof (wf_wsz _ _ _ FW) as W2. pose proof (wf_sl _ _ _ FW) as SL. pose proof (wf_look _ _ _ FW) as LK.
    pose proof (wf_ins _ _ _ FW) as IN. pose proof (wf_wsr _ _ _ FW) as WR.
    unfold fwAG, moreAG, slide_condG. destruct (Z.leb_spec (WS + (WS - 262)) (ds_strstart d)) as [C|C].
    - destruct (fw_slide_wf WS HS d (fw_more d) FW ltac:(lia) ltac:(rewrite EM; unfold fw_more0; lia)) as (W' & (C1 & C2 & C3 & C4) & EL & ES).
      pose proof (wf_wsz _ _ _ W') as W2'.
      assert (EZ : ds_strm (fw_slide d WS (fw_more d)) = ds_strm d /\ ds_high_water (fw_slide d WS (fw_more d)) = ds_high_water d).
      { unfold fw_slide. cbv zeta. unfold slide_hash. destruct (_ <? _); dsred; split; reflexivity. }
      destruct EZ as [EZ EH].
      split; [exact W'|]. split; [exact C2|]. split; [exact EZ|]. split; [exact EH|].
      rewrite W2', EL, ES. unfold fw_more0 in *. rewrite W2 in *. split; [lia|]. split; [lia|]. split; intros; lia.
    - split; [exact FW|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      unfold fw_more0 in *. rewrite W2 in *. split; [lia|]. split; [lia|]. split; intros; lia.
  Qed.

  Theorem fill_window_eqgG : fill_window d = fill_window_high (fwB (fwAG WS d) (moreAG WS d)).
  Proof using WS HS d FW.
    destruct fw_more_eqgG as [EM RM]. destruct fwA_factsgG as (W' & _ & EZ & _ & EMA & RMA & ZLA & FULL).
    pose proof (wf_ws _ _ _ FW) as W1. pose proof (wf_wsr _ _ _ FW) as WR. pose proof (wf_ai _ _ _ W') as RA.
    pose proof (wf_sl _ _ _ W') as SL'. pose proof (wf_wsz _ _ _ W') as W2'.
    unfold fill_window. rewrite W1. change 263%nat with (S 262). rewrite fill_window_loop_step, fill_window_body_eq.
    rewrite W1. change (WS + (WS - MIN_LOOKAHEAD)) with (WS + (WS - 262)).
    assert (E1 : (if WS + (WS - 262) <=? ds_strstart d then (fw_slide d WS (fw_more d), wrap32 (fw_more d + WS)) else (d, fw_more d))
                 = (fwAG WS d, moreAG WS d)).
    { unfold fwAG, moreAG, slide_condG. destruct (WS + (WS - 262) <=? ds_strstart d); rewrite EM; [| reflexivity].
      f_equal. apply wrap32_id. pose proof (wf_sl _ _ _ FW). pose proof (wf_wsz _ _ _ FW). unfold fw_more0 in *. lia. }
    rewrite E1. unfold fwB. f_equal.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm (fwAG WS d))) 0) as [A0|A1]; [reflexivity|].
    pose proof (proj1 (read_buf_wf WS HS (fwAG WS d) (ds_strstart (fwAG WS d) + ds_lookahead (fwAG WS d)) (moreAG WS d) W' eq_refl ltac:(lia) ltac:(lia))) as W2.
    cbv zeta in W2.
    destruct (read_buf_small (fwAG WS d) (ds_strstart (fwAG WS d) + ds_lookahead (fwAG WS d)) (moreAG WS d)) as (R1 & R2 & R3 & R4 & R5 & _).
    revert W2 R1 R2 R3 R4 R5.
    generalize (read_buf (fwAG WS d) (RB_window (ds_strstart (fwAG WS d) + ds_lookahead (fwAG WS d))) (moreAG WS d)). intros [s2 n]. cbn [fst snd]. intros.
    destruct (fw_insert_wf WS HS (set_lookahead s2 (ds_lookahead s2 + n)) ltac:(unfold rb_len in R1; destruct W2; constructor; dsred; try assumption; destruct (Z.ltb_spec (moreAG WS d) (cs_avail_in (ds_strm (fwAG WS d)))); lia)) as (_ & _ & EL3 & _ & EA3).
    rewrite EL3, EA3. dsred. rewrite R3, R2.
    destruct (Z.eq_dec (cs_avail_in (ds_strm (fwAG WS d)) - rb_len (fwAG WS d) (moreAG WS d)) 0) as [Z0|Z1].
    - rewrite Z0. cbn [Z.eqb negb]. rewrite andb_false_r. reflexivity.
    -
      assert (En : n = moreAG WS d) by (unfold rb_len in R1, Z1; destruct (Z.ltb_spec (moreAG WS d) (cs_avail_in (ds_strm (fwAG WS d)))); lia).
      specialize (FULL A1).
      replace (ds_lookahead (fwAG WS d) + n <? MIN_LOOKAHEAD) with false by (symmetry; apply Z.ltb_ge; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia).
      reflexivity.
  Qed.
End ONEG.
