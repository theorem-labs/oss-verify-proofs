(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Zg_fw_modelG — fill_window's model split at every deflateInit2 geometry (mmap-port,           ;
      geometry pin, the fill_window family by hand; beside Z_fw_model / Zg_fw_model, which are unchanged)

    Z_fw_model's [slide_cond] / [fwA] / [moreA] at the window size [WS] ([slide_condG] / [fwAG] / [moreAG]), and
    Zg_fw_model's [fw_more_eqg] / [fwA_factsg] / [fill_window_eqg] over [fw_wf WS HS d].  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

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
