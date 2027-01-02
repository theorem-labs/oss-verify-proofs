(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Zg_infl_defs Zg_infl_a_match.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_MATCH RefInflateSafeOK RefInflateSafeOK2 RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_bkit ZA_kit Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_a_matchA Zg_infl_defsA Zg_infl_t_kitA Zg_infl_a_matchA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_infl_fastA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.
Local Notation mc_obn := RefInflateA_MATCH1.mc_obn.
Local Notation mc_src := RefInflateA_MATCH1.mc_src.
Local Notation from_ok := Zg_infl_a_match.from_ok.
Local Notation mtw := Zg_infl_a_match.mtw.

Local Ltac lia ::= gi_lia_tuned.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.islia ::= gi_islia.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_with XO f ::= gi_isep_with XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_win XO f ::= gi_isep_win XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A.ZG_dkit.cell_eq ::= gi_cell_eq.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_c_kitA.ma_close_common RT AF X Σ m m1 MU WM XO HS HA il ft ::= ma_close_commonF RT AF X Σ m m1 MU WM XO HS HA il ft.
Section A_MATCH2G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Local Ltac fin_T HMEM HA :=
  apply evt_done; eexists; split; [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]|];
  unfold MTT; hred; cbn [mt_baseA]; repeat split; try reflexivity; ireg.

Lemma matchG_core_left0 : forall X w Σ q ms,
  ILOOPh RT X w Σ PC_MATCH q ms -> hhome X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = MATCH ->
  ir_left (w_r w) = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_MATCH ivar_ref w) ms' /\ PATG X (wof (arm_MATCH ivar_ref w))) ms.
Proof.
  intros X [s c r] Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HW HT HP HM HC.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & Hlen1 & Hoff).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  destruct (match_win_facts s HCORE Pwb) as (Hws & Hwh & Hwn & _).
  assert (HWIN : 1 <= is_whave s -> is_wsize s = 32768 /\ is_window_blk s <> None /\ arr_len (is_window s) = 32768).
  { intros H1. destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _).
    assert (NE : is_wsize s <> 0) by (intros E; destruct (C6 E); lia).
    pose proof (C3 NE) as EWS. rewrite Pwb in EWS. change (shl32 1 15) with 32768 in EWS.
    split; [exact EWS|]. split; [intros EN; exact (NE (C1 EN))|].
    destruct (C2 ltac:(intros EN; exact (NE (C1 EN)))) as [LW _]. rewrite Pwb in LW. exact LW. }
  assert (Csane : is_sane s = 1) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&H&_); exact H).
  assert (Clen : 0 <= is_length s < 2^32) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&_&H); exact H).
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold MATCH; lia).
  assert (HAV : ir_left r < 2^31 /\ ir_put r < 2^31 /\ ir_out r < 2^32) by (rewrite Pout in Rpl; lia).
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  pose proof (xo_ni _ XO) as (_ & LIN0 & _).
  apply (id : _ -> hide _) in HWIN. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in Pwin. apply (id : _ -> hide _) in POW.
  clear RH HCORE HWB Pfl Pgz PNP PHW Rin.
  rewrite (RefInflateA_MATCH1.arm_MATCH_eq s c r Csane).
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_length s)) as RSL. pose proof (sx32_wz_u (is_length s)) as ESL. set (sl := bv_swrap 32 (is_length s)) in *.
  zhide.
  unfold PC_MATCH.
  zs. zs. br_cases K.
  2:{
      assert (Kl : ir_left r = 0) by lia.
      replace (ir_left r =? 0) with true by (symmetry; apply Z.eqb_eq; exact Kl).
      zs. zs.
      zs. zs. zs. zs. zs. if_true.
      unfold hide in Pwin.
      apply evt_done. split; [| exact HP].
      cbn [IPOST]. eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEML_intro. gi_s_frame_imeml. gi_s_saved. gi_s_fake. eassumption. gi_s_zs.
    gi_s_ist. gi_s_isA. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve. }
  exfalso. lia.
Qed.

Lemma matchG_core_out : forall X w Σ q ms,
  ILOOPh RT X w Σ PC_MATCH q ms -> hhome X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = MATCH ->
  ir_left (w_r w) <> 0 /\ is_offset (w_s w) <= ir_put (w_r w) ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_MATCH ivar_ref w) ms' /\ PATG X (wof (arm_MATCH ivar_ref w))) ms.
Proof.
  intros X [s c r] Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HW HT HP HM HC.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & Hlen1 & Hoff).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  destruct (match_win_facts s HCORE Pwb) as (Hws & Hwh & Hwn & _).
  assert (HWIN : 1 <= is_whave s -> is_wsize s = 32768 /\ is_window_blk s <> None /\ arr_len (is_window s) = 32768).
  { intros H1. destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _).
    assert (NE : is_wsize s <> 0) by (intros E; destruct (C6 E); lia).
    pose proof (C3 NE) as EWS. rewrite Pwb in EWS. change (shl32 1 15) with 32768 in EWS.
    split; [exact EWS|]. split; [intros EN; exact (NE (C1 EN))|].
    destruct (C2 ltac:(intros EN; exact (NE (C1 EN)))) as [LW _]. rewrite Pwb in LW. exact LW. }
  assert (Csane : is_sane s = 1) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&H&_); exact H).
  assert (Clen : 0 <= is_length s < 2^32) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&_&H); exact H).
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold MATCH; lia).
  assert (HAV : ir_left r < 2^31 /\ ir_put r < 2^31 /\ ir_out r < 2^32) by (rewrite Pout in Rpl; lia).
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  pose proof (xo_ni _ XO) as (_ & LIN0 & _).
  apply (id : _ -> hide _) in HWIN. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in Pwin. apply (id : _ -> hide _) in POW.
  clear RH HCORE HWB Pfl Pgz PNP PHW Rin.
  rewrite (RefInflateA_MATCH1.arm_MATCH_eq s c r Csane).
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_length s)) as RSL. pose proof (sx32_wz_u (is_length s)) as ESL. set (sl := bv_swrap 32 (is_length s)) in *.
  zhide.
  unfold PC_MATCH.
  zs. zs. br_cases K.
  2:{ exfalso. lia. }
  replace (ir_left r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold RefInflateA_MATCH1.mt_plan. rewrite EOL. rewrite (wrap32_id (ir_put r)) by lia.

  zs. zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. zs.
  zs. rewrite ?Z.add_0_r.
  zs. br_cases K2.
  -
    rewrite EOL in K2. try apply (proj1 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in K2.
    replace (ir_put r <? is_offset s) with false by (symmetry; apply Z.ltb_ge; lia). cbv beta iota zeta.
    set (n := RefInflateA_MATCH1.mt_clamp r (is_length s)) in *.
    assert (RN : 0 < n <= ir_left r /\ n <= is_length s) by (subst n; unfold RefInflateA_MATCH1.mt_clamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
    rewrite (RefInflateA_MATCH1.match_copy_eq (is_window s) (ic_outbuf c) (ir_put r) (FOut (ir_put r - is_offset s)) n) by (cbn; lia). cbv beta iota zeta.
    rewrite !wrap32_id by lia.
    eapply (evt_mono bsegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r (FOut (ir_put r - is_offset s)) n) ms' /\ PATG X (wof (Zg_infl_a_match.mt_res s c r (FOut (ir_put r - is_offset s)) n))));
      [| intros ms' H'; exact H'].
    eapply (evt_cut bsegs (fun ms1 => exists q', ILOOPh RT X (mkW s c r) Σ PC_MATCH_Tg q' ms1 /\ MTT X r (FOut (ir_put r - is_offset s)) n q')).
    2:{ intros ms1 (q' & HJ & HQ').
        exact (mtG_after RT AF X s c r _ n Σ q' ms1 HJ HQ' XO HS HP HM HWF Rp (proj1 RN) (proj2 RN) (proj2 Clen) Rpl ltac:(lia) ltac:(cbn; lia) I). }
    pose proof (xo_no _ XO) as XNO.

    zs. zs. br_true.
    zs. zs. zs. zs. zs. rewrite xor_guard_sub by lia. zs. first [br_true | if_true].
    zs. zs.

    zs. zs. zs. zs. if_false. zs. zs. rewrite ESL. fold sl.
    zs. zs. zs.
    zs. if_cases K5.
    1: zify_cond K5.
    2: zify_cond K5.
    all: rewrite ?unsigned_lit in K5 by lia.
    all: rewrite ?land_ones64 in K5 by lia.
    +
      assert (En : n = ir_left r).
      { subst n. unfold RefInflateA_MATCH1.mt_clamp. destruct (Z.ltb_spec (ir_left r) (is_length s)) as [H|H]; [reflexivity|].
        destruct (Z.eq_dec (is_length s) (ir_left r)) as [E|NE]; [exact E|]. exfalso.
        assert (H2 : is_length s < ir_left r) by lia.
        apply (proj2 (Zg_infl_a_match.sx32u_lt_small' (is_length s) (ir_left r) ltac:(lia) ltac:(lia))) in H2. fold sl in H2. lia. }
      zs. zs. zs. zs. zs. if_false. rewrite En. fin_T HMEM HA.
    +
      apply (proj1 (Zg_infl_a_match.sx32u_lt_small' (is_length s) (ir_left r) ltac:(lia) ltac:(lia))) in K5.
      assert (En : n = is_length s) by (subst n; unfold RefInflateA_MATCH1.mt_clamp; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
      assert (Esl : sl = is_length s) by (subst sl; apply bv_swrap32_id; lia).
      zs. zs. zs. zs. if_true. rewrite En. rewrite Esl. fin_T HMEM HA.
  -
    rewrite EOL in K2 |- *.
    assert (K2' : ir_put r < is_offset s).
    { destruct (Z.le_gt_cases (is_offset s) (ir_put r)) as [H|H]; [| exact H]. exfalso.
      apply (proj2 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in H. lia. }
    exfalso. lia.
Qed.

Lemma matchG_core_wbad : forall X w Σ q ms,
  ILOOPh RT X w Σ PC_MATCH q ms -> hhome X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = MATCH ->
  ir_left (w_r w) <> 0 /\ ir_put (w_r w) < is_offset (w_s w) /\ is_whave (w_s w) < is_offset (w_s w) - ir_put (w_r w) ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_MATCH ivar_ref w) ms' /\ PATG X (wof (arm_MATCH ivar_ref w))) ms.
Proof.
  intros X [s c r] Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HW HT HP HM HC.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & Hlen1 & Hoff).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  destruct (match_win_facts s HCORE Pwb) as (Hws & Hwh & Hwn & _).
  assert (HWIN : 1 <= is_whave s -> is_wsize s = 32768 /\ is_window_blk s <> None /\ arr_len (is_window s) = 32768).
  { intros H1. destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _).
    assert (NE : is_wsize s <> 0) by (intros E; destruct (C6 E); lia).
    pose proof (C3 NE) as EWS. rewrite Pwb in EWS. change (shl32 1 15) with 32768 in EWS.
    split; [exact EWS|]. split; [intros EN; exact (NE (C1 EN))|].
    destruct (C2 ltac:(intros EN; exact (NE (C1 EN)))) as [LW _]. rewrite Pwb in LW. exact LW. }
  assert (Csane : is_sane s = 1) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&H&_); exact H).
  assert (Clen : 0 <= is_length s < 2^32) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&_&H); exact H).
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold MATCH; lia).
  assert (HAV : ir_left r < 2^31 /\ ir_put r < 2^31 /\ ir_out r < 2^32) by (rewrite Pout in Rpl; lia).
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  pose proof (xo_ni _ XO) as (_ & LIN0 & _).
  apply (id : _ -> hide _) in HWIN. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in Pwin. apply (id : _ -> hide _) in POW.
  clear RH HCORE HWB Pfl Pgz PNP PHW Rin.
  rewrite (RefInflateA_MATCH1.arm_MATCH_eq s c r Csane).
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_length s)) as RSL. pose proof (sx32_wz_u (is_length s)) as ESL. set (sl := bv_swrap 32 (is_length s)) in *.
  zhide.
  unfold PC_MATCH.
  zs. zs. br_cases K.
  2:{ exfalso. lia. }
  replace (ir_left r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold RefInflateA_MATCH1.mt_plan. rewrite EOL. rewrite (wrap32_id (ir_put r)) by lia.

  zs. zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. zs.
  zs. rewrite ?Z.add_0_r.
  zs. br_cases K2.
  -
    exfalso. rewrite ?EOL in K2.
    first [ apply (proj1 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in K2; lia | lia ].
  -
    rewrite EOL in K2 |- *.
    assert (K2' : ir_put r < is_offset s).
    { destruct (Z.le_gt_cases (is_offset s) (ir_put r)) as [H|H]; [| exact H]. exfalso.
      apply (proj2 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in H. lia. }
    replace (ir_put r <? is_offset s) with true by (symmetry; apply Z.ltb_lt; lia).
    set (cw := is_offset s - ir_put r) in *.
    rewrite (wrap32_id cw) by lia.

    zs. zs. zs. zs. if_false. zs. zs. rewrite ?EOL. fold cw.
    zs. zs. br_cases K3.
    2:{
        assert (Kf : is_whave s < cw).
        { destruct (Z.le_gt_cases cw (is_whave s)) as [H|H]; [| exact H]. exfalso.
          apply (proj2 (sx32u_le_small cw (is_whave s) ltac:(lia) ltac:(lia))) in H. lia. }
        replace (is_whave s <? cw) with true by (symmetry; apply Z.ltb_lt; exact Kf). cbv beta iota.
        zs. zs. zs. zs. if_false.
        zs. rewrite Csane. zs. br_false.
        zs. zs. zs. zs. zs. if_true.
        zs. zs. pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
        zs. zs. zs. if_true.
        zs. pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
        unfold hide in Pwin.
        apply evt_done. split.
        - cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; [| exact (AM _ MU WM)].
          clear HMEM. gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEM_intro. gi_s_frame_imem. gi_s_saved. gi_s_fake. eassumption. gi_s_zs.
    gi_s_ist. gi_s_isA. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve.
        - cbn [wof]. unfold hide in Pisr. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bk_keep]. }
    assert (Kok : cw <= is_whave s) by (apply (proj1 (sx32u_le_small cw (is_whave s) ltac:(lia) ltac:(lia))); exact K3).
    exfalso. lia.
Qed.

Lemma matchG_core_win : forall X w Σ q ms,
  ILOOPh RT X w Σ PC_MATCH q ms -> hhome X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = MATCH ->
  ir_left (w_r w) <> 0 /\ ir_put (w_r w) < is_offset (w_s w) /\ is_offset (w_s w) - ir_put (w_r w) <= is_whave (w_s w) ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_MATCH ivar_ref w) ms' /\ PATG X (wof (arm_MATCH ivar_ref w))) ms.
Proof.
  intros X [s c r] Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HW HT HP HM HC.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & Hlen1 & Hoff).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  destruct (match_win_facts s HCORE Pwb) as (Hws & Hwh & Hwn & _).
  assert (HWIN : 1 <= is_whave s -> is_wsize s = 32768 /\ is_window_blk s <> None /\ arr_len (is_window s) = 32768).
  { intros H1. destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _).
    assert (NE : is_wsize s <> 0) by (intros E; destruct (C6 E); lia).
    pose proof (C3 NE) as EWS. rewrite Pwb in EWS. change (shl32 1 15) with 32768 in EWS.
    split; [exact EWS|]. split; [intros EN; exact (NE (C1 EN))|].
    destruct (C2 ltac:(intros EN; exact (NE (C1 EN)))) as [LW _]. rewrite Pwb in LW. exact LW. }
  assert (Csane : is_sane s = 1) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&H&_); exact H).
  assert (Clen : 0 <= is_length s < 2^32) by (destruct HCORE as (_&_&_&_&_&_&_&_&_&_&_&_&_&H); exact H).
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold MATCH; lia).
  assert (HAV : ir_left r < 2^31 /\ ir_put r < 2^31 /\ ir_out r < 2^32) by (rewrite Pout in Rpl; lia).
  assert (EOL : ir_out r - ir_left r = ir_put r) by lia.
  pose proof (xo_ni _ XO) as (_ & LIN0 & _).
  apply (id : _ -> hide _) in HWIN. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in Pwin. apply (id : _ -> hide _) in POW.
  clear RH HCORE HWB Pfl Pgz PNP PHW Rin.
  rewrite (RefInflateA_MATCH1.arm_MATCH_eq s c r Csane).
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_length s)) as RSL. pose proof (sx32_wz_u (is_length s)) as ESL. set (sl := bv_swrap 32 (is_length s)) in *.
  zhide.
  unfold PC_MATCH.
  zs. zs. br_cases K.
  2:{ exfalso. lia. }
  replace (ir_left r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  unfold RefInflateA_MATCH1.mt_plan. rewrite EOL. rewrite (wrap32_id (ir_put r)) by lia.

  zs. zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. zs.
  zs. rewrite ?Z.add_0_r.
  zs. br_cases K2.
  -
    exfalso. rewrite ?EOL in K2.
    first [ apply (proj1 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in K2; lia | lia ].
  -
    rewrite EOL in K2 |- *.
    assert (K2' : ir_put r < is_offset s).
    { destruct (Z.le_gt_cases (is_offset s) (ir_put r)) as [H|H]; [| exact H]. exfalso.
      apply (proj2 (sx32u_le_small (is_offset s) (ir_put r) ltac:(lia) ltac:(lia))) in H. lia. }
    replace (ir_put r <? is_offset s) with true by (symmetry; apply Z.ltb_lt; lia).
    set (cw := is_offset s - ir_put r) in *.
    rewrite (wrap32_id cw) by lia.

    zs. zs. zs. zs. if_false. zs. zs. rewrite ?EOL. fold cw.
    zs. zs. br_cases K3.
    2:{
        assert (Kf : is_whave s < cw).
        { destruct (Z.le_gt_cases cw (is_whave s)) as [H|H]; [| exact H]. exfalso.
          apply (proj2 (sx32u_le_small cw (is_whave s) ltac:(lia) ltac:(lia))) in H. lia. }
        exfalso. lia. }

    assert (Kok : cw <= is_whave s) by (first [apply (proj1 (sx32u_le_small cw (is_whave s) ltac:(lia) ltac:(lia))); exact K3 | lia]).
    replace (is_whave s <? cw) with false by (symmetry; apply Z.ltb_ge; exact Kok).
    try rewrite (bv_swrap32_id cw) by lia.
    unfold hide in HWIN. destruct (HWIN ltac:(lia)) as (EWS & NWB & LW).
    assert (HASW : ix_hasw X = true) by (unfold hide in Pwin; apply Pwin; exact NWB).
    assert (FWo : match FWin 0 with FWin _ => is_window_blk s <> None /\ arr_len (is_window s) = 32768 | FOut _ => True end) by (split; assumption).
    assert (EWA : win_addr (ix_L X) (is_window_blk s) = il_Aw (ix_L X)) by (destruct (is_window_blk s); [reflexivity| contradiction]).
    rewrite EWA in GA. pose proof (xo_win' _ XO HASW) as XWin.
    pose proof (ix_win_live RT X Σ XO HS HASW : In (il_Aw (ix_L X), 32768) (rt_live RT Σ)) as INW.

    zs. zs. zs. zs. zs. if_false. zs.
    zs. zs. zs. zs.

    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt ?sg _ (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
        assert (REST2 : forall (cwx idx : Z) (y10 y11 : word), 0 < cwx <= 32768 -> 0 <= idx -> idx + Z.min (is_length s) cwx <= 32768 ->
          evt sg (fun ms1 => exists q', ILOOPh RT X (mkW s c r) Σ PC_MATCH_Tg q' ms1 /\ MTT X r (FWin idx) (RefInflateA_MATCH1.mt_clamp r (Zg_infl_a_match.lminw s cwx)) q')
            (MS (mkR x1 x2 x3 x4 x5 x6 (wz (ir_have r)) x8 x9 y10 y11 (wz (il_Aw (ix_L X))) (wz cwx) (wz (il_Aw (ix_L X) + idx)) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (wz (ir_bits r)) x29 x30 x31) F (wz PC_MATCH_W) fc rv mm ro)) end).
    { intros cwx idx y10 y11 Rcw Ridx Ridx2.
      assert (RLM : 0 < Zg_infl_a_match.lminw s cwx <= cwx /\ Zg_infl_a_match.lminw s cwx <= is_length s)
        by (unfold Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) cwx); lia).
      unfold PC_MATCH_W.

      zs. zs. zs. zs. if_false. zs. zs. rewrite ESL. fold sl.
      zs. if_cases K5.
      1: zify_cond K5.
      2: zify_cond K5.
      all: rewrite ?unsigned_lit in K5 by lia.
      all: rewrite ?land_ones64 in K5 by lia.
      *
        apply (proj1 (sx32u_lt_small (is_length s) cwx ltac:(lia) ltac:(lia))) in K5.
        replace (Zg_infl_a_match.lminw s cwx) with cwx in * by (unfold Zg_infl_a_match.lminw; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
        zs. zs. br_cases K6.
        --
           replace (RefInflateA_MATCH1.mt_clamp r cwx) with cwx by (unfold RefInflateA_MATCH1.mt_clamp; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
           zs. zs. zs. zs. if_true. fin_T HMEM HA.
        --
           replace (RefInflateA_MATCH1.mt_clamp r cwx) with (ir_left r) by (unfold RefInflateA_MATCH1.mt_clamp; destruct (Z.ltb_spec (ir_left r) cwx); lia).
           zs. zs. zs. zs. zs. if_false. fin_T HMEM HA.
      * assert (K5' : is_length s <= cwx).
        { destruct (Z.le_gt_cases (is_length s) cwx) as [H|H]; [exact H|]. exfalso.
          apply (proj2 (sx32u_lt_small (is_length s) cwx ltac:(lia) ltac:(lia))) in H. fold sl in H. lia. }
        assert (Esl : sl = is_length s) by (subst sl; apply bv_swrap32_id; lia).
        replace (Zg_infl_a_match.lminw s cwx) with (is_length s) in * by (unfold Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) cwx); lia).
        rewrite Esl.
        zs. zs. zs. br_cases K6.
        --
           replace (RefInflateA_MATCH1.mt_clamp r (is_length s)) with (is_length s) by (unfold RefInflateA_MATCH1.mt_clamp; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
           zs. zs. zs. zs. if_true. fin_T HMEM HA.
        --
           replace (RefInflateA_MATCH1.mt_clamp r (is_length s)) with (ir_left r) by (unfold RefInflateA_MATCH1.mt_clamp; destruct (Z.ltb_spec (ir_left r) (is_length s)); lia).
           zs. zs. zs. zs. zs. zs. if_false. fin_T HMEM HA. }
    zs. br_cases K4.
    +
      replace (is_wnext s <? cw) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst snd].
      change (if is_length s <? cw then is_length s else cw) with (Zg_infl_a_match.lminw s cw).
      set (n := RefInflateA_MATCH1.mt_clamp r (Zg_infl_a_match.lminw s cw)) in *.
      assert (RN : 0 < n <= ir_left r /\ n <= is_length s /\ n <= cw)
        by (subst n; unfold RefInflateA_MATCH1.mt_clamp, Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) cw); [destruct (Z.ltb_spec (ir_left r) (is_length s))| destruct (Z.ltb_spec (ir_left r) cw)]; lia).
      rewrite (RefInflateA_MATCH1.match_copy_eq (is_window s) (ic_outbuf c) (ir_put r) (FWin (is_wnext s - cw)) n) by (cbn; lia). cbv beta iota zeta.
      rewrite !wrap32_id by lia.
      eapply (evt_mono bsegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r (FWin (is_wnext s - cw)) n) ms' /\ PATG X (wof (Zg_infl_a_match.mt_res s c r (FWin (is_wnext s - cw)) n))));
        [| intros ms' H'; exact H'].
      eapply evt_cut.
      { zs. zs. if_true. zs.
        zs. zs. zs. rewrite land_u32_small by lia. zs.
        zs. br_true. zs. zs. zs. rewrite xor_guard by lia.
        zs. first [br_true | if_true]. zs. zs.
        apply (REST2 cw (is_wnext s - cw)); [lia| lia| lia]. }
      intros ms1 (q' & HJ & HQ'). fold n in HQ'.
      exact (mtG_after RT AF X s c r _ n Σ q' ms1 HJ HQ' XO HS HP HM HWF Rp (proj1 RN) (proj1 (proj2 RN)) (proj2 Clen) Rpl ltac:(lia)
               ltac:(cbn; split; [lia| split; [rewrite LW; lia| unfold hide in POW; exact POW]]) FWo).
    +
      replace (is_wnext s <? cw) with true by (symmetry; apply Z.ltb_lt; lia). cbn [fst snd].
      rewrite (wrap32_id (cw - is_wnext s)) by lia.
      change (if is_length s <? cw - is_wnext s then is_length s else cw - is_wnext s) with (Zg_infl_a_match.lminw s (cw - is_wnext s)).
      set (n := RefInflateA_MATCH1.mt_clamp r (Zg_infl_a_match.lminw s (cw - is_wnext s))) in *.
      assert (RN : 0 < n <= ir_left r /\ n <= is_length s /\ n <= cw - is_wnext s)
        by (subst n; unfold RefInflateA_MATCH1.mt_clamp, Zg_infl_a_match.lminw; destruct (Z.ltb_spec (is_length s) (cw - is_wnext s)); [destruct (Z.ltb_spec (ir_left r) (is_length s))| destruct (Z.ltb_spec (ir_left r) (cw - is_wnext s))]; lia).
      rewrite (RefInflateA_MATCH1.match_copy_eq (is_window s) (ic_outbuf c) (ir_put r) (FWin (is_wsize s - (cw - is_wnext s))) n) by (cbn; lia). cbv beta iota zeta.
      rewrite !wrap32_id by lia.
      eapply (evt_mono bsegs (fun ms' => IPOST RT X Σ (Zg_infl_a_match.mt_res s c r (FWin (is_wsize s - (cw - is_wnext s))) n) ms'
                                       /\ PATG X (wof (Zg_infl_a_match.mt_res s c r (FWin (is_wsize s - (cw - is_wnext s))) n))));
        [| intros ms' H'; exact H'].
      eapply evt_cut.
      { zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. if_false.
        zs. zs. zs. zs. zs. rewrite land_u32_small by lia. zs.
        zs. br_true. zs. zs. zs. rewrite xor_guard by lia.
        zs. first [br_true | if_true].
        replace (is_wsize s - (cw - is_wnext s) + il_Aw (ix_L X)) with (il_Aw (ix_L X) + (is_wsize s - (cw - is_wnext s))) by lia.
        apply (REST2 (cw - is_wnext s) (is_wsize s - (cw - is_wnext s))); [lia| lia| lia]. }
      intros ms1 (q' & HJ & HQ'). fold n in HQ'.
      exact (mtG_after RT AF X s c r _ n Σ q' ms1 HJ HQ' XO HS HP HM HWF Rp (proj1 RN) (proj1 (proj2 RN)) (proj2 Clen) Rpl ltac:(lia)
               ltac:(cbn; split; [lia| split; [rewrite LW; lia| unfold hide in POW; exact POW]]) FWo).
Qed.

Lemma matchG_core : match_coreG RT.
Proof.
  intros X w Σ q ms HL HH XO HS HW HT HP HM.
  destruct (Z.eq_dec (ir_left (w_r w)) 0) as [E0|E0]; [exact (matchG_core_left0 X w Σ q ms HL HH XO HS HW HT HP HM E0)|].
  destruct (Z_le_gt_dec (is_offset (w_s w)) (ir_put (w_r w))) as [E1|E1]; [apply (matchG_core_out X w Σ q ms HL HH XO HS HW HT HP HM); lia|].
  destruct (Z_lt_ge_dec (is_whave (w_s w)) (is_offset (w_s w) - ir_put (w_r w))) as [E2|E2];
    [apply (matchG_core_wbad X w Σ q ms HL HH XO HS HW HT HP HM); lia| apply (matchG_core_win X w Σ q ms HL HH XO HS HW HT HP HM); lia].
Qed.

Lemma arm_MATCH_okG : forall flush, arm_stmtg RT flush MATCH PC_MATCH (arm_MATCH ivar_ref).
Proof.
  intros flush X w Σ x11 x12 ms _ HL XO HS HW HT HP HM.
  destruct (ILOOPh_of_ILOOP RT X w Σ _ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & _ & _ & HH).
  exact (matchG_core X w Σ q ms HK HH XO HS HW HT HP HM).
Qed.
End A_MATCH2G.
