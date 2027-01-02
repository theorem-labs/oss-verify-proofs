(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments no longer have
   tags of work steps. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_pure3 Zg_infl_defs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_TYPE RefInflateA_HDR RefInflateA_HEAD RefInflateSafeH AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_bkit ZA_kit Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_adler32 Z_infl_a_headA Zg_infl_defsA Zg_infl_a_head1A.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_ubsan_agrees_alloc_forced_only.Lib.WalkMem.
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
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Section A_HEAD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition head_W (X : ictx) : list ivl := (ix_spb X - 176, ix_spb X) :: ix_WfS X.
Lemma head_W_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (head_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO HS. pose proof (xo_stack _ XO) as XSt. unfold head_W.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| exact (wclient_WfS RT X Σ XO HS)].
Qed.

Lemma headA_core : forall X s c r r0 Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_HEAD_J q ms -> HDQw X r q ->
  ir_in r = ir_in r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_put r = ir_put r0 -> ir_left r = ir_left r0 ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> 16 <= ir_bits r -> ir_put r = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (hd_zres s c r) ms' /\ PATG X (wof (hd_zres s c r))) ms.
Proof.
  intros X s c r r0 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ EI EO ER EP EL XO HS HREGS HP HM HB16 HPUT0.
  destruct HL as (m & -> & HMEM & HA). unfold HDQw in HQ. hred_in HQ.
  destruct HQ as (E26 & E20 & E12 & E23 & E13 & E1 & E29). subst x26 x20 x12 x23 x1 x29. hred.
  destruct E13 as [E13|E13]; subst x13; hred.
  {
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite <- EI, <- EO, <- ER, <- EP, <- EL in FRM. unfold iout in OUT. rewrite <- EP in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold HEAD; lia).
  unfold hd_zres. cbv zeta. assert (HZ1 : (Z.land (is_wrap s) 1 =? 0) = false) by (destruct Pw as [-> | ->]; reflexivity). rewrite HZ1. cbn [orb].
  rewrite (hd_x_spec (ir_hold r) RH64).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. clear RH Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd, Pwb in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_HEAD_J.

  zs. zs. if_true. zs. zs. zs. if_true. zs. zs. zs. if_true. zs. zs. if_false.
  zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zs. br_cases K; rewrite Z_infl_pure3.hd_x_clang in K by lia; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia.
  -
    assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = false).
    { apply Z.eqb_neq. intros E0. apply (proj2 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))) in E0. lia. }
    rewrite E31. cbn [negb].
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP. zs. zs. zs. zs.
    unfold hide in Pwin.
    apply evt_done. split.
    + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
    + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr| bk_keep].
  - assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))); lia).
    rewrite E31. cbn [negb]. clear K E31.
    assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
    rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.

    zs. zs. zs.
    zs. br_cases K.
    2:{
      replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
      zs. zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
      zs. zs. zs. if_false. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs.
      unfold hide in Pwin.
      apply evt_done. split.
      + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
      + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr| bk_keep]. }
    replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].

    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4).
    zs. zs. set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *. zs. zs. br_cases K2.   (* 0xa0e28 srli, 0xa0e2c andi, 0xa0e30 li 7, 0xa0e34 bltu 7 < l4 -> 0xa0e6c *)
    +
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
      zs. zs. zs. if_true. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs.
      unfold hide in Pwin.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. unfold drop4. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
      * cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr| bk_keep].
    + rewrite Pwb. replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].

      zs. zs. zs. zs. zs. if_true. zs. zs. rewrite ?sx32_wz by lia.   (* 0xa0e38..0xa0e48 the state's shadow; 0xa0e50 ld, 0xa0e54 lw a5 = wbits *)
      zs. zs. rewrite ?sx32_wz by lia. br_true.   (* 0xa0e58 addi a4 = len, 0xa0e5c bnez a5: wbits <> 0, to 0xa0e64 *)
      zs. rewrite ?sx32_wz by lia. br_false.   (* 0xa0e64 bltu a5, a4: wbits 15 < len = l4 + 8 <= 15 never *)
      zs.   (* 0xa0e68 jal 0xa1f84 *)
      zs. br_true.   (* 0xa1f84 bnez a5: wbits <> 0, past the store to 0xa1f98 *)

      zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
      zs. zs. zs. if_false. zs. zs. clear XOS XSEP.
      zs. zs. zs. zs.

      eapply evt_cut.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          apply (adler32_null_specA (ix_spb X) (ix_lo X) 0 0);
          [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| lia
          | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption] end. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mA & -> & MUa & WMa & MI1 & STK1).
      rewrite (ret_pc_even 663528) by lia.
      lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast bsegs mc mA MUa WMa end. clear MUa WMa.
      rewrite Z_infl_pure3.dmax_clang in GA by lia.

      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS.
      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. zs. clear SEPNO XSEP.
      zs. zs.
      zs. br_cases K3.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.fdict_clang _ RH64)); lia). cbn [negb].
        zs. zs. zs. zs. if_false. zs. zs. zs. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs. zs. zs. zs.
        unfold hide in Pwin.
        apply evt_done. split.
        -- cbn [IPOST]. do 5 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. (clear - RT AF FRM SAV FAK STK1 MI1 ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
        -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| reflexivity| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..| | exact Pisr| bk_keep].
           ired. rewrite HPUT0. reflexivity.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false
          by (symmetry; apply Z.eqb_neq; intros E0; apply (proj2 (Z_infl_pure3.fdict_clang _ RH64)) in E0; lia). cbn [negb].
        zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs. zs. zs. zs.
        unfold hide in Pwin.
        apply evt_done. split.
        -- cbn [IPOST]. do 5 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. (clear - RT AF FRM SAV FAK STK1 MI1 ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
        -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| reflexivity| unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| | exact Pisr| bk_keep].
           ired. rewrite HPUT0. reflexivity.
  }
  {
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite <- EI, <- EO, <- ER, <- EP, <- EL in FRM. unfold iout in OUT. rewrite <- EP in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold HEAD; lia).
  unfold hd_zres. cbv zeta. assert (HZ1 : (Z.land (is_wrap s) 1 =? 0) = false) by (destruct Pw as [-> | ->]; reflexivity). rewrite HZ1. cbn [orb].
  rewrite (hd_x_spec (ir_hold r) RH64).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. clear RH Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd, Pwb in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_HEAD_J.

  zs. zs. if_true. zs. zs. zs. if_true. zs. zs. zs. if_true. zs. zs. if_false.
  zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zs. br_cases K; rewrite Z_infl_pure3.hd_x_clang in K by lia; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia.
  -
    assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = false).
    { apply Z.eqb_neq. intros E0. apply (proj2 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))) in E0. lia. }
    rewrite E31. cbn [negb].
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP. zs. zs. zs. zs.
    unfold hide in Pwin.
    apply evt_done. split.
    + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
    + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr| bk_keep].
  - assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))); lia).
    rewrite E31. cbn [negb]. clear K E31.
    assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
    rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.

    zs. zs. zs.
    zs. br_cases K.
    2:{
      replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
      zs. zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
      zs. zs. zs. if_false. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs.
      unfold hide in Pwin.
      apply evt_done. split.
      + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
      + cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr| bk_keep]. }
    replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].

    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4).
    zs. zs. set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *. zs. zs. br_cases K2.   (* 0xa0e28 srli, 0xa0e2c andi, 0xa0e30 li 7, 0xa0e34 bltu 7 < l4 -> 0xa0e6c *)
    +
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
      zs. zs. zs. if_true. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs.
      unfold hide in Pwin.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. unfold drop4. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
      * cbn [wof]. eapply PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr| bk_keep].
    + rewrite Pwb. replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].

      zs. zs. zs. zs. zs. if_true. zs. zs. rewrite ?sx32_wz by lia.   (* 0xa0e38..0xa0e48 the state's shadow; 0xa0e50 ld, 0xa0e54 lw a5 = wbits *)
      zs. zs. rewrite ?sx32_wz by lia. br_true.   (* 0xa0e58 addi a4 = len, 0xa0e5c bnez a5: wbits <> 0, to 0xa0e64 *)
      zs. rewrite ?sx32_wz by lia. br_false.   (* 0xa0e64 bltu a5, a4: wbits 15 < len = l4 + 8 <= 15 never *)
      zs.   (* 0xa0e68 jal 0xa1f84 *)
      zs. br_true.   (* 0xa1f84 bnez a5: wbits <> 0, past the store to 0xa1f98 *)

      zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
      zs. zs. zs. if_false. zs. zs. clear XOS XSEP.
      zs. zs. zs. zs.

      eapply evt_cut.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          apply (adler32_null_specA (ix_spb X) (ix_lo X) 0 0);
          [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| lia
          | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption] end. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mA & -> & MUa & WMa & MI1 & STK1).
      rewrite (ret_pc_even 663528) by lia.
      lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast bsegs mc mA MUa WMa end. clear MUa WMa.
      rewrite Z_infl_pure3.dmax_clang in GA by lia.

      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS.
      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. zs. clear SEPNO XSEP.
      zs. zs.
      zs. br_cases K3.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.fdict_clang _ RH64)); lia). cbn [negb].
        zs. zs. zs. zs. if_false. zs. zs. zs. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs. zs. zs. zs.
        unfold hide in Pwin.
        apply evt_done. split.
        -- cbn [IPOST]. do 5 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. (clear - RT AF FRM SAV FAK STK1 MI1 ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
        -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| reflexivity| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..| | exact Pisr| bk_keep].
           ired. rewrite HPUT0. reflexivity.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false
          by (symmetry; apply Z.eqb_neq; intros E0; apply (proj2 (Z_infl_pure3.fdict_clang _ RH64)) in E0; lia). cbn [negb].
        zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs. zs. zs. zs.
        unfold hide in Pwin.
        apply evt_done. split.
        -- cbn [IPOST]. do 5 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. (clear - RT AF FRM SAV FAK STK1 MI1 ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' HPUT0 Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM; ma_close_imem RT AF m c).
        -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| reflexivity| unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| | exact Pisr| bk_keep].
           ired. rewrite HPUT0. reflexivity.
  }
Qed.

Lemma arm_HEAD_okG : forall flush, arm_stmtg RT flush HEAD PC_HEAD (arm_HEAD ivar_ref).
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW _ HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF. destruct HWF as [HOUT HPUT0].
  rewrite (arm_HEAD_eq s c r ltac:(rewrite Pwb; discriminate)). assert (HT0 : (is_wrap s =? 0) = false) by (destruct Pw as [-> | ->]; reflexivity). rewrite HT0. cbv iota.
  eapply evt_cut; [exact (headG_nb16 RT AF X s c r Σ x11 x12 ms HL XO HS HREGS HP)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  rewrite EN. unfold hd_res. assert (HT2 : negb (Z.land (is_wrap s) 2 =? 0) = false) by (destruct Pw as [-> | ->]; reflexivity). rewrite HT2. cbn [andb].
  destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & _).
  destruct (Zg_infl_defs.nbG_r1_facts c r r1 16 HREGS1 HPL HB16) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  exact (headA_core X s c r1 r Σ q1 ms1 HJ HQ EI EO ER EP EL XO HS HREGS1 HP1 HM HB16 ltac:(rewrite EP; exact HPUT0)).
Qed.
End A_HEAD.
