(* reloc-zl14c 4fa52fd9b85727d5d3aa893261553715 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_pure3 Z_infl_a_head Zg_infl_defs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_TYPE RefInflateA_HDR RefInflateA_HEAD RefInflateSafeH AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_adler32 Z_infl_a_typeA Z_infl_a_type2A Zg_infl_defsA Zg_infl_a_head1A.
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
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Definition PC_HEAD_P : Z := 0x9c47c.
Definition PC_HEAD_J : Z := 0x9d22c.

Ltac tail9f304 XO :=
  zs; zs; zs; if_false; zs; zs; zs; zs;
  let XOS := fresh "XOS" in pose proof (xo_os _ XO) as XOS; unfold apart in XOS; ix_sepS XO; zs; clear XOS;
  repeat match goal with H : (_ \/ _) /\ (_ \/ _) /\ (_ \/ _) |- _ => clear H end;
  zs; zs; zs; zs; zs; zs; zs; zs.

Section A_HEAD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition head_W (X : ictx) : list ivl := (ix_spb X - 160, ix_spb X) :: ix_WfS X.
Lemma head_W_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (head_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO HS. pose proof (xo_stack _ XO) as XSt. unfold head_W.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| exact (wclient_WfS RT X Σ XO HS)].
Qed.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Definition PC_HEAD_Z : Z := 0x9dd94.   (* a23 0x9ffa8 - 0x2214; compress objdump: 0x9d234 beqz a1,0x9dd94 *)

Lemma headA_zpath : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_HEAD_Z q ms -> HDQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> 16 <= ir_bits r -> ir_put r = 0 ->
  evt asegs (fun ms' => IPOST RT X Σ (hd_zres s c r) ms' /\ PATG X (wof (hd_zres s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HB16 HPUT0.
  destruct HL as (m & -> & HMEM & HA). unfold HDQ, hhome in HQ. hred_in HQ.
  destruct HQ as ((E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29) & E26 & E12). subst x1 x10 x30 x31 x28 x7 x19 x27 x20 x29 x26. hred.
  destruct E12 as [E12|E12]; subst x12; hred.
  {
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof (xo_wb _ XO) as XWB.
  (* [c53] a23's Pwb says is_wbits s = ix_wb X; mine says 15, which is ix_wb X (shim).  State it a23's way, so the walk's
     rewrites leave ix_wb X where a23's do *)
  assert (Pwb' : is_wbits s = ix_wb X) by (rewrite Pwb; reflexivity). clear Pwb. rename Pwb' into Pwb.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold HEAD; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  unfold hd_zres. cbv zeta.
  rewrite (hd_x_spec (ir_hold r) RH64).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. clear RH Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd, Pwb in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_HEAD_Z.

  zs. zs. zs. zs. if_true. zs. zs. if_true.
  zs. rewrite ?WLm.
  assert (W1' : Z.land (is_wrap s) 1 = 1) by (destruct Pw as [-> | ->]; reflexivity).
  rewrite ?W1'. change (1 =? 0) with false. cbn [orb].
  zs. first [if_false | br_false].
  zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zs. br_cases K; rewrite Z_infl_pure3.hd_x_clang in K by lia; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia.
  2:{
    assert (E7 : (hd_x (ir_hold r) mod 31 =? 0) = false).
    { apply Z.eqb_neq. intros E0. apply (proj2 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))) in E0. lia. }
    rewrite E7. cbn [negb].
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP. zs.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. ma_close_imem RT AF m c.
    + cbn [wof]. eapply Zg_infl_defs.PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr]. }
  assert (E7 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))); exact K).
  rewrite E7. cbn [negb]. clear K E7.
  assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.

  zs. zs. zs. zs. br_cases K.
  -
    replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
    zs. zs. zs. zs. zs. if_true. zs. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
    zs. zs. zs. zs. zs. zs. zs. zs.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. ma_close_imem RT AF m c.
    + cbn [wof]. eapply Zg_infl_defs.PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr].
  - replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].

    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4).
    set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *.
    zs. zs. zs. zs. br_cases K2.   (* [G1] 0xa0ee0 srl, 0xa0ee4 and, 0xa0ee8 li 7, 0xa0eec bltu 7 < l4 -> 0xa0f1c *)
    +
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
      zs. zs. zs. if_true. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
      apply evt_done. split.
      * cbn [IPOST]. do 4 eexists. unfold drop4. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. ma_close_imem RT AF m c.
      * cbn [wof]. eapply Zg_infl_defs.PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr].
    + rewrite Pwb. replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].

      (* [G1] 0xa0ef0..0xa0f00 the state's shadow; 0xa0f08 ld, 0xa0f0c lw wbits, 0xa0f10 len, 0xa0f14 beqz wbits (8..15) *)
      zs. zs. zs. zs. zs. if_true. zs. zs. rewrite ?sx32_wz by lia. zs. zs. br_false.
      zs. br_cases KW.   (* [G1] 0xa0f18 bgeu wbits len -> 0xa1cc8 (ok); the fall-through is 0xa0f1c (BAD) *)
      2:{ (* [N4a] len > wbits: the stream's window is larger than this inflate's; BAD, invalid window size (0xa0f1c) *)
        replace (ix_wb X <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
        zs. zs. zs. zs. zs. if_true. zs. zs. zs.
        pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
        zs. zs. zs. if_true. zs. zs. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
        zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
        apply evt_done. split.
        * cbn [IPOST]. do 4 eexists. unfold drop4. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. ma_close_imem RT AF m c.
        * cbn [wof]. eapply Zg_infl_defs.PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr]. }
      replace (ix_wb X <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].   (* [N4a] *)
      zs. br_true.   (* [G1] 0xa1cc8 bnez wbits -> 0xa1cdc (wbits 8..15 stays) *)

      zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
      zs. zs. zs. if_false. zs. zs. clear XOS XSEP.
      zs. zs. zs. zs.

      eapply evt_cut.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          apply (adler32_null_specA (ix_spb X) (ix_lo X) 0 0);
          [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| lia
          | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption] end. }
      cbv beta. intros msz1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mz1 & -> & MUa & WMa & MIz1 & STKz1).
      rewrite (ret_pc_even 654104) by lia.   (* [G1] 1.4 jal adler32 at 0x9fb14 returns to 0x9fb18 (compress; a23 0xa1d2c) *)
      lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc mz1 MUa WMa end. clear MUa WMa.
      rewrite Z_infl_pure3.dmax_clang in GA by lia.

      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS.
      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. zs. clear SEPNO XSEP.
      zs. zs.
      zs. br_cases K3.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.fdict_clang _ RH64)); exact K3). cbn [negb].
        zs. tail9f304 XO.
        apply evt_done. split.
        -- cbn [IPOST]. do 4 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. ma_close_imem RT AF m c.
        -- cbn [wof]. unfold hd_ok_s, r00. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| reflexivity| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.   (* [N7] FLW *)
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false
          by (symmetry; apply Z.eqb_neq; intros E0; apply (proj2 (Z_infl_pure3.fdict_clang _ RH64)) in E0; lia). cbn [negb].
        zs. zs. tail9f304 XO.
        apply evt_done. split.
        -- cbn [IPOST]. do 4 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. ma_close_imem RT AF m c.
        -- cbn [wof]. unfold hd_ok_s, r00. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| reflexivity| unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| | exact Pisr].   (* [N7] FLW *)
           ired. rewrite HPUT0. reflexivity.
  }
  {
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof (xo_wb _ XO) as XWB.
  (* [c53] a23's Pwb says is_wbits s = ix_wb X; mine says 15, which is ix_wb X (shim).  State it a23's way, so the walk's
     rewrites leave ix_wb X where a23's do *)
  assert (Pwb' : is_wbits s = ix_wb X) by (rewrite Pwb; reflexivity). clear Pwb. rename Pwb' into Pwb.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (rewrite HM; unfold HEAD; lia).
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  unfold hd_zres. cbv zeta.
  rewrite (hd_x_spec (ir_hold r) RH64).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. clear RH Rin Pfl PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite Phd, Pwb in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_HEAD_Z.

  zs. zs. zs. zs. if_true. zs. zs. if_true.
  zs. rewrite ?WLm.
  assert (W1' : Z.land (is_wrap s) 1 = 1) by (destruct Pw as [-> | ->]; reflexivity).
  rewrite ?W1'. change (1 =? 0) with false. cbn [orb].
  zs. first [if_false | br_false].
  zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zs. br_cases K; rewrite Z_infl_pure3.hd_x_clang in K by lia; change 18446744073709551615 with (Z.ones 64) in K; rewrite Z.land_ones in K by lia.
  2:{
    assert (E7 : (hd_x (ir_hold r) mod 31 =? 0) = false).
    { apply Z.eqb_neq. intros E0. apply (proj2 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))) in E0. lia. }
    rewrite E7. cbn [negb].
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP. zs.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. ma_close_imem RT AF m c.
    + cbn [wof]. eapply Zg_infl_defs.PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr]. }
  assert (E7 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.mod31_clang _ (hd_x_range _ RH64))); exact K).
  rewrite E7. cbn [negb]. clear K E7.
  assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
  rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.

  zs. zs. zs. zs. br_cases K.
  -
    replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
    zs. zs. zs. zs. zs. if_true. zs. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
    zs. zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
    zs. zs. zs. zs. zs. zs. zs. zs.
    apply evt_done. split.
    + cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. ma_close_imem RT AF m c.
    + cbn [wof]. eapply Zg_infl_defs.PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr].
  - replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].

    assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) (Z.ones 4) <= 15).
    { rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2 ^ 4) ltac:(lia)) as Q. change (2 ^ 4) with 16 in Q. lia. }
    change (Z.ones 4) with 15 in RL4.
    assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
    change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4).
    set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *.
    zs. zs. zs. zs. br_cases K2.   (* [G1] 0xa0ee0 srl, 0xa0ee4 and, 0xa0ee8 li 7, 0xa0eec bltu 7 < l4 -> 0xa0f1c *)
    +
      replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
      zs. zs. zs. zs. zs. if_true. zs. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
      zs. zs. zs. if_true. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
      apply evt_done. split.
      * cbn [IPOST]. do 4 eexists. unfold drop4. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. ma_close_imem RT AF m c.
      * cbn [wof]. eapply Zg_infl_defs.PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr].
    + rewrite Pwb. replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].

      (* [G1] 0xa0ef0..0xa0f00 the state's shadow; 0xa0f08 ld, 0xa0f0c lw wbits, 0xa0f10 len, 0xa0f14 beqz wbits (8..15) *)
      zs. zs. zs. zs. zs. if_true. zs. zs. rewrite ?sx32_wz by lia. zs. zs. br_false.
      zs. br_cases KW.   (* [G1] 0xa0f18 bgeu wbits len -> 0xa1cc8 (ok); the fall-through is 0xa0f1c (BAD) *)
      2:{ (* [N4a] len > wbits: the stream's window is larger than this inflate's; BAD, invalid window size (0xa0f1c) *)
        replace (ix_wb X <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
        zs. zs. zs. zs. zs. if_true. zs. zs. zs.
        pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO.
        zs. zs. zs. if_true. zs. zs. zs.
        pose proof (xo_os _ XO) as XOS. unfold apart in XOS. zs. clear XOS XSEP.
        zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
        apply evt_done. split.
        * cbn [IPOST]. do 4 eexists. unfold drop4. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)]. ma_close_imem RT AF m c.
        * cbn [wof]. eapply Zg_infl_defs.PATG_step_bad; [exact HP| exact HM| reflexivity ..| exact Pisr]. }
      replace (ix_wb X <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].   (* [N4a] *)
      zs. br_true.   (* [G1] 0xa1cc8 bnez wbits -> 0xa1cdc (wbits 8..15 stays) *)

      zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
      zs. zs. zs. if_false. zs. zs. clear XOS XSEP.
      zs. zs. zs. zs.

      eapply evt_cut.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          apply (adler32_null_specA (ix_spb X) (ix_lo X) 0 0);
          [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| lia
          | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption] end. }
      cbv beta. intros msz1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mz1 & -> & MUa & WMa & MIz1 & STKz1).
      rewrite (ret_pc_even 654104) by lia.   (* [G1] 1.4 jal adler32 at 0x9fb14 returns to 0x9fb18 (compress; a23 0xa1d2c) *)
      lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc mz1 MUa WMa end. clear MUa WMa.
      rewrite Z_infl_pure3.dmax_clang in GA by lia.

      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS.
      zs. zs. zs. zs. zs. if_true. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. zs. clear SEPNO XSEP.
      zs. zs.
      zs. br_cases K3.
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 (Z_infl_pure3.fdict_clang _ RH64)); exact K3). cbn [negb].
        zs. tail9f304 XO.
        apply evt_done. split.
        -- cbn [IPOST]. do 4 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. ma_close_imem RT AF m c.
        -- cbn [wof]. unfold hd_ok_s, r00. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| reflexivity| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.   (* [N7] FLW *)
      *
        replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false
          by (symmetry; apply Z.eqb_neq; intros E0; apply (proj2 (Z_infl_pure3.fdict_clang _ RH64)) in E0; lia). cbn [negb].
        zs. zs. tail9f304 XO.
        apply evt_done. split.
        -- cbn [IPOST]. do 4 eexists. unfold hd_ok_s, r00. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
           unfold iadler32_init. ma_close_imem RT AF m c.
        -- cbn [wof]. unfold hd_ok_s, r00. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| reflexivity| unfold DICTID, FLAGS, HCRC; cbn; lia| reflexivity..| | exact Pisr].   (* [N7] FLW *)
           ired. rewrite HPUT0. reflexivity.
  }
Qed.

Lemma headA_core : forall X s c r r0 Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_HEAD_J q ms -> HDQ X r q ->
  ir_in r = ir_in r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_put r = ir_put r0 ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> 16 <= ir_bits r -> ir_put r = 0 ->
  evt asegs (fun ms' => IPOST RT X Σ (hd_zres s c r) ms' /\ PATG X (wof (hd_zres s c r))) ms.
Proof.
  intros X s c r r0 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ EI EO ER EP XO HS HREGS HP HM HB16 HPUT0.
  destruct HL as (m & -> & HMEM & HA). unfold HDQ, hhome in HQ. hred_in HQ.
  destruct HQ as ((E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29) & E26 & E12). subst x1 x10 x30 x31 x28 x7 x19 x27 x20 x29 x26. hred.
  destruct E12 as [E12|E12]; subst x12; hred.
  {
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite <- EI, <- EO, <- ER, <- EP in FRM. unfold iout in OUT. rewrite <- EP in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. clear RH Rin PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_HEAD_J.
  zs. zs. zs. first [if_true | br_true].
  eapply (headA_zpath X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]; ma_close_imem RT AF m c
    | unfold HDQ, hhome; hred; repeat split; first [reflexivity | left; reflexivity | right; reflexivity]
    | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HB16 | exact HPUT0 ].
  }
  {
  pose proof HMEM as ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite <- EI, <- EO, <- ER, <- EP in FRM. unfold iout in OUT. rewrite <- EP in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. clear RH Rin PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_HEAD_J.
  zs. zs. zs. first [if_true | br_true].
  eapply (headA_zpath X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]; ma_close_imem RT AF m c
    | unfold HDQ, hhome; hred; repeat split; first [reflexivity | left; reflexivity | right; reflexivity]
    | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HB16 | exact HPUT0 ].
  }
Qed.
Lemma arm_HEAD_okG : forall flush, arm_stmtg RT flush HEAD PC_HEAD (arm_HEAD ivar_ref).
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW _ HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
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
  assert (HP1 : PATG X (mkW s c r1)) by (eapply Zg_infl_defs.PATG_regs; [exact HP| assumption..]).
  exact (headA_core X s c r1 r Σ q1 ms1 HJ HQ EI EO ER EP XO HS HREGS1 HP1 HM HB16 ltac:(rewrite EP; exact HPUT0)).
Qed.
End A_HEAD.
