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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_TYPE RefInflateSafeH DeflateLz.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout Z_bkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Z_infl_a_typeA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_infl_fastA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Local Ltac lia ::= gi_lia_tuned.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.islia ::= gi_islia.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_with XO f ::= gi_isep_with XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_win XO f ::= gi_isep_win XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A.ZG_dkit.cell_eq ::= gi_cell_eq.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_c_kitA.ma_close_common RT AF X Σ m m1 MU WM XO HS HA il ft ::= ma_close_commonF RT AF X Σ m m1 MU WM XO HS HA il ft.
Ltac tail9f108 XO :=
  zs; zs; zs; if_true;
  let XOS := fresh "XOS" in pose proof (xo_os _ XO) as XOS; unfold apart in XOS; ix_sepS XO; zs; clear XOS;
  repeat match goal with H : (_ \/ _) /\ (_ \/ _) /\ (_ \/ _) |- _ => clear H end;
  zs; zs; zs; zs.

Section A_TYPE2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma typedoA_core_L1 : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOP RT X w Σ PC_TYPEDO x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATI X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  is_last (w_s w) <> 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPEDO ivar_ref flush w) ms' /\ PATI X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM HL1. cbn [w_s w_c w_r] in *.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB).
  assert (MFB : ir_bits r < 8).
  { destruct HM as [E|E]; rewrite E in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as [_ H]; exact H. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : is_flags s = 0).
  { destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; destruct HM as [E'|E']; rewrite E' in E; discriminate E. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (destruct HM as [E|E]; rewrite E; unfold TYPE, TYPEDO; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (PL : is_last s = 0 \/ is_last s = 1) by (destruct Pisr as [[H|H] _]; [left|right]; exact H).
  pose proof HS as (LV & FRS & SP0).
  pose proof (xo_state _ XO) as XAs0.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs0)))). clear XAs0.
  destruct (Z.eq_dec (is_last s) 0) as [L0|L1].
  2:{
      rewrite (arm_TYPEDO_last flush s c r L1).
      assert (L1' : is_last s = 1) by (destruct PL; [contradiction| assumption]).
      apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
      clear HCORE HMF HWF HWB Pfl Pgz RH Rin PHW HM PL HREGS.
      iarm_open HL. fold (iin m X) in IN. ix_openk XO.
      assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
      pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
      pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
      assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
      { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
      unfold ix_Wf in MU, AM.
      destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
      rewrite L1' in GA.
      zhide. unfold PC_TYPEDO.

      zs. zs. zs. zs. zs. if_true. zs. zs. if_false.
      zs. zs. zs. if_true. zs. zs. zs. zs. zs.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
      zs.
      rewrite (land63_small (Z.land (ir_bits r) 7)) by (pose proof (land7_le (ir_bits r) ltac:(lia)); lia).
      rewrite land_m8_u64 by lia. pose proof (land7_le (ir_bits r) ltac:(lia)) as L7.
      apply evt_done. split.
      - cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold iset_mode, irset_bits, irset_hold; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEM_intro. gi_s_frame_imem. gi_s_saved. gi_s_fake. eassumption. gi_s_zs.
    gi_s_ist. gi_s_isA. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve.
      - cbn [wof]. unfold hide in Pisr. eapply PATI_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold CHECK, FLAGS, HCRC; cbn; lia| reflexivity..| | bk_keep].
        destruct Pisr as [_ H2]; split; [ired; lia| exact H2]. }

  exfalso. exact (HL1 L0).
Qed.

Lemma typedoA_core_t0 : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOP RT X w Σ PC_TYPEDO x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATI X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  is_last (w_s w) = 0 ->
  (ir_hold (if ir_bits (w_r w) <? 3 then pullr (w_c w) (w_r w) else w_r w) / 2 ^ 1) mod 2 ^ 2 = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPEDO ivar_ref flush w) ms' /\ PATI X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM HL0 HT. cbn [w_s w_c w_r] in *.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB).
  assert (MFB : ir_bits r < 8).
  { destruct HM as [E|E]; rewrite E in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as [_ H]; exact H. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : is_flags s = 0).
  { destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; destruct HM as [E'|E']; rewrite E' in E; discriminate E. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (destruct HM as [E|E]; rewrite E; unfold TYPE, TYPEDO; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (PL : is_last s = 0 \/ is_last s = 1) by (destruct Pisr as [[H|H] _]; [left|right]; exact H).
  pose proof HS as (LV & FRS & SP0).
  pose proof (xo_state _ XO) as XAs0.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs0)))). clear XAs0.
  destruct (Z.eq_dec (is_last s) 0) as [L0|L1].
  2:{ exfalso. exact (L1 HL0). }
  eapply evt_cut.
  { destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA).
    pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _ & _ & _ & [_ ST] & _).
    unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in FRM, ST.
    destruct ST as [GA _ _ _ _ _ _ _]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
    ix_openk XO.
    assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
    zhide. unfold PC_TYPEDO.
    zs. zs. zs. zs. zs. if_true. zs. zs. if_true.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt _ _ (MS _ ?F _ ?fc _ _ _) =>
      eapply (typedoA_nb3 RT AF X s c r Σ (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc));
      [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31 w_r]; repeat split; reflexivity
      | reflexivity| reflexivity| exact XO| exact HS| exact HREGS| exact HP| exact MFB] end). }
  intros ms1 [(r1 & q1 & EN & HR1 & HJ & (HH & E19 & E11 & E10))|(r1 & EN & HR1 & HLV)].
  2:{ rewrite (arm_TYPEDO_leave flush s c r _ L0 EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct HR1 as [->| ->]; [exact HP| eapply PATI_regs; [exact HP| reflexivity..]]. }
  assert (HT' : (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 = 0).
  { destruct HR1 as [[-> HB]|(-> & HB1 & HB2)];
      [replace (ir_bits r <? 3) with false in HT by (symmetry; apply Z.ltb_ge; lia)
      | replace (ir_bits r <? 3) with true in HT by (symmetry; apply Z.ltb_lt; lia)]; exact HT. }
  pose proof (Rin (ir_next r)) as RBy.
  assert (RH1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1).
  { destruct HR1 as [[-> _]|(-> & H1 & H2)]; [exact RH|].
    pullr_rw c r. exact (pull_hold_range (arr_get (ic_input c) (ir_next r)) (ir_bits r) (ir_hold r) RBy ltac:(lia) RH). }
  destruct (nb_r1_facts c r r1 3 HREGS ltac:(rewrite Pin; exact Pin1) ltac:(lia) HR1) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  rewrite (arm_TYPEDO_run flush s c r s c r1 L0 EN ltac:(lia) RH1). unfold typedo_B. cbn [w_s w_c w_r].
  assert (HP1 : PATI X (mkW s c r1)) by (eapply PATI_regs; [exact HP| assumption..]).
  assert (Rv : 0 <= ir_hold r1 mod 2 ^ 1 < 2) by (apply Z.mod_pos_bound; lia).
  assert (Rt : 0 <= (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 < 4) by (apply Z.mod_pos_bound; lia).
  assert (HISR' : forall v M, 0 <= v < 2 -> ISR (iset_mode (iset_last s v) M)) by (intros v M Hv; destruct Pisr as [_ H2]; split; [ired; lia| exact H2]).
  assert (HISRf : forall v, 0 <= v < 2 -> ISR (iset_mode (fixedtables (iset_last s v)) LEN_)) by (intros v Hv; destruct Pisr as [_ H2]; split; [cbn; lia| exact H2]).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear RH HCORE HMF HWF HWB Rin Pfl PL HR1 HM EN RBy HREGS Pisr Pgz PHW MFB.

  destruct q1 as [y1 y5 x6 x7 y10 y11 y12 x13 x14 y15 x16 y17 y19 x20 x22 y23 x25 y26 x28 y29 x30 x31 F fc].
  unfold hhome in HH. cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31] in *.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst y1 y15 y5 y17 y23 y19 y11 y10.
  assert (HJ' : ILOOPk RT X (mkW s c r1) Σ PC_TYPEDO_J (mkSH (wz (ix_Fr X)) (wz (ir_bits r1)) x6 x7 (wz (il_As (ix_L X) + 12)) (wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)) y12 x13 x14
                       (wz (il_As (ix_L X) + 8)) x16 (wz (ir_have r1)) (wz (il_NI (ix_L X) + ir_next r1)) x20 x22 (wz (ir_hold r1)) x25 y26 x28 y29 x30 x31 F fc) ms1) by exact HJ. clear HJ.
  iarm_openk HJ'. hred.
  remember (ir_hold r1 mod 2 ^ 1) as v eqn:Ev. remember ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2) as t eqn:Et.
  fold (iin m X) in IN. ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_TYPEDO_J.

  zs. zs. if_true. zs. zs. zs. rewrite land1_mod, type_bits by lia. rewrite <- Ev, <- Et. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. br_cases K1; rewrite ?signed_wz in K1 by lia.
  -
    zs. zs. br_cases K2.
    +
      assert (T3 : t = 3) by lia.
      exfalso. lia.
    +
      assert (T2 : t = 2) by lia.
      exfalso. lia.
  - zs. br_cases K2.
    +
      assert (T1 : t = 1) by lia.
      exfalso. lia.
    +
      assert (T0 : t = 0) by lia.
      replace (t =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      zs. zs. zs.
      tail9f108 XO.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia. rewrite ?swrap32_small by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        unfold fixedtables. gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEM_intro. gi_s_frame_imem. gi_s_saved. gi_s_fake. eassumption. gi_s_zs.
    gi_s_ist. gi_s_isA. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve.
      * cbn [wof]. eapply PATI_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold STORED, FLAGS, HCRC; cbn; lia| reflexivity..| apply HISR'; lia| bk_keep].
Qed.

Lemma typedoA_core_t1 : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOP RT X w Σ PC_TYPEDO x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATI X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  is_last (w_s w) = 0 ->
  (ir_hold (if ir_bits (w_r w) <? 3 then pullr (w_c w) (w_r w) else w_r w) / 2 ^ 1) mod 2 ^ 2 = 1 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPEDO ivar_ref flush w) ms' /\ PATI X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM HL0 HT. cbn [w_s w_c w_r] in *.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB).
  assert (MFB : ir_bits r < 8).
  { destruct HM as [E|E]; rewrite E in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as [_ H]; exact H. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : is_flags s = 0).
  { destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; destruct HM as [E'|E']; rewrite E' in E; discriminate E. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (destruct HM as [E|E]; rewrite E; unfold TYPE, TYPEDO; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (PL : is_last s = 0 \/ is_last s = 1) by (destruct Pisr as [[H|H] _]; [left|right]; exact H).
  pose proof HS as (LV & FRS & SP0).
  pose proof (xo_state _ XO) as XAs0.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs0)))). clear XAs0.
  destruct (Z.eq_dec (is_last s) 0) as [L0|L1].
  2:{ exfalso. exact (L1 HL0). }
  eapply evt_cut.
  { destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA).
    pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _ & _ & _ & [_ ST] & _).
    unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in FRM, ST.
    destruct ST as [GA _ _ _ _ _ _ _]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
    ix_openk XO.
    assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
    zhide. unfold PC_TYPEDO.
    zs. zs. zs. zs. zs. if_true. zs. zs. if_true.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt _ _ (MS _ ?F _ ?fc _ _ _) =>
      eapply (typedoA_nb3 RT AF X s c r Σ (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc));
      [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31 w_r]; repeat split; reflexivity
      | reflexivity| reflexivity| exact XO| exact HS| exact HREGS| exact HP| exact MFB] end). }
  intros ms1 [(r1 & q1 & EN & HR1 & HJ & (HH & E19 & E11 & E10))|(r1 & EN & HR1 & HLV)].
  2:{ rewrite (arm_TYPEDO_leave flush s c r _ L0 EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct HR1 as [->| ->]; [exact HP| eapply PATI_regs; [exact HP| reflexivity..]]. }
  assert (HT' : (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 = 1).
  { destruct HR1 as [[-> HB]|(-> & HB1 & HB2)];
      [replace (ir_bits r <? 3) with false in HT by (symmetry; apply Z.ltb_ge; lia)
      | replace (ir_bits r <? 3) with true in HT by (symmetry; apply Z.ltb_lt; lia)]; exact HT. }
  pose proof (Rin (ir_next r)) as RBy.
  assert (RH1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1).
  { destruct HR1 as [[-> _]|(-> & H1 & H2)]; [exact RH|].
    pullr_rw c r. exact (pull_hold_range (arr_get (ic_input c) (ir_next r)) (ir_bits r) (ir_hold r) RBy ltac:(lia) RH). }
  destruct (nb_r1_facts c r r1 3 HREGS ltac:(rewrite Pin; exact Pin1) ltac:(lia) HR1) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  rewrite (arm_TYPEDO_run flush s c r s c r1 L0 EN ltac:(lia) RH1). unfold typedo_B. cbn [w_s w_c w_r].
  assert (HP1 : PATI X (mkW s c r1)) by (eapply PATI_regs; [exact HP| assumption..]).
  assert (Rv : 0 <= ir_hold r1 mod 2 ^ 1 < 2) by (apply Z.mod_pos_bound; lia).
  assert (Rt : 0 <= (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 < 4) by (apply Z.mod_pos_bound; lia).
  assert (HISR' : forall v M, 0 <= v < 2 -> ISR (iset_mode (iset_last s v) M)) by (intros v M Hv; destruct Pisr as [_ H2]; split; [ired; lia| exact H2]).
  assert (HISRf : forall v, 0 <= v < 2 -> ISR (iset_mode (fixedtables (iset_last s v)) LEN_)) by (intros v Hv; destruct Pisr as [_ H2]; split; [cbn; lia| exact H2]).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear RH HCORE HMF HWF HWB Rin Pfl PL HR1 HM EN RBy HREGS Pisr Pgz PHW MFB.

  destruct q1 as [y1 y5 x6 x7 y10 y11 y12 x13 x14 y15 x16 y17 y19 x20 x22 y23 x25 y26 x28 y29 x30 x31 F fc].
  unfold hhome in HH. cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31] in *.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst y1 y15 y5 y17 y23 y19 y11 y10.
  assert (HJ' : ILOOPk RT X (mkW s c r1) Σ PC_TYPEDO_J (mkSH (wz (ix_Fr X)) (wz (ir_bits r1)) x6 x7 (wz (il_As (ix_L X) + 12)) (wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)) y12 x13 x14
                       (wz (il_As (ix_L X) + 8)) x16 (wz (ir_have r1)) (wz (il_NI (ix_L X) + ir_next r1)) x20 x22 (wz (ir_hold r1)) x25 y26 x28 y29 x30 x31 F fc) ms1) by exact HJ. clear HJ.
  iarm_openk HJ'. hred.
  remember (ir_hold r1 mod 2 ^ 1) as v eqn:Ev. remember ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2) as t eqn:Et.
  fold (iin m X) in IN. ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_TYPEDO_J.

  zs. zs. if_true. zs. zs. zs. rewrite land1_mod, type_bits by lia. rewrite <- Ev, <- Et. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. br_cases K1; rewrite ?signed_wz in K1 by lia.
  -
    zs. zs. br_cases K2.
    +
      assert (T3 : t = 3) by lia.
      exfalso. lia.
    +
      assert (T2 : t = 2) by lia.
      exfalso. lia.
  - zs. br_cases K2.
    +
      assert (T1 : t = 1) by lia.
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with true by (symmetry; apply Z.eqb_eq; lia).
      replace (flush =? Z_TREES) with false by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia).
      pose proof (xo_state _ XO) as (XA0 & XA16 & XA2 & _).
      assert (RAs : 0 < il_As (ix_L X) < 2^64) by (unfold STACK_WIN in *; lia).
      lazymatch type of MU with munch ?W ?ma ?mb =>
        assert (MUk : munch ((ix_lo X, ix_spb X) :: W) ma mb)
          by (apply (munch_weaken W); [intros x O; cbn [outside] in O; exact (proj2 O)| exact MU]);
        assert (AMk : forall m', munch ((ix_lo X, ix_spb X) :: W) m m' -> wmono bsegs m m' -> ART RT Σ m')
          by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' ((ix_lo X, ix_spb X) :: W) (ix_lo X) HA);
              [rewrite SP0; lia| exact MU'| exact WM'
              | apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| exact (wclient_WfS RT X Σ XO HS)]])
      end.
      clear MU AM. rename MUk into MU. rename AMk into AM.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO.
      lazymatch goal with STq : stk bsegs ?mq (ix_lo X) (ix_spb X) |- _ =>
        destruct (stk_carve bsegs mq (ix_lo X) (ix_spb X) 16 STq ltac:(lia)) as [_ (jcf & CF)] end.
      replace (ix_spb X - Z.of_nat 16) with (ix_spb X + -16) in CF by lia.
      zs. zs. zs. zs. zs. zs.
      zs. ifF.
      zs. al8 (il_As (ix_L X)). zs. ifF.
      clear RAs XA0 XA16 XA2.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        pose proof (af_client_consts RT AF Σ mc (AM mc MU WM)) as (CC1 & CC2 & _ & _) end.
      unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in CC1, CC2.
      zs. zs. zs.
      clear CC1 CC2.
      zs. zs. zs. zs. zs. if_false.
      zs. zs. zs. zs.
      zs. zs. zs. zs. if_false.
      zs. zs. zs.
      zs. zs. zs. zs. if_false.
      zs. zs. zs.
      zs. zs. zs. zs. zs. if_false.
      zs. zs.
      zs. zs. zs.
      try clear CF jcf.
      zs. zs. zs. if_true.
      zs. zs. zs. zs. zs.
      clear XOS XSEP.
      zs. zs. rewrite ?EF. zs. zs.
      zs.
      ifT.
      zs. zs. zs. zs.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia. rewrite ?swrap32_small by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        unfold fixedtables. gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEM_intro. gi_s_frame_imem. gi_s_saved. gi_s_fake. eassumption. gi_s_zs.
    gi_s_ist. gi_s_isA. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve.
      * cbn [wof]. eapply PATI_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold LEN_, FLAGS, HCRC; cbn; lia| reflexivity..| apply HISRf; lia| bk_keep].
    +
      assert (T0 : t = 0) by lia.
      exfalso. lia.
Qed.

Lemma typedoA_core_t2 : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOP RT X w Σ PC_TYPEDO x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATI X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  is_last (w_s w) = 0 ->
  (ir_hold (if ir_bits (w_r w) <? 3 then pullr (w_c w) (w_r w) else w_r w) / 2 ^ 1) mod 2 ^ 2 = 2 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPEDO ivar_ref flush w) ms' /\ PATI X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM HL0 HT. cbn [w_s w_c w_r] in *.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB).
  assert (MFB : ir_bits r < 8).
  { destruct HM as [E|E]; rewrite E in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as [_ H]; exact H. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : is_flags s = 0).
  { destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; destruct HM as [E'|E']; rewrite E' in E; discriminate E. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (destruct HM as [E|E]; rewrite E; unfold TYPE, TYPEDO; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (PL : is_last s = 0 \/ is_last s = 1) by (destruct Pisr as [[H|H] _]; [left|right]; exact H).
  pose proof HS as (LV & FRS & SP0).
  pose proof (xo_state _ XO) as XAs0.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs0)))). clear XAs0.
  destruct (Z.eq_dec (is_last s) 0) as [L0|L1].
  2:{ exfalso. exact (L1 HL0). }
  eapply evt_cut.
  { destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA).
    pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _ & _ & _ & [_ ST] & _).
    unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in FRM, ST.
    destruct ST as [GA _ _ _ _ _ _ _]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
    ix_openk XO.
    assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
    zhide. unfold PC_TYPEDO.
    zs. zs. zs. zs. zs. if_true. zs. zs. if_true.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt _ _ (MS _ ?F _ ?fc _ _ _) =>
      eapply (typedoA_nb3 RT AF X s c r Σ (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc));
      [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31 w_r]; repeat split; reflexivity
      | reflexivity| reflexivity| exact XO| exact HS| exact HREGS| exact HP| exact MFB] end). }
  intros ms1 [(r1 & q1 & EN & HR1 & HJ & (HH & E19 & E11 & E10))|(r1 & EN & HR1 & HLV)].
  2:{ rewrite (arm_TYPEDO_leave flush s c r _ L0 EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct HR1 as [->| ->]; [exact HP| eapply PATI_regs; [exact HP| reflexivity..]]. }
  assert (HT' : (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 = 2).
  { destruct HR1 as [[-> HB]|(-> & HB1 & HB2)];
      [replace (ir_bits r <? 3) with false in HT by (symmetry; apply Z.ltb_ge; lia)
      | replace (ir_bits r <? 3) with true in HT by (symmetry; apply Z.ltb_lt; lia)]; exact HT. }
  pose proof (Rin (ir_next r)) as RBy.
  assert (RH1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1).
  { destruct HR1 as [[-> _]|(-> & H1 & H2)]; [exact RH|].
    pullr_rw c r. exact (pull_hold_range (arr_get (ic_input c) (ir_next r)) (ir_bits r) (ir_hold r) RBy ltac:(lia) RH). }
  destruct (nb_r1_facts c r r1 3 HREGS ltac:(rewrite Pin; exact Pin1) ltac:(lia) HR1) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  rewrite (arm_TYPEDO_run flush s c r s c r1 L0 EN ltac:(lia) RH1). unfold typedo_B. cbn [w_s w_c w_r].
  assert (HP1 : PATI X (mkW s c r1)) by (eapply PATI_regs; [exact HP| assumption..]).
  assert (Rv : 0 <= ir_hold r1 mod 2 ^ 1 < 2) by (apply Z.mod_pos_bound; lia).
  assert (Rt : 0 <= (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 < 4) by (apply Z.mod_pos_bound; lia).
  assert (HISR' : forall v M, 0 <= v < 2 -> ISR (iset_mode (iset_last s v) M)) by (intros v M Hv; destruct Pisr as [_ H2]; split; [ired; lia| exact H2]).
  assert (HISRf : forall v, 0 <= v < 2 -> ISR (iset_mode (fixedtables (iset_last s v)) LEN_)) by (intros v Hv; destruct Pisr as [_ H2]; split; [cbn; lia| exact H2]).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear RH HCORE HMF HWF HWB Rin Pfl PL HR1 HM EN RBy HREGS Pisr Pgz PHW MFB.

  destruct q1 as [y1 y5 x6 x7 y10 y11 y12 x13 x14 y15 x16 y17 y19 x20 x22 y23 x25 y26 x28 y29 x30 x31 F fc].
  unfold hhome in HH. cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31] in *.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst y1 y15 y5 y17 y23 y19 y11 y10.
  assert (HJ' : ILOOPk RT X (mkW s c r1) Σ PC_TYPEDO_J (mkSH (wz (ix_Fr X)) (wz (ir_bits r1)) x6 x7 (wz (il_As (ix_L X) + 12)) (wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)) y12 x13 x14
                       (wz (il_As (ix_L X) + 8)) x16 (wz (ir_have r1)) (wz (il_NI (ix_L X) + ir_next r1)) x20 x22 (wz (ir_hold r1)) x25 y26 x28 y29 x30 x31 F fc) ms1) by exact HJ. clear HJ.
  iarm_openk HJ'. hred.
  remember (ir_hold r1 mod 2 ^ 1) as v eqn:Ev. remember ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2) as t eqn:Et.
  fold (iin m X) in IN. ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_TYPEDO_J.

  zs. zs. if_true. zs. zs. zs. rewrite land1_mod, type_bits by lia. rewrite <- Ev, <- Et. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. br_cases K1; rewrite ?signed_wz in K1 by lia.
  -
    zs. zs. br_cases K2.
    +
      assert (T3 : t = 3) by lia.
      exfalso. lia.
    +
      assert (T2 : t = 2) by lia.
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 2) with true by (symmetry; apply Z.eqb_eq; lia).
      zs. zs. zs.
      tail9f108 XO.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia. rewrite ?swrap32_small by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        unfold fixedtables. gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEM_intro. gi_s_frame_imem. gi_s_saved. gi_s_fake. eassumption. gi_s_zs.
    gi_s_ist. gi_s_isA. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve.
      * cbn [wof]. eapply PATI_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold TABLE, FLAGS, HCRC; cbn; lia| reflexivity..| apply HISR'; lia| bk_keep].
  - zs. br_cases K2.
    +
      assert (T1 : t = 1) by lia.
      exfalso. lia.
    +
      assert (T0 : t = 0) by lia.
      exfalso. lia.
Qed.

Lemma typedoA_core_t3 : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOP RT X w Σ PC_TYPEDO x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATI X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  is_last (w_s w) = 0 ->
  (ir_hold (if ir_bits (w_r w) <? 3 then pullr (w_c w) (w_r w) else w_r w) / 2 ^ 1) mod 2 ^ 2 = 3 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPEDO ivar_ref flush w) ms' /\ PATI X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM HL0 HT. cbn [w_s w_c w_r] in *.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB).
  assert (MFB : ir_bits r < 8).
  { destruct HM as [E|E]; rewrite E in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as [_ H]; exact H. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : is_flags s = 0).
  { destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; destruct HM as [E'|E']; rewrite E' in E; discriminate E. }
  assert (RMODE : 0 <= is_mode s < 2^31) by (destruct HM as [E|E]; rewrite E; unfold TYPE, TYPEDO; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (PL : is_last s = 0 \/ is_last s = 1) by (destruct Pisr as [[H|H] _]; [left|right]; exact H).
  pose proof HS as (LV & FRS & SP0).
  pose proof (xo_state _ XO) as XAs0.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs0)))). clear XAs0.
  destruct (Z.eq_dec (is_last s) 0) as [L0|L1].
  2:{ exfalso. exact (L1 HL0). }
  eapply evt_cut.
  { destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA).
    pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _ & _ & _ & [_ ST] & _).
    unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in FRM, ST.
    destruct ST as [GA _ _ _ _ _ _ _]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
    ix_openk XO.
    assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
    zhide. unfold PC_TYPEDO.
    zs. zs. zs. zs. zs. if_true. zs. zs. if_true.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt _ _ (MS _ ?F _ ?fc _ _ _) =>
      eapply (typedoA_nb3 RT AF X s c r Σ (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc));
      [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31 w_r]; repeat split; reflexivity
      | reflexivity| reflexivity| exact XO| exact HS| exact HREGS| exact HP| exact MFB] end). }
  intros ms1 [(r1 & q1 & EN & HR1 & HJ & (HH & E19 & E11 & E10))|(r1 & EN & HR1 & HLV)].
  2:{ rewrite (arm_TYPEDO_leave flush s c r _ L0 EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct HR1 as [->| ->]; [exact HP| eapply PATI_regs; [exact HP| reflexivity..]]. }
  assert (HT' : (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 = 3).
  { destruct HR1 as [[-> HB]|(-> & HB1 & HB2)];
      [replace (ir_bits r <? 3) with false in HT by (symmetry; apply Z.ltb_ge; lia)
      | replace (ir_bits r <? 3) with true in HT by (symmetry; apply Z.ltb_lt; lia)]; exact HT. }
  pose proof (Rin (ir_next r)) as RBy.
  assert (RH1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1).
  { destruct HR1 as [[-> _]|(-> & H1 & H2)]; [exact RH|].
    pullr_rw c r. exact (pull_hold_range (arr_get (ic_input c) (ir_next r)) (ir_bits r) (ir_hold r) RBy ltac:(lia) RH). }
  destruct (nb_r1_facts c r r1 3 HREGS ltac:(rewrite Pin; exact Pin1) ltac:(lia) HR1) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  rewrite (arm_TYPEDO_run flush s c r s c r1 L0 EN ltac:(lia) RH1). unfold typedo_B. cbn [w_s w_c w_r].
  assert (HP1 : PATI X (mkW s c r1)) by (eapply PATI_regs; [exact HP| assumption..]).
  assert (Rv : 0 <= ir_hold r1 mod 2 ^ 1 < 2) by (apply Z.mod_pos_bound; lia).
  assert (Rt : 0 <= (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 < 4) by (apply Z.mod_pos_bound; lia).
  assert (HISR' : forall v M, 0 <= v < 2 -> ISR (iset_mode (iset_last s v) M)) by (intros v M Hv; destruct Pisr as [_ H2]; split; [ired; lia| exact H2]).
  assert (HISRf : forall v, 0 <= v < 2 -> ISR (iset_mode (fixedtables (iset_last s v)) LEN_)) by (intros v Hv; destruct Pisr as [_ H2]; split; [cbn; lia| exact H2]).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear RH HCORE HMF HWF HWB Rin Pfl PL HR1 HM EN RBy HREGS Pisr Pgz PHW MFB.

  destruct q1 as [y1 y5 x6 x7 y10 y11 y12 x13 x14 y15 x16 y17 y19 x20 x22 y23 x25 y26 x28 y29 x30 x31 F fc].
  unfold hhome in HH. cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h26 h25 h23 h22 h28 h29 h30 h31] in *.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst y1 y15 y5 y17 y23 y19 y11 y10.
  assert (HJ' : ILOOPk RT X (mkW s c r1) Σ PC_TYPEDO_J (mkSH (wz (ix_Fr X)) (wz (ir_bits r1)) x6 x7 (wz (il_As (ix_L X) + 12)) (wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)) y12 x13 x14
                       (wz (il_As (ix_L X) + 8)) x16 (wz (ir_have r1)) (wz (il_NI (ix_L X) + ir_next r1)) x20 x22 (wz (ir_hold r1)) x25 y26 x28 y29 x30 x31 F fc) ms1) by exact HJ. clear HJ.
  iarm_openk HJ'. hred.
  remember (ir_hold r1 mod 2 ^ 1) as v eqn:Ev. remember ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2) as t eqn:Et.
  fold (iin m X) in IN. ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_TYPEDO_J.

  zs. zs. if_true. zs. zs. zs. rewrite land1_mod, type_bits by lia. rewrite <- Ev, <- Et. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs. br_cases K1; rewrite ?signed_wz in K1 by lia.
  -
    zs. zs. br_cases K2.
    +
      assert (T3 : t = 3) by lia.
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 2) with false by (symmetry; apply Z.eqb_neq; lia).
      zs. zs. zs. zs. zs. if_true. zs. zs.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
      zs. zs.
      tail9f108 XO.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia. rewrite ?swrap32_small by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; unfold r_drop3; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. gi_s_intro IMEM_intro. gi_s_frame_imem. gi_s_saved. gi_s_fake. eassumption. gi_s_zs.
    gi_s_ist. gi_s_isA. gi_s_isT. assumption. assumption. assumption. gi_s_iwin. assumption. gi_s_ilay.
    assumption. assumption. gi_s_out. assumption. gi_s_cp. assumption. Unshelve.
      * cbn [wof]. eapply PATI_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..| apply HISR'; lia| bk_keep].
    +
      assert (T2 : t = 2) by lia.
      exfalso. lia.
  - zs. br_cases K2.
    +
      assert (T1 : t = 1) by lia.
      exfalso. lia.
    +
      assert (T0 : t = 0) by lia.
      exfalso. lia.
Qed.

Lemma typedoA_core : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOP RT X w Σ PC_TYPEDO x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATI X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPEDO ivar_ref flush w) ms' /\ PATI X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X w Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM.
  destruct (Z.eq_dec (is_last (w_s w)) 0) as [L0|L1]; [| exact (typedoA_core_L1 flush X w Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM L1)].
  assert (RT4 : 0 <= (ir_hold (if ir_bits (w_r w) <? 3 then pullr (w_c w) (w_r w) else w_r w) / 2 ^ 1) mod 2 ^ 2 < 4) by (apply Z.mod_pos_bound; lia).
  destruct (Z.eq_dec ((ir_hold (if ir_bits (w_r w) <? 3 then pullr (w_c w) (w_r w) else w_r w) / 2 ^ 1) mod 2 ^ 2) 0) as [T0|T0]; [exact (typedoA_core_t0 flush X w Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM L0 T0)|].
  destruct (Z.eq_dec ((ir_hold (if ir_bits (w_r w) <? 3 then pullr (w_c w) (w_r w) else w_r w) / 2 ^ 1) mod 2 ^ 2) 1) as [T1|T1]; [exact (typedoA_core_t1 flush X w Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM L0 T1)|].
  destruct (Z.eq_dec ((ir_hold (if ir_bits (w_r w) <? 3 then pullr (w_c w) (w_r w) else w_r w) / 2 ^ 1) mod 2 ^ 2) 2) as [T2|T2]; [exact (typedoA_core_t2 flush X w Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM L0 T2)|].
  apply (typedoA_core_t3 flush X w Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM L0). lia.
Qed.

Lemma typeA_core : forall flush X w Σ x10 x11 x12 x26 x29 ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOP RT X w Σ PC_TYPE x10 x11 x12 x26 x29 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATI X w -> is_mode (w_s w) = TYPE ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_TYPE ivar_ref flush w) ms' /\ PATI X (wof (arm_TYPE ivar_ref flush w))) ms.
Proof.
  intros flush X w Σ x10 x11 x12 x26 x29 ms EF RF HL XO HS HW HP HM.
  assert (EA : arm_TYPE ivar_ref flush w = arm_TYPEDO ivar_ref flush w).
  { unfold arm_TYPE. cbn [iv_flush_exits ivar_ref andb].
    replace (flush =? Z_BLOCK) with false by (symmetry; apply Z.eqb_neq; unfold Z_BLOCK; lia).
    replace (flush =? Z_TREES) with false by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia). reflexivity. }
  rewrite EA.
  eapply (evt_cut bsegs (ILOOP RT X w Σ PC_TYPEDO (wz (ix_flush X + -5)) (wz 2) x12 x26 x29)).
  2:{ intros ms1 H1. exact (typedoA_core flush X w Σ _ _ _ _ _ ms1 EF RF H1 XO HS HW HP (or_introl HM)). }
  rewrite <- EF in RF. exact (typeA_fall RT X w Σ x10 x11 x12 x26 x29 ms RF HL XO).
Qed.

End A_TYPE2.
