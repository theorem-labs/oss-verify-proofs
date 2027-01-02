(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments no longer have
   tags of work steps. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Zg_infl_defs.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_TYPE RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Zg_infl_a_typeA Zg_infl_defsA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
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

Ltac tail9d388 XO :=
  zs; zs; if_true;
  let XOS := fresh "XOS" in pose proof (xo_os _ XO) as XOS; unfold apart in XOS; ix_sepS XO; zs; clear XOS;
  repeat match goal with H : (_ \/ _) /\ (_ \/ _) /\ (_ \/ _) |- _ => clear H end;
  zs; zs; zs.

Section A_TYPE2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma typedoA_nb3K : forall X s c r Σ (q : iscrh) ms,
  ILOOPk RT X (mkW s c r) Σ PC_TYPEDO_NB q ms -> hhome X r q ->
  h11 q = wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB) -> h14 q = wz (il_As (ix_L X) + 12) -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> ir_bits r < 8 ->
  evt asegs (NBJk RT X Σ s c r 3 PC_TYPEDO_J
               (fun r1 q' => hhome X r1 q' /\ h26 q' = wz (il_NI (ix_L X) + ir_next r1) /\ h11 q' = wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)
                             /\ h14 q' = wz (il_As (ix_L X) + 12) /\ h15 q' = wz (il_As (ix_L X)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E11 E14 E26 XO HS HREGS HP MFB.
  destruct HL as (m & -> & HMEM & HA). hred. unfold hhome in HH. hred_in HH. cbn [h11 h14 h26] in E11, E14, E26. destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *. unfold iin in IN.
  rewrite Fin, Fout, Fput, Fret in FRM. clear Fin Fout Fput Fret.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r Z_infl_defs.ix_input ixP] in Pin, Pin1.
  pose proof (Rin (ir_next r)) as RBy.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (NXB : 0 <= ir_next r /\ ir_next r + ir_have r = arr_len (ix_input X)) by (rewrite Pin in Rnh; lia).
  ix_open XO. destruct HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  unfold PC_TYPEDO_NB, PC_TYPEDO_J.

  assert (PULL : forall (y12 y13 : word) m0, m0 = m -> 0 < ir_have r -> ir_bits r < 3 ->
    evt asegs (NBJk RT X Σ s c r 3 PC_TYPEDO_J
               (fun r1 q' => hhome X r1 q' /\ h26 q' = wz (il_NI (ix_L X) + ir_next r1) /\ h11 q' = wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)
                             /\ h14 q' = wz (il_As (ix_L X) + 12) /\ h15 q' = wz (il_As (ix_L X))))
      (MS (mkR (wz (il_As (ix_L X) + 8)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 (wz (il_As (ix_L X) + 56)) (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
               (wz (Z.shiftr (il_As (ix_L X) + 12) 3 + SHB)) y12 y13 (wz (il_As (ix_L X) + 12)) (wz (il_As (ix_L X))) x16 x17
               (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB)
               x22 x23 (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_NI (ix_L X) + ir_next r)) (wz (ir_have r))
               (wz (il_As (ix_L X) + 28)) (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) (wz (il_As (ix_L X) + 108)))
          F (wz 0x9cf64) fc None m0 (seg_rom asegs))).
  { intros y12 y13 m0 -> HV HBt.
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    assert (RH64 : 0 <= ir_hold r < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RH)|]; apply Z.pow_le_mono_r; lia).
    zstep. clear RD. zstep. rewrite ?swrap32_small by lia. zstep. zstep. zstep. zstep. rewrite <- Pin. rewrite !pull_shift by lia. rewrite lor8_small by lia.
    zstep.
    apply evt_done. left. eexists (pullr c r), _. split; [| split].
    - rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (ir_have r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    - right. split; [reflexivity| lia].
    - split; [eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| reflexivity..]| exact HA]|].
      hred. unfold hhome. hred. pullr_rw c r. repeat split; ireg. }
  zstep. zstep. br_cases K.
  -
    zstep.
    apply evt_done. left. eexists r, _. split; [| split].
    + rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + left. split; [reflexivity| lia].
    + split; [eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]|]. hred. unfold hhome. hred. repeat split; reflexivity.
  - zstep. zstep. br_cases K2.
    +
      destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
      pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
      destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(rewrite Pin in Rnh; lia)) as (b & BY & SHOK).
      replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
      assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
      unfold shad in BY.
      pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                    ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
      zstep. zstep. zstep. rewrite (sxb_small b) by lia. clear RD. zstep.
      destruct SHOK as [H0 | (H1 & H2)].
      * rewrite H0. if_true. apply (PULL _ _ m eq_refl ltac:(lia) ltac:(lia)).
      * ifF. zstep. zstep. zstep.
        replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
        ifT_s. zstep. apply (PULL _ _ m eq_refl ltac:(lia) ltac:(lia)).
    +
      zstep. zstep. zstep. zstep. zstep. if_true.
      apply evt_done. right. exists r. split; [| split].
      * rewrite NEEDBITS3_eq by lia. replace (ir_bits r <? 3) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (ir_have r =? 0) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
      * left. reflexivity.
      * eapply ILEAVE_intro; try reflexivity; [eapply IMEML_of_IMEMK; [exact HMEM| reflexivity..]| exact HA].
Qed.

Lemma typedoA_coreK : forall flush X w Σ q ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOPk RT X w Σ PC_TYPEDO q ms -> hhome X (w_r w) q -> h26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> PATG X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_TYPEDO ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X [s c r] Σ [z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z19 z20 z22 z23 z26 z27 z28 z29 z30 z31 zF zfc] ms EF RF HL HH E26 XO HS HW HP HM. cbn [w_s w_c w_r] in *.
  unfold hhome in HH. hred_in HH. hred_in E26. destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29).
  subst z1 z10 z30 z31 z28 z7 z19 z27 z20 z29 z26.
  destruct HW as (HCORE & HREGS & HMF & HWF & HWB).
  assert (MFB : ir_bits r < 8).
  { destruct HM as [E|E]; rewrite E in HMF; unfold MF in HMF; cbn in HMF; destruct HMF as [_ H]; exact H. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW)).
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
      iarm_openk HL. hred. ix_openk XO.
      assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
      pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
      pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
      pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
      assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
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
      - cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; unfold iset_mode, irset_bits, irset_hold; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        ma_close_imem RT AF m c.
      - cbn [wof]. unfold hide in Pisr. eapply Zg_infl_defs.PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold CHECK, FLAGS, HCRC; cbn; lia| reflexivity..|].
        destruct Pisr as [_ H2]; split; [ired; lia| exact H2]. }

  eapply evt_cut.
  { destruct HL as (m & -> & HMEM & HA). hred.
    pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & _ & _ & _ & [_ ST] & _).
    unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in FRM, ST, Fin, Fout, Fput, Fret. rewrite Fin, Fout, Fput, Fret in FRM.
    destruct ST as [GA _ _ _ _ _ _ _]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
    ix_openk XO.
    assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
    zhide. unfold PC_TYPEDO.
    zs. zs. zs. zs. zs. if_true. zs. zs. if_true.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt _ _ (MS _ ?F _ ?fc _ _ _) =>
      eapply (typedoA_nb3K X s c r Σ (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc));
      [eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; cbn [h22 h5 h6 h1 h10 h11 h12 h13 h14 h15 h16 h17 h19 h26 h30 h27 h20 h23 h31 h28 h29 h7 w_r]; repeat split; reflexivity
      | reflexivity| reflexivity| reflexivity| exact XO| exact HS| exact HREGS| exact HP| exact MFB] end). }
  intros ms1 [(r1 & q1 & EN & HR1 & HJ & (HH & E26 & E11 & E14 & E15))|(r1 & EN & HR1 & HLV)].
  2:{ rewrite (arm_TYPEDO_leave flush s c r _ L0 EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct HR1 as [->| ->]; [exact HP| eapply Zg_infl_defs.PATG_regs; [exact HP| reflexivity..]]. }
  pose proof (Rin (ir_next r)) as RBy.
  assert (RH1 : 0 <= ir_hold r1 < 2 ^ ir_bits r1).
  { destruct HR1 as [[-> _]|(-> & H1 & H2)]; [exact RH|].
    pullr_rw c r. exact (pull_hold_range (arr_get (ic_input c) (ir_next r)) (ir_bits r) (ir_hold r) RBy ltac:(lia) RH). }
  destruct (nbG_r1_factsJ c r r1 3 HREGS ltac:(rewrite Pin; exact Pin1) ltac:(lia) HR1) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  rewrite (arm_TYPEDO_run flush s c r s c r1 L0 EN ltac:(lia) RH1). unfold typedo_B. cbn [w_s w_c w_r].
  assert (HP1 : PATG X (mkW s c r1)) by (eapply Zg_infl_defs.PATG_regs; [exact HP| assumption..]).
  assert (Rv : 0 <= ir_hold r1 mod 2 ^ 1 < 2) by (apply Z.mod_pos_bound; lia).
  assert (Rt : 0 <= (ir_hold r1 / 2 ^ 1) mod 2 ^ 2 < 4) by (apply Z.mod_pos_bound; lia).
  assert (HISR' : forall v M, 0 <= v < 2 -> ISR (iset_mode (iset_last s v) M)) by (intros v M Hv; destruct Pisr as [_ H2]; split; [ired; lia| exact H2]).
  assert (HISRf : forall v, 0 <= v < 2 -> ISR (iset_mode (fixedtables (iset_last s v)) LEN_)) by (intros v Hv; destruct Pisr as [_ H2]; split; [cbn; lia| exact H2]).
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear RH HCORE HMF HWF HWB Rin Pfl PL HR1 HM EN RBy HREGS Pisr Pgz PHW MFB.

  destruct q1 as [x1 x5 x6 x7 x10 y11 y12 x13 x14 x15 x16 x17 x19 x20 y1 y27 x26 x27 x28 x29 x30 x31 F fc].
  destruct HJ as (m & -> & HMEM & HA). unfold hhome in HH. cbn [h22 h5 h6 h1 h10 h11 h12 h13 h14 h15 h16 h17 h19 h26 h30 h27 h20 h23 h31 h28 h29 h7] in *.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29).
  subst x1 x10 x30 x31 x28 x7 x19 x27 x20 x29 x26 y11 x14 x15.
  remember (ir_hold r1 mod 2 ^ 1) as v eqn:Ev. remember ((ir_hold r1 / 2 ^ 1) mod 2 ^ 2) as t eqn:Et.
  pose proof (IMEMK_regs X s c r1 r m HMEM (eq_sym EI) (eq_sym EO) (eq_sym ER) (eq_sym EP)) as HMEMr. clear HMEM.
  pose proof HMEMr as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEMr.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *. rewrite Fin, Fout, Fput, Fret in FRM. clear Fin Fout Fput Fret.
  ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite L0 in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_TYPEDO_J.

  zs. zs. if_true. zs. zs. zs. rewrite land1_mod, type_bits by lia. rewrite <- Ev, <- Et. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. zs. clear XOS XSEP.
  zs.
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
      zs. zs. if_true. pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs. zs. zs.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; unfold r_drop3; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        rewrite <- EI, <- EO, <- ER, <- EP in FRM. rewrite <- EP in OUT, LOB. ma_close_imem RT AF m c.
      * cbn [wof]. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..|]. apply HISR'; lia.
    +
      assert (T2 : t = 2) by lia.
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (t =? 2) with true by (symmetry; apply Z.eqb_eq; lia).
      zs. zs. zs.
      tail9d388 XO.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        rewrite <- EI, <- EO, <- ER, <- EP in FRM. rewrite <- EP in OUT, LOB. unfold fixedtables. ma_close_imem RT AF m c.
      * cbn [wof]. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold TABLE, FLAGS, HCRC; cbn; lia| reflexivity..|]. apply HISR'; lia.
  - zs. br_cases K2.
    +
      assert (T1 : t = 1) by lia.
      replace (t =? 0) with false by (symmetry; apply Z.eqb_neq; lia). replace (t =? 1) with true by (symmetry; apply Z.eqb_eq; lia).
      lazymatch type of MU with munch ?W ?ma ?mb =>
        assert (MUk : munch ((ix_lo X, ix_spb X) :: W) ma mb)
          by (apply (munch_weaken W); [intros x O; cbn [outside] in O; exact (proj2 O)| exact MU]);
        assert (AMk : forall m', munch ((ix_lo X, ix_spb X) :: W) m m' -> wmono asegs m m' -> ART RT Σ m')
          by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' ((ix_lo X, ix_spb X) :: W) (ix_lo X) HA);
              [rewrite SP0; lia| exact MU'| exact WM'
              | apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| exact (wclient_WfS RT X Σ XO HS)]])
      end.
      clear MU AM. rename MUk into MU. rename AMk into AM.
      pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO.
      (* the callee's frame (spb - 16, spb) as cells for its ra push (StoreFast stores into rw_cells, not into stk);
         STK itself stays whole: every store carries it (stk_write_n), so nothing is released after ret *)
      lazymatch goal with STq : stk asegs ?mq (ix_lo X) (ix_spb X) |- _ =>
        destruct (stk_carve asegs mq (ix_lo X) (ix_spb X) 16 STq ltac:(lia)) as [_ (jcf & CF)] end.
      replace (ix_spb X - Z.of_nat 16) with (ix_spb X + -16) in CF by lia.
      zs. zs. zs. zs. zs.                          (* mv s6,t4; mv a0,a5; jal 0xa5ad0; add sp,-16; sd ra,8(sp) *)
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        pose proof (af_client_consts RT AF Σ mc (AM mc MU WM)) as (CC1 & CC2 & _ & _) end.
      unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in CC1, CC2.
      zs. zs. zs.                                  (* auipc a1; ld a1,848(a1) (GOT 0xbdbf0); ld a2,0(a1) (the shadow base) *)
      clear CC1 CC2.
      zs. zs. zs. zs. zs. if_false.                (* add a1,a0,120; srl; add; lbu: shad(lencode); bnez *)
      zs. zs. zs. zs.                              (* auipc a3; add a1,a0,136; add a3,-1536; sd a3,120(a0): lencode := lenfix *)
      zs. zs. zs. zs. if_false.                    (* srl; add; lb: shad(lenbits); bnez *)
      zs. zs. zs.                                  (* li a3,9; add a1,a0,128; sw a3,136(a0): lenbits := 9 *)
      zs. zs. zs. zs. if_false.                    (* srl; add; lbu: shad(distcode); bnez *)
      zs. zs. zs.                                  (* auipc a1; add a1,964; sd a1,128(a0): distcode := distfix *)
      zs. zs. zs. zs. zs. if_false.                (* add a0,a0,140; srl; add; lb: shad(distbits); bnez *)
      zs. zs.                                      (* li a1,5; sw a1,0(a0): distbits := 5 *)
      zs. zs. zs.                                  (* ld ra,8(sp); add sp,16; ret (to 0x9ff1c) *)
      try clear CF jcf.
      zs. zs. zs. if_true.                         (* ld t5,448(s1); lb a0,0(t5): mode's shadow; beqz *)
      zs. zs. zs. zs. zs.                          (* ld a0,472(s1); add a0,-10 (LEN_); li a1,6; ld ra,408(s1); sw a0,0(ra) *)
      clear XOS XSEP.
      zs. zs. rewrite ?EF. zs. zs. zs. zs.         (* ld a0,416; ld a2,232 (flush); mv t4,s6; ld t3,456; ld t6,464; ld t2,480 *)
      zs.                                          (* bne a2,a1 (a1 = 6) *)
      replace (flush =? Z_TREES) with false by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia).
      ifT.
      zs. zs. zs.                                  (* 0x9dd88: srl s4,3; addw s3,-3; j 0x9c3d0 *)
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        rewrite <- EI, <- EO, <- ER, <- EP in FRM. rewrite <- EP in OUT, LOB. unfold fixedtables. ma_close_imem RT AF m c.
      * cbn [wof]. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold LEN_, FLAGS, HCRC; cbn; lia| reflexivity..|]. apply HISRf; lia.
    +
      assert (T0 : t = 0) by lia.
      replace (t =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      zs. zs. zs.
      tail9d388 XO.
      rewrite (Z.shiftr_div_pow2 (ir_hold r1) 3) by lia.
      apply evt_done. split.
      * cbn [IPOST]. do 4 eexists. eapply ILOOP_intro; unfold r_drop3, fixedtables; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        rewrite <- EI, <- EO, <- ER, <- EP in FRM. rewrite <- EP in OUT, LOB. unfold fixedtables. ma_close_imem RT AF m c.
      * cbn [wof]. eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold STORED, FLAGS, HCRC; cbn; lia| reflexivity..|]. apply HISR'; lia.
Qed.

Lemma typedoA_core : forall flush X w Σ x11 x12 x23 ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOP RT X w Σ PC_TYPEDO x11 x12 x23 (wz (il_NI (ix_L X) + ir_next (w_r w))) ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATG X w -> (is_mode (w_s w) = TYPE \/ is_mode (w_s w) = TYPEDO) ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_TYPEDO ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPEDO ivar_ref flush w))) ms.
Proof.
  intros flush X w Σ x11 x12 x23 ms EF RF HL XO HS HW HP HM.
  destruct (ILOOPk_of_ILOOP RT X w Σ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & E26 & HH).
  exact (typedoA_coreK flush X w Σ q ms EF RF HK HH E26 XO HS HW HP HM).
Qed.

Lemma arm_TYPEDO_okG : forall flush, 0 <= flush <= 4 -> arm_stmtg RT flush TYPEDO PC_TYPEDO (arm_TYPEDO ivar_ref flush).
Proof. intros flush RF X w Σ x11 x12 ms EF HL XO HS HW _ HP HM. exact (typedoA_core flush X w Σ x11 x12 _ ms EF RF HL XO HS HW HP (or_intror HM)). Qed.


Lemma typeA_coreK : forall flush X w Σ q ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOPk RT X w Σ PC_TYPE q ms -> hhome X (w_r w) q -> h26 q = wz (il_NI (ix_L X) + ir_next (w_r w)) ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> PATG X w -> is_mode (w_s w) = TYPE ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_TYPE ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPE ivar_ref flush w))) ms.
Proof.
  intros flush X w Σ q ms EF RF6 HL HH E26 XO HS HW HP HM.
  destruct (Z_le_gt_dec flush 4) as [RF4|R5]; [| exfalso; lia].
  assert (RF : 0 <= flush <= 4) by lia.
  assert (EA : arm_TYPE ivar_ref flush w = arm_TYPEDO ivar_ref flush w).
  { unfold arm_TYPE. cbn [iv_flush_exits ivar_ref andb].
    replace (flush =? Z_BLOCK) with false by (symmetry; apply Z.eqb_neq; unfold Z_BLOCK; lia).
    replace (flush =? Z_TREES) with false by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia). reflexivity. }
  rewrite EA.
  eapply (evt_cut asegs (fun ms1 => exists q1, ILOOPk RT X w Σ PC_TYPEDO q1 ms1 /\ hhome X (w_r w) q1 /\ h26 q1 = wz (il_NI (ix_L X) + ir_next (w_r w)))).
  2:{ intros ms1 (q1 & H1 & HH1 & E1). exact (typedoA_coreK flush X w Σ q1 ms1 EF RF6 H1 HH1 E1 XO HS HW HP (or_introl HM)). }
  destruct q as [z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z19 z20 z22 z23 z26 z27 z28 z29 z30 z31 zF zfc].
  unfold hhome in HH. hred_in HH. hred_in E26. destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29).
  subst z1 z10 z30 z31 z28 z7 z19 z27 z20 z29 z26.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & _). unfold iframe_cells, islots in FRM. cbv zeta in FRM.
  rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in FRM.
  ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_TYPE, PC_TYPEDO. zstep. zstep. zstep.
  if_cases K; zify_cond K; rewrite land_ones64_neg in K by lia; [clear K| exfalso; lia].
  apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]|].
  unfold hhome. hred. repeat split; reflexivity.
Qed.

Lemma typeA_core : forall flush X w Σ x11 x12 x23 ms,
  ix_flush X = flush -> 0 <= flush <= 4 ->
  ILOOP RT X w Σ PC_TYPE x11 x12 x23 (wz (il_NI (ix_L X) + ir_next (w_r w))) ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> PATG X w -> is_mode (w_s w) = TYPE ->
  evt asegs (fun ms' => IPOST RT X Σ (arm_TYPE ivar_ref flush w) ms' /\ PATG X (wof (arm_TYPE ivar_ref flush w))) ms.
Proof.
  intros flush X w Σ x11 x12 x23 ms EF RF6 HL XO HS HW HP HM.
  destruct (ILOOPk_of_ILOOP RT X w Σ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & E26 & HH).
  exact (typeA_coreK flush X w Σ q ms EF RF6 HK HH E26 XO HS HW HP HM).
Qed.

Lemma arm_TYPE_okG : forall flush, 0 <= flush <= 4 -> arm_stmtg RT flush TYPE PC_TYPE (arm_TYPE ivar_ref flush).
Proof. intros flush RF X w Σ x11 x12 ms EF HL XO HS HW _ HP HM. exact (typeA_core flush X w Σ x11 x12 _ ms EF RF HL XO HS HW HP HM). Qed.
End A_TYPE2.
