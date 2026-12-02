                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Z_ukit Z_infl_pure Z_infl_pure2 Zh_kit Z_infl_c_pure Z_infl_a_match.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_infl_a_distext: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_DISTEXT_E : Z := 0x21240.
Definition PC_DISTEXT_J : Z := 0x212bc.

Definition DXE (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X))
  /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r) /\ h25 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h14 q = wz (is_extra s) /\ h12 q = wz (ir_have r).

Definition DXQ (X : ictx) (s : inflate_state) (r : iregs) (r1 : iregs) (q : iscrh) : Prop :=
  h14 q = wz (is_extra s) /\ h13 q = wz (il_NI (ix_L X) + ir_next r1) /\ h11 q = wz (ir_bits r1) /\ h24 q = wz (ir_have r1)
  /\ h22 q = wz (ir_hold r1) /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2).






Lemma distext_zero : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_DISTEXT_E q ms -> DXE X s r q -> PATI X (mkW s c r) -> is_extra s = 0 -> ix_ok X ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt usegs (fun ms1 => exists x26 x12, ILOOP X (mkW (iset_mode s MATCH) c r) PC_MATCH x26 x12 ms1) ms.
Proof.
  intros X s c r q ms HL DX HP E0 XO HPL.
  unfold PATI in HP. cbn [w_s w_c w_r] in HP.
  destruct HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  destruct DX as (D9 & D10 & D11 & D13 & D18 & D22 & D25 & D14 & D12).
  iarm_openh HL.
  ix_open XO. pose proof (xo_is _ XO) as XIS. pose proof (xo_os _ XO) as XOS. unfold apart in XIS, XOS. unfold PC_DISTEXT_E.
  pose proof (xo_ni _ XO) as XNI. pose proof (xo_no _ XO) as XNO. pose proof (xo_stack _ XO) as XST.
  assert (ZNI : zsep (il_As (ix_L X)) 168 (il_NI (ix_L X)) (ix_nin X)) by (unfold zsep; lia).
  assert (ZNO : zsep (il_As (ix_L X)) 168 (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)))) by (unfold zsep; lia).
  assert (ZNIs : zsep (bv_unsigned (ix_sp X) + -256) 256 (il_NI (ix_L X)) (ix_nin X)) by (unfold zsep; lia).
  assert (ZNOs : zsep (bv_unsigned (ix_sp X) + -256) 256 (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)))) by (unfold zsep; lia).
  assert (DIS_IN : il_As (ix_L X) + 8 + 4 <= il_NI (ix_L X) \/ il_NI (ix_L X) + ix_nin X <= il_As (ix_L X) + 8) by lia.
  assert (DIS_OUT : il_As (ix_L X) + 8 + 4 <= il_NO (ix_L X) \/ il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)) <= il_As (ix_L X) + 8) by lia.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  assert (HBs : 0 <= il_As (ix_L X) /\ il_As (ix_L X) + 168 <= 2^64) by lia.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) HPL) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AV : bv_unsigned (wz (il_As (ix_L X))) = il_As (ix_L X)) by (apply unsigned_lit; lia).
  zs. rewrite D14, E0. br_true.
  zs. zs. zs. zs.
  itr_groups MUf WMf.
  assert (WIN_OK : is_window_blk s <> None -> disjoint_from [(ix_lo X, bv_unsigned (ix_sp X)); (il_As (ix_L X), il_As (ix_L X) + 168); (il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))] (il_Aw (ix_L X)) ZI_WIN).
  { intros NE. cbn [disjoint_from]. unfold ilay_ok in LAY. pose proof (proj2 LAY NE) as LW.
    pose proof (xo_win _ XO (Pwin NE)) as W1. pose proof (xo_sw _ XO (Pwin NE)) as W2. pose proof (xo_ow _ XO (Pwin NE)) as W3.
    unfold blk_ok, apart in *.
    repeat split; try exact I; lia. }
  apply evt_done. eexists _, _. eapply ILOOP_intro; ired.
  all: first [ireg | assumption | (f_equal; lia) | idtac].
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].
Qed.

Lemma bv_swrap32_land64 : forall b, bv_swrap 32 (Z.land b 18446744073709551615) = bv_swrap 32 b.
Proof.
  intros b. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (4294967296 / 2) with 2147483648. change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma distext_fin : forall X s c r r1 q ms,
  ILOOPh X (mkW s c r) PC_DISTEXT_J q ms -> DXQ X s r r1 q ->
  ix_ok X -> PATI X (mkW s c r) ->
  ir_in r1 = ir_in r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_put r1 = ir_put r -> ir_left r1 = ir_left r ->
  1 <= is_extra s <= 15 -> 1 <= is_offset s < 2^16 -> is_extra s <= ir_bits r1 <= 63 -> 0 <= ir_hold r1 < 2^64 ->
  0 <= ir_have r1 < 2^32 -> 0 <= ir_next r1 -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt usegs (fun ms' => exists x26 x12, ILOOP X (mkW (iset_mode (dx_s s (ir_hold r1)) MATCH) c (dx_r r1 (is_extra s))) PC_MATCH x26 x12 ms') ms.
Proof.
  intros X s c r r1 q ms HL DQ XO HP EI EO ER EP EL REX ROFF RB1 RH1 RHV1 RN1 HPL.
  unfold DXQ in DQ. destruct DQ as (E14 & E13 & E11 & E24 & E22 & E9 & E10).
  rewrite <- EP in E9.
  apply (ILOOPh_regs X s c r r1) in HL; [|assumption..].
  iarm_openh HL. ix_open XO. unfold PC_DISTEXT_J.
  pose proof (xo_is _ XO) as XIS. pose proof (xo_os _ XO) as XOS. unfold apart in XIS, XOS.
  assert (ZS112 : zsep (il_As (ix_L X) + 112) 4 (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)))) by (unfold zsep; lia).
  assert (ZS8 : zsep (il_As (ix_L X) + 8) 4 (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)))) by (unfold zsep; lia).
  assert (ZS7164 : zsep (il_As (ix_L X) + 7164) 4 (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)))) by (unfold zsep; lia).
  assert (ZOA : zsep (il_As (ix_L X)) 7176 (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)))) by (unfold zsep; lia).
  assert (ZOT : zsep (il_As (ix_L X) + 7160) 16 (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)))) by (unfold zsep; lia).
  assert (ZIA : zsep (il_As (ix_L X)) 7176 (il_NI (ix_L X)) (ix_nin X)) by (unfold zsep; lia).
  assert (HBs : 0 <= il_As (ix_L X) /\ il_As (ix_L X) + 168 <= 2^64) by lia.
  assert (AV : bv_unsigned (wz (il_As (ix_L X))) = il_As (ix_L X)) by (apply unsigned_lit; lia).
  assert (HBt : 0 <= il_As (ix_L X) + 7160 /\ il_As (ix_L X) + 7160 + 16 <= 2^64) by lia.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK). cbn [w_s w_c w_r] in *.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(rewrite EP; exact HPL)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_isT GT. open_izs ZS.
  pose proof (munch_refl [(il_S (ix_L X), il_S (ix_L X) + 112); (ix_lo X, bv_unsigned (ix_sp X)); (il_As (ix_L X), il_As (ix_L X) + 168); (il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X))); (il_As (ix_L X) + 7160, il_As (ix_L X) + 7176)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  pose proof (bv_swrap32_range (is_back s)) as RBK. pose proof (sx32_wz_u (is_back s)) as EBK. set (bk := bv_swrap 32 (is_back s)) in *.
  pose proof (land_ones_rng (ir_hold r1) (is_extra s) ltac:(lia)) as RV. set (v := Z.land (ir_hold r1) (Z.ones (is_extra s))) in *.
  assert (RV' : 0 <= v < 32768) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RV)|]; change 32768 with (2^15); apply Z.pow_le_mono_r; lia).
  clear RV.
  assert (EV : BITSv (ir_hold r1) (is_extra s) = v) by (unfold v; apply BITSv_land; lia).
  zs. rewrite E14. zstep.
  replace (bv_ltu (wz 31) (wz (is_extra s))) with false by (symmetry; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_nlt; lia).
  cbv iota.
  do 9 zs.
  do 9 zs.
  itr_groups MUf WMf.
  apply evt_done. eexists _, _. eapply ILOOP_intro; unfold dx_s, dx_r; ired.
  all: try (rewrite E11; rewrite unsigned_lit by lia).
  all: try (rewrite E22; rewrite unsigned_lit by lia).
  all: try (rewrite (land63_small (is_extra s)) by lia).
  all: first [ireg | assumption | (f_equal; lia) | idtac].
  apply IMEM_intro; inorm.
  1: { exists j0, jf; exact FRM. }
  1: { exact STK. }
  1: { eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS. }
  1: { constructor; inorm.
    1: { unfold isA, isA_cells; inorm; rewrite EV, (wrap32_id (is_offset s + v)) by lia; close_cells GA. all: (rewrite E22, unsigned_lit by lia; rewrite clang_mask32 by lia; reflexivity). }
    1: { unfold isT, isT_cells; exists padT; inorm; close_cells GT; unfold bk; rewrite ?bv_swrap32_land64; apply le4_back_add. }
    1: { exact Gl. } 1: { exact Gw. } 1: { exact Gc. } 1: { exact Gwin. } 1: { exact ARRS. } 1: { exact LAY. } }
  1: { exact IN. } 1: { unfold iout; exact OUT. } 1: { eassumption. } 1: { exact MU. } 1: { exact WM. }
Qed.




Lemma distext_nb : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_DISTEXT_E q ms -> DXE X s r q ->
  ix_ok X -> REGS c r -> PATI X (mkW s c r) -> 1 <= is_extra s <= 15 ->
  evt usegs (NBJq X s c r (is_extra s) PC_DISTEXT_J (fun r1 q1 => DXQ X s r r1 q1)) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL DX XO HREGS HP REX.
  unfold DXE in DX. hred_in DX.
  destruct DX as (D9 & D10 & D11 & D13 & D18 & D22 & D25 & D14 & D12).
  subst x9 x10 x11 x13 x18 x22 x25 x14 x12.
  iarm_openh_keep HL HMEM.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  pose proof (Rin (ir_next r)) as RBy.
  assert (HAV : ir_have r <= 1) by (rewrite Pin in Rnh; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  apply (id : _ -> hide _) in RH. clear Rin.
  assert (LB : Z.land (ir_bits r) 4294967295 = ir_bits r).
  { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. cbn. unfold HB in RB. lia. }
  assert (LB8 : Z.land (ir_bits r + 8) 4294967295 = ir_bits r + 8).
  { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. cbn. unfold HB in RB. lia. }
  assert (LE : Z.land (is_extra s) 4294967295 = is_extra s).
  { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. cbn. lia. }
  ix_open XO. unfold PC_DISTEXT_E.
  zs. br_false. zs. br_cases K.
  - do 3 zs. apply evt_done. left. eexists r, _. split; [|split; [|split]].
    + apply nb_enough. lia.
    + left. split; [reflexivity| lia].
    + eapply ILOOPh_intro; ired; [ireg .. |]. exact HMEM.
    + unfold DXQ; hred; repeat split; ireg.
  - do 8 zs. zs. br_cases K2.
    + assert (H0 : ir_have r = 0) by lia.
      repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 137160) _ _ _ _) => fail | _ => zstep end).
      rewrite H0. change (0 ≪ 3) with 0. change (Z.land 0 4294967295) with 0. rewrite !Z.add_0_r.
      apply evt_done. right. exists r. split; [|split].
      * apply nb_dry; lia.
      * left. reflexivity.
      * eapply ILEAVE_intro; ired; [ireg .. |]. eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
    + assert (H1 : ir_have r = 1) by lia.
      assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
      do 2 zs. zstep. br_false. zs. zstep. br_false.
      pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
      zs. clear RD. do 7 zs. rewrite <- Pin. rewrite !pull_shift by lia.
      zstep. br_cases K3.
      * zstep. br_true.
        repeat (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 137160) _ _ _ _) => fail | _ => zstep end).
        rewrite H1. change (1 ≪ 3) with 8. change (Z.land 1 4294967295) with 1.
        apply evt_done. right. exists (pullr c r). split; [|split].
        -- apply nb_pull_dry; lia.
        -- right. reflexivity.
        -- unfold hide in RH. eapply ILEAVE_intro; pullr_rw c r; rewrite ?LB; ired; [first [ireg | (f_equal; ring)] .. |]. eapply IMEML_of_IMEM; [exact HMEM| first [reflexivity | (rewrite ?pullr_in, ?pullr_out, ?pullr_put, ?pullr_left; reflexivity)] ..].
      * zs. apply evt_done. left. eexists (pullr c r), _. split; [|split; [|split]].
        -- apply nb_pull_ok; lia.
        -- right. split; [reflexivity| lia].
        -- eapply ILOOPh_intro; ired; [ireg .. |]. exact HMEM.
        -- unfold hide in RH. unfold DXQ; hred; pullr_rw c r. rewrite ?LB. repeat split; first [ireg | (f_equal; ring)].
Qed.

Local Ltac bkgoal HM := let B := fresh "B" in intros B; unfold bk_ok in *;
  assert (EB1 : bkmax DISTEXT = 1035) by (vm_compute; reflexivity);
  assert (EB2 : bkmax MATCH = 1050) by (vm_compute; reflexivity);
  unfold dx_s; cbn [is_back is_mode iset_mode iset_back iset_offset] in *; rewrite ?HM in B;
  (try rewrite swrap32_id by lia); lia.

Lemma distext_core : forall X w q ms,
  ILOOPh X w PC_DISTEXT_E q ms -> DXE X (w_s w) (w_r w) q ->
  ix_ok X -> WINV w -> PATI X w -> is_mode (w_s w) = DISTEXT ->
  evt usegs (fun ms' => IPOST X (arm_DISTEXT ivar_ref w) ms' /\ PATI X (wof (arm_DISTEXT ivar_ref w))) ms.
Proof.
  intros X [s c r] q ms HL DX XO HW HP HM. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & Hlen1 & REX & ROFF).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (HPL : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X))).
  { destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _). lia. }
  destruct (Z.eq_dec (is_extra s) 0) as [E0|NE0].
  - rewrite (arm_DISTEXT_off s c r E0).
    assert (HN : distext_next (mkW s c r) = Some (mkW (iset_mode s MATCH) c r)).
    { unfold distext_next. cbn [w_s w_c w_r]. rewrite E0. reflexivity. }
    destruct (distext_next_WINV _ _ HW HM HN) as [HW2 HM2].
    assert (HP2 : PATI X (mkW (iset_mode s MATCH) c r)).
    { eapply PATI_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold MATCH, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bkgoal HM]. }
    eapply (evt_cut usegs (fun ms1 => exists x26 x12, ILOOP X (mkW (iset_mode s MATCH) c r) PC_MATCH x26 x12 ms1)).
    2:{ intros ms1 (x8' & x12' & H1). exact (match_core X _ x8' x12' ms1 H1 XO HW2 HP2 HM2). }
    exact (distext_zero X s c r q ms HL DX HP E0 XO HPL).
  - rewrite (arm_DISTEXT_on s c r NE0).
    eapply evt_cut; [exact (distext_nb X s c r q ms HL DX XO HREGS HP ltac:(lia))|].
    intros ms1 [(r1 & q1 & EN & HR1 & HJ & HQ)|(r1 & EN & HR1 & HLV)].
    2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
        destruct HR1 as [->| ->]; [exact HP| eapply PATI_regs; [exact HP| reflexivity..]]. }
    rewrite EN.
    assert (HN : distext_next (mkW s c r) = Some (mkW (iset_mode (dx_s s (ir_hold r1)) MATCH) c (dx_r r1 (is_extra s)))).
    { unfold distext_next. cbn [w_s w_c w_r]. replace (is_extra s =? 0) with false by (symmetry; apply Z.eqb_neq; exact NE0). rewrite EN. reflexivity. }
    destruct (distext_next_WINV _ _ HW HM HN) as [HW2 HM2].
    destruct (nb_r1_facts c r r1 (is_extra s) HREGS ltac:(rewrite Pin; exact Pin1) ltac:(lia) HR1) as (EI & EO & ER & EP & EL & RB1 & RH1 & RHV1 & RN1).
    assert (HP2 : PATI X (mkW (iset_mode (dx_s s (ir_hold r1)) MATCH) c (dx_r r1 (is_extra s)))).
    { eapply PATI_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold MATCH, FLAGS, HCRC; cbn; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity| exact Pisr| bkgoal HM]. }
    eapply evt_cut.
    { destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _).
      exact (distext_fin X s c r r1 q1 ms1 HJ HQ XO HP EI EO ER EP EL ltac:(lia) ROFF RB1 RH1 RHV1 RN1 HPL). }
    intros ms2 (x8' & x12' & H2). exact (match_core X _ x8' x12' ms2 H2 XO HW2 HP2 HM2).
Qed.
