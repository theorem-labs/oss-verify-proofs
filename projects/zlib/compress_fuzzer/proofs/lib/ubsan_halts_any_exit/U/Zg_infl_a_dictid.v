                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Zg_infl_defs Z_infl_pure Z_infl_pure2 Z_adler32 Zh_kit Zg_infl_a_type Zg_infl_a_dict Z_ukit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeH ZIface AdlerModel InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_DICT DeflateLz RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Zg_infl_a_dictid: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_DICTID_J : Z := 0x1f71c.

Definition DIQ (X : ictx) (r r1 : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X))
  /\ h12 q = wz (il_NI (ix_L X) + ir_next r1) /\ h10 q = wz (ir_have r1) /\ h22 q = wz (ir_hold r1).

Definition PC_DICTID_L : Z := 0x1f4d8.

Definition DIL (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h10 q = wz (ir_have r) /\ h14 q = wz (il_NI (ix_L X) + ir_next r) /\ h16 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h17 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h24 q = wz (ir_have r0) /\ h25 q = wz (il_NI (ix_L X) + ir_next r0) /\ h18 q = wz (ir_bits r0)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h11 q = wz (ix_flush X) /\ h13 q = wz (il_S (ix_L X)).





Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists j0, jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].



Lemma land64_small : forall x, 0 <= x < 2^63 -> Z.land x 18446744073709551615 = x.
Proof.
  intros x H. replace 18446744073709551615 with (Z.ones 64) by reflexivity.
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Lemma land32_small : forall x, 0 <= x < 2^32 -> Z.land x 4294967295 = x.
Proof.
  intros x H. replace 4294967295 with (Z.ones 32) by reflexivity.
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Lemma dictid_loop : forall f X s c r0 r q ms,
  ILOOPh X (mkW s c r) PC_DICTID_L q ms -> DIL X r0 r q -> ir_put r = ir_put r0 ->
  (ir_bits r + 8 * ir_have r = ir_bits r0 + 8 * ir_have r0 /\ ir_next r + ir_have r = ir_next r0 + ir_have r0) -> 0 <= ir_have r0 < 2^31 -> ix_ok X -> REGS c r -> ic_input c = ix_input X ->
  arr_len (ix_input X) < 2^31 -> ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt usegs (NBGq X s c (NEEDBITS_k f 32 (mkW s c r)) PC_DICTID_J (fun r1 q1 => DIQ X r0 r1 q1)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r q ms HL HK HP0 [HBN HNX] HR0 XO HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM).
  destruct HK as (E10 & E14 & E16 & E17 & E22 & E24 & E25 & E18 & E9 & E11 & E13).
  pose proof HMEM as ((j0 & jf & FRM) & _ & _ & IN & _ & MI & _).
  unfold iin in IN. unfold iframe_cells in FRM. cbn [w_r] in FRM.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  destruct q as [k5 k6 k7 k9 k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k20 k21 k22 k23 k24 k25 k26 k28 k29 k30 k31].
  cbn [h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31] in *.
  subst k10 k14 k16 k17 k22 k24 k25 k18 k9 k11 k13.
  unfold PC_DICTID_L. ix_open XO.
  zs. br_cases K.
  -
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9' & RH1).
    zs. zs. zs. br_cases Kb.
    +
      zs.
      pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
      zs. clear RD.
      pose proof (rw_cells_read_at usegs _ _ _ 136 (C8 (wz (ix_flush X))) 8 _ FRM eq_refl eq_refl eq_refl) as RDS2.
      do 9 zs. clear RDS2. rewrite <- Pin. rewrite !pull_shift by lia. zs. br_cases K3.
      *
        rewrite (NB_pull f 32 s c r) by lia.
        eapply IH.
        { eapply ILOOPh_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| symmetry; assumption..]. }
        { unfold DIL; cbn [h10 h14 h16 h17 h22 h24 h25 h18 h9 h11 h13]; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6.
          repeat split; first [reflexivity | (f_equal; lia) | ireg]. }
        all: first [ exact XO | exact HREGS1 | exact Pin | exact Pin1 | (rewrite E3; exact HP0) | (rewrite E1, E2, E6; split; lia) | exact HR0 | (rewrite E6; lia) | (rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia) ].
      *
        rewrite (NB_pull f 32 s c r) by lia. rewrite (NB_done f 32 s c (RefInflateArmLib.pullr c r)) by (rewrite E6; lia).
        zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
        { eapply ILOOPh_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| symmetry; assumption..]. }
        { unfold DIQ; cbn [h9 h10 h11 h12 h13 h22]; rewrite ?E1, ?E2, ?E3, ?E5, ?E6.
          repeat split; first [reflexivity | (f_equal; lia) | ireg]. }
    +
      exfalso. lia.
  -
    rewrite (NB_dry f 32 s c r) by lia.
    do 10 zs.
    assert (HV0 : ir_have r = 0) by lia.
    rewrite <- HP0.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro.
    all: try rewrite HV0.
    all: try ired.
    all: try ireg.
    all: try (f_equal; rewrite ?Z.shiftl_mul_pow2 by lia; rewrite ?(land64_small (ir_have r0)) by lia; rewrite ?land32_small by lia; lia).
    eapply IMEML_of_IMEM; [exact HMEM| reflexivity..].
Qed.

Lemma dictid_nb32 : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_DICTID q ms -> hhome X r q -> ix_ok X -> REGS c r -> PATG X (mkW s c r) ->
  evt usegs (NBGq X s c (NEEDBITS 32 (mkW s c r)) PC_DICTID_J (fun r1 q1 => DIQ X r r1 q1)) ms.
Proof.
  intros X s c r q ms HL HH XO HREGS HP.
  destruct q as [k5 k6 k7 k9 k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k20 k21 k22 k23 k24 k25 k26 k28 k29 k30 k31].
  unfold hhome in HH. cbn [h9 h10 h11 h13 h18 h22 h24 h25] in HH.
  destruct HH as (E9 & E10 & E11 & E13 & E18 & E22 & E24 & E25).
  subst k9 k10 k11 k13 k18 k22 k24 k25.
  destruct HL as (m & -> & HMEM).
  cbn [h14 h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31] in *.
  unfold PC_DICTID.
  rewrite NB_top.
  do 2 zs. br_cases K.
  - br_norm K. destruct HREGS as (_ & _ & _ & _ & _ & _ & [HBb _] & _).
    rewrite (land64_small (ir_bits r)) in K by lia.
    rewrite (NB_done 8 32 s c r) by lia.
    zs. zs.
    apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPh_intro.
      all: first [reflexivity | exact HMEM].
    + unfold DIQ. cbn. repeat split; try assumption.
  - do 4 zs.
    pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _).
    pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
    assert (HR0 : 0 <= ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
    assert (HB31 : ir_bits r < 32) by (rewrite (land64_small (ir_bits r)) in K by lia; lia).
    eapply (dictid_loop 8%nat X s c r r
      (mkSH k5 k6 k7 (wz (il_NO (ix_L X) + ir_put r)) (wz (ir_have r)) (wz (ix_flush X)) k12 (wz (il_S (ix_L X)))
        (wz (il_NI (ix_L X) + ir_next r)) k15 (wz (il_NI (ix_L X) + ir_next r)) (wz (ir_bits r)) (wz (ir_bits r)) k19 k20 k21
        (wz (ir_hold r)) k23 (wz (ir_have r)) (wz (il_NI (ix_L X) + ir_next r)) k26 k28 k29 k30 k31)).
    all: first [ (eapply ILOOPh_intro; [ireg .. | exact HMEM])
               | (unfold DIL; cbn [h10 h14 h16 h17 h22 h24 h25 h18 h9 h11 h13]; repeat split; first [reflexivity | ireg])
               | reflexivity | (split; reflexivity) | exact HR0 | exact XO | exact HREGS | exact Pin | exact Pin1 | exact HB31
               | (cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia) ].
Qed.

Lemma dictid_core : forall X s c r r1 q ms,
  ILOOPh X (mkW s c r1) PC_DICTID_J q ms -> DIQ X r r1 q -> ix_ok X -> REGS c r1 -> PATG X (mkW s c r1) -> ir_put r = ir_put r1 ->
  evt usegs (fun ms' => exists q', ILOOPh X (mkW (iset_mode (iset_check s (ZSWAP32 (ir_hold r1))) DICT) (icset_adler c (ZSWAP32 (ir_hold r1))) (irset_bits (irset_hold r1 0) 0)) PC_DICT q' ms'
                                /\ DQ X (irset_bits (irset_hold r1 0) 0) q') ms.
Proof.
  intros X s c r r1 q ms HL HQ XO HREGS HP HPUT.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r1 < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct q as [k5 k6 k7 k9 k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k20 k21 k22 k23 k24 k25 k26 k28 k29 k30 k31].
  unfold DIQ in HQ. cbn [h9 h10 h11 h12 h13 h22] in HQ.
  destruct HQ as (E9 & E13 & E11 & E12 & E10 & E22).
  subst k9 k13 k11 k12 k10 k22.
  cbn [h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h28 h29 h30 h31] in *.
  destruct HL as (m & -> & HMEM).
  pose proof HMEM as ((j0 & jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM).
  unfold iframe_cells in FRM; unfold iin in IN; unfold iout in OUT; unfold ix_W in MU; cbn [w_s w_c w_r] in *.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  unfold PC_DICTID_J. do 21 zs.
  itr_groups MUf WMf.
  apply evt_done. eexists (mkSH _ _ _ _ _ _ _ (wz (il_S (ix_L X))) _ _ _ _ (wz 0) _ _ _ (wz 0) _ (wz (ir_have r1)) (wz (il_NI (ix_L X) + ir_next r1)) _ _ _ _ _). split.
  - eapply ILOOPh_intro; ired; [ireg .. |].
    close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
    all: try (simpl h22; rewrite ?unsigned_lit by lia; f_equal; exact (zswap_clang (ir_hold r1) RH64)).
  - unfold DQ. unfold irset_bits, irset_hold. cbn [h9 h13 h18 h22 h24 h25 ir_have ir_next ir_put ir_hold ir_bits].
    repeat split; first [reflexivity | (rewrite HPUT; reflexivity)].
Qed.

Lemma arm_DICTID_ok : forall flush, 0 <= flush <= 4 -> arm_stmtg flush DICTID PC_DICTID (arm_DICTID ivar_ref flush).
Proof.
  intros flush RF X [s c r] x12 ms EF HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (HISR : ISR s) by (split; assumption).
  assert (HPUT0 : ir_put r = 0) by (apply (NOPUTb_false _ _ (PATG_noput _ _ _ _ HP)); left; exact HM).
  rewrite HM in HMF, HWF. unfold MF, WF in HMF, HWF. cbn in HMF, HWF. destruct HMF as [HWB0 HCK].
  apply ILOOPh_of_ILOOP in HL. destruct HL as (q & HLq & E26 & E12 & HH).
  eapply (evt_cut usegs (NBGq X s c (NEEDBITS 32 (mkW s c r)) PC_DICTID_J (fun r1 q1 => DIQ X r r1 q1))).
  { eapply dictid_nb32. 1: exact HLq. 1: exact HH. 1: exact XO. 1: exact HREGS. 1: exact HP. }
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_DICTID_dry flush s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulled; [exact HP| exact HPL]. }
  rewrite (arm_DICTID_run flush s c r r1 EN).
  destruct (NEEDBITS_spec c 32 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  eapply evt_cut; [exact (dictid_core X s c r r1 q1 ms1 HJ HQ1 XO HREGS1 HP1 ltac:(first [exact EPUT | exact (eq_sym EPUT)]))|].
  intros ms2 (q2 & H2 & DQ2).
  apply (dict_core11 flush X _ q2 ms2 EF RF H2 DQ2 XO).
  -
    unfold WINV. cbn [w_s w_c w_r]. split; [exact HCORE|]. split.
    { destruct HREGS1 as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & Rli & Rlo). unfold REGS, HB. ired. change (2 ^ 0) with 1.
      split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|]. split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
    ired. unfold MF, WF. cbn.
    split; [split; [exact HWB0| lia]|]. split; [rewrite EOUT; exact HWF| intros E; rewrite EPUT; exact HPUT0].
  -
    eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold DICT, FLAGS, HCRC; cbn; lia| ..].
    all: first [ reflexivity | (cbn; reflexivity) | (ired; reflexivity) | (ired; rewrite EPUT, HPUT0; reflexivity)
               | (cbn; exact HISR)
               | (intros _; destruct POB as [_ HB0]; unfold bk_ok in *; unfold iset_mode, iset_check in *; cbn [is_back is_mode] in *; rewrite HM in HB0; unfold bkmax in *; cbn in *; lia)
               | (ired; destruct HREGS1 as (_ & _ & _ & Rp & Rl & Rpl & _); lia) | (cbn; lia) ].
  -
    reflexivity.
Qed.
