                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Adler Require ShortUbsan.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Zg_infl_defs Z_infl_pure Z_infl_pure2 Z_infl_pure3 Zh_kit Z_ukit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface AdlerModel InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_HDR RefInflateA_HEAD DeflateLz RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Zg_infl_a_head: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition PC_HEAD_J : Z := 0x200dc.

Definition HDQ (X : ictx) (r r1 : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h14 q = wz 5
  /\ h19 q = wz (il_NI (ix_L X) + ir_next r1) /\ h26 q = wz (ir_have r1) /\ h12 q = wz (ir_bits r1) /\ h22 q = wz (ir_hold r1).

Definition PC_HEAD_L : Z := 0x1f398.

Definition HDL (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h26 q = wz (ir_have r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h16 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h12 q = wz (ir_bits r) /\ h15 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r) /\ h14 q = wz 5
  /\ h24 q = wz (ir_have r0) /\ h25 q = wz (il_NI (ix_L X) + ir_next r0) /\ h18 q = wz (ir_bits r0)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).






Definition PC_HEAD_NB : Z := 0x1f37c.

Definition HDE (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h24 q = wz (ir_have r) /\ h25 q = wz (il_NI (ix_L X) + ir_next r) /\ h18 q = wz (ir_bits r)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h22 q = wz (ir_hold r) /\ h14 q = wz 5.


Local Ltac close_mem j0 jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ first [exists j0, jf; exact FRM | fail 0 "C1"] | first [first [exact STK | eassumption] | fail 0 "C2"]
  | first [eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS | fail 0 "C3"]
  | first [constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY] | fail 0 "C4"]
  | first [unfold iin; exact IN | fail 0 "C5"] | first [exact OUT | fail 0 "C6"] | first [eassumption | fail 0 "C7"] | first [exact MU | fail 0 "C8"] | first [exact WM | fail 0 "C9"] ].





Lemma head_loop : forall f X s c r0 r q ms,
  ILOOPh X (mkW s c r) PC_HEAD_L q ms -> HDL X r0 r q -> 0 <= ir_bits r0 -> ir_have r0 < 2^31 -> pulled r0 r -> ir_put r = ir_put r0 -> ix_ok X -> REGS c r -> ic_input c = ix_input X ->
  arr_len (ix_input X) < 2^31 -> ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt usegs (NBGq X s c (NEEDBITS_k f 16 (mkW s c r)) PC_HEAD_J (fun r1 q1 => HDQ X r0 r1 q1)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r q ms HL HD HB0 HAV0 HPUL HPUT XO HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM).
  destruct HD as (E26 & E11 & E16 & E12 & E15 & E22 & E14 & E24 & E25 & E18 & E9 & E10).
  pose proof HMEM as ((jf & FRM) & _ & _ & IN & _ & MI & _).
  unfold iin in IN.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_HEAD_L. ix_open XO.
  zs. br_cases K.
  -
    assert (HV0 : ir_have r <> 0) by (intro Hz; apply K; rewrite E26, Hz; reflexivity).
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
    pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wz (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    destruct (pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & P1 & P2 & P5 & P6 & P3 & P4 & P7 & P8 & P9 & RH1).
    do 4 zs. rewrite E11 in *. br_cases K2.
    +
      rewrite E16 in *. zs. zs. clear RD. do 6 zs. zs. zs. br_cases K3.
      *
        rewrite (NB_pull f 16 s c r) by lia.
        rewrite E15, unsigned_lit in K3 by lia.
        eapply IH.
        { eapply ILOOPh_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| exact P7 | exact P8 | exact P9 | exact P3 | exact P4]. }
        { unfold HDL. rewrite ?E26, ?E12, ?E15, ?E22, ?E14, ?E24, ?E25, ?E18, ?E9, ?E10.
          cbn [RefInflateArmLib.pullr ir_have ir_next ir_bits ir_hold ir_put]. pose proof (REGS_byte _ _ (ir_next r) HREGS) as BY. rewrite <- Pin.
          assert (RH64 : 0 <= ir_hold r < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RH)|]; apply Z.pow_le_mono_r; lia).
          repeat rewrite unsigned_lit by lia. repeat rewrite pull_shift by lia. hred. repeat split; try ireg; try (unfold shl64; rewrite Z.shiftl_mul_pow2 by lia; apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?Z.mod_mod by lia; Z.div_mod_to_equations; lia); try (f_equal; rewrite bv_swrap32_id by lia; rewrite wrap32_id by lia; lia). }
        { exact HB0. }
        { exact HAV0. }
        { exact (pulled_trans r0 r (RefInflateArmLib.pullr c r) HB0 HPUL HPL1). }
        { rewrite P3. exact HPUT. }
        { exact XO. }
        { exact HREGS1. }
        { exact Pin. }
        { exact Pin1. }
        { rewrite P6. lia. }
        { rewrite P6. rewrite Nat2Z.inj_succ in Hf. lia. }
      *
        rewrite E15, unsigned_lit in K3 by lia.
        rewrite (NB_pull f 16 s c r) by lia. rewrite (NB_done f 16 s c (RefInflateArmLib.pullr c r)) by (rewrite P6; lia).
        zs. apply evt_done. left. eexists (RefInflateArmLib.pullr c r), _. split; [reflexivity|]. split.
        -- eapply ILOOPh_intro; ired; [ireg .. |]. eapply IMEM_regs; [exact HMEM| exact P7 | exact P8 | exact P9 | exact P3 | exact P4].
        -- unfold HDQ. hred. cbn [RefInflateArmLib.pullr ir_have ir_next ir_bits ir_hold ir_put]. rewrite <- Pin.
           pose proof (REGS_byte _ _ (ir_next r) HREGS) as BY. rewrite ?E9, ?E10, ?E14, ?E26, ?E12, ?E22, ?E15 in *.
           assert (RH64' : 0 <= ir_hold r < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RH)|]; apply Z.pow_le_mono_r; lia).
           repeat rewrite unsigned_lit by lia. repeat rewrite pull_shift by lia. repeat split; try ireg; try (unfold shl64; rewrite Z.shiftl_mul_pow2 by lia; apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?Z.mod_mod by lia; Z.div_mod_to_equations; lia); try (f_equal; rewrite bv_swrap32_id by lia; rewrite wrap32_id by lia; lia).
    + exfalso. assert (XN1 : 0 < il_NI (ix_L X)) by (destruct XNi as [A _]; exact A). lia.
  -
    assert (HZ : ir_have r = 0) by (rewrite E26 in K; rewrite unsigned_lit in K by lia; lia).
    rewrite (NB_dry f 16 s c r) by lia.
    unfold iframe_cells in FRM. cbn [w_r] in FRM.
    destruct FRM as (j1 & FRM).
    pose proof (rw_cells_read_at usegs _ _ _ 64 (C8 (wz (ir_ret r))) 8 _ FRM eq_refl eq_refl eq_refl) as RDS.
    pose proof (rw_cells_read_at usegs _ _ _ 136 (C8 (wz (ix_flush X))) 8 _ FRM eq_refl eq_refl eq_refl) as RDS2.
    do 8 zs. zs. zs. zs. zs.
    destruct HPUL as (k & Hk0 & Hkn & Hkh & _ & Hkb & _).
        destruct XNi as (XN1 & XN2 & XN3). destruct XSt as (XS1 & XS2 & XS3 & XS4 & XS5).
        assert (BN : 0 <= il_NI (ix_L X) + ir_next r0 < 2^64) by lia.
        assert (BH : 0 <= ir_have r0 < 2^64) by lia.
    apply evt_done. right. exists r. split; [reflexivity|].
    eapply ILEAVE_intro.
        all: try reflexivity.
        all: try (cbn [w_r]; rewrite E9, HPUT; reflexivity).
        all: try (cbn [w_r]; exact E22).
        all: try (cbn [w_r]; f_equal; lia).
        all: try (cbn [w_r]; rewrite E24, E18, unsigned_lit by lia; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
        cbn [w_r]; rewrite E24, E18; rewrite !unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia.
        cbn [w_r]; rewrite E25, E24; rewrite (unsigned_lit _ BN), (unsigned_lit _ BH); change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; f_equal; lia.
        exact (IMEML_of_IMEM X s c r r m HMEM eq_refl eq_refl eq_refl eq_refl).
        all: try (exact (IMEML_of_IMEM X s c r r m HMEM eq_refl eq_refl eq_refl eq_refl)).
Qed.

Lemma head_nb16 : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HEAD_NB q ms -> HDE X r q -> ix_ok X -> REGS c r -> ic_input c = ix_input X ->
  arr_len (ix_input X) < 2^31 ->
  evt usegs (NBGq X s c (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (fun r1 q1 => HDQ X r r1 q1)) ms.
Proof.
  intros X s c r q ms HL HD XO HREGS Pin Pin1.
  destruct HL as (m & -> & HMEM).
  destruct HD as (E24 & E25 & E18 & E9 & E10 & E22 & E14).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_HEAD_NB. ix_open XO. rewrite NB_top.
  do 2 zs. br_cases K.
  -
    rewrite E18, unsigned_lit in K by lia. rewrite (NB_done 8 16 s c r) by lia.
    do 3 zs. apply evt_done. left. eexists r, _. split; [reflexivity|]. split.
    + eapply ILOOPh_intro; ired; [ireg .. |]. exact HMEM.
    + unfold HDQ. hred. repeat split; [exact E9 | exact E10 | exact E14 | exact E25 | exact E24 | exact E18 | exact E22].
  -
    zs. zs. zs. zs. zs.
    rewrite E18, unsigned_lit in K by lia.
    eapply head_loop.
    all: try (eapply ILOOPh_intro; ired; [ireg .. |]; exact HMEM).
    all: try (unfold HDL; hred; rewrite ?E24, ?E25, ?E18, ?E9, ?E10, ?E22, ?E14; repeat split; reflexivity).
    all: try (exact (proj1 RB)).
    all: try (rewrite Pin in Rnh; lia).
    all: try (exact (pulled_refl r Rh (conj RB RH))).
    all: try reflexivity.
    all: try exact XO.
    all: try exact HREGS.
    all: try exact Pin.
    all: try exact Pin1.
    all: try lia.
Qed.



Local Ltac itr_io MUf WMf IN OUT :=
  lazymatch type of MUf with munch ?W ?ma ?mb =>
    try unfold iin in IN; try unfold iout in OUT;
    let IN' := fresh "IN" in let OUT' := fresh "OUT" in
    pose proof (u8ro_transport usegs W ma mb _ _ IN MUf ltac:(cbn [disjoint_from]; first [slia | match goal with |- ?G => fail 1 "GOALA" G end])) as IN';
    pose proof (u8arr_transport usegs W ma mb _ _ OUT MUf WMf ltac:(cbn [disjoint_from]; first [slia | match goal with |- ?G => fail 1 "GOALB" G end])) as OUT';
    clear IN OUT; rename IN' into IN; rename OUT' into OUT
  end.

Local Ltac bkt HM := intros BKH; unfold bk_ok in *; cbn [is_back is_mode iset_mode] in *; rewrite ?HM in BKH; unfold bkmax in *; cbn in BKH |- *; first [lia | match goal with |- ?G => fail 0 "BKG" G BKH end].

Lemma head_core : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_HEAD_J q ms -> HDQ X r r q -> ix_ok X -> REGS c r -> PATG X (mkW s c r) ->
  is_mode s = HEAD -> 16 <= ir_bits r -> ir_put r = 0 ->
  evt usegs (fun ms' => IPOST X (hd_zres s c r) ms' /\ PATG X (wof (hd_zres s c r))) ms.
Proof.
  intros X s c r q ms HL HD XO HREGS HP HM HB16 HPUT0.
  destruct HD as (E9 & E10 & E14 & E19 & E26 & E12 & E22).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB).
  cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RH)|]; apply Z.pow_le_mono_r; lia).
  assert (HISR : ISR s) by (split; assumption).
  unfold hd_zres. cbv zeta. rewrite Pw. change (Z.land 5 1 =? 0) with false. cbn [orb].
  rewrite (hd_x_spec (ir_hold r) RH64).
  destruct HL as (m & -> & HMEM).
  pose proof HMEM as ((jf & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM).
  unfold iframe_cells in FRM. cbn [w_r] in FRM. destruct FRM as (j1 & FRM).
  open_IST ST. open_isA GA. open_izs ZS. ifineS m.
  cbn [w_s w_c w_r] in *.
  unfold iin in IN. unfold iout in OUT.
  ix_open XO.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (rw_cells_read_at usegs _ _ _ 136 (C8 (wz (ix_flush X))) 8 _ FRM eq_refl eq_refl eq_refl) as RDS2.
  unfold PC_HEAD_J.
  do 2 zs. rewrite E14 in *.
  replace (bv_eqb (wz (Z.land (bv_unsigned (wz 5)) 2)) (wz 0)) with true by (rewrite (unsigned_lit 5) by lia; reflexivity).
  zs. zs.
  ired. replace (bv_eqb (wz (is_head s)) (wz 0)) with true by (rewrite Phd; reflexivity).
  zs. zs. zs. zs.
  replace (bv_eqb (wz 1) (wz 0)) with false by reflexivity.
  do 12 zs.
  br_cases K; rewrite E22 in K; rewrite unsigned_lit in K by lia; rewrite hd_x_clang in K by lia; try (change 18446744073709551615 with (Z.ones 64) in K); try (rewrite Z.land_ones in K by lia).
  2:{
      assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = true) by (apply Z.eqb_eq; apply (proj1 (mod31_clang _ (hd_x_range _ RH64))); lia).
      rewrite E31. cbn [negb]. clear K E31.
      assert (EB4 : forall h, 0 <= h -> BITSv h 4 = Z.land h 15) by (intros h Hh; rewrite BITSv_mod by lia; change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
      rewrite (EB4 _ (proj1 RH64)). unfold Z_DEFLATED.
      do 4 zs. br_cases K; rewrite E22, unsigned_lit in K by lia.
      -
        replace (Z.land (ir_hold r) 15 =? 8) with false by (symmetry; apply Z.eqb_neq; exact K). cbn [negb].
        unfold ix_W in MU.
        pose proof (rw_cells_read_at usegs _ _ _ 80 (C8 (wz 16209)) 8 _ FRM eq_refl eq_refl eq_refl) as RDS3.
        do 4 zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
        itr_groups MUf WMf.
        apply evt_done. split.
        + cbn [IPOST]. eexists _, _. unfold PC_DISPATCH.
          eapply ILOOP_intro; ired. all: try ireg. all: try assumption. all: try (rewrite E9, E10, E14, E19, E26, E12, E22; reflexivity). all: try (rewrite E9, E10, E14, E19, E26, E12, E22, HPUT0; ireg).
          all: close_mem jf j1 FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
        + cbn [wof]. eapply PATG_step_bad; try exact HP; try exact HM; try reflexivity; try exact HISR. bkt HM.
      - 
        replace (Z.land (ir_hold r) 15 =? 8) with true by (symmetry; apply Z.eqb_eq; exact K). cbn [negb].
        do 2 zs.
        rewrite Pwb. do 2 zs.
        rewrite ?E22. try rewrite (unsigned_lit (ir_hold r)) by lia.
        assert (RL4 : 0 <= Z.land (Z.shiftr (ir_hold r) 4) 15 <= 15) by (split; [apply Z.land_nonneg; right; lia | pose proof (Z.land_ones (Z.shiftr (ir_hold r) 4) 4 ltac:(lia)) as Q; change (Z.ones 4) with 15 in Q; rewrite Q; pose proof (Z.mod_pos_bound (Z.shiftr (ir_hold r) 4) (2^4) ltac:(lia)) as Q2; change (2^4) with 16 in Q2; lia]).
        assert (RS4 : 0 <= Z.shiftr (ir_hold r) 4) by (apply Z.shiftr_nonneg; lia).
        change (ir_hold (drop4 r)) with (Z.shiftr (ir_hold r) 4). rewrite (EB4 _ RS4).
        set (l4 := Z.land (Z.shiftr (ir_hold r) 4) 15) in *.
        br_cases K2.
        + replace (15 <? l4 + 8) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
          unfold ix_W in MU.
          pose proof (rw_cells_read_at usegs _ _ _ 80 (C8 (wz 16209)) 8 _ FRM eq_refl eq_refl eq_refl) as RDS3.
          do 14 zs.
          itr_groups MUf WMf.
          apply evt_done. split.
          * cbn [IPOST]. cbn [IPOST]. eexists _, _. unfold PC_DISPATCH, drop4.
            eapply ILOOP_intro; ired. all: try ireg. all: try assumption. all: try (rewrite E9, E10, E14, E19, E26, E12, E22; reflexivity). all: try (rewrite E9, E10, E14, E19, E26, E12, E22, HPUT0; ireg).
            all: try (rewrite ?E9, ?E10, ?E14, ?E19, ?E26, ?E12, ?E22; repeat rewrite (unsigned_lit (ir_bits r)) by lia; repeat rewrite (unsigned_lit (ir_hold r)) by lia; ireg).
            all: close_mem jf j1 FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
          * cbn [wof]. unfold drop4. eapply PATG_step_bad; try exact HP; try exact HM; try reflexivity; try exact HISR. bkt HM.
        + replace (15 <? l4 + 8) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
          zs. rewrite ?Pwb. do 2 zs. br_false. zs. br_true. zs. br_true. unfold ix_W in MU. do 8 zs.
          assert (ESP : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
          lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
            eapply evt_cut; [eapply ShortUbsan.adler32_null_spec with (adler := 0) (len := 0); [lia| lia| lia| eassumption | (rewrite ESP; eassumption) | (rewrite ESP; unfold ShortUbsan.ADLER32_FRAME in *; lia)] | post_call segs mm] end.
          do 5 zs. br_cases K3.
          * replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with true by (symmetry; apply Z.eqb_eq; apply (fdict_clang _ RH64); assumption). cbn [negb].
            do 11 zs.
            itr_groups MUf WMf. try rewrite dmax_clang in GA by lia.
            apply evt_done. split.
            -- cbn [IPOST]. eexists _, _. unfold PC_DISPATCH, hd_ok_s, r00, iadler32_init.
               eapply ILOOP_intro; ired. all: try ireg. all: try assumption. all: try (rewrite E9, E10, E14, E19, E26, E12, E22; reflexivity). all: try (rewrite E9, E10, E14, E19, E26, E12, E22, HPUT0; ireg).
               all: apply IMEM_intro; inorm.
               1: (exists jf, j1; exact FRM). 1: (first [exact STK | eassumption | match goal with H: stk _ _ _ _ |- _ => rewrite ESP in H; exact H end | match goal with H: stk _ _ _ _ |- ?G => idtac "STKH" H G; fail end]).
               1: (eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS).
               1: (constructor; inorm). 1: (unfold isA, isA_cells; inorm; eapply rw_cells_sim; [exact GA| cells_sim_tac]).
               1: exact GT. 1: exact Gl. 1: exact Gw. 1: exact Gc. 1: exact Gwin. 1: exact ARRS. 1: exact LAY.
               1: (unfold iin; exact IN). 1: (first [exact OUT | unfold iout; exact OUT]). 1: eassumption. 1: exact MU. 1: exact WM.
            -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; try exact HP; try reflexivity; try exact HISR.
               all: try (unfold TYPE, DICTID, FLAGS, HCRC; cbn; lia). all: try (ired; rewrite ?HPUT0; reflexivity). all: try (bkt HM).
               all: match goal with |- ?G => fail 0 "PS" G end.
          * replace (Z.land (Z.shiftr (ir_hold r) 4) 512 =? 0) with false by (symmetry; apply Z.eqb_neq; intros E0; apply (fdict_clang _ RH64) in E0; lia). cbn [negb].
            do 12 zs.
            itr_groups MUf WMf. try rewrite dmax_clang in GA by lia.
            apply evt_done. split.
            -- cbn [IPOST]. eexists _, _. unfold PC_DISPATCH, hd_ok_s, r00, iadler32_init.
               eapply ILOOP_intro; ired. all: try ireg. all: try assumption. all: try (rewrite E9, E10, E14, E19, E26, E12, E22; reflexivity). all: try (rewrite E9, E10, E14, E19, E26, E12, E22, HPUT0; ireg).
               all: apply IMEM_intro; inorm.
               1: (exists jf, j1; exact FRM). 1: (first [exact STK | eassumption | match goal with H: stk _ _ _ _ |- _ => rewrite ESP in H; exact H end | match goal with H: stk _ _ _ _ |- ?G => idtac "STKH" H G; fail end]).
               1: (eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS).
               1: (constructor; inorm). 1: (unfold isA, isA_cells; inorm; eapply rw_cells_sim; [exact GA| cells_sim_tac]).
               1: exact GT. 1: exact Gl. 1: exact Gw. 1: exact Gc. 1: exact Gwin. 1: exact ARRS. 1: exact LAY.
               1: (unfold iin; exact IN). 1: (first [exact OUT | unfold iout; exact OUT]). 1: eassumption. 1: exact MU. 1: exact WM.
            -- cbn [wof]. unfold hd_ok_s, r00. eapply PATG_step; try exact HP; try reflexivity; try exact HISR.
               all: try (unfold TYPE, DICTID, FLAGS, HCRC; cbn; lia). all: try (ired; rewrite ?HPUT0; reflexivity). all: try (bkt HM).
               all: match goal with |- ?G => fail 0 "PS2" G end.
  }
  assert (E31 : (hd_x (ir_hold r) mod 31 =? 0) = false) by (apply Z.eqb_neq; intros E0; apply (proj2 (mod31_clang _ (hd_x_range _ RH64))) in E0; lia).
  rewrite E31. cbn [negb].
  unfold ix_W in MU.
  do 8 zs.
  itr_groups MUf WMf.
  apply evt_done. split.
  + cbn [IPOST]. eexists _, _. unfold PC_DISPATCH.
    eapply ILOOP_intro; ired. all: try ireg. all: try assumption. all: try (rewrite E9, E10, E14, E19, E26, E12, E22; reflexivity). all: try (rewrite E9, E10, E14, E19, E26, E12, E22, HPUT0; ireg).
    all: close_mem jf j1 FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM.
  + cbn [wof]. eapply PATG_step_bad; try exact HP; try exact HM; try reflexivity; try exact HISR. bkt HM.
Qed.





Lemma arm_HEAD_ok : forall flush, arm_stmtg flush HEAD PC_HEAD (arm_HEAD ivar_ref).
Proof.
  intros flush X [s c r] x12 ms _ HL XO HW _ HP HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & POB). cbn [w_s w_c w_r] in *.
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF. destruct HWF as [HOUT HPUT0].
  rewrite (arm_HEAD_eq s c r ltac:(rewrite Pwb; discriminate)). rewrite Pw. change (5 =? 0) with false. cbv iota.
  eapply (evt_cut usegs (NBGq X s c (NEEDBITS 16 (mkW s c r)) PC_HEAD_J (fun r1 q1 => HDQ X r r1 q1))).
  { destruct (ILOOPh_of_ILOOP _ _ _ _ _ _ HL) as (q & HLh & E26 & E12 & (H9 & H10 & H11 & H13 & H18 & H22 & H24 & H25)).
    destruct q as [q5 q6 q7 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q28 q29 q30 q31].
    cbn [w_r] in *. hred_in H9. hred_in H10. hred_in H11. hred_in H13. hred_in H18. hred_in H22. hred_in H24. hred_in H25.
    subst q9 q10 q11 q13 q18 q22 q24 q25.
    destruct HLh as (m & -> & HMEM).
    pose proof HMEM as (_ & _ & [_ ST] & _). open_IST ST. open_isA GA. cbn [w_s] in GA.
    unfold PC_HEAD. zs. rewrite ?Pw. zs. br_false.
    eapply head_nb16.
    - eapply ILOOPh_intro; ired; [ireg .. | exact HMEM].
    - unfold HDE. hred. repeat split; try reflexivity; try (rewrite ?Pw; ireg); match goal with |- ?G => fail 0 "HDE" G end.
    - exact XO.
    - exact HREGS.
    - exact Pin.
    - exact Pin1. }
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulled; [exact HP| exact HPL]. }
  rewrite EN. unfold hd_res. rewrite Pw. change (negb (Z.land 5 2 =? 0)) with false. cbn [andb].
  destruct (NEEDBITS_spec c 16 s r HREGS ltac:(lia)) as [(r' & EN' & HREGS1 & HPL & HB16 & _)|(r' & EN' & _)]; [|rewrite EN in EN'; discriminate EN'].
  rewrite EN in EN'. injection EN' as <-.
  pose proof HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  eapply (head_core X s c r1 q1 ms1 HJ); [ | exact XO | exact HREGS1 | exact HP1 | exact HM | exact HB16 | rewrite EPUT; exact HPUT0 ].
  destruct HQ as (Q9 & Q10 & Q14 & Q19 & Q26 & Q12 & Q22). unfold HDQ. rewrite EPUT. repeat split; assumption.
Qed.
