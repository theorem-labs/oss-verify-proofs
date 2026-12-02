(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_ukit Z_infl_pure Z_infl_pure2 Zh_kit Z_infl_c_pure Z_infl_c_tab Z_infl_a_match Z_infl_a_distext Z_infl_a_dist1 Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK RefInflateSafeOK2 InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_infl_a_dist: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition dt_bad (s : inflate_state) (c : icall) (here : Z) (rt : iregs) (Bm : Z) : iw :=
  mkW (iset_mode (iset_back s Bm) BAD) (icset_msg c MSG_invalid_distance_code) (ddrop rt (code_bits here)).
Definition dt_ok (s : inflate_state) (c : icall) (here : Z) (rt : iregs) (Bm : Z) : iw :=
  mkW (iset_mode (iset_extra (iset_offset (iset_back s Bm) (code_val here)) (Z.land (code_op here) 15)) DISTEXT) c (ddrop rt (code_bits here)).



Lemma cpok_ofs_ok : forall ty codes p root, cpok ty codes p root -> cp_ofs_ok p.
Proof.
  intros ty codes p root H. destruct p; cbn [cp_ofs_ok cpok] in *.
  - destruct H as [H _]. exact H.
  - exact I.
  - exact I.
Qed.



Lemma bkadd2 : forall b k, -1 <= b <= 2000 -> 0 <= k <= 255 -> bv_swrap 32 (Z.land b 18446744073709551615 + k) = b + k.
Proof.
  intros b k Hb Hk. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (bv_swrap32_eqm _ (b + k)); [apply bv_swrap32_id; change (2^31) with 2147483648; lia|].
  rewrite (Z.mod_eq b (2^64)) by lia. change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  replace (b - 18446744073709551616 * (b / 18446744073709551616) + k - (b + k)) with ((- (4294967296 * (b / 18446744073709551616))) * 4294967296) by lia.
  apply Z.mod_mul. lia.
Qed.
Lemma dsw : forall z, - 2^31 <= z < 2^31 -> swrap32 z = z.
Proof. exact swrap32_id. Qed.
Lemma cw8_rng : forall e, 0 <= code_w e ≫ 8 < 2^64.
Proof. intro e. pose proof (code_w_range e). rewrite Z.shiftr_div_pow2 by lia. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia. Qed.
Lemma cw8_192 : forall e, code_bits e < 64 -> Z.land (Z.land (code_w e ≫ 8) 18446744073709551615) 192 = 0.
Proof. intros e H. rewrite land_ones64 by apply cw8_rng. apply code_w_g192. exact H. Qed.
Lemma cw8_63 : forall e, code_bits e < 64 -> Z.land (Z.land (code_w e ≫ 8) 18446744073709551615) 63 = code_bits e.
Proof. intros e H. rewrite land_ones64 by apply cw8_rng. apply code_w_g63. exact H. Qed.

Lemma op15 : forall e, Z.land (Z.land (code_op e) 18446744073709551615) 15 = Z.land (code_op e) 15.
Proof. intro e. pose proof (code_op_range e). rewrite land_ones64 by (change (2^64) with 18446744073709551616; lia). reflexivity. Qed.
Ltac shw := lazymatch goal with |- ?G => fail 0 G end.

Lemma dist_tail_walk : forall X s sP c r0 rt here q ms,
  ILOOPh X (mkW s c r0) PC_DIST_T q ms -> dist_QT X here rt r0 q -> ix_ok X -> PATI X (mkW sP c r0) -> (is_window_blk s <> None -> ix_hasw X = true) ->
  ir_in rt = ir_in r0 -> ir_out rt = ir_out r0 -> ir_ret rt = ir_ret r0 -> ir_put rt = ir_put r0 -> ir_left rt = ir_left r0 ->
  -1 <= is_back s <= 600 ->
  code_bits here <= ir_bits rt <= 63 -> 0 <= ir_hold rt < 2^64 -> 0 <= ir_have rt < 2^32 -> 0 <= ir_next rt ->
  0 <= ir_put r0 <= Z.of_nat (length (ix_rest0 X)) ->
  evt usegs (fun ms' =>
     if negb (Z.land (code_op here) 64 =? 0) then exists x26 x12, ILOOP X (dt_bad s c here rt (is_back s + code_bits here)) PC_DISPATCH x26 x12 ms'
     else exists q', ILOOPh X (dt_ok s c here rt (is_back s + code_bits here)) PC_DISTEXT_E q' ms'
                     /\ DXE X (w_s (dt_ok s c here rt (is_back s + code_bits here))) (w_r (dt_ok s c here rt (is_back s + code_bits here))) q') ms.
Proof.
  intros X s sP c r0 rt here q ms HL HQ XO HP HWB EI EO ER EP EL RBK' RB RH RHV RNX RPUT.
  destruct q as [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31].
  unfold dist_QT in HQ. hred_in HQ.
  destruct HQ as (E30 & E29 & E20 & E21 & E14 & E22 & E12 & E25 & E9 & E10).
  subst x30 x29 x20 x21 x14 x22 x12 x25 x9 x10.
  apply (ILOOPh_regs X s c r0 rt) in HL; [|assumption..].
  iarm_openh HL.
  pose proof (code_bits_range here) as RLB. pose proof (code_op_range here) as ROP.
  pose proof (code_w_range here) as RW. pose proof (cw8_rng here) as RW8.
  pose proof (land64_cases (code_op here) ROP) as R64. pose proof (land15_range (code_op here)) as R15.
  pose proof (cw8_192 here ltac:(lia)) as G192. pose proof (cw8_63 here ltac:(lia)) as G63.
  pose proof (code_w_g192 here ltac:(lia)) as G192'. pose proof (code_w_g63 here ltac:(lia)) as G63'.
  open_IST ST. open_isA GA. open_isT GT. open_izs ZS. ix_open XO.
  pose proof (munch_refl [(il_S (ix_L X), il_S (ix_L X) + 112); (ix_lo X, bv_unsigned (ix_sp X)); (il_As (ix_L X), il_As (ix_L X) + 168); (il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X))); (il_As (ix_L X) + 7160, il_As (ix_L X) + 7176)] m) as MUf.
  pose proof (wmono_refl usegs m) as WMf.
  pose proof (xo_is _ XO) as XIS. pose proof (xo_os _ XO) as XOS. unfold apart in XIS, XOS.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK). cbn [w_s w_c w_r] in *.
  assert (ZOT : zsep (il_As (ix_L X) + 7160) 16 (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)))) by (unfold zsep; lia).
  assert (ZOA : zsep (il_As (ix_L X)) 7176 (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)))) by (unfold zsep; lia).
  assert (ZIA : zsep (il_As (ix_L X)) 7176 (il_NI (ix_L X)) (ix_nin X)) by (unfold zsep; lia).
  assert (ZIT : zsep (il_As (ix_L X) + 7160) 16 (il_NI (ix_L X)) (ix_nin X)) by (unfold zsep; lia).
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put rt) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AV : bv_unsigned (wz (il_As (ix_L X))) = il_As (ix_L X)) by (apply unsigned_lit; lia).
  pose proof (bv_swrap32_range (is_back s)) as RBK. pose proof (sx32_wz_u (is_back s)) as EBK.
  unfold PC_DIST_T.
  do 2 zs. rewrite ?G192, ?G192'. br_false.
  do 6 zs. rewrite ?bkadd2 by lia. br_false.
  do 6 zs. rewrite ?G63, ?G63'. br_cases K.
  - replace (Z.land (code_op here) 64 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    do 6 zs.
    itr_groups MUf WMf.
    apply evt_done. do 2 eexists. eapply ILOOP_intro; unfold dt_bad, ddrop; ired.
    all: first [ireg | (f_equal; rewrite ?land_ones64, ?bv_swrap32_id, ?wrap32_id by lia; lia) | idtac].
    apply IMEM_intro; inorm.
    1: { exists j0, jf; exact FRM. }
    1: { exact STK. }
    1: { eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS. }
    1: { constructor; inorm.
      1: { unfold isA, isA_cells; inorm; close_cells GA. }
      1: { unfold isT, isT_cells; exists padT; inorm; close_cells GT. }
      1: { exact Gl. } 1: { exact Gw. } 1: { exact Gc. } 1: { exact Gwin. } 1: { exact ARRS. } 1: { exact LAY. } }
    1: { exact IN. } 1: { unfold iout; exact OUT. } 1: { eassumption. } 1: { exact MU. } 1: { exact WM. }
  - replace (Z.land (code_op here) 64 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
    do 6 zs.
    itr_groups MUf WMf.
    apply evt_done. eexists. split.
    + eapply ILOOPh_intro; unfold dt_ok, ddrop; ired.
      all: first [ireg | idtac].
      apply IMEM_intro; inorm.
      1: { exists j0, jf; exact FRM. }
      1: { exact STK. }
      1: { eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS. }
      1: { constructor; inorm.
        1: { unfold isA, isA_cells; inorm; close_cells GA; rewrite ?code_w_v16, ?code_w_val, ?op15; try reflexivity; shw. }
        1: { unfold isT, isT_cells; exists padT; inorm; close_cells GT; rewrite ?code_w_v16, ?code_w_val, ?op15; try reflexivity; shw. }
        1: { exact Gl. } 1: { exact Gw. } 1: { exact Gc. } 1: { exact Gwin. } 1: { exact ARRS. } 1: { exact LAY. } }
      1: { exact IN. } 1: { unfold iout; exact OUT. } 1: { eassumption. } 1: { exact MU. } 1: { exact WM. }
    + unfold DXE, dt_ok, ddrop. cbn [w_s w_r h9 h10 h11 h12 h13 h14 h18 h22 h25 ir_bits ir_hold ir_have ir_next ir_put irset_bits irset_hold is_extra iset_mode iset_extra iset_offset iset_back].
      repeat split; first [ireg | (f_equal; rewrite ?land_ones64, ?bv_swrap32_id, ?wrap32_id by lia; lia) | idtac].
      all: rewrite ?code_w_v16, ?code_w_val, ?op15; try reflexivity; shw.
Qed.

Lemma dist_fin : forall X s c r rt here sb q ms,
  ILOOPh X (mkW sb c r) PC_DIST_T q ms -> dist_QT X here rt r q -> ix_ok X -> WINV (mkW s c r) -> PATI X (mkW s c r) -> is_mode s = DIST ->
  ir_in rt = ir_in r -> ir_out rt = ir_out r -> ir_ret rt = ir_ret r -> ir_put rt = ir_put r -> ir_left rt = ir_left r ->
  (forall B, iset_back sb B = iset_back s B) -> is_window_blk sb = is_window_blk s -> -1 <= is_back sb <= 600 ->
  code_bits here <= ir_bits rt <= 63 -> 0 <= ir_hold rt < 2^64 -> 0 <= ir_have rt < 2^32 -> 0 <= ir_next rt ->
  dist_next (mkW s c r) = dist_tailnext s c here rt sb ->
  evt usegs (fun ms' => IPOST X (dist_tail c here rt sb) ms' /\ PATI X (wof (dist_tail c here rt sb))) ms.
Proof.
  intros X s c r rt here sb q ms HL HQ XO HW HP HM EI EO ER EP EL ESB EWB RBK RB RH RHV RNX HN.
  pose proof HW as (_ & HREGS & _). cbn [w_s w_c w_r] in HREGS. destruct HREGS as (_ & _ & _ & Rp & Rl & Rpl & _).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & PBK). cbn [w_s w_c w_r] in *.
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  pose proof (code_bits_range here) as RLB.
  assert (ESW : swrap32 (is_back sb + code_bits here) = is_back sb + code_bits here) by (apply dsw; lia).
  assert (EB1 : bkmax BAD = 1050) by (vm_compute; reflexivity).
  assert (EB2 : bkmax DISTEXT = 1035) by (vm_compute; reflexivity).
  eapply evt_cut; [exact (dist_tail_walk X sb s c r rt here q ms HL HQ XO HP ltac:(rewrite EWB; exact Pwin) EI EO ER EP EL RBK RB RH RHV RNX ltac:(lia))|].
  intros ms1 H1. unfold dist_tail. unfold dist_tailnext, dt_s in HN. cbv zeta. unfold addback. rewrite ESW, ESB. rewrite ESW in HN.
  unfold dt_bad, dt_ok in H1. rewrite ESB in H1.
  destruct (negb (Z.land (code_op here) 64 =? 0)).
  - destruct H1 as (x26' & x12' & H1). apply evt_done. split; [cbn [IPOST]; exists x26', x12'; exact H1|]. cbn [wof].
    eapply PATI_step; [exact HP|..];
      first [ reflexivity | exact Pf0 | exact Pisr | (unfold BAD, FLAGS, HCRC; cbn; lia)
            | (intros _; unfold bk_ok; cbn [is_back is_mode iset_mode iset_back iset_offset iset_extra]; rewrite ?EB1, ?EB2; lia)
            | assumption | congruence ].
  - destruct H1 as (q' & H1 & HD).
    destruct (dist_next_WINV _ _ HW HM HN) as [HW3 HM3].
    refine (distext_core X _ q' ms1 H1 HD XO HW3 _ HM3).
    eapply PATI_step; [exact HP|..];
      first [ reflexivity | exact Pf0 | exact Pisr | (unfold DISTEXT, FLAGS, HCRC; cbn; lia)
            | (intros _; unfold bk_ok; cbn [is_back is_mode iset_mode iset_back iset_offset iset_extra]; rewrite ?EB1, ?EB2; lia)
            | assumption | congruence ].
Qed.

Lemma dist_core : forall X w q ms,
  ILOOPh X w PC_DIST q ms -> DE X (w_r w) q -> ix_ok X -> WINV w -> PATI X w -> is_mode (w_s w) = DIST ->
  evt usegs (fun ms' => IPOST X (arm_DIST ivar_ref w) ms' /\ PATI X (wof (arm_DIST ivar_ref w))) ms.
Proof.
  intros X [s c r] q ms HL HDE XO HW HP HM. cbn [w_s w_r] in HM, HDE.
  pose proof (WINV_dist_okb _ HW HM) as OKB. unfold dist_okb in OKB. cbn [w_s w_c w_r] in OKB.
  pose proof HW as (HCORE & HREGS & HMF & _). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & [_ TD] & _).
  pose proof (cpok_ofs_ok _ _ _ _ TD) as CPO.
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & Pout & _ & _ & _ & PBK). cbn [w_s w_c w_r] in *.
  unfold bk_ok in PBK. rewrite HM in PBK. assert (EB0 : bkmax DIST = 525) by (vm_compute; reflexivity). rewrite EB0 in PBK.
  pose proof HREGS as (_ & _ & _ & Rp & Rl & Rpl & _).
  assert (HIN1 : arr_len (ic_input c) <= 1) by (rewrite Pin; exact Pin1).
  pose proof (DREGS_of_REGS c r HREGS HIN1) as DR.
  assert (Rin : forall i, 0 <= arr_get (ic_input c) i < 256) by (destruct HREGS as (_&_&_&_&_&_&_&H&_); exact H).
  destruct (decode_okb_lvl1 _ _ _ _ _ _ OKB) as [RN D1].
  pose proof (dlvl_of_dchk c s _ _ _ r D1 ltac:(destruct DR as (_&H&_); exact H) ltac:(destruct DR as (_&_&_&H&_); lia)) as DL1.
  rewrite arm_DIST_eq. change (DECODE1 (is_distcode s) (is_distbits s)) with (DECODE_k 8 (is_distcode s) (dec_idx1 (is_distbits s)) code_bits).
  eapply evt_cut; [exact (dist_lvl1 X s c r q ms HL HDE XO HREGS HP RN CPO DL1)|].
  intros ms1 [(r1 & q1 & ED1 & EC1 & KB1 & RI1 & HR1 & HJ1 & HQ1)|(r1 & ED1 & HR1 & HLV)].
  2:{ rewrite ED1. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (dec_r1_facts c r r1 DR Rin HR1) as (_ & _ & EO1 & _ & EP1 & EL1). eapply PATI_regs; [exact HP| assumption..]. }
  rewrite ED1.
  destruct (dec_r1_facts c r r1 DR Rin HR1) as (DR1 & EI1 & EO1 & ER1 & EP1 & EL1).
  assert (HN0 : dist_next (mkW s c r) =
                if dist_two (code_op (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))) then
                  match DECODE_k 8 (is_distcode s) (dec_idx2 (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))))
                                 (dec_need2 (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))) (mkW s c r1) with
                  | ARun here (mkW _ _ r2) => dist_tailnext s c here (ddrop r2 (code_bits (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))))
                                                (addback s (code_bits (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))))
                  | _ => None
                  end
                else dist_tailnext s c (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))) r1 s).
  { unfold dist_next. cbn [w_s w_c w_r]. change (DECODE1 (is_distcode s) (is_distbits s)) with (DECODE_k 8 (is_distcode s) (dec_idx1 (is_distbits s)) code_bits).
    rewrite ED1. reflexivity. }
  set (last := code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))) in *.
  pose proof (code_bits_range last) as RLB.
  pose proof (DREGS_hold64 c r1 DR1) as RH1. destruct DR1 as (RNX1 & RHV1 & RNH1 & RB1 & RHB1).
  change (Z.land (code_op last) 240 =? 0) with (dist_two (code_op last)).
  change (DECODE2 (is_distcode s) last) with (DECODE_k 8 (is_distcode s) (dec_idx2 last) (dec_need2 last)).
  destruct (dist_two (code_op last)) eqn:TWO.
  -
    destruct (decode_okb_lvl2 _ _ _ _ _ _ r1 OKB EC1 KB1 TWO) as [K31 D2]. fold last in K31, D2.
    pose proof (dlvl_of_dchk c s _ _ _ r1 D2 RHV1 ltac:(lia)) as DL2.
    eapply evt_cut; [exact (dist_lvl2 X s c r r1 q1 ms1 HJ1 HQ1 XO HP EI1 EO1 EP1 EL1 ER1 RHV1 RNX1 RNH1 RB1 RHB1 Rin RI1 CPO last eq_refl TWO KB1 K31 DL2)|].
    intros ms2 [(r2 & q2 & ED2 & EC2 & KB2 & RI2 & HR2 & HJ2 & HQ2)|(r2 & ED2 & HR2 & HLV)].
    2:{ rewrite ED2. apply evt_done. split; [exact HLV|]. cbn [wof].
        destruct (dec_r1_facts c r1 r2 (conj RNX1 (conj RHV1 (conj RNH1 (conj RB1 RHB1)))) Rin HR2) as (_ & _ & EO2 & _ & EP2 & EL2).
        eapply PATI_regs; [exact HP| congruence..]. }
    rewrite ED2. rewrite ED2 in HN0.
    destruct (dec_r1_facts c r1 r2 (conj RNX1 (conj RHV1 (conj RNH1 (conj RB1 RHB1)))) Rin HR2) as (DR2 & EI2 & EO2 & ER2 & EP2 & EL2).
    pose proof (DREGS_hold64 c r2 DR2) as RH2. destruct DR2 as (RNX2 & RHV2 & RNH2 & RB2 & RHB2).
    set (e2 := code_at s (is_distcode s) (dec_idx2 last (ir_hold r2))) in *. pose proof (code_bits_range e2) as RHB.
    pose proof (code_op_range last) as ROPL.
    assert (KB2' : code_bits last + code_bits e2 <= ir_bits r2) by (unfold dec_need2 in KB2; rewrite wrap32_id in KB2 by lia; exact KB2).
    eapply evt_cut; [exact (dist_j2 X s c r r1 r2 last q2 ms2 HJ2 HQ2 XO HP RI2 CPO ltac:(lia) RH2 ltac:(lia) K31 PBK ltac:(lia) EP1)|].
    intros ms3 (q3 & HJ3 & HQ3). fold e2 in HQ3.
    destruct (ddrop_facts' r2 (code_bits last) ltac:(lia) ltac:(lia) RH2) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    assert (EBK : is_back (addback s (code_bits last)) = is_back s + code_bits last) by (unfold addback; cbn [is_back iset_back]; apply dsw; lia).
    refine (dist_fin X s c r (ddrop r2 (code_bits last)) e2 (addback s (code_bits last)) q3 ms3 HJ3 HQ3 XO HW HP HM _ _ _ _ _ (fun B => eq_refl) eq_refl _ _ F7 _ _ HN0);
      try congruence; try lia.
  -
    eapply evt_cut; [exact (dist_direct X s c r r1 q1 ms1 HJ1 HQ1 XO TWO)|].
    intros ms3 (q3 & HJ3 & HQ3). fold last in HQ3.
    refine (dist_fin X s c r r1 last s q3 ms3 HJ3 HQ3 XO HW HP HM EI1 EO1 ER1 EP1 EL1 (fun B => eq_refl) eq_refl _ _ RH1 _ _ HN0); lia.
Qed.
