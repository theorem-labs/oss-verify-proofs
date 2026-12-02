                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Z_ukit Z_infl_pure Z_infl_pure2 Zh_kit Z_infl_c_pure Z_infl_c_tab Z_infl_a_match Z_infl_a_distext.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK RefInflateSafeOK2 InffastMem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_infl_a_dist1: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition DECJ (X : ictx) (s : inflate_state) (c : icall) (r0 r : iregs) (p : codeptr) (index need : Z -> Z) (pcj : Z)
    (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, DECODE_k 8 p index need (mkW s c r) = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ dchk 8 c index need (ctab_size p) (code_at s p) r = Some r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ (r1 = r \/ (r1 = pullr c r /\ ir_have r = 1 /\ ir_bits r <= 31))
                  /\ ILOOPh X (mkW s c r0) pcj q ms' /\ Q r1 q)
    \/ (exists r1, DECODE_k 8 p index need (mkW s c r) = ALeave (mkW s c r1) /\ (r1 = r \/ (r1 = pullr c r /\ ir_have r = 1 /\ ir_bits r <= 31)) /\ ILEAVE X (mkW s c r1) ms').

Definition PC_DIST_L1 : Z := 0x2103c.
Definition PC_DIST_J1 : Z := 0x210bc.

Definition dist_Q1 (X : ictx) (s : inflate_state) (r : iregs) (r1 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)) in
  h30 q = wz (code_w e) /\ h28 q = wz (code_bits e) /\ h7 q = wz (code_w e ≫ 8)
  /\ h15 q = wz (ir_bits r1) /\ h14 q = wz (ir_bits r1) /\ h22 q = wz (ir_hold r1)
  /\ h12 q = wz (ir_have r1) /\ h16 q = wz (ir_have r1) /\ h17 q = wz (8 * ir_have r1)
  /\ h5 q = wz (il_NI (ix_L X) + ir_next r1) /\ h6 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h11 q = wz (cp_addr (ix_L X) (is_distcode s)) /\ h13 q = wz 1
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2).

Definition DE (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h9 q = wz (il_NO (ix_L X) + ir_put r) /\ h10 q = wz (-2) /\ h18 q = wz (ir_bits r) /\ h22 q = wz (ir_hold r)
  /\ h24 q = wz (ir_have r) /\ h25 q = wz (il_NI (ix_L X) + ir_next r).
Lemma DE_of_hhome : forall X r q, hhome X r q -> DE X r q.
Proof.
  intros X r q H. unfold hhome in H. unfold DE.
  destruct H as (A9 & A10 & _ & _ & A18 & A22 & A24 & A25).
  exact (conj A9 (conj A10 (conj A18 (conj A22 (conj A24 A25))))).
Qed.

Lemma cp_wrap_ok : forall L p i, cp_ofs_ok p -> 0 <= i < ctab_size p -> 0 <= il_As L -> il_As L + 7176 <= 2^64 ->
  0 < cp_addr L p /\ cp_addr L p + 4 * i + 4 <= 2^64.
Proof.
  intros L p i CP Hi HA HB. destruct p as [ofs| |]; cbn [cp_addr ctab_size cp_ofs_ok] in *.
  - unfold cp_ofs_ok in CP. split; lia.
  - unfold Z_LENFIX. split; lia.
  - unfold Z_DISTFIX. split; lia.
Qed.

Ltac dbg := lazymatch goal with |- evt _ _ ?ms => fail 0 ms end.
Ltac dbgp := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => fail 0 pc end.
Lemma land32_id : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x H. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma dist_lvl1 : forall X s c r q ms,
  ILOOPh X (mkW s c r) PC_DIST q ms -> DE X r q -> ix_ok X -> REGS c r -> PATI X (mkW s c r) ->
  0 <= is_distbits s <= 15 -> cp_ofs_ok (is_distcode s) ->
  dlvl c s (is_distcode s) (dec_idx1 (is_distbits s)) code_bits r ->
  evt usegs (DECJ X s c r r (is_distcode s) (dec_idx1 (is_distbits s)) code_bits PC_DIST_J1 (dist_Q1 X s r)) ms.
Proof.
  intros X s c r [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL DEq XO HREGS HP RN CPO DL.
  unfold DE in DEq. hred_in DEq.
  destruct DEq as (D9 & D10 & D18 & D22 & D24 & D25).
  subst x9 x10 x18 x22 x24 x25.
  iarm_openh_keep HL HMEM.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  pose proof (Rin (ir_next r)) as RBy.
  assert (HAV : ir_have r <= 1) by (rewrite Pin in Rnh; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  apply (id : _ -> hide _) in RH. clear Rin.
  open_IST ST. open_isA GA.
  unfold PC_DIST. ix_open XO.
  set (p := is_distcode s) in *. set (n := is_distbits s) in *.
  pose proof (dec_idx1_land n (ir_hold r) ltac:(lia) RN) as EI0. pose proof (dec_idx1_range n (ir_hold r) ltac:(lia) RN) as RI0'.
  pose proof (dl_i0 _ _ _ _ _ _ DL) as RI0. pose proof (dl_n0 _ _ _ _ _ _ DL) as RN0. pose proof (ones_range15 n RN) as RMK.
  do 2 zs. zs.
  replace (bv_ltu (wz 31) (wz n)) with false by (symmetry; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_nlt; lia).
  cbv iota.
  do 4 zs. rewrite clang_mask32 by lia. zs. rewrite EI0.
  set (i0 := dec_idx1 n (ir_hold r)) in *. set (e0 := code_at s p i0) in *.
  pose proof (code_bits_range e0) as RB0.
  do 2 zs.
  pose proof (code_val_range e0) as RVAL0. pose proof (code_lo_range e0) as RLO0.
  assert (HBA : 0 <= il_As (ix_L X) /\ il_As (ix_L X) + 7176 <= 2^64) by lia.
  pose proof (cp_wrap_ok (ix_L X) p i0 CPO ltac:(lia) (proj1 HBA) (proj2 HBA)) as CW.
  assert (WRAP0 : bv_ltu (wz (i0 ≪ 2 + cp_addr (ix_L X) p)) (wz (cp_addr (ix_L X) p)) = false).
  { rewrite Z.shiftl_mul_pow2 by lia. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_nlt. lia. }
  zs. rewrite WRAP0. cbv iota.
  do 4 zs. br_cases K.
  1: { exfalso.
    assert (F1 : (0 <? cp_addr (ix_L X) p) = true) by (apply Z.ltb_lt; lia).
    assert (F2 : (Z.land (i0 ≪ 2 + cp_addr (ix_L X) p) 18446744073709551615 <? 1) = false).
    { rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. apply Z.ltb_nlt. lia. }
    rewrite F1, F2 in K. vm_compute in K. discriminate K. }
  clear K.
  do 11 zs.
  pose proof (code_rd_val m (ix_L X) s p i0 (wa (cp_addr (ix_L X) p + i0 ≪ 2 + 2)) MI Gc CPO ltac:(lia) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia)) as RDV.
  fold e0 in RDV. zs. cbv beta. try (rewrite !(zx16_small _) by lia). clear RDV.
  pose proof (code_rd_lo m (ix_L X) s p i0 (wa (cp_addr (ix_L X) p + i0 ≪ 2)) MI Gc CPO ltac:(lia) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia)) as RDL.
  fold e0 in RDL. zs. cbv beta. try (rewrite !(zx16_small _) by lia). clear RDL.
  do 5 zs. br_cases K.
  -
    assert (LW : Z.lor (Z.land (code_val e0 ≪ 16) 18446744073709551615) (code_lo e0) = code_w e0).
    { unfold code_w. rewrite Z.shiftl_mul_pow2 by lia. pose proof (code_val_range e0) as V0. pose proof (code_lo_range e0) as LO0.
      rewrite land_ones64 by lia. rewrite (lor_hi_lo 16 (code_lo e0) (code_val e0)) by lia. lia. }
    assert (BL : Z.land (ir_bits r) 4294967295 = ir_bits r).
    { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
    assert (KF : code_bits e0 <= ir_bits r).
    { rewrite LW, code_w_bits, BL in K. exact K. }
    destruct (dl_found0 _ _ _ _ _ _ DL KF) as [ED EC].
    apply evt_done. left. eexists r, _. split; [exact ED|]. split; [exact EC|]. split; [fold i0; fold e0; lia|]. split; [exact RI0|].
    split; [left; reflexivity|]. split; [ired; eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|].
    unfold dist_Q1. hred. fold p. fold n. fold i0. fold e0. repeat split; try reflexivity.
    all: try (rewrite LW; reflexivity).
    all: try (f_equal; rewrite LW; reflexivity).
    all: try (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    all: try (f_equal; rewrite LW, code_w_bits; reflexivity).
    assert (HV : Z.land (ir_have r) 4294967295 = ir_have r) by (apply land32_id; lia).
    all: try (f_equal; rewrite ?HV, ?BL, ?LW, ?code_w_bits; try reflexivity).
    all: try exact HV.
    all: try exact BL.
    assert (HS : Z.land (ir_have r ≪ 32) 18446744073709551615 ≫ 29 = 8 * ir_have r) by
      (rewrite Z.shiftl_mul_pow2 by lia; rewrite land_ones64 by lia; rewrite Z.shiftr_div_pow2 by lia;
       replace (ir_have r * 2 ^ 32) with ((8 * ir_have r) * 2 ^ 29) by ring; rewrite Z.div_mul by lia; reflexivity).
    all: try exact HS.
    all: try (rewrite HS; reflexivity).
    all: try (cbn; rewrite HS; reflexivity).
    all: try (idtac; match goal with |- ?A = ?B => first [ constr_eq A (Z.land (ir_have r ≪ 32) 18446744073709551615 ≫ 29) | fail 0 "NOTEQ" ] end).
    all: try (apply land32_id; lia).
    all: try (symmetry; apply land32_id; lia).
    all: try (rewrite Z.shiftl_mul_pow2 by lia; rewrite land_ones64 by lia; rewrite Z.shiftr_div_pow2 by lia; replace (ir_have r * 2 ^ 32) with ((8 * ir_have r) * 2 ^ 29) by ring; rewrite Z.div_mul by lia; reflexivity).
    assert (WP : (0 <? cp_addr (ix_L X) p) = true) by (apply Z.ltb_lt; destruct CW as [CW1 _]; lia).
    all: try (rewrite WP; reflexivity).
    all: match goal with |- ?G => fail 0 G end.
  - assert (LW : Z.lor (Z.land (code_val e0 ≪ 16) 18446744073709551615) (code_lo e0) = code_w e0).
    { unfold code_w. rewrite Z.shiftl_mul_pow2 by lia. pose proof (code_val_range e0) as V0. pose proof (code_lo_range e0) as LO0.
      rewrite land_ones64 by lia. rewrite (lor_hi_lo 16 (code_lo e0) (code_val e0)) by lia. lia. }
    assert (BL : Z.land (ir_bits r) 4294967295 = ir_bits r).
    { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
    assert (K' : ir_bits r < code_bits (code_at s p (dec_idx1 n (ir_hold r)))) by (fold i0 e0; rewrite BL, LW, code_w_bits in K; exact K).
    zs.
    destruct (Z.eq_dec (ir_have r) 0) as [H0 | H0].
    +
      assert (E0 : bv_eqb (wz (ir_have r)) (wz 0) = true) by (rewrite H0; reflexivity).
      rewrite E0. cbv iota.
      pose proof (dl_dry0 _ _ _ _ _ _ DL K' H0) as ED.
      repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 137160) _ _ _ _) => fail | _ => zs end).
      rewrite H0.
      apply evt_done. right. exists r. split; [exact ED|]. split; [left; reflexivity|].
      ired. eapply ILEAVE_intro. all: try reflexivity. all: try ireg. all: try (cbn [w_r]; change (Z.land 0 4294967295) with 0; rewrite ?H0, ?Z.add_0_r; reflexivity). all: try (eapply IMEML_of_IMEM; [exact HMEM| reflexivity..]). all: match goal with |- ?g => fail 0 g end.
    +
      assert (H1 : ir_have r = 1) by lia.
      assert (E1 : bv_eqb (wz (ir_have r)) (wz 0) = false) by (rewrite H1; reflexivity).
      rewrite E1. cbv iota.
      destruct (dl_i1 _ _ _ _ _ _ DL K' H1) as [RI1 RN1].
      assert (BB : ir_bits r <= 31) by (change (code_bits (code_at s p (dec_idx1 n (ir_hold r)))) with (code_bits e0) in K'; lia).
      assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
      pose proof (u8ro_read usegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
      do 2 zs. zs. br_false. zs. zs. br_false. zs. clear RD. do 2 zs. rewrite <- Pin. rewrite pull_shift; [ | exact RBy | lia ].
      assert (BLb : Z.land (ir_bits r) 4294967295 = ir_bits r).
      { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
      rewrite BLb.
      assert (EH1 : arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r = ir_hold (pullr c r)).
      { unfold hide in RH. rewrite pullr_hold by (first [assumption | lia]). lia. }
      pose proof (pull_hold_range (arr_get (ic_input c) (ir_next r)) (ir_bits r) (ir_hold r) RBy ltac:(lia) RH) as PR.
      assert (RH1 : 0 <= ir_hold (pullr c r) < 2^64).
      { rewrite <- EH1. split; [lia|]. eapply Z.lt_le_trans; [rewrite Z.add_comm; exact (proj2 PR)|]. apply Z.pow_le_mono_r; lia. }
      rewrite EH1. clear PR EH1.
      pose proof (dec_idx1_land n (ir_hold (pullr c r)) ltac:(lia) RN) as EI1. pose proof (dec_idx1_range n (ir_hold (pullr c r)) ltac:(lia) RN) as RI1'.
      set (h1 := ir_hold (pullr c r)) in *.
      zs. rewrite EI1. set (i1 := dec_idx1 n h1) in *. set (e1 := code_at s p i1) in *. pose proof (code_bits_range e1) as RB1.
      do 2 zs.
      pose proof (cp_wrap_ok (ix_L X) p i1 CPO ltac:(lia) (proj1 HBA) (proj2 HBA)) as CW1.
      assert (WRAP1 : bv_ltu (wz (i1 ≪ 2 + cp_addr (ix_L X) p)) (wz (cp_addr (ix_L X) p)) = false).
      { rewrite Z.shiftl_mul_pow2 by lia. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_nlt. lia. }
      zs. rewrite WRAP1. cbv iota.
      assert (F1 : (0 <? cp_addr (ix_L X) p) = true) by (apply Z.ltb_lt; lia).
      assert (F2 : (Z.land (i1 ≪ 2 + cp_addr (ix_L X) p) 18446744073709551615 <? 1) = false).
      { rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. apply Z.ltb_nlt. lia. }
      do 8 zs. zs. br_cases K9.
      2: { exfalso. rewrite F1, F2 in K9. vm_compute in K9. discriminate K9. }
      clear K9.
      do 2 zs.
      pose proof (code_rd_val m (ix_L X) s p i1 (wa (cp_addr (ix_L X) p + i1 ≪ 2 + 2)) MI Gc CPO ltac:(lia) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia)) as RDV.
      fold e1 in RDV. zs. cbv beta. try (rewrite !(zx16_small _) by lia). clear RDV.
      pose proof (code_rd_lo m (ix_L X) s p i1 (wa (cp_addr (ix_L X) p + i1 ≪ 2)) MI Gc CPO ltac:(lia) ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia)) as RDL.
      fold e1 in RDL. zs. cbv beta. try (rewrite !(zx16_small _) by lia). clear RDL.
      do 5 zs.
      pose proof (code_lo_range e1) as RLO1. pose proof (code_val_range e1) as RV1.
      assert (LW1 : Z.lor (Z.land (code_val e1 ≪ 16) 18446744073709551615) (code_lo e1) = code_w e1).
      { unfold code_w. rewrite Z.shiftl_mul_pow2 by lia.
        rewrite land_ones64 by lia. rewrite (lor_hi_lo 16 (code_lo e1) (code_val e1)) by lia. lia. }
      rewrite (zx16_small (code_lo e1)) by exact RLO1.
      rewrite !unsigned_lit by lia. rewrite (Z.mod_small (code_val e1)) by lia. rewrite LW1, code_w_bits.
      br_cases K3.
      * assert (K3' : code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r)))) <= ir_bits (pullr c r)) by (fold h1; fold i1; fold e1; rewrite pullr_bits by lia; lia).
        destruct (dl_found1 _ _ _ _ _ _ DL K' H1 K3') as [ED EC].
        apply evt_done. left. eexists (pullr c r), _. split; [exact ED|]. split; [exact EC|]. split; [exact K3'|]. split; [exact RI1|].
        split; [right; split; [reflexivity| split; [exact H1| lia]]|]. split; [eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|].
        unfold hide in RH. unfold dist_Q1. hred. fold p. fold n. fold h1. fold i1. fold e1.
        repeat split; try reflexivity; try (pullr_rw c r; ireg).
        all: try (pullr_rw c r; rewrite ?H1; reflexivity).
        all: try (rewrite F1; reflexivity).
        all: match goal with |- ?g => fail 0 g end.
      * assert (K3' : ir_bits (pullr c r) < code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r))))) by (fold h1; fold i1; fold e1; rewrite pullr_bits by lia; lia).
        pose proof (dl_dry1 _ _ _ _ _ _ DL K' H1 K3') as ED.
        zs. br_true.
        repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 137160) _ _ _ _) => fail | _ => zs end).
        apply evt_done. right. exists (pullr c r). split; [exact ED|]. split; [right; split; [reflexivity| split; [exact H1| lia]]|].
        unfold hide in RH. eapply ILEAVE_intro; [ .. | eapply IMEML_of_IMEM; [exact HMEM| reflexivity..]].
        all: try reflexivity. all: try ireg. all: try (pullr_rw c r; rewrite ?H1; try reflexivity; try ireg).
        all: try (f_equal; change (1 ≪ 3) with 8; lia).
        all: try (f_equal; change (Z.land 1 4294967295) with 1; lia).
        all: match goal with |- ?g => fail 0 g end.
Qed.

Definition PC_DIST_T : Z := 0x211f0.

Definition dist_QT (X : ictx) (here : Z) (rt : iregs) (r0 : iregs) (q : iscrh) : Prop :=
  h30 q = wz (code_w here) /\ h29 q = wz (code_op here) /\ h20 q = wz (code_bits here) /\ h21 q = wz (code_w here ≫ 8)
  /\ h14 q = wz (ir_bits rt) /\ h22 q = wz (ir_hold rt) /\ h12 q = wz (ir_have rt) /\ h25 q = wz (il_NI (ix_L X) + ir_next rt)
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r0) /\ h10 q = wz (-2).

Ltac rev_to M := match goal with H : _ |- _ => tryif constr_eq H M then idtac else (revert H; rev_to M) end.
Lemma bkadd : forall b k, -1 <= b <= 525 -> 0 <= k <= 255 -> bv_swrap 32 (Z.land b 18446744073709551615 + k) = b + k.
Proof.
  intros b k Hb Hk. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (bv_swrap32_eqm _ (b + k)); [apply bv_swrap32_id; change (2^31) with 2147483648; lia|].
  rewrite (Z.mod_eq b (2^64)) by lia. change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  replace (b - 18446744073709551616 * (b / 18446744073709551616) + k - (b + k)) with ((- (4294967296 * (b / 18446744073709551616))) * 4294967296) by lia.
  apply Z.mod_mul. lia.
Qed.
Lemma Z_infl_a_dist1_swid : forall z, - 2^31 <= z < 2^31 -> swrap32 z = z.
Proof. exact swrap32_id. Qed.
Lemma bitsub : forall b1 b2 bl, 0 <= b1 <= 63 -> 0 <= bl <= b2 -> b2 <= 63 ->
  bv_swrap 32 (b1 - Z.land (bl + b1 - b2) 18446744073709551615) = wrap32 (b2 - bl).
Proof.
  intros b1 b2 bl H1 H2 H3. rewrite (wrap32_id (b2 - bl)) by (change (2^32) with 4294967296; lia).
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite (bv_swrap32_eqm _ (b2 - bl)); [apply bv_swrap32_id; change (2^31) with 2147483648; lia|].
  rewrite (Z.mod_eq (bl + b1 - b2) (2^64)) by lia. change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  replace (b1 - (bl + b1 - b2 - 18446744073709551616 * ((bl + b1 - b2) / 18446744073709551616)) - (b2 - bl)) with ((4294967296 * ((bl + b1 - b2) / 18446744073709551616)) * 4294967296) by lia.
  apply Z.mod_mul. lia.
Qed.
Lemma shamt : forall l, 0 <= code_bits l <= 31 -> Z.land (Z.land (Z.land (code_w l ≫ 8) 18446744073709551615) 31) 63 = code_bits l.
Proof.
  intros l H. rewrite (land_ones64 (code_w l ≫ 8)).
  2:{ pose proof (code_w_range l). rewrite Z.shiftr_div_pow2 by lia. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  rewrite code_w_g31 by lia. rewrite land63_small by lia. reflexivity.
Qed.
Lemma W64 : forall e, Z.land (code_w e) 18446744073709551615 = code_w e.
Proof. intro e. apply land_ones64. pose proof (code_w_range e). change (2^64) with 18446744073709551616. lia. Qed.
Lemma W64op : forall e, Z.land (Z.land (code_w e) 18446744073709551615) 255 = code_op e.
Proof. intro e. rewrite W64. apply code_w_op. Qed.

Lemma dist_direct : forall X s c r0 r1 q ms,
  ILOOPh X (mkW s c r0) PC_DIST_J1 q ms -> dist_Q1 X s r0 r1 q -> ix_ok X ->
  dist_two (code_op (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)))) = false ->
  evt usegs (fun ms' => exists q', ILOOPh X (mkW s c r0) PC_DIST_T q' ms'
                                   /\ dist_QT X (code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))) r1 r0 q') ms.
Proof.
  intros X s c r0 r1 [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31] ms HL HQ XO TWO.
  unfold dist_Q1 in HQ. hred_in HQ.
  set (e := code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1))) in *.
  destruct HQ as (E30 & E28 & E7 & E15 & E14 & E22 & E12 & E16 & E17 & E5 & E6 & E11 & E13 & E9 & E10).
  subst x30 x28 x7 x15 x14 x22 x12 x16 x17 x5 x6 x11 x13 x9 x10.
  iarm_openh_keep HL HMEM.
  pose proof (code_op_range e) as ROP.
  assert (K16 : 16 <= code_op e).
  { unfold dist_two in TWO. rewrite (land240_le15 _ ROP) in TWO. apply Z.leb_gt in TWO. lia. }
  open_IST ST. unfold PC_DIST_J1.
  do 3 zs. rewrite W64op. br_true. do 4 zs.
  apply evt_done. eexists. split; [eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|].
  unfold dist_QT. hred. repeat split; reflexivity.
Qed.

Definition PC_DIST_L2 : Z := 0x2112c.
Definition PC_DIST_J2 : Z := 0x211c8.

Definition dist_Q2 (X : ictx) (s : inflate_state) (last : Z) (r1 r2 : iregs) (q : iscrh) : Prop :=
  let e := code_at s (is_distcode s) (dec_idx2 last (ir_hold r2)) in
  h30 q = wz (code_w e) /\ h21 q = wz (code_w e ≫ 8) /\ h20 q = wz (code_bits e) /\ h24 q = wz (code_bits e + code_bits last)
  /\ h19 q = wz (ir_bits r2) /\ h22 q = wz (ir_hold r2) /\ h12 q = wz (ir_have r2) /\ h25 q = wz (il_NI (ix_L X) + ir_next r2)
  /\ h14 q = wz (ir_bits r1) /\ h15 q = wz (ir_bits r1) /\ h16 q = wz (ir_have r1) /\ h17 q = wz (8 * ir_have r1) /\ h5 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h18 q = wz (code_bits last + ir_bits r1 - ir_bits r2)
  /\ h28 q = wz (code_bits last) /\ h29 q = wz (code_val last) /\ h7 q = wz (code_w last ≫ 8)
  /\ h11 q = wz (cp_addr (ix_L X) (is_distcode s)) /\ h13 q = wz 1
  /\ h9 q = wz (il_NO (ix_L X) + ir_put r1) /\ h10 q = wz (-2).

Lemma zext32_id : forall x, 0 <= x < 4294967296 -> Z.land (x ≪ 32) 18446744073709551615 ≫ 32 = x.
Proof.
  intros x H. rewrite Z.shiftl_mul_pow2 by lia. rewrite land_ones64.
  2:{ change (2^32) with 4294967296. change (2^64) with 18446744073709551616. lia. }
  rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.
Lemma land_e000 : forall x, 0 <= x < 8192 -> Z.land x 57344 = 0.
Proof.
  intros x Hx.
  assert (H : forallb (fun i : nat => Z.land (Z.of_nat i) 57344 =? 0) (seq 0 8192) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. assert (Hn : (Z.to_nat x < 8192)%nat) by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; change (Z.of_nat 8192) with 8192; lia).
  specialize (H (Z.to_nat x) ltac:(apply in_seq; split; [apply Nat.le_0_l | rewrite Nat.add_0_l; exact Hn])). rewrite Z2Nat.id in H by lia.
  apply Z.eqb_eq in H. exact H.
Qed.
Lemma code_w_e000 : forall v, code_bits v <= 31 -> Z.land (Z.land (code_w v) 18446744073709551615) 57344 = 0.
Proof.
  intros v H. rewrite W64. pose proof (code_lo_range v). pose proof (hz_code_bits_b v). pose proof (hz_code_op_b v).
  rewrite (hz_land_mod (code_w v) 57344 16 ltac:(lia)).
  assert (E : code_w v mod 2^16 = code_lo v).
  { unfold code_w. change (2^16) with 65536. Z.div_mod_to_equations. lia. }
  rewrite E. apply land_e000. unfold code_lo, code_op, code_bits in *. lia.
Qed.
Lemma code_w_land15 : forall v, code_op v <= 15 -> Z.land (Z.land (code_w v) 18446744073709551615) 15 = code_op v.
Proof.
  intros v H. rewrite W64. pose proof (hz_code_op_b v).
  assert (E : Z.land (code_w v) 15 = Z.land (Z.land (code_w v) 255) 15).
  { rewrite <- Z.land_assoc. reflexivity. }
  rewrite E, code_w_op. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. apply Z.mod_small. unfold code_op in *. change (2^4) with 16. lia.
Qed.
Lemma code_w_v16 : forall v, Z.land (code_w v) 18446744073709551615 ≫ 16 = code_val v.
Proof. intro v. rewrite W64. apply code_w_val. Qed.

Lemma dist_lvl2 : forall X s c r0 r1 q ms,
  ILOOPh X (mkW s c r0) PC_DIST_J1 q ms -> dist_Q1 X s r0 r1 q -> ix_ok X -> PATI X (mkW s c r0) ->
  ir_in r1 = ir_in r0 -> ir_out r1 = ir_out r0 -> ir_put r1 = ir_put r0 -> ir_left r1 = ir_left r0 -> ir_ret r1 = ir_ret r0 ->
  0 <= ir_have r1 <= 1 -> 0 <= ir_next r1 -> ir_next r1 + ir_have r1 = arr_len (ic_input c) -> 0 <= ir_bits r1 <= 63 -> 0 <= ir_hold r1 < 2 ^ ir_bits r1 ->
  (forall i, 0 <= arr_get (ic_input c) i < 256) ->
  0 <= dec_idx1 (is_distbits s) (ir_hold r1) < ctab_size (is_distcode s) -> cp_ofs_ok (is_distcode s) ->
  forall last, last = code_at s (is_distcode s) (dec_idx1 (is_distbits s) (ir_hold r1)) ->
  dist_two (code_op last) = true -> code_bits last <= ir_bits r1 -> code_bits last + code_op last <= 31 ->
  dlvl c s (is_distcode s) (dec_idx2 last) (dec_need2 last) r1 ->
  evt usegs (DECJ X s c r0 r1 (is_distcode s) (dec_idx2 last) (dec_need2 last) PC_DIST_J2 (dist_Q2 X s last r1)) ms.
Proof.
  intros X s c r0 r1 q ms HL HQ XO HP EI EO EP EL ER RHV RNX RNH RB RH Rin RI CPO last ELAST TWO KB K31 DL.
  destruct q as [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31].
  unfold dist_Q1 in HQ. hred_in HQ.
  rewrite <- ELAST in HQ.
  destruct HQ as (E30 & E28 & E7 & E15 & E14 & E22 & E12 & E16 & E17 & E5 & E6 & E11 & E13 & E9 & E10).
  subst x30 x28 x7 x15 x14 x22 x12 x16 x17 x5 x6 x11 x13 x9 x10.
  iarm_openh_keep HL HMEM.
  pose proof HP as (_ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r] in *.
  pose proof (code_op_range last) as ROP. pose proof (code_val_range last) as RVAL. pose proof (code_bits_range last) as RBITS.
  assert (K15 : code_op last <= 15).
  { unfold dist_two in TWO. rewrite (land240_le15 _ ROP) in TWO. apply Z.leb_le in TWO. exact TWO. }
  assert (RH64 : 0 <= ir_hold r1 < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  pose proof (Rin (ir_next r1)) as RBy. apply (id : _ -> hide _) in RH. clear Rin.
  open_IST ST. open_isA GA. ix_open XO. unfold PC_DIST_J1.
  set (p := is_distcode s) in *.
  do 3 zs. rewrite W64op. br_false.
  do 3 zs. rewrite code_w_e000 by lia. br_false.
  zs. rewrite code_w_land15 by lia. zs. zs. zs. br_false.
  pose proof (ones_range31 (code_bits last + code_op last) ltac:(lia)) as RMK2.
  pose proof (land_ones_le (ir_hold r1) (code_bits last + code_op last) ltac:(lia)) as RHM.
  zs. rewrite code_w_v16. do 3 zs. rewrite clang_mask32 by lia. set (mk2 := Z.ones (code_bits last + code_op last)) in *.
  zs. set (hm := Z.land (ir_hold r1) mk2) in *.
  pose proof (shiftr_le hm (code_bits last) ltac:(lia) ltac:(lia)) as RSH.
  zs. rewrite (srlw_small hm (code_bits last)) by lia. set (sh := hm ≫ code_bits last) in *.
  do 3 zs. rewrite (zext32_x4 (sh + code_val last)) by lia.
  assert (EI2 : sh + code_val last = dec_idx2 last (ir_hold r1)) by (rewrite dec_idx2_clang by lia; reflexivity).
  rewrite EI2. pose proof (dl_i0 _ _ _ _ _ _ DL) as RI2. pose proof (dl_n0 _ _ _ _ _ _ DL) as RN2.
  set (i2 := dec_idx2 last (ir_hold r1)) in *. set (e2 := code_at s p i2) in *. pose proof (code_bits_range e2) as RB2.
  assert (HBA : 0 <= il_As (ix_L X) /\ il_As (ix_L X) + 7176 <= 2^64) by lia.
  pose proof (cp_wrap_ok (ix_L X) p i2 CPO RI2 (proj1 HBA) (proj2 HBA)) as CW2.
  assert (WRAP2 : bv_ltu (wz (4 * i2 + cp_addr (ix_L X) p)) (wz (cp_addr (ix_L X) p)) = false).
  { unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_nlt. lia. }
  assert (F1 : (0 <? cp_addr (ix_L X) p) = true) by (apply Z.ltb_lt; lia).
  assert (F2 : (Z.land (4 * i2 + cp_addr (ix_L X) p) 18446744073709551615 <? 1) = false).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. apply Z.ltb_nlt. lia. }
  assert (F2' : (4 * i2 + cp_addr (ix_L X) p <? 1) = false) by (apply Z.ltb_nlt; lia).
  zs. zs. rewrite WRAP2. cbv iota. zs. zs. zs. br_cases K9.
  1: { exfalso. rewrite F2' in K9. vm_compute in K9. discriminate K9. }
  clear K9.
  do 4 zs. try rewrite (zext32_id i2) by lia. do 2 zs. rewrite (land32_id i2) by lia.
  pose proof (code_rd_val m (ix_L X) s p i2 (wa (cp_addr (ix_L X) p + i2 ≪ 2 + 2)) MI Gc CPO RI2 ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia)) as RDV.
  fold e2 in RDV. zs. cbv beta. clear RDV.
  pose proof (code_rd_lo m (ix_L X) s p i2 (wa (cp_addr (ix_L X) p + i2 ≪ 2)) MI Gc CPO RI2 ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia)) as RDL.
  fold e2 in RDL. zs. cbv beta. clear RDL.
  do 5 zs.
  pose proof (code_lo_range e2) as RLO2. pose proof (code_val_range e2) as RV2.
  assert (LW2 : Z.lor (Z.land (code_val e2 ≪ 16) 18446744073709551615) (code_lo e2) = code_w e2).
  { unfold code_w. rewrite Z.shiftl_mul_pow2 by lia.
    rewrite land_ones64 by lia. rewrite (lor_hi_lo 16 (code_lo e2) (code_val e2)) by lia. lia. }
  rewrite (zx16_small (code_lo e2)) by exact RLO2.
  rewrite !unsigned_lit by lia. rewrite (Z.mod_small (code_val e2)) by lia. rewrite LW2, code_w_bits.
  assert (EN2 : dec_need2 last e2 = code_bits last + code_bits e2) by (unfold dec_need2; rewrite wrap32_id by lia; reflexivity).
  assert (BL : Z.land (ir_bits r1) 4294967295 = ir_bits r1).
  { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  zs. br_cases K.
  - assert (KF : dec_need2 last (code_at s p (dec_idx2 last (ir_hold r1))) <= ir_bits r1) by (fold i2; fold e2; rewrite EN2; lia).
    destruct (dl_found0 _ _ _ _ _ _ DL KF) as [ED EC].
    apply evt_done. left. eexists r1, _. split; [exact ED|]. split; [exact EC|]. split; [exact KF|]. split; [exact RI2|].
    split; [left; reflexivity|]. split; [eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|].
    unfold dist_Q2. hred. fold p. fold i2. fold e2.
    repeat split; try reflexivity.
    all: try (f_equal; lia).
    all: match goal with |- ?g => fail 0 g end.
  - assert (K' : ir_bits r1 < dec_need2 last (code_at s p (dec_idx2 last (ir_hold r1)))) by (fold i2; fold e2; rewrite EN2; lia).
    zs.
    destruct (Z.eq_dec (ir_have r1) 0) as [H0 | H0].
    + assert (E0 : bv_eqb (wz (ir_have r1)) (wz 0) = true) by (rewrite H0; reflexivity).
      rewrite E0. cbv iota.
      pose proof (dl_dry0 _ _ _ _ _ _ DL K' H0) as ED.
      repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 137160) _ _ _ _) => fail | _ => zs end).
      rewrite H0.
      apply evt_done. right. exists r1. split; [exact ED|]. split; [left; reflexivity|].
      eapply ILEAVE_intro. all: try reflexivity. all: try ireg. all: try (cbn [w_r]; change (Z.land 0 4294967295) with 0; rewrite ?H0, ?Z.add_0_r, ?EP, ?ER; reflexivity). all: try (eapply IMEML_of_IMEM; [exact HMEM| assumption..]).
      all: match goal with |- ?g => fail 0 g end.
    + assert (H1 : ir_have r1 = 1) by lia.
      assert (E1 : bv_eqb (wz (ir_have r1)) (wz 0) = false) by (rewrite H1; reflexivity).
      rewrite E1. cbv iota.
      destruct (dl_i1 _ _ _ _ _ _ DL K' H1) as [RI3 RN3].
      assert (BB : ir_bits r1 <= 31) by (change (dec_need2 last (code_at s p (dec_idx2 last (ir_hold r1)))) with (dec_need2 last e2) in K'; lia).
      assert (NXT : 0 <= ir_next r1 < arr_len (ix_input X)) by (rewrite <- Pin; lia).
      pose proof (u8ro_read usegs _ _ _ (ir_next r1) _ (wa (il_NI (ix_L X) + ir_next r1)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
      do 2 zs. zs. br_false. zs. zs. br_false. zs. clear RD. do 2 zs. rewrite <- Pin. rewrite pull_shift; [ | exact RBy | lia ].
      assert (BLb : Z.land (ir_bits r1) 4294967295 = ir_bits r1).
      { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
      try rewrite BLb.
      assert (EH2 : arr_get (ic_input c) (ir_next r1) * 2 ^ ir_bits r1 + ir_hold r1 = ir_hold (pullr c r1)).
      { unfold hide in RH. rewrite pullr_hold by (first [assumption | lia]). lia. }
      pose proof (pull_hold_range (arr_get (ic_input c) (ir_next r1)) (ir_bits r1) (ir_hold r1) RBy ltac:(lia) RH) as PR.
      assert (RH2 : 0 <= ir_hold (pullr c r1) < 2^64).
      { rewrite <- EH2. split; [lia|]. eapply Z.lt_le_trans; [rewrite Z.add_comm; exact (proj2 PR)|]. apply Z.pow_le_mono_r; lia. }
      rewrite EH2. clear PR EH2.
      pose proof (land_ones_le (ir_hold (pullr c r1)) (code_bits last + code_op last) ltac:(lia)) as RHM3. fold mk2 in RHM3.
      assert (EI3 : (Z.land (ir_hold (pullr c r1)) mk2 ≫ code_bits last) + code_val last = dec_idx2 last (ir_hold (pullr c r1))) by (rewrite dec_idx2_clang by lia; reflexivity).
      set (h2 := ir_hold (pullr c r1)) in *.
      zs. set (hm3 := Z.land h2 mk2) in *.
      pose proof (shiftr_le hm3 (code_bits last) ltac:(lia) ltac:(lia)) as RSH3.
      zs. rewrite (srlw_small hm3 (code_bits last)) by lia. set (sh3 := hm3 ≫ code_bits last) in *.
      do 3 zs. rewrite (zext32_x4 (sh3 + code_val last)) by lia. rewrite EI3.
      set (i3 := dec_idx2 last h2) in *. set (e3 := code_at s p i3) in *. pose proof (code_bits_range e3) as RB3.
      assert (EN3 : dec_need2 last e3 = code_bits last + code_bits e3) by (unfold dec_need2; rewrite wrap32_id by lia; reflexivity).
      pose proof (cp_wrap_ok (ix_L X) p i3 CPO RI3 (proj1 HBA) (proj2 HBA)) as CW3.
      assert (WRAP3 : bv_ltu (wz (4 * i3 + cp_addr (ix_L X) p)) (wz (cp_addr (ix_L X) p)) = false).
      { unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_nlt. lia. }
      assert (F3 : (4 * i3 + cp_addr (ix_L X) p <? 1) = false) by (apply Z.ltb_nlt; lia).
      zs. zs. rewrite WRAP3. cbv iota. do 7 zs. zs. br_cases K9b.
      2: { exfalso. rewrite F3 in K9b. vm_compute in K9b. discriminate K9b. }
      clear K9b.
      try rewrite (zext32_id i3) by lia. do 2 zs. try rewrite (land32_id i3) by lia.
      pose proof (code_rd_val m (ix_L X) s p i3 (wa (cp_addr (ix_L X) p + i3 ≪ 2 + 2)) MI Gc CPO RI3 ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia)) as RDV.
      fold e3 in RDV. zs. cbv beta. clear RDV.
      pose proof (code_rd_lo m (ix_L X) s p i3 (wa (cp_addr (ix_L X) p + i3 ≪ 2)) MI Gc CPO RI3 ltac:(f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia)) as RDL.
      fold e3 in RDL. zs. cbv beta. clear RDL.
      do 5 zs.
      pose proof (code_lo_range e3) as RLO3. pose proof (code_val_range e3) as RV3.
      assert (LW3 : Z.lor (Z.land (code_val e3 ≪ 16) 18446744073709551615) (code_lo e3) = code_w e3).
      { unfold code_w. rewrite Z.shiftl_mul_pow2 by lia.
        rewrite land_ones64 by lia. rewrite (lor_hi_lo 16 (code_lo e3) (code_val e3)) by lia. lia. }
      rewrite (zx16_small (code_lo e3)) by exact RLO3.
      rewrite !unsigned_lit by lia. rewrite (Z.mod_small (code_val e3)) by lia. rewrite LW3, code_w_bits.
      zs. br_cases K3.
      * assert (K3' : dec_need2 last (code_at s p (dec_idx2 last (ir_hold (pullr c r1)))) <= ir_bits (pullr c r1)) by (fold h2; fold i3; fold e3; rewrite EN3; rewrite pullr_bits by lia; lia).
        destruct (dl_found1 _ _ _ _ _ _ DL K' H1 K3') as [ED EC].
        apply evt_done. left. eexists (pullr c r1), _. split; [exact ED|]. split; [exact EC|]. split; [exact K3'|]. split; [exact RI3|].
        split; [right; split; [reflexivity| split; [exact H1| lia]]|]. split; [eapply ILOOPh_intro; ired; [ireg .. | exact HMEM]|].
        unfold hide in RH. unfold dist_Q2. hred. fold p. fold h2. fold i3. fold e3.
        repeat split; try reflexivity; try (pullr_rw c r1; ireg).
        all: try (pullr_rw c r1; rewrite ?H1; reflexivity).
        all: try (f_equal; change (Z.land 1 4294967295) with 1; lia).
        all: try (f_equal; change (1 ≪ 3) with 8; lia).
        all: try (f_equal; lia).
        all: match goal with |- ?g => fail 0 g end.
      * assert (K3' : ir_bits (pullr c r1) < dec_need2 last (code_at s p (dec_idx2 last (ir_hold (pullr c r1))))) by (fold h2; fold i3; fold e3; rewrite EN3; rewrite pullr_bits by lia; lia).
        pose proof (dl_dry1 _ _ _ _ _ _ DL K' H1 K3') as ED.
        zs. br_true.
        repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 137160) _ _ _ _) => fail | _ => zs end).
        apply evt_done. right. exists (pullr c r1). split; [exact ED|]. split; [right; split; [reflexivity| split; [exact H1| lia]]|].
        unfold hide in RH. eapply ILEAVE_intro; [ .. | eapply IMEML_of_IMEM; [exact HMEM| try assumption; try (pullr_rw c r1; first [assumption | congruence])..]].
        all: try reflexivity. all: try ireg. all: try (pullr_rw c r1; rewrite ?H1; try reflexivity; try ireg).
        all: try (f_equal; change (1 ≪ 3) with 8; lia).
        all: try (f_equal; change (Z.land 1 4294967295) with 1; lia).
        all: match goal with |- ?g => fail 0 g end.
Qed.

Lemma dist_j2 : forall X s c r0 r1 r2 last q ms,
  ILOOPh X (mkW s c r0) PC_DIST_J2 q ms -> dist_Q2 X s last r1 r2 q -> ix_ok X -> PATI X (mkW s c r0) ->
  0 <= dec_idx2 last (ir_hold r2) < ctab_size (is_distcode s) -> cp_ofs_ok (is_distcode s) ->
  code_bits last <= ir_bits r2 <= 63 -> 0 <= ir_hold r2 < 2^64 -> 0 <= ir_bits r1 <= 63 -> code_bits last + code_op last <= 31 ->
  -1 <= is_back s <= 525 -> 0 <= ir_put r0 <= Z.of_nat (length (ix_rest0 X)) -> ir_put r1 = ir_put r0 ->
  evt usegs (fun ms' => exists q', ILOOPh X (mkW (addback s (code_bits last)) c r0) PC_DIST_T q' ms'
                                   /\ dist_QT X (code_at s (is_distcode s) (dec_idx2 last (ir_hold r2))) (ddrop r2 (code_bits last)) r0 q') ms.
Proof.
  intros X s c r0 r1 r2 last q ms HL HQ XO HP RI CPO RB RH RB1 K31 RBK' RPUT RP1.
  destruct q as [x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31].
  unfold dist_Q2 in HQ. hred_in HQ.
  set (e := code_at s (is_distcode s) (dec_idx2 last (ir_hold r2))) in *.
  destruct HQ as (E30 & E21 & E20 & E24 & E19 & E22 & E12 & E25 & E14 & E15 & E16 & E17 & E5 & E18 & E28 & E29 & E7 & E11 & E13 & E9 & E10).
  subst x30 x21 x20 x24 x19 x22 x12 x25 x14 x15 x16 x17 x5 x18 x28 x29 x7 x11 x13 x9 x10.
  iarm_openh HL.
  pose proof (code_bits_range last) as RLB.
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
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  assert (AV : bv_unsigned (wz (il_As (ix_L X))) = il_As (ix_L X)) by (apply unsigned_lit; lia).
  unfold PC_DIST_J2.
  pose proof (bv_swrap32_range (is_back s)) as RBK. pose proof (sx32_wz_u (is_back s)) as EBK.
  do 4 zs. zs. rewrite bkadd by lia. br_false. do 5 zs.
  itr_groups MUf WMf.
  pose proof (code_op_range last) as ROPL.
  pose proof (code_w_g31 last ltac:(lia)) as G31.
  apply evt_done. eexists. split.
  - eapply ILOOPh_intro; unfold addback; ired.
    all: try (rewrite G31).
    all: first [ireg | assumption | (f_equal; lia) | idtac].
    apply IMEM_intro; inorm.
    1: { exists j0, jf; exact FRM. }
    1: { exact STK. }
    1: { eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS. }
    1: { constructor; inorm.
      1: { unfold isA, isA_cells; inorm; close_cells GA. }
      1: { unfold isT, isT_cells; exists padT; inorm; close_cells GT. rewrite (Z_infl_a_dist1_swid (is_back s + code_bits last)) by lia; reflexivity. }
      1: { exact Gl. } 1: { exact Gw. } 1: { exact Gc. } 1: { exact Gwin. } 1: { exact ARRS. } 1: { exact LAY. } }
    1: { exact IN. } 1: { unfold iout; exact OUT. } 1: { eassumption. } 1: { exact MU. } 1: { exact WM. }
  - unfold dist_QT, ddrop. cbn [h9 h10 h12 h14 h20 h21 h22 h25 h29 h30 ir_bits ir_hold ir_have ir_next irset_bits irset_hold].
    repeat split; try reflexivity; try (rewrite W64op; reflexivity); try (rewrite shamt by lia; reflexivity); try (f_equal; rewrite ?bitsub by lia; lia).
Qed.

