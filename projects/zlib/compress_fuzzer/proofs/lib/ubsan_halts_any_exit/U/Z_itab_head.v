(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Zh_kit Z_infl_iface Z_infl_pure2 Z_itab_kit Z_itab_defs Z_itab_ldefs Z_ukit Z_itab_exit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_itab_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inftrees ItableModel ItableModel2 RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_itab_head: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Lemma lor_pack16 : forall a o y : Z, 0 <= a < 65536 -> 0 <= o < 256 -> 0 <= y <= 15 ->
  Z.lor (Z.land (Z.land a 18446744073709551615 ≪ 16) 18446744073709551615)
        (Z.lor o (Z.land (y ≪ 8) 18446744073709551615)) ≫ 16 = a.
Proof.
  intros a o y Ha Ho Hy.
  rewrite (land_ones64 a) by (change (2^64) with 18446744073709551616; lia).
  rewrite (Z.shiftl_mul_pow2 a 16) by lia.
  rewrite (land_ones64 (a * 2^16)) by (change (2^64) with 18446744073709551616; change (2^16) with 65536; lia).
  rewrite (land_ones64 (y ≪ 8)) by (rewrite Z.shiftl_mul_pow2 by lia; change (2^8) with 256; change (2^64) with 18446744073709551616; lia).
  rewrite Bytes.lor_shiftl8_add by lia.
  rewrite FillWinModel.lor_shift16_add by (change (2^16) with 65536; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2^16) with 65536. rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma lor_pack16b : forall a o y : Z, 0 <= a < 65536 -> 0 <= o < 256 -> 0 <= y <= 15 ->
  Z.lor (Z.land (a ≪ 16) 18446744073709551615)
        (Z.lor o (Z.land (y ≪ 8) 18446744073709551615)) ≫ 16 = a.
Proof.
  intros a o y Ha Ho Hy.
  rewrite (Z.shiftl_mul_pow2 a 16) by lia.
  rewrite (land_ones64 (a * 2^16)) by (change (2^64) with 18446744073709551616; change (2^16) with 65536; lia).
  rewrite (land_ones64 (y ≪ 8)) by (rewrite Z.shiftl_mul_pow2 by lia; change (2^8) with 256; change (2^64) with 18446744073709551616; lia).
  rewrite Bytes.lor_shiftl8_add by lia.
  rewrite FillWinModel.lor_shift16_add by (change (2^16) with 65536; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2^16) with 65536. rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma lor_pack16c : forall a o y : Z, 0 <= a < 65536 -> 0 <= o < 256 -> 0 <= y <= 15 ->
  Z.lor (Z.land (a ≪ 16) 18446744073709551615)
        (Z.lor o (Z.land (y ≪ 8) 18446744073709551615)) = a * 65536 + (o + 256 * y).
Proof.
  intros a o y Ha Ho Hy.
  rewrite (Z.shiftl_mul_pow2 a 16) by lia.
  rewrite (land_ones64 (a * 2^16)) by (change (2^64) with 18446744073709551616; change (2^16) with 65536; lia).
  rewrite (land_ones64 (y ≪ 8)) by (rewrite Z.shiftl_mul_pow2 by lia; change (2^8) with 256; change (2^64) with 18446744073709551616; lia).
  rewrite Bytes.lor_shiftl8_add by lia.
  rewrite FillWinModel.lor_shift16_add by (change (2^16) with 65536; lia).
  change (2^16) with 65536. reflexivity.
Qed.

Lemma shl1 : forall x, x ≪ 1 = 2 * x.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter]. lia. Qed.

Lemma land_range : forall a b, 0 <= a -> 0 <= b -> 0 <= Z.land a b <= a.
Proof.
  intros a b Ha Hb. split; [apply Z.land_nonneg; lia|].
  rewrite <- (Z.lor_ldiff_and a b) at 2.
  assert (H1 : 0 <= Z.ldiff a b) by (apply Z.ldiff_nonneg; lia).
  assert (H2 : Z.land (Z.ldiff a b) (Z.land a b) = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.ldiff_spec, Z.land_spec, Z.bits_0. destruct (Z.testbit a i), (Z.testbit b i); reflexivity. }
  rewrite <- Z.lxor_lor by exact H2. rewrite <- Z.add_nocarry_lxor by exact H2. pose proof (Z.land_nonneg a b). lia.
Qed.










Lemma itab_head : forall X root max cnt wk tb ms (huff sym len curr drop next : Z)
    x1 x6 x7 x9 x16 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31,
  ITL X root max PC_IT_TRIP (mkLS x1 x6 x7 x9 x16 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31) cnt wk tb ms ->
  x6 = wz (len - drop) -> x7 = wz (il_As (tx_L X) + 808 + 2 * sym) -> x9 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x30 = wz huff ->
  x21 = wz drop -> x25 = wz curr ->
  itx_ok X -> 0 <= sym < 288 -> 1 <= len <= 15 -> 0 <= drop <= len -> 0 <= huff < 65536 -> 0 <= curr <= 15 -> 0 <= next <= 1444 -> ty16 wk ->
  (let w := arr_get wk sym in it_match (tx_ty X) <= w -> w - it_match (tx_ty X) < it_ext_len (tx_ty X) 288) ->
  (tx_ty X = LENS -> arr_get wk sym < 286) -> (tx_ty X = CODES -> arr_get wk sym < 19) ->
  evt usegs (ITL X root max PC_IT_FILL
               (mkLS x1 (wz ((len - drop) * 256)) (wz (2 ^ curr)) x9 x16 (wz 1) (wz (it_here_val (tx_ty X) wk (arr_get wk sym))) (wz (2 ^ curr)) x21 x22
                     (wz (it_here_val (tx_ty X) wk (arr_get wk sym) * 65536 + ((len - drop) * 256 + it_here_op (tx_ty X) wk (arr_get wk sym))))
                     x25 x26 x27 (wz (- 2 ^ (len - drop))) x29 x30 (wz (huff ≫ drop + 2 ^ curr - 2 ^ (len - drop)))) cnt wk tb) ms.
Proof.
  intros X root max cnt wk tb ms huff sym len curr drop next x1 x6 x7 x9 x16 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 HL E6 E7 E9 E30 E21 E25 XO Rsym Rlen Rdrop Rhuff Rcurr Rnext TYW Rext RLX RLC. itl_open HL. subst x6 x7 x9 x30 x21 x25.
  destruct XO as [XLO XAS XWIN XCO ARRS LAY XAL]. unfold Z_ITABLE_STACK in XLO.
  assert (Rmt : 0 <= tx_match X <= 257) by (unfold tx_match; destruct (tx_ty X); cbn; lia).
  assert (Emt : tx_match X = it_match (tx_ty X)) by reflexivity.
  pose proof (pow2_le15 (len - drop) ltac:(lia)) as Hp2.
  assert (HA : Z.land (il_As (tx_L X) + 808 + 2 * sym) 1 = 0).
  { change 1 with (Z.ones 1). rewrite Z.land_ones by lia. change (2^1) with 2. lia. }
  unfold PC_IT_TRIP. zs. zs.
  if_cases K.
  + exfalso. rewrite HA in K. rewrite bv_eqb_refl in K. discriminate.
  + clear K.
  pose proof (TYW sym) as Rw.
  ld16 Gw wk 288 (il_As (tx_L X) + 808) sym ltac:(lia).
  set (w := arr_get wk sym) in *.
  zs. zs. br_cases K.
  { zs. br_cases K2.
    { (* path C: w >= match *)
      assert (RX0 : 0 <= w - tx_match X < it_ext_len (tx_ty X) 288).
      { rewrite Emt. pose proof (Rext ltac:(rewrite <- Emt; lia)) as R0. lia. }
      assert (BR1 : 0 <= it_base (tx_ty X) wk (w - tx_match X) < 65536) by (apply it_base_range; [exact TYW| lia]).
      assert (BR2 : 0 <= it_extra (tx_ty X) wk (w - tx_match X) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
      pose proof (lor_pack16b (it_base (tx_ty X) wk (w - tx_match X)) (it_extra (tx_ty X) wk (w - tx_match X) mod 256) (len - drop) BR1 BR2 ltac:(lia)) as LP.
      pose proof (lor_pack16c (it_base (tx_ty X) wk (w - tx_match X)) (it_extra (tx_ty X) wk (w - tx_match X) mod 256) (len - drop) BR1 BR2 ltac:(lia)) as LP2.
      assert (HNC : tx_ty X <> CODES).
      { intros HC. specialize (RLC HC). assert (tx_match X = 20) by (rewrite Emt, HC; reflexivity). lia. }
      zs. zs. zs. zs. zs. zs.
      assert (EFL : tx_eflag X = 1) by (unfold tx_eflag; destruct (tx_ty X) eqn:TT; [exfalso; exact (HNC eq_refl) | reflexivity | reflexivity]).
      assert (EXA : 0 < tx_extraA X < 1000000).
      { unfold tx_extraA. destruct (tx_ty X) eqn:TT; [exfalso; exact (HNC eq_refl) | unfold Z_LEXT; lia | unfold Z_DEXT; lia]. }
      assert (EXLT : (tx_extraA X + 2 * (w - tx_match X) <? 1) = false) by (apply Z.ltb_ge; lia).
      assert (EXB : 0 < tx_baseA X < 1000000).
      { unfold tx_baseA. destruct (tx_ty X) eqn:TT; [exfalso; exact (HNC eq_refl) | unfold Z_LBASE; lia | unfold Z_DBASE; lia]. }
      rewrite zext32_x2 by (unfold it_ext_len in RX0; destruct (tx_ty X); lia).
      if_cases K5.
      { exfalso. unfold bv_ltu in K5. rewrite !unsigned_lit in K5 by lia. apply Z.ltb_lt in K5. lia. }
      clear K5.
      zs. zs. zs. zs. if_cases K3.
      { exfalso. rewrite EFL, EXLT in K3. vm_compute in K3. discriminate. }
      clear K3.
      zs. zs. if_cases K4.
      { exfalso. rewrite EFL in K4. vm_compute in K4. discriminate. }
      clear K4.
      zs. zs. zs. br_false.
      zs. br_false.
      zs. zs. zs. zs.
      pose proof (extra_read X m wk (w - tx_match X) MI Gw ltac:(lia)
                    ltac:(intros HT; specialize (RLX HT); rewrite Emt, HT; cbn [it_match]; lia) HNC) as RD1.
      zs. cbv beta. rewrite bv8_unsigned_wrap. clear RD1.
      pose proof (base_read X m wk (w - tx_match X) MI Gw ltac:(lia) HNC) as RD2.
      assert (ZL : Z.land (w - tx_match X) 4294967295 = w - tx_match X).
      { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
      rewrite ZL, shl1.
      zs. rewrite (zx16_small (it_base (tx_ty X) wk (w - tx_match X))) by (apply it_base_range; [exact TYW| lia]). clear RD2.
      zs. zs. br_false.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    apply evt_done. unfold PC_IT_FILL. unfold it_here_val, it_here_op. fold w.
      replace (w + 1 <? it_match (tx_ty X)) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (it_match (tx_ty X) <=? w) with true by (symmetry; apply Z.leb_le; lia).
      rewrite wrap8_mod. change (2^8) with 256. eapply ITL_intro'. all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31]. all: try rewrite LP. all: try rewrite LP2. all: try (replace (0 <? il_As (tx_L X) + 1384 + 4 * next) with true by (symmetry; apply Z.ltb_lt; lia)). all: try rewrite <- Emt. all: try (rewrite ?Z.shiftl_mul_pow2 by lia; reflexivity). all: try rewrite srlw_small' by lia. all: try rewrite sllw_1 by lia. all: try rewrite sllw_m1 by lia. all: try treg. all: try itm_close.
    }
    { (* path B: w = match - 1 *)
      zs. zs. zs.
      zs. zs. br_false.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    apply evt_done. unfold PC_IT_FILL. unfold it_here_val, it_here_op. fold w.
      replace (w + 1 <? it_match (tx_ty X)) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (it_match (tx_ty X) <=? w) with false by (symmetry; apply Z.leb_gt; lia).
      pose proof (lor_pack16c 0 96 (len - drop) ltac:(lia) ltac:(lia) ltac:(lia)) as LPB.
      all: try rewrite LPB. eapply ITL_intro'. all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31].
      all: try (replace (0 <? il_As (tx_L X) + 1384 + 4 * next) with true by (symmetry; apply Z.ltb_lt; lia)).
      all: try (rewrite ?Z.shiftl_mul_pow2 by lia; reflexivity). all: try rewrite srlw_small' by lia.
      all: try rewrite sllw_1 by lia. all: try rewrite sllw_m1 by lia. all: try (f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2^16) with 65536; apply Z.div_small; lia). all: try treg. all: try itm_close.
    } }
  { (* path A: w + 1 < match *)
    zs. zs.
    zs. zs. br_false.
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    apply evt_done. unfold PC_IT_FILL. unfold it_here_val, it_here_op. fold w.
    replace (w + 1 <? it_match (tx_ty X)) with true by (symmetry; apply Z.ltb_lt; lia).
    pose proof (lor_pack16c w 0 (len - drop) ltac:(change (2^16) with 65536 in Rw; lia) ltac:(lia) ltac:(lia)) as LPA.
    all: try rewrite LPA. eapply ITL_intro'. all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31].
      all: try (replace (0 <? il_As (tx_L X) + 1384 + 4 * next) with true by (symmetry; apply Z.ltb_lt; lia)).
      all: try (rewrite ?Z.shiftl_mul_pow2 by lia; reflexivity). all: try rewrite srlw_small' by lia.
      all: try rewrite sllw_1 by lia. all: try rewrite sllw_m1 by lia. all: try (f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2^16) with 65536; apply Z.div_small; lia). all: try treg. all: try itm_close. all: try (f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2^16) with 65536; rewrite Z.div_add_l by lia; rewrite Z.div_small by lia; lia).
  }
Qed.



















































Lemma srliw_small : forall x k, 0 <= x < 2147483648 -> 0 <= k -> bv_swrap 32 (bv_wrap 32 x ≫ k) = x ≫ k.
Proof.
  intros x k Hx Hk. rewrite (bv_wrap_small 32 x) by (unfold bv_modulus; cbn; lia).
  pose proof (shiftr_le' x k ltac:(lia) ltac:(lia)). apply bv_swrap32_id. change (2^31) with 2147483648. lia.
Qed.

Lemma itab_incr_loop : forall n X root max cnt wk tb ms (huff c : Z)
    x1 x6 x7 x9 x16 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31,
  ITL X root max PC_IT_INCR (mkLS x1 x6 x7 x9 x16 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31) cnt wk tb ms ->
  x30 = wz huff -> x18 = wz c -> itx_ok X -> 0 <= huff < 65536 -> 0 <= c < 65536 -> c < 2 ^ Z.of_nat n ->
  evt usegs (ITL X root max PC_IT_HUFF
               (mkLS x1 x6 (wz (incr_rec huff n c)) x9 x16 (wz (incr_rec huff n c ≫ 1)) x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 (wz 0)) cnt wk tb) ms.
Proof.
  induction n as [|n IH]; intros until x31; intros HL E30 E18 XO Rhuff Rc Rcn.
  all: itl_open HL; subst x30 x18; destruct XO as [XLO XAS XWIN XCO ARRS LAY XAL]; unfold Z_ITABLE_STACK in XLO.
  all: unfold PC_IT_INCR at 1; zs; zs; zs; zs; rewrite srliw_small by lia; zs; br_cases K.
  - exfalso. cbn [Z.of_nat Z.pow_pos Z.pow] in Rcn. assert (c = 0) by lia. subst c. rewrite Z.land_0_l in K. lia.
  - cbn [Z.of_nat Z.pow_pos Z.pow] in Rcn. assert (c = 0) by lia. subst c. cbn [incr_rec]. change (0 ≫ 1) with 0.
    rewrite Z.land_0_l. apply evt_done. unfold PC_IT_HUFF. itl_close.
  - pose proof (land_range c huff ltac:(lia) ltac:(lia)) as Rl.
    assert (Ez : bv_swrap 32 (Z.land c huff + 0) = Z.land c huff) by (rewrite Z.add_0_r; apply bv_swrap32_id; change (2^31) with 2147483648; lia).
    assert (Hl : Z.land (Z.land c huff) 18446744073709551615 = Z.land c huff) by (apply land_ones64; lia).
    rewrite Ez, Hl in K.
    cbn [incr_rec]. rewrite (Z.land_comm huff c). rewrite (proj2 (Z.eqb_neq _ _) K). cbn [negb].
    eapply IH.
    all: first [ (unfold PC_IT_INCR; itl_close) | reflexivity | (split; assumption) | assumption | lia
               | (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 1) with 2 in Rcn; rewrite Nat2Z.inj_succ, Z.pow_succ_r in Rcn by lia; lia) ].
  - pose proof (land_range c huff ltac:(lia) ltac:(lia)) as Rl.
    assert (Ez : bv_swrap 32 (Z.land c huff + 0) = Z.land c huff) by (rewrite Z.add_0_r; apply bv_swrap32_id; change (2^31) with 2147483648; lia).
    assert (Hl : Z.land (Z.land c huff) 18446744073709551615 = Z.land c huff) by (apply land_ones64; lia).
    rewrite Ez, Hl in K.
    cbn [incr_rec]. rewrite (Z.land_comm huff c). rewrite (proj2 (Z.eqb_eq _ _) K). cbn [negb].
    rewrite ?Ez, ?K. apply evt_done. unfold PC_IT_HUFF. itl_close.
Qed.
