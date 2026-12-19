(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_itab_ldefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_ikit Zh_kit Z_infl_iface Z_itab_kit Z_itab_defs Z_itab_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inftrees ItableModel ItableModel2 RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Z_itab_ldefs () := "I47Corelib7Numbers7BinNums1Z00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1P7Z_dview:le2_wz_modC45stdpp9bitvector;definitions7Z_to_bvK47Corelib7Numbers7BinNums1N02C56Stdlib6ZArith6BinInt1Z3addC45stdpp9bitvector;definitions;bv_unsignedC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit3Lib3Mem4sx16C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap16C47Corelib4Init5Logic8eq_ind_rC45stdpp9bitvector;definitions7bv_wrapC45stdpp9bitvector;definitions8bv_swrapI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC56Stdlib6ZArith6BinInt1Z3subK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr04K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z4of_NC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z4onesC56Stdlib6ZArith6BinInt1Z9land_onesC45stdpp9bitvector;definitions@Z_to_bv_unsigned".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition PC_IT_INCR0 : Z := 0x1f678.
Definition PC_IT_HUFF : Z := 0x1f694.

Definition tx_match (X : itx) : Z := it_match (tx_ty X).
(* 1.4 passes base = extra = NULL for CODES (1.3.1 passed work); the walk shows CODES never reads them. *)
Definition tx_extraA (X : itx) : Z := match tx_ty X with CODES => 0 | LENS => Z_LEXT | DISTS => Z_DEXT end.
Definition tx_baseA (X : itx) : Z := match tx_ty X with CODES => 0 | LENS => Z_LBASE | DISTS => Z_DBASE end.
Definition tx_fD (X : itx) : Z := match tx_ty X with DISTS => 1 | _ => 0 end.
Definition tx_fL (X : itx) : Z := match tx_ty X with LENS => 1 | _ => 0 end.
Definition it_flags (X : itx) (j1 j2 : list byte) : list cell := [CB 8 j1; C8 (wz (tx_fD X)); C8 (wz (tx_fL X)); CB 2 j2].

Record lscr : Type := mkLS {
  l1 : word; l6 : word; l7 : word; l8 : word; l9 : word; l10 : word; l16 : word; l22 : word; l23 : word; l24 : word;
  l25 : word; l26 : word; l27 : word; l30 : word; l31 : word }.

(* match moved a2 -> a0, base t4 -> t2, the 2^curr
   register t2 -> a2 and the loop temporary a0 -> t4. The lscr fields keep their roles: l7 is the 2^curr register
   (now x12) and l10 the temporary (now x29); x7 holds base and x10 match. *)
(* ITLg: the same with a0 free (1.4's done block reuses a0 once match is dead). *)
Definition ITLg (X : itx) (root max : Z) (pc : Z) (q : lscr) (a0v : word) (cnt wk tb : arr) : machine_state -> Prop :=
  fun ms => exists m j1 j2 ofs,
    ms = MS (mkR (l1 q) (wz (bv_unsigned (tx_sp X) + -192)) (tx_gp X) (tx_tp X) (wz max) (l6 q) (wz (tx_baseA X)) (l8 q) (l9 q) a0v
                 (wz (tx_lensA X)) (l7 q) (wz (il_As (tx_L X) + 160)) (wz (tx_bitsA X)) (wz (il_As (tx_L X) + 808))
                 (l16 q) (wz root) (wz 1) (wz (-1)) (wz (2 ^ root - 1)) (wz (bv_unsigned (tx_sp X) + -136))
                 (l22 q) (l23 q) (l24 q) (l25 q) (l26 q) (l27 q) (wz (tx_extraA X)) (l10 q) (l30 q) (l31 q))
            (tx_F X) (wz pc) (tx_fc X) None m (seg_rom psegs)
    /\ ITM X (it_flags X j1 j2) cnt ofs wk tb m.
Definition ITL (X : itx) (root max : Z) (pc : Z) (q : lscr) (cnt wk tb : arr) : machine_state -> Prop :=
  ITLg X root max pc q (wz (tx_match X)) cnt wk tb.

Lemma ITL_intro : forall X root max pc cnt wk tb j1 j2 ofs
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x2 = wz (bv_unsigned (tx_sp X) + -192) -> x3 = tx_gp X -> x4 = tx_tp X -> x5 = wz max ->
  x11 = wz (tx_lensA X) -> x10 = wz (tx_match X) -> x13 = wz (il_As (tx_L X) + 160) -> x14 = wz (tx_bitsA X) ->
  x15 = wz (il_As (tx_L X) + 808) -> x17 = wz root -> x18 = wz 1 -> x19 = wz (-1) -> x20 = wz (2 ^ root - 1) ->
  x21 = wz (bv_unsigned (tx_sp X) + -136) -> x28 = wz (tx_extraA X) -> x7 = wz (tx_baseA X) -> F = tx_F X -> fc = tx_fc X ->
  ITM X (it_flags X j1 j2) cnt ofs wk tb m ->
  ITL X root max pc (mkLS x1 x6 x12 x8 x9 x29 x16 x22 x23 x24 x25 x26 x27 x30 x31) cnt wk tb
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz pc) fc None m (seg_rom psegs)).
Proof. intros. subst. unfold ITL, ITLg. do 4 eexists. split; [reflexivity| eassumption]. Qed.

Lemma it_saved_bound : forall X m, rw_cells psegs m (bv_unsigned (tx_sp X) + -104) (it_saved X) ->
  104 <= bv_unsigned (tx_sp X) /\ bv_unsigned (tx_sp X) <= 2 ^ 64.
Proof. intros X m H. pose proof (rw_cells_bound psegs m _ _ H) as B. unfold it_saved in B. cbn [cells_size csize Nat.add Z.of_nat] in B. lia. Qed.

Ltac itl_open HL :=
  let m := fresh "m" in let j1 := fresh "jf" in let j2 := fresh "jg" in
  let LOW := fresh "LOW" in let CNT := fresh "CNT" in let SAV := fresh "SAV" in let ST := fresh "ST" in
  let Gw := fresh "Gw" in let Gc := fresh "Gc" in let MI := fresh "MI" in let MU := fresh "MU" in let WM := fresh "WM" in
  let L16w := fresh "L16w" in let L16c := fresh "L16c" in let BSP := fresh "BSP" in
  let ofs := fresh "ofs" in let OFS := fresh "OFS" in let L16o := fresh "L16o" in
  destruct HL as (m & j1 & j2 & ofs & -> & [LOW OFS CNT SAV ST Gw Gc MI MU WM]);
  unfold it_flags in LOW; unfold tx_W1 in MU; unfold u16arr in Gw; pose proof (it_saved_bound _ m SAV) as BSP;
  lazymatch type of Gw with u8arr _ _ _ (u16s (av16 ?wk _)) => pose proof (av16_zlength wk 288 ltac:(lia)) as L16w end;
  lazymatch type of CNT with u8arr _ _ _ (u16s (av16 ?c _)) => pose proof (av16_zlength c 16 ltac:(lia)) as L16c end;
  pose proof (av16s_zlength ofs 1 15 ltac:(lia)) as L16o;
  cbn [l1 l6 l7 l8 l9 l10 l16 l22 l23 l24 l25 l26 l27 l30 l31] in *.

Ltac treg :=
  first [ reflexivity | f_equal; lia
        | f_equal; rewrite ?bv_swrap32_id, ?wrap32_id, ?wrap64_id by lia; lia
        | apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?wrap32_mod, ?Z.mod_mod by lia; first [ reflexivity | Z.div_mod_to_equations; lia ] ].

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition lowx (l : Z) : Z := if l =? 4294967295 then -1 else l.

Lemma zext32_x2 : forall x, 0 <= x < 4294967296 -> Z.land (x ≪ 32) 18446744073709551615 ≫ 31 = 2 * x.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^32) with 4294967296. change (2^64) with 18446744073709551616. change (2^31) with 2147483648. Z.div_mod_to_equations. lia.
Qed.
Lemma zext32_x4' : forall x, 0 <= x < 4294967296 -> Z.land (x ≪ 32) 18446744073709551615 ≫ 30 = 4 * x.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^32) with 4294967296. change (2^64) with 18446744073709551616. change (2^30) with 1073741824. Z.div_mod_to_equations. lia.
Qed.

Lemma Z8_of_wz : forall v, Z_to_bv 8 (bv_unsigned (wz v)) = Z_to_bv 8 v.
Proof.
  intros v. apply Z8_eqm'. rewrite unsigned_lit_wrap. apply Z.mod_mod_divide. exists 72057594037927936. reflexivity.
Qed.

Lemma extra_read : forall X m wk i, mem_inv psegs m -> u16arr psegs m (il_As (tx_L X) + 808) (av16 wk 288) ->
  0 <= i < it_ext_len (tx_ty X) 288 -> (tx_ty X = LENS -> i < 29) -> tx_ty X <> CODES ->
  ov_read_bytes psegs m (wa (tx_extraA X + 2 * i)) 1 = Some [Z_to_bv 8 (it_extra (tx_ty X) wk i)].
Proof.
  intros X m wk i MI [Hb _] Hi H29 HNC. unfold tx_extraA, it_extra. unfold it_ext_len in Hi. destruct (tx_ty X).
  - exfalso. exact (HNC eq_refl).
  - specialize (H29 eq_refl).
    rewrite <- (Z8_of_wz (arr_get lext_a i)). eapply u16_lo_read; [exact (rod_lext m MI)| apply av16_nth; lia| lia| reflexivity].
  - rewrite <- (Z8_of_wz (arr_get dext_a i)). eapply u16_lo_read; [exact (rod_dext m MI)| apply av16_nth; lia| lia| reflexivity].
Qed.
Lemma base_read : forall X m wk i, mem_inv psegs m -> u16arr psegs m (il_As (tx_L X) + 808) (av16 wk 288) ->
  0 <= i < it_ext_len (tx_ty X) 288 -> tx_ty X <> CODES ->
  ov_read_bytes psegs m (wa (tx_baseA X + 2 * i)) 2 = Some (le2 (wz (it_base (tx_ty X) wk i))).
Proof.
  intros X m wk i MI [Hb W] Hi HNC. unfold tx_baseA, it_base. unfold it_ext_len in Hi. destruct (tx_ty X).
  - exfalso. exact (HNC eq_refl).
  - eapply u16ro_read; [exact (rod_lbase m MI)| apply av16_nth; lia| lia| reflexivity].
  - eapply u16ro_read; [exact (rod_dbase m MI)| apply av16_nth; lia| lia| reflexivity].
Qed.

Lemma shiftr_le' : forall a k, 0 <= a -> 0 <= k -> 0 <= a ≫ k <= a.
Proof.
  intros a k Ha Hk. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk).
  split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; [lia| nia]].
Qed.
Lemma srlw_small' : forall x k, 0 <= x < 2147483648 -> 0 <= k <= 31 -> bv_swrap 32 (bv_wrap 32 x ≫ (k mod 32)) = x ≫ k.
Proof.
  intros x k Hx Hk. rewrite (bv_wrap_small 32 x) by (unfold bv_modulus; cbn; lia). rewrite (Z.mod_small k 32) by lia.
  pose proof (shiftr_le' x k ltac:(lia) ltac:(lia)). apply bv_swrap32_id. change (2^31) with 2147483648. lia.
Qed.
Lemma sllw_m1 : forall b, 0 <= b <= 31 -> bv_swrap 32 (18446744073709551615 ≪ (b mod 32)) = - 2 ^ b.
Proof.
  intros b Hb. rewrite (Z.mod_small b 32) by lia. rewrite Z.shiftl_mul_pow2 by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div N.div Z.of_N].
  change (4294967296 / 2) with 2147483648.
  pose proof (Z.pow_pos_nonneg 2 b ltac:(lia) ltac:(lia)) as P0.
  assert (P1 : 2 ^ b <= 2147483648) by (change 2147483648 with (2 ^ 31); apply Z.pow_le_mono_r; lia).
  replace (18446744073709551615 * 2 ^ b + 2147483648) with ((2147483648 - 2 ^ b) + (4294967296 * 2 ^ b) * 4294967296) by lia.
  rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.
Lemma addw_small : forall a c, - 2147483648 <= a + c < 2147483648 -> bv_swrap 32 (a + c) = a + c.
Proof. intros. apply bv_swrap32_id. change (2^31) with 2147483648. lia. Qed.

Lemma addw_neg : forall a c, 0 < c <= 2 ^ 62 -> - 2 ^ 31 <= a - c < 2 ^ 31 ->
  bv_swrap 32 (a + Z.land (- c) 18446744073709551615) = a - c.
Proof.
  intros a c Hc Ha. rewrite land_ones64_neg by lia. apply (swrap32_sub a c); lia.
Qed.
Lemma add_neg_wz : forall a c, 0 < c <= 2 ^ 62 -> wz (a + Z.land (- c) 18446744073709551615) = wz (a - c).
Proof.
  intros a c Hc. rewrite land_ones64_neg by lia. apply Z_to_bv_eqm.
  replace (a + (- c + 2 ^ 64)) with ((a - c) + 1 * 2 ^ 64) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma u32arr_store_ok_part : forall m A ws (i k : Z) (j : nat) a,
  u32arr psegs m A ws -> 0 <= i < Z.of_nat (length ws) -> 0 <= k -> k + Z.of_nat j <= 4 -> a = wa (A + 4 * i + k) ->
  store_ok psegs m a j = true.
Proof.
  intros m A ws i k j a [_ Hw] Hi Hk Hj ->.
  replace (A + 4 * i + k) with (A + (4 * i + k)) by lia. eapply wr_at_store_ok; [exact Hw| lia| lia].
Qed.

Lemma ITL_intro' : forall X root max pc (q : lscr) cnt wk tb j1 j2 ofs
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x1 = l1 q -> x2 = wz (bv_unsigned (tx_sp X) + -192) -> x3 = tx_gp X -> x4 = tx_tp X -> x5 = wz max -> x6 = l6 q -> x7 = wz (tx_baseA X) ->
  x8 = l8 q -> x9 = l9 q -> x10 = wz (tx_match X) -> x11 = wz (tx_lensA X) -> x12 = l7 q -> x13 = wz (il_As (tx_L X) + 160) ->
  x14 = wz (tx_bitsA X) -> x15 = wz (il_As (tx_L X) + 808) -> x16 = l16 q -> x17 = wz root -> x18 = wz 1 -> x19 = wz (-1) ->
  x20 = wz (2 ^ root - 1) -> x21 = wz (bv_unsigned (tx_sp X) + -136) -> x22 = l22 q -> x23 = l23 q -> x24 = l24 q -> x25 = l25 q ->
  x26 = l26 q -> x27 = l27 q -> x28 = wz (tx_extraA X) -> x29 = l10 q -> x30 = l30 q -> x31 = l31 q -> F = tx_F X -> fc = tx_fc X ->
  ITM X (it_flags X j1 j2) cnt ofs wk tb m ->
  ITL X root max pc q cnt wk tb
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz pc) fc None m (seg_rom psegs)).
Proof. intros. subst. unfold ITL, ITLg. do 4 eexists. split; [reflexivity| eassumption]. Qed.

Ltac itm_close :=
  lazymatch goal with |- ITM _ _ _ _ _ _ ?m =>
    split;
    [ match goal with H : rw_cells _ m _ (CB 8 _ :: _) |- _ => exact H end
    | match goal with H : u8arr _ m _ (u16s (av16s _ 1 15)) |- _ => exact H end
    | match goal with H : u8arr _ m _ (u16s (av16 _ 16)) |- _ => exact H end
    | match goal with H : rw_cells _ m _ (it_saved _) |- _ => exact H end
    | match goal with H : stk _ m _ _ |- _ => exact H end
    | match goal with H : u8arr _ m _ (u16s (av16 _ 288)) |- _ => split; [exact (proj1 H)| exact (proj2 H)] | H : u16arr _ m _ _ |- _ => exact H end
    | match goal with H : u32arr _ m _ _ |- _ => exact H end
    | match goal with H : mem_inv _ m |- _ => exact H end
    | unfold tx_W1; match goal with H : munch _ _ m |- _ => exact H end
    | match goal with H : wmono _ _ m |- _ => exact H end ] end.
Ltac itl_close :=
  eapply ITL_intro'; [cbn [l1 l6 l7 l8 l9 l10 l16 l22 l23 l24 l25 l26 l27 l30 l31]; treg ..| itm_close].

Lemma ITLg_intro' : forall X root max pc (q : lscr) cnt wk tb j1 j2 ofs
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x1 = l1 q -> x2 = wz (bv_unsigned (tx_sp X) + -192) -> x3 = tx_gp X -> x4 = tx_tp X -> x5 = wz max -> x6 = l6 q -> x7 = wz (tx_baseA X) ->
  x8 = l8 q -> x9 = l9 q -> x11 = wz (tx_lensA X) -> x12 = l7 q -> x13 = wz (il_As (tx_L X) + 160) ->
  x14 = wz (tx_bitsA X) -> x15 = wz (il_As (tx_L X) + 808) -> x16 = l16 q -> x17 = wz root -> x18 = wz 1 -> x19 = wz (-1) ->
  x20 = wz (2 ^ root - 1) -> x21 = wz (bv_unsigned (tx_sp X) + -136) -> x22 = l22 q -> x23 = l23 q -> x24 = l24 q -> x25 = l25 q ->
  x26 = l26 q -> x27 = l27 q -> x28 = wz (tx_extraA X) -> x29 = l10 q -> x30 = l30 q -> x31 = l31 q -> F = tx_F X -> fc = tx_fc X ->
  ITM X (it_flags X j1 j2) cnt ofs wk tb m ->
  ITLg X root max pc q x10 cnt wk tb
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz pc) fc None m (seg_rom psegs)).
Proof. intros. subst. unfold ITLg. do 4 eexists. split; [reflexivity| eassumption]. Qed.
Ltac itlg_close :=
  eapply ITLg_intro'; [cbn [l1 l6 l7 l8 l9 l10 l16 l22 l23 l24 l25 l26 l27 l30 l31]; treg ..| itm_close].

Lemma le2_sx16_add : forall v d, 0 <= v < 65536 -> le2 (wz (bv_unsigned (sx16 (wz v)) + d)) = le2 (wz (wrap16 (v + d))).
Proof.
  ltac2:(KReplay.run1 (kr_t_Z_itab_ldefs ()) [] "p%1p%2p%3p'2p'3g0000S10Q10g000NS11g000iS12g001ES13f1O2g001cS14f1g002?S15g002]S16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16g003BS17O1O1S18O1S19O1S1:O1O1S1;O1O1O1O1O1O1O1O1O1O1S1<O1S1=O2O2g003gg005BS1>g005hS1?Q1;O1S1@g006FS1Ag006cS1BQ1@g007MQ1>Q1@f2O2S1CO1O2f1O2O2S1Dg008`S1EQ1Af2f1O2S1FO1S1Gg00:6S1HQ10g00:TS1IQ1@Q1AQ1BQ1@Q1>Q1@g00;:S1JQ1?Q1:O1S1KQ1BQ1@Q1CO2S1LO2S1MO2O2S1Nf1O2S1OO2Q10g00;aS1PQ10g00<;S1Qf0g00<[S1RQ15Q16Q17O1O1S1SQ15Q1:O1S1TO2S1UO2S1VQ1QQ1EQ1Af3f2O2O1Q1UO2S1WO3i201zpB0120Q1HQ10Q1IQ1@Q1MO2Q10Q1PQ10Q1QQ1IQ1@Q1Af0f2O2O2Q1UO2Q1WO3pB0120Q1HQ10Q1IQ1@f2O2S1XQ10Q1PQ10Q1QQ1IQ1@Q1AQ1IQ1@Q1JQ1Kf0O2O2f2O2O2Q1UO2Q1WO3pB0120Q1HQ10Q1QQ1FQ1UO2S1YQ10Q1PQ10Q1QQ1IQ1@Q1AQ1IQ1@Q1JQ1KQ1IQ1@f3O2O2O2f2O2O2Q1UO2Q1VO3pB0120g00=8S1ZQ1=Q1SO2g00=YS1[Q1PQ10Q1SQ13O3S1\O1Q1PQ10Q1=Q1Ag00>2S1]Q1Sg00>OS1^Q1=Q1SO2S1_O2Q1QQ1=Q1SO2S1`O2O3pB1000g00>lS1aQ1=Q1SO2Q14Q13Q1SO2Q11Q12Q13Q1`O2Q14Q1`Q1SO2O2pB1000g00?SS1bQ1=Q1SO2Q14Q1SQ13O2Q11Q14Q1SQ1`O2Q12Q1`Q13O2O2pB1000g00@:S1cQ1=Q1SO2Q1\Q1PQ10Q1_Q13O3pB1000g00@`S1dQ1=Q1SO2Q1\Q1PQ10Q1`Q1=O3pB1000Q1_Q10Q1`Q10Q1ZQ1QQ1AQ1Qg00AFS1eQ1QQ1AQ1Qf9Q15Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q1<O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1fO2f1O2Q1=O2f1O2Q1fO2f8O2Q1fO2Q1=O2Q1[Q1PQ10Q1=Q13O3S1gO1S1hQ1PQ10Q1QQ1AQ1QQ1eQ1QQ1AQ1Qf:Q1fO2f2O2Q1=O2f2O2Q1fO2f9O2Q1fO2S1iQ1AQ1]Q1=Q1^Q1iQ1=O2O2Q1QQ1iQ1=O2O2O3pB1000Q1aQ1iQ1=O2Q14Q13Q1=O2S1jQ11Q12Q13Q1QQ1QQ1AQ1QQ1eQ1QQ1AQ1Qf;Q1fO2f3O2Q1=O2f3O2Q1fO2f:O2Q1fO2S1kQ1=O2S1lO2Q14Q1lQ1=O2O2pB1000Q1bQ1kQ1=O2Q14Q1=Q13O2S1mQ11Q14Q1=Q1QQ1QQ1AQ1QQ1eQ1QQ1AQ1Qf<Q1fO2f4O2Q1=O2f4O2Q1fO2f;O2Q1fO2S1nQ1=O2S1oO2Q12Q1oQ13O2O2pB1000Q1cQ1nQ1=O2Q1gQ1PQ10Q1^Q1QQ1AQ1QQ1eQ1QQ1AQ1Qf=Q1fO2f5O2Q1=O2f5O2Q1fO2f<O2Q1fO2S1pQ1=O2Q13O3pB1000Q1dQ1pQ1=O2Q1gQ1PQ10Q1QQ1QQ1AQ1QQ1eQ1QQ1AQ1Qf>Q1fO2f6O2Q1=O2f6O2Q1fO2f=O2Q1fO2S1qQ1=O2Q1qO3pB1000Q1^Q1qQ1=O2Q10Q1QQ1QQ1AQ1QQ1eQ1QQ1AQ1Qf?Q1fO2f7O2Q1=O2f7O2Q1fO2f>O2Q1fO2Q1=O2Q10Q1ZQ1QQ1Af@f?O2Q1=O2Q1=O2Q1hQ1PQ10Q1QQ1AfAf@O2Q1=O2S1rQ1AQ1]Q1=Q1^Q1rQ1=O2O2Q1QQ1rQ1=O2O2O3pB1000Q1aQ1rQ1=O2Q1jQ11Q12Q13Q1QQ1QQ1AfBfAO2Q1=O2S1sQ1=O2S1tO2Q14Q1tQ1=O2O2pB1000Q1bQ1sQ1=O2Q1mQ11Q14Q1=Q1QQ1QQ1AfCfBO2Q1=O2S1uQ1=O2S1vO2Q12Q1vQ13O2O2pB1000Q1cQ1uQ1=O2Q1gQ1PQ10Q1^Q1QQ1AfDfCO2Q1=O2S1wQ1=O2Q13O3pB1000Q1dQ1wQ1=O2Q1gQ1PQ10Q1QQ1QQ1AfEfDO2Q1=O2S1xQ1=O2Q1xO3pB1000Q1^Q1xQ1=O2Q10Q1QQ1QQ1AfFfEO2Q1=O2Q1=O2Q10Q1ZQ1AfGfFO2Q1=O2Q1hQ1PQ10Q1AfHfGO2S1yQ1AQ1]Q1=Q1^Q1yQ1=O2O2Q1QQ1yQ1=O2O2O3pB1000Q1aQ1yQ1=O2Q1jQ11Q12Q13Q1QQ1AfIfHO2S1zQ1=O2S1{O2Q14Q1{Q1=O2O2pB1000Q1bQ1zQ1=O2Q1mQ11Q14Q1=Q1QQ1AfJfIO2S1|Q1=O2S1}O2Q12Q1}Q13O2O2pB1000Q1cQ1|Q1=O2Q1gQ1PQ10Q1^Q1AfKfJO2S1~Q1=O2Q13O3pB1000Q1dQ1~Q1=O2Q1gQ1PQ10Q1QQ1AfLfKO2S20Q1=O2Q20O3pB1000Q1^Q20Q1=O2Q10Q1QQ1AfMfLO2Q1=O2Q10Q1ZQ1AQ1QQ1eQ1QQ1AQ1QfNQ1fO2fFO2Q1=O2fFO2Q1fO2fMO2Q1fO2Q1[Q1PQ10Q1fQ13O3S21O1S22Q1PQ10Q1AQ1QQ1eQ1QQ1AQ1QfOQ1fO2fGO2Q1=O2fGO2Q1fO2fNO2S23Q1AQ1]Q1fQ1^Q23Q1fO2O2Q1QQ23Q1fO2O2O3pB1000Q1aQ23Q1fO2Q14Q13Q1fO2S24Q11Q12Q13Q1QQ1AQ1QQ1eQ1QQ1AQ1QfPQ1fO2fHO2Q1=O2fHO2Q1fO2fOO2S25Q1fO2S26O2Q14Q26Q1fO2O2pB1000Q1bQ25Q1fO2Q14Q1fQ13O2S27Q11Q14Q1fQ1QQ1AQ1QQ1eQ1QQ1AQ1QfQQ1fO2fIO2Q1=O2fIO2Q1fO2fPO2S28Q1fO2S29O2Q12Q29Q13O2O2pB1000Q1cQ28Q1fO2Q21Q1PQ10Q1^Q1AQ1QQ1eQ1QQ1AQ1QfRQ1fO2fJO2Q1=O2fJO2Q1fO2fQO2S2:Q1fO2Q13O3pB1000Q1dQ2:Q1fO2Q21Q1PQ10Q1QQ1AQ1QQ1eQ1QQ1AQ1QfSQ1fO2fKO2Q1=O2fKO2Q1fO2fRO2S2;Q1fO2Q2;O3pB1000Q1^Q2;Q1fO2Q10Q1QQ1AQ1QQ1eQ1QQ1AQ1QfTQ1fO2fLO2Q1=O2fLO2Q1fO2fSO2Q1fO2Q10Q1ZQ1eQ1QQ1AQ1QfUQ1fO2fMO2Q1=O2fMO2Q1fO2Q22Q1PQ10Q1eQ1QQ1AQ1QfVQ1fO2fNO2Q1=O2fNO2S2<Q1AQ1]Q1fQ1^Q2<Q1fO2O2Q1QQ2<Q1fO2O2O3pB1000Q1aQ2<Q1fO2Q24Q11Q12Q13Q1QQ1eQ1QQ1AQ1QfWQ1fO2fOO2Q1=O2fOO2S2=Q1fO2S2>O2Q14Q2>Q1fO2O2pB1000Q1bQ2=Q1fO2Q27Q11Q14Q1fQ1QQ1eQ1QQ1AQ1QfXQ1fO2fPO2Q1=O2fPO2S2?Q1fO2S2@O2Q12Q2@Q13O2O2pB1000Q1cQ2?Q1fO2Q21Q1PQ10Q1^Q1eQ1QQ1AQ1QfYQ1fO2fQO2Q1=O2fQO2S2AQ1fO2Q13O3pB1000Q1dQ2AQ1fO2Q21Q1PQ10Q1QQ1eQ1QQ1AQ1QfZQ1fO2fRO2Q1=O2fRO2S2BQ1fO2Q2BO3pB1000Q1^Q2BQ1fO2Q10Q1QQ1eQ1QQ1AQ1Qf[Q1fO2fSO2Q1=O2fSO2Q1fO2Q10Q1ZQ1AQ1Qf\Q1fO2fTO2Q1=O2Q1hQ1PQ10Q1AQ1Qf]Q1fO2fUO2S2CQ1AQ1]Q1=Q1^Q2CQ1=O2O2Q1QQ2CQ1=O2O2O3pB1000Q1aQ2CQ1=O2Q1jQ11Q12Q13Q1QQ1AQ1Qf^Q1fO2fVO2S2DQ1=O2S2EO2Q14Q2EQ1=O2O2pB1000Q1bQ2DQ1=O2Q1mQ11Q14Q1=Q1QQ1AQ1Qf_Q1fO2fWO2S2FQ1=O2S2GO2Q12Q2GQ13O2O2pB1000Q1cQ2FQ1=O2Q1gQ1PQ10Q1^Q1AQ1Qf`Q1fO2fXO2S2HQ1=O2Q13O3pB1000Q1dQ2HQ1=O2Q1gQ1PQ10Q1QQ1AQ1QfaQ1fO2fYO2S2IQ1=O2Q2IO3pB1000Q1^Q2IQ1=O2Q10Q1QQ1AQ1QfbQ1fO2fZO2Q1=O2Q10Q1ZfcQ1fO2Q22Q1PQ10fdQ1AQ1]Q1fQ1^fdQ1fO2O2Q1QfdQ1fO2O2O3pB1000Q1afdQ1fO2Q24Q11Q12Q13Q1QfeQ1fO2S2JO2Q14Q2JQ1fO2O2pB1000Q1bfeQ1fO2Q27Q11Q14Q1fQ1QffQ1fO2S2KO2Q12Q2KQ13O2O2pB1000Q1cffQ1fO2Q21Q1PQ10Q1^fgQ1fO2Q13O3pB1000Q1dfgQ1fO2Q21Q1PQ10Q1QfhQ1fO2fhO3pB1000Q1^fhQ1fO2Q10Q1QfiQ1fO2Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10g00AcS2Lg00BCS2Mg00BoS2Ng00C[S2OQ10g00DDS2PQ10g00DmS2QQ10Q1fO2S2Rg00EVS2SQ10g00F?S2TQ2TQ2TQ2TQ2TQ2TQ2TQ2TQ2Tg00F^S2UO1O1S2VO1S2WO1S2XO1S2YO1O1S2ZO1S2[O1S2\O2S2]O3Q2OQ10Q2PQ10Q2RQ2SQ10Q2YO2S2^O3Q2PQ10Q2RQ2SQ10Q2XO2S2_O3O3O3Q2NQ2OQ10Q2SQ10Q2TQ2TQ2TQ2TQ2TQ2\O1S2`O1S2aO1S2bO1S2cO1S2dO2S2eQ2OQ10Q2SQ10Q2cO2S2fQ2OQ10Q2SQ10Q2bO2S2gQ2OQ10Q2SQ10Q2aO2S2hQ2OQ10g00G=S2iQ10g00GfQ10g00HGQ17O1O2S2jQ2SQ10Q2[O2O3S2kQ2OQ10Q2iQ10Q2jQ2^O3S2lQ2OQ10Q2SQ10Q2VO2S2mQ2SQ10Q2TQ2UO1O2S2nO3O3O3O3O3O3O3g00HeS2oQ2OQ10Q2PQ10Q2QQ10Q1=O2S2pQ2nO3Q2OQ10Q2PQ10Q2pQ2SQ10Q2UO2S2qO3S2rQ2OQ10Q2iQ10Q2jQ2SQ10Q2TQ2dO1O2O3Q2OQ10Q2iQ10Q2jQ2eO3Q2OQ10Q2iQ10Q2jQ2fO3S2sQ2OQ10Q2iQ10Q2jQ2gO3S2tQ2OQ10Q2SQ10Q2`O2S2uQ2OQ10Q2]Q2OQ10Q2^Q2iQ10Q2jQ2SQ10Q2WO2S2vO3O3O3O3O3O3O3O3O3O3g00IQS2wO2O2O2Q2LQ2MQ2NQ2OQ10Q2sQ2OQ10Q2tQ2OQ10Q2iQ10Q2jQ2hO3Q2OQ10Q2iQ10Q2jQ2uO3Q2OQ10Q2SQ10Q2ZO2S2xQ2OQ10Q2_Q2OQ10Q2iQ10Q2jQ2nO3Q2qO3O3O3O3O3O3O3Q2oQ2OQ10Q2rQ2OQ10Q2eQ2OQ10Q2fQ2OQ10Q2gQ2OQ10Q2hQ2OQ10Q2kQ2OQ10Q2xQ2OQ10Q2lQ2OQ10Q2vQ2mO3O3O3O3O3O3O3O3O3Q2wO2O2g00J=S2yQ2MO1O3O3g00J]S2zQ2MO1g00K=S2{Q10Q2{Q10Q2{Q10Q2{Q10g00K[S2|Q10f?O2f7g00L9S2}Q10O1O4f4Q2|Q10f;O2O4f2Q2{Q10Q2{Q10Q2|Q10fAO2f9Q2}Q10O1O4f5Q2|Q10f=O2O4O4f1Q2{Q10Q2{Q10Q2{Q10Q2|Q10f@O2f8Q2}Q10O1O4fAQ2|Q10f<O2O4f3Q2{Q10Q2|Q10f:O2f6Q2|Q10f>O2O4O4O4g00LWS2~Q10O1g00M5S30g00MYS31Q10O1g00NDS32g00NcS33Q33g00OCS34Q30Q31Q10O1Q32Q33Q33Q34g00OcS35Q31Q10O1Q32Q33Q33Q34g00PGS36Q31Q10O1Q32Q33Q33Q34g00PkS37Q10g00QVS38Q10Q1fO2S39g00R9S3:Q38Q10Q13O2S3;O4g00R`S3<O7O6S3=g00S@S3>Q33O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10g00SbS3?Q10g00TES3@Q17O1O2S3AQ3:g00TjS3BQ10g00UMS3CQ10Q39Q3?Q10Q16Q3@Q18O1S3DO1O2O3Q3?Q10Q1:O2S3EO3O4Q3<O7O8Q3>Q33O1Q30Q31Q10O1Q32Q33Q33Q34Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q38Q10Q1=O2S3FQ3:Q3;O4Q3<O7O6S3GQ3>Q33O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3BQ10Q3EQ3?Q10Q18O2S3HO3Q3:Q3BQ10Q3CQ10Q3FQ3?Q10Q3@Q19O1O2O3Q3?Q10Q16Q3@Q3@Q17O1O1S3IO1O2S3JO3O4Q3<O7O8Q3>Q33O1Q30Q31Q10O1Q32Q33Q33Q34Q30Q31Q10O1Q32Q33Q33Q34Q3=Q3>Q33O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10g00V0Q10Q3JQ3HO3Q3:Q3BQ10Q3CQ10Q39Q3?Q10Q3@Q3IO1O2O3Q3?Q10Q16Q16Q3@Q17O1O1S3KO1O2S3LO3O4Q3<O7O8Q3>Q33O1Q30Q31Q10O1Q32Q33Q33Q34Q30Q31Q10O1Q32Q33Q33Q34Q3=Q3>Q33O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3BQ10Q3LQ3?Q10Q16Q3@Q16Q17O1O1S3MO1O2S3NO3Q3:Q3BQ10Q3CQ10Q39Q3?Q10Q3@Q3KO1O2O3Q3?Q10Q3KO2S3OO3O4Q3<O7O8Q3>Q33O1Q30Q31Q10O1Q32Q33Q33Q34Q30Q31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3;g00VSS3PQ3FO4Q3<O7S3QQ3>Q33O1g00W:S3RQ31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3;g00W^S3SQ3?Q10Q19O2S3TO4Q3<O7Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3TQ3PQ3FO4Q3<O7O7O8Q3>Q33O1Q30Q31Q10O1Q32Q33Q33Q34Q30Q31Q10O1Q32Q33Q33Q34Q3GQ3>Q33O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3BQ10Q3AQ3NO3Q3:Q3BQ10Q3CQ10Q3FQ3?Q10Q3@Q3MO1O2O3Q3TO3O4Q3<O7O8Q3>Q33O1Q30Q31Q10O1Q32Q33Q33Q34Q30Q31Q10O1Q32Q33Q33Q34Q3QQ3>Q33O1Q3RQ31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3;Q3SQ3?Q10Q16Q17O1O2S3UO4Q3<O7Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3UQ3PQ3FO4Q3<O7O7O8Q3>Q33O1Q30Q31Q10O1Q32Q33Q33Q34Q30Q31Q10O1Q32Q33Q33Q34Q3GQ3>Q33O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3TQ3:Q3BQ10Q3CQ10Q3FQ3?Q10Q3DO2O3Q3UO3O4Q3<O7O8Q3>Q33O1Q30Q31Q10O1Q32Q33Q33Q34Q30Q31Q10O1Q32Q33Q33Q34Q3QQ3>Q33O1Q3RQ31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3;Q3SQ3?Q10Q17O2S3VO4Q3<O7Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3VQ3PQ3FO4Q3<O7O7O8Q3>Q33O1Q30Q31Q10O1Q32Q33Q33Q34Q30Q31Q10O1Q32Q33Q33Q34Q3GQ3>Q33O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3OQ3:Q3BQ10Q3CQ10Q3FQ3?Q10Q3IO2O3Q3VO3O4Q3<O7O8Q3>Q33O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3VQ3:Q3UO4Q3<O7O8O8O8O8O8O8O8O8O8O8g00XEQ31Q10O1Q34O2S3Wg00Xgf0f2g00YYg00Z3S3Xg00ZSS3YO2Q1PQ3Xg00[3f0f2O2Q3YO3dg00[_Q10Q13f1O3O4S3Zi214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126i274__x4pB0127i284__x5pB0128i294__x6pB0129i2:4__x7pB012:i2;4__x8pB012;i2<4__x9pB012<i2=5__x10pB012=i2>5__x11pB012>i2?5__x12pB012?i2@5__x13pB012@i2A5__x14pB012Ai2B5__x15pB012Bi2C5__x16pB012Ci2D5__x17pB012DQ10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q21g00\>S3[pB1000S3\Q1PQ10f3Q1AQ1]Q1ffAO2f?O2O3pB1000Q1gQ3[pB1000S3]Q1PQ10Q1Af@f5O2Q1AQ1]Q1=fAO2f>O2O3pB1000Q3\Q1PQ10Q1ef?f6O2Q1AQ1]Q1ff@O2f=O2O3pB1000Q3\Q1PQ10Q1Af>f<O2Q1AQ1]Q1ff?O2f8O2O3pB1000Q1jQ11Q12Q13f;O2Q14f;Q1=O2O2pB1000Q3]Q1PQ10Q1Af8f>O2Q1AQ1]Q1=f?O2S3^f<O2O3pB1000Q1jQ11Q12Q13f8O2Q14f8Q1=O2O2pB1000Q3]Q1PQ10f>Q1AQ3^f9O2O3pB1000Q1jQ11Q12Q13f9O2Q14f9Q1=O2O2pB1000Q3]Q1PQ10f>Q1AQ3^f:O2O3pB1000Q1PQ10f:f;O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=pB112>pB112?pB112@pB112ApB112BpB112CpB112Df0f2f9f1f@f8fGf?fNfjfUfMf\fFfcfkfTf[f7f>fEfLfRfSfYfZf`faOKi2E7__arithpB212Ei2F2r6pB212Fi2G2q6pB212Gi2H3H38pB212Hi2I3H37pB212Ii2J3H36pB212Ji2K3H35pB212Ki2L3H34pB212Li2M2r5pB212Mi2N2q5pB212Ni2O3H33pB212Oi2P3H32pB212Pi2Q3H31pB212Qi2R3H30pB212Ri2S3H29pB212Si2T2r4pB212Ti2U2q4pB212Ui2V3H28pB212Vi2W3H27pB212Wi2X3H26pB212Xi2Y3H25pB212Yi2Z3H24pB212Zi2[2r3pB212[i2\2q3pB212\i2]3H23pB212]i2^3H22pB212^i2_3H21pB212_i2`3H20pB212`i2a3H19pB212ai2b2r2pB212bi2c2q2pB212ci2d3H18pB212di2e3H17pB212ei2f3H16pB212fi2g3H15pB212gi2h3H14pB212hi2i2r1pB212ii2j2q1pB212ji2k3H13pB212ki2l3H12pB212li2m3H11pB212mi2n3H10pB212ni2o2H9pB212oi2p2r0pB212pi2q2q0pB212qi2r2H8pB212ri2s2H7pB212si2t2H6pB212ti2u2H5pB212ui2v2H4pB212vi2w1rpB212wi2x1qpB212xi2y2H3pB212yi2z2H2pB212zi2{2H1pB212{i2|2H0pB212|i2}1HpB212}Q1PQ10Q1QQ1QQ1AQ1QQ1eQ1QQ1AQ1Qf2Q1RQ1Sg00\[S3_Q1@O1O2S3`O2Q1^Q1RQ1SQ3_Q1KO1O2S3aQ1SO2S3bO2Q3aO2Q3bO2Q3`O2f1O2Q3`O2Q1UO2Q1QQ1YQ1UO2S3cO3eQ1PQ10Q1QQ1IQ1@Q1AQ1IQ1@Q1JQ1KQ1XO2O2f1O2O2Q1UO2S3dQ3cO3eg00]9Q1Fg00]WQ1TO1O2g00^5Q1FQ1TQ2yQ2MO1Q2zQ2MO1Q2}Q10O1Q2~Q10O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3;Q3SQ38Q10Q1TO2O4Q3<O7Q3WQ3ZpB2121pB2122pB2123Q12Q13Q1TO2f0pB212EO3O6Q1PQ10Q3dQ1QQ1GQ1UO2S3eO3eQ1Lg00^XS3fQ1@f2O2O6Q1NQ3fQ1@Q1MO2O6Q1BQ1@Q1>Q1@Q1OO2O2Q3fQ1@Q1OO2O6Q1PQ10Q1QQ1BQ1@Q1DO2Q1UO2Q3eO3eO3i2~2HvpB012~i301dpB0130i311vpB0131o").
Qed.
Lemma le2_swrap16_add : forall v d, 0 <= v < 65536 -> le2 (wz (bv_swrap 16 v + d)) = le2 (wz (wrap16 (v + d))).
Proof.
  intros v d Hv. apply le2_wz_mod. rewrite Z_to_bv_unsigned. unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.
Lemma dec48_mod : forall v, 0 <= v < 65536 ->
  (bv_unsigned (sx16 (wz v)) ≪ 48 + 18446462598732840960) mod 2 ^ 64 = wrap16 (v - 1) * 2 ^ 48.
Proof.
  intros v Hv. unfold sx16. rewrite !Z_to_bv_unsigned. unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. Z.div_mod_to_equations. nia.
Qed.

Lemma dec48_land : forall v, 0 <= v < 65536 ->
  Z.land (bv_unsigned (sx16 (wz v)) ≪ 48 + 18446462598732840960) 18446744073709551615 = wrap16 (v - 1) * 2 ^ 48.
Proof.
  intros v Hv. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply dec48_mod. exact Hv.
Qed.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok psegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; rename ARR' into ARR
  end.


Lemma sgtz_small : forall v, - 2 ^ 62 <= v < 2 ^ 62 -> negb (bv_lts (wz 0) (wz v)) = (v <=? 0).
Proof.
  intros v Hv. rewrite bv_lts_zero_l. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2^62) with 4611686018427387904 in Hv. change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  destruct (Z.leb_spec v 0); destruct (Z.ltb_spec 0 (v mod 18446744073709551616)); destruct (Z.ltb_spec (v mod 18446744073709551616) 9223372036854775808); cbn [andb negb]; try reflexivity; exfalso; Z.div_mod_to_equations; lia.
Qed.
Ltac br_sgtz K := if_cases K; rewrite sgtz_small in K by lia; [apply Z.leb_le in K| apply Z.leb_gt in K].

Lemma sllw_1 : forall r, 0 <= r <= 30 -> bv_swrap 32 (1 ≪ (r mod 32)) = 2 ^ r.
Proof.
  intros r Hr. rewrite (Z.mod_small r 32) by lia. rewrite Z.shiftl_1_l. apply bv_swrap32_id.
  split; [pose proof (Z.pow_nonneg 2 r); lia| apply Z.pow_lt_mono_r; lia].
Qed.

Lemma not_enough_mach : forall X u, 0 <= u ->
  it_not_enough (tx_ty X) u
  = negb ((Z.land (tx_fL X) (Z.lxor (Z.b2z (u <? 853)) 1) =? 0) && (Z.land (tx_fD X) (Z.lxor (Z.b2z (u <? 593)) 1) =? 0)).
Proof.
  intros X u Hu. unfold it_not_enough, tx_fL, tx_fD, ENOUGH_LENS, ENOUGH_DISTS. destruct (tx_ty X).
  - rewrite !Z.land_0_l. reflexivity.
  - rewrite Z.land_0_l. destruct (Z.ltb_spec u 853); destruct (Z.ltb_spec 852 u); cbn; try reflexivity; lia.
  - rewrite Z.land_0_l. destruct (Z.ltb_spec u 593); destruct (Z.ltb_spec 592 u); cbn; try reflexivity; lia.
Qed.

Lemma lowx_test : forall v low, 0 <= v < 65536 -> (low = 4294967295 \/ 0 <= low < 65536) ->
  (v = Z.land (lowx low) 18446744073709551615 <-> v = low).
Proof.
  intros v low Hv Hl. unfold lowx. destruct Hl as [-> | Hl].
  - rewrite Z.eqb_refl, Z.land_m1_l. lia.
  - replace (low =? 4294967295) with false by (symmetry; apply Z.eqb_neq; lia). rewrite land_ones64 by lia. tauto.
Qed.

