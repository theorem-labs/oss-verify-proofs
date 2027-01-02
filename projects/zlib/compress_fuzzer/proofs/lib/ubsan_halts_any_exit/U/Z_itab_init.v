(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Zh_kit Z_infl_iface Z_infl_pure2 Z_itab_kit Z_itab_defs Z_itab_ldefs Z_ukit Z_itab_exit Z_itab_head Z_itab_next Z_itab_sub Z_itab_trip Z_itab_loop.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_itab_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_itab_lx.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inftrees ItableModel ItableModel2 RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_itab_init: the encoded 1.3.1 proofs, dropped with them *)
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








Lemma enough_root : forall root, 1 <= root <= 15 -> (852 <? 2 ^ root) = (9 <? root) /\ (592 <? 2 ^ root) = (9 <? root).
Proof.
  intros root Hr. destruct (Z.ltb_spec 9 root).
  - assert (2 ^ 10 <= 2 ^ root) by (apply Z.pow_le_mono_r; lia). change (2 ^ 10) with 1024 in *.
    split; apply Z.ltb_lt; lia.
  - assert (2 ^ root <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in *.
    split; apply Z.ltb_ge; lia.
Qed.


Lemma lxor_K_mod : forall a, Z.lxor a 18446744073709551615 mod 2^64 = (18446744073709551615 - a) mod 2^64.
Proof.
  intros a.
  pose proof (Z.add_lxor_2land a 18446744073709551615) as H.
  assert (Hl : Z.land a 18446744073709551615 = a mod 2^64) by (replace 18446744073709551615 with (Z.ones 64) by (rewrite Z.ones_equiv; reflexivity); apply Z.land_ones; lia).
  rewrite Hl in H.
  pose proof (Z.div_mod a (2^64) ltac:(lia)) as D.
  assert (E : Z.lxor a 18446744073709551615 = (18446744073709551615 - a) + (2 * (a / 2^64)) * 2^64) by lia.
  rewrite E, Z.mod_add by lia. reflexivity.
Qed.

Lemma lxor_wz : forall a, wz (Z.lxor a 18446744073709551615) = wz (18446744073709551615 - a).
Proof. intros a. apply Z_to_bv_eqm. apply lxor_K_mod. Qed.

Lemma swrap32_small : forall v, 0 <= v < 2147483648 -> bv_swrap 32 v = v.
Proof.
  intros v Hv. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296.
  assert (E : 4294967296 / 2 = 2147483648) by reflexivity; rewrite E; rewrite Z.mod_small by lia; lia.
Qed.

Lemma sw1 : forall root, 1 <= root <= 15 -> bv_swrap 32 (1 ≪ (root mod 32)) = 2 ^ root.
Proof.
  intros root H. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
  assert (P1 : 2 ^ 1 <= 2 ^ root) by (apply Z.pow_le_mono_r; lia).
  assert (P2 : 2 ^ root <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2^1) with 2 in P1. change (2^15) with 32768 in P2.
  apply swrap32_small. lia.
Qed.

Lemma mask32 : forall root, 1 <= root <= 15 ->
  bv_swrap 32 (Z.land (bv_swrap 32 (1 ≪ (root mod 32))) 18446744073709551615 + -1) = 2 ^ root - 1.
Proof.
  intros root H. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
  assert (P1 : 2 ^ 1 <= 2 ^ root) by (apply Z.pow_le_mono_r; lia).
  assert (P2 : 2 ^ root <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia). change (2^1) with 2 in P1. change (2^15) with 32768 in P2.
  rewrite (swrap32_small (2 ^ root)) by lia.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by (change (2^64) with 18446744073709551616; lia).
  apply swrap32_small. lia.
Qed.

Lemma itab_init : forall X root max min cnt ofs wk tb m ja jd j2
    (x1 x8 x9 x12 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ITM X [C8 (wz (tx_extraA X)); CB 8 ja; C8 (wz (tx_baseA X)); C8 (wz (tx_eflag X)); CB 8 jd; CB 2 j2] cnt ofs wk tb m ->
  itx_ok X -> IST (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= min <= 15 -> 0 <= tx_table X ->
  ty16 cnt -> arr_len cnt = 16 -> ty32 tb -> arr_len tb = 1444 -> ty16 wk -> arr_len wk = 288 ->
  it_loop_ok (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444
             (itm_st0 min (tx_table X) root cnt tb wk) = true ->
  it_lx (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (itm_st0 min (tx_table X) root cnt tb wk) ->
  tx_call X = it_fin (tx_table X) root (tx_bits X)
                (it_loop_n (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (tx_codes X + 1) (itm_st0 min (tx_table X) root cnt tb wk)) ->
  evt usegs (itab_post X)
    (MS (mkR x1 (wz (bv_unsigned (tx_sp X) + -208)) (tx_gp X) (tx_tp X) (wz max) (wz min) (wz (tx_match X)) x8 x9 (wz (ity_code (tx_ty X)))
             (wz (tx_lensA X)) x12 (wz (il_As (tx_L X) + 160)) (wz (tx_bitsA X)) (wz (il_As (tx_L X) + 808)) (wz 1) (wz root)
             (wz (il_As (tx_L X) + 1384 + 4 * tx_table X)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_INIT) (tx_fc X) None m (seg_rom usegs)).
Proof.
  intros until x31; intros TM XO IST0 Rroot Rmax Rmin Rtab TYC LC TYT LT TYW LW OK LX CALL. pose proof XO as XO'.
  destruct TM as [LOW OFS CNT SAV ST Gw Gc MI MU WM]. unfold u16arr in Gw. unfold tx_W1 in MU. pose proof (it_saved_bound _ m SAV) as BSP.
  pose proof (av16s_zlength ofs 1 15 ltac:(lia)) as L16o.
  destruct XO as [XLO XAS XWIN XCO ARRS LAY]; unfold Z_ITABLE_STACK in XLO.
  pose proof (isA_munch (tx_m0 X) m _ _ _ (ist_A _ _ _ IST0) MU WM ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])) as GA.
  unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
  pose proof (pow2_root_bounds root Rroot) as Pr.
  pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
  unfold PC_IT_INIT. do 15 zs.
  rewrite mask32, lxor_wz in LOW by lia.
  eapply (itab_loop (Z.to_nat (tx_codes X + 1)) X root max (itm_st0 min (tx_table X) root cnt tb wk) (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ idtac | idtac | idtac | exact XO'| exact IST0| exact Rroot| exact Rmax| exact OK| exact LX| rewrite Z2Nat.id by lia; exact CALL].
  - unfold itm_st0. cbn [t_count t_work t_tbl]. unfold PC_IT_TRIP. eapply ITL_intro'. all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31]. all: try reflexivity. all: try (unfold notc; apply Z_to_bv_eqm; apply lxor_K_mod). all: try (lazymatch goal with |- ITM _ (it_low _ _ ?jj) _ ?oo _ _ _ => unify jj j2; unify oo ofs end). all: try itm_close. all: idtac.
  - unfold TREGS, itm_st0. cbn [t_len t_curr t_next t_huff t_drop t_low t_used t_sym l6 l7 l9 l16 l21 l22 l25 l26 l29 l30].
rewrite itm_used_pow2 by lia. unfold lowx. rewrite Z.eqb_refl. splits; try reflexivity. all: try reflexivity. all: try (f_equal; lia). all: (f_equal; apply sw1; lia). all: (lazymatch goal with |- ?G => fail 0 "GL" G end).
  - unfold LINV, itm_st0. cbn [t_drop t_low t_next t_count t_tbl t_work]. rewrite Z.eqb_refl. splits; try assumption; try lia.
Qed.

Lemma itab_init_g : forall X root max min cnt ofs wk tb m ja jd j2 (we wb wf w7 w10 w16 w18 : word)
    (x1 x8 x9 x12 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ITM X [C8 we; CB 8 ja; C8 wb; C8 wf; CB 8 jd; CB 2 j2] cnt ofs wk tb m ->
  we = wz (tx_extraA X) -> wb = wz (tx_baseA X) -> wf = wz (tx_eflag X) -> w7 = wz (tx_match X) -> w10 = wz (ity_code (tx_ty X)) -> w16 = wz 1 ->
  w18 = wz (il_As (tx_L X) + 1384 + 4 * tx_table X) ->
  itx_ok X -> IST (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= min <= 15 -> 0 <= tx_table X ->
  ty16 cnt -> arr_len cnt = 16 -> ty32 tb -> arr_len tb = 1444 -> ty16 wk -> arr_len wk = 288 ->
  it_loop_ok (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444
             (itm_st0 min (tx_table X) root cnt tb wk) = true ->
  it_lx (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (itm_st0 min (tx_table X) root cnt tb wk) ->
  tx_call X = it_fin (tx_table X) root (tx_bits X)
                (it_loop_n (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (tx_codes X + 1) (itm_st0 min (tx_table X) root cnt tb wk)) ->
  evt usegs (itab_post X)
    (MS (mkR x1 (wz (bv_unsigned (tx_sp X) + -208)) (tx_gp X) (tx_tp X) (wz max) (wz min) w7 x8 x9 w10
             (wz (tx_lensA X)) x12 (wz (il_As (tx_L X) + 160)) (wz (tx_bitsA X)) (wz (il_As (tx_L X) + 808)) w16 (wz root)
             w18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_INIT) (tx_fc X) None m (seg_rom usegs)).
Proof.
  intros until x31; intros TM E1 E2 E3 E4 E10 E5 E6. subst we wb wf w7 w10 w16 w18. intros.
  eapply itab_init; eassumption.
Qed.

Ltac brx := let K := fresh "K" in first [ (br_cases K; [ exfalso; lia | ]) | (br_cases K; [ | exfalso; lia ]) ].
Ltac bb := first [ if_false | if_true | brx ].

Lemma land7_160 : forall a, a mod 16 = 0 -> Z.land (a + 160) 7 = 0.
Proof. intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. lia. Qed.

Lemma ity_code_cases : forall ty, (ity_code ty = 0 /\ ty = CODES) \/ (ity_code ty = 1 /\ ty = LENS) \/ (ity_code ty = 2 /\ ty = DISTS).
Proof. intros [| |]; cbn; tauto. Qed.


Lemma itab_type : forall X root max min cnt ofs wk tb m j0 ja jb jc jd j2
    (x1 x7 x8 x9 x12 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ITM X [CB 8 j0; CB 8 ja; CB 8 jb; CB 8 jc; CB 8 jd; CB 2 j2] cnt ofs wk tb m ->
  itx_ok X -> IST (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= min <= 15 -> 0 <= tx_table X <= 1444 ->
  ty16 cnt -> arr_len cnt = 16 -> ty32 tb -> arr_len tb = 1444 -> ty16 wk -> arr_len wk = 288 ->
  (it_not_enough (tx_ty X) (itm_used root) = true -> tx_call X = (1, tb, tx_table X, tx_bits X, wk)) ->
  (it_not_enough (tx_ty X) (itm_used root) = false ->
   it_loop_ok (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444
             (itm_st0 min (tx_table X) root cnt tb wk) = true /\
   it_lx (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (itm_st0 min (tx_table X) root cnt tb wk) /\
   tx_call X = it_fin (tx_table X) root (tx_bits X)
                (it_loop_n (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (tx_codes X + 1) (itm_st0 min (tx_table X) root cnt tb wk))) ->
  evt usegs (itab_post X)
    (MS (mkR x1 (wz (bv_unsigned (tx_sp X) + -208)) (tx_gp X) (tx_tp X) (wz max) (wz min) x7 x8 x9 (wz (ity_code (tx_ty X)))
             (wz (tx_lensA X)) x12 (wz (il_As (tx_L X) + 160)) (wz (tx_bitsA X)) (wz (il_As (tx_L X) + 808)) x16 (wz root)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_TYPE) (tx_fc X) None m (seg_rom usegs)).
Proof.
  intros until x31; intros TM XO IST0 Rroot Rmax Rmin Rtab TYC LC TYT LT TYW LW NOSP LP. pose proof XO as XO'.
  pose proof TM as TM0. destruct TM as [LOW OFS CNT SAV ST Gw Gc MI MU WM]. unfold u16arr in Gw. unfold tx_W1 in MU. pose proof (it_saved_bound _ m SAV) as BSP.
  pose proof (av16s_zlength ofs 1 15 ltac:(lia)) as L16o.
  destruct XO as [XLO XAS XWIN XCO ARRS LAY]; unfold Z_ITABLE_STACK in XLO.
  pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
  pose proof (isA_munch (tx_m0 X) m _ _ _ (ist_A _ _ _ IST0) MU WM ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])) as GA.
  unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
  rewrite itm_used_pow2 in NOSP, LP by lia. pose proof (enough_root root Rroot) as [ER1 ER2].
  unfold PC_IT_TYPE. destruct (ity_code_cases (tx_ty X)) as [[EC TY]|[[EC TY]|[EC TY]]]; rewrite EC.
  - (* CODES *)
    assert (NE : it_not_enough (tx_ty X) (2 ^ root) = false) by (rewrite TY; reflexivity).
    destruct (LP NE) as (OK & LX & CALL).
    zs. zs. bb. zs. zs. zs. zs. bb. zs. bb. zs. zs. zs. zs. zs. zs. br_cases K1. { exfalso; lia. } zs. zs. br_cases K2. { exfalso; apply K2; apply land7_160; lia. }
    zs. zs. br_cases K3. { exfalso; lia. }
    zs. zs. zs. bb. zs. zs. bb. zs. br_cases K4. { exfalso; lia. }
    eapply itab_init_g.
    all: try itm_close.
    all: try (unfold tx_extraA, tx_baseA, tx_eflag, tx_match; rewrite TY; first [reflexivity| f_equal; lia]).
    all: try first [reflexivity| eassumption| (f_equal; lia)| lia].
    all: lazymatch goal with |- ?G => fail 0 "CODES-LEFT" G end.
  - (* LENS *)
    zs. zs. bb. zs. zs. zs. zs. bb. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. br_cases K1. { exfalso; lia. } zs. zs. br_cases K2. { exfalso; apply K2; apply land7_160; lia. }
    zs. zs. br_cases K3. { exfalso; lia. }
    zs. zs. zs. bb. zs. zs. br_cases K5.
    + (* root > 9: out of space, return 1 *)
      assert (NS : it_not_enough (tx_ty X) (2 ^ root) = true) by (rewrite TY; cbn [it_not_enough]; unfold ENOUGH_LENS; rewrite ER1; apply Z.ltb_lt; lia).
      eapply (itab_ret_exit X _ cnt ofs wk tb 1); [itm_close| reflexivity| exact XO'| exact IST0| exact LW| exact LT| exact (NOSP NS)].
    + assert (NE : it_not_enough (tx_ty X) (2 ^ root) = false) by (rewrite TY; cbn [it_not_enough]; unfold ENOUGH_LENS; rewrite ER1; apply Z.ltb_ge; lia).
      destruct (LP NE) as (OK & LX & CALL).
      zs. zs. bb. zs. br_cases K4. { exfalso; lia. }
      eapply itab_init_g.
    all: try itm_close.
    all: try (unfold tx_extraA, tx_baseA, tx_eflag, tx_match, Z_LEXT, Z_LBASE; rewrite TY; first [reflexivity| f_equal; lia]).
    all: try first [reflexivity| eassumption| (f_equal; lia)| lia].
      all: lazymatch goal with |- ?G => fail 0 "LENS-LEFT" G end.
  - (* DISTS *)
    zs. zs. bb. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. br_cases K1. { exfalso; lia. } zs. zs. br_cases K2. { exfalso; apply K2; apply land7_160; lia. }
    zs. zs. br_cases K3. { exfalso; lia. }
    zs. zs. zs. bb. zs. zs. bb. zs. zs. br_cases K5.
    + assert (NS : it_not_enough (tx_ty X) (2 ^ root) = true) by (rewrite TY; cbn [it_not_enough]; unfold ENOUGH_DISTS; rewrite ER2; apply Z.ltb_lt; lia).
      eapply (itab_ret_exit X _ cnt ofs wk tb 1); [itm_close| reflexivity| exact XO'| exact IST0| exact LW| exact LT| exact (NOSP NS)].
    + assert (NE : it_not_enough (tx_ty X) (2 ^ root) = false) by (rewrite TY; cbn [it_not_enough]; unfold ENOUGH_DISTS; rewrite ER2; apply Z.ltb_ge; lia).
      destruct (LP NE) as (OK & LX & CALL).
      zs. br_cases K4. { exfalso; lia. }
      eapply itab_init_g.
    all: try itm_close.
    all: try (unfold tx_extraA, tx_baseA, tx_eflag, tx_match, Z_DEXT, Z_DBASE; rewrite TY; first [reflexivity| f_equal; lia]).
    all: try first [reflexivity| eassumption| (f_equal; lia)| lia].
      all: lazymatch goal with |- ?G => fail 0 "DISTS-LEFT" G end.
Qed.
