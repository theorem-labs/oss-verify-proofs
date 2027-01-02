                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Zh_kit Z_infl_iface Z_infl_pure2 Z_itab_kit Z_itab_defs Z_itab_ldefs Z_ukit Z_itab_exit Z_itab_fill Z_itab_head Z_itab_next.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_itab_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState Inftrees ItableModel ItableModel2 RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_itab_sub: the encoded 1.3.1 proofs, dropped with them *)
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

(* lia case-splits on every disjunctive arithmetic fact in the context (x <> y, A \/ B, A -> B):
   k such facts cost up to 2^k linear problems per lia call, and the steps below call lia hundreds
   of times. Drop the Z disequalities once the proof no longer needs them. *)
Local Ltac drop_neq := repeat match goal with H : ~ (@eq Z _ _) |- _ => clear H end.

Lemma shr30_small : forall a, 0 <= a < 1073741824 -> a ≫ 30 = 0.
Proof.
  intros a [H1 H2]. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 30) with 1073741824. apply Z.div_small. lia.
Qed.



Definition PC_IT_ENTRY : Z := 0x2241c.

Definition used_post (X : itx) (root max : Z) (cnt wk tb : arr) (huff sym len next curr used low' c : Z) : machine_state -> Prop :=
  fun ms' =>
      let next' := next + 2 ^ curr in
      let used' := used + 2 ^ c in
      if it_not_enough (tx_ty X) used' then exists q', ITL X root max PC_IT_EPI q' cnt wk tb ms' /\ l16 q' = wz 1
      else exists x1' x18' x19' x20' x23' x27' x28' x31',
        ITL X root max PC_IT_TRIP (mkLS x1' (wz (len - root)) (wz (il_As (tx_L X) + 808 + 2 * sym)) (wz (il_As (tx_L X) + 1384 + 4 * next')) (wz low')
                                         x18' x19' x20' (wz root) (wz sym) x23' (wz c) (wz len) x27' x28' (wz used') (wz huff) x31') cnt wk
            (arr_set tb (tx_table X + low') (code_pack c root (next' - tx_table X))) ms'.












Definition PC_IT_SUB2 : Z := 0x22370.



Definition sub_post (X : itx) (root max : Z) (cnt wk tb : arr) (huff sym len next curr drop low used : Z) : machine_state -> Prop :=
  fun ms' =>
    let mask := 2 ^ root - 1 in
    if (root <? len) && negb (Z.land huff mask =? low)
    then used_post X root max cnt wk tb huff sym len next curr used (Z.land huff mask) (it_subtable_curr cnt len root max) ms'
    else exists x1' x18' x19' x20' x23' x27' x28' x31',
        ITL X root max PC_IT_TRIP (mkLS x1' (wz (len - drop)) (wz (il_As (tx_L X) + 808 + 2 * sym)) (wz (il_As (tx_L X) + 1384 + 4 * next)) (wz (lowx low))
                                         x18' x19' x20' (wz drop) (wz sym) x23' (wz curr) (wz len) x27' x28' (wz used) (wz huff) x31') cnt wk tb ms'.

Lemma shr_mask_nonneg : forall Q, 0 <= Z.land Q 18446744073709551615 ≫ 30.
Proof. intros Q. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_pos; [apply Z.land_nonneg; right; lia | lia]. Qed.

Lemma shr_mask_bound : forall Q, Z.land Q 18446744073709551615 ≫ 30 < 2 ^ 34.
Proof. intros Q. pose proof (land_le_r Q 18446744073709551615 ltac:(lia)) as LE. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_lt_upper_bound; lia. Qed.

Lemma trap_ones6 : forall A t, 0 < A -> A < 2 ^ 62 -> 0 <= t -> t < 2 ^ 34 -> Z.land (A + t) 18446744073709551615 = 0 -> False.
Proof. intros A t H1 H2 H3 H4 H. rewrite land_ones64 in H by lia. lia. Qed.

Lemma trap_ones7 : forall A t, 0 < A -> A < 2 ^ 62 -> 0 <= t -> t < 2 ^ 34 -> Z.land (A + t) 18446744073709551615 < A -> False.
Proof. intros A t H1 H2 H3 H4 H. rewrite land_ones64 in H by lia. lia. Qed.

Lemma mask_ones_sum : forall c u, 0 <= c <= 15 -> 0 <= u < 65536 ->
  Z.land (bv_swrap 32 (Z.land (bv_swrap 32 (1 ≪ (c mod 32))) 18446744073709551615 + u)) 18446744073709551615 = u + 2 ^ c.
Proof.
  intros c u Hc Hu. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
  assert (P : 2 ^ c <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 <= 2 ^ c) by (apply Z.pow_nonneg; lia).
  rewrite (bv_swrap32_id (2 ^ c)) by lia. rewrite (land_ones64 (2 ^ c)) by lia.
  rewrite (bv_swrap32_id (2 ^ c + u)) by lia. rewrite land_ones64 by lia. apply Z.add_comm.
Qed.

Lemma ne_of_lor : forall ty u, 0 <= u ->
  Z.lor (Z.b2z (0 <? Z.land (ity_code ty + -1) 18446744073709551615)) (Z.b2z (u <? 853)) = 0 ->
  it_not_enough ty u = true.
Proof.
  intros ty u Hu H. destruct ty; cbn [ity_code it_not_enough] in H |- *.
  - destruct (u <? 853) eqn:Eu; cbn in H; discriminate.
  - destruct (u <? 853) eqn:Eu; cbn in H.
    + discriminate.
    + pose proof (proj1 (Z.ltb_ge u 853) Eu) as G. unfold ENOUGH_LENS. apply Z.ltb_lt. lia.
  - destruct (u <? 853) eqn:Eu; cbn in H; discriminate.
Qed.

Lemma k11_iff : forall ty u, 0 <= u -> (ty = LENS -> u < 853) ->
  (Z.land (Z.b2z (Z.land (ity_code ty + -2) 18446744073709551615 <? 1)) (Z.lxor (Z.b2z (u <? 593)) 1) <> 0
   <-> it_not_enough ty u = true).
Proof.
  intros ty u Hu HL. destruct ty; cbn [ity_code it_not_enough].
  - vm_compute. split; [intros H; exfalso; apply H; reflexivity | discriminate].
  - assert (Hlt : u < 853) by (apply HL; reflexivity). unfold ENOUGH_LENS.
    replace (Z.ltb 852 u) with false by (symmetry; apply Z.ltb_nlt; lia). vm_compute.
    split; [intros H; exfalso; apply H; reflexivity | discriminate].
  - unfold ENOUGH_DISTS. destruct (u <? 593) eqn:Eu.
    + assert (Hl : u < 593) by (apply Z.ltb_lt; exact Eu).
      replace (Z.ltb 592 u) with false by (symmetry; apply Z.ltb_nlt; lia). vm_compute.
      split; [intros H; exfalso; apply H; reflexivity | discriminate].
    + assert (Hg : 593 <= u) by (apply Z.ltb_ge; exact Eu).
      replace (Z.ltb 592 u) with true by (symmetry; apply Z.ltb_lt; lia). vm_compute.
      split; [intros _; reflexivity | intros _; discriminate].
Qed.

Lemma shl2_bound : forall x, 0 <= x < 65536 -> 0 <= x ≪ 2 < 2 ^ 34.
Proof. intros x H. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. change (2 ^ 34) with 17179869184. lia. Qed.

Lemma shl2_nonneg' : forall x, 0 <= x -> 0 <= x ≪ 2.
Proof. intros x H. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Lemma zero_test : forall A x, 0 < A -> 0 <= x -> Z.lxor (Z.b2z (0 <? A)) (Z.b2z (x <? 1)) = 0 -> x = 0.
Proof. intros A x HA Hx H. replace (0 <? A) with true in H by (symmetry; apply Z.ltb_lt; lia).
  destruct (x <? 1) eqn:E; cbn in H; [apply Z.ltb_lt in E; lia | discriminate]. Qed.

Lemma land1_even : forall y, 0 <= y -> y mod 2 = 0 -> Z.land y 1 = 0.
Proof.
  intros y Hy H.
  first [ change (Z.land y 1) with (Z.land y (Z.ones 1)); rewrite Z.land_ones by lia; change (2 ^ 1) with 2; lia
        | rewrite Z.land_comm; change (Z.land 1 y) with (Z.land 1 y); apply Z.bits_inj_0; intro n; lia
        | (pose proof (Z.div_mod y 2 ltac:(lia)) as DM; destruct (y / 2) as [|q|q] eqn:Eq; lia) ].
Qed.

Lemma trap_odd : forall A t, 0 < A -> A < 2 ^ 62 -> 0 <= t -> t < 2 ^ 34 -> A mod 2 = 0 -> t mod 2 = 0 ->
  Z.land (Z.land (A + t) 18446744073709551615) 1 = 0.
Proof.
  intros A t H1 H2 H3 H4 H5 H6. rewrite land_ones64 by lia. apply land1_even.
  - lia.
  - lia.
Qed.

Lemma shl2_even : forall x, 0 <= x -> (x ≪ 2) mod 2 = 0.
Proof. intros x H. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. lia. Qed.

Lemma sh_val : forall A next tbl curr, 0 < A -> A < 2 ^ 62 -> 0 <= curr <= 15 -> 0 <= tbl <= next -> next <= 1444 ->
  Z.land (bv_swrap 32 (Z.land (A + 4 * next + Z.land (Z.land (2 ^ curr) 18446744073709551615 ≪ 32) 18446744073709551615 ≫ 30) 18446744073709551615 - (A + 4 * tbl))) 18446744073709551615 ≫ 2 = next + 2 ^ curr - tbl.
Proof.
  intros A next tbl curr HA HB Hc Ht Hn.
  assert (P : 2 ^ curr <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 1 <= 2 ^ curr) by (pose proof (Z.pow_pos_nonneg 2 curr ltac:(lia) ltac:(lia)); lia).
  change (2 ^ 15) with 32768 in P.
  rewrite (land_ones64 (2 ^ curr)) by lia.
  assert (E1 : 2 ^ curr ≪ 32 = 2 ^ curr * 4294967296) by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite E1. rewrite (land_ones64 (2 ^ curr * 4294967296)) by lia.
  assert (E2 : (2 ^ curr * 4294967296) ≫ 30 = 4 * 2 ^ curr) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 30) with 1073741824; symmetry; apply Z.div_unique_exact; lia).
  rewrite E2. rewrite (land_ones64 (A + 4 * next + 4 * 2 ^ curr)) by lia.
  rewrite bv_swrap32_id by lia. rewrite land_ones64 by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4.
  replace (A + 4 * next + 4 * 2 ^ curr - (A + 4 * tbl)) with (4 * (next + 2 ^ curr - tbl)) by lia.
  symmetry; apply Z.div_unique_exact; lia.
Qed.

Lemma shl_val : forall curr, 0 <= curr <= 15 -> Z.land (Z.land (2 ^ curr) 18446744073709551615 ≪ 32) 18446744073709551615 ≫ 30 = 4 * 2 ^ curr.
Proof.
  intros curr Hc.
  assert (P : 2 ^ curr <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 1 <= 2 ^ curr) by (pose proof (Z.pow_pos_nonneg 2 curr ltac:(lia) ltac:(lia)); lia).
  change (2 ^ 15) with 32768 in P.
  rewrite (land_ones64 (2 ^ curr)) by lia.
  assert (E1 : 2 ^ curr ≪ 32 = 2 ^ curr * 4294967296) by (rewrite Z.shiftl_mul_pow2 by lia; reflexivity).
  rewrite E1. rewrite (land_ones64 (2 ^ curr * 4294967296)) by lia.
  rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 30) with 1073741824. symmetry; apply Z.div_unique_exact; lia.
Qed.

Lemma mask_sum2 : forall c u, 0 <= c <= 15 -> 0 <= u < 65536 ->
  bv_swrap 32 (Z.land (bv_swrap 32 (1 ≪ (c mod 32))) 18446744073709551615 + u) = u + 2 ^ c.
Proof.
  intros c u Hc Hu. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
  assert (P : 2 ^ c <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 <= 2 ^ c) by (apply Z.pow_nonneg; lia).
  rewrite (bv_swrap32_id (2 ^ c)) by lia. rewrite (land_ones64 (2 ^ c)) by lia.
  rewrite (bv_swrap32_id (2 ^ c + u)) by lia. apply Z.add_comm.
Qed.

Lemma shr30_zero : forall d, 0 <= d < 1048576 -> Z.land (bv_swrap 32 (bv_wrap 32 d ≫ 30)) 18446744073709551615 = 0.
Proof.
  intros d H. assert (E : bv_wrap 32 d = d) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; apply Z.mod_small; lia).
  rewrite E. rewrite shr30_small by lia. reflexivity.
Qed.

Lemma itab_left : forall n X root max cnt wk tb ms (k dp lft : Z)
    x1 x6 x7 x9 x16 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31,
  ITL X root max PC_IT_LEFT (mkLS x1 x6 x7 x9 x16 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31) cnt wk tb ms ->
  x6 = wz lft -> x16 = wz k -> x25 = wz (max - dp) -> x23 = wz dp ->
  itx_ok X -> 0 <= dp <= k -> k < max -> max <= 15 -> 0 < lft <= 2 ^ k -> ty16 cnt -> arr_len cnt = 16 -> max - k <= Z.of_nat n ->
  evt usegs (fun ms' => exists x6' x16' x18',
    let c := fst (curr_rec cnt dp max n (k - dp) lft) in
    ITL X root max PC_IT_USED (mkLS x1 x6' x7 x9 x16' x18' x19 x20 x21 x22 x23 (wz c) x26 x27 x28 x29 x30 x31) cnt wk tb ms') ms.
Proof.
  induction n as [|n IH]; intros until x31; intros HL E6 E16 E25 E23 XO Rdp Rk Rmax Rlft TYC LC Rn; [lia|].
  pose proof XO as XO'. itl_open HL; subst x6 x16 x25 x23; destruct XO as [XLO XAS XWIN XCO ARRS LAY]; unfold Z_ITABLE_STACK in XLO.
  pose proof (TYC k) as Rck. pose proof (pow2_le15 k ltac:(lia)) as Pk.
  cbn [curr_rec]. rewrite curr_step_small' by lia. replace (k - dp + dp) with k by lia.
  replace (k <? max) with true by (symmetry; apply Z.ltb_lt; lia).
  unfold PC_IT_LEFT at 1. repeat zs. br_cases KT.
  - exfalso. unfold notc in KT. rewrite Z.shiftl_mul_pow2 in KT by lia. rewrite (land_ones64 (k * 2 ^ 1)) in KT by lia. rewrite land_ones64 in KT by lia. lia.
  - repeat zs. ld16 CNT cnt 16 (bv_unsigned (tx_sp X) + -136) k ltac:(lia). repeat zs. br_sgtz KL.
  * replace (lft - arr_get cnt k <=? 0) with true by (symmetry; apply Z.leb_le; lia). cbn [fst].
    repeat zs. br_cases KX.
    + exfalso. lia.
    + apply evt_done. do 3 eexists. unfold PC_IT_USED. itl_close.
  * replace (lft - arr_get cnt k <=? 0) with false by (symmetry; apply Z.leb_gt; lia). cbn [fst snd].
    repeat zs. br_cases KS.
    + exfalso. apply KS. apply shr30_zero. pose proof (pow2_le15 k ltac:(lia)). change (2 ^ 15) with 32768 in *. lia.
    + repeat zs. br_cases KM.
      -- replace ((lft - arr_get cnt k) ≪ 1) with (2 * (lft - arr_get cnt k)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
        replace (k - dp + 1) with (k + 1 - dp) by lia.
        eapply IH; [unfold PC_IT_LEFT; itl_close| reflexivity| reflexivity| reflexivity| reflexivity| exact XO'| lia| lia| lia| | exact TYC| exact LC| lia].
        rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
      -- repeat zs.
        replace (fst (curr_rec cnt dp max n (k - dp + 1) ((lft - arr_get cnt k) ≪ 1))) with (max - dp).
        2:{ destruct n as [|n']; cbn [curr_rec]; [cbn [fst]; lia|]. rewrite curr_step_small' by lia.
            replace (k - dp + 1 + dp <? max) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst]. lia. }
        br_cases KX2.
        ++ exfalso. lia.
        ++ apply evt_done. do 3 eexists. unfold PC_IT_USED. itl_close.
Qed.

Lemma itab_sub : forall X root max cnt wk tb ms (huff sym len next curr drop low used : Z)
    x1 x6 x7 x9 x16 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31,
  ITL X root max PC_IT_NEXT (mkLS x1 x6 x7 x9 x16 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31) cnt wk tb ms ->
  x26 = wz len -> x20 = wz (2 ^ curr) -> x9 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x30 = wz huff -> x21 = wz drop ->
  x16 = wz (lowx low) -> x29 = wz used -> x22 = wz sym -> x31 = wz (sym * 4294967296) -> x25 = wz curr ->
  itx_ok X -> IST (tx_m0 X) (tx_L X) (tx_s X) ->
  1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= len <= 15 -> 0 <= curr <= 15 -> 0 <= huff < 65536 -> 0 <= used < 65536 -> 0 <= sym <= 288 ->
  (if drop =? 0 then root else drop) = root -> 0 <= drop <= 15 -> (low = 4294967295 \/ 0 <= low < 65536) ->
  0 <= tx_table X <= next -> next <= 1444 -> ty16 cnt -> arr_len cnt = 16 -> arr_len tb = 1444 -> ty32 tb ->
  (root < len -> Z.land huff (2 ^ root - 1) <> low -> it_not_enough (tx_ty X) (used + 2 ^ it_subtable_curr cnt len root max) = false ->
   0 <= tx_table X + Z.land huff (2 ^ root - 1) < 1444) ->
  evt usegs (sub_post X root max cnt wk tb huff sym len next curr drop low used) ms.
Proof.
  intros until x31; intros HL E26 E20 E9 E30 E21 E16 E29 E22 E31 E25 XO IST0 Rroot Rmax Rlen Rcurr Rhuff Rused Rsym Hdp Rdrop Rlow Rtab Rnext TYC LC LT TYT SUBOK.
  pose proof XO as XO'.
  itl_open HL; subst x26 x20 x9 x30 x21 x16 x29 x22 x31 x25; destruct XO as [XLO XAS XWIN XCO ARRS LAY]; unfold Z_ITABLE_STACK in XLO.
  assert (PA : 0 < il_As (tx_L X) + 1384 + 4 * next) by lia. assert (PB : il_As (tx_L X) + 1384 + 4 * next < 2 ^ 62) by lia.
  assert (DR : drop = 0 \/ drop = root) by (revert Hdp; destruct (drop =? 0) eqn:E; intro H; [left; apply Z.eqb_eq in E; exact E | right; exact H]). clear Hdp.
  pose proof (pow2_root_bounds root Rroot) as Pr. pose proof (land_le_r huff (2 ^ root - 1) ltac:(lia)) as Rlm.
  unfold sub_post. cbv zeta.
  unfold PC_IT_NEXT at 1. zs. br_cases K1.
  - replace (root <? len) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb].
    repeat zs. br_cases K3.
    + exfalso. unfold notw in K3. rewrite mul32_shr31 in K3 by lia. rewrite land_ones64 in K3 by lia. lia.
    + apply evt_done. do 8 eexists. unfold PC_IT_TRIP. eapply ITL_intro'.
      all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31].
      all: try treg.
      all: try (rewrite mul32_shr31 by lia; reflexivity).
      all: try itm_close.
  - replace (root <? len) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
    repeat zs. br_cases K2.
    + destruct Rlow as [Rl0 | Rl1].
      * subst low. exfalso.
        assert (E3 : Z.land (bv_swrap 32 (Z.land (lowx 4294967295) 18446744073709551615 + 0)) 18446744073709551615 = 18446744073709551615) by (unfold lowx, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; reflexivity).
        rewrite E3 in K2. lia.
      * replace (lowx low) with low in K2 by (unfold lowx; replace (low =? 4294967295) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
        rewrite (land_ones64 low) in K2 by lia. rewrite bv_swrap32_id in K2 by lia. rewrite (land_ones64 (low + 0)) in K2 by lia.
        replace (Z.land huff (2 ^ root - 1) =? low) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb].
        repeat zs. br_cases K3.
        -- exfalso. unfold notw in K3. rewrite mul32_shr31 in K3 by lia. rewrite land_ones64 in K3 by lia. lia.
        -- apply evt_done. do 8 eexists. unfold PC_IT_TRIP. eapply ITL_intro'.
           all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31].
           all: try treg.
           all: try (rewrite mul32_shr31 by lia; reflexivity).
           all: try itm_close.
    + repeat zs.
      assert (NEL : Z.land huff (2 ^ root - 1) <> low).
      { intros E. destruct Rlow as [Rl0 | Rl1].
        - subst low. lia.
        - replace (lowx low) with low in K2 by (unfold lowx; replace (low =? 4294967295) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
          rewrite (land_ones64 low) in K2 by lia. rewrite bv_swrap32_id in K2 by lia. rewrite (land_ones64 (low + 0)) in K2 by lia.
          apply K2. rewrite E. lia. }
      replace (Z.land huff (2 ^ root - 1) =? low) with false by (symmetry; apply Z.eqb_neq; exact NEL). cbn [negb].
      specialize (SUBOK ltac:(lia) NEL). clear NEL Rlow.
      br_cases K4.
      * clear DR. repeat zs. br_cases K5.
        -- exfalso. lia.
        -- repeat zs. br_cases K6.
           ++ exfalso. exact (trap_ones6 _ _ PA PB (shr_mask_nonneg _) (shr_mask_bound _) K6).
           ++ repeat zs. br_cases K7.
              { exfalso. exact (trap_ones7 _ _ PA PB (shr_mask_nonneg _) (shr_mask_bound _) K7). }
              { repeat zs. br_cases K8.
                 { exfalso. lia. }
                 { repeat zs. cbn [negb]. br_cases K9.
                   { rewrite it_subtable_curr_eq by lia. cbn [curr_rec]. rewrite curr_step_small' by lia. replace (len - root + root <? max) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst]. repeat zs. br_cases K10.
                   { apply evt_done. unfold used_post. cbv zeta. cbv beta. 
                     rewrite (mask_ones_sum (len - root) used) in K10 by lia.
                     assert (Hu : it_not_enough (tx_ty X) (used + 2 ^ (len - root)) = true) by (apply ne_of_lor; [apply Z.add_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia] | exact K10]).
                     rewrite Hu. cbv iota. eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close | reflexivity]. }
                   { 
                     assert (Hu0 : 0 <= used + 2 ^ (len - root)) by (apply Z.add_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
                     assert (HLk : tx_ty X = LENS -> used + 2 ^ (len - root) < 853).
                     { intros HT. rewrite HT in K10. cbn [ity_code] in K10. rewrite (mask_ones_sum (len - root) used) in K10 by lia.
                       destruct (Z.ltb_spec0 (used + 2 ^ (len - root)) 853) as [H | H]; [exact H | exfalso].
                       apply K10. replace (used + 2 ^ (len - root) <? 853) with false by (symmetry; apply Z.ltb_nlt; lia).
                       vm_compute; try reflexivity. }
                     drop_neq. repeat zs. br_cases K11.
                     + rewrite (mask_ones_sum (len - root) used) in K11 by lia.
                       apply evt_done. unfold used_post. cbv zeta. cbv beta.
                       rewrite (proj1 (k11_iff (tx_ty X) _ Hu0 HLk) K11). cbv iota.
                       eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close | reflexivity].
                     + pose proof (isA_munch (tx_m0 X) m _ _ _ (ist_A _ _ _ IST0) MU WM ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])) as GA.
                       unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
                       pose proof (pow2_le15 root ltac:(lia)) as P15.
                       assert (Lm0 : 0 <= Z.land huff (2 ^ root - 1)) by (apply Z.land_nonneg; right; lia).
                       assert (Lm1 : Z.land huff (2 ^ root - 1) < 65536) by (pose proof (land_le_r huff (2 ^ root - 1) ltac:(lia)); lia).
                       assert (MA16 : il_As (tx_L X) mod 16 = 0) by (unfold ilay_ok, blk_ok in LAY; destruct LAY as [[_ [M _]] _]; exact M).
       pose proof (rw_cells_read_sub m (il_As (tx_L X)) _ 160 (C8 (wz (il_As (tx_L X) + 1384 + 4 * tx_table X))) 0 8 (wa (il_As (tx_L X) + 160)) GA eq_refl ltac:(cbn; trivial) ltac:(cbn; lia) ltac:(f_equal; lia)) as RD8.
                       repeat zs. br_cases K12.
                       { exfalso.
                         exact (trap_ones7 (il_As (tx_L X) + 1384 + 4 * tx_table X) _ ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) K12). }
                       { repeat zs. br_cases K13.
                         { exfalso. exact (trap_ones6 (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land huff (2 ^ root - 1) ≪ 2) ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) (zero_test (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land (il_As (tx_L X) + 1384 + 4 * tx_table X + (Z.land huff (2 ^ root - 1) ≪ 2)) 18446744073709551615) ltac:(lia) ltac:(apply Z.land_nonneg; right; lia) K13)). }
                         { repeat zs. br_cases K14.
                           { exfalso. lia. }
                           { repeat zs. br_cases K15.
                             { exfalso. apply K15. exact (trap_odd (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land huff (2 ^ root - 1) ≪ 2) ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) ltac:(lia) (shl2_even _ Lm0)). }
                             { rewrite (mask_ones_sum (len - root) used) in K11 by lia.
                               assert (Hne : it_not_enough (tx_ty X) (used + 2 ^ (len - root)) = false).
                               { destruct (it_not_enough (tx_ty X) (used + 2 ^ (len - root))) eqn:Eq; [| reflexivity].
                                 exfalso. exact (proj2 (k11_iff (tx_ty X) _ Hu0 HLk) Eq K11). }

                               pose proof (SUBOK ltac:(rewrite it_subtable_curr_eq by lia; cbn [curr_rec]; rewrite curr_step_small' by lia; replace (len - root + root <? max) with false by (symmetry; apply Z.ltb_ge; lia); cbn [fst]; exact Hne)) as ENT0.
                               clear SUBOK HLk. drop_neq.
                               repeat zs. rewrite Z.shiftl_mul_pow2 by lia.
                               set (idx := tx_table X + Z.land huff (2 ^ root - 1)) in *.
                               set (A := il_As (tx_L X) + 1384) in *.
                               pose proof (TYT idx) as Rc0. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
                               pose proof (u32arr_store_ok_part m A (av32 tb 1444) idx 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
                               zstep.
                               lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
                                 let E := addr_expr a0 in
                                 pose proof (av32_put_b0 m0 A tb 1444 idx w (len - root) Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
                                 replace (A + 4 * idx) with E in Gc' by lia end.
                               clear Gc L32. store_done. rename Gc' into Gc.
                               repeat zs. br_cases K17.
                               { exfalso. lia. }
                               { repeat zs.
                                 pose proof (av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) (len - root))) 1444 ltac:(lia)) as L32.
                                 pose proof (put_b0_range (arr_get tb idx) (len - root) Rc0) as Rc1.
                                 pose proof (u32arr_store_ok_part _ A _ idx 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK2.
                                 zstep.
                                 lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
                                   let E := addr_expr a0 in
                                   pose proof (av32_put_b1 m0 A tb 1444 idx _ w root Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc2;
                                   replace (A + 4 * idx + 1) with E in Gc2 by lia end.
                                 clear Gc L32. store_done. rename Gc2 into Gc.
                                 pose proof (put_b1_range _ root Rc1) as Rc2.
                                 pose proof (av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) (len - root)) root)) 1444 ltac:(lia)) as L32b.
                                 pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK3.
                                 rewrite (sh_val A next (tx_table X) curr) by lia.
                                 zstep.
                                 lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
                                   let E := addr_expr a0 in
                                   pose proof (av32_put_h1 m0 A tb 1444 idx _ w (next + 2 ^ curr - tx_table X) Gc ltac:(lia) ltac:(lia) Rc2 ltac:(rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 281474976710656; reflexivity)) as Gc3;
                                   replace (A + 4 * idx + 2) with E in Gc3 by lia end.
                                 clear Gc L32b. store_done. rename Gc3 into Gc. repeat zs. rewrite put3_pack in Gc.
                                 br_cases K18.
                                 { exfalso. unfold notw in K18. rewrite mul32_shr31 in K18 by lia. rewrite land_ones64 in K18 by lia. lia. }
                                 apply evt_done. unfold used_post. cbv zeta. cbv beta. rewrite Hne. cbv iota. do 8 eexists. unfold PC_IT_TRIP.
                                 eapply ITL_intro'.
                                 all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31].
                                 all: try treg.
                                 all: try (rewrite mul32_shr31 by lia; reflexivity).
                                 all: try (rewrite (shl_val curr) by lia; f_equal; lia).
                                 all: try (rewrite (mask_sum2 (len - root) used) by lia; reflexivity).
                                 all: try itm_close. all: apply (Z.lt_irrefl 0). } } } } } } }
                   { zs. zs. rewrite sllw_1 by lia. zs. zs.
                     rewrite it_subtable_curr_eq by lia.
                     pose proof (curr_rec_bound cnt root max 16 (len - root) (2 ^ (len - root)) ltac:(lia) ltac:(lia) ltac:(lia)) as CB.
                     pose proof (pow2_le15 (len - root) ltac:(lia)) as Plr.
                     eapply evt_cut.
                     { eapply (itab_left 16 X root max cnt wk tb _ len root (2 ^ (len - root))); [unfold PC_IT_LEFT; itl_close| reflexivity| reflexivity| reflexivity| reflexivity| exact XO'| lia| lia| lia| (pose proof (pow2_le15 len ltac:(lia)); split; [lia | apply Z.pow_le_mono_r; lia])| exact TYC| exact LC| lia]. }
                     cbv beta. intros ms1 (x6' & x16' & x18' & HL1). cbv zeta in HL1.
                     clear dependent m. itl_open HL1.
                     set (c := fst (curr_rec cnt root max 16 (len - root) (2 ^ (len - root)))) in *.
                     unfold PC_IT_USED at 1. repeat zs. br_cases K10.
                   { apply evt_done. unfold used_post. cbv zeta. cbv beta. 
                     rewrite (mask_ones_sum c used) in K10 by lia.
                     assert (Hu : it_not_enough (tx_ty X) (used + 2 ^ c) = true) by (apply ne_of_lor; [apply Z.add_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia] | exact K10]).
                     rewrite Hu. cbv iota. eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close | reflexivity]. }
                   { 
                     assert (Hu0 : 0 <= used + 2 ^ c) by (apply Z.add_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
                     assert (HLk : tx_ty X = LENS -> used + 2 ^ c < 853).
                     { intros HT. rewrite HT in K10. cbn [ity_code] in K10. rewrite (mask_ones_sum c used) in K10 by lia.
                       destruct (Z.ltb_spec0 (used + 2 ^ c) 853) as [H | H]; [exact H | exfalso].
                       apply K10. replace (used + 2 ^ c <? 853) with false by (symmetry; apply Z.ltb_nlt; lia).
                       vm_compute; try reflexivity. }
                     drop_neq. repeat zs. br_cases K11.
                     + rewrite (mask_ones_sum c used) in K11 by lia.
                       apply evt_done. unfold used_post. cbv zeta. cbv beta.
                       rewrite (proj1 (k11_iff (tx_ty X) _ Hu0 HLk) K11). cbv iota.
                       eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close | reflexivity].
                     + pose proof (isA_munch (tx_m0 X) m _ _ _ (ist_A _ _ _ IST0) MU WM ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])) as GA.
                       unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
                       pose proof (pow2_le15 root ltac:(lia)) as P15.
                       assert (Lm0 : 0 <= Z.land huff (2 ^ root - 1)) by (apply Z.land_nonneg; right; lia).
                       assert (Lm1 : Z.land huff (2 ^ root - 1) < 65536) by (pose proof (land_le_r huff (2 ^ root - 1) ltac:(lia)); lia).
                       assert (MA16 : il_As (tx_L X) mod 16 = 0) by (unfold ilay_ok, blk_ok in LAY; destruct LAY as [[_ [M _]] _]; exact M).
       pose proof (rw_cells_read_sub m (il_As (tx_L X)) _ 160 (C8 (wz (il_As (tx_L X) + 1384 + 4 * tx_table X))) 0 8 (wa (il_As (tx_L X) + 160)) GA eq_refl ltac:(cbn; trivial) ltac:(cbn; lia) ltac:(f_equal; lia)) as RD8.
                       repeat zs. br_cases K12.
                       { exfalso.
                         exact (trap_ones7 (il_As (tx_L X) + 1384 + 4 * tx_table X) _ ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) K12). }
                       { repeat zs. br_cases K13.
                         { exfalso. exact (trap_ones6 (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land huff (2 ^ root - 1) ≪ 2) ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) (zero_test (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land (il_As (tx_L X) + 1384 + 4 * tx_table X + (Z.land huff (2 ^ root - 1) ≪ 2)) 18446744073709551615) ltac:(lia) ltac:(apply Z.land_nonneg; right; lia) K13)). }
                         { repeat zs. br_cases K14.
                           { exfalso. lia. }
                           { repeat zs. br_cases K15.
                             { exfalso. apply K15. exact (trap_odd (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land huff (2 ^ root - 1) ≪ 2) ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) ltac:(lia) (shl2_even _ Lm0)). }
                             { rewrite (mask_ones_sum c used) in K11 by lia.
                               assert (Hne : it_not_enough (tx_ty X) (used + 2 ^ c) = false).
                               { destruct (it_not_enough (tx_ty X) (used + 2 ^ c)) eqn:Eq; [| reflexivity].
                                 exfalso. exact (proj2 (k11_iff (tx_ty X) _ Hu0 HLk) Eq K11). }

                               pose proof (SUBOK ltac:(rewrite it_subtable_curr_eq by lia; exact Hne)) as ENT0.
                               clear SUBOK HLk. drop_neq.
                               repeat zs. rewrite Z.shiftl_mul_pow2 by lia.
                               set (idx := tx_table X + Z.land huff (2 ^ root - 1)) in *.
                               set (A := il_As (tx_L X) + 1384) in *.
                               pose proof (TYT idx) as Rc0. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
                               pose proof (u32arr_store_ok_part m A (av32 tb 1444) idx 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
                               zstep.
                               lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
                                 let E := addr_expr a0 in
                                 pose proof (av32_put_b0 m0 A tb 1444 idx w c Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
                                 replace (A + 4 * idx) with E in Gc' by lia end.
                               clear Gc L32. store_done. rename Gc' into Gc.
                               repeat zs. br_cases K17.
                               { exfalso. lia. }
                               { repeat zs.
                                 pose proof (av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)) as L32.
                                 pose proof (put_b0_range (arr_get tb idx) c Rc0) as Rc1.
                                 pose proof (u32arr_store_ok_part _ A _ idx 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK2.
                                 zstep.
                                 lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
                                   let E := addr_expr a0 in
                                   pose proof (av32_put_b1 m0 A tb 1444 idx _ w root Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc2;
                                   replace (A + 4 * idx + 1) with E in Gc2 by lia end.
                                 clear Gc L32. store_done. rename Gc2 into Gc.
                                 pose proof (put_b1_range _ root Rc1) as Rc2.
                                 pose proof (av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)) as L32b.
                                 pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK3.
                                 rewrite (sh_val A next (tx_table X) curr) by lia.
                                 zstep.
                                 lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
                                   let E := addr_expr a0 in
                                   pose proof (av32_put_h1 m0 A tb 1444 idx _ w (next + 2 ^ curr - tx_table X) Gc ltac:(lia) ltac:(lia) Rc2 ltac:(rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 281474976710656; reflexivity)) as Gc3;
                                   replace (A + 4 * idx + 2) with E in Gc3 by lia end.
                                 clear Gc L32b. store_done. rename Gc3 into Gc. repeat zs. rewrite put3_pack in Gc.
                                 br_cases K18.
                                 { exfalso. unfold notw in K18. rewrite mul32_shr31 in K18 by lia. rewrite land_ones64 in K18 by lia. lia. }
                                 apply evt_done. unfold used_post. cbv zeta. cbv beta. rewrite Hne. cbv iota. do 8 eexists. unfold PC_IT_TRIP.
                                 eapply ITL_intro'.
                                 all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31].
                                 all: try treg.
                                 all: try (rewrite mul32_shr31 by lia; reflexivity).
                                 all: try (rewrite (shl_val curr) by lia; f_equal; lia).
                                 all: try (rewrite (mask_sum2 c used) by lia; reflexivity).
                                 all: try itm_close. all: apply (Z.lt_irrefl 0). } } } } } } } } }
      * repeat zs. br_cases K5.
        -- exfalso. lia.
        -- repeat zs. br_cases K6.
           ++ exfalso. exact (trap_ones6 _ _ PA PB (shr_mask_nonneg _) (shr_mask_bound _) K6).
           ++ repeat zs. br_cases K7.
              { exfalso. exact (trap_ones7 _ _ PA PB (shr_mask_nonneg _) (shr_mask_bound _) K7). }
              { repeat zs. br_cases K8.
                 { exfalso. lia. }
                 { repeat zs. cbn [negb]. br_cases K9.
                   { assert (Hd0 : drop = root) by (destruct DR as [D0|D0]; [exfalso; subst drop; first [apply K4; reflexivity | apply K4; vm_compute; reflexivity | (revert K4; vm_compute; intro H; apply H; reflexivity) | (revert K4; vm_compute; tauto) | (revert K4; cbn; lia)] | exact D0]).
                     rewrite Hd0 in *. clear Hd0 DR.
                   rewrite it_subtable_curr_eq by lia. cbn [curr_rec]. rewrite curr_step_small' by lia. replace (len - root + root <? max) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst]. repeat zs. br_cases K10.
                   { apply evt_done. unfold used_post. cbv zeta. cbv beta. 
                     rewrite (mask_ones_sum (len - root) used) in K10 by lia.
                     assert (Hu : it_not_enough (tx_ty X) (used + 2 ^ (len - root)) = true) by (apply ne_of_lor; [apply Z.add_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia] | exact K10]).
                     rewrite Hu. cbv iota. eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close | reflexivity]. }
                   { 
                     assert (Hu0 : 0 <= used + 2 ^ (len - root)) by (apply Z.add_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
                     assert (HLk : tx_ty X = LENS -> used + 2 ^ (len - root) < 853).
                     { intros HT. rewrite HT in K10. cbn [ity_code] in K10. rewrite (mask_ones_sum (len - root) used) in K10 by lia.
                       destruct (Z.ltb_spec0 (used + 2 ^ (len - root)) 853) as [H | H]; [exact H | exfalso].
                       apply K10. replace (used + 2 ^ (len - root) <? 853) with false by (symmetry; apply Z.ltb_nlt; lia).
                       vm_compute; try reflexivity. }
                     drop_neq. repeat zs. br_cases K11.
                     + rewrite (mask_ones_sum (len - root) used) in K11 by lia.
                       apply evt_done. unfold used_post. cbv zeta. cbv beta.
                       rewrite (proj1 (k11_iff (tx_ty X) _ Hu0 HLk) K11). cbv iota.
                       eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close | reflexivity].
                     + pose proof (isA_munch (tx_m0 X) m _ _ _ (ist_A _ _ _ IST0) MU WM ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])) as GA.
                       unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
                       pose proof (pow2_le15 root ltac:(lia)) as P15.
                       assert (Lm0 : 0 <= Z.land huff (2 ^ root - 1)) by (apply Z.land_nonneg; right; lia).
                       assert (Lm1 : Z.land huff (2 ^ root - 1) < 65536) by (pose proof (land_le_r huff (2 ^ root - 1) ltac:(lia)); lia).
                       assert (MA16 : il_As (tx_L X) mod 16 = 0) by (unfold ilay_ok, blk_ok in LAY; destruct LAY as [[_ [M _]] _]; exact M).
       pose proof (rw_cells_read_sub m (il_As (tx_L X)) _ 160 (C8 (wz (il_As (tx_L X) + 1384 + 4 * tx_table X))) 0 8 (wa (il_As (tx_L X) + 160)) GA eq_refl ltac:(cbn; trivial) ltac:(cbn; lia) ltac:(f_equal; lia)) as RD8.
                       repeat zs. br_cases K12.
                       { exfalso.
                         exact (trap_ones7 (il_As (tx_L X) + 1384 + 4 * tx_table X) _ ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) K12). }
                       { repeat zs. br_cases K13.
                         { exfalso. exact (trap_ones6 (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land huff (2 ^ root - 1) ≪ 2) ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) (zero_test (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land (il_As (tx_L X) + 1384 + 4 * tx_table X + (Z.land huff (2 ^ root - 1) ≪ 2)) 18446744073709551615) ltac:(lia) ltac:(apply Z.land_nonneg; right; lia) K13)). }
                         { repeat zs. br_cases K14.
                           { exfalso. lia. }
                           { repeat zs. br_cases K15.
                             { exfalso. apply K15. exact (trap_odd (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land huff (2 ^ root - 1) ≪ 2) ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) ltac:(lia) (shl2_even _ Lm0)). }
                             { rewrite (mask_ones_sum (len - root) used) in K11 by lia.
                               assert (Hne : it_not_enough (tx_ty X) (used + 2 ^ (len - root)) = false).
                               { destruct (it_not_enough (tx_ty X) (used + 2 ^ (len - root))) eqn:Eq; [| reflexivity].
                                 exfalso. exact (proj2 (k11_iff (tx_ty X) _ Hu0 HLk) Eq K11). }

                               pose proof (SUBOK ltac:(rewrite it_subtable_curr_eq by lia; cbn [curr_rec]; rewrite curr_step_small' by lia; replace (len - root + root <? max) with false by (symmetry; apply Z.ltb_ge; lia); cbn [fst]; exact Hne)) as ENT0.
                               clear SUBOK HLk. drop_neq.
                               repeat zs. rewrite Z.shiftl_mul_pow2 by lia.
                               set (idx := tx_table X + Z.land huff (2 ^ root - 1)) in *.
                               set (A := il_As (tx_L X) + 1384) in *.
                               pose proof (TYT idx) as Rc0. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
                               pose proof (u32arr_store_ok_part m A (av32 tb 1444) idx 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
                               zstep.
                               lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
                                 let E := addr_expr a0 in
                                 pose proof (av32_put_b0 m0 A tb 1444 idx w (len - root) Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
                                 replace (A + 4 * idx) with E in Gc' by lia end.
                               clear Gc L32. store_done. rename Gc' into Gc.
                               repeat zs. br_cases K17.
                               { exfalso. lia. }
                               { repeat zs.
                                 pose proof (av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) (len - root))) 1444 ltac:(lia)) as L32.
                                 pose proof (put_b0_range (arr_get tb idx) (len - root) Rc0) as Rc1.
                                 pose proof (u32arr_store_ok_part _ A _ idx 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK2.
                                 zstep.
                                 lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
                                   let E := addr_expr a0 in
                                   pose proof (av32_put_b1 m0 A tb 1444 idx _ w root Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc2;
                                   replace (A + 4 * idx + 1) with E in Gc2 by lia end.
                                 clear Gc L32. store_done. rename Gc2 into Gc.
                                 pose proof (put_b1_range _ root Rc1) as Rc2.
                                 pose proof (av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) (len - root)) root)) 1444 ltac:(lia)) as L32b.
                                 pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK3.
                                 rewrite (sh_val A next (tx_table X) curr) by lia.
                                 zstep.
                                 lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
                                   let E := addr_expr a0 in
                                   pose proof (av32_put_h1 m0 A tb 1444 idx _ w (next + 2 ^ curr - tx_table X) Gc ltac:(lia) ltac:(lia) Rc2 ltac:(rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 281474976710656; reflexivity)) as Gc3;
                                   replace (A + 4 * idx + 2) with E in Gc3 by lia end.
                                 clear Gc L32b. store_done. rename Gc3 into Gc. repeat zs. rewrite put3_pack in Gc.
                                 br_cases K18.
                                 { exfalso. unfold notw in K18. rewrite mul32_shr31 in K18 by lia. rewrite land_ones64 in K18 by lia. lia. }
                                 apply evt_done. unfold used_post. cbv zeta. cbv beta. rewrite Hne. cbv iota. do 8 eexists. unfold PC_IT_TRIP.
                                 eapply ITL_intro'.
                                 all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31].
                                 all: try treg.
                                 all: try (rewrite mul32_shr31 by lia; reflexivity).
                                 all: try (rewrite (shl_val curr) by lia; f_equal; lia).
                                 all: try (rewrite (mask_sum2 (len - root) used) by lia; reflexivity).
                                 all: try itm_close. all: apply (Z.lt_irrefl 0). } } } } } } }
                   { assert (Hd0 : drop = root) by (destruct DR as [D0|D0]; [exfalso; subst drop; first [apply K4; reflexivity | apply K4; vm_compute; reflexivity | (revert K4; vm_compute; intro H; apply H; reflexivity) | (revert K4; vm_compute; tauto) | (revert K4; cbn; lia)] | exact D0]).
                     rewrite Hd0 in *. clear Hd0 DR.
                     { zs. zs. rewrite sllw_1 by lia. zs. zs.
                     rewrite it_subtable_curr_eq by lia.
                     pose proof (curr_rec_bound cnt root max 16 (len - root) (2 ^ (len - root)) ltac:(lia) ltac:(lia) ltac:(lia)) as CB.
                     pose proof (pow2_le15 (len - root) ltac:(lia)) as Plr.
                     eapply evt_cut.
                     { eapply (itab_left 16 X root max cnt wk tb _ len root (2 ^ (len - root))); [unfold PC_IT_LEFT; itl_close| reflexivity| reflexivity| reflexivity| reflexivity| exact XO'| lia| lia| lia| (pose proof (pow2_le15 len ltac:(lia)); split; [lia | apply Z.pow_le_mono_r; lia])| exact TYC| exact LC| lia]. }
                     cbv beta. intros ms1 (x6' & x16' & x18' & HL1). cbv zeta in HL1.
                     clear dependent m. itl_open HL1.
                     set (c := fst (curr_rec cnt root max 16 (len - root) (2 ^ (len - root)))) in *.
                     unfold PC_IT_USED at 1. repeat zs. br_cases K10.
                   { apply evt_done. unfold used_post. cbv zeta. cbv beta. 
                     rewrite (mask_ones_sum c used) in K10 by lia.
                     assert (Hu : it_not_enough (tx_ty X) (used + 2 ^ c) = true) by (apply ne_of_lor; [apply Z.add_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia] | exact K10]).
                     rewrite Hu. cbv iota. eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close | reflexivity]. }
                   { 
                     assert (Hu0 : 0 <= used + 2 ^ c) by (apply Z.add_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
                     assert (HLk : tx_ty X = LENS -> used + 2 ^ c < 853).
                     { intros HT. rewrite HT in K10. cbn [ity_code] in K10. rewrite (mask_ones_sum c used) in K10 by lia.
                       destruct (Z.ltb_spec0 (used + 2 ^ c) 853) as [H | H]; [exact H | exfalso].
                       apply K10. replace (used + 2 ^ c <? 853) with false by (symmetry; apply Z.ltb_nlt; lia).
                       vm_compute; try reflexivity. }
                     drop_neq. repeat zs. br_cases K11.
                     + rewrite (mask_ones_sum c used) in K11 by lia.
                       apply evt_done. unfold used_post. cbv zeta. cbv beta.
                       rewrite (proj1 (k11_iff (tx_ty X) _ Hu0 HLk) K11). cbv iota.
                       eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close | reflexivity].
                     + pose proof (isA_munch (tx_m0 X) m _ _ _ (ist_A _ _ _ IST0) MU WM ltac:(cbn [disjoint_from]; split; [lia| split; [lia| exact I]])) as GA.
                       unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
                       pose proof (pow2_le15 root ltac:(lia)) as P15.
                       assert (Lm0 : 0 <= Z.land huff (2 ^ root - 1)) by (apply Z.land_nonneg; right; lia).
                       assert (Lm1 : Z.land huff (2 ^ root - 1) < 65536) by (pose proof (land_le_r huff (2 ^ root - 1) ltac:(lia)); lia).
                       assert (MA16 : il_As (tx_L X) mod 16 = 0) by (unfold ilay_ok, blk_ok in LAY; destruct LAY as [[_ [M _]] _]; exact M).
       pose proof (rw_cells_read_sub m (il_As (tx_L X)) _ 160 (C8 (wz (il_As (tx_L X) + 1384 + 4 * tx_table X))) 0 8 (wa (il_As (tx_L X) + 160)) GA eq_refl ltac:(cbn; trivial) ltac:(cbn; lia) ltac:(f_equal; lia)) as RD8.
                       repeat zs. br_cases K12.
                       { exfalso.
                         exact (trap_ones7 (il_As (tx_L X) + 1384 + 4 * tx_table X) _ ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) K12). }
                       { repeat zs. br_cases K13.
                         { exfalso. exact (trap_ones6 (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land huff (2 ^ root - 1) ≪ 2) ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) (zero_test (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land (il_As (tx_L X) + 1384 + 4 * tx_table X + (Z.land huff (2 ^ root - 1) ≪ 2)) 18446744073709551615) ltac:(lia) ltac:(apply Z.land_nonneg; right; lia) K13)). }
                         { repeat zs. br_cases K14.
                           { exfalso. lia. }
                           { repeat zs. br_cases K15.
                             { exfalso. apply K15. exact (trap_odd (il_As (tx_L X) + 1384 + 4 * tx_table X) (Z.land huff (2 ^ root - 1) ≪ 2) ltac:(lia) ltac:(lia) (shl2_nonneg' _ Lm0) (proj2 (shl2_bound _ (conj Lm0 Lm1))) ltac:(lia) (shl2_even _ Lm0)). }
                             { rewrite (mask_ones_sum c used) in K11 by lia.
                               assert (Hne : it_not_enough (tx_ty X) (used + 2 ^ c) = false).
                               { destruct (it_not_enough (tx_ty X) (used + 2 ^ c)) eqn:Eq; [| reflexivity].
                                 exfalso. exact (proj2 (k11_iff (tx_ty X) _ Hu0 HLk) Eq K11). }

                               pose proof (SUBOK ltac:(rewrite it_subtable_curr_eq by lia; exact Hne)) as ENT0.
                               clear SUBOK HLk. drop_neq.
                               repeat zs. rewrite Z.shiftl_mul_pow2 by lia.
                               set (idx := tx_table X + Z.land huff (2 ^ root - 1)) in *.
                               set (A := il_As (tx_L X) + 1384) in *.
                               pose proof (TYT idx) as Rc0. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
                               pose proof (u32arr_store_ok_part m A (av32 tb 1444) idx 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
                               zstep.
                               lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
                                 let E := addr_expr a0 in
                                 pose proof (av32_put_b0 m0 A tb 1444 idx w c Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
                                 replace (A + 4 * idx) with E in Gc' by lia end.
                               clear Gc L32. store_done. rename Gc' into Gc.
                               repeat zs. br_cases K17.
                               { exfalso. lia. }
                               { repeat zs.
                                 pose proof (av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)) as L32.
                                 pose proof (put_b0_range (arr_get tb idx) c Rc0) as Rc1.
                                 pose proof (u32arr_store_ok_part _ A _ idx 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK2.
                                 zstep.
                                 lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
                                   let E := addr_expr a0 in
                                   pose proof (av32_put_b1 m0 A tb 1444 idx _ w root Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc2;
                                   replace (A + 4 * idx + 1) with E in Gc2 by lia end.
                                 clear Gc L32. store_done. rename Gc2 into Gc.
                                 pose proof (put_b1_range _ root Rc1) as Rc2.
                                 pose proof (av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)) as L32b.
                                 pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK3.
                                 rewrite (sh_val A next (tx_table X) curr) by lia.
                                 zstep.
                                 lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
                                   let E := addr_expr a0 in
                                   pose proof (av32_put_h1 m0 A tb 1444 idx _ w (next + 2 ^ curr - tx_table X) Gc ltac:(lia) ltac:(lia) Rc2 ltac:(rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 281474976710656; reflexivity)) as Gc3;
                                   replace (A + 4 * idx + 2) with E in Gc3 by lia end.
                                 clear Gc L32b. store_done. rename Gc3 into Gc. repeat zs. rewrite put3_pack in Gc.
                                 br_cases K18.
                                 { exfalso. unfold notw in K18. rewrite mul32_shr31 in K18 by lia. rewrite land_ones64 in K18 by lia. lia. }
                                 apply evt_done. unfold used_post. cbv zeta. cbv beta. rewrite Hne. cbv iota. do 8 eexists. unfold PC_IT_TRIP.
                                 eapply ITL_intro'.
                                 all: cbn [l1 l6 l7 l9 l16 l18 l19 l20 l21 l22 l23 l25 l26 l27 l28 l29 l30 l31].
                                 all: try treg.
                                 all: try (rewrite mul32_shr31 by lia; reflexivity).
                                 all: try (rewrite (shl_val curr) by lia; f_equal; lia).
                                 all: try (rewrite (mask_sum2 c used) by lia; reflexivity).
                                 all: try itm_close. all: apply (Z.lt_irrefl 0). } } } } } } } } } }
Qed.
