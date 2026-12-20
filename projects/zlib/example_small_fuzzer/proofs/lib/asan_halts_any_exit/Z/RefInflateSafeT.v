(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeH.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 8 of its 410 lines of code are new or changed and 3252 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require ItProof.


From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Inflate.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.InflateArms.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require RefInflateSafeD.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.RefInflateSafeD.InftreesCoverage.
Import OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z.ItProof.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateSafeT () := "I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C56Stdlib6ZArith6BinInt1Z2ltC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts6lneedgC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts6T_rootI47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums8positive01C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts<lneedg_rangeC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts6rneedgC56Stdlib6ZArith6BinInt1Z;lt_ge_casesC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState9code_bitsI47Corelib4Init5Logic2or00C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts>rep_root_applyC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts9root_cellC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts:ridx_rangeC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeD8is_linkbC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState7code_opC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8code_valC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic2ex00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeD@InftreesCoverage5nsymsC47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeD@InftreesCoverage9sym_entryC47Corelib4Init9Datatypes3sndK46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega3Op201K46Stdlib9micromega5Tauto8GFormula0:K46Stdlib9micromega5Tauto8GFormula01K46Stdlib9micromega5Tauto4kind02C47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3divC47Corelib4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts=same_root_idxC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT<subidx_rangeC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC47Corelib4Init5Logic9False_indC:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts8sub_cellI47Corelib4Init5Logic5False00C:9OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts9T_rep_subK46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr04C47Corelib4Init5Logic6eq_symC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT:subidx_modC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT:tblb_soundK99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8codetype02C99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z6ZIface7arr_getC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z<InflateState8lenfix_aC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeD4tblb".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).





Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pow2_le : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.
Lemma pow2_lt : forall a b, 0 <= a < b -> 2 ^ a < 2 ^ b.
Proof. intros. apply Z.pow_lt_mono_r; lia. Qed.
Lemma pow2_divide : forall a b, 0 <= a <= b -> (2 ^ a | 2 ^ b).
Proof.
  intros a b H. exists (2 ^ (b - a)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma code_op_nonneg : forall e, 0 <= code_op e.
Proof. intros e. unfold code_op. apply Z.land_nonneg. right. lia. Qed.
Lemma code_bits_nonneg : forall e, 0 <= code_bits e.
Proof. intros e. unfold code_bits. apply Z.land_nonneg. right. lia. Qed.
Lemma code_val_nonneg : forall e, 0 <= code_val e.
Proof. intros e. unfold code_val. apply Z.land_nonneg. right. lia. Qed.


Lemma mod_down : forall a b x y, 0 <= a <= b -> x mod 2 ^ b = y mod 2 ^ b -> x mod 2 ^ a = y mod 2 ^ a.
Proof.
  intros a b x y Hab H.
  rewrite <- (Z.mod_mod_divide x (2 ^ b) (2 ^ a)) by (apply pow2_divide; lia).
  rewrite <- (Z.mod_mod_divide y (2 ^ b) (2 ^ a)) by (apply pow2_divide; lia).
  rewrite H. reflexivity.
Qed.

Lemma mod_small_iff : forall x n, 0 <= n -> 0 <= x < 2 ^ n -> x mod 2 ^ n = x.
Proof. intros. apply Z.mod_small. lia. Qed.


Lemma subidx_range : forall h r o, 0 <= r -> 0 <= o -> 0 <= h mod 2 ^ (r + o) / 2 ^ r < 2 ^ o.
Proof.
  intros h r o Hr Ho. pose proof (pow2_pos r Hr). pose proof (pow2_pos o Ho).
  pose proof (Z.mod_pos_bound h (2 ^ (r + o)) ltac:(apply pow2_pos; lia)) as Hm.
  set (M := h mod 2 ^ (r + o)) in *. clearbody M.
  rewrite Z.pow_add_r in Hm by lia. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [lia|]. lia.
Qed.


Lemma subidx_mod : forall h h' r o a b, 0 <= r -> 0 <= o -> 0 <= a -> r + a <= b ->
  h' mod 2 ^ b = h mod 2 ^ b ->
  (h' mod 2 ^ (r + o) / 2 ^ r) mod 2 ^ a = (h mod 2 ^ (r + o) / 2 ^ r) mod 2 ^ a.
Proof.
  intros h h' r o a b Hr Ho Ha Hb E.
  apply Z.bits_inj'. intros i Hi.
  rewrite !Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec i a); [|reflexivity]. cbn [andb].
  rewrite !Z.div_pow2_bits by lia.
  rewrite !Z.testbit_mod_pow2 by lia.
  destruct (Z.ltb_spec (i + r) (r + o)); cbn [andb]; [|reflexivity].
  apply (f_equal (fun z => Z.testbit z (i + r))) in E. rewrite !Z.testbit_mod_pow2 in E by lia.
  replace (i + r <? b) with true in E by (symmetry; apply Z.ltb_lt; lia). exact E.
Qed.


Lemma mod_high : forall h b n, 0 <= h < 2 ^ b -> 0 <= b <= n -> h mod 2 ^ n = h.
Proof.
  intros h b n Hh Hbn. apply Z.mod_small. split; [lia|].
  eapply Z.lt_le_trans; [apply (proj2 Hh)|]. apply pow2_le. lia.
Qed.

Lemma cl_ext_nonneg : forall v, 0 <= cl_ext v <= 7.
Proof. intros v. unfold cl_ext. repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. Qed.


Lemma land240_small : forall op, 0 <= op <= 15 -> Z.land op 240 = 0.
Proof.
  intros op H. destruct op as [|p|p]; [reflexivity| |lia].
  do 4 (destruct p as [p|p|]; [| |reflexivity]); cbn in H; lia.
Qed.

Lemma sym_entry_not_link : forall ty s, 0 <= s < nsyms ty -> ~ (1 <= fst (sym_entry ty s) <= 15).
Proof.
  intros ty s Hs H. destruct (sym_entry_nolink ty s Hs) as [E|E]; [lia|].
  unfold may_link_op in E. rewrite (land240_small (fst (sym_entry ty s)) ltac:(lia)) in E. cbn in E. discriminate E.
Qed.

Lemma is_linkb_true : forall e, is_linkb e = true <-> 1 <= code_op e <= 15.
Proof. intros e. unfold is_linkb. rewrite Bool.andb_true_iff, !Z.leb_le. tauto. Qed.
Lemma is_linkb_false : forall e, is_linkb e = false <-> ~ (1 <= code_op e <= 15).
Proof. intros e. rewrite <- is_linkb_true. destruct (is_linkb e); split; congruence. Qed.





Section TBLfacts.
  Variable ty : codetype.
Variable get : Z -> Z.
Variable root : Z.
Variable used : Z.
  Hypothesis HT : TBLg ty get root used.

  Lemma T_root : 1 <= root <= 15. Proof. exact (proj1 HT). Qed.
  Lemma T_used : 2 ^ root <= used. Proof. exact (proj1 (proj2 HT)). Qed.
  Lemma T_shape : forall x, 0 <= x < used -> cell_ok ty root used x (get x).
  Proof. exact (proj1 (proj2 (proj2 HT))). Qed.
  Lemma T_rep_root : rep_root get root. Proof. exact (proj1 (proj2 (proj2 (proj2 HT)))). Qed.
  Lemma T_rep_sub : rep_sub get root. Proof. exact (proj2 (proj2 (proj2 (proj2 HT)))). Qed.

  Lemma pow_root_pos : 0 < 2 ^ root. Proof. apply pow2_pos. pose proof T_root. lia. Qed.

  
  Lemma root_cell : forall x, 0 <= x < 2 ^ root ->
    1 <= code_bits (get x) <= 15
    /\ (is_linkb (get x) = true ->
        code_bits (get x) = root /\ 1 <= code_op (get x) <= 15 - root
        /\ 2 ^ root <= code_val (get x) /\ code_val (get x) + 2 ^ code_op (get x) <= used)
    /\ (is_linkb (get x) = false ->
        code_bits (get x) <= root
        /\ ((exists s, 0 <= s < nsyms ty /\ code_op (get x) = fst (sym_entry ty s) /\ code_val (get x) = snd (sym_entry ty s))
            \/ code_op (get x) = 64)).
  Proof.
    intros x Hx. pose proof T_root as HR. pose proof T_used as HU.
    destruct (T_shape x ltac:(lia)) as [[(s & len & Hs & Hlen & Hop & Hval & [[Hx1 [Hl1 Hb1]]|[Hx2 _]])|[(Hx1 & Hb & Hop & Hv1 & Hv2)|(Hop & Hb & Hv & Hr1)]]|[Hop [[Hx1 Hb]|[Hx2 Hb]]]].
    - 
      pose proof (sym_entry_not_link ty s Hs) as NL. rewrite <- Hop in NL.
      split; [lia|]. split.
      + intros L. apply is_linkb_true in L. exfalso. exact (NL L).
      + intros _. split; [lia|]. left. exists s. repeat split; try assumption; lia.
    - exfalso. lia.
    - 
      split; [lia|]. split.
      + intros _. repeat split; lia.
      + intros L. apply is_linkb_false in L. exfalso. apply L. lia.
    - 
      split; [lia|]. split.
      + intros L. apply is_linkb_true in L. lia.
      + intros _. split; [lia|]. right. exact Hop.
    - 
      split; [lia|]. split.
      + intros L. apply is_linkb_true in L. lia.
      + intros _. split; [lia|]. right. exact Hop.
    - exfalso. lia.
  Qed.

  
  Lemma sub_cell : forall x y, 0 <= x < 2 ^ root -> is_linkb (get x) = true ->
    0 <= y < 2 ^ code_op (get x) ->
    1 <= code_bits (get (code_val (get x) + y)) <= 15 - root
    /\ is_linkb (get (code_val (get x) + y)) = false
    /\ ((exists s, 0 <= s < nsyms ty
                  /\ code_op (get (code_val (get x) + y)) = fst (sym_entry ty s)
                  /\ code_val (get (code_val (get x) + y)) = snd (sym_entry ty s))
        \/ code_op (get (code_val (get x) + y)) = 64).
  Proof.
    intros x y Hx HL Hy. pose proof T_root as HR.
    destruct (root_cell x Hx) as (_ & RL & _). destruct (RL HL) as (Hb & Hop & Hv1 & Hv2).
    set (x' := code_val (get x) + y).
    assert (Hx' : 2 ^ root <= x' < used) by (subst x'; lia).
    pose proof pow_root_pos.
    destruct (T_shape x' ltac:(lia)) as [[(s & len & Hs & Hlen & Hop' & Hval' & [[Hx1 _]|[Hx2 [Hl2 Hb2]]])|[(Hx1 & _)|(Hop' & Hb' & Hv' & Hr1)]]|[Hop' [[Hx1 Hb']|[Hx2 Hb']]]].
    - exfalso. lia.
    - pose proof (sym_entry_not_link ty s Hs) as NL. rewrite <- Hop' in NL.
      split; [lia|]. split; [apply is_linkb_false; exact NL|]. left. exists s. repeat split; try assumption; lia.
    - exfalso. lia.
    - split; [lia|]. split; [apply is_linkb_false; lia|]. right. exact Hop'.
    - exfalso. lia.
    - split; [lia|]. split; [apply is_linkb_false; lia|]. right. exact Hop'.
  Qed.

  
  Definition rneedg (h : Z) : Z := code_bits (get (h mod 2 ^ root)).
  Definition lneedg (h : Z) : Z :=
    let e := get (h mod 2 ^ root) in
    if is_linkb e
    then code_bits e + code_bits (get (code_val e + h mod 2 ^ (code_bits e + code_op e) / 2 ^ code_bits e))
    else code_bits e.
  Definition cneedg (h : Z) : Z :=
    let e := get (h mod 2 ^ root) in code_bits e + cl_ext (code_val e).

  Lemma ridx_range : forall h, 0 <= h mod 2 ^ root < 2 ^ root.
  Proof. intros h. apply Z.mod_pos_bound. apply pow_root_pos. Qed.

  Lemma rneedg_range : forall h, 1 <= rneedg h <= 15.
  Proof. intros h. unfold rneedg. exact (proj1 (root_cell _ (ridx_range h))). Qed.

  Lemma lneedg_range : forall h, 1 <= lneedg h <= 15 /\ rneedg h <= lneedg h.
  Proof.
    intros h. unfold lneedg, rneedg. pose proof T_root as HR.
    destruct (root_cell _ (ridx_range h)) as (Hb & RL & RN).
    destruct (is_linkb (get (h mod 2 ^ root))) eqn:L.
    - destruct (RL eq_refl) as (Hb2 & Hop & _).
      pose proof (sub_cell (h mod 2 ^ root) (h mod 2 ^ (code_bits (get (h mod 2 ^ root)) + code_op (get (h mod 2 ^ root))) / 2 ^ code_bits (get (h mod 2 ^ root)))
                    (ridx_range h) L ltac:(apply subidx_range; lia)) as (Hs & _). lia.
    - lia.
  Qed.

  Lemma cneedg_range : forall h, 1 <= cneedg h <= 22 /\ rneedg h <= cneedg h.
  Proof.
    intros h. unfold cneedg, rneedg. pose proof (rneedg_range h) as R. unfold rneedg in R.
    pose proof (cl_ext_nonneg (code_val (get (h mod 2 ^ root)))). lia.
  Qed.

  
  Lemma same_root_idx : forall h h' b, root <= b -> h' mod 2 ^ b = h mod 2 ^ b ->
    h' mod 2 ^ root = h mod 2 ^ root.
  Proof. intros h h' b Hb E. pose proof T_root. apply (mod_down root b); [lia|exact E]. Qed.

  Lemma rep_root_apply : forall h h' b, 0 <= b < root -> h' mod 2 ^ b = h mod 2 ^ b ->
    code_bits (get (h' mod 2 ^ root)) <= b -> get (h mod 2 ^ root) = get (h' mod 2 ^ root).
  Proof.
    intros h h' b Hb E Hle. pose proof T_root as HR.
    destruct (root_cell _ (ridx_range h')) as (Hb' & RL & RN).
    assert (NL : is_linkb (get (h' mod 2 ^ root)) = false).
    { destruct (is_linkb (get (h' mod 2 ^ root))) eqn:L; [|reflexivity]. destruct (RL eq_refl) as (X & _). lia. }
    apply (T_rep_root (h' mod 2 ^ root) (h mod 2 ^ root) (ridx_range h') (ridx_range h) ltac:(lia)).
    set (c := code_bits (get (h' mod 2 ^ root))) in *.
    rewrite !Z.mod_mod_divide by (apply pow2_divide; lia).
    apply (mod_down c b); [lia|]. symmetry. exact E.
  Qed.

  Lemma rneedg_mono : forall h h' b, 0 <= b -> h' mod 2 ^ b = h mod 2 ^ b ->
    b < rneedg h -> b < rneedg h'.
  Proof.
    intros h h' b Hb E Hn. unfold rneedg in *.
    destruct (Z.lt_ge_cases b (code_bits (get (h' mod 2 ^ root)))) as [X|X]; [exact X|]. exfalso.
    destruct (Z.lt_ge_cases b root) as [Br|Br].
    - rewrite (rep_root_apply h h' b ltac:(lia) E X) in Hn. lia.
    - rewrite (same_root_idx h h' b Br E) in X. lia.
  Qed.

  Lemma cneedg_mono : forall h h' b, 0 <= b -> h' mod 2 ^ b = h mod 2 ^ b ->
    b < cneedg h -> b < cneedg h'.
  Proof.
    intros h h' b Hb E Hn. unfold cneedg in *.
    pose proof (cl_ext_nonneg (code_val (get (h' mod 2 ^ root)))).
    destruct (Z.lt_ge_cases b (code_bits (get (h' mod 2 ^ root)))) as [X|X]; [lia|].
    destruct (Z.lt_ge_cases b root) as [Br|Br].
    - rewrite (rep_root_apply h h' b ltac:(lia) E X) in Hn. exact Hn.
    - rewrite (same_root_idx h h' b Br E) in *. exact Hn.
  Qed.

  Lemma lneedg_mono : forall h h' b, 0 <= b -> h' mod 2 ^ b = h mod 2 ^ b ->
    b < lneedg h -> b < lneedg h'.
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefInflateSafeT ()) [] "p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q10Q10g000NS11g000jS12f0O2S13g001HS14Q10g001bS15f2g002BS16g002_S17g003=S18g003bS19O1O1S1:f1O2S1;O2Q15f3Q1;O2O3g004GS1<f2g004cS1=f4O1O2g006Jg0081S1>Q11Q17Q19O1p,4rootO2Q11p,4rootQ17g008LS1?Q1?Q1?Q19O1O1S1@O1O1S1AO2S1BO2g0091f5O1Q1>Q1>Q11Q17Q19O1Q1=f5O1O2Q11Q1=f5O1Q1AO2O2Q11g00:^S1Cf5O1Q1=f5O1O2O2Q1>Q1>Q11Q17Q19O1Q1=f6O1O2Q11Q1=f6O1Q1AO2O2Q11Q1Cf6O1Q1=f6O1O2Q1<f6Q1=f7O1O2f0Q1>Q11Q17Q19O1Q1=f8O1O2Q11Q1=f8O1Q1AO2O2Q11Q1Cf9O1Q1=f9O1O2g00<ES1Df9g00<jS1Ep,3getQ15f:Q16Q1:p,4rootO2S1FO2O1O1S1GO2g00>HS1HQ1<f9Q1GO2Q11Q1Gf9O2O2Q1HQ1<f:Q1Ep,3getQ15f;Q1FO2O1O1S1IO2Q11Q1If:O2Q1<f;Q1=f<O1O2f0Q1<f;Q1Ep,3getQ15f<Q1FO2O1O1S1JO2g00>bS1Kf>Q16Q1:f<O2O2Q11Q12f>O2S1LQ11Q12Q16Q1:f=O2S1MO2Q11Q12Q15f@Q16Q1:f>O2S1NO2O2pB1000pB1000Q1Kf>Q1MO2Q1LQ11Q12Q1NO2Q11Q12Q15f@Q16Q1:f?O2S1OO2O2pB1000pB1000Q1Kf?Q1FO2Q11Q12f?O2Q11Q12Q1FO2S1PQ11Q12Q15fAQ1FO2S1QO2pB1000pB1000g00?SS1RQ1:p,4rootO2S1SQ1<Q12Q1:O2S1TQ11Q12p,4rootO2Q1<Q12Q1FO2pB1000pB1000S1UQ11Q12Q1:O2S1Vg00@;S1Wg00@WS1XQ1:p,4rootf1O3pB0000i202HapB0120S1YQ1VQ1WQ1PpB1000pB1120S1ZQ1RQ1:fAO2Q1TQ11Q12fBO2S1[Q1<Q12Q16Q1:fCO2O2pB1000pB1000Q1VQ1WQ1XQ1:fDf1O3pB0000pB0120Q1VQ1WQ11Q12Q16Q1:fDO2S1\O2pB1000pB1120p-0Q10Q10Q10Q10Q10Q10g00A;S1]g00A[S1^g00BGS1_g00C3S1`Q10g00C\S1aQ10g00DES1bQ1bQ1bQ1bg00DdS1cO1O1S1dO1S1eO1S1fO2Q1`Q10Q1aQ10Q1eO2S1gQ1aQ10Q1cO2S1hO3O3S1ig00ECS1jO2g00EoS1kQ1^O1O3g00FOS1lQ1^O1g00FoS1mQ10Q1mQ10g00GMS1nQ10O1f2g00GkS1oQ10f3O2S1pO4f1Q1mQ10Q1mQ10Q1oQ10f5O2S1qf6Q1nQ10O1O4f6Q1mQ10Q1oQ10f6O2S1rf4Q1nQ10O1O4O4O4g00HIS1sQ10O1g00HgS1tg00IKS1uQ10O1g00J6S1vg00JUS1wQ1wg00K5S1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xg00KUS1yQ1uQ10O1Q1vQ1wQ1wQ1xg00L9S1zQ10g00LdS1{Q10Q12O2S1|g00MGS1}Q1{Q10Q1:O2S1~O4g00MnS20O7S21g00NNS22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|g00O0S23g00OWS24Q10Q19O2S25O4Q20O7S26Q22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q1}Q24Q10Q1?Q18Q18Q19O1O1S27O1O2O4Q20O7O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ21Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23Q24Q10Q18Q1?Q19O1O1S28O2S29O4Q20O7Q22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q1}Q24Q10Q1?Q1?Q18Q19O1O1S2:O1S2;O2O4Q20O7S2<O8O8S2=Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q25Q1}Q24Q10Q1@O2S2>O4Q20O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q2>Q23Q24Q10Q18Q19O1O2S2?O4Q20O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xg00P:S2@Q1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1{Q10Q17Q19O1O2S2AQ23Q29O4Q20O7S2Bg00P^S2CQ1uQ10O1Q1vQ1wQ1wQ1xf8O6S2DO7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ26Q22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q25Q1}Q2?O4Q20O7S2EO8O8O8O8O8O8g00QBQ1uQ10O1Q1xO2S2Fg00QdS2Gf0f2g00RVS2Hg00S0S2Ig00SPS2JO2S2KQ14Q2Ig00T0f0f2O2Q2JO3dg00T\Q10Q12f1O3S2LO4S2Mi214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126i274__x4pB0127i284__x5pB0128i294__x6pB0129i2:4__p1pB012:p-0Q10Q10Q10Q10Q10Q10Q1TQ11Q12f1O2S2NQ1<Q12f6O2pB1000pB1000Q1TQ11Q12f4O2S2OQ1<Q12f8O2pB1000pB1000Q1<f2f5O2Q11f6f4O2Q1>Q11Q17Q19O1f6O2f:O2Q11Q12f5O2S2PQ1<f6f7O2pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129pB112:f0Q1BQ1FQ1\Q1Ep,3getQ15fEQ1FO2O1S2QO1p,4rootQ1=fEO1fDf2f4f8f;f@fCO=i2;7__arithpB212;i2<6__sat3pB212<i2=6__sat4pB212=i2>6__sat5pB212>i2?6__sat6pB212?i2@6__sat7pB212@i2A6__sat8pB212Ai2B6__sat9pB212Bi2C1XpB012Cf0O1Q11Q1Jf;O2Q1Df<p,4rootO2Q1HQ1<f<p,4rootO2Q11p,4rootf<O2O2Q1HQ1<f=p,4rootO2Q11p,4rootf=O2Q1<f>Q1=f?O1O2f0Q1<f>p,4rootO2g00U;fAf@f?Q1KfAQ1OO2Q11Q12fAO2S2RQ11Q12Q16Q1:f@O2S2SO2Q11Q12Q15fCQ16Q1:fAO2S2TO2O2pB1000pB1000Q1KfAQ2SO2Q2RQ11Q12Q2TO2Q11Q12Q15fCQ16Q1:fBO2O2O2pB1000pB1000Q1KfBQ1FO2Q1[Q1PQ11Q12Q15fDQ1FO2S2UO2pB1000pB1000Q1SQ1UQ1YQ1ZQ1RQ1:fDO2Q1TQ11Q12fEO2Q1<Q12Q16Q1:fFO2O2pB1000pB1000Q1VQ1WQ1XQ1:fGf1O3pB0000pB0120Q1VQ1WQ11Q12Q16Q1:fGO2O2pB1000pB1120Q10Q10Q1kQ1^O1Q1lQ1^O1Q1mQ10Q1oQ10f2O2S2Vf1Q1nQ10O1O4Q1sQ10O1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2EQ22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ26Q22Q1wO1Q2@Q1uQ10O1Q1vQ1wQ1wQ1xQ26Q2EO7O8O8Q2FQ2MpB2121pB2122pB2123pB0124pB0125Q10Q10Q1<f0f1O2Q2NQ1>Q11Q12f2O2Q1<f2f3O2O2pB1000pB1000pB1124pB1125f0p,4rootfGf8fFO4pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212Bf=f3O6Q14Q10p,3getQ1QO1S2Wp,3getQ15f@Q1FO2S2XO1O3g00VjS2YQ1Qg00XTS2ZfAO1O2Q1>Q1>Q11Q17Q19O1Q1EQ2WO1S2[O2Q11Q2[Q1AO2O2Q1>Q14Q2Ig00Z?S2\Q2WO1S2]Q2JO3Q1>Q14Q10Q1Ep,3getQ15fBQ1FO2S2^O1S2_O1S2`p,4rootO3Q1>Q1>Q11Q17Q19O1g00[_S2aQ2_O1S2bO2Q11Q2bg00];S2cQ1Ap,4rootO2S2dO2O2Q1>Q11Q1Fg00]XS2eQ2_O1S2fO2Q11g00_5S2gQ2fQ16Q1:Q2bO2O2p,4usedO2O2O2O2pB1000Q14Q2IQ2]g00_RS2hO3Q1>Q11Q2`p,4rootO2Q1Hg00`2S2iQ10Q10Q1>Q1>Q13Q1<f0g00`Lp,2tyO1O2O2S2jQ1>Q14Q10Q2ap,3getQ15fCQ1FO2S2kO1S2lO1S2mg00b:Q10Q10g00bWp,2tyf0O2S2nO3S2oO3Q14Q10Q2eQ2lO1S2pg00dIQ10Q10Q2nO3S2qO3O2O2i2D1spB012DO2Q14Q10Q2bQ17Q18Q18Q18Q18Q27O1O1S2rO1O1O1S2sO3O2O2pB1000O2O2Q1>Q1>Q11Q17Q19O1Q2`O2Q11Q2`Q1AO2O2Q1>Q14Q2IQ2\Q2_O1S2tQ2JO3Q1>Q14Q10Q1EQ2lO1S2up,4rootO3Q1>Q1>Q11Q17Q19O1Q2mO2Q11Q2mQ2dO2O2Q1>Q11Q1FQ2pO2Q11Q2gQ2pQ16Q1:Q2mO2O2p,4usedO2O2O2O2pB1000Q14Q2IQ2tQ2hO3Q1>Q11Q2up,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q2ap,3getQ2UO1S2vO1Q2oO3Q14Q10Q2eQ2vO1Q2qO3O2O2pB012DO2Q14Q10Q2mQ2sO3O2O2pB1000O2Q1<fBQ1=fCO1O2f0Q1>Q11Q17Q19O1Q1EQ2vO1S2wO2Q11Q2wQ1AO2O2Q1>Q14Q2IQ2\Q2QO1S2xQ2JO3Q1>Q14Q10Q1Ep,3getQ15fFQ1FO2O1S2yO1S2zp,4rootO3Q1>Q1>Q11Q17Q19O1Q2aQ2yO1S2{O2Q11Q2{Q2dO2O2Q1>Q11Q1FQ2eQ2yO1S2|O2Q11Q2gQ2|Q16Q1:Q2{O2O2p,4usedO2O2O2O2pB1000Q14Q2IQ2xQ2hO3Q1>Q11Q2zp,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q2ap,3getQ15fGQ1FO2O1S2}O1S2~Q2oO3Q14Q10Q2eQ2}O1S30Q2qO3O2O2pB012DO2Q14Q10Q2{Q2sO3O2O2pB1000O2Q1>Q14Q2IQ2\Q2yO1S31Q2JO3S32Q1>Q14Q10Q1EQ2}O1S33p,4rootO3Q1>Q1>Q11Q17Q19O1Q2~O2Q11Q2~Q2dO2O2Q1>Q11Q1FQ30O2Q11Q2gQ30Q16Q1:Q2~O2O2p,4usedO2O2O2O2pB1000Q14Q2IQ31Q2hO3S34Q1>Q11Q33p,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q2ap,3getQ15fHQ1FO2S35O1S36O1S37Q2oO3Q14Q10Q2eQ36O1S38Q2qO3O2O2pB012DO2Q14Q10Q2~Q2sO3O2O2pB1000Q1<fFQ1=fGO1O2f0Q14Q2IQ2\Q36O1S39Q2JO3Q1>Q14Q10Q1Ep,3getQ15fIQ1FO2O1S3:O1S3;p,4rootO3Q1>Q1>Q11Q17Q19O1Q2aQ3:O1S3<O2Q11Q3<Q2dO2O2Q1>Q11Q1FQ2eQ3:O1S3=O2Q11Q2gQ3=Q16Q1:Q3<O2O2p,4usedO2O2O2O2pB1000S3>Q14Q2IQ2\Q3:O1S3?Q2hO3Q1>Q11Q1Ep,3getQ15fJQ1FO2O1S3@O1S3Ap,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q2ap,3getQ15fKQ1FO2O1S3BO1S3CQ2oO3Q14Q10Q2eQ3BO1S3DQ2qO3O2O2pB012DO2Q14Q10Q2aQ3@O1S3EQ2sO3O2O2pB1000S3FQ2\Q3@O1S3GQ2IQ2HQ2If0O2S3HQ14Q2IQ2\Q3BO1S3If0O3Q2IQ14Q2IQ2\p,3getQ15fMQ1FO2O1S3JO1S3Kf0O3Q14Q2If1Q2JO3Q1>Q14Q10Q1Ep,3getQ15fOQ1FO2O1S3LO1S3Mp,4rootO3Q1>Q1>Q11Q17Q19O1Q2aQ3LO1S3NO2Q11Q3NQ2dO2O2Q1>Q11Q1FQ2eQ3LO1S3OO2Q11Q2gQ3OQ16Q1:Q3NO2O2p,4usedO2O2O2O2S3PpB1000Q14Q2If2Q2hO3Q1>Q11Q1Ep,3getQ15fPQ1FO2O1S3QO1S3Rp,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q2ap,3getQ15fQQ1FO2O1S3SO1S3TQ2oO3Q14Q10Q2eQ3SO1S3UQ2qO3O2O2pB012DO2Q14Q10Q2aQ3QO1S3VQ2sO3O2O2pB1000Q14Q2If3Q2hO3i2E2RNpB112Ei2F2RLpB112Fi2G1LpB112Gf1Q14Q2IQ2\p,3getQ15fLQ1FO2O1S3WO1S3XQ2JO3S3YQ14Q2IQ2JQ2JO3S3ZQ1>Q14Q10Q1Ep,3getQ15fNQ1FO2O1S3[O1S3\p,4rootO3Q1>Q1>Q11Q17Q19O1Q2aQ3[O1S3]O2Q11Q3]Q2dO2O2Q1>Q11Q1FQ2eQ3[O1S3^O2Q11Q2gQ3^Q16Q1:Q3]O2O2p,4usedO2O2O2O2S3_pB1000Q14Q2IQ2JQ2hO3S3`Q1>Q11Q3Mp,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q3VQ2oO3Q14Q10Q2eQ3QO1S3aQ2qO3O2O2pB012DO2Q14Q10Q3NQ2sO3O2O2S3bpB1000f1Q2KO1Q3PQ1>Q14Q10Q3Rp,4rootO3S3cQ1>Q1>Q11Q17Q19O1Q3VO2Q11Q3VQ2dO2O2Q1>Q11Q1FQ3aO2Q11Q2gQ3aQ16Q1:Q3VO2O2p,4usedO2O2O2S3dQ3`f0Q14Q10Q1Ep,3getQ15fRQ1FO2O1S3eO1p,4rootO3S3fQ1>Q1>Q11Q17Q19O1Q2ap,3getQ15fSQ1FO2O1S3gO1S3hO2Q11Q3hQ2dO2O2Q1>Q11Q1FQ2eQ3gO1S3iO2Q11Q2gQ3iQ16Q1:Q3hO2O2p,4usedO2O2O2Q1KfUQ16Q1:fSO2O2Q11Q12fUO2Q11Q12Q16Q1:fTO2O2Q11Q12Q15fWQ16Q1:fUO2O2O2pB1000pB1000Q1KfVQ1FO2Q11Q12fVO2Q1PQ11Q12Q15fXQ1FO2S3jO2pB1000pB1000Q1RQ1:Q2ap,3getQ15fVQ1FO2O1S3kO1S3lO2Q1TQ11Q12Q2ap,3getQ15fWQ1FO2O1S3mO1S3nO2Q1<Q12Q16Q1:Q2ap,3getQ3jO1O1S3oO2O2pB1000pB1000Q1VQ1WQ1XQ1:Q2ap,3getQ15fYQ1FO2O1S3pO1S3qf1O3pB0000pB0120Q1VQ1WQ11Q12Q16Q1:Q3qO2S3rO2pB1000pB1120Q1KfXQ16Q1:fWO2O2Q11Q12fXO2Q11Q12Q16Q1:fXO2O2Q11Q12Q15fZQ16Q1:fYO2O2O2pB1000pB1000Q1KfYQ1FO2Q11Q12fYO2Q1PQ11Q12Q15f[Q1FO2S3sO2pB1000pB1000Q1SQ1UQ1YQ1ZQ1RQ1:f[O2Q1TQ11Q12f\O2Q1<Q12Q16Q1:f]O2O2pB1000pB1000Q1VQ1WQ1XQ1:f^f1O3pB0000pB0120Q1VQ1WQ11Q12Q16Q1:f^O2S3tO2pB1000pB1120p-0p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q1]Q1^Q1_Q1`Q10g00dfS3uQ10g00eOQ10g00f0Q19O1O2S3vQ1aQ10Q1bQ1fO1O2S3wO3Q1`Q10Q1gQ1aQ10Q1dO2S3xO3O3Q1jO2Q1kQ1^O1O3Q1lQ1^O1Q1mQ10Q1mQ10Q1mQ10Q1mQ10Q1rf6Q1nQ10O1O4f6Q1nQ10O1O4f6Q1mQ10Q1oQ10f4O2f6Q1nQ10O1O4O4f1Q1mQ10Q2Vf6Q1mQ10Q1qf3Q1nQ10O1O4O4O4Q1sQ10O1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ21Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ26Q22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q1}Q24Q10Q2rO2O4Q20O7O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ21Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23Q24Q10Q2:O2S3yO4Q20O7S3zQ22Q1wO1Q2<O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q2>g00fNS3{Q3yO4Q20O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xg00g5Q1uQ10O1Q1vQ1wQ1wg00gYS3|Q1uQ10O1Q1vQ1wQ1wg00h=O5S3}Q3}O6Q22Q1wO1Q2@Q1uQ10O1Q1vQ1wQ1wQ1xQ2DQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q2AQ23Q24Q10Q18Q2:O1O2O4Q20O7S3~Q2CQ1uQ10O1Q1vQ1wQ1wQ1xf9O6O7Q2CQ1uQ10O1Q1vQ1wQ1wQ1xf:O6S40O7O7O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q25Q1}Q3yO4Q20O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q2>Q23Q25O4Q20O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q2AQ23Q3yO4Q20O7S41Q2CQ1uQ10O1Q1vQ1wQ1wQ1xf;O6S42O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ26Q22Q1wO1Q2CQ1uQ10O1Q1vQ1wQ1wQ1xf<O6S43O8O8O8O8O8O8O8O8Q2FQ2MpB2121pB2122pB2123pB0124pB0125pB0126pB0127pB0128pB0129pB012:i2H4__p2pB012Hi2I4__p3pB012Ii2J4__p4pB012Ji2K4__p5pB012Kp-0p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q1TQ2NQ1<Q12f7O2S44pB1000pB1000Q1TQ11Q12f3O2S45Q44pB1000pB1000Q14Q10f4f3O3Q3ZQ1>f:Q1>Q1>Q11Q17Q19O1f7O2S46f;O2f<O2O2pB1000Q1<f4f5O2Q11f7f5O2Q1>Q46f?O2Q11Q12f7O2fBpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129pB112:pB112HpB112IpB112JpB112Kf0Q3`Q1BQ1>Q11Q1FQ2ep,3getQ15f_Q1FO2O1S47O1S48O2Q11Q2gQ48Q16Q1:Q2aQ47O1S49O2O2p,4usedO2O2Q11Q49Q2dO2Q14Q10Q1EQ47O1S4:p,4rootO3Q3tQ1FQ49Q4:p,4rootf^f2f4f<fAfOfRfZf]OCpB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212Bi2L7__sat10pB212Li2M7__sat11pB212Mi2N7__sat12pB212Ni2O2_HpB012Oi2P1YpB012Pf1f0O2n2011000000121000000i2Q1apB212QpB012EpB012FpB012GQ14Q2IQ3XQ2hO3S4;Q14Q2IQ2hQ2JO3Q3_pB1000Q14Q2IQ2hQ2hO3Q3bpB1000Q2HQ2IQ2hO2pB012EpB012FpB012Gi2R1bn0112R01020101f0f3f2O3pB212Gi2S2b0pB212SQ14Q2IQ3GQ2hO3g00h]S4<Q10Q3WQ10Q1<fKQ2IQ10Q2\f0O1Q2gQ1Ef0O1Q1Ep,3getQ2gQ2ef0O1g00i9S4=Q15fMQ16Q1:Q2gQ1Ef0O1Q2af0O1O2O2S4>O2Q16Q1:Q1Ef0O1O2S4?O2O2O1O1O2Q1Ef0O1n0100000020000O2i2T1zpB012TfGQ3Bf:O6Q1<fJQ2IQ10Q3IQ2gQ1EQ3BO1S4@Q1Ep,3getQ2gQ3DQ4=Q15fLQ16Q1:Q2gQ4@Q3CO2O2O2Q16Q1:Q4@O2O2O2O1O1O2Q4@n0100000020100O2Q4<Q2IQ3XQ2IQ1<fLQ2IQ10f0Q2gQ1EQ3JO1S4AQ1Ep,3getQ2gQ2eQ3JO1S4BQ4=Q15fNQ16Q1:Q2gQ4AQ2aQ3JO1S4CO2O2O2Q16Q1:Q4AO2O2O2O1O1O2Q4An0100000020100O2pB012Rf0Q2hf1O6Q1<fKQ1EQ3WO1O2g00iVS4DQ2IQ2hQ2IQ1<fMQ2IQ10f0Q2gQ3\Q1Ep,3getQ2gQ3^Q4=Q15fNQ16Q1:Q2gQ3\Q3]O2O2S4EO2Q16Q1:Q3\O2S4FO2O2O1O1O2Q3\n0100000020100O2pB012Rf0Q3Kf2O6i2U2HnpB212UpB212UQ1<fJQ1=fKO1O2ei2V2NLpB212VpB012EpB012Ff1f0O2n2111000000121000000i2W1HpB012Wi2X3Hb'pB012Xf1f0O2n2011000000121000000pB212Qi2Y2EQpB212Yi2Z2BrpB012Zf0O1Q11p,4rootf>O2g00j4fAf@f?f0f=O5Q14Q10Q2XQ1QO3Q4DQ10Q2^Q10Q1<fAQ2IQ10Q2\p,3getf0O1O1Q2gQ1Ep,3getf0O1O1S4GQ1Ep,3getQ2gQ2ep,3getf0O1O1Q4=Q15fBQ16Q1:Q2gQ4GQ2ap,3getf0O1O1O2O2O2Q16Q1:Q4GO2O2O2O1O1O2Q4Gn0100000020000O2pB012TQ4<Q10Q1QQ10Q11Q4GfAO2pB012Tf4Q2^f0O6Q11Q2`f@O2Q4<Q10Q2^Q10Q11Q4GQ1=fCO1O2pB012Tf8Q2kf1O6Q11Q2uQ1=fBO1O2Q2\Q2vO1Q2IQ3HQ14Q2IQ2xf0O3Q2IQ14Q2IQ2\Q2}O1f0O3Q1<fFQ2IQ10f1Q2gQ1EQ36O1S4HQ1Ep,3getQ2gQ38Q4=Q15fHQ16Q1:Q2gQ4HQ37O2O2O2Q16Q1:Q4HO2O2O2O1O1O2Q4Hn0100000020100O2Q1<fGQ2IQ10f2Q2gQ3;Q1Ep,3getQ2gQ3=Q4=Q15fHQ16Q1:Q2gQ3;Q3<O2O2O2Q16Q1:Q3;O2O2O2O1O1O2Q3;n0100000020100O2pB112UpB112Gf1Q32Q1<fEQ2gQ33Q1Ep,3getQ2gQ30Q4=Q15fGQ16Q1:Q2gQ33Q2~O2O2O2Q16Q1:Q33O2O2O2O1O1O2O2Q2YQ35Q2ZfHO1O2Q1>Q1>Q11Q17Q19O1Q4HO2Q11Q4HQ1AO2O2Q1>Q3>Q14Q2IQ39Q2hO3Q1>Q11Q3;p,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q3EQ2oO3Q14Q10Q2eQ3@O1S4IQ2qO3O2O2pB012DO2Q14Q10Q3<Q2sO3O2O2pB1000O2O2Q1>Q1>Q11Q17Q19O1Q3;O2Q11Q3;Q1AO2O2Q1>Q14Q2IQ3?Q2JO3Q1>Q14Q10Q3Ap,4rootO3Q1>Q1>Q11Q17Q19O1Q3EO2Q11Q3EQ2dO2O2Q1>Q11Q1FQ4IO2Q11Q2gQ4IQ16Q1:Q3EO2O2p,4usedO2O2O2O2pB1000Q3FO2Q1<fHQ2gQ3AQ1Ep,3getQ2gQ4IQ4=Q15fIQ16Q1:Q2gQ3AQ3EO2O2O2Q16Q1:Q3AO2O2O2O1O1O2O2f0Q1>Q11Q17Q19O1Q4@O2Q11Q4@Q1AO2O2Q1>Q3YQ1>Q14Q10Q4Ap,4rootO3Q1>Q1>Q11Q17Q19O1Q4CO2Q11Q4CQ2dO2O2Q1>Q11Q1FQ4BO2Q11Q2gQ4BQ16Q1:Q4CO2O2p,4usedO2O2O2O2pB1000Q4;Q1>Q11Q4Ap,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q3]Q2oO3Q14Q10Q3^Q2qO3O2O2pB012DO2Q14Q10Q4CQ2sO3O2O2pB1000O2Q1>Q14Q2IQ3KQ2JO3Q3_pB1000Q14Q2IQ3KQ2hO3Q1>Q11Q3\p,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q3NQ2oO3Q14Q10Q3OQ2qO3O2O2pB012DO2Q14Q10Q3]Q2sO3O2O2pB1000Q1<fLQ2gQ3\Q1Ep,3getQ2gQ3^Q4=Q15fMQ4EO2Q4FO2O2O1O1O2O2f0Q14Q2IQ2\Q3LO1Q2JO3Q1>Q3cQ3dO2pB1000Q14Q2IQ2\Q3QO1Q2hO3Q1>Q11Q1EQ3SO1S4Jp,4rootO2Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q2aQ3eO1S4KQ2oO3Q14Q10Q2eQ3eO1S4LQ2qO3O2O2pB012DO2Q14Q10Q3TQ2sO3O2O2pB1000f1f:O1Q1>Q14Q10Q4Jp,4rootO3Q1>Q1>Q11Q17Q19O1Q3TO2Q11Q3TQ2dO2O2Q1>Q11Q1FQ3UO2Q11Q2gQ3UQ16Q1:Q3TO2O2p,4usedO2O2O2O2Q1>Q3fQ1>Q1>Q11Q17Q19O1Q4KO2Q11Q4KQ2dO2O2Q1>Q11Q1FQ4LO2Q11Q2gQ4LQ16Q1:Q4KO2O2p,4usedO2O2O2Q1<fQQ2gQ1EQ3gO1S4MQ1Ep,3getQ2gQ3iQ4=Q15fRQ16Q1:Q2gQ4MQ3hO2O2O2Q16Q1:Q4MO2O2O2O1O1O2O2f0Q14Q10Q1Ep,3getQ15fTQ1FO2O1O1p,4rootO3Q1>Q1>Q11Q17Q19O1Q2ap,3getQ15fUQ1FO2O1S4NO1S4OO2Q11Q4OQ2dO2O2Q1>Q11Q1FQ2eQ4NO1S4PO2Q11Q2gQ4PQ16Q1:Q4OO2O2p,4usedO2O2O2Q1>Q1>Q11Q17Q19O1Q3lO2Q11Q3lQ2dO2O2Q1>Q11Q1FQ2eQ3kO1S4QO2Q11Q2gQ4QQ16Q1:Q3lO2O2p,4usedO2O2Q1<fUQ2gQ1EQ3mO1S4RQ1Ep,3getQ2gQ2eQ3mO1Q4=Q15fVQ16Q1:Q2gQ4RQ3nO2O2O2Q16Q1:Q4RO2O2O2O1O1O2O2f0Q1>Q11Q17Q19O1Q3oO2Q11Q3oQ2dO2O2Q1>Q11Q1FQ2eQ3pO1S4SO2Q11Q2gQ4SQ3rO2p,4usedO2O2Q1>Q11Q1FQ2ep,3getQ15fZQ1FO2O1S4TO1S4UO2Q11Q2gQ4UQ16Q1:Q2aQ4TO1O2O2p,4usedO2Q1<fYQ2gQ1Ep,3getQ3sO1S4VO1S4WQ1Ep,3getQ2gQ2eQ4VO1Q4=Q15fZQ16Q1:Q2gQ4WQ2aQ4VO1O2O2O2Q16Q1:Q4WO2O2O2O1O1O2O2f0Q11Q1FQ2ep,3getQ15f\Q1FO2O1O1O2Q11Q2gQ2ep,3getQ15f]Q1FO2O1S4XO1Q16Q1:Q2aQ4XO1O2O2p,4usedO2p,3getQ15f^Q1FO2O1Q10Q4=Q15f_Q4>O2Q4?O2Q10Q4=Q15f_Q16Q1:Q2gQ1Ef1O1Q2af1O1O2O2O2Q16Q1:Q1Ef1O1O2O2Q10g00kbS4YfaQ1Ef2O1Q2af2O1Q2HQ10Q4=Q15f`Q16Q1:Q2gQ1Ef2O1Q2af2O1O2O2O2Q16Q1:Q1Ef2O1O2O2S4ZO2Q14Q10f0Q4ZO3S4[eS4\Q4[Q2HQ10p,3getQ15fbQ1FO2O1S4]O2Q14Q10f3Q4]O3S4^eS4_Q4^Q1KfcQ16Q1:faO2O2S4`Q11Q12fcO2Q11Q12Q16Q1:fbO2S4aO2Q11Q12Q15feQ16Q1:fcO2S4bO2O2pB1000pB1000S4cQ1KfdQ1FO2S4dQ11Q12fdO2S4eQ1PQ11Q12Q15ffQ1FO2S4fO2pB1000pB1000S4gQ1KfdQ16Q1:Q2gQ1Ef6O1Q2af6O1O2O2O2S4hQ4eQ11Q12Q16Q1:Q2gQ1Ef7O1Q2af7O1O2O2O2Q11Q12Q15ffQ16Q1:Q2gQ1Ef8O1Q2af8O1O2O2O2O2pB1000pB1000S4iQ1KfeQ16Q1:fdO2S4jO2S4kQ11Q12feO2S4lQ11Q12Q16Q1:feO2O2Q11Q12Q15fgQ16Q1:ffO2O2O2pB1000pB1000S4mQ1KffQ1FO2S4nQ11Q12ffO2Q1PQ11Q12Q15fhQ1FO2S4oO2pB1000pB1000S4pg00mFS4qQ15fhQ16Q1:Q2gQ1Ef9O1Q2af9O1O2O2O2S4rQ16Q1:Q1Ef9O1O2O2S4sQ11Q12Q4rO2Q11Q12Q16Q1:Q1Ef:O1O2O2Q11Q12Q4=Q15fjQ16Q1:Q2gQ1Ef;O1Q2af;O1O2O2O2Q16Q1:Q1Ef;O1O2O2O2pB1000pB1000S4tQ1SQ1UQ1YQ1ZQ1RQ1:Q2af<O1O2S4uQ1TQ11Q12Q2af=O1O2Q1<Q12Q16Q1:Q2af>O1O2O2pB1000pB1000S4vQ1VQ1WQ1XQ1:Q2af?O1f1O3pB0000pB0120S4wQ1VQ1WQ11Q12Q16Q1:Q2af?O1O2O2pB1000pB1120S4xQ1RQ1:fkO2S4yQ1TQ11Q12flO2Q1<Q12Q16Q1:fmO2S4zO2pB1000pB1000S4{Q1VQ1WQ1XQ1:fnf1O3pB0000pB0120S4|Q1VQ1WQ11Q12Q16Q1:fnO2S4}O2pB1000pB1120S4~Q1RQ1:Q2gQ1Ef@O1Q2af@O1O2O2S50Q1TQ11Q12Q2gQ1EfAO1Q2afAO1O2S51O2Q1<Q12Q16Q1:Q2gQ1EfBO1Q2afBO1O2O2S52O2pB1000pB1000S53Q1VQ1WQ1XQ1:Q2gQ1EfCO1Q2afCO1O2S54f1O3pB0000pB0120S55Q1VQ1WQ11Q12Q16Q1:Q54O2S56O2pB1000pB1120S57Q4qQ15fpQ52O2S58Q16Q1:Q1EfBO1O2O2S59Q11Q12Q58O2Q11Q12Q16Q1:Q1EfCO1O2O2Q11Q12Q4=Q15frQ16Q1:Q2gQ1EfDO1Q2afDO1O2O2S5:O2Q16Q1:Q1EfDO1O2S5;O2O2pB1000pB1000S5<Q1RQ1:Q1EfCO1O2S5=Q1TQ11Q12Q1EfDO1O2Q1<Q12Q16Q1:Q1EfEO1O2S5>O2pB1000pB1000S5?Q1VQ1WQ1XQ1:Q1EfFO1f1O3pB0000pB0120S5@Q1VQ1WQ11Q12Q16Q1:Q1EfFO1O2S5AO2pB1000pB1120S5BQ1KftQ16Q1:Q2gQ1EfEO1Q2afEO1O2O2S5CO2S5DQ11Q12ftO2Q11Q12Q16Q1:Q2gQ1EfFO1Q2afFO1O2O2S5EO2Q11Q12Q15fvQ16Q1:Q2gQ1EfGO1Q2afGO1O2O2O2O2pB1000pB1000S5Fp-0Q10Q1kQ1^O1Q1lQ1^O1Q1oQ10f1O2S5GQ1sQ10O1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q2AQ23Q25O4Q20O7S5HQ2CQ1uQ10O1Q1vQ1wQ1wQ1xf3O6O7S5IQ22Q1wO1Q26O8Q2FQ2MpB2121pB2122pB2123pB0124pB012:S5Jp-0Q10Q1>Q11Q17Q19O1f0O2f1O2S5KQ2NpB1000pB1124pB112:S5Lf0Q11Q1EfGO1Q1AO2Q1EfGO1fZO3pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212Ni2[7__sat13pB212[i2\7__sat14pB212\i2]7__sat15pB212]i2^7__sat16pB212^i2_7__sat17pB212_i2`7__sat18pB212`i2a7__sat19pB212ai2b7__sat20pB212bi2c5heq_epB212ci2d6heq_y'pB212dQ4\Q4[Q4_Q4^Q4`Q4cQ4dQ4gQ4hQ4iQ4kQ4mQ4nQ4pQ4sQ4tQ1SQ1UQ1YQ1ZQ4uQ4vQ4wQ4xQ4yQ4{Q4|Q4~Q50Q53Q55Q57Q59Q5<Q5=Q5?Q5@Q5BQ5DQ5FQ5JQ5Lf0Q11Q2afGO1Q2dO2Q2afGO1fMO3pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212dO5Q1>Q2NQ1<f1Q16Q1:Q2af2O1O2O2O2Q4YfaQ1Ef3O1Q2af3O1Q2HQ10Q4=Q15fbQ16Q1:Q2gQ1Ef3O1Q2af3O1O2O2O2Q16Q1:Q1Ef3O1O2O2S5MO2Q14Q10f2Q5MO3S5NeS5OQ5NQ2HQ10p,3getQ15fcQ1FO2O1S5PO2Q14Q10f4Q5PO3S5QeS5RQ5QQ1KfdQ4aO2S5SQ4eQ11Q12Q4bO2Q11Q12Q15ffQ4jO2O2pB1000pB1000S5TQ1KfeQ1FO2S5UQ4lQ1PQ11Q12Q15fgQ1FO2S5VO2pB1000pB1000S5WQ4kQ4mQ4nQ4pQ4sQ4tQ1SQ1UQ1YQ1ZQ4uQ4vQ4wQ4xQ4yQ4{Q4|Q4~Q50Q53Q55Q57Q1RQ1:Q1EfBO1O2S5XQ1TQ11Q12Q1EfCO1O2Q1<Q12Q5;O2pB1000pB1000S5YQ1VQ1WQ1XQ1:Q1EfEO1f1O3pB0000pB0120S5ZQ1VQ1WQ11Q12Q5>O2S5[pB1000pB1120S5\Q1KfsQ5:O2S5]Q11Q12fsO2S5^Q11Q12Q5CO2Q11Q12Q15fuQ5EO2S5_O2S5`pB1000pB1000S5aQ5JQ5Lf0Q11Q1EfFO1Q1AO2Q1EfFO1fYO3pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212ci2e5heq_ypB212eQ5OQ5NQ5RQ5QQ5SQ5TQ5UQ5WQ4kQ4mQ4nQ4pQ4sQ4tQ1SQ1UQ1YQ1ZQ4uQ4vQ4wQ4xQ4yQ4{Q4|Q4~Q50Q53Q55Q57Q5XQ5YQ5ZQ5\Q5]Q5aQ5JQ5Lf0Q11Q2afFO1Q2dO2Q2afFO1fLO3pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212cpB212eO5Q1>Q2NQ1<f1Q16Q1:Q2af3O1O2O2O2Q1DfaQ2gQ1Ef4O1Q1Ep,3getQ2gQ2ef4O1f2O2O1O1O2S5bO2Q1HQ1<faQ5bO2Q11Q5bfaO2O2Q1HQ1<fbQ2gQ1Ef5O1Q1Ep,3getQ2gQ2ef5O1f3O2O1O1O2S5cO2Q11Q5cfbO2Q1<fcQ2gQ1Ef6O1Q1Ep,3getQ2gQ2ef6O1f4O2O1O1O2S5dO2S5ef0Q5ef0pB012Pf0O1Q11Q5dfcO2g00n7Q1<fdQ2gQ1Ef7O1Q1Ep,3getQ2gQ2ef7O1f5O2O1O1O2O2g00nVQ4ff5Q2ZffO1fOf3O5Q1>Q1>Q11Q17Q19O1Q1Ep,3getQ2gQ2ep,3getQ4fO1O1f5O2O1S5fO1S5gO2Q11Q5gQ2dO2O2Q1>Q14Q2IQ2\Q5fO1Q2hO3Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q2ap,3getQ2gQ2ep,3getQ5VO1O1f6O2O1S5hO1S5iQ2oO3Q14Q10Q2eQ5hO1Q2qO3O2O2pB012DO2Q14Q10Q2aQ5fO1Q2sO3O2O2O2Q1>Q1>Q11Q17Q19O1Q1EQ5hO1S5jO2Q11Q5jQ2dO2O2Q1>Q14Q2IQ2\Q5hO1Q2hO3Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q2ap,3getQ2gQ2ep,3getQ4oO1O1f7O2O1S5kO1Q2oO3Q14Q10Q2eQ5kO1Q2qO3O2O2pB012DO2Q14Q10Q5iQ2sO3O2O2g010?S5lf0Q1>Q11Q17Q19O1Q1Ep,3getQ2gQ2ep,3getQ15fiQ1FO2O1O1f8O2O1O1S5mO2Q11Q5mQ2dO2O2Q1>Q14Q2IQ2\p,3getQ2gQ2ep,3getQ15fjQ1FO2O1O1f9O2O1S5nO1Q2hO3Q1HQ2iQ10Q10Q1>Q2jQ1>Q14Q10Q2ap,3getQ2gQ2ep,3getQ15fkQ1FO2S5oO1O1f:O2O1S5pO1Q2oO3Q14Q10Q2eQ5pO1Q2qO3O2O2pB012DO2Q14Q10Q2aQ5nO1Q2sO3O2O2g010\Q5oQ2ZfkO1Q2HQ10Q4=Q15fjQ16Q1:Q2gQ1Ef<O1Q2af<O1O2O2O2Q16Q1:Q1Ef<O1O2O2S5qO2S5rQ14Q10f:Q5qO3S5sQ2HQ10Q4=Q15flQ16Q1:Q2gQ1Ef=O1Q2af=O1O2O2S5tO2Q16Q1:Q1Ef=O1O2S5uO2S5vO2S5wQ14Q10f<Q5vO3S5xQ2HQ10p,3getQ15fmQ1FO2O1S5yO2S5zQ14Q10f>Q5yO3S5{Q1KfnQ16Q1:flO2O2S5|Q11Q12fnO2Q11Q12Q4zO2Q11Q12Q15fpQ4}O2O2pB1000pB1000S5}Q1KfoQ1FO2S5~Q11Q12foO2S60Q1PQ11Q12Q15fqQ1FO2O2pB1000pB1000S61Q1KfoQ16Q1:Q51O2O2S62Q60Q11Q12Q52O2Q11Q12Q15fqQ56O2O2pB1000pB1000S63Q1KfpQ16Q1:foO2S64O2S65Q11Q12fpO2S66Q11Q12Q16Q1:fpO2S67O2Q11Q12Q15frQ16Q1:fqO2S68O2O2pB1000pB1000S69Q1KfqQ1FO2S6:Q11Q12fqO2S6;Q1PQ11Q12Q15fsQ1FO2O2pB1000pB1000S6<Q4qQ15fsQ5:O2S6=Q5;O2S6>Q11Q12Q6=O2Q5[Q11Q12Q4=Q5_Q5AO2O2pB1000pB1000S6?Q1SQ1UQ1YQ1ZQ1RQ1:Q2afGO1O2S6@Q1TQ11Q12Q2afHO1O2Q1<Q12Q16Q1:Q2afIO1O2O2pB1000pB1000S6AQ1VQ1WQ1XQ1:Q2afJO1f1O3pB0000pB0120S6BQ1VQ1WQ11Q12Q16Q1:Q2afJO1O2O2pB1000pB1120S6CQ1RQ1:fvO2S6DQ1TQ11Q12fwO2Q1<Q12Q16Q1:fxO2O2pB1000pB1000S6EQ1VQ1WQ1XQ1:fyf1O3pB0000pB0120S6FQ1VQ1WQ11Q12Q16Q1:fyO2O2pB1000pB1120S6GQ1RQ1:Q2gQ1EfKO1Q2afKO1O2O2S6HQ1TQ11Q12Q2gQ1EfLO1Q2afLO1O2O2Q1<Q12Q16Q1:Q2gQ1EfMO1Q2afMO1O2S6IO2S6JO2pB1000pB1000S6KQ1VQ1WQ1XQ1:Q2gQ1EfNO1Q2afNO1O2S6Lf1O3pB0000pB0120S6MQ1VQ1WQ11Q12Q16Q1:Q6LO2O2pB1000pB1120S6NQ4qQ15f{Q6JO2S6OQ16Q1:Q1EfMO1O2O2S6PQ11Q12Q6OO2Q11Q12Q16Q1:Q1EfNO1O2O2Q11Q12Q4=Q15f}Q16Q1:Q2gQ1EfOO1Q2afOO1O2O2S6QO2S6RQ16Q1:Q1EfOO1O2S6SO2O2pB1000pB1000S6TQ1RQ1:Q1EfNO1O2S6UQ1TQ11Q12Q1EfOO1O2Q1<Q12Q16Q1:Q1EfPO1O2S6VO2pB1000pB1000S6WQ1VQ1WQ1XQ1:Q1EfQO1f1O3pB0000pB0120S6XQ1VQ1WQ11Q12Q16Q1:Q1EfQO1O2S6YO2pB1000pB1120S6ZQ1Kp+01@Q16Q1:Q2gQ1EfPO1Q2afPO1O2S6[O2S6\O2S6]Q11Q12p+01@O2Q11Q12Q16Q1:Q2gQ1EfQO1Q2afQO1O2O2S6^O2Q11Q12Q15p+01BQ16Q1:Q2gQ1EfRO1Q2afRO1O2O2S6_O2O2pB1000pB1000S6`p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q1]Q1^Q1_Q1`Q10Q3wQ1iO3Q1jO2S6aQ1]Q1^Q6aQ1kQ1^O1O3O3Q1lQ1^O1Q1mQ10Q1mQ10Q1mQ10Q1nQ10O1f8Q1mQ10Q1nQ10O1f8Q1oQ10f8O2S6bO4O4f2Q1nQ10O1O4f1Q1mQ10Q1mQ10Q1mQ10Q1nQ10O1f8Q1oQ10f7O2O4f3Q1nQ10O1O4f8Q1mQ10Q1qf4Q1mQ10Q1rf8Q1nQ10O1O4O4O4O4Q1sQ10O1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ21Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ3zQ22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q1}Q24Q10Q18Q18Q1@O1O1O2O4Q20O7O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23Q1~O4Q20O7S6cQ22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ3|Q1uQ10O1Q1vQ1wQ1wQ1xO5S6dQ22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23Q24Q10Q1?Q18Q28O1S6eO1O2S6fO4Q20O7O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ21Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23g012FS6gQ10Q3yQ25O3O4Q20O7Q22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q1}Q6fO4Q20O7O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ21Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23Q2?O4Q20O7S6hQ22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q1}Q24Q10Q1?Q2;O1O2O4Q20O7O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ21Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23Q2>O4Q20O7Q22Q1wO1Q2<O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ5HQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q25Q23g012iQ10Q1{Q10Q1AO2S6iQ2>O3O4Q20O7O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q3yQ3{Q2>O4Q20O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ41Q40O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q2AQ23Q2>O4Q20O7Q42O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ6hQ22Q1wO1Q2@Q1uQ10O1Q1vQ1wQ1wQ1xQ5HQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q25Q23Q6iO4Q20O7O7O8O8O8O8O8O8O8O8O8O8Q2FQ2Gf0f2Q2KQ2LO4S6jpB2121pB2122pB2123pB0124pB0125pB0126pB0127pB0128pB0129i2f4__x7pB012fi2g4__x8pB012gpB012:pB012Hp-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q1TQ45Q1<Q12f9O2pB1000pB1000Q1VQ1WQ11Q12f9O2pB1000pB1000Q1TQ11Q12Q2gf5f3O2O2Q1<Q12f:O2S6kpB1000pB1000Q1TQ2PQ6kpB1000pB1000Q1TQ11Q12f8O2S6lQ6kpB1000pB1000Q1>Q11Q17Q19O1f5O2Q11f5Q2cQ1Af8O2O2O2Q14Q10f8f9O3Q1>Q11Q17Q19O1f9O2S6mf?O2Q1>Q11Q17Q19O1f;O2fAO2Q11Q12f:O2S6nQ1>Q11Q17Q19O1f:O2S6oQ11f:Q1AO2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129pB112fpB112gpB112:pB112Hf0Q1BQ11Q1EfRO1Q1AO2S6pQ16Q1:Q1EfRO1O2S6qQ6_Q16Q1:p+01@O2S6rQ1Fp,4rootQ1EfRO1p+01@Q2afRO1f3f5f6f8f<fXf\fef{f~ODpB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212epB212df:f;f8f9Q5rQ5sQ5wQ5xQ5zQ5{Q5|Q5}Q5~Q61Q62Q63Q65Q69Q6:Q6<Q6>Q6?Q1SQ1UQ1YQ1ZQ6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6KQ6MQ6NQ6PQ6TQ6UQ6WQ6XQ6ZQ6]Q6`p-0Q10Q1kQ1^O1Q1lQ1^O1Q5GQ1sQ10O1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ5IQ22Q1wO1Q5HO8Q2FQ6jpB2121pB2122pB2123pB0124pB012:p-0Q10Q5KQ11Q17Q19O1f1O2pB1000pB1124pB112:f0Q11Q1Ep,3getQ2gQ2efRO1fPO2O1O1S6sQ2dO2Q6sfGO3pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212epB212dQ1Ep,3getQ2gQ2ef<O1f:O2O1S6tO1Q10g013LQ10Q15Q4=Q15fkQ5tO2Q5uO2S6uQ16Q1:f0O2S6vO2Q15Q5vQ6vO2g013hflfkQ1Ef=O1Q2af=O1f0fjQ2HQ10Q1Ep,3getQ2gQ2ef=O1Q6uO2O1O1S6wO2Q14Q10f0Q6wO3S6xeS6yQ6xQ5zQ5{eS6zQ5{Q5|Q5}Q5~Q61Q62Q63Q65Q69Q6:Q6<Q6>Q6?Q1SQ1UQ1YQ1ZQ6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6KQ6MQ6NQ6PQ6TQ6UQ6WQ6XQ6ZQ6]Q6`Q5JQ5Lf0Q6pQ1EfRO1feO3pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212ci2h5heq_cpB212hQ6yQ6xQ6zQ5{Q5|Q5}Q5~Q61Q62Q63Q65Q69Q6:Q6<Q6>Q6?Q1SQ1UQ1YQ1ZQ6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6KQ6MQ6NQ6PQ6TQ6UQ6WQ6XQ6ZQ6]Q6`Q5JQ5Lf0Q11Q2afRO1Q2dO2S6{Q2afRO1fXO3pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212hQ6yQ6xQ6zQ5{Q5|Q5}Q5~Q61Q62Q63Q65Q69Q6:Q6<Q6>Q6?Q1SQ1UQ1YQ1ZQ6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6KQ6MQ6NQ6PQ6TQ6UQ6WQ6XQ6ZQ6]Q6`Q5JQ5Lf0Q11fEQ2dO2fEfGO3pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212hQ6yQ6xQ6zQ5{Q5|Q5}Q5~Q61Q62Q63Q65Q69Q6:Q6<Q6>Q6?Q1SQ1UQ1YQ1ZQ6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6KQ6MQ6NQ6PQ6TQ6UQ6WQ6XQ6ZQ6]Q6`Q10Q10Q10Q1kQ1^O1Q1lQ1^O1Q1mQ10Q2Vf1Q1pO4Q1sQ10O1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q6gQ10Q25Q2?O3Q23Q24Q10Q1?Q19O1O2S6|O4Q20O7S6}Q22Q1wO1Q6}O8Q2FQ2MpB2121pB2122pB2123pB0124pB0125pB0126Q10Q10Q10Q11Q2gf0f1O2f2O2Q11Q2gf1f2O2S6~f3O2pB1000pB1124pB1125pB1126f0p+01@fEQ1EfRO1fKO4pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212hQ6yQ6xQ6zQ5{Q5|Q5}Q5~Q61Q62Q63Q65Q69Q6:Q6<Q6>Q6?Q1SQ1UQ1YQ1ZQ6@Q6AQ6BQ6CQ6DQ6EQ6FQ6GQ6HQ6KQ6MQ6NQ6PQ6TQ6UQ6WQ6XQ6ZQ6]Q6`p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1]Q1^Q1_Q1`Q10Q3uQ10Q3vQ3xO3Q1hO3Q1jO2Q1kQ1^O1O3Q1lQ1^O1Q1mQ10Q1mQ10Q1mQ10Q1mQ10Q1nQ10O1f:Q1oQ10f9O2O4f4Q1nQ10O1O4f2Q1mQ10Q1rf5Q1mQ10Q6bf:Q1nQ10O1O4O4O4f1Q1mQ10Q1nQ10O1f3Q1mQ10Q1mQ10Q1nQ10O1f7Q1oQ10f:O2O4f:Q1nQ10O1O4O4O4Q1sQ10O1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ21Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23Q24Q10Q27O2S70O4Q20O7Q22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q1}Q24Q10Q1?Q1?Q28O1O1O2O4Q20O7O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ6cQ22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ6dQ22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23Q24Q10Q18Q6eO1O2O4Q20O7O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1tQ1uQ10O1Q1vQ1wQ1wQ1xQ21Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q23Q6|O4Q20O7S71Q22Q1wO1Q1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q1|Q1}Q24Q10Q18Q2;O1O2O4Q20O7O8O8Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2=Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ3~Q43O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q2AQ23Q70O4Q20O7Q2CQ1uQ10O1Q1vQ1wQ1wQ1xf=O6O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ2@Q1uQ10O1Q1vQ1wQ1wQ1xQ2BQ2CQ1uQ10O1Q1vQ1wQ1wQ1xf>O6O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q25Q3{Q2?O4Q20O7S72Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ71Q22Q1wO1Q72O8O8O8O8O8O8O8O8O8Q2FQ2MpB2121pB2122pB2123pB0124pB0125pB0126pB0127pB0128pB0129pB012fpB012gi2i4__x9pB012ii2j5__x10pB012jpB012:pB012HpB012Ip-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q1TQ2OQ1<Q12f;O2S73pB1000pB1000Q1VQ1WQ11Q12f;O2pB1000pB1000Q1TQ2PQ73pB1000pB1000Q1TQ6lQ73pB1000pB1000Q1>Q6mf>O2Q1>Q11Q17Q19O1f8O2f@O2Q1>Q6ofBO2Q14Q10f7f8O3Q6nQ14Q10f9f:O3pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1124pB1125pB1126pB1127pB1128pB1129pB112fpB112gpB112ipB112jpB112:pB112HpB112If0Q1BQ6pQ6{Q6qQ6_Q6rQ1FQ2afRO1p,4rootQ1EfRO1p+01@Q15p+01BQ6rO2Q15p+01AQ6rO2f3f5f8f<fXfef{f}f~OFpB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212hO;O4i2k1cpB212kQ14Q10Q15f;Q16Q1:Q1EQ5pO1O2S74O2Q15f:Q74O2O3eO9Q14Q10p,3getQ2gQ2ef<O1f;O2O1Q6tO3Q4<Q10p,3getQ2gQ2ef=O1f<O2O1Q10Q1<fkQ2gQ1Ef>O1Q1Ef0O1O2O2pB012TfTp,3getQ2gQ2ef=O1f;O2O1S75f0O6Q1<fjQ2gQ1Ef=O1Q1EQ75O1O2O2Q2HQ10Q4=Q15flQ16Q1:Q2gQ1Ef>O1Q2af>O1O2O2O2Q16Q1:Q1Ef>O1O2O2S76O2Q14Q10f<Q76O3S77eQ77Q2HQ10Q4=Q15fnQ16Q1:Q2gQ1Ef?O1Q2af?O1O2O2O2Q16Q1:Q1Ef?O1O2O2S78O2Q14Q10f>Q78O3S79eQ79Q2HQ10p,3getQ15foQ1FO2O1S7:O2Q14Q10f@Q7:O3S7;eQ7;Q1KfpQ4}O2Q66Q11Q12Q64O2Q11Q12Q15frQ67O2O2pB1000pB1000Q6:Q6<Q1KfqQ56O2Q6;Q11Q12Q5:O2Q11Q12Q15fsQ5CO2O2pB1000pB1000Q1KfrQ68O2Q11Q12frO2Q11Q12Q16Q1:frO2O2Q11Q12Q15ftQ16Q1:fsO2O2O2pB1000pB1000Q1KfsQ1FO2Q5^Q1PQ11Q12Q15fuQ1FO2O2pB1000pB1000Q4qQ5_Q5AO2Q5`Q11Q12Q16Q1:Q1EfGO1O2O2Q11Q12Q4=Q15fwQ16Q1:Q2gQ1EfHO1Q2afHO1O2O2O2Q16Q1:Q1EfHO1O2O2O2pB1000pB1000Q1SQ1UQ1YQ1ZQ1RQ1:Q2afIO1O2Q1TQ11Q12Q2afJO1O2Q1<Q12Q16Q1:Q2afKO1O2O2pB1000pB1000Q1VQ1WQ1XQ1:Q2afLO1f1O3pB0000pB0120Q1VQ1WQ11Q12Q16Q1:Q2afLO1O2O2pB1000pB1120Q1RQ1:fxO2Q1TQ11Q12fyO2Q1<Q12Q16Q1:fzO2O2pB1000pB1000Q1VQ1WQ1XQ1:f{f1O3pB0000pB0120Q1VQ1WQ11Q12Q16Q1:f{O2O2pB1000pB1120Q1RQ1:Q6IO2Q1TQ11Q12Q6LO2Q1<Q12Q6QO2pB1000pB1000Q1VQ1WQ1XQ1:Q6[f1O3pB0000pB0120Q1VQ1WQ11Q12Q6\O2pB1000pB1120Q4qQ6RQ6SO2Q11Q12Q6RO2Q11Q12Q6VO2Q11Q12Q4=Q15p+01@Q6^O2Q6YO2O2pB1000pB1000Q1RQ1:Q1EfPO1O2Q1TQ11Q12Q1EfQO1O2Q1<Q12Q6qO2pB1000pB1000Q1VQ1WQ1XQ1:Q1EfSO1f1O3pB0000pB0120Q1VQ1WQ11Q12Q16Q1:Q1EfSO1O2O2pB1000pB1120Q1Kp+01BQ6_O2Q11Q12p+01BO2Q11Q12Q16Q1:Q2gQ1EfSO1Q2afSO1O2O2O2Q11Q12Q15p+01DQ16Q1:Q2gQ1EfTO1Q2afTO1O2O2O2O2pB1000pB1000p-0Q10Q10Q10Q1kQ1^O1Q1lQ1^O1Q1mQ10Q1mQ10Q2Vf3Q1nQ10O1O4f1Q1mQ10Q1pf3Q1nQ10O1O4O4Q1sQ10O1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q6gQ10Q70Q3yO3S7<Q23Q25O4Q20O7Q22Q1wO1Q1tQ1uQ10O1Q1vQ1wQ1wQ1xQ1yQ1uQ10O1Q1vQ1wQ1wQ1xQ1zQ10Q25Q1}Q7<O4Q20O7Q22Q1wO1Q2CQ1uQ10O1Q1vQ1wQ1wQ1xf5O6O8O8Q2FQ2MpB2121pB2122pB2123pB0124pB0125pB0126pB012:p-0Q10Q10Q10Q11Q6~f0O2Q1<f1Q2gf2f3O2O2f5pB1000pB1000pB1124pB1125pB1126pB112:f0Q5lQ1Ep,3getQ2gQ2efTO1fRO2O1O1Q1EfTO1p+01BfMfFO6pB212;pB212<pB212=pB212>pB212?pB212@pB212ApB212BpB212LpB212MpB212NpB212[pB212\pB212]pB212^pB212_pB212`pB212apB212bpB212cpB212epB212dpB212UpB212YpB012Oi2l2SbpB012lf1f0O2n2111000000121000000pB212WO2pB012Pf0O1n200100000021000011000i2m1opB212mi2n3Hy'pB212ni2o2HypB212oi2p2y'pB212pi2q1ypB212qi2r1epB212ri2s3Hv2pB012si2t3Hv1pB012tf1f0O2n2001000010121000000pB012Wi2u3HoppB012uf1f0O2n2011000010121000000pB012Wi2v3HbrpB012vf1f0O2n2011000010121000000pB212QpB012OpB012Ff1f0O2n2111000010121000000pB012Wi2w3Hb0pB012wf1f0O2n2011000010121000000pB212QpB012UpB012GQ34Q1<fEQ33O2f0pB012UpB012Gn0112R01020100f0fAO2pB212GpB212Si2x2R2pB212xpB212CQ1Qf0O6Q1<f@Q1=fAO1O2ei2y2EIpB212ypB012Zf0O1n200100000021100011000pB212mpB012Cf0O1n200100000021100011000pB212mpB012xi2z2R1pB012zf1f0O2n2001000000121000000pB212Wi2{2HRpB212{pB012Ui2|1EpB012|i2}2HbpB012}pB012Ri2~2h'pB012~i301hpB0130o").
Qed.
End TBLfacts.





Lemma decomp_mod : forall x b, 0 <= b -> 0 <= x -> x = x mod 2 ^ b + x / 2 ^ b * 2 ^ b.
Proof. intros x b Hb Hx. pose proof (pow2_pos b Hb). pose proof (Z.div_mod x (2 ^ b) ltac:(lia)). lia. Qed.

Lemma rep_root_b_sound : forall get root, 0 <= root -> rep_root_b get root = true -> rep_root get root.
Proof.
  intros get root Hr H x x' Hx Hx' Hb E. unfold rep_root_b in H.
  pose proof (allz_range 0 (2 ^ root) _ ltac:(rewrite Z.sub_0_r; exact H) x Hx) as Hx0. cbn beta in Hx0.
  set (b := code_bits (get x)) in *.
  replace ((1 <=? b) && (b <=? root)) with true in Hx0 by (symmetry; apply Bool.andb_true_iff; rewrite !Z.leb_le; lia).
  pose proof (pow2_pos b ltac:(lia)) as Pb.
  assert (Hk : 0 <= x' / 2 ^ b < 2 ^ (root - b)).
  { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
    rewrite <- Z.pow_add_r by lia. replace (b + (root - b)) with root by lia. lia. }
  pose proof (allz_range 0 (2 ^ (root - b)) _ ltac:(rewrite Z.sub_0_r; exact Hx0) (x' / 2 ^ b) Hk) as Hk0. cbn beta in Hk0.
  apply Z.eqb_eq in Hk0. rewrite <- E in Hk0. rewrite <- (decomp_mod x' b) in Hk0 by lia. exact Hk0.
Qed.

Lemma rep_sub_b_sound : forall get root, 0 <= root -> rep_sub_b get root = true -> rep_sub get root.
Proof.
  intros get root Hr H x Hx Hop y y' Hy Hy' Hb E. unfold rep_sub_b in H.
  pose proof (allz_range 0 (2 ^ root) _ ltac:(rewrite Z.sub_0_r; exact H) x Hx) as Hx0. cbn beta in Hx0.
  replace ((1 <=? code_op (get x)) && (code_op (get x) <=? 15)) with true in Hx0
    by (symmetry; apply Bool.andb_true_iff; rewrite !Z.leb_le; lia).
  pose proof (allz_range 0 (2 ^ code_op (get x)) _ ltac:(rewrite Z.sub_0_r; exact Hx0) y Hy) as Hy0. cbn beta in Hy0.
  set (b := code_bits (get (code_val (get x) + y))) in *.
  pose proof (pow2_pos b ltac:(lia)) as Pb.
  destruct (Z.lt_ge_cases (code_op (get x)) b) as [Hbo|Hbo].
  { 
    assert (y' = y); [|subst y'; reflexivity].
    pose proof (pow2_le (code_op (get x)) b ltac:(lia)).
    rewrite (Z.mod_small y' (2 ^ b)) in E by lia. rewrite (Z.mod_small y (2 ^ b)) in E by lia. exact E. }
  replace ((1 <=? b) && (b <=? code_op (get x))) with true in Hy0 by (symmetry; apply Bool.andb_true_iff; rewrite !Z.leb_le; lia).
  assert (Hk : 0 <= y' / 2 ^ b < 2 ^ (code_op (get x) - b)).
  { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
    rewrite <- Z.pow_add_r by lia. replace (b + (code_op (get x) - b)) with (code_op (get x)) by lia. lia. }
  pose proof (allz_range 0 (2 ^ (code_op (get x) - b)) _ ltac:(rewrite Z.sub_0_r; exact Hy0) (y' / 2 ^ b) Hk) as Hk0. cbn beta in Hk0.
  apply Z.eqb_eq in Hk0. rewrite <- E in Hk0. rewrite <- Z.add_assoc in Hk0. rewrite <- (decomp_mod y' b) in Hk0 by lia. exact Hk0.
Qed.

Lemma tblb_sound : forall ty get root used, tblb ty get root used = true -> TBLg ty get root used.
Proof.
  intros ty get root used H. unfold tblb in H.
  apply andb_prop in H as [H RS]. apply andb_prop in H as [H RR]. apply andb_prop in H as [H SH].
  apply andb_prop in H as [H U]. apply andb_prop in H as [R1 R2].
  apply Z.leb_le in R1. apply Z.leb_le in R2. apply Z.leb_le in U.
  split; [lia|]. split; [exact U|]. split; [|split].
  - intros x Hx. apply cell_ok_b_sound; [lia|].
    exact (allz_range 0 used _ ltac:(rewrite Z.sub_0_r; exact SH) x Hx).
  - apply rep_root_b_sound; [lia|exact RR].
  - apply rep_sub_b_sound; [lia|exact RS].
Qed.

Lemma lenfix_TBLg : TBLg LENS (arr_get lenfix_a) 9 512.
Proof. ltac2:(KReplay.run1 (kr_t_RefInflateSafeT ()) [] "p%1g015Jg016lS10g018Kg0000g019aO2S11g002_S12g008Lg003=S13Q13g003bO1O1S14O1O1S15Q12Q13Q13Q13Q13Q13Q13Q13Q14O1O1O1O1O1O1O1O1S16g00RVg00S0S17g00SPS18O2g001HQ17g01;>Q10Q11Q15Q16O4Q18O3dO5o").
Qed.

Lemma distfix_TBLg : TBLg DISTS (arr_get distfix_a) 5 32.
Proof. apply tblb_sound. vm_compute. reflexivity. Qed.


Lemma cpok_TBLg : forall ty s p root,
  cpok ty (is_codes s) p root ->
  exists used, TBLg ty (code_at s p) root used
    /\ match p with CDyn ofs => 0 <= ofs /\ ofs + used <= 1444 | CLenfix => used = 512 | CDistfix => used = 32 end.
Proof.
  intros ty s p root H. destruct p as [ofs| |]; cbn [cpok] in H.
  - destruct H as [Ho [used [Hu HT]]]. exists used. split; [exact HT|]. lia.
  - destruct H as [-> ->]. exists 512. split; [exact lenfix_TBLg|reflexivity].
  - destruct H as [-> ->]. exists 32. split; [exact distfix_TBLg|reflexivity].
Qed.

Lemma lneed_lneedg : forall s p root h, lneed s p root h = lneedg (code_at s p) root h.
Proof. reflexivity. Qed.
Lemma cneed_cneedg : forall s h, cneed s h = cneedg (code_at s (is_lencode s)) (is_lenbits s) h.
Proof. reflexivity. Qed.






Definition lens_sym_ok (s : Z) : bool :=
  let '(op, v) := sym_entry LENS s in
  ((op =? 0) && (0 <=? v) && (v <? 256))
  || ((op =? 96) && (v =? 0))
  || ((16 <=? op) && (op <=? 21) && (3 <=? v) && (v + 2 ^ (op - 16) <=? 259))
  || (op =? 71) || (op =? 77).   
Lemma lens_sym_cases : forall s, 0 <= s < 288 ->
  let '(op, v) := sym_entry LENS s in
  (op = 0 /\ 0 <= v < 256) \/ (op = 96 /\ v = 0)
  \/ (16 <= op <= 21 /\ 3 <= v /\ v + 2 ^ (op - 16) <= 259) \/ op = 71 \/ op = 77.
Proof.
  intros s Hs.
  pose proof (allz_range 0 288 lens_sym_ok ltac:(vm_compute; reflexivity) s Hs) as H.
  unfold lens_sym_ok in H. destruct (sym_entry LENS s) as [op v].
  repeat (apply Bool.orb_prop in H; destruct H as [H|H]).
  - apply andb_prop in H as [H C]. apply andb_prop in H as [A B].
    apply Z.eqb_eq in A. apply Z.leb_le in B. apply Z.ltb_lt in C. left. lia.
  - apply andb_prop in H as [A B]. apply Z.eqb_eq in A. apply Z.eqb_eq in B. right; left. lia.
  - apply andb_prop in H as [H D]. apply andb_prop in H as [H C]. apply andb_prop in H as [A B].
    apply Z.leb_le in A. apply Z.leb_le in B. apply Z.leb_le in C. apply Z.leb_le in D. right; right; left. lia.
  - apply Z.eqb_eq in H. lia.
  - apply Z.eqb_eq in H. lia.
Qed.


Definition dists_sym_ok (s : Z) : bool :=
  let '(op, v) := sym_entry DISTS s in
  ((16 <=? op) && (op <=? 29) && (1 <=? v) && (v + 2 ^ (op - 16) <=? 32769))
  || ((op =? 64) && (v =? 0)).
Lemma dists_sym_cases : forall s, 0 <= s < 32 ->
  let '(op, v) := sym_entry DISTS s in
  (16 <= op <= 29 /\ 1 <= v /\ v + 2 ^ (op - 16) <= 32769) \/ (op = 64 /\ v = 0).
Proof.
  intros s Hs.
  pose proof (allz_range 0 32 dists_sym_ok ltac:(vm_compute; reflexivity) s Hs) as H.
  unfold dists_sym_ok in H. destruct (sym_entry DISTS s) as [op v].
  apply Bool.orb_prop in H. destruct H as [H|H].
  - apply andb_prop in H as [H D]. apply andb_prop in H as [H C]. apply andb_prop in H as [A B].
    apply Z.leb_le in A. apply Z.leb_le in B. apply Z.leb_le in C. apply Z.leb_le in D. left. lia.
  - apply andb_prop in H as [A B]. apply Z.eqb_eq in A. apply Z.eqb_eq in B. right. lia.
Qed.


Lemma codes_sym : forall s, sym_entry CODES s = (0, s).
Proof. reflexivity. Qed.


Lemma order_a_range : forall k, 0 <= k < 19 -> 0 <= arr_get order_a k < 19.
Proof.
  intros k Hk.
  pose proof (allz_range 0 19 (fun k => (0 <=? arr_get order_a k) && (arr_get order_a k <? 19)) ltac:(vm_compute; reflexivity) k Hk) as H.
  cbn beta in H. apply andb_prop in H as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
Qed.
Lemma order_a_onto : forall i, 0 <= i < 19 -> exists k, 0 <= k < 19 /\ arr_get order_a k = i.
Proof.
  intros i Hi.
  pose proof (allz_range 0 19 (fun i => anyz 0 19%nat (fun k => arr_get order_a k =? i)) ltac:(vm_compute; reflexivity) i Hi) as H.
  cbn beta in H. destruct (anyz_true _ _ _ H) as [k [Hk E]]. apply Z.eqb_eq in E. exists k. split; [cbn in Hk; lia|exact E].
Qed.





Lemma dist_op_facts : forall op, 16 <= op <= 29 ->
  Z.land op 240 <> 0 /\ Z.land op 64 = 0 /\ Z.land op 15 = op - 16 /\ Z.land op 16 <> 0.
Proof.
  intros op Hop.
  pose proof (allz_range 16 30 (fun op => negb (Z.land op 240 =? 0) && (Z.land op 64 =? 0) && (Z.land op 15 =? op - 16) && negb (Z.land op 16 =? 0))
                ltac:(vm_compute; reflexivity) op ltac:(lia)) as H.
  cbn beta in H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Bool.negb_true_iff in H1. apply Z.eqb_neq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3.
  apply Bool.negb_true_iff in H4. apply Z.eqb_neq in H4. repeat split; assumption.
Qed.

Lemma len_op_facts : forall op, 16 <= op <= 21 ->
  Z.land op 240 <> 0 /\ Z.land op 64 = 0 /\ Z.land op 15 = op - 16 /\ Z.land op 16 <> 0 /\ Z.land op 32 = 0.
Proof.
  intros op Hop.
  pose proof (allz_range 16 22 (fun op => negb (Z.land op 240 =? 0) && (Z.land op 64 =? 0) && (Z.land op 15 =? op - 16) && negb (Z.land op 16 =? 0) && (Z.land op 32 =? 0))
                ltac:(vm_compute; reflexivity) op ltac:(lia)) as H.
  cbn beta in H. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Bool.negb_true_iff in H1. apply Z.eqb_neq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3.
  apply Bool.negb_true_iff in H4. apply Z.eqb_neq in H4. apply Z.eqb_eq in H5. repeat split; assumption.
Qed.


Lemma notlink_land240 : forall ty e,
  ((exists sy, 0 <= sy < nsyms ty /\ code_op e = fst (sym_entry ty sy) /\ code_val e = snd (sym_entry ty sy)) \/ code_op e = 64) ->
  ty <> CODES -> code_op e <> 0 -> Z.land (code_op e) 240 <> 0.
Proof.
  intros ty e [[sy (Hsy & Hop & Hv)]|Hop] Hty Hnz.
  - destruct ty; [congruence| |].
    + cbn [nsyms] in Hsy. pose proof (lens_sym_cases sy Hsy) as L.
      destruct (sym_entry LENS sy) as [op v] eqn:Es. cbn [fst snd] in Hop, Hv. rewrite Hop. rewrite Hop in Hnz.
      destruct L as [[L _]|[[L _]|[(L & _)|[L|L]]]]; try lia.
      * rewrite L. discriminate.
      * exact (proj1 (len_op_facts op L)).
      * rewrite L. discriminate.
      * rewrite L. discriminate.
    + cbn [nsyms] in Hsy. pose proof (dists_sym_cases sy Hsy) as L.
      destruct (sym_entry DISTS sy) as [op v] eqn:Es. cbn [fst snd] in Hop, Hv. rewrite Hop.
      destruct L as [(L & _)|[L _]].
      * exact (proj1 (dist_op_facts op L)).
      * rewrite L. discriminate.
  - rewrite Hop. discriminate.
Qed.
