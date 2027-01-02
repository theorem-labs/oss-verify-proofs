(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItMath.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ItMath () := KReplay.lz_vm "##WTI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3divC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ItDefs2TM!s~yGR!u_>t!u_=powK!vy?2!sD=8positive!sKI3!tS=mul!sC=addC;!vQrMath8SigFacts4Root6GR_pos!v&@1C!y}78eq_ind_r!xGx4MAXL!tF86!tF%C:!v:~s9TM_nonneg!wJ~!wJ':TM_root_P!~/92eq!~->7div_posC4!sG&9micromega;ZifyClasses7rew_iff!t029Datatypes3nat00C!sE;6lengthK!se@2!sEA1!u;<6of_nat!u:B5mkrel!y+87iff_sym!t034Znat5Nat2Z7inj_iffK!w&;1!sc>9is!y#'!u:;>pow_po!sN'!x984True!x;>:pow!t6'!v&59SatDivModCZ_div!sP&!s,&!wB<4list01I!sw5:ZM!w-,!tX$!{H$!#9O3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!}D=!ur%1!sF<6option02!v{<8B!uI&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4find!w1I5!#3873a!y5%!|7@2K!t{@!}'02!t\D5Psatz06!sOK5!sOK!tIL7!sOK!z]?3Pol!#ArH1!slC!t5D1!wGN!sR7!#4f+3!sD@!}lJ!~^F!w{7!#3x25!smE3!smF!#Eq<Dmul_le_mono!#9\&r!#AA~!#AA%7GR_MAXL!t9~!t9'9find_code!#BS9x00!#KzxNZ!#GYxApos!#G=~ts5Anext!u4x6islong!t&x3Pfx!#C|9x01!#IX~!#IX&found_!uW$!{@~!{@'Pfx_lowe!}h~!}h+;no_straddle".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pow2_split : forall a b, 0 <= b <= a -> 2 ^ a = 2 ^ (a - b) * 2 ^ b.
Proof. intros a b H. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.

Section SigFacts.
  Variable wl : list Z.
  Hypothesis HW : forall l, 0 <= W wl l.
  Hypothesis Hlen : length wl = 16%nat.
  #[local] Set Default Proof Using "HW Hlen".

  Local Notation W := (W wl).
  Local Notation OFF := (OFF wl).
  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation MINL := (MINL wl).
  Local Notation TM := (TM wl).
  Local Notation LEFT := (LEFT wl).
  Local Notation len_at := (len_at wl).
  Local Notation rank_at := (rank_at wl).
  Local Notation Apos := (Apos wl).
  Local Notation code := (code wl).
  Local Notation hf := (hf wl).

  Lemma W_above15 : forall l, 15 < l -> W l = 0.
  Proof. intros l Hl. unfold ItDefs.W. apply nth_overflow. rewrite Hlen. lia. Qed.

  Lemma NZ_eq : NZ = OFF 16.
  Proof. exact (@eq_refl Z (OFF 16)). Qed.

  Lemma OFF_1 : OFF 1 = 0.
  Proof. unfold ItDefs.OFF. apply sumz_nil. lia. Qed.
  Lemma OFF_step : forall l, 1 <= l -> OFF (l + 1) = OFF l + W l.
  Proof. intros l Hl. unfold ItDefs.OFF. apply sumz_snoc. lia. Qed.
  Lemma OFF_mono : forall l l', 1 <= l <= l' -> OFF l <= OFF l'.
  Proof. intros l l' H. unfold ItDefs.OFF. apply sumz_mono_hi; [intros; apply HW | lia]. Qed.
  Lemma OFF_nonneg : forall l, 0 <= OFF l.
  Proof. intros l. unfold ItDefs.OFF. apply sumz_nonneg. intros; apply HW. Qed.
  Lemma OFF_diff : forall l l', 1 <= l <= l' -> OFF l' = OFF l + sumz (fun i => W i) l l'.
  Proof.
    intros l l' H. unfold ItDefs.OFF. exact (sumz_split _ 1 l l' ltac:(lia)).
  Qed.

  Lemma OFF_flat : forall l l', 1 <= l <= l' -> OFF l' = OFF l ->
    forall i, l <= i < l' -> W i = 0.
  Proof.
    intros l l' H E i Hi.
    pose proof (OFF_mono l i ltac:(lia)). pose proof (OFF_mono (i + 1) l' ltac:(lia)).
    rewrite OFF_step in H1 by lia. pose proof (HW i). lia.
  Qed.

  Lemma len_at_spec : forall k, 0 <= k < NZ ->
    1 <= len_at k <= 15 /\ OFF (len_at k) <= k < OFF (len_at k + 1).
  Proof.
    intros k Hk. unfold ItDefs.len_at.
    set (p := fun l => k <? OFF (l + 1)).
    assert (Pf : forall x, p x = false -> OFF (x + 1) <= k) by (intros x; unfold p; rewrite Z.ltb_ge; tauto).
    assert (Pt : forall x, p x = true -> k < OFF (x + 1)) by (intros x; unfold p; rewrite Z.ltb_lt; tauto).
    clearbody p.
    pose proof (zsearch_bound p 1 15) as B. change (1 + Z.of_nat 15) with 16 in B.
    destruct (zsearch_cases p 1 15) as [E|[Hlt Hp]].
    - exfalso. change (1 + Z.of_nat 15) with 16 in E.
      assert (H : p 15 = false) by (apply (zsearch_before p 1 15); lia).
      apply Pf in H. rewrite NZ_eq in Hk. change (15 + 1) with 16 in H. lia.
    - change (1 + Z.of_nat 15) with 16 in Hlt.
      split; [lia|]. split.
      + destruct (Z.eq_dec (zsearch p 1 15) 1) as [E1|E1].
        * rewrite E1, OFF_1. lia.
        * assert (Hb : p (zsearch p 1 15 - 1) = false) by (apply (zsearch_before p 1 15); lia).
          apply Pf in Hb. replace (zsearch p 1 15 - 1 + 1) with (zsearch p 1 15) in Hb by lia. exact Hb.
      + apply Pt in Hp. exact Hp.
  Qed.

  Lemma len_at_unique : forall k l, 1 <= l <= 15 -> OFF l <= k < OFF (l + 1) -> len_at k = l.
  Proof.
    intros k l Hl Hk. unfold ItDefs.len_at. apply zsearch_eq.
    - cbn. lia.
    - apply Z.ltb_lt. lia.
    - intros i Hi. apply Z.ltb_ge. pose proof (OFF_mono (i + 1) l ltac:(lia)). lia.
  Qed.

  Lemma rank_at_spec : forall k, 0 <= k < NZ -> 0 <= rank_at k < W (len_at k).
  Proof.
    intros k Hk. pose proof (len_at_spec k Hk) as [Hl Ho]. unfold ItDefs.rank_at.
    rewrite OFF_step in Ho by lia. lia.
  Qed.

  Lemma len_at_mono : forall k k', 0 <= k <= k' -> k' < NZ -> len_at k <= len_at k'.
  Proof.
    intros k k' Hk Hk'.
    pose proof (len_at_spec k ltac:(lia)) as [A1 A2]. pose proof (len_at_spec k' ltac:(lia)) as [B1 B2].
    destruct (Z.le_gt_cases (len_at k) (len_at k')) as [H|H]; [exact H|].
    pose proof (OFF_mono (len_at k' + 1) (len_at k) ltac:(lia)). lia.
  Qed.

  Lemma MAXL_spec :
    0 <= MAXL <= 15 /\ (forall l, MAXL < l -> W l = 0) /\ (1 <= MAXL -> 1 <= W MAXL).
  Proof.
    unfold ItDefs.MAXL. set (q := fun i => negb (W (15 - i) =? 0)).
    assert (Qf : forall x, q x = false -> W (15 - x) = 0).
    { intros x; unfold q. destruct (Z.eqb_spec (W (15 - x)) 0); [intros _; assumption | intros X; discriminate X]. }
    assert (Qt : forall x, q x = true -> W (15 - x) <> 0).
    { intros x; unfold q. destruct (Z.eqb_spec (W (15 - x)) 0); [intros X; discriminate X | intros _; assumption]. }
    clearbody q.
    pose proof (zsearch_bound q 0 15) as B. change (0 + Z.of_nat 15) with 15 in B.
    split; [lia|]. split.
    - intros l Hl. destruct (Z.le_gt_cases l 15) as [H15|H15]; [|apply W_above15; lia].
      assert (Hq : q (15 - l) = false) by (apply (zsearch_before q 0 15); lia).
      apply Qf in Hq. replace (15 - (15 - l)) with l in Hq by lia. exact Hq.
    - intros H1. assert (Hq : q (zsearch q 0 15) = true) by (apply zsearch_found; change (0 + Z.of_nat 15) with 15; lia).
      apply Qt in Hq. pose proof (HW (15 - zsearch q 0 15)). lia.
  Qed.

  Lemma MINL_spec : 1 <= MAXL ->
    1 <= MINL <= MAXL /\ 1 <= W MINL /\ (forall l, 1 <= l < MINL -> W l = 0).
  Proof.
    intros HM. pose proof MAXL_spec as [M1 [M2 M3]]. unfold ItDefs.MINL.
    set (q := fun l => negb (W l =? 0)).
    assert (Qf : forall x, q x = false -> W x = 0).
    { intros x; unfold q. destruct (Z.eqb_spec (W x) 0); [intros _; assumption | intros X; discriminate X]. }
    assert (Qt : forall x, q x = true -> W x <> 0).
    { intros x; unfold q. destruct (Z.eqb_spec (W x) 0); [intros X; discriminate X | intros _; assumption]. }
    clearbody q.
    set (n := Z.to_nat (MAXL - 1)) in *.
    assert (Hn : Z.of_nat n = MAXL - 1) by lia.
    pose proof (zsearch_bound q 1 n) as B. rewrite Hn in B.
    assert (Hbefore : forall l, 1 <= l < zsearch q 1 n -> W l = 0).
    { intros l Hl. apply Qf. apply (zsearch_before q 1 n). exact Hl. }
    destruct (zsearch_cases q 1 n) as [E|[Hlt Hq]].
    - rewrite Hn in E. replace (1 + (MAXL - 1)) with MAXL in E by lia. rewrite E in *.
      split; [lia|]. split; [apply M3; lia|]. exact Hbefore.
    - rewrite Hn in Hlt. split; [lia|]. split; [|exact Hbefore].
      apply Qt in Hq. pose proof (HW (zsearch q 1 n)). lia.
  Qed.

  Lemma OFF_above_MAXL : forall l, MAXL + 1 <= l -> 1 <= MAXL -> OFF l = NZ.
  Proof.
    intros l Hl HM. pose proof MAXL_spec as [M1 [M2 M3]]. unfold ItDefs.NZ.
    destruct (Z.le_gt_cases l 16).
    - rewrite (OFF_diff l 16) by lia. rewrite (sumz_zero (fun i => W i)); [lia|]. intros i Hi. apply M2. lia.
    - rewrite (OFF_diff 16 l) by lia. rewrite (sumz_zero (fun i => W i)); [lia|]. intros i Hi. apply M2. lia.
  Qed.

  Lemma OFF_MAXL : 1 <= MAXL -> OFF MAXL = NZ - W MAXL.
  Proof.
    intros HM. pose proof (OFF_above_MAXL (MAXL + 1) ltac:(lia) HM). rewrite OFF_step in H by lia. lia.
  Qed.

  Lemma NZ_pos : 1 <= MAXL -> 1 <= NZ.
  Proof.
    intros HM. pose proof MAXL_spec as [M1 [M2 M3]]. pose proof (OFF_MAXL HM). pose proof (OFF_nonneg MAXL). lia.
  Qed.

  Lemma NZ_zero : MAXL = 0 -> NZ = 0.
  Proof.
    intros HM. pose proof MAXL_spec as [M1 [M2 M3]]. unfold ItDefs.NZ, ItDefs.OFF.
    apply sumz_zero. intros i Hi. apply M2. lia.
  Qed.

  Lemma MAXL_pos_of_NZ : forall k, 0 <= k < NZ -> 1 <= MAXL.
  Proof.
    intros k Hk. pose proof MAXL_spec as [M1 _].
    destruct (Z.eq_dec MAXL 0) as [E|E]; [pose proof (NZ_zero E); lia|lia].
  Qed.

  Lemma OFF_below_MINL : forall l, 1 <= l <= MINL -> 1 <= MAXL -> OFF l = 0.
  Proof.
    intros l Hl HM. pose proof (MINL_spec HM) as [A [B C]]. unfold ItDefs.OFF.
    apply sumz_zero. intros i Hi. apply C. lia.
  Qed.

  Lemma len_at_0 : 1 <= MAXL -> len_at 0 = MINL.
  Proof.
    intros HM. pose proof MAXL_spec as [M1 _]. pose proof (MINL_spec HM) as [A [B C]]. apply len_at_unique; [lia|].
    rewrite OFF_step by lia. rewrite OFF_below_MINL by lia. lia.
  Qed.

  Lemma len_at_last : 1 <= MAXL -> len_at (NZ - 1) = MAXL.
  Proof.
    intros HM. pose proof MAXL_spec as [M1 [M2 M3]]. apply len_at_unique; [lia|].
    rewrite (OFF_above_MAXL (MAXL + 1)) by lia. rewrite OFF_MAXL by lia. specialize (M3 HM). lia.
  Qed.

  Lemma len_at_range : forall k, 0 <= k < NZ -> MINL <= len_at k <= MAXL.
  Proof.
    intros k Hk. pose proof MAXL_spec as [M1 [M2 M3]].
    pose proof (MAXL_pos_of_NZ k Hk) as HM.
    rewrite <- (len_at_0 HM), <- (len_at_last HM). split; apply len_at_mono; lia.
  Qed.

  Lemma len_at_step : forall k, 0 <= k -> k + 1 < NZ ->
    (rank_at k + 1 < W (len_at k) /\ len_at (k + 1) = len_at k /\ rank_at (k + 1) = rank_at k + 1) \/
    (rank_at k + 1 = W (len_at k) /\ len_at k < len_at (k + 1) /\ rank_at (k + 1) = 0 /\
     forall l, len_at k < l < len_at (k + 1) -> W l = 0).
  Proof.
    intros k Hk Hk1.
    pose proof (len_at_spec k ltac:(lia)) as [A1 A2]. pose proof (rank_at_spec k ltac:(lia)) as R.
    pose proof (len_at_spec (k + 1) ltac:(lia)) as [B1 B2].
    pose proof (OFF_step (len_at k) ltac:(lia)) as OS.
    destruct (Z.lt_ge_cases (rank_at k + 1) (W (len_at k))) as [H|H].
    - left. assert (E : len_at (k + 1) = len_at k).
      { apply len_at_unique; [lia|]. unfold ItDefs.rank_at in H. lia. }
      split; [exact H|]. split; [exact E|]. unfold ItDefs.rank_at. rewrite E. lia.
    - right. unfold ItDefs.rank_at in H, R |- *.
      assert (Hk1e : k + 1 = OFF (len_at k + 1)) by lia.
      assert (Hlt : len_at k < len_at (k + 1)).
      { destruct (Z.lt_ge_cases (len_at k) (len_at (k + 1))) as [X|X]; [exact X|].
        pose proof (OFF_mono (len_at (k + 1) + 1) (len_at k + 1) ltac:(lia)). lia. }
      pose proof (OFF_mono (len_at k + 1) (len_at (k + 1)) ltac:(lia)) as Hm.
      assert (E : OFF (len_at (k + 1)) = OFF (len_at k + 1)) by lia.
      split; [lia|]. split; [exact Hlt|]. split; [lia|].
      intros l Hl. apply (OFF_flat (len_at k + 1) (len_at (k + 1))); [lia| exact E | lia].
  Qed.

  Lemma last_iff : forall k, 0 <= k < NZ ->
    (k = NZ - 1 <-> (rank_at k + 1 = W (len_at k) /\ len_at k = MAXL)).
  Proof.
    intros k Hk. pose proof MAXL_spec as [M1 [M2 M3]].
    pose proof (MAXL_pos_of_NZ k Hk) as HM.
    pose proof (OFF_MAXL HM) as OM. split.
    - intros ->. rewrite (len_at_last HM). split; [|reflexivity]. unfold ItDefs.rank_at. rewrite (len_at_last HM). lia.
    - intros [R L]. unfold ItDefs.rank_at in R. rewrite L in R. lia.
  Qed.

  Lemma TM_0 : TM 0 = 0.
  Proof. unfold ItDefs.TM. apply sumz_nil. lia. Qed.
  Lemma TM_step : forall l, 0 <= l -> TM (l + 1) = TM l + W (l + 1) * 2 ^ (MAXL - (l + 1)).
  Proof. intros l Hl. unfold ItDefs.TM. rewrite sumz_snoc by lia. reflexivity. Qed.
  Lemma TM_step' : forall l, 1 <= l -> TM l = TM (l - 1) + W l * 2 ^ (MAXL - l).
  Proof. intros l Hl. pose proof (TM_step (l - 1) ltac:(lia)). replace (l - 1 + 1) with l in H by lia. exact H. Qed.
  Lemma TM_nonneg : forall l, 0 <= TM l.
  Proof. intros l. unfold ItDefs.TM. apply sumz_nonneg. intros i Hi. pose proof (HW i). pose proof (Z.pow_nonneg 2 (MAXL - i)). nia. Qed.
  Lemma TM_mono : forall l l', 0 <= l <= l' -> TM l <= TM l'.
  Proof.
    intros l l' H. unfold ItDefs.TM. apply sumz_mono_hi; [|lia].
    intros i Hi. pose proof (HW i). pose proof (Z.pow_nonneg 2 (MAXL - i)). nia.
  Qed.
  Lemma TM_diff : forall l l', 0 <= l <= l' ->
    TM l' = TM l + sumz (fun i => W i * 2 ^ (MAXL - i)) (l + 1) (l' + 1).
  Proof. intros l l' H. unfold ItDefs.TM. apply sumz_split. lia. Qed.
  Lemma TM_flat : forall l l', 0 <= l <= l' -> (forall i, l < i <= l' -> W i = 0) -> TM l' = TM l.
  Proof.
    intros l l' H Hz. rewrite (TM_diff l l') by lia. rewrite sumz_zero; [lia|]. intros i Hi. rewrite Hz by lia. lia.
  Qed.

  Lemma TM_mod : forall l m, 0 <= l <= m -> m <= MAXL -> TM l mod 2 ^ (MAXL - m) = 0.
  Proof.
    intros l m H Hm. remember (Z.to_nat l) as n eqn:Hn. revert l H Hn.
    induction n as [|n IH]; intros l H Hn.
    - replace l with 0 by lia. rewrite TM_0. apply Z.mod_0_l. apply Z.pow_nonzero; lia.
    - rewrite (TM_step' l) by lia.
      rewrite Z.add_mod by (apply Z.pow_nonzero; lia). rewrite (IH (l - 1)) by lia.
      rewrite (pow2_split (MAXL - l) (MAXL - m)) by lia.
      rewrite Z.mul_assoc, Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.mod_0_l. apply Z.pow_nonzero; lia.
  Qed.

  Lemma LEFT_TM : LEFT = 2 ^ (15 - MAXL) * (2 ^ MAXL - TM MAXL).
  Proof.
    pose proof MAXL_spec as [M1 [M2 M3]]. unfold ItDefs.LEFT, ItDefs.TM.
    rewrite (sumz_split _ 1 (MAXL + 1) 16) by lia.
    rewrite (sumz_zero _ (MAXL + 1) 16) by (intros i Hi; rewrite M2 by lia; lia).
    rewrite (sumz_ext (fun l => W l * 2 ^ (15 - l)) (fun l => (W l * 2 ^ (MAXL - l)) * 2 ^ (15 - MAXL)) 1 (MAXL + 1)).
    2:{ intros i Hi. rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia. f_equal. f_equal. lia. }
    rewrite sumz_scale. rewrite Z.mul_sub_distr_l, <- Z.pow_add_r by lia.
    replace (15 - MAXL + MAXL) with 15 by lia. lia.
  Qed.

  Lemma LEFT_sign :
    (LEFT < 0 <-> 2 ^ MAXL < TM MAXL) /\ (LEFT = 0 <-> TM MAXL = 2 ^ MAXL) /\ (0 < LEFT <-> TM MAXL < 2 ^ MAXL).
  Proof.
    pose proof MAXL_spec as [M1 _]. rewrite LEFT_TM.
    pose proof (pow2_pos (15 - MAXL) ltac:(lia)). nia.
  Qed.

  Lemma Apos_0 : 1 <= MAXL -> Apos 0 = 0.
  Proof.
    intros HM. pose proof (MINL_spec HM) as [A [B C]]. unfold ItDefs.Apos.
    rewrite (len_at_0 HM). unfold ItDefs.rank_at. rewrite (len_at_0 HM), (OFF_below_MINL MINL) by lia.
    rewrite (TM_flat 0 (MINL - 1)), TM_0; [lia|lia|]. intros i Hi. apply C. lia.
  Qed.

  Lemma Apos_bounds : forall k, 0 <= k < NZ ->
    TM (len_at k - 1) <= Apos k /\ Apos k + 2 ^ (MAXL - len_at k) <= TM (len_at k).
  Proof.
    intros k Hk. pose proof (rank_at_spec k Hk) as R. pose proof (len_at_spec k Hk) as [L _].
    unfold ItDefs.Apos. rewrite (TM_step' (len_at k)) by lia.
    pose proof (Z.pow_nonneg 2 (MAXL - len_at k)). nia.
  Qed.

  Lemma Apos_nonneg : forall k, 0 <= k < NZ -> 0 <= Apos k.
  Proof. intros k Hk. pose proof (Apos_bounds k Hk). pose proof (TM_nonneg (len_at k - 1)). lia. Qed.

  Lemma Apos_le_TM : forall k, 0 <= k < NZ -> Apos k + 2 ^ (MAXL - len_at k) <= TM MAXL.
  Proof.
    intros k Hk. pose proof (Apos_bounds k Hk). pose proof (len_at_range k Hk). pose proof (len_at_spec k Hk) as [L _].
    pose proof (TM_mono (len_at k) MAXL ltac:(lia)). lia.
  Qed.

  Lemma Apos_step : forall k, 0 <= k -> k + 1 < NZ -> Apos (k + 1) = Apos k + 2 ^ (MAXL - len_at k).
  Proof.
    intros k Hk Hk1. unfold ItDefs.Apos.
    destruct (len_at_step k Hk Hk1) as [[A [B C]]|[A [B [C D]]]].
    - rewrite B, C. lia.
    - rewrite C. pose proof (len_at_spec k ltac:(lia)) as [L1 _]. pose proof (len_at_spec (k+1) ltac:(lia)) as [L2 _].
      rewrite (TM_flat (len_at k) (len_at (k + 1) - 1)); [|lia|intros; apply D; lia].
      rewrite (TM_step' (len_at k)) by lia. rewrite <- A. lia.
  Qed.

  Lemma Apos_last : 1 <= MAXL -> Apos (NZ - 1) + 2 ^ (MAXL - len_at (NZ - 1)) = TM MAXL.
  Proof.
    intros HM. pose proof (NZ_pos HM). rewrite (len_at_last HM). unfold ItDefs.Apos, ItDefs.rank_at. rewrite (len_at_last HM).
    rewrite (OFF_MAXL HM). rewrite (TM_step' MAXL) by lia. replace (MAXL - MAXL) with 0 by lia. change (2 ^ 0) with 1. lia.
  Qed.

  Definition Anext (k : Z) : Z := Apos k + 2 ^ (MAXL - len_at k).

  Lemma Anext_eq : forall k, 0 <= k < NZ ->
    Anext k = (if k + 1 <? NZ then Apos (k + 1) else TM MAXL).
  Proof.
    intros k Hk. unfold Anext. destruct (Z.ltb_spec (k + 1) NZ).
    - symmetry. apply Apos_step; lia.
    - pose proof (MAXL_pos_of_NZ k Hk) as HM.
      replace k with (NZ - 1) by lia. apply Apos_last. exact HM.
  Qed.

  Lemma Apos_mono : forall k k', 0 <= k <= k' -> k' < NZ -> Apos k <= Apos k'.
  Proof.
    intros k k' H Hk'. remember (Z.to_nat (k' - k)) as n eqn:Hn. revert k' H Hk' Hn.
    induction n as [|n IH]; intros k' H Hk' Hn.
    - replace k' with k by lia. lia.
    - pose proof (IH (k' - 1) ltac:(lia) ltac:(lia) ltac:(lia)).
      pose proof (Apos_step (k' - 1) ltac:(lia) ltac:(lia)). replace (k' - 1 + 1) with k' in H1 by lia.
      pose proof (Z.pow_nonneg 2 (MAXL - len_at (k' - 1))). lia.
  Qed.

  Lemma Apos_lt : forall k k', 0 <= k < k' -> k' < NZ -> Anext k <= Apos k'.
  Proof.
    intros k k' H Hk'. unfold Anext. rewrite <- Apos_step by lia. apply Apos_mono; lia.
  Qed.

  Lemma Apos_mod : forall k, 0 <= k < NZ -> Apos k mod 2 ^ (MAXL - len_at k) = 0.
  Proof.
    intros k Hk. pose proof (len_at_spec k Hk) as [L _]. pose proof (len_at_range k Hk). unfold ItDefs.Apos.
    rewrite Z.add_mod by (apply Z.pow_nonzero; lia). rewrite Z.mod_mul by (apply Z.pow_nonzero; lia).
    rewrite (TM_mod (len_at k - 1) (len_at k)) by lia. apply Z.mod_0_l. apply Z.pow_nonzero; lia.
  Qed.

  Lemma code_mul : forall k, 0 <= k < NZ -> code k * 2 ^ (MAXL - len_at k) = Apos k.
  Proof.
    intros k Hk. unfold ItDefs.code. pose proof (Apos_mod k Hk).
    pose proof (Z.div_mod (Apos k) (2 ^ (MAXL - len_at k)) ltac:(apply Z.pow_nonzero; pose proof (len_at_range k Hk); lia)). lia.
  Qed.

  Lemma code_nonneg : forall k, 0 <= k < NZ -> 0 <= code k.
  Proof. intros k Hk. unfold ItDefs.code. apply Z.div_pos; [apply Apos_nonneg; exact Hk| apply pow2_pos; pose proof (len_at_range k Hk); lia]. Qed.

  Lemma code_bound : TM MAXL <= 2 ^ MAXL -> forall k, 0 <= k < NZ -> code k + 1 <= 2 ^ len_at k.
  Proof.
    intros HK k Hk. pose proof (Apos_le_TM k Hk). pose proof (code_mul k Hk). pose proof (len_at_range k Hk).
    pose proof (len_at_spec k Hk) as [L _].
    rewrite (pow2_split MAXL (MAXL - len_at k)) in HK by lia. replace (MAXL - (MAXL - len_at k)) with (len_at k) in HK by lia.
    pose proof (pow2_pos (MAXL - len_at k) ltac:(lia)). nia.
  Qed.

  Lemma code_succ_lt : TM MAXL <= 2 ^ MAXL -> forall k, 0 <= k -> k + 1 < NZ -> code k + 1 < 2 ^ len_at k.
  Proof.
    intros HK k Hk Hk1. pose proof (Apos_step k Hk Hk1). pose proof (code_mul k ltac:(lia)).
    pose proof (Apos_le_TM (k + 1) ltac:(lia)). pose proof (len_at_range k ltac:(lia)). pose proof (len_at_range (k+1) ltac:(lia)).
    pose proof (len_at_spec k ltac:(lia)) as [L _].
    pose proof (pow2_pos (MAXL - len_at (k + 1)) ltac:(lia)).
    rewrite (pow2_split MAXL (MAXL - len_at k)) in HK by lia. replace (MAXL - (MAXL - len_at k)) with (len_at k) in HK by lia.
    pose proof (pow2_pos (MAXL - len_at k) ltac:(lia)). nia.
  Qed.

  Lemma code_0 : 1 <= MAXL -> code 0 = 0.
  Proof. intros HM. unfold ItDefs.code. rewrite (Apos_0 HM). apply Zdiv_0_l. Qed.

  Lemma code_step : forall k, 0 <= k -> k + 1 < NZ ->
    code (k + 1) = (code k + 1) * 2 ^ (len_at (k + 1) - len_at k).
  Proof.
    intros k Hk Hk1. pose proof (len_at_mono k (k + 1) ltac:(lia) Hk1) as M.
    pose proof (len_at_range (k + 1) ltac:(lia)). pose proof (len_at_range k ltac:(lia)).
    pose proof (code_mul k ltac:(lia)) as C1. pose proof (code_mul (k + 1) ltac:(lia)) as C2.
    pose proof (Apos_step k Hk Hk1) as S.
    apply (Z.mul_reg_r _ _ (2 ^ (MAXL - len_at (k + 1)))); [apply Z.pow_nonzero; lia|].
    rewrite C2, S, <- C1. rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia.
    replace (len_at (k + 1) - len_at k + (MAXL - len_at (k + 1))) with (MAXL - len_at k) by lia. lia.
  Qed.

  Lemma hf_spec : TM MAXL <= 2 ^ MAXL -> forall k, 0 <= k < NZ -> hf k = rev (len_at k) (code k).
  Proof.
    intros HK k Hk. unfold ItDefs.hf.
    pose proof (MAXL_pos_of_NZ k Hk) as HM.
    destruct (Z.eqb_spec k 0) as [->|Hk0].
    - rewrite (code_0 HM), rev_0. reflexivity.
    - pose proof (code_succ_lt HK (k - 1) ltac:(lia) ltac:(lia)) as Hs.
      replace (k - 1 + 1) with k in Hs by lia.
      destruct (Z.ltb_spec (code (k - 1) + 1) (2 ^ len_at (k - 1))); [|lia].
      pose proof (code_step (k - 1) ltac:(lia) ltac:(lia)) as CS. replace (k - 1 + 1) with k in CS by lia.
      rewrite CS. pose proof (len_at_mono (k - 1) k ltac:(lia) ltac:(lia)).
      pose proof (len_at_spec (k - 1) ltac:(lia)) as [L _]. pose proof (code_nonneg (k - 1) ltac:(lia)).
      replace (len_at k) with (len_at (k - 1) + (len_at k - len_at (k - 1))) at 1 by lia.
      symmetry. apply rev_shift; lia.
  Qed.

  Lemma hf_N : 1 <= NZ -> hf NZ = (if code (NZ - 1) + 1 <? 2 ^ len_at (NZ - 1) then rev (len_at (NZ - 1)) (code (NZ - 1) + 1) else 0).
  Proof.
    intros H. unfold ItDefs.hf. destruct (Z.eqb_spec NZ 0) as [E|E]; [lia|reflexivity].
  Qed.

  Section Root.
    Variable root : Z.
    Hypothesis Hroot : MINL <= root <= MAXL.
    Hypothesis HM1 : 1 <= MAXL.
    #[local] Set Default Proof Using "HW Hlen Hroot HM1".

    Local Notation GR := (GR wl root).
    Local Notation Pfx := (Pfx wl root).
    Local Notation islong := (islong wl root).
    Local Notation newtable := (newtable wl root).
    Local Notation cstar := (cstar wl root).

    Lemma root_pos : 1 <= root.
    Proof. pose proof (MINL_spec HM1). lia. Qed.
    Lemma root_range : 1 <= root <= 15.
    Proof. pose proof (MINL_spec HM1). pose proof MAXL_spec. lia. Qed.
    Lemma GR_pos : 0 < GR.
    Proof. unfold ItDefs.GR. apply pow2_pos. lia. Qed.
    Lemma GR_MAXL : 2 ^ root * GR = 2 ^ MAXL.
    Proof. unfold ItDefs.GR. rewrite <- Z.pow_add_r by (pose proof root_pos; lia). f_equal. lia. Qed.

    Lemma islong_iff : forall k, 0 <= k < NZ -> (islong k = true <-> OFF (root + 1) <= k).
    Proof.
      intros k Hk. pose proof root_pos as RP. unfold ItDefs.islong. rewrite Z.ltb_lt. pose proof (len_at_spec k Hk) as [L O]. split.
      - intros H. pose proof (OFF_mono (root + 1) (len_at k) ltac:(lia)). lia.
      - intros H. destruct (Z.lt_ge_cases root (len_at k)) as [X|X]; [exact X|].
        pose proof (OFF_mono (len_at k + 1) (root + 1) ltac:(lia)). lia.
    Qed.

    Lemma Pfx_code : forall k, 0 <= k < NZ -> islong k = true ->
      Pfx k = code k / 2 ^ (len_at k - root).
    Proof.
      intros k Hk HL. unfold ItDefs.islong in HL. apply Z.ltb_lt in HL.
      unfold ItDefs.Pfx, ItDefs.GR. rewrite <- (code_mul k Hk). pose proof (len_at_range k Hk).
      rewrite (pow2_split (MAXL - root) (MAXL - len_at k)) by lia.
      replace (MAXL - root - (MAXL - len_at k)) with (len_at k - root) by lia.
      rewrite Z.div_mul_cancel_r; [reflexivity | apply Z.pow_nonzero; lia | apply Z.pow_nonzero; lia].
    Qed.

    Lemma Pfx_nonneg : forall k, 0 <= k < NZ -> 0 <= Pfx k.
    Proof. intros k Hk. unfold ItDefs.Pfx. apply Z.div_pos; [apply Apos_nonneg; exact Hk | apply GR_pos]. Qed.

    Lemma Pfx_bound : TM MAXL <= 2 ^ MAXL -> forall k, 0 <= k < NZ -> Pfx k < 2 ^ root.
    Proof.
      intros HK k Hk. unfold ItDefs.Pfx. apply Z.div_lt_upper_bound; [apply GR_pos|].
      rewrite (Z.mul_comm GR), GR_MAXL. pose proof (Apos_le_TM k Hk). pose proof (pow2_pos (MAXL - len_at k) ltac:(pose proof (len_at_range k Hk); lia)). lia.
    Qed.

    Lemma Apos_decomp : forall k, 0 <= k < NZ -> islong k = true ->
      Apos k = Pfx k * GR + (code k mod 2 ^ (len_at k - root)) * 2 ^ (MAXL - len_at k) /\
      0 <= code k mod 2 ^ (len_at k - root) < 2 ^ (len_at k - root) /\
      2 ^ (len_at k - root) * 2 ^ (MAXL - len_at k) = GR.
    Proof.
      intros k Hk HL. rewrite (Pfx_code k Hk HL). unfold ItDefs.islong in HL. apply Z.ltb_lt in HL.
      pose proof (len_at_range k Hk). rewrite <- (code_mul k Hk).
      assert (E : 2 ^ (len_at k - root) * 2 ^ (MAXL - len_at k) = GR).
      { unfold ItDefs.GR. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      split; [|split; [apply Z.mod_pos_bound; apply pow2_pos; lia| exact E]].
      rewrite <- E. pose proof (Z.div_mod (code k) (2 ^ (len_at k - root)) ltac:(apply Z.pow_nonzero; lia)). nia.
    Qed.

    Lemma no_straddle : forall k, 0 <= k < NZ -> islong k = true -> Anext k <= (Pfx k + 1) * GR.
    Proof.
      intros k Hk HL. unfold Anext. pose proof (Apos_decomp k Hk HL) as [D [B E]].
      pose proof (pow2_pos (MAXL - len_at k) ltac:(pose proof (len_at_range k Hk); lia)). nia.
    Qed.

    Lemma Pfx_lower : forall k, 0 <= k < NZ -> Pfx k * GR <= Apos k < (Pfx k + 1) * GR.
    Proof.
      intros k Hk. unfold ItDefs.Pfx. pose proof GR_pos.
      pose proof (Z.div_mod (Apos k) GR ltac:(lia)). pose proof (Z.mod_pos_bound (Apos k) GR ltac:(lia)). nia.
    Qed.

    Lemma islong_mono : forall k k', 0 <= k <= k' -> k' < NZ -> islong k = true -> islong k' = true.
    Proof.
      intros k k' H Hk' HL. unfold ItDefs.islong in *. apply Z.ltb_lt in HL. apply Z.ltb_lt.
      pose proof (len_at_mono k k' H Hk'). lia.
    Qed.

    Lemma Pfx_mono : forall k k', 0 <= k <= k' -> k' < NZ -> Pfx k <= Pfx k'.
    Proof.
      intros k k' H Hk'. unfold ItDefs.Pfx. apply Z.div_le_mono; [apply GR_pos | apply Apos_mono; lia].
    Qed.

    Lemma Pfx_step : forall k, 0 <= k -> k + 1 < NZ -> islong k = true ->
      Pfx (k + 1) = Pfx k \/ (Pfx (k + 1) = Pfx k + 1 /\ Apos (k + 1) = (Pfx k + 1) * GR).
    Proof.
      intros k Hk Hk1 HL. pose proof (no_straddle k ltac:(lia) HL) as NS. unfold Anext in NS.
      rewrite <- (Apos_step k Hk Hk1) in NS.
      pose proof (Pfx_lower k ltac:(lia)) as [A1 A2]. pose proof (Pfx_lower (k + 1) ltac:(lia)) as [B1 B2].
      pose proof (Apos_mono k (k + 1) ltac:(lia) Hk1). pose proof GR_pos.
      destruct (Z.eq_dec (Apos (k + 1)) ((Pfx k + 1) * GR)) as [E|E].
      - right. split; [|exact E]. rewrite E in B1, B2.
        assert (Pfx k + 1 - 1 < Pfx (k + 1)) by nia. assert (Pfx (k + 1) < Pfx k + 2) by nia. lia.
      - left. assert (Apos (k + 1) < (Pfx k + 1) * GR) by lia.
        assert (Pfx (k + 1) < Pfx k + 1) by nia. assert (Pfx k - 1 < Pfx (k + 1)) by nia. lia.
    Qed.

    Definition K0 : Z := OFF (root + 1).

    Lemma K0_range : 0 <= K0 <= NZ.
    Proof.
      unfold K0. split; [apply OFF_nonneg|]. unfold ItDefs.NZ. apply OFF_mono. pose proof root_range. lia.
    Qed.

    Lemma Apos_K0 : K0 < NZ -> Apos K0 = TM root.
    Proof.
      intros HK. pose proof K0_range. pose proof root_range as RR. pose proof (len_at_spec K0 ltac:(lia)) as [L O].
      pose proof (proj2 (islong_iff K0 ltac:(lia)) ltac:(unfold K0; lia)) as HL.
      unfold ItDefs.islong in HL. apply Z.ltb_lt in HL.
      pose proof (OFF_mono (root + 1) (len_at K0) ltac:(lia)) as M. fold K0 in M.
      assert (E : OFF (len_at K0) = K0) by lia.
      unfold ItDefs.Apos, ItDefs.rank_at. rewrite E, Z.sub_diag, Z.mul_0_l, Z.add_0_r.
      apply TM_flat; [lia|]. intros i Hi.
      apply (OFF_flat (root + 1) (len_at K0)); [lia| unfold K0 in E |- *; lia | lia].
    Qed.

    Lemma TM_root_GR : TM root mod GR = 0.
    Proof. unfold ItDefs.GR. apply TM_mod; pose proof root_range; lia. Qed.

    Lemma group_start : forall k, 0 <= k < NZ -> newtable k = true -> Apos k = Pfx k * GR.
    Proof.
      intros k Hk HN. unfold ItDefs.newtable in HN.
      apply Bool.andb_true_iff in HN as [HL HN]. pose proof GR_pos as G.
      destruct (Z.eq_dec k 0) as [->|Hk0].
      { exfalso. unfold ItDefs.islong in HL. apply Z.ltb_lt in HL. rewrite (len_at_0 HM1) in HL. lia. }
      destruct (islong (k - 1)) eqn:E.
      - cbn [negb orb] in HN. apply Bool.negb_true_iff in HN.
        destruct (Z.eqb_spec (Pfx k) (Pfx (k - 1))) as [|NE]; [discriminate HN|].
        destruct (Pfx_step (k - 1) ltac:(lia) ltac:(lia) E) as [E'|[E1 E2]].
        + replace (k - 1 + 1) with k in E' by lia. congruence.
        + replace (k - 1 + 1) with k in E1, E2 by lia. rewrite E2, E1. reflexivity.
      - assert (Hk0' : k = K0).
        { pose proof (proj1 (islong_iff k Hk) HL).
          destruct (Z_le_gt_dec (OFF (root + 1)) (k - 1)) as [l|l].
          + pose proof (proj2 (islong_iff (k - 1) ltac:(lia)) l) as X. rewrite X in E. discriminate E.
          + unfold K0. lia. }
        subst k. rewrite Apos_K0 by lia. unfold ItDefs.Pfx. rewrite Apos_K0 by lia.
        pose proof TM_root_GR. pose proof (Z.div_mod (TM root) GR ltac:(lia)). lia.
    Qed.

    Local Notation lay := (lay wl root).
    Local Notation noff := (noff wl root).
    Local Notation curr := (curr wl root).
    Local Notation used := (used wl root).

    Lemma cstar_spec : forall P c0, 1 <= c0 <= MAXL - root ->
      c0 <= cstar P c0 <= MAXL - root /\
      (MAXL <= root + cstar P c0 \/ (P + 1) * GR <= TM (root + cstar P c0)) /\
      (forall c, c0 <= c < cstar P c0 -> root + c < MAXL /\ TM (root + c) < (P + 1) * GR).
    Proof.
      intros P c0 Hc0. pose proof root_range as RR. pose proof MAXL_spec as [MM _]. unfold ItDefs.cstar.
      set (p := fun c => (MAXL <=? root + c) || ((P + 1) * GR <=? TM (root + c))).
      assert (Pt : forall c, p c = true -> MAXL <= root + c \/ (P + 1) * GR <= TM (root + c)).
      { intros c. unfold p. rewrite Bool.orb_true_iff, !Z.leb_le. tauto. }
      assert (Pf : forall c, p c = false -> root + c < MAXL /\ TM (root + c) < (P + 1) * GR).
      { intros c. unfold p. rewrite Bool.orb_false_iff, !Z.leb_gt. tauto. }
      assert (Pm : p (MAXL - root) = true).
      { unfold p. apply Bool.orb_true_iff. left. apply Z.leb_le. lia. }
      clearbody p.
      pose proof (zsearch_bound p c0 16) as B. change (Z.of_nat 16) with 16 in B.
      assert (Hle : zsearch p c0 16 <= MAXL - root).
      { destruct (Z.le_gt_cases (zsearch p c0 16) (MAXL - root)) as [X|X]; [exact X|]. exfalso.
        pose proof (zsearch_before p c0 16 (MAXL - root) ltac:(lia)) as Y. rewrite Pm in Y. discriminate Y. }
      split; [lia|]. split.
      - apply Pt. apply zsearch_found. change (Z.of_nat 16) with 16. lia.
      - intros c Hc. apply Pf. apply (zsearch_before p c0 16). exact Hc.
    Qed.

    Lemma lay_0 : lay 0 = (0, root, 2 ^ root).
    Proof. reflexivity. Qed.

    Lemma lay_S : forall k, 0 <= k ->
      lay (k + 1) = (if newtable (k + 1)
                     then (noff k + 2 ^ curr k, cstar (Pfx (k + 1)) (len_at (k + 1) - root),
                           used k + 2 ^ cstar (Pfx (k + 1)) (len_at (k + 1) - root))
                     else lay k).
    Proof.
      intros k Hk. unfold ItDefs.noff, ItDefs.curr, ItDefs.used, ItDefs.lay.
      replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia. cbn [lay_n].
      replace (Z.of_nat (S (Z.to_nat k))) with (k + 1) by lia.
      destruct (lay_n wl root (Z.to_nat k)) as [[no cu] us]. reflexivity.
    Qed.

    Lemma lay_S_new : forall k, 0 <= k -> newtable (k + 1) = true ->
      noff (k + 1) = noff k + 2 ^ curr k /\
      curr (k + 1) = cstar (Pfx (k + 1)) (len_at (k + 1) - root) /\
      used (k + 1) = used k + 2 ^ curr (k + 1).
    Proof.
      intros k Hk HN. pose proof (lay_S k Hk) as E. rewrite HN in E.
      assert (E2 : curr (k + 1) = cstar (Pfx (k + 1)) (len_at (k + 1) - root)).
      { unfold ItDefs.curr at 1. rewrite E. reflexivity. }
      rewrite E2. unfold ItDefs.noff at 1. unfold ItDefs.used at 1. rewrite E. cbn [fst snd].
      repeat split; reflexivity.
    Qed.

    Lemma lay_S_same : forall k, 0 <= k -> newtable (k + 1) = false -> lay (k + 1) = lay k.
    Proof. intros k Hk HN. pose proof (lay_S k Hk) as E. rewrite HN in E. exact E. Qed.

    Lemma lay_same_proj : forall k, 0 <= k -> newtable (k + 1) = false ->
      noff (k + 1) = noff k /\ curr (k + 1) = curr k /\ used (k + 1) = used k.
    Proof.
      intros k Hk HN. unfold ItDefs.noff, ItDefs.curr, ItDefs.used. rewrite (lay_S_same k Hk HN). repeat split; reflexivity.
    Qed.

    Lemma newtable_long : forall k, newtable k = true -> islong k = true.
    Proof. intros k H. unfold ItDefs.newtable in H. apply Bool.andb_true_iff in H. tauto. Qed.

    Lemma not_newtable : forall k, 0 <= k -> k + 1 < NZ -> newtable (k + 1) = false -> islong (k + 1) = true ->
      islong k = true /\ Pfx (k + 1) = Pfx k.
    Proof.
      intros k Hk Hk1 HN HL. unfold ItDefs.newtable in HN. rewrite HL in HN. cbn [andb] in HN.
      apply Bool.orb_false_iff in HN as [A B]. replace (k + 1 - 1) with k in A, B by lia.
      apply Bool.negb_false_iff in A. apply Bool.negb_false_iff in B. apply Z.eqb_eq in B. split; assumption.
    Qed.

    Lemma lay_inv : forall k, 0 <= k < NZ ->
      (islong k = false -> noff k = 0 /\ curr k = root /\ used k = 2 ^ root) /\
      (islong k = true ->
         2 ^ root <= noff k /\ 1 <= len_at k - root <= curr k /\ curr k <= MAXL - root /\
         used k = noff k + 2 ^ curr k /\
         (MAXL <= root + curr k \/ (Pfx k + 1) * GR <= TM (root + curr k))).
    Proof.
      intros k Hk. remember (Z.to_nat k) as n eqn:Hn. revert k Hk Hn.
      induction n as [|n IH]; intros k Hk Hn.
      - replace k with 0 by lia. split.
        + intros _. unfold ItDefs.noff, ItDefs.curr, ItDefs.used. rewrite lay_0. repeat split; reflexivity.
        + intros HL. exfalso. unfold ItDefs.islong in HL. apply Z.ltb_lt in HL. rewrite (len_at_0 HM1) in HL. lia.
      - specialize (IH (k - 1) ltac:(lia) ltac:(lia)). destruct IH as [IHs IHl].
        replace k with (k - 1 + 1) by lia.
        destruct (newtable (k - 1 + 1)) eqn:HN.
        + pose proof (lay_S_new (k - 1) ltac:(lia) HN) as [E1 [E2 E3]].
          pose proof (newtable_long _ HN) as HL. split; [intros X; rewrite HL in X; discriminate X|]. intros _.
          pose proof HL as HL'. unfold ItDefs.islong in HL'. apply Z.ltb_lt in HL'.
          pose proof (len_at_range (k - 1 + 1) ltac:(lia)) as LR.
          pose proof (cstar_spec (Pfx (k - 1 + 1)) (len_at (k - 1 + 1) - root) ltac:(lia)) as [C1 [C2 C3]].
          rewrite <- E2 in C1, C2.
          assert (Hprev : 2 ^ root <= noff (k - 1) + 2 ^ curr (k - 1) /\ used (k - 1) = noff (k - 1) + 2 ^ curr (k - 1)).
          { destruct (islong (k - 1)) eqn:HLp.
            - destruct (IHl eq_refl) as [X1 [X2 [X3 [X4 _]]]]. pose proof (Z.pow_nonneg 2 (curr (k - 1))). lia.
            - destruct (IHs eq_refl) as [X1 [X2 X3]]. rewrite X1, X2, X3. lia. }
          destruct Hprev as [Hno Hus].
          split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. exact C2.
        + pose proof (lay_same_proj (k - 1) ltac:(lia) HN) as [E1 [E2 E3]]. rewrite E1, E2, E3.
          split.
          * intros HS. apply IHs. destruct (islong (k - 1)) eqn:X; [|reflexivity].
            rewrite (islong_mono (k - 1) (k - 1 + 1) ltac:(lia) ltac:(lia) X) in HS. discriminate HS.
          * intros HL. destruct (not_newtable (k - 1) ltac:(lia) ltac:(lia) HN HL) as [HLp HP].
            destruct (IHl HLp) as [X1 [X2 [X3 [X4 X5]]]]. rewrite HP.
            pose proof HL as HL'. unfold ItDefs.islong in HL'. apply Z.ltb_lt in HL'.
            assert (Hfit : len_at (k - 1 + 1) - root <= curr (k - 1)).
            { destruct X5 as [X5|X5]; [pose proof (len_at_range (k - 1 + 1) ltac:(lia)); lia|].
              pose proof (Pfx_lower (k - 1 + 1) ltac:(lia)) as [_ PL]. rewrite HP in PL.
              pose proof (Apos_bounds (k - 1 + 1) ltac:(lia)) as [AB _].
              destruct (Z.le_gt_cases (len_at (k - 1 + 1) - root) (curr (k - 1))) as [Y|Y]; [exact Y|]. exfalso.
              pose proof (TM_mono (root + curr (k - 1)) (len_at (k - 1 + 1) - 1) ltac:(pose proof root_range; lia)). lia. }
            repeat split; try lia.
    Qed.

    Lemma used_eq : forall k, 0 <= k < NZ -> used k = noff k + 2 ^ curr k.
    Proof.
      intros k Hk. destruct (lay_inv k Hk) as [A B]. destruct (islong k) eqn:E.
      - destruct (B eq_refl) as [_ [_ [_ [X _]]]]. exact X.
      - destruct (A eq_refl) as [X [Y Z']]. rewrite X, Y, Z'. reflexivity.
    Qed.

    Lemma curr_range : forall k, 0 <= k < NZ -> 1 <= curr k <= 15 /\ 0 <= len_at k - ItDefs.drop wl root k <= curr k /\ 0 <= noff k.
    Proof.
      intros k Hk. pose proof root_range. destruct (lay_inv k Hk) as [A B]. unfold ItDefs.drop. destruct (islong k) eqn:E.
      - destruct (B eq_refl) as [X1 [X2 [X3 [X4 X5]]]]. pose proof MAXL_spec. pose proof (Z.pow_nonneg 2 root). lia.
      - destruct (A eq_refl) as [X [Y Z']]. rewrite X, Y. unfold ItDefs.islong in E. apply Z.ltb_ge in E.
        pose proof (len_at_spec k Hk). lia.
    Qed.

    Lemma used_mono : forall k k', 0 <= k <= k' -> k' < NZ -> used k <= used k'.
    Proof.
      intros k k' H Hk'. remember (Z.to_nat (k' - k)) as n eqn:Hn. revert k' H Hk' Hn.
      induction n as [|n IH]; intros k' H Hk' Hn.
      - replace k' with k by lia. lia.
      - specialize (IH (k' - 1) ltac:(lia) ltac:(lia) ltac:(lia)). replace k' with (k' - 1 + 1) by lia.
        destruct (newtable (k' - 1 + 1)) eqn:HN.
        + pose proof (lay_S_new (k' - 1) ltac:(lia) HN) as [_ [_ E]]. rewrite E. pose proof (Z.pow_nonneg 2 (curr (k' - 1 + 1))). lia.
        + pose proof (lay_same_proj (k' - 1) ltac:(lia) HN) as [_ [_ E]]. rewrite E. exact IH.
    Qed.

    Lemma used_lower : forall k, 0 <= k < NZ -> 2 ^ root <= used k.
    Proof.
      intros k Hk. pose proof (used_mono 0 k ltac:(lia) ltac:(lia)). unfold ItDefs.used in H at 1. rewrite lay_0 in H. cbn [snd] in H. exact H.
    Qed.

    Lemma find_code : forall t, 0 <= t < TM MAXL -> exists k, 0 <= k < NZ /\ Apos k <= t < Anext k.
    Proof.
      intros t Ht. pose proof (NZ_pos HM1) as HN.
      set (p := fun k => t <? Anext k).
      assert (Pt : forall k, p k = true -> t < Anext k) by (intros k; unfold p; rewrite Z.ltb_lt; tauto).
      assert (Pf : forall k, p k = false -> Anext k <= t) by (intros k; unfold p; rewrite Z.ltb_ge; tauto).
      clearbody p.
      set (n := Z.to_nat NZ). assert (Hn : Z.of_nat n = NZ) by lia.
      pose proof (zsearch_bound p 0 n) as B. rewrite Hn in B.
      destruct (zsearch_cases p 0 n) as [E|[Hlt Hp]].
      - exfalso. rewrite Hn in E.
        assert (X : p (NZ - 1) = false) by (apply (zsearch_before p 0 n); lia). apply Pf in X.
        rewrite (Anext_eq (NZ - 1)) in X by lia. replace (NZ - 1 + 1) with NZ in X by lia.
        destruct (Z.ltb_spec NZ NZ); lia.
      - rewrite Hn in Hlt. exists (zsearch p 0 n). split; [lia|]. split; [|apply Pt; exact Hp].
        destruct (Z.eq_dec (zsearch p 0 n) 0) as [E0|E0].
        + rewrite E0. rewrite (Apos_0 HM1). lia.
        + assert (X : p (zsearch p 0 n - 1) = false) by (apply (zsearch_before p 0 n); lia). apply Pf in X.
          rewrite (Anext_eq (zsearch p 0 n - 1)) in X by lia. replace (zsearch p 0 n - 1 + 1) with (zsearch p 0 n) in X by lia.
          destruct (Z.ltb_spec (zsearch p 0 n) NZ); lia.
    Qed.

    Lemma TM_root_P0 : TM root = (TM root / GR) * GR.
    Proof. pose proof TM_root_GR. pose proof GR_pos. pose proof (Z.div_mod (TM root) GR ltac:(lia)). lia. Qed.

    Lemma found_long : forall j, 0 <= j < NZ -> TM root < Anext j -> islong j = true.
    Proof.
      intros j Hj Ht. pose proof K0_range as KR.
      destruct (Z.lt_ge_cases j K0) as [X|X].
      - exfalso. destruct (Z.eq_dec K0 NZ) as [E|E].
        +
          pose proof (Anext_eq j Hj) as AE.
          assert (Anext j <= TM MAXL).
          { rewrite AE. destruct (Z.ltb_spec (j + 1) NZ); [|lia]. pose proof (Apos_le_TM (j + 1) ltac:(lia)). pose proof (Z.pow_nonneg 2 (MAXL - len_at (j+1))). lia. }
          assert (TM MAXL = TM root).
          { apply TM_flat; [pose proof root_range; lia|]. intros i Hi.
            unfold K0 in E. rewrite NZ_eq in E.
            apply (OFF_flat (root + 1) 16); [pose proof root_range; lia| exact (eq_sym E) | pose proof MAXL_spec; lia]. }
          lia.
        + pose proof (Apos_lt j K0 ltac:(lia) ltac:(lia)). rewrite Apos_K0 in H by lia. lia.
      - apply (proj2 (islong_iff j Hj)). unfold K0 in X. exact X.
    Qed.

    Lemma found_short : forall j, 0 <= j < NZ -> Apos j < TM root -> islong j = false.
    Proof.
      intros j Hj Ht. pose proof K0_range as KR. destruct (islong j) eqn:E; [|reflexivity]. exfalso.
      pose proof (proj1 (islong_iff j Hj) E) as X. fold K0 in X.
      pose proof (Apos_mono K0 j ltac:(lia) ltac:(lia)). rewrite Apos_K0 in H by lia. lia.
    Qed.

    Lemma group_of : forall j, 0 <= j < NZ -> islong j = true ->
      exists g, 0 <= g <= j /\ newtable g = true /\ Pfx g = Pfx j /\
        (forall i, g <= i <= j -> lay i = lay g /\ Pfx i = Pfx g /\ islong i = true).
    Proof.
      intros j Hj HL. remember (Z.to_nat j) as n eqn:Hn. revert j Hj HL Hn.
      induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf); intros j Hj HL Hn.
      destruct (newtable j) eqn:HN.
      - exists j. split; [lia|]. split; [exact HN|]. split; [reflexivity|].
        intros i Hi. replace i with j by lia. split; [reflexivity|]. split; [reflexivity|]. exact HL.
      - destruct (Z.eq_dec j 0) as [->|Hj0].
        { exfalso. unfold ItDefs.islong in HL. apply Z.ltb_lt in HL. rewrite (len_at_0 HM1) in HL. lia. }
        pose proof (not_newtable (j - 1) ltac:(lia) ltac:(lia)) as NN. replace (j - 1 + 1) with j in NN by lia.
        destruct (NN HN HL) as [HLp HP].
        destruct (IH (Z.to_nat (j - 1)) ltac:(lia) (j - 1) ltac:(lia) HLp eq_refl) as [g [G1 [G2 [G3 G4]]]].
        exists g. split; [lia|]. split; [exact G2|]. split; [lia|].
        intros i Hi. destruct (Z.eq_dec i j) as [->|Hij].
        + pose proof (lay_S_same (j - 1) ltac:(lia)) as LS. replace (j - 1 + 1) with j in LS by lia.
          rewrite (LS HN). destruct (G4 (j - 1) ltac:(lia)) as [X [Y _]]. rewrite X, <- Y, HP. repeat split; try reflexivity. exact HL.
        + apply G4. lia.
    Qed.
    Hypothesis HC : TM MAXL = 2 ^ MAXL.
    #[local] Set Default Proof Using "HW Hlen Hroot HM1 HC".

    Lemma in_group : forall P t, TM root / GR <= P < 2 ^ root -> P * GR <= t < (P + 1) * GR ->
      exists j, 0 <= j < NZ /\ islong j = true /\ Pfx j = P /\ Apos j <= t < Anext j.
    Proof.
      ltac2:(KReplay.run1z (kr_t_ItMath ()) [] "#%+Up%1p%2p%3p'2g0000S10Q10g000NS11g000iS12g001Eg001bS13p,2wlp,4rootO2S14g003:!s<35O2S16f1O2g004RS17f1g004nS18g005KS19g005iS1:g006NS1;O1O1S1<!sl-=O2O2Q11Q!tR$73S1>f2Q15O2f1O2Q17f1Q1>g007PS1?f2Q19Q!sn$2S1@!sN$O2!tP$7mQ17g009WS1A!s?$g00:5Q10Q18Q1<g00:SS1B!u=$!sf%C!sC$1Q12Q1Af4O2S1DQ17f4f0O2O2i201zpB0120S!v;$;m!sW$>Q1=!t/$S1FQ!s?$<I!uH'!ss&Q1!st$Gg00>1S1Hg00?_S1I!sf$4!si$6!u3%3S1Jg00@9!s>$5g00@ZQ1Ig00AAS1Kg00A`Q10!u+%2S1Lg00B@S1MQ!s%Og00B_S1N!wF%OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[!si%\O3Q!uE$g00C>S1]Q1LO1S1^!wf$:!s%-!xb&_O1S1`O1S1aO1S1bO3S1cg00C^Q1K!v5$IQ1KO1Q1]!t#%O1!s?$Kg00DC!s9%Q1]f1!sI$f0O1!tP&Kf1f0O3g00D`!s1$2O3i211y!x$$1i221x!s1$2Q1LQ1^g00ECS1d!sv$^O2Q1\Q1bQ!s7&bO2O<p,4HlenO4S1eQ!tt$E!uV'f!xN'^O2S1gg00FBS1hQ1<Q!yq0iQ17!sN$<O2S1j!s\'!sI,!sF'CO2pB1000!s+%S1k!sR'!s`$lg00FjS1mg00GFS1n!t80f1O3pB0000i232Ha!u^$3S1oQ1lQ1m!sp'!t2/!sF$pQ!u%$!}=-qQ!ts'!s;+!tp'=!tp3r!t+'n!sj,!tX,!tR's!tR1=!tR3tg00GjS1u!{_%f7O3S1v!sU'5O2!s1'6O2S1w!tK'x!z2%H[S1yg00I;S1zO1g00IgS1{Q!s3&JGS1|Q10f!wS$}g00JeS1~!ym$g00KCS20g00KgS21!s;'LRS22g00M1S23Q23g00MQS24g00N1S25Q!sQ&Q22Q!sG$Q!sB%US26!tc%O@S27!y]$AO2S28g00OcS29g00PJS2:!sA$;O2S2;O4g00PmS2<O7S2=g00QMS2>Q23O1Q2=O8g00Qo!tA,4O2S2?g00RQf0f2Q1dg00SCS2@g00ScS2AO2Q1IQ!s6$TCf0f2O2Q2AO3dg00To!td%f1O3O4S2Bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xJ$!uX%2Q1Af0O2S2C!s3&1O2S2D!xS-7f0Q14f9O2i287__arith!sw$8i296__sat2!s6$9i2:!s6%3!s6$:i2;!s6%4!s6$;i2<!s6%5!s6$<i2=!s6%6!s6$=i2>4cstr!s4$>i2?5Hlen0!s5$?Q!}|$Q1fQ1gQ1iQ1kQ1oQ1pQ1qQ1rQ1sQ1tQ1vQ!yr$Q1y!y[$Q!yc&Q1}Q!yO&Q20!xr7Q!y19Q!y+$Q!xt$UNS2EQ2;O4Q!x_%FQ!xZ+FO8Q2?Q2B!wR%!wF%!w=%!w5-7!w5+G!s3&1!|_0!w2$5f:O!vo%8!vu%!vk%!va%!vW%!vM%!vE%!v<%O4Q1wg00V5S2H!x9&6O2S2IQ17f6Q1FO2!v`I!~$'8O3S2JQ1xp-0!u3$!s%3g00VPS2KQ1zg00W0S2Lg00W\S2M!sD%XES2N!v\$!s7'nS2O!sc$VO2S2PQ!s4&UO2S2QO3S2R!s9'RO2S2SO3!sb%Q!sn&!sE+QO2S2T!sE<NO2S2UO3S2V!sH/g00YWS2W!sJ$bO2S2X!s?+Z@!s-&i!s-%[JS2YQ1_O1S2Zg00[o!s>%\PS2[!sg$!#@P&Q1;Q!s9&AO2O4O3O2S2\!tZ'WO2S2]O3!t{3!tI&Q!sP,OO2S2^!sP>TQ2T!sEA!so%PO2S2_!sPAU!sE%!s?2UQ!s^%!s$3g00]1S2`O2!|h'O3Q!#7O+]]S2a!sg$!s+-!#7a$4O2S2bf2!s5&7O2S2cO4f7!sL05O2S2df7g00^;S2e!}>$O4S2fO4f1!s}'!s=%!sa2!{L$gf3!sE'O4O4O4!~LD!~cXQ29Q!#8O%:Q2Y!#AP,2hO1O2S2i!~{&!~x,!sxK2Y!sx$!su&jO2S2k!ss&O8!su,!u-e!u1&!t7&!#@x$2m!#5''n!t:amg00^YS2oQ!#5J%!|v$p!v54!t&W!vF+!w3&qQ2og00_@S2r!sA$kQ2iO3!t:h!vR%q!srkEQ!y1+S2s!suBg00_cS2t!t9Vr!vG,1`O2S2u!v1$!uC$!#:W&!siB;!t|$r!#5E$`GS2v!s=$u!x?'!#Nx'2wO3!w7/!vEF!uIWk!u3$u!t3&g00`jS2x!sX7f9O6S2y!wucw!|=-_O2!xq4=O8!s$3!#>:@i2@4__x2!s4$@i2A4__x3!s4$Ai2B4__x4!s4$Bi2C4__x5!s4$Ci2D4__x!sl%Di2E4__x7!s4$Ei2F4__p!#CS$F!#=::Q1D!#>K%3O2S2z!#?R$!s9&7O2S2{!#NS$f8Q1bO3S2|!s6,>f5!sJ%}O3!sY&9O2S2~!#@J%9O2S3!#T%'>f9f:O2f6!#UF$6Q1>Q1?f9!yG,f:!#U=$!sX%!sU&>!#JA%!sK%f9O2Q2~!#Kp-!s+P127!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0Q17f?Q1=O2Q1^!#A-%?Q16!#NZ,>f1f6f7f9f:f;f<f=p,3HM1OA!#C$Rg00aNQ1?f7!|Q-31!#W+$!#ByG2J!#F[\F!z}0!#F%D2GQ!#I|45f;!#EpT!uQM!{'-!uW2!#>--2O2f1!#>'+S32!usD!#3|9!#3J84O6!#5wG!#<='!x8&!#5\&S34!#>=Kv!sv'wO3S35Q29Q!sn+!wlC!#3S$!~]41f!}5$0f1!|y%2Q1?f1!};-2!#K80!|=-!{w$2Q16f?O2Q1=f?f=O4!x^SO5!~m%Q31!#UW%!#KAS9O3!#K>82KQ1zQ2L!#FU&T!s/'^!#FO%S36Q!#E|8!#Eq/!#Dx&2!s6'df4!#Dn-f1!z'&3O2S37!#D}E!#='E!x[%i!x[$!#@Z+!yU'8O3S39Q29!sU&33Q!s:%:!#?il38!srK!|@P7!|@I39!#>fL!#=6J2l!#=6'S3;!}+J!t\%!vv'!#=YH!||-A!#=A$!#=9$!#<m<2!#;G%4!#8=-<f!}K$>f1f!#;Q%7!#=3&3=Q11f7Q17f!sa'6!sa/>f4!#<,&!#;u+!#<[%4!#=C$6O2S3?!#`w0!#;gQ!~b'>f!#k]$f?O2f@!#;V+Q15!~x%8!#;R,:!#3&,!~|6i2G!#[,$7!s6$G!#34-i2H2H!#9J$HO4i2I2H1!s4$Ii2J2H!#[B$Ji2K1H!s1$KQ1Cg00b<O6Q!#oI%!#f1/3@p,2HCO6Q11Q2zQ17f3Q3@!#mt%cg!#m+$g00eTS3A!wr'1!sT$CQ17f0g00enS3!sz,O2S3C!#oB'gFS3D!sB$f0O2S3Ef5!wJ%5g00h`S3Ff0!s\%O2i2L1k!y8$LO2Q!t=/!sw'Q3E!#Ag+!sa/!s\%!sZ7!#aT%jDS3G!#r'-f0O3Q2AO3S3H!sO&10g00k`S3I!sO3S3Jf8O3!tS,7!tS%7!tS0!u:%M1j!t\$MO2f!u678!sa%8!sa0!vr'D!#rZ$!vm0!sa'!ve&1O2f9!sj%9Q3Ff1!sL&!ur5!uO-Q3Jf<!u7/;!sh%;!u74!u2/!y%-!t_>4O2f<!su%<Q3Ff4!sL%g00m9!taB?!ta/>!sj%>!ta:!yH$mSf5f1Q1HQ1J!#;kOO2S3KQ1GQ1x!~;%S3Lp-0!s%%Q1!s%:!#</2!#`,+Q2]Q2PO3S3M!s7'Q!#[l'!sS-3M!#\T&TO2S3N!sE6T!s:6^!#\z>^!#\z7^!#\z3!#=qG!#\p38O2S3O!#=w-f8Q2cO4f2!s9-!sl2d!#\?-f8!s='gf8!#\VQ!#Z7KaO2S3P!#:k'Q!#;j_3PQ2oQ!#Ym'S3R!#<a`;!su$!#@V$uQ2q!#Y[L!#?0O:O6S3S!tZBmQ2E!#GM,!tQ\n!tT;;O6!#[8hq!vCb!#[0J2ZO2S3T!w^$!yh$m!#[0Hm!#[0'!#Et%3T!#Et%q!#Zs~!y[&9Q3T!tv+!wP9<!wPe!#D[-h!#D[,U!s}+34!#ZnR!#D;?D!s+$Ei2N4__x8!s4$N!#DU$i2O4__p!#8N$Oi2P4__p!#[N$P!#7bE{Q!#Z<'2Q!#Z3$1f;Q17f9!#DJ$!#9q%1Af:O2f=!#E5':!sA,>f:f;!#:~-!#E@$:!#E@-Vf;!#=[,2!sX&AO!#EP/:O2S3W!tK%:!#EI?!#ZPlN!#Ey$!s+$O!s+$P!#Zb$G!#Zb%7fFQ3@!tw%!#=d&>O2fFO2Q1^fFQ15fG!#Z~/Q3Ff>O1Q14f6f7f8f9fBfCfDfE!#FZ%D!#FZ,!#R^G!#E}$!$-U$2@Q!#C'15!#C'%Q2HQ11Q!#wE&!#?u4!sc76!#Ch'X!#?\,I!sJ3S3Yf?O3S3Z!#@g16O2S3[!#?~/6!#F`&\O2S3]O2f2Q2HQ3XQ3]f0!s1$ZQ3\g00oAf6f!y{->Q3Y!#U7$3[!z$%3[!yd%!s?$!#ut+5!yc/!s^$!u$17O3S3^!sq&!tx&7O2S3_!s}&_!s}'^!s}4!uz98O3fAO3!#L9&!sE39O3!t<19!sq%7!s7+!|?$!tB%!sa1:O3!tR4g010nf;f7!xK$12Q3Ff;O1!sg9;!sg6!#C~G3KQ!#Cg&Q!#C^DSQ36!#Af3S3`!#X\H!s6&4Q2g!#X\%!s?13!#A\+6!#AEn!#:$$;Q33O3S3a!#vl0j!#4K$b!#<B}3b!#rS/S3c!#:7:8O6S3d!#Z3h!#ao+e!uK[y!t7Bq!#>#38!#>#$!w0%f!#>&K!#YZJ3a!uQ$!t#+8S3g!#<JkF!#<-$!#;u<2Q1>!#d0$!#TK$1Q12f6f5O2f7O2Q!#Y`$:!#RN$!#;F$5!#dO,!#Y]5!#R|$Q3?!#c^$f6O!#dt'S3h!#:|c!#:p%!#Yq'M!#Yq$L!tD$fLQ3FfDO1!#4_,DO2fL!#nc,MQ15!#3p2DO3f:f?fIfJ!#:i%=!#:iRQ17!#6=5<!#6=&!vY%E!#4~v!#4XDb!#4FCg!#4Af!$#Y'!#4,%iQ29!{>,!}fZ3d!}fG3!#~o'3j!}PFe!#5hwa!$%=1!#|K-!~1~!~15f5!z-$@!#o>&!#dY%5!}B%!~2%!|M&3f4!~H%f:O2Q!}Vq7fM!{^&N!{^6!}X,EO2fMO2Q3FfE!}W%!#EH+!|]1E!|]$fNf9f@fJfK!}cafF!}R-!t93=!#?cx1!#\F:!$<>'SO2S3k!#[I+!$<D/Q!$<?%9Q1`!|s%l!$9E+3N!#[b,!s?0k!#[^\2cf7!#Z|,!s2/!#A:'bf7!#A5237f7Q2f!#3[F!#Z]D!#Z0b!#s'&2iO3S3!#Tx,35!s:&n!#3E'o!t9f2;!s}&p!#?233!#z^%q!sH&r!tG+s!tG`3pQ29Q!#Cxb3cQ!$21Gs!t-[S!#7sGr!#BBLU!#BBH!#tv%!#F++tO8S3u!#Wqt!#7HH0Q2I!#WD%7Q1bO3!#4?%3f!#4>&@f!#3x%!s>&6!s>%3<!#7j$S3!$UN$>f4f7!#m&&!#W#%9!#WY%30Q11f?!#lX$!#7-$8!#CA,!$3#&!#W?%Q3V!#W@~!#W@,!#CH2O!#CH$N!#CH$NQ3FfF!#6s$^!#8q'FO2fNQ15!#CN,O!#7X2FO3!#W>'<fAfKfL!#8n%B!#8nV!t+2>O3Q1?fG!v`,!#8^N!xs91!#8[:!#83&!$Dj'O2!#n>0!#8y$[O2!s1'ZO2O3S3w!s6'XO2S3x!#nP4wQ2Q!#mu2!t<%<!t2+3w!#o36!$M[/!sE?!tO%YO2!#:/'!tO/!#:5&3xQ!tn7!sE-!$O/>3k!tRAU!t'+!s?4!#pP$!s$5!#;_R3O!#oF-!s20!#;_,8!#;_5!#p0'd!#pk%!#;l~!#;lK33Q2EQ35!#5y'y!t?D!#8UC!#<<a!#J`%r!#:sJ!#WVBE!srkm!#<[i!#KsF!#<[[!#>nE!#Ks,!#=,En!#=,4!#<14!#<7o!}j$!#668!#lO$7f3Q1@O2Q3vQ17Q2}!#;k%7!#K&%!#;@$3>f8!#<<%!s7&1!#cN&2Q1>f8f:!#lU&1Q12f=!#la'f>!#<t'A!sG,!#m1$=!$Gx&7f>!s{$Vf=O!#X]3!#k2%<Q1?f=!#93-!#<Z[!#<l`Nf0Q1^Q3FfGO1!#<N'GO2fO!#<N/!#;F2GO3fP!#<N'!$Hn%fBfLfM!#llZQ17fH!#N95?!#N9-!#<TV!$FP1!$F4D!#5BEt!#E?Lo!$E/-!{rI!u0'7f1Q1?f0!uv1!s<$@O!#l0%f2f3O3!xq;f0fQ!vo3HO3f8f9!$E6/!wb;!$9$/!s+$!$8[$I!s+$J!s+$Ki2Q2NS!s2$Qi2R1!}v%Ri2S1!~/%S!$yN$n20010!s#$12!s/&!sh%f!#i{%i2T2HL!s:$TO4i2U3Hjt!si$Ui2V2H!$5e$V!su?012K!s+$M!sL7122000i2W1e!t4$Wi2X3H!$o^%Xi2Y1!uh%Yi2Z2H!tI%Zi2[2HP!s2$[i2\1!s=%\i2]1!s<%]o").
Qed.

    Lemma prefix_has_group : forall P, TM root / GR <= P < 2 ^ root ->
      exists g, 0 <= g < NZ /\ newtable g = true /\ Pfx g = P.
    Proof.
      intros P HP. pose proof GR_pos as G.
      destruct (in_group P (P * GR) HP ltac:(nia)) as [j [Hj [HL [HPj _]]]].
      clear HP. subst P. remember (Z.to_nat j) as n eqn:Hn. revert j Hj HL Hn.
      induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf); intros j Hj HL Hn.
      destruct (newtable j) eqn:HN.
      - exists j. split; [lia|]. split; [exact HN | reflexivity].
      - destruct (Z.eq_dec j 0) as [->|Hj0].
        { exfalso. unfold ItDefs.islong in HL. apply Z.ltb_lt in HL. rewrite (len_at_0 HM1) in HL. lia. }
        pose proof (not_newtable (j - 1) ltac:(lia) ltac:(lia)) as NN. replace (j - 1 + 1) with j in NN by lia.
        destruct (NN HN HL) as [HLp HP].
        destruct (IH (Z.to_nat (j - 1)) ltac:(lia) (j - 1) ltac:(lia) HLp eq_refl) as [g [G1 [G2 G3]]].
        exists g. split; [lia|]. split; [exact G2|]. rewrite G3. symmetry. exact HP.
    Qed.

  End Root.
End SigFacts.
