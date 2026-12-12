(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItMath.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItMath () := KReplay.lz_vm "##r}I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z6ItDefs2NZ!t3<6to_nat!uP29Datatypes3nat00K!uo72eq01I!s@;0C!sy;7nat_ind!tB<4bool00!usi6islongK!t;A2!t;i4noff!sqjcurr!sqjused!xp<3pow!z`@2!sD=8positive!sKI3!wLB!{r=3sub!x~jlen_a!|hj4MAXL!u'=add!|-9or!#38=3mul!tmi3Pfx!#3IiGR!sojTMK!#3r?1C4!v6&9micromega;ZifyClasses7rew_iff!v]>ax!sjB5mkrel!#5j<of_natC!x%77iff_sym!sc34Znat5Nat2Z7inj!tp$!tSDapp!sK68ZifyInst@!tV%_!#7I$_eq!#6Q;6length!vxA2!u&>9is_nonneg!v4<8max_spec!}{=list02I!uI5:ZM!uy,!s}$!yW$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!#6??3!u\N1!v|B1I!sFA!vp76VarMap1t!tX8!sD,1!sD@!xF7!sD,!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eK!#>z?uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!y~>5PExpr!sI8!st13Op2!tg8!sp22K!vbA1!#=hF!t]J!sMJ3!vmF!#?&<6option02!yR<8B!sl&!sH6!}G-CZ!sT$Checker_sound!sXA=!sX0!sR6!|7&4find!#9N76eq_ind!#H773and01!s]88!s]%_r!{w=prod!#I83!sF31!#9Q;3fst!sC=snd!#@9ilayC;!spcMath8SigFacts4Root5lay_0!vZ89False_in!#GB=ltb!#>e<ltb_!#Nbj4MINLC:!uwp8!#Fi$_!#Qn85!uu$!#E^4!#>T,8inj_succ!#3TD3!sIE4!#AGA;!#C`%_rev!w;<>pow_po!#@<&!uP84True!#H/=:pow!#@|&!x'h8newtable!{$w9lay_S_new!t{i5cstar!txw=!u}'_!#Sx5!wa/1!{Or<!{O&rang!wJx:!vR$!#F|%!#:AC!#?DF:!#@0A2!wgxlay_same_proj!t0w;!#Yd$_mono!t-w<not_!||~t9Pfx_lowe!#YrjApos!{Ur;Apos_bounds!#5;;;le_gt_case!tNs7TM!xO|:roo!~#&!#9HD5!#=O<div!tmw6GR_!x?u9TM!#:-&!vqwTM_!vt$P!#;Y<7div!uO$!w:59SatDivModCZ_div!tx&!s,&!#IOC!#SI%5!sOK7!sOK!#?X>3Pol!#U57!sG03!v,<Dmul_le!{L$!uf'!#;yw7GR_MAXL!#4ywfind_code!#kk9x00!{/r5AnextK!t=;1!{Exfound_lon!|Lx;no_straddle".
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
      ltac2:(KReplay.run1z (kr_t_ItMath ()) [] "#-ICp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16p,2wlO1O2O2S17g003HS18f1O1g003hS19g004GS1:Q19f0O2g004aS1;!s5$Q18f2O1O3g005;Q19Q10Q17Q!sE%2Q!sp%O3Q11Q1;g005\S1<g006<S1=!tJ$p,4rootf2O3S1>g007IS1?!sY'Q!uI$7iS1@!sT03O3S1AQ13!sO194S1B!sO5C!s4&O3!sP+:?S1D!sP5Eg00;JS1Fg00;gS1Gg00<ES1Hg00<jS1IO1O1S1J!sw'2S1KO3O2O2pB1000!t-$<Q!u?$=OS1L!tn&2Q1KQ1AO2!s4$!s7%GQ1I!w,$=oS1Mg00>LS1N!tb$f3O2!t1-OO2!sX$OQ1CO2!sk&2Q1CQ!s^$?YS1P!x7&!s\-Q!sO&;!w[$Eg00@dS1RQ1AQ1FQ1J!ss&!x'$AAS1S!sz$!so'Q1R!sr&!sN$S1T!tS$g00A[S1UQ1Rg00B8S1V!vd3!uP'!yB$C!wU0O2S1W!s>$DKS1X!sA$Q1T!tU$!s$+!vh%O2i202HnpB1120i212Hk!s2$1i221!s1%2S1Yi231npB0123!z;/g00ETS1Z!zA+g00F3S1[!sE%Q!s@%!zz$!v@'!sI$ZS1\Q13f!{v$]O3S1^g00G7S1_!{E';Q19!w~$G\S1`!sd%O1!sD$9g00H<!sw'`f1O1Q1`f0!t5+9f1f0!t[$HY!s1$2O3i241y!u8$4i251x!s1$5S1a!ts$3Q1:!tm%O2S1b!u+&!s8$!tw$0O2!sW'cf2O1S1dg00I<S1e!sK$!u&%0Q18Q10f0!sR%Q1`Q1cg00IaS1ff2f2!t4%f2O2O<S1gO<f0O4Q1^Q!vP'g00JNQ10!y5%2S1hg00JnS1iQ!s%QZ!|Q%jO1S1kO1S1lO1S1mO1!s$/S1n!s1,o!wj,`Q1hO1S1p!y{$H!s%-!}P&qO1S1rO1S1sO1S1tO3S1uQ!x'3Q!w~/aQ1hQ1p!w-'pO2Q1oQ1t!s7'tO2O<p,4HlenO4S1vQ1ug00KMS1w!t]&x!|I$3!sc$S1yg00L2S1zQ13f5O2Q1S!}?$5!s6&S1{!uF'\!s9+|f5O3!~9'f5!x^$!sL'|Q13!#3l$!sX&6O2S1}Q10p-0p-!xN%0g00LTS1~g00M4S20g00M`S21g00NLS22!sI%O5S!|8&ZO2S24Q!s?+^S25!s1%PG!s-&h!~#&S26Q!s\&kO2S27O3S28Q!sV$Q!sB,jO2S29O3S2:O3!{L$QFS2;!~O$R2S2<Q20!}B&RRS2=!s5$g00S2S2>!sq$>!tG%SPS2?!we$f2g00SnS2@!z]&S2AO4f1Q!sF&O4g00TLS2B!s5$g00TjS2Cg00UNS2D!s;'V9S2Eg00VXS2FQ2Fg00W8S2Gg00WXS2HQ!sQ&Q2EQ!sG$Q!sB$X<S2I!sB;`S2J!sB:YDS2K!uA%YoS2LQ!}w'2Mg00ZRS2Ng00[9S2O!sA$IO2S2P!uB$[\S2QO7S2RQ!t,9Q!t$$Q!s`&Hg00\<S2S!{h'2TO2S2Ug00\aS2VQ2PO4Q2QO7O7Q!uB9!t6BPg00]HS2WQ2M!sq&g00]oS2X!s]7f4O6S2YO7!sM$^SS2ZQ2FO1Q2C!tKVMQ2VQ2U!tF&Q!srCI!t1YW!vD,S2[Q!uO:5O6S2\!tT/!u1F!wD+8O8O8g00_5!s[,GO2S2]g00_WS2^f0!#7,%<Q1LO2S2_!#?4$g00`If!{c$Q1LO3dg00a!}0$13f1O3S2`O4S2ai264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#9B$:i2;4__p!sB%;i2<4__p!sB%<!#3y-!#50/0O2S2b!#4b$!#;,$!#4}'!{d%f2!#4q$!#<]%f2O3S2c!#@[&!#<b$2d!#60$!sJ'3O3!#>N$!s+2129!s+$:!s+$;!s+$<f0Q15f8Q!#FU,!t]'Q13O3S2ef1f8f2f5f7O7i2=7__arith!v1$=i2>2z2!s2$>i2?2H!s2%?i2@4cstr!s4$@i2A5Hlen0!s5$Ai2B3H!s3&BQ2cg00aTS2f!u7%!s+$!#Bc$<Q!#Fq10O3S2gQ!#Fl/Q!#Fg1!xN$h!#Fg0Q!#Fb1!sJ$i!#Fb1Q!#F]1!sK$jQ!#F,72gQ!#F$02h!#F$5Q1MQ!#Ev&1!#Ev-2k!#Ev$2kQ2i!#Ev,2iQ!#E[02jQ1RQ2h!#EV%!sS%O3Q!#EQ<2iO2S2l!t-%1UQ1RQ!#EG11!#EG-Q1WO2Q!#E/&2l!#E/8!{-$2S2mg00b0S2n!we8!yH&o!wf$S2p!wi;!sN&q!wj@!sK&r!wkA!sL&s!wl+S2t!wo1o!wo$S2u!wr-q!wrA!#9o%v!wv-w!wv&wQ2r!wv/r!wv3s!wv$q!wv'r!wvErO2S2x!wv=!vD&!ww:x!ww1S2y!uu&2pg00bKS2zg00biS2{Q2{!#42$O2S2|!s-&}g00cIS2~Q!s9$Q2~!#4V&3!uu'4Q1KO4S30Q2}!u`+g00ciS3!#G}$0Q31!sf%!}X$3!uh$!#Pw1dFS33!sT'2O3!xF333!sh,!x<+i2C1p!z;$CQ!z3&!t:$!tC1Q3!tD$4!tD3Q!t?,4!t?-S35!tB2!sg$!tC$S36O2Q1bQ2nQ35Q36!#FQ$!xx+!#F`&KO2O4O4g00dc!ws4g00emO6Q2tei2D2_H!u8$DQ2ug00gGS37Q2y!th&!tz&<g00gfS38!#LQ$!#3c%5f2f1O2S39!xC%S3:Q15!sI%S3;!{I&38!sM%!{O%3<!xo&3<Q15f3f!}}+g00hC!sc%f1n20010!s#$12!s-%0i2E1m!tz$E!#P,$S3=!v_'!#9+$E!s+$3S3>f!v2'Q2v!#3X$5!s7,O2Q!#7t$2v!sf$!sA'f0O2i2F1z!t,$Ff!ta$cS3?!{}&g00inp,3HM1O1O6!sz-!sI+O2Q!#QH17!#QH/!#Ie%7O2S3@O3S3A!#L9C!#PA$b!sr&Q1cf7O1S3BQ!#OvDQ1ff7f7!#Oq%7O2O<S3CO<f5O4Q3AQ1vQ1uQ1xQ1yQ!#LK$:O!#LK0!s6$!u2%\!s6&S3Df:!#>I,:!#LH-3D!#LH2;O2S3E!#LH1Q!#JX%Q!#JQ%!#JF$Q2A!#I~-S3FQ!#I|%!#EBX!#Gw%!#La&3GQ2N!#DG,3H!#EUwPQ2WQ3G!t4+IQ2Y!#E:-\O8O8Q2]Q2a!#C_$!#CS$!#CJ$!#CB$!#C:$!#C2$!#C&53;!wA&1f2O2S3Jf3O2f5!#B/Hg00kFS3KQ1!#>/&!#8F+!#>B'!{7,f6p,5HrootO!tw%=!#B+$!#A~$!#Av$!#Am$!#Af$i2G2HL!s2$G!s+%i2H1H!s1$H!#=@%GO4f3f0!sw&!#4,$!zv%!#Ev$2!{;$Y!ud$!#[D%Q1if3O1!#[C'f3Q1Mf!#;d'O2S3L!}0-if4!sS%!#[V/RQ1`!s?%!#:L+]O3S3M!};D!sw&0Q1Rf0!tD/N!|~%S3O!t'&O1!}O$9!}O-i!st$`Q3Og00kcS3Pf4!tY+!#7W$!sa%2S3QO<!#[X'dQ!#ZV&S3RQ3M!}f1w!~m%!#WM$`f7!sf%S!~#&6!~#26!~#,}f6!}u-6!}u/1}!}u,3@!}k+!#J=,!s%%~Q20Q21!#Vi$!#V'&lO2S3T!s:'7Q29O3O3S3UQ2;O2!~Q'O3!~S3!s+%!#Ut&Q!#Uo$3O2S3V!#Uo$!sG04!sG&4O2S3WO4O4!#3'CH!~;PR!#P=:6O6S3X!#S|=!s]97O6!#4VF2SQ!#UJ+3YO2S3ZQ2V!#TR+!#UG$!#T&aW!#T&M!sr>g00lGS3[!s}$UQ!#X^%!{|,\O3Q2VQ3Z!#U>a!vp98O6S3]!#7,DN!#7,-^!tT/!#VUZg00ljS3_!t0&3\O3S3`!t2+a!siA3`!tb0!#VB&!#8\Hi2I4__x3!s4$Ii2J4__x4!s4$J!#8x-i2K4__p!sN%K!}v:!~w$2bf4!~e$f!#EG%f!#Ew$S3b!#=V$2!#T^$2S3c!#6A'f4!xV/df5O3S3eQ11f9!#CV$4!#KF,13Q1M!sX1fO2Q15Q3ff5!#O$+!#UgEI!s+$J!#:j-!s+$Kf0!tw&9!u%$f9!#4~,f1f9O3f1Q1`f;O1!#VE+f9f2f3f6f8O;!#:t4i2L5cstr!#UY$L!#;'4g00mM!#8y$f4Q18Q3LO1S3g!#9a+!#8'%\Q13Q3LO2S3hO3!#9\A!#8c+3QQ3gQ3h!#CiHQ3LQ3L!#9@%3LO2O<O<Q!#9$;!#8q&Q1Mf6!wa/i!#9%0Q!s7%!#D'+!s7$S3jQ3i!#96+Q3i!#D-/j!#D-1Q1Mf7!t4/kO2!sx$zQ13f8!#:D18!t@1f8O2S3lf8!#:N,8!t=0l!#EE2!xt$!#:OImO2S3m!s:'9!s='!#o9%2S3nO3S3oO3!#:_$!sk2!s`,8!s8'nQ24O3S3pO3S3q!s^&S3r!tN4!#k,&3mO3!#;w,!sC2nO3!sw&sO3!tT1!sz5!t]+3TQ3q!sV3!tI,7!uf-!t&$t!sP'!#=7'!s$,!#=A8!s+$3Wf4!#Hz+f2Q!#=D&!s9'!#=,p3X!#IcGrO2S3u!#h2/!#jEZUQ!#j@-!#8$Au!#=AT!#?|P!#:9BNQ!#:4%U!#:4%v!u/IGQ2VQ!sS+!vJZ3v!vJOG!vJU[!#A/_!#@6%!#=F$!uf$u!#?~3!#?2BV!#=N,!#=LM!#=D$!#=</!#<z6f4!#<p&f2!#5B,2!#5B$!#<~&!#7B,1Mf!#_[,S3w!#5i&f2Q3w!#7E-w!#;V-2!#=w%x!sw$2d!#=m+!st0yf6!#:i&f4f5!#kx9!#==Cf0!#7}%;O2S3zf1f;f3Q1`f=O1f2f4f5f8O9!#<n$i2M2z3!s2$Mi2N2H!s2%N!#=--!#<}:O4!#_<+!#fs33LO3S3{!#k[?!vQ$S3|Q!#fp?!sK%}!#aP2!#fp1!sL%~!#k^83{!#k^13|O!#fj@3w!#k_-40O2Q12Q40Q3}!#BG,3}!#fg13~Q1RQ3|!#fg%!sS%O!#fg>3}O2S41O!#fg<3wO!#fg;41O!#k`7!w]=wO3S42!w]BfO3S43!w]B!sK$4!w]C!sL$5!w]942!w]243!w]Cf!w]06!w]&6Q4!#F~-44!w]245Q1RQ43!w]&!sS%!w]@44O2S47!w]?f!w]>7!w]7!w[;f4O3S48!#tn@5O3S49!wY@!sJ%:!wXA!sK%;!wW:8!wW39!wWAf5!wV0<!wV&<Q4:!wV/:!wV3;!wV$9!wV':!wVE:O2S4=!wV=f5!wU>=!wU7O2f0!|391Mf5!sr,O3!|<BiO!|9Ci!#o?4!|63!sk$!$@Q7=!sO6!$@]0!t^2kO3S4>!|XCk!x$0?!x$&?!u24!st$@!x</@!x<2!uA3kO3!xM$>!xM'@!xME@O2S4A!|}?k!xN>A!xN7!#bv/9O1!#m+3RQ1`!s?%!s}+3@O3S4B!#bvE9O1Q!#b[$9!#b[AQ3Pf9!t9+!#bV&9!yq$<!#mu&3BQ!#m8'4B!#PN2<O!x5%3Q1`f<!uw%z!#=x%!#@-%3z!uM&3Ef;!#@Z,;!#Nv/E!#Nv2!}h$0g00n8S4CQ1J!#|^3Mf=!#@2,4D!t&%!#AD$JO2S4E!ti'!s_4>!s_/FO3S4G!sb,F!t;9?!sZ/HO3S4IO!#WW1!t>'!tL$Jg00n`S4Kg00o<S4L!s}9@!s}/MO3S4Nf1O3pB!#u8$O2HapB012OQ4JQ4K!t1'!z~%N!tP0!sK$CQ!$KB-4OQ!u}'!s;+!u^'K!u31S4P!t1&!ty$!sU&!tZ,!tT%S4Q!tW1K!tO1S4RQ1!#r,5@Q10f!uZ$S!#On+!#HrD3`!#L+$4T!$6&/!#H8@!|,'!|X%M!#kf-!s0,f0O3!#F+$f0fBO1!#EL&P6__sat!#ED$Pi2Q!s6%4!s6$Qi2R!s6%5!s6$Ri2S!s6%!tU%S!#EtF!tj,3k!t^-7O3!#y|%!u+%8!u+7S4UQ2mg00o`S4!#4604UO3Q1<!$8n$f0O2S4W!#<+&!$'#1!t-$9!t-7O3!$$^$<!s`?;!t^/X!s3/Y!sf'!#Ck9!sf%<!sY/Z!s3/[O3S4\!#:t@1RQ4D!s[/]O3S4^!#;/@!sK%_!{j'!#;29!sL%`!#?i9\!#?i2^O!#:h@4]!#:h/a!#9;$4aQ4_!#:T-_!#?j2`!uZ$^!~C'_!#:CD_O2S4bO!#:C<4]!#:C=b!#:C6O2i2T2HN!|2$Tf1!y#?:!ya9S4c!vQ$g010oQ4X!#;>/=!#;>$;!#;>3=!#;>0EO3S4d!#;>E=!#;>'=!#;>E=!t9+!#;>&=O!#;>';O1Q1c!s,%!$&2G;f;!$&2%;!#eD$f9O4Q4d!#;u2@!#;u-@O!#;u+?O!#c~0!s6$!v3%\!s6&S4ef?!#<-,?!#<--4e!#<-2@O2!s?$!#<%9A!|P/f!s}$!#;v=B!sT/gO3S4hO!#;vBC!sZ/i!|_/!|e&!#9c,!se6!~A0jO3S4k!#:&2!#;X6k!#;X4OQ4PQ4QQ4R!#o`3!#d93!#f[+!#d''S4l!#c|=!#d&%Vf3!#d&,!s2-S4m!sA0!#z\23!s65AO4!#zdx\O7S4n!#e#asO2S4o!#z#w!#{=&3YO1S4pO2S4qO!#z:d!#?1%4q!#`}'4o!s}33a!#`QW!$0[61!#vM,!}d%f4Q!#_G$S4r!#_J+3y!#Se$s!{#&3wO2S4t!|1/!{--!#_:4!#uK%S4uf0Q12fF!#`f-5fFO3f5Q1`fHO1fFf6f7f:O8!#@t$!#@j$!#@`$!#@V$!#@LLS4v!#=y-!#=534YO3S4wQ1R!s@4XO3S4x!#378!sC%y!#;1&!#=]:!t'$zg012MS4{!#3:0V!sQ4!#<{/Y!#<{,!#aW$!#>A7!t0$|!u5$D!tp6}!#3o&z!ty%!#=_'!v&8[O3S4~!v&7ZO3S50!v&:!sC$1!v&C[O3S52Q!u}B[!u}2[!u}I!t'$3!u}7!tk$4!u0&52!u}'!#Cz;4]O3S55!#C[DF!#8@,56O3S57!#C[@!sK%8!uE'!uA:!sL%9!#C[855!#C[157O!#C[@56!#C[-5:O2Q12Q5:Q58!xz+2Q58!#C[159Q1RQ57!vV'8O!#C[B58O2S5;O!#C[<56!#C[<5;O!#C[7S5<!#\K%0!t\$!zX5FO3S5=!{M'G!zDB1RQ4H!x#/>O3S5?!zTB5>!zT15>!zTH!t'%@!zT7HO3S5!$te&5?!zT3!u-8M!u-/BO3S5C!u-CB!u-2B!u-I!t'$D!u-7MO3S5E!u-'C!w41!#MV64f!#H1/5F!|gEg!u^/GO3S5H!|gB!sK$I!uP'!uL;!sL$J!|g:F!|g3H!|gCG!|g0K!|g&KQ5I!|g/I!|g3J!|g$H!va'I!|gEIO2S5L!|g?!uP$M!|j<L!|j;N!|j,I!ya35MQ5K!y:=1RQ4i!wo/OO3S5P!yJ7iO3S5Q!#9285O!wS%O3g013Y!s}$j!s}/R!$/8$!yt75RO3S5S!$S^$5TQ!$^5;RQ1MfE!s|/U!s3/VO3S5W!$^T$5X!zY?1Mf!#8D/Y!s3/ZO3S5[!zhB!sK$\!zhC!sL$]!$X@$5^O2S5_!zn3W!um&`!zq-[!zqCZ!zq0aO2S5b!zd$aQ5\O2O2S5!$i4&5\!zw$S5d!zz-]!zz$[!zz'\O2S5e!z}C!sL$f!z}?!ue$g!z}2S5h!{$,f!zx%S5i!{'1Q5XQ2f!y27!sz$j!#[`'f0!xN$i2U1bpB012US5kf0Q1Lf1O6!yN'L!xs&l!s{'L!s+$<p-0f0Q4KQ3Kn0112U0002!#cw$V1e!sv$Vg015;Q1?f0O6S5mQ3KQ37!ycB!#:$/n!s3/oO!#oqA5o!#oqC!sk%!#5D%!%&5$212Hi2W1X!s1$W!u0$WQ5`!#X~'5j!#5^$3=Q!$\3-!yX+oO2S5p!$\@15pO2g015WS5q!uP&I!uC/r!s3/s!#YM/K!#YM$I!#YM3K!#YM/!#Uz$IO2S5tO3S5!%%7D!t%%!#YW$K!#YWEK!tC+!#YW&KO!#YW'!|V$c!s,%!#YWGIfI!#YW%I!#YW%GO4Q5u!#YW2N!#YW-NO!#YW+MO!#YW0MO!#YW0MO2S5vfM!#YW,M!#YW-5v!#YW2NO2S5wQ!#YZ=O!wm/xO3S5y!#Y]@P!sW/zO3S5{O!#Y]BQ!sZ/|O3S5}O!#Y`PR!sh/~O3S60!#Y`E60O2S61!#n=6!#BJ55|!t3-62!#\^@RQ5~!sU,O3S63!u}B!|1$S!t1/!$JB-65O3S66!v5P!sx$T!sk/!$EK-68O3S69!vEG9O2S6:!#]&<!{^&!#p?2!$c1E!#[/9[Q!$QQhQ4T!$<mG4T!$Rw06;O7!#Y?HS6<!~T'1Q14Q15f!#s&$6=!};'!vg$!wR$!#4l/!wO,>!y0%6>f2O2S6?!w/0!#Y'%S6@f0!$Nj,VfUO3!#XX,!#XL%i2X!#r&$!ty%Xi2Y!s6%!#Y+$Yi2Z!s6%!$9X$Zi2[7!s6$1!$O>$[i2\2z!#s/$\i2]2H!s2%]!s+$!$9]6!u['!$dK'!#8f+sO2S6!$#]%6A!$e$-O2g0173!$v43!vD$J!v:/!#f4-6CO3S6D!#@L-6C!#@L-6E!#9>/L!#9>$JO1O3S6F!#9A/L!#9A-S6G!#5g%JO2S6HO3S6I!#9DEL!#9D'L!#9DEL!tF+!#9D&L!v&$<S6J!tv&Q1c!s,%!#9GGJfJ!#9G%J!sm%KO<fHO4Q6I!#9J2O!#9J-O!uj%L!#9M%NO2S6M!#9P/N!#9&+wfN!#9F,N!#9F/w!#9F'S6N!v`&OO2S6OQ!#9I'5{O2S6P!#6$+5}!#5_'!#6y/000S6Q!#5#>64O3S6R!#}e36S!#4c6RO2S6T!#4c0S6U!te&6!#7d/66!tb,:!#6`R!#JV-6V!s3/WO3S6X!#6`FXO!#la@!xw'!$s'?3VO4S6Y!#6sZ\!$IgD!#iW,!uZ'Z!$M<,!#iV@!$sa-!$MfV\Q2WQ!$bE+GO3S6[!#7X'!u4B6[!sd,6Z!sd$!#lh+!#jSV!#jJ/1f3Q12!%9t$O2Q39!#N-3f2f3O2S6]O2S6^Q12Q6]Q1Mf4f3!#L&-!#8G4!#jL-!$`e$!#6h4!zF%W!z9/_!s3/`O2S6aO!#NJ,!|a+af=f>!$tt/!#jf-!#J1$Y!#8z$!#8o$!#8i$!#8cA3!#Q%+6E!#VC26DQ6EO4S6!#~'%6bQ1QO!#Xm&!#PB;6bO2S6cO!#PB,6!#v_,!#X,06c!vt%!wd%!sX$M!vM2K!v@/d!s3/e!#9J/f!%'c$5f0!#_?A6eO3S6gQ6fO4S6h!uH+5!u;,!#>X$i!#;Q-S6j!sI$!u/'iO2S6k!%2t9!u/$L!tz/l!s3/mO3S6n!v22S6o!yv,i2^1c!yc$^!tn+!wm%fQ6h!wV&h!wVIhO2S6p!wV0g!wV<p!wV>6m!w70q!w7<6nQ6qO!$Jk'!vX%!vKA!#dN-6!#Q&-6sO3S6t!u#2!#7,1!$/D&!$CP6!w4%uO!#YU56qO2S6v!vk$q!#:d3!s^$w!w#+2Q6w!$C:@6mO3!v}$u!#8}&!sd$!#YX?6wO2S6!%9Y%6o!wO,!%931f!wV7s!wV0y!wM4tQ6yO4S6z!t,&z!yGH!|LA!wu%N!wh/{!s3/|O3S6}!tu0|!#i/02S6~!zL0}!zL<~O!~|@5x!tH-70!v+/71!~mK70O3S72Q71O4S73!zsL5z!tK/4O3S75!~1376!zg:!wC<73O2S7!$S9/72!v>;77!v>>74!v-08!v-<75Q78!}dK62O3S79!u_4:!u_3!}F<!vI%;O!}F678O2S7<Q12Q78!}F3!s^%=!z~+2Q7=!}FA74!}F%7;!}F&!sd%!}F@7=O2S7>!wF%76!w1,>O!}F4!|PK79!{u02!{u37!$PF%7:!t=,?!xH>6!$V-/7@!#;?K5O3Q7@O4S7A!x\J8O3S7B!x\4C!x\42zQ10Q7A!u#98!u#0D!u#%!vb$Q!sp%012Ff5Q66f@O6!xM'@!#If%2Q66!#4h&!t6%!w#3BQ7DO4!tJ$!w[;f0O2S7EO!#iA<6WO!#{%;7E!wV%!tx&2Q69fAO6!#8#>9O2S7F!xH&C!sp,F!xH'!#ik06VO3Q1<Q!$G/'!$YE4!#Kz-7G!$F}2!sV5!$Fm-7H!sV';Q1<f1!#jK$7I!|K-!#i[1Mf!$Fm-7JO3S7K!#iN@!sK%L!xY'!#iQ9!sL%M!%O}+7N!#O%%!tj%!%GS%7O!#3I;1Mf[!tj/PO3S7QO2S7R!#3[4!#5i-P!zF0S!wc&S!u>4!sw$TO!#3q,T!#3qA!sX$!#7U$!#v+&!sg%S7VO3S7W!#3z>TO2S7X!zY>!t,%Y!z\<XO!#4I,S7Z!}S'!v`,7VO2Q7WO2i2_3IHl!}m$_i2`3IHs!s3$`i2a3HLp!s3$af!#~T96_O3S7[!#n#$5l!yU?!#v_-7\O3S7]!yUB!sK$^!yUC!sL$_!yU-`!yU/Q1L!yV&a!ut-KO2!y0AJ!y00!#L`%7bQ7L!xt/L!xt27M!x`$K!x`'!#}C$!#9V?LO2S7c!xZ?J!#45=!#ME%S7d!x\,e!uu%f0Q2_O1Q7eQ11Q7RQ7Z!|O-R!wg6\!wg/fO3S7g!#ij8!sC%h!t=%!%0#,D!sL4Q7iO3S7jO2S7k!%4L%!}u7]!tI/lO3S7m!whB1Mf^!s[/n!ww0o!ww&o!u14nO3S7p!x3/p!~%B!sX$q!vQ67nO!#[O&!sx%!xXApO2S7rO2S7s!x[=n!x[>r!w7%t!xY'!v>C!#VJ-7u!v>0v!v>&v!v>4uO3S7!#LT-7!#LT$S7x!vA=!s[$y!vA7!s@$z!vD'!#Ln%S7{!vG?wO2S7|O2S7}!vG=u!vG>|!vG%~O2S80O2S81O2S82!{eB`!vM-83O!#rN983O3S84!t0$85!{b;!sf$85O3O2S86!#Nk+!wn8a!tG/7!wn/88!wn%8!#F|387O3S89!wn-!#cj2Mfb!s~/:O3S8;!{QA!sK%<!v=68:!v-+8;O2S8=!{TB!sL%!#G^%!x08!sy%!x098!#H+,!uU<c!uU/?O3S8!$pRA!sK%A!uU7!s@$B!uX'@O2S8C!uXC!sL$D!uX??!uX>D!uV3!zT:!#]x-8E!zT<E!z%%FO2S8G!zT<EO3S8HQ8GO3!#Ky$!vv7e!t@/IO3S8J!vvA1Mf!$=o,S8KO3!w&7K!u3<KO3S8!#;rD8LO2S8M!w8?K!w8>M!w80!u?:!$?V-8NO3S8O!uB7!s@$P!uE:!sC$QO2S8R!uHC!sL$S!uH?N!uH>S!yXHh!uI/T!wK<TO3S8UO2S8VO2S8W!y[<TO3Q8W!yX'!vf:!$>M-8X!y#9X!tZ<XO3S8YO2S8Z!v`B!z}5!$>p-8[O3S8\O2S8]!w'?!sM$^!w-<]O2S8!$in$!$-G:!$ot,S8`O3S8aO2Q4J!tB$!$/h<!#g,-8bO3S8c!#9P$d!#FB&!#{^,nO1Q18fl!$5v3!s?$!u2,\Q13flO2O3S8e!#{UEn!#{U'n!#{UEn!t@+!#{U&nO!$5s'!wc$c!s,%!#{RGlfl!#{R%l!$5s%jO4Q8e!#{O2qO1!vi'`fq!u^%zQ13fpO!$5s0pO!$5s0pO2S8ffp!#{S,p!#{S-8f!$5s2qO!$hL?!#h[,!$2i@Mfs!sQ2!$5d@t!sT1!#zmMMfu!sb/S8g!#zZE8gO!#zZ=!$5d;1Mfv!zs/h!v,K!sa$w!sa/i!v=N!sd$!#f]-8j!vM\!sr$y!sr/!}t0lO3S8m!v`Gm!v`3!%\P'!%\V6!s%8!$l41:Q24!%S1&8n!%TY9nO2!%RF,4!%R='S8o!sX&!s/,n!%R$2!$l~C!$l<&7!%%/%;O2O4f4!sD'!s:$9O2S8pf;!$m3+O4!%h|'5O2S8q!$mF-!s`-8O2S8r!s`/!$m]36!sW0:O2S8s!t91!$myG!$l:\!%f?$JO2S8t!$l2Hg018RS8u!sB7O5!%MoI!tK$!$&v+8O8!$mPC!uZZNQ!uOK!u%G!%POR!tO$!u^Q!$q7M!%mQ%!&Lb'8vO1S8w!~9%x!$,M&8y!$qLe8x!$qL'!%|M+HQ2TO1S8zO1O2!t=+{!uYa!t+%qO2S8|Q2V!%3#&GQ6ZO3S8}!t6+~!t6D!$18b!$2f'qO1S90O2S91Q2UO3S92!$BRG92!yK0!$3FEI!uK[!%p@8=O6S93!w8H!x>$!yX$9!%z1$95!u3$!$5SL!t4AUQ2NQ95!}BK!#4&:96!s?5!#4;5g019ZO5S96Q96O6!$7<C!v]9>O6!sXR?!sXT@!sX=8~!s[;AO6!$}f$!$I:$!~=_\!xT0!$:]_!$<,$!}Y,97Q8~!%^v+!s$1!%_+Ri2b4__x5!s4$bi2c4__x6!s4$ci2d4__x7!s4$di2e4__x!sp%ei2f4__x!sx%fi2g5__x1!#@x$gi2h!s5$!&,V$h!s+$!$~k&B012Ki2i4__p!%vn$ii2j4__p!tR%j!#A8S!#B5,f4O2S98!#CN0!#D}%f8O2S99Q1{!sE0!sB%;!#Ij+R!%<P-f=!#M?&f7Q1Rf5f6O2S9:O3!#_v3f<f9O2S9!$tb%9;f;!#J1$2f6f!$vV$fBQ12f?f<!s?%5f<f@O2Q7aQ11fFQ11fGQ11fH!#V]'f=Q1Rf;!sW$3fI!#V}&!u1-!tM%!%5H$1!%J7%Rf<f=O2S9<!uL'f>Q9<O3!$>j3!s+Y!%c&<b!s+$!$8u$d!s+$e!s+$f!s+$g!s+$h!s+$!%yk/!s+$i!s+$j!$%=?!#U<2kO3S9!ua$!#a^?!%Pr=9!#a^%!wy$!$++,!#e@78kO2S9?!s~&O2S9@!s`&@Q9!$+v%!#n]6!tv%!$R-%!$Bc48lO2S9BO2f7Q1`f{O1Q9BQ9?!t_$!u|'!uy+D!uR6FQ1J!tP$Q9AQ1Kf5f6f9f<f?fGfKf_f`fO!&A_%K!$C6,!$C0;i2k!$U2%!%IO$ki2l2z!%I'$li2m2H!s2%m!$CM:!s+$!&FG%i2n2X!~H%n!&D~$!&D|'1012!s/$!#M9%Hi2o2X!&&J$o!sR+1!sR;p2X!$%u$p!sREq2X!#4<$q!sR=i2r1!#69$r!sQ$_!s+$`!s+$a!|W$<Q7[!$yh%!#xh$?!$%+$9CQ!#y&2?!#y&$9DQ!#vM'1!&\l&?O2S9EO1Q7N!#b$+7Q!#zj17T!z#'!#ZJ&7U!#zB%Q!#ua$!s;%m!s^3p!s^4q!s^'!sK,w!sK4y!sK$Q!#n'$!#X$$9!sK38<!sK%!$/[$1!&Yu'!#ar%f0Q8FO2S9F!#6N'8HQ9F!#4%$012F!s`%!{3+!sd0!#Rv'f0O2O2S9G!sl0G!sl3!s\$!sh5KO2S9H!#5Q'0Q9H!s`-!#^M-e!#^M$c!#^M3e!#^M5cO2S9IO3S9J!#^PEe!#^P'e!#^PEe!tC+!#^P&eO!#^P'c!#^P$c!#^PKcfc!#^P%c!#^P%aO4Q9J!#^P2h!#^P-hO!#^P+gO!#^P0gO!#^P0gO2S9Kfg!#^P,g!#^P-9K!#^P2hO!#^P,8Y!#[+-8\O!#ZW08a!#Z&?8c!#YO9!#cx&pB!#\yNm!#ZW,9!$M7-9M!#\|E!$vd-9!$EY-9O!#]#Ho!sZ/P!#]#`p!zr/!so,S9Q!#\yE9Q!#`[31!$[z4!%\n-!#FI[!&##%MQ2PO3S9R!#O[G!%~t$!sS+!%]\G1!$=i%RQ!&j]%9S!~u/S!#AH%129f0Q1K!%]]&!s+$!$WseQ8Af0O6Q8@f1O6Q8Bf5O!#H%$o!#:U1!#;U9!#:O1!sL6!#:J8!%#<%1020101f0fQfP!$lb%!vO%U!#630!#@<0!$>6$!zq76VO3S9!$9;$9UO!#r=9!sf$9U!~{,!t597G!t5;7GO3S9V!t5%!#sL;!sf$9WO3S9X!t6-!uB2`O3S9Y!tX&!#C^26a!#:~&2S9ZO!#CQ$Z!ul4!sj$[O!#u~+9[!$S}A`O3Q1RQ9Y!|k'!sd$O!#t5>9[O2S9\O!#FE<!s|%!#FE9\!#J:&!s$%!$5?+!w>5HO3S9]!wA:!sC$^!wA%_!wA+7_Q1RQ7!s['7!sG$O3S9`Q2n!w@91RQ7!$qF-9aO3S9b!wP:!#G1&9a!$-;-9!$:4%9c!tv3!st%d!tv%e!w]'d!$3-$9f!w`<9a!w`&b!w`'d!uA'g!wc?dO2S9h!wc>!t#%!wc:h!w[%S9iO2S9jO2S9kO!&by-if\!#?q$Z!#?q3\!#?q5Z!u$%l!#?nE\!#?n'\!#?nE\!t@+!#?n&\!#?n+Z!#?n$Z!#?nKZfZ!#?n%Z!#?n%XO4S9mQ9l!#?q2_!#?q-_!yG%n!#?t%^O2S9o!#?w/^O!#?w0!sI$pf^!#?w,^!#?w/p!$sv+9q!s[&_O2S9rQ!#?}+4O2S9s!#@$,9O!#=X&8=!#<{0S9t!#?{0@!$sb39u!#<T/8C!#<L0S9v!#@1G8!%>h-9wO3S9xO2S9y!#@$>8!%5G-9zO3S9!%/rBRQ8!$iN-9|!#?h4S9}!#?kA8!#A9/~O3S:!%/t3S:1!#?e5:0O2S:!#?h1S:3!#[KH!&HJ33s!%bh3!#teD@Q!&k]$S:4f:Q8s!#s`,8rf:!%bu,:5!#t\$!s^-6O2S:6f5!#u#/!t;'3Wf:!#tR1!s6'8p!t$17!#tKH!#n=D!#mHb!#C1-U!#iE%94O2S:8O3S:9!#hAJ!#mEV_!t;$5Q8|O3Q2W!%bQ-!#f88<O6S::!t\\!#l;B!#k{$!uz%8vO2S:;!#l-h8|!#l-P!vT@GQ2VQ!w_53I!#gI`!s+$!%E}$c!s+$d!s+$!%E?$f!s+$g!s+$!%fN:!s%799!#;+'!%|:-f:O3S:<!&H<%R!#dh$S:!%5$,Mf:f5O2f9O2f!s=%f?Q12f;f7!#C$$5f7f!#d#+7Q1Rf:f;!#B\$2f7f8!#d4Q!#ct`!'5P,!#a169~O2S:!#cC%:!$b\$S:?!#a?$iO1Q:>Q:0Q8RQ8P!#aB5!#BQ0!#6o$@Q1Kf9f<f>fCfMfNfXOC!xO$!#LFl2nQ9eQ9kQ!#=b;9nQ9oQ9qQ!#<O$9sQ9tQ9uQ!#;;19yQ9}Q:1Q:3!%-%?!%,q\!|??!%'`$!$#-'S:AQ!'>~0!#yD9!%,dC6\Q:A!%+Lg!{Y&0f1!'=5$S:Bf3!%+V'!%+=&!&fd$!zvF;f0Q:?Q:!#_g':>fCfN!%'Lr!y7$fQ9j!y7~!y7k!%4&G!#:/$!$%d%!yE+C!yB-:C!%2$jQ1M!'#0%:DO2S:!$m7$f1Q6]O2S:F!xOD!yI$Q:>!#M^'Q:!$z#+!#LM,:0fCO5!xhvgQ9i!xhY!#G&:!&/I,S:G!#_~B8!&>k-:H!#_o39xO!#_B>9{!#^mF{O!$@J>!#;74!s%&!&f}<!&g|4!sM,8!$=4+3p!sM,!$<G,!$<CK8Q8rO4f8Q:6!#FB$!&&;4!#En$qf8!$;i=!$<|&:4!sM/!#F:~!#F:M91!$4Q,Z!#C>&zO2S:IO3S:J!#BMf!&be%[!t?&!~x-!#CLf!tq5!tZE!$+Q+:K!#CutQ!{:<2Q!'-P0R!&si/:Lf8!#Wz&f6!$%{$7!#Bm$!s9$3!sW$f5!s9-5!s9%9!s90:=O3!#C3pf0!#BF+8RQ8OQ8PQ:2Q:@!#[}3~O3f9f<f=fSfXO=!#63pf5!|H'i2s3Hus!w7$si2t3Hn!#gQ$t!#g'<i2u5Hprev!ss$ui2v2C!%e2$vi2w2C!#iK$wi2x2C!#|I$!'i8$v!sy'1!#{{9!s+$w!sL?!%f>$y2L!u{%yi2z3HL'!s3$z!sE%!s2'012DO!%U$$Gi2{2E!tY%{i2|2E!#wB$|!#~\D}2E!#}\$}!#~0>!$#b'T!yS$<Q4cQ1?O3g01::Q4XQ!&0S24wQ4x!s70zQ4y!#_o'4|Q4}!#t}&!sI+~Q5!sk052Q5!#`K+53Q54O3O2Q!%~q05=!sZ0?Q4I!sZ,@Q5AO!#}=/5CQ4N!sG,DQ5EO3Q!%v$1h!sG,PQ5Q!#}5+!#J=04jO!#}F&!%s^$2eQ!%r$,!%qr,!'IV$1Q!%q5$!%q&3f1Q!%pv%!%og2!#}614k!t>0!si%!td25YO3S:MQ13O3S:!$%F+f!'v%'3Q5^!t1,!tv/Q:MO2S:!%&u$1Q!%sD&f1!wq+2f1!#kq1!%s<$:M!$#P%!sQ$O!#k_46i!#NR$5hQ6kO!#jx,!u_8!#351!w04!uN-!#@>2!uv%P!uc,!ut&!%~W2!um%!ub4Q:P!uc,Q:P!ud1f1!uc/!sR&O!#nE>:PO2S:Q!us+!#i:&:Q!u{/!u}5!%{3&5S!$/8$:R!x`=UO3S:S!%sWA!sK$!$/$3!w/2!sL%U!vJ4T!y9-SO!#n1@5V!#n1-:V!#T:%VQ:!%0=-:!%0=2:U!vy$S!vy'T!vyETO2S:WO!#m[<5VO3S:X!#m^::W!wJ7Q:Rf?!%yg3!v7$Y!%6}>!z7%Z!%6q?5nO3S:[!sJ$!%6X=6BO3S:\!x@A!sK%]!x@B!sL%^!x@3!%69=6dO3S:_O2S:`!xW@6d!xW0!&Ug%:a!tw4!sw$b!xk/b!#x>AdO3!x|$_!x|'b!x|EbO2S:!%0E>!s|%!xy:c!xw/S:d!vH+!x6$f!&nZ$pB112_!s+$`!s+$W!%5[:1MfG!#C:-eO3S:f!%5jC5rO!%~WBr!%~WD!sk$!%5R&:g!xa'!%5D,:\!}{B6!&8Y-S:!#wP%:hQ:]!x6/]!}{3^!w}$\!w}']!w}E]O2S:i!w}?B!w}>i!w}/O2S:j!ud&!&+e76CO3Q5kf5Q1Lg01;\Q6BQ6CQ1[Q6FQ!%m?K6GQ!%lV+6HQ!%kt&S:k!%kw96LQ6MQ6NQ!%jn$6PQ6QQ6SQ6U!&U#>!&TY:!&Ss2!s+%A!&Tc:!&TV74mO4O4S:l!&TGY!&T$b2SQ90!|&%m!&T,3S:n!#PY`!$aw,1H!t7+!#o[&S:p!#Pa`[!{R$o!$ab':m!t$+q!#cRB!'LtF!%{4,!$VV&Q2]Q!'{y%2_Q2`O4S:!'wF$!&U0]!&To$4sQ11Q4tQ!'5f%R!s+$!}#'O!#d84!#^m=!s+$!#kd$fUQ!&Tq/U!&Tq&WO1fU!&Tq5!#O`:!#^aB!}+e!v,&!&%+lY!&%+06;O8S:sQ2]Q!w{H!#cP-1f2Q6=O2Q6?!wA:;S:t!#c,%3fUO2!&#B,UfT!#P3%!w%`f2O5O6Q5lQ!&:X'5lf!&9%,~2H!s{%~!u6$!$;C-!#Ad&:f!$Ng$9CQ!#:1'9DQ!#7W'9E!sa5!$;~3Af@!$;~%W!s+$UO!#Qu$~Q5Tg01=<Q5U!$1}/GO1Q18fE!$1}3!s?$!#9K+\Q13fEO2O3S:!&94FG!$1}'G!$1}EG!t@+!$1}&GO!$1}'EO1Q1c!s,%!$1}GEfE!$1}%E!$1}%CO4S:vQ:!&973JO!#=w$3Q1`fJ!#5\$w!$1}%IO2S:x!$1}/I!}e'Q5tfI!$1s,I!$1s-5t!$1s+:yQ6HQ!$1i'!#Bc$z!#gs;6lO3S:!$/aA6r!$/Q5:|!$/Q>6{O3S:}!$/A4~!$/A6}O2S;0O!#h</S;1!#<yI!#;yD!#:\D!#9wD!#9?,!&fL`Q!&e$&P!#750P!#75&RO1fP!#75n!zG;:wQ:xQ!yH+:zQ:|Q:~Q!w@4Q!#75C!#6J$!'s$HQ!#5t,P!#5t/PfO!#5tg:f0O5!#G'&<Q:Y!&V'%!#G9$X!#QL3UO3!#]+-<Q:Z!sX/5g!sX4YO!#J2&!#Np6:eO3S;!#He&!#II:1RQ:!%CO-;!+S:/;4!#HQ$;4!|j3!t+%5!#Im,;5!#N}@:e!#N}$;2!}$&!sd%!#I~?;5O2S;!%fK%!#I~7;3!#I~<;6!#I~0!#`]%<Q:[!vx/!vu3sO!&9o35rO3O3fCf1O1Q:jQ11Q:`Q:d!wC<6lO3S;!&e>+!%x{':{!vQ-:{!#RPAl!vQ&!&e%&!sd%!#MQ@{O2S;!%Ov%!%xg,;8!v'5!u08r!zD+!#Om;{!y:0!'gj$Q;9Q:!'Mu-:}!uSB{O!%Ct6!s=$;0!u\C}O2S;:!y/>!t,%!y/::!v$/!ub@5x!ub0!$s=%;;Q5y!ub-5y!ubA5x!ub8!s=%!xH$5y!xHD5yO2S;<!uj>!sv%!uj:<!uh2!xk75zO3S;!$7n&1Q!%vR'5!zu/5!zuB5z!zu&!&k$&5!zuE5!zu$!%v>4;!%v>5!wr<!%~o-S;!%ut%;?Q5!zV/60!u4B~!wr9~O!&?w$!u=@60O2S;@!wj?~!wj>@!wj46R!|TB4!|T94O3Q6T!t|CRO2S;!'I/>!t,%!t|:A!yfD67O3S;!&I{&!w~07!%X`%7D!#C=3!s[$!+ey-;C!u{B7!z/&!%Z8&;C!z/D;CO2S;!tS'!%vf+;D!z/52Q9!#hg+9X!$W%>VO2S;!%x|>!$_7$!vp:E!vp0!ua8_!x^9_O!#G^:_O3S;F!v-EFO2S;G!xz?_!u0>G!xx39]!xd7!#?`07!&cR-;H!}t0I!tX%;IQ9!&:%+2Q9^!xyA7HO3Q9_!ua@9^O2S;J!ua>;H!ua>J!y749`Q7d!&$Y&!+6A$!u}'7g!u}F!&uE-!uz/!&r~%;KQ7!&>m+2Q7h!uz+7j!u^>7hO2S;!&rc+3N!u@$S;M!uC,!&rE3012Ff!&Rj$!&o{67!&`N-;NO3!&fy?1RQ7!%Wa,O2S;O!&g-1;OO2Q1SQ7sQ7t!tw$!v:1u!v::P!%ln$;Qf3Q7}Q!&gk$8!w|-S;R!#UK/bO1Q18f`!#UK3!s?$!xZ,\Q13f`O2O3S;S!#UKEb!#UK'b!#UKEb!t@+!#UK&bO!#UK'`O1Q1c!s,%!#UKG`f`!#UK%`!#UK%^O4Q;S!#N#2eO!z=%3Q!$zS&!#UE%dO!$y:0!s6$!v:%\!s6&S;Tfd!#UL,d!#UL-;T!$y:2eO2S;UQ!$`>+L!$y=/!zv$!$`;$VO!$=t<8Y!$=t?8ZO!$=l<6<Q!&^K1kfj!&^K/!%/s6302z6pB2130i312H!s2%1!#OE:S;V!}F+!$P?4;RO2S;!#y{%;W!}T,!vG%!zT-c!zT%a!zT4c!zT6a!zT%X!zTFc!zT+c!zTFc!t@+!zT'c!zT,a!zT%a!zTLafa!zT&a!zT&_O4Q;X!zT3f!zT/f!zT-e!zT2e!z-,Ufe!zJ-e!zJ0U!zJ3fO2S;Y!zJ-Q!zJ0U!zJ,Z!zJ?\!%[&F\O2S;!zU>!$Yc9!$dB1TQ!+,15!$Dd>!%XZ18qf6!#rB-S;[!$Dl=!$DU36!sd/S;\!#s92!#ipC!#q6D!$_+'S;]!#p~e95!%Sb12SQ!%NB%;^!t8+_!t8D!#qM9!+A#EWQ!$bEM!+R]E!t>?:;!%JC/!v^a\!u20!sr+:A!$beo;!{_998!#5D'!'qe-f6O3S;`Q11f8Q12f2!+@@$Q15!&^H$Q12f7Q9!#UO&!s]%!+:`$2Q1M!$bh$!$asM!$E`H!&_?>8b!#@n0aO2!#dp$nO1!#Bt,8c!#A#'af7f:f;f>f<!%C5%=!#::@!#:4$!#:-@!s+$Hi322X5pB0132f0O1Q7~g01>]Q;RQ!#:O,1U!#Fo3RO3S;bQ1WO2g01@;S;c!#:i-d!#6%$;d!#GV%;b!#GE1!#Eu,!t+51RQ8!$K3-;eO3S;f!#G~$!t7+eO2S;g!t7&g!t7'f!t74!#DS1:!';Z-Q8;!#]q'!tU4:HO3!tB1:H!yt&!s8+9wO!$~z:!+'P4!+cZ'!sQ3zO!$?@$!s~-|O2S;hQ;M!#H3'!s]48IO3S;ifKO6!sa0z!ta+;i!tP4g01AFQ9|!#?</h!#?<$f!#?<3h!#?</;YO3S;j!#?5Eh!#?5'h!#?5Eh!t9+!#?5&h!#?5+f!#?5$f!#?5Kfff!#?5%f!#?5%dO4Q;j!#?52k!#?5-k!#?5,jO!#?50!s6$!#Fc,jO2S;kfj!#??,j!#??/k!#??2!+Gv%!#?<%c!$^#=9LO3S;lO!#u2?9NO3S;!%s+0!%>JA9PO3S;n!#@$E;nO2!#GTOqfp!#GTB!#4@F!vj'!#Pz'!%2_-!{t$!%AL,O2Q;!%1/&RQ;!+zz&1M!#6A,;o!#3m&!#Qs&o!#3~0!t6,:>!t%1!|X'~O2S;p!t6,p!t67:>!t62!s7%!#3}11RQ8T!#QR7Q8U!#42'!uq51RQ8!&S#-;qO2!t{8;q!tD+R!s;+1RQ8!&Q9-;rO2!u:7!#KO'rO2S;s!vW3!s7$g01Ba!ti3`!uI8S;tQ8aO!|U%2Q!s4+5Q8aQ;t!t'%!#W-$MQ;!%<^,;u!|,%15Q8cQ;u!ve49M!t50vQ;lO2S;wf0Q;wf0i331YpB0133f0O!}w$;lQ;vO2Q37!sq3OO2S;x!wN,;m!u[$CF!#]}-mO2S;y!tv$!%~e-;zg01D]!#ZF0!sq,!+k~,GQ4p!sY%{O!#O20q!#6t$o!#6t3qO!#O24o!#O2$|!#6{Eq!#6{'q!#6{Eq!t@+!#6{&q!#6{+o!#6{$o!#6{Kofo!#6{%o!#6{%mO4S;}Q;|!#6~2t!#6~-t!vA%~!#7%%sO2S<!,4W0sO!#7+0!sI$1fs!#7+,s!#7+-<1!$,7+<!vd'tO2S<3!#72,gO2S<4!#75;8h!t,%!#72<8!'q=5S<5!#72>8jO3S<6!$,>3<7!#755<!&ka2OS<8!#P7V!$nQ+!$n&6!$Cj?2Q;[!#Os33W!#Oc-!&&L5;\!&&0I!$A{M!%|_%<!%/5&S<:!#O{e<9!#O{'!%}a+<;!#OkY!#M\E!+0C+3]!$mpeN!',_+2P!$noL!u5\!%70%1!%TY$<<!t?+!sa?<<Q!+|b-!tn/I!y-[!+V3+GO3S<=!tWI=Q!'11/\!'111!#R#~0Q98Q;`!#9,0f2!#Q:$Q15f4Q1Mf5f3!#@6-!sL%Q1Mf7f4O2S<!#{=%<>f!$/w-13!#RG'9:Q3kO2!#R5E!#R/L;{!#Q^$|!#>m,1Mf!&yT-<?O2S<@!#>_-<!$}L-<AO2S<B!#5f2<?O3S<!,`}&!#RL%<fXO<!#E+d!s+$HO3!#B<-;yO!s3-z!#A|$!#:@:;~Q<0Q<2Q!#9,$<4Q<5Q<7Q!#7'G!#77=mQ3U!#`HN3V!%DK':4!#`C0!%E#0!%DZ$!%E0+!#7p1:5!sC-8q!s1,s!%EH-!#7`H!#6{D!#6CE!#]V?IQ2WQ!#`#'!sr`;^!#b,/!sr`95Q2Ng01F<S<DQ!$T;+8!#9>%!%$%$wO2O3S<E!t@g<EQ2WQ:I!#8&~!#8&,3u!#6Q%F!#6QHF!#c^:::!#aT-!%E=~!%E4G!%Ds$7!+y~&:!s/%5f:Q1UQ:Lf8!#MZ'UQ1R!+Cv-f9O2!,;p$!#7;28f6O2S<!$%A%<G!%EI$fA!#6zC!#7-T!%D~;f0Q3K!#7F,!#PV+<B!#P<7<A!#5Z,!#L]+<!$/m%W!#\Z2<?O3Q<@Q!#7M2@fDfJfXOB!#7Qk2p!#N}'!,DO,!$~F$11000i341o!sq$!%~~$Di352AB!s]$5!%#T10!%$g3362P!tK$36!sX$!%kA$D!s^Cp!#dR'!tc01!tc'Q!#UD37n!#UD87pO2!%dN+7zO!$'v5;PO2S<HQ;QO2S<IQ8!w[$!#PI,a!#PI$_!#PI3a!#PI/9rO3S<!%z8Fa!#PB'a!#PBEa!t9+!#PB&a!#PB+_!#PB$_!#PBK_f_!#PB%_!#PB%]O4S<KQ<!%z;3d!#PB-d!#?;$!'V6&cO2S<!'V60cO!%`z'Ifc!#P8,c!#P8-9I!#P8,NQ;TQ!#P-+JO2S<!+T_+!$$,$!#xS%R!#O\2!+T[/Q8U!#OH4!+TW0!$$a/!sF$R!%>n5!$aGT!&Ep,3I!#6rH!wh'2!%Jt$Q3J!#4I4f!$s038[O3S<SQ1KfL!#a:fQ2nQ!{U$!s/$HQ;QQ!xu<<LQ<MQ!wv+<OQ<PQ<QQ!vbk!#vx+6\!vbP3;!~%/:D!xR0!vi+!#\O'sf<!vYh!vGi1!%M\V:A!#x\/!#=zL!tC,:BQ12Q:Df3!vM7!#;[$f0Q8\!vV-;!$Y-/!#hEZ4Q2nQ7xQ81!va~!vaEC!va,C!vaZEQ!%On<!$;r,!#yZ+\fD!vag!v_${Q80!v_m!s%&!#MJ&3s!$-aT5!#M'+!%kE0!$-^D5!#M5+!sa1!$-[O!$--D!$,>D:K!y,,K!#Gh^!vy33cQ3e!#;F$!%e&$!,C[$!%9_&3Q1Rf4!%HM$!#F-Rf0!#E_$lO1Q;ZQ<S!$GZ28[O3f7f:f@!$fi/!#5O~!#5OG!}u<!#T6/Wf2!%S+$1!y<,!$4cP!%$Z89!#MzBDQ!#Pw'8|!#Pw$:;!%op$!,;N,S<T!yI+<T!#N/`!v961S!%\}%R!%\}$!#MD'3yf4O!$0M'S!%BC%R!'h6$!sL,df5O2f!#iJ2!#LjAf0Q8_Q1WQ8^!#8P,!#4w'f?O7!y^e!#XC&i374Hf!,|^$3!s~%!%K|/!$/13NO3fA!&7%$3!$'2$n!&7%G!&KRC!s+$p!sLHq!%LhAri382HP!tr$!xi%a!&8OGGO4!$]F3RO3f0O6!%7z3RO3!+9^$@!s>5!&:A&{!s+$|!v>H}!tpB!%O4%!$}52!&<^%T!s+$Uf8!,bb1!$}q%!%Qw<i392I!xZ$3!|,%!tb%!,c<%!v`$!s>%3f1f3f2f0!z<&!td%3!sT/o").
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
      ltac2:(KReplay.run1z (kr_t_ItMath ()) [] "#%+Xp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000iS12g01F_g00DKS13p,2wlp,4rootO2S14g00CB!s<35O2S16f1O2g001cS17f1g00;JS18g00;gS19g00<ES1:g00<jS1;O1O1S1<!sl-=O2O2Q11Q12g00A[S1>f2Q15O2f1O2Q17f1Q1>g00@dS1?f2Q19Q!sn$2S1@!sN$O2O2g01G<Q17g001ES1A!s?$g00bKQ10Q18Q1<g00?YS1!u=%!sf%C!sC$1Q12Q1Af4O2S1DQ17f4f0O2O2i201zpB0120S1Eg00aT!sW$>Q1=!t/$S1FQ1Eg01HW!uH'!ss&Q1!st$Gg01J0S1Hg004aS1I!sf$4!si$6!u3%3S1Jg01KO!s>$5g00F3Q1Ig003hS1Kg00JNQ10!u+%2S1Lg00JnS1MQ!s%Og00ETS1N!wF%OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1X!sZ%YO1S1Z!s2%[O3Q!uB$g00G\S1\Q1LO1S1]!wc$:!s%-!x_&^O1S1_O1S1`O1S1aO3S1bg00G7Q1!wh%IQ1KO1Q1\!t#%O1!s?$Kg00H<!s9%Q1\f1!sI$f0O1!tP&Kf1f0O3g00HY!s1$2O3i211y!w}$1i221x!s1$2Q1LQ1]g004GS1c!sv$]O2Q1[Q1aQ!s7&aO2O<p,4HlenO4S1dQ!tt$KM!uV&e!xK']O2S1fg00n8S1gQ!{70hQ17!sK$<O2S1i!sY%!sF+!sC'=O2pB1000!s+%S1j!t&'!s]$kg00n`S1lg00o<S1m!t2,f1O3pB0000i232Ha!uU$3S1nQ1kQ1l!sm'!t//!sF$oQ!tx$Q!{h0pQ!tp'!s>/!ts'C!ts3q!t2'm!sp0!ta,!t['r!t[1C!t[3sg01L0S1t!{\%f7O3S1u!sU'5O2!s1'6O2S1v!tN'w!z2%R2S1xg00M4S1yO1g00RRS1zQ!s3&SnS1{Q10f!uY$|g00TLS1}!ym$g00TjS1~g00UNS20!s;'V9S2!s-$XS22Q22g00W8S23g00X`S24Q!sQ&Q21Q!sG$Q!sB$YDS25!tc%YoS26!y]$AO2S27g00]HS28g00[9S29!sA$;O2S2:O4g00[\S2;O7S2<g00^SS2=Q22O1Q2<O8g00_5!tA,3O2S2>g00_Wf0f2Q1cg005\S2?g00=OS2@O2Q1IQ!s6$`If0f2O2Q2@O3dg00a5!td%f1O3O4S2Ai244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xJ$7!sr$2Q1Af0O2S2B!s3&1O2S2C!xS-7f0Q14f9O2i287__arith!sw$8i296__sat2!s6$9i2:!s6%3!s6$:i2;!s6%4!s6$;i2<!s6%5!s6$<i2=!s6%6!s6$=i2>4cstr!s4$>i2?5Hlen0!s5$?Q!}|$Q1eQ1fQ1hQ1jQ1nQ1oQ1pQ1qQ1rQ1sQ1uQ!yr$Q1x!y[$Q!yc&Q1|Q!yO&Q1~!xr7Q!y19Q!y+$Q!xt$ZRS2DQ2:O4Q!x_%EQ!xZ+EO8Q2>Q2A!wR%!wF%!w=%!w5-7!w5+F!s3&1!|_0!w2$5f:O!vo%8!vu%!vk%!va%!vW%!vM%!vE%!v<%O4Q1vg00b0S2G!x9&6O2S2HQ17f6Q1FO2!v`I!~$'8O3S2IQ1wp-0!u3$!s%3g00LTS2JQ1yg00M`S2Kg00NLS2L!sD$1LaS2M!v\$!s7%0O5S2N!sc$VO2S2OQ!s4&UO2S2PO3S2Q!sR%!s?'TO2S2R!s4'SO2S2SO3S2TO3!sO'!t/%Q!sJ'RO2S2UO3S2V!sH:QO2S2WO3S2X!sH:NO2S2YO3S2Z!sH/g01MJS2[!sJ$aO2S2\!s?+N3S2]!s1&\S2^!uf%\<S2_Q1^O1S2`g01O=!s>%PGS2a!sm$!#A9&Q1;Q!s9&AO2O4S2bO3O2!t`'OO2S2cO3!um3!tO&Q2UQ2T!sE>WQ2W!sEA!t6%PO2S2d!sPAY!sE%!s?2YQ!s^%!s$5g00QFS2eO2!}K'O3Q!#82,2S2f!si$!s+-!#8D$4O2S2gf2!s5&7O2S2hO4f7!sL05O2S2if7g00SPS2j!}y$O4S2kO4f1!s}'!s=%!sa2!|/$lf3!sE'O4O4O4!#3/B!#3FXQ28Q!#92%:Q2_!#B3,2mO1S2nO2S2o!#3a%!#3^+!s{K2_!s{$!sx&pO2S2q!ss&O8!su+!u1f!u4&!t7&rO1O2S2s!#5i't!t:asg00\aS2uQ!#<q%!|v$v!v53!t&X!vF+m!u'%wQ2ug01F<S2x!sA$qQ2oO3!t:h!vR%w!srkDQ!y1+S2y!suBg00X<S2z!t9Vx!vG,1_O2S2{!v1$!uC$!#;=&!siB:!t|$x!#5?$lGS2|!s=${!x?'!#O['2}O3!w7/!vEF!uIWq!u3${!t3&g00]oS2!t-8f9O6S30!wuc}!|=-^O2!~04<O8!s$3!#>x@i2@4__x2!s4$@i2A4__x3!s4$Ai2B4__x4!s4$Bi2C4__x5!s4$Ci2D4__x!sl%Di2E4__x7!s4$Ei2F4__p!#D9$F!#=x:Q1D!#?1%3O2S31!#@8$!s9&7O2S32!#O9$f8Q1aO3S33!s6,>f5!sJ%4O3!sY&9O2S35!#A0%!s3$6!#Td&>f9f:O2f6!#V%$6Q1>Q1?f9!yG,f:!#Ux$!sX%!sU&>!#K#%!sK%f9O2Q35!#LY-!s+P127!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0Q17f?Q1=O2Q1]!#Al%?Q16!#Mf,>f1f6f7f9f:f;f<f=p,3HM1OA!#CfRg01O^Q1?f7!|Q-37!#Wg$!#C_G2I!#GA\E!z}0!#FgD2FQ!#Jb45f;!#FVT!uQM!{'-!uW2!#>1-2O2f1!#>-+S38!usD!#3|9!#3J84O6!#5wG!#<='!x8&9!#8,&3:!#>=K|!sv'}O3S3;Q28Q!sn+!wlC!#3S$!~]41f!}5$0f1!|y%2Q1?f1!};-2!#Kv0!|=-!{w$2Q16f?O2Q1=f?f=O4!x^SO5!~m%Q37!#V=%!#L#S9O3!#K|82JQ1yQ2K!#FZ&W!s/'c!#FT%S3<Q!#F#8!#Et/!#D{&2!s6'if4!#Dq-f1!z'&3O2S3=!#E$D!#='F!x[%o!x[$!#@Z+!yU'>O3S3?Q28!sU&39Q!s:%@!#?il3>!srK!|@P7!|@I3?!#>fL!#=6J2r!#=6'S3A!}+J!t\%!vv'!#=YH!||-A!#=A$!#=9$!#<m<2!#;G%4!#8=-Bf!}K$>f1f!#;Q%7!#=3'CQ11f7Q17f!sa'6!sa/Df4!#<,&!#;u+!#<[%4!#=C$6O2S3E!#a`0!#;gQ!~b'>f!#l@$f?O2f@!#;V+Q15!~x%8!#;R,:!#3&,!~|6i2G!#[k$7!s6$G!#34-i2H2H!#9J$HO4i2I2H1!s4$Ii2J2H!#\$$Ji2K1H!s1$KQ1Cg01PLO6Q!#p+%!#du/3Fp,2HCO6Q11Q31Q17f3Q3F!#nW%Qh!#mg$g01SFS3G!wr'1Q11Q2BQ17f0g002?S3H!sz+O2S3I!#o}&1@;S3J!sB$f0O2S3Kf5!wJ%5g01S`S3Lf0!s\%O2i2L1k!y8$LO2Q!t=/!sw'Q3K!#Ag+!sa/!s\%!sZ7!#b:%6<S3M!#rf-f0O3Q2@O3S3N!sO&10g00B8S3O!sO3S3Pf8O3!tS,7!tS%7!tS0!u:%M1j!t\$MO2f!u678!sa%8!sa0!vr'C!#s=$!vm0!sa'!ve&1O2f9!sj%9Q3Lf1!sL&!ur5!uO-Q3Pf<!u7/;!sh%;!u74!u2/!y%-!t_>4O2f<!su%<Q3Lf4!sL%g01U5!taB?!ta/>!sj%>!ta:!yH$UOf5f1Q1HQ1J!#;kOO2S3QQ1GQ1w!~;%S3Rp-0!s%%Q1!s%:!#</2!#`k+!#\/&WO2S3SQ2OO3S3T!sB'PQ2YO3S3U!#\F13TQ2R!#\Z2!#_F$<O2!sK-!#]S43TQ2d!#]=:3UQ!#]\?]!s+$^!s+$nQ!#_Q&!#_F>R!swAU!#_FB3UO!#^t6W!uv$!s$7!#?nG!#^p38O2S3V!#?t-f8Q2hO4f2!s9-!sl2i!#^?-f8!s='lf8!#^VP!#\4L`O2S3W!#<h'X!#=g_3WQ2uQ!#[j'S3Y!#>^`:!su$!#BS${Q2w!#[XL!#A,O:O6S3Z!tZBsQ2D!#IJ,!tQ\t!tT;;O6!#]5hw!vCb!#],J2!yR$[!w^$!yh$s!#],Hs!#],'!#Gq%3[!#Gq%w!#\p~!y[&8Q3[!tv+!wP9<!wPe!#FX-m!#FX,\!s}+3:!#\kR!#F8?D!s+$Ei2N4__x8!s4$N!#FR$i2O4__p!#:K$Oi2P4__p!#]K$P!#9_D32Q!#\9'2Q!#\0$1f;Q17f9!#FG$!#;n%1Af:O2f=!#G2':!sA,>f:f;!#<{-!#G=$:!#G=-]f;!#?X,2!sX&AO!#GM/:O2S3^!tK%:!#GF?!#\MlN!#Gv$!s+$O!s+$P!#\_$G!#\_%7fFQ3F!tw%!#?a&>O2f!s9$]fFQ15fG!#\{/Q3Lf>O1Q14f6f7f8f9fBfCfDfE!#HW%D!#HW,!#T[G!#Gz$!$18$2?Q!#E$15!#E$%Q2GQ11Q!#z$&!#Ar4!sc76!#Ee'_!#AY,O!sJ3S3`f?O3S3a!#Bd16O2S3b!#A{/6!#H]&cO2S3dO2f2Q2GQ3_Q3df0!s1$aQ3cg01>]f6f!y{->Q3`!#W4$3b!z$%3b!yd%!s?$!#wk+5!yc/!s^$!u$17O3S3e!sq&!tx&7O2S3f!s}&f!s}'e!s}4!uz98O3fAO3!#N6&!sE39O3!t<19!sq%7!s7+!|?$!tB%!sa1:O3!tR4g01Vnf;f7!xK$12Q3Lf;O1!sg9;!sg6!#E{G3QQ!#Ed&Q!#E[DUQ3<!#Af3S3g!#ZYH!s6&4Q2l!#ZY%!s?13!#A\+6!#AEn!#:$$:Q39O3S3h!#xl0p!#4K$i!#<B}3i!#tP/S3j!#:7:8O6S3k!#\0h!#cl+l!uKZ30!t7Bw!#>#3>!#>#$!w0%m!#>&K!#[WJ3h!uQ$!t#+8S3n!#<JkF!#<-$!#;u<2Q1>!#f,$!#VH$1Q12f6f5O2f7O2Q!#[]$:!#TK$!#;F$5!#fL,!#[Z5!#Ty$Q3E!#e[$f6O!#fq'S3o!#:|c!#:p%!#[n'M!#[n$L!tD$fLQ3LfDO1!#4_,DO2fL!#p`,MQ15!#3p2DO3f:f?fIfJ!#:i%=!#:iRQ17!#6=5<!#6=&!vY%E!#4~v!#4XDg!#4FCl!#4Af!$%V'!#4,%pQ28!{>,!}f[k!}fG3p!~w+q!}PFl!#5hwh!$':0!#~H/!~1~!~15f5!z-$@!#q;&!#fV%5!}B%!~2%!|M&3f4!~H%f:O2Q!}Vq7fM!{^&N!{^6!}X,EO2fMO2Q3LfE!}W%!#EH+!|]1E!|]$fNf9f@fJfK!}cafF!}R-!t93=!#?cx1!#?f4!$>f'!$>M4c!#[X+Z!#]{69Q1_!|z%r!s?'Y!#[X%!#]`&!s?/S!#[i`2hf7!#[/,!s2/!#AE'gf7!#A@23=f7Q2k!#3fF!#ZhD!#Z;b!#u3&2oO3S3!#U',3;!s:&t!#3P'u!t9f2:!s}&v!#?=39!#|f%w!sH&x!tG+y!tG`3vQ28Q!#D'b3jQ!$49Gy!t-[Z!#7~Gx!#BML\!#BMH!#v~%!#F7+zO8S3{!#W|t!#7SH0Q2H!#WO%7Q1aO3!#4J%3f!#4I&@f!#4'%!s>&6!s>%3B!#7u$S3|!#7r%4f7!#o2&!#W2%9!#Wd%36Q11f?!#n`$!#79$8!#CL,!$5/&!#WJ%Q3]!#WK~!#WK,!#CS2O!#CS$N!#CS$NQ3LfF!#6~$]!#8|'FO2fNQ15!#CY,O!#7c2FO3!#WI'<fAfKfL!#8y%B!#8yV!t+2>O3Q1?fG!v`,!#8iN!xs91!#p'FZ!$NO+YO2O3S3}!s6'XO2S3~!#mW13}Q2Y!s:3!#8_,3~!#8x93S!#8t\3V!#lf-!s20!#8t,8!#8t5!#mP'i!#n3%!#9%~!#9%K39Q2DQ3;!#36&40!t?D!#5jC!#9Qa!#H$%x!#80J!#TvBD!srks!#9pjq!#9p}!#<'E!#nL,!#:BEt!#:B4!#9F4!#9Lo!~R%!s%7!#io%7f3Q1@O2Q3|Q17Q34!#9$%7!#HJ%!#8U$3Df8!#9Q%!s7&7!#`n&2Q1>f8f:!#iu&1Q12f=!#j%'f>!#:1'A!sG,!#jQ$=!$G=&7f>!s{$]f=O!#U}3!#hR%<Q1?f=!#6H-!#9o[!#:%`Nf0Q1]Q3LfGO1!#9c'GO2fO!#9c/!#8[2GO3fP!#9c'!$H3%fBfLfM!#j4ZQ17fH!#KY5?!#KY-!#9iV!$Em1!$EQD!#5BEz!#BTLu!$DL-!{rI!u0'7f1Q1?f0!uv1!s<$!$np%10f2f3O3!xq;f0fQ!vo3HO3f8f9!$DS/!wb;!$8E/!s+$!$7x$I!s+$J!s+$Ki2Q2NS!s2$Qi2R1!}v%Ri2S1!~/%S!$yQ$n20010!s#$12!s/&!sh%f!#gC%i2T2HL!s:$TO4i2U3Hjt!si$Ui2V2H!$5&$V!su?012K!s+$M!sL7122000i2W1e!t4$Wi2X3H!$oa%Xi2Y1!uh%Yi2Z2H!tI%Zi2[2HP!s2$[i2\1!s=%\i2]1!s<%]o").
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
