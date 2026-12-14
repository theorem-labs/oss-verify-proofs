(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItMath.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ItMath () := KReplay.lz_vm "##r}I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit1Z6ItDefs2NZ!t3<6to_nat!uP29Datatypes3nat00K!uo72eq01I!s@;0C!sy;7nat_ind!tB<4bool00!usi6islongK!t;A2!t;i4noff!sqjcurr!sqjused!xp<3pow!z`@2!sD=8positive!sKI3!wLB!{r=3sub!x~jlen_a!|hj4MAXL!u'=add!|-9or!#38=3mul!tmi3Pfx!#3IiGR!sojTMK!#3r?1C4!v6&9micromega;ZifyClasses7rew_iff!v]>ax!sjB5mkrel!#5j<of_natC!x%77iff_sym!sc34Znat5Nat2Z7inj!tp$!tSDapp!sK68ZifyInst@!tV%_!#7I$_eq!#6Q;6length!vxA2!u&>9is_nonneg!v4<8max_spec!}{=list02I!uI5:ZM!uy,!s}$!yW$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!#6??3!u\N1!v|B1I!sFA!vp76VarMap1t!tX8!sD,1!sD@!xF7!sD,!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eK!#>z?uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!y~>5PExpr!sI8!st13Op2!tg8!sp22K!vbA1!#=hF!t]J!sMJ3!vmF!#?&<6option02!yR<8B!sl&!sH6!}G-CZ!sT$Checker_sound!sXA=!sX0!sR6!|7&4find!#9N76eq_ind!#H773and01!s]88!s]%_r!{w=prod!#I83!sF31!#9Q;3fst!sC=snd!#@9ilayC;!spcMath8SigFacts4Root5lay_0!vZ89False_in!#GB=ltb!#>e<ltb_!#Nbj4MINLC:!uwp8!#Fi$_!#Qn85!uu$!#E^4!#>T,8inj_succ!#3TD3!sIE4!#AGA;!#C`%_rev!w;<>pow_po!#@<&!uP84True!#H/=:pow!#@|&!x'h8newtable!{$w9lay_S_new!t{i5cstar!txw=!u}'_!#Sx5!wa/1!{Or<!{O&rang!wJx:!vR$!#F|%!#:AC!#?DF:!#@0A2!wgxlay_same_proj!t0w;!#Yd$_mono!t-w<not_!||~t9Pfx_lowe!#YrjApos!{Ur;Apos_bounds!#5;;;le_gt_case!tNs7TM!xO|:roo!~#&!#9HD5!#=O<div!tmw6GR_!x?u9TM!#:-&!vqwTM_!vt$P!#;Y<7div!uO$!w:59SatDivModCZ_div!tx&!s,&!#IOC!#SI%5!sOK7!sOK!#?X>3Pol!#U57!sG03!v,<Dmul_le!{L$!uf'!#;yw7GR_MAXL!#4ywfind_code!#kk9x00!{/r5AnextK!t=;1!{Exfound_lon!|Lx;no_straddle".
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
      ltac2:(KReplay.run1z (kr_t_ItMath ()) [] "#-Fmp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16p,2wlO1O2O2S17g003HS18f1O1g003hS19g004GS1:Q19f0O2g004aS1;!s5$Q18f2O1O3g005;Q19Q10Q17Q!sE%2Q!sp%O3Q11Q1;g005\S1<g006<S1=!tJ$p,4rootf2O3S1>g007IS1?!sY'Q!uI$7iS1@!sT03O3S1AQ13!sO194S1B!sO5C!s4&O3!sP+:?S1D!sP5Eg00;JS1Fg00;gS1Gg00<ES1Hg00<jS1IO1O1S1J!sw'2S1KO3O2O2pB1000!t-$<Q!u?$=OS1L!tn&2Q1KQ1AO2!s4$!s7%GQ1I!w,$=oS1Mg00>LS1N!tb$f3O2!t1-OO2!sX$OQ1CO2!sk&2Q1CQ!s^$?YS1P!x7&!s\-Q!sO&;!w[$Eg00@dS1RQ1AQ1FQ1J!ss&!x'$AAS1S!sz$!so'Q1R!sr&!sN$S1T!tS$g00A[S1UQ1Rg00B8S1V!vd3!uP'!yB$C!wU0O2S1W!s>$DKS1X!sA$Q1T!tU$!s$+!vh%O2i202HnpB1120i212Hk!s2$1i221!s1%2S1Yi231npB0123!z;/g00ETS1Z!zA+g00F3S1[!sE%Q!s@%!zz$!v@'!sI$ZS1\Q13f!{v$]O3S1^g00G7S1_!{E';Q19!w~$G\S1`!sd%O1!sD$9g00H<!sw'`f1O1Q1`f0!t5+9f1f0!t[$HY!s1$2O3i241y!u8$4i251x!s1$5S1a!ts$3Q1:!tm%O2S1b!u+&!s8$!tw$0O2!sW'cf2O1S1dg00I<S1e!sK$!u&%0Q18Q10f0!sR%Q1`Q1cg00IaS1ff2f2!t4%f2O2O<S1gO<f0O4Q1^Q!vP'g00JNQ10!y5%2S1hg00JnS1iQ!s%QZ!|Q%jO1S1kO1S1lO1S1mO1!s$/S1n!s1,o!wj,`Q1hO1S1p!y{$H!s%-!}P&qO1S1rO1S1sO1S1tO3S1uQ!x'3Q!w~/aQ1hQ1p!w-'pO2Q1oQ1t!s7'tO2O<p,4HlenO4S1vQ1ug00KMS1w!t]&x!|I$3!sc$S1yg00L2S1zQ13f5O2Q1S!}?$5!s6&S1{!uF'\!s9+|f5O3!~9'f5!x^$!sL'|Q13!#3l$!sX&6O2S1}Q10p-0p-!xN%0g00LTS1~g00M4S20g00M`S21g00NLS22!sI%O5S!|8&ZO2S24Q!s?+^S25!s1%PG!s-&h!~#&S26Q!s\&kO2S27O3S28Q!sV$Q!sB,jO2S29O3S2:O3!{L$QFS2;!~O$R2S2<Q20!}B&RRS2=!s5$g00S2S2>!sq$>!tG%SPS2?!we$f2g00SnS2@!z]&S2AO4f1Q!sF&O4g00TLS2B!s5$g00TjS2Cg00UNS2D!s;'V9S2Eg00VXS2FQ2Fg00W8S2Gg00WXS2HQ!sQ&Q2EQ!sG$Q!sB$X<S2I!sB;`S2J!sB:YDS2K!uA%YoS2LQ!}w'2Mg00ZRS2Ng00[9S2O!sA$IO2S2P!uB$[\S2QO7S2RQ!t,9Q!t$$Q!s`&Hg00\<S2S!{h'2TO2S2Ug00\aS2VQ2PO4Q2QO7O7Q!uB9!t6BPg00]HS2WQ2M!sq&g00]oS2X!s]7f4O6S2YO7!sM$^SS2ZQ2FO1Q2C!tKVMQ2VQ2U!tF&Q!srCI!t1YW!vD,S2[Q!uO:5O6S2\!tT/!u1F!wD+8O8O8g00_5!s[,GO2S2]g00_WS2^f0!#7,%<Q1LO2S2_!#?4$g00`If!{c$Q1LO3dg00a!}0$13f1O3S2`O4S2ai264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#9B$:i2;4__p!sB%;i2<4__p!sB%<!#3y-!#50/0O2S2b!#4b$!#;,$!#4}'!{d%f2!#4q$!#<]%f2O3S2c!#@[&!#<b$2d!#60$!sJ'3O3!#>N$!s+2129!s+$:!s+$;!s+$<f0Q15f8Q!#FU,!t]'Q13O3S2ef1f8f2f5f7O7i2=7__arith!v1$=i2>2z2!s2$>i2?2H!s2%?i2@4cstr!s4$@i2A5Hlen0!s5$Ai2B3H!s3&BQ2cg00aTS2f!u7%!s+$!#Bc$<Q!#Fq10O3S2gQ!#Fl/Q!#Fg1!xN$h!#Fg0Q!#Fb1!sJ$i!#Fb1Q!#F]1!sK$jQ!#F,72gQ!#F$02h!#F$5Q1MQ!#Ev&1!#Ev-2k!#Ev$2kQ2i!#Ev,2iQ!#E[02jQ1RQ2h!#EV%!sS%O3Q!#EQ<2iO2S2l!t-%1UQ1RQ!#EG11!#EG-Q1WO2Q!#E/&2l!#E/8!{-$2S2mg00b0S2n!we8!yH&o!wf$S2p!wi;!sN&q!wj@!sK&r!wkA!sL&s!wl+S2t!wo1o!wo$S2u!wr-q!wrA!#9o%v!wv-w!wv&wQ2r!wv/r!wv3s!wv$q!wv'r!wvErO2S2x!wv=!vD&!ww:x!ww1S2y!uu&2pg00bKS2zg00biS2{Q2{!#42$O2S2|!s-&}g00cIS2~Q!s9$Q2~!#4V&3!uu'4Q1KO4S30Q2}!u`+g00ciS3!#G}$0Q31!sf%!}X$3!uh$!#Pw1dFS33!sT'2O3!xF333!sh,!x<+i2C1p!z;$CQ!z3&!t:$!tC1Q3!tD$4!tD3Q!t?,4!t?-S35!tB2!sg$!tC$S36O2Q1bQ2nQ35Q36!#FQ$!xx+!#F`&KO2O4O4g00dc!ws4g00emO6Q2tei2D2_H!u8$DQ2ug00gGS37Q2y!th&!tz&<g00gfS38!#LQ$!#3c%5f2f1O2S39!xC%S3:Q15!sI%S3;!{I&38!sM%!{O%3<!xo&3<Q15f3f!}}+g00hC!sc%f1n20010!s#$12!s-%0i2E1m!tz$E!#P,$S3=!v_'!#9+$E!s+$3S3>f!v2'Q2v!#3X$5!s7,O2Q!#7t$2v!sf$!sA'f0O2i2F1z!t,$Ff!ta$cS3?!{}&g00inp,3HM1O1O6!sz-!sI+O2Q!#QH17!#QH/!#Ie%7O2S3@O3S3A!#L9C!#PA$b!sr&Q1cf7O1S3BQ!#OvDQ1ff7f7!#Oq%7O2O<S3CO<f5O4Q3AQ1vQ1uQ1xQ1yQ!#LK$:O!#LK0!s6$!u2%\!s6&S3Df:!#>I,:!#LH-3D!#LH2;O2S3E!#LH1Q!#JX%Q!#JQ%!#JF$Q2A!#I~-S3FQ!#I|%!#EBX!#Gw%!#La&3GQ2N!#DG,3H!#EUwPQ2WQ3G!t4+IQ2Y!#E:-\O8O8Q2]Q2a!#C_$!#CS$!#CJ$!#CB$!#C:$!#C2$!#C&53;!wA&1f2O2S3Jf3O2f5!#B/Hg00kFS3KQ1!#>/&!#8F+!#>B'!{7,f6p,5HrootO!tw%=!#B+$!#A~$!#Av$!#Am$!#Af$i2G2HL!s2$G!s+%i2H1H!s1$H!#=@%GO4f3f0!sw&!#4,$!zv%!#Ev$2!{;$Y!ud$!#[D%Q1if3O1!#[C'f3Q1Mf!#;d'O2S3L!}0-if4!sS%!#[V/RQ1`!s?%!#:L+]O3S3M!};D!sw&0Q1Rf0!tD/N!|~%S3O!t'&O1!}O$9!}O-i!st$`Q3Og00kcS3Pf4!tY+!#7W$!sa%2S3QO<!#[X'dQ!#ZV&S3RQ3M!}f1w!~m%!#WM$`f7!sf%S!~#&6!~#26!~#,}f6!}u-6!}u/1}!}u,3@!}k+!#J=,!s%%~Q20Q21!#Vi$!#V'&lO2S3T!s:'7Q29O3O3S3UQ2;O2!~Q'O3!~S3!s+%!#Ut&Q!#Uo$3O2S3V!#Uo$!sG04!sG&4O2S3WO4O4!#3'CH!~;PR!#P=:6O6S3X!#S|=!s]97O6!#4VF2SQ!#UJ+3YO2S3ZQ2V!#TR+!#UG$!#T&aW!#T&M!sr>g00lGS3[!s}$UQ!#X^%!{|,\O3Q2VQ3Z!#U>a!vp98O6S3]!#7,DN!#7,-^!tT/!#VUZg00ljS3_!t0&3\O3S3`!t2+a!siA3`!tb0!#VB&!#8\Hi2I4__x3!s4$Ii2J4__x4!s4$J!#8x-i2K4__p!sN%K!}v:!~w$2bf4!~e$f!#EG%f!#Ew$S3b!#=V$2!#T^$2S3c!#6A'f4!xV/df5O3S3eQ11f9!#CV$4!#KF,13Q1M!sX1fO2Q15Q3ff5!#O$+!#UgEI!s+$J!#:j-!s+$Kf0!tw&9!u%$f9!#4~,f1f9O3f1Q1`f;O1!#VE+f9f2f3f6f8O;!#:t4i2L5cstr!#UY$L!#;'4g00mM!#8y$f4Q18Q3LO1S3g!#9a+!#8'%\Q13Q3LO2S3hO3!#9\A!#8c+3QQ3gQ3h!#CiHQ3LQ3L!#9@%3LO2O<O<Q!#9$;!#8q&Q1Mf6!wa/i!#9%0Q!s7%!#D'+!s7$S3jQ3i!#96+Q3i!#D-/j!#D-1Q1Mf7!t4/kO2!sx$zQ13f8!#:D18!t@1f8O2S3lf8!#:N,8!t=0l!#EE2!xt$!#:OImO2S3m!s:'9!s='!#o9%2S3nO3S3oO3!#:_$!sk2!s`,8!s8'nQ24O3S3pO3S3q!s^&S3r!tN4!#k,&3mO3!#;w,!sC2nO3!sw&sO3!tT1!sz5!t]+3TQ3q!sV3!tI,7!uf-!t&$t!sP'!#=7'!s$,!#=A8!s+$3Wf4!#Hz+f2Q!#=D&!s9'!#=,p3X!#IcGrO2S3u!#h2/!#jEZUQ!#j@-!#8$Au!#=AT!#?|P!#:9BNQ!#:4%U!#:4%v!u/IGQ2VQ!sS+!vJZ3v!vJOG!vJU[!#A/_!#@6%!#=F$!uf$u!#?~3!#?2BV!#=N,!#=LM!#=D$!#=</!#<z6f4!#<p&f2!#5B,2!#5B$!#<~&!#7B,1Mf!#_[,S3w!#5i&f2Q3w!#7E-w!#;V-2!#=w%x!sw$2d!#=m+!st0yf6!#:i&f4f5!#kx9!#==Cf0!#7}%;O2S3zf1f;f3Q1`f=O1f2f4f5f8O9!#<n$i2M2z3!s2$Mi2N2H!s2%N!#=--!#<}:O4!#_<+!#fs33LO3S3{!#k[?!vQ$S3|Q!#fp?!sK%}!#aP2!#fp1!sL%~!#k^83{!#k^13|O!#fj@3w!#k_-40O2Q12Q40Q3}!#BG,3}!#fg13~Q1RQ3|!#fg%!sS%O!#fg>3}O2S41O!#fg<3wO!#fg;41O!#k`7!w]=wO3S42!w]BfO3S43!w]B!sK$4!w]C!sL$5!w]942!w]243!w]Cf!w]06!w]&6Q4!#F~-44!w]245Q1RQ43!w]&!sS%!w]@44O2S47!w]?f!w]>7!w]7!w[;f4O3S48!#tn@5O3S49!wY@!sJ%:!wXA!sK%;!wW:8!wW39!wWAf5!wV0<!wV&<Q4:!wV/:!wV3;!wV$9!wV':!wVE:O2S4=!wV=f5!wU>=!wU7O2f0!|391Mf5!sr,O3!|<BiO!|9Ci!#o?4!|63!sk$!$@Q7=!sO6!$@]0!t^2kO3S4>!|XCk!x$0?!x$&?!u24!st$@!x</@!x<2!uA3kO3!xM$>!xM'@!xME@O2S4A!|}?k!xN>A!xN7!#bv/9O1!#m+3RQ1`!s?%!s}+3@O3S4B!#bvE9O1Q!#b[$9!#b[AQ3Pf9!t9+!#bV&9!yq$<!#mu&3BQ!#m8'4B!#PN2<O!x5%3Q1`f<!uw%z!#=x%!#@-%3z!uM&3Ef;!#@Z,;!#Nv/E!#Nv2!}h$0g00n8S4CQ!$Gw-4D!#A'&JO2S4E!tP%!sF+!sC'K!#VL0S4F!ty'!s]$Gg00n`S4Hg00o<S4I!t2,f1O3pB!#si$O2HapB012OS4JQ4GQ4H!sm'!t//!sF$KQ!tx$!#~X3Mf?!#B+,4LO3S4MO2Q!u1'!sW6@!sW/NO3S4O!uP,F!t39A!sZ/P!}h/!z6&!u4%!u`$!se6B!se/QO3S4R!v#,!uy%!uv1!|R%R!t501!#cC%!#r,2@Q10f!t$$S!#On+!#HrD3`!#L+$4T!$6&/!#H8@!|,'!|X%M!#kf-!s0,f0O3!#F+$f0fBO1!#EL&P6__sat!#ED$Pi2Q!s6%4!s6$Qi2R!s6%5!s6$Ri2S!s6%!tU%S!#EtF!tj,3k!t^-7O3!#y|%!u+%8!u+7S4UQ2mg00o`S4!#4604UO3Q1<!$8n$f0O2S4W!#<+&!$'#1!t-$9!t-7O3!$$^$<!s`?;!t^/X!s3/Y!sf'!#Ck9!sf%<!sY/Z!s3/[O3S4\!#:t@!sj%=!v<9]O3S4^!#;;@!sK%_!#36&!#;>9!sL%`!#?u9\!#?u2^O!#:t@4]!#:t/a!#9G$4aQ4_!#:`-_!#?v2`Q1RQ4^!|{'_!#:OD_O2S4bO!#:O<4]!#:O=b!#:O6O2i2T2HN!|>$Tf1!y3?:!ym9S4c!vQ$g010oQ4X!#;J/=!#;J$;!#;J3=!#;J0EO3S4d!#;JE=!#;J'=!#;JE=!t9+!#;J&=O!#;J';O1Q1c!s,%!$&>G;f;!$&>%;!#eP$f9O4Q4d!#<%2@!#<%-@O!#<%+?O!#d20!s6$!v3%\!s6&S4ef?!#<:,?!#<:-4e!#<:2@O2!s?$DQ4FQ4JQ!#:G=C!|\/f!t1$!#:D=D!sT/gO3S4hO!#:DBE!sZ/iO3S4jO2S4k!#:JOF!sk/lO3S4m!#:JFmO2S4n!#:M0!#ou3!#dN3!#fp+!#d@'S4o!#d9=!#d?%Vf3!#d?,!s2-S4p!sA0!#zq23!s65AO4!#zyx\O7S4q!#e<asO2S4r!#z<w!#{R&3YO1S4!t7$tO!#zOd!#?F%4t!#a:'4r!s}33a!#`fW!$0p61!#vb,!}m%f4Q!#_\$S4u!#__+3y!#Sz$v!zv&3wO2S4w!|$/!zz-!#_O4!#u`%S4xf0Q12fF!#`{-5fFO3f5Q1`fHO1fFf6f7f:O8!#A1$!#A#$!#@u$!#@k$!#@aLS4y!#>6-!#=J34YO3S4zQ1R!s@4XO3S4{!#348!sC%|!#;:&!#=f:!t'$}g012MS4~!#310V!sQ4!#=+/Y!#=+,!#al$!#>J7YO3S5!#:3$D!tp551!#3f&!#_<%!#=h'!v&8[O3S52!v&7ZO3S5!#689!sC%4!v&C!t'$5Q!u}B[!u}2[!u}I!t'$6!u}7!tk$7!u0&55!u}'!#D7;4]O3S58!#CpF>!#89,5!#F3,S5:O3S5;!#Cs@!sK%<!uT'!uP:!sL%=!#Cs85!#\j25;O!#Cs@5:!#Cs-5>O2Q12Q5>Q5<!#Cs,5<!#Cs15=Q1RQ5;!ve'<!#CsC5<O2S5!#Xq%!#Cs75:!#Cs<5?!#Cs8S5@!#\o%0!t\$!zg459O3S5A!zg959!vb%!w[>1RQ4L!x8/BO3S5C!ztB5B!zt15B!ztH!t'%D!zt7LO3S5E!w5'C!zt3!u-8N!u-/FO3S5G!u-CF!u-2F!u-I!t'$H!u-7NO3S5I!u-'G!w41!#N364P!#HZ/5J!}/D4Q!u^/KO3S5L!|xB!sK$M!uP'!uL;!sL$N!|x:J!|x3L!|xCK!|x0!${M%5OQ5M!|x/M!|x3N!|x$L!va'M!|xEMO2S5P!|x?!uP$Q!|{<P!|{;R!|{,M!ya35QQ5O!y:=1RQ4f!wo/SO3S5T!yJ7fO3S5U!}i:S!}i'g013Y!s}$g!s}/V!$/m$!yt75VO3S5W!$T;$5XQ!$^j;RQ4i!sz/YO3S5Z!$^z$5[!zJ@l!s^/\O3S5]!zJB!sK$^!zJC!sL$_!$XW$5`O2S5a!zP3Z!uO&b!zS-]!zSC\!zS0cO2S5d!zF$cQ5^O2O2S5e!zY'^!zY$S5f!z\-_!z\$]!z\'^O2S5g!z_C!sL$h!z_?!ue$i!z_2S5j!zb,h!zZ%S5k!ze1Q5[Q2f!xl7!sz$l!#[w'f0!x?$i2U1bpB012US5mf0Q1Lf1O6!y0'L!xd&n!s{'L!s+$<p-0f0Q4HQ3Kn0112U0002!#e]$V1e!sv$Vg015;Q1?f0O6S5oQ3KQ37!yT?1MfH!yV/p!s3/qO!#p0A5q!#p0C!sk%!#4~%!%&L$212Hi2W1X!s1$W!u0$WQ5b!#Y1'5l!#5@$3=Q!$\J-!yX+qO2S5r!$\W15rO2g015WS5s!uP&I!uC/t!s3/u!#YX/K!#YX$I!#YX3K!#YX/!#V,$IO2S5vO3S5w!#YbEK!#Yb'K!#YbEK!tC+!#Yb&KO!#Yb'!|V$c!s,%!#YbGIfI!#Yb%I!#Yb%GO4Q5w!#Yb2N!#Yb-NO!#Yb+MO!#Yb0MO!#Yb0MO2S5xfM!#Yb,M!#Yb-5x!#Yb2NO2S5yQ!#YeI!#<T/zO3S5{!#Yh@R!sW/|O3S5}O!#YhBS!sZ/~O3S60O2S61!#YhOT!sk-62O3S63!#YhE63O2S64!#m71!v+9RQ5~!t3/5O3S66!v,?RQ6!#f|-67O3S68!v-B!|F$U!s]/!#Js-6:O3S6;O!#pIN!sx$V!sk/!#iX,O3S6=!vHG=O2S6>!#pY4!#p\5!$cNE!#[79[Q!$QnhQ4T!$=2G4T!$S<06?O7!#YGHS6@!~Z'1Q14Q15f!#sG$6!%@r&!v[%!wC$!#4r/!wM,B!xy%6Bf2O2S6C!v{0!#Y3%S6Df0!$O/,VfUO3!#X`,!#XT%i2X!#rG$!ty%Xi2Y!s6%!#Y4$Yi2Z!s6%!$9u$Zi2[7!s6$1!$O[$[i2\2z!#sL$\i2]2H!s2%]!s+$!$9z6!u['!$dh'!#8l+uO2S6E!#>%$6E!$eE-O2g0173!$vQ3!vD$J!v:/!#dp-6GO3S6H!#@R-6G!#@R-6I!#9D/L!#9D$JO1O3S6J!#9G/L!#9G-S6K!#5m%JO2S6LO3S6!$dJFL!#9J'L!#9JEL!tF+!#9J&L!v&$<S6N!tv&Q1c!s,%!#9MGJfJ!#9M%J!sm%OO<fHO4Q6!$R_3O!#9P-O!uj%P!#9S%NO2S6Q!#9V/N!#90+yfN!#9L,N!#9L/y!#9L'S6R!v`&OO2S6SQ!#9O75}O2S6T!#6$+60!#5\'!#6|/000S6U!#4|>69O3S6V!#4`2S6W!#4c6VO2S6X!#4c0S6Y!te&68!#7d-6;!tb,>!#6]RW!yk/!#y&-6[O3S6\!#6`F\O2S6]!#ll3!xz'!$sK?3VO4S6^!#6vZ\!$J/D!#ib,!uQ'_!$M\,!#ia@!$t%-!$N-V\Q2WQ!$be+!~n$!$be'6!$beA6`!sd,6_!sd$!#ls+!#j^V!#jU/1f3Q12!%:<$O2Q39!#N73f2f3O2S6bO2S6cQ12Q6bQ1Mf4f3!#L3-!#8J4!#jW-!$a,$!#6k46[O2S6dO!#N4,!|9+df=f>!$tu/!#jR-!#Is$Y!#8^$!#8S$!#8M$!#8GA3!#Pk+6I!#Ug26HQ6IO4S6e!#8M%eQ1QO!#X9&!#P+;6eO2S6fO!#P+,6!#M+,!#WQ06f!vU%!wE%!sX$!%2J,!}E$K!}8/!#V%-6h!#9-/i!%'d$5f0!#^cA6hO3S6jQ6iO4S6k!uH+5!u;,!#><$l!#;5-S6m!sI$!u/'lO2S6n!%2u9!u/$!#bU-6o!s3/pO3S6q!v22S6r!yW,i2^1c!yD$^!tn+!wm%iQ6!%:@%6k!wVIkO2S6s!wV0j!wV<s!wV>6p!w70t!w7<6qQ6tO!$Jl'!vX%!vKAM!v>/u!s3/vO3S6w!u#2!|y0!vC$!t}'!$CQ3!w4%xO!#Y?56!u>$y!vk$t!#:<3!s^$z!w#+2Q6z!$C;@6pO3!v}$x!#8U&!sd$!#YB?6zO2S6{!x@&r!wO,{O!#`R/f!wV7v!wV0|!wM4wQ6|O4S6}!t,&}!yGH!|LA!wu%!#hi-6!#Ma-70O3S7!#]:/70!#hS02S72!zL/71!zL;72O!~|CO!tJ/!$[O-74!v;/75!~|K74O3S76Q75O4S77!{&O!#ip,S7!$;Z,S79O3S7:!~O37;!{,:!wa<77O2S7<!v\06!v\<<!v\>79!v=0=!v=<7:Q7=!~&N5z!uo/>O3S7?!uo4@!uo3!}t<!vY%!%h:6Q7=O2S7BQ12Q7=!}t3!s^%!%h/-7C!}tA79!}t%7!#ss&!sd%!}t@7CO2S7D!wV%7;!wA,DO!}t4!|~K7?!wn0>!|K4!#NL%7@!t=,E!xX>6!$V]/7F!#;mK5O3Q7FO4S7G!xlI67O3S7!#>&2S7I!x\42zQ10Q7G!u#97!u#0J!u#%!vb$Q!sp%012Ff5Q66f@O6!xM'FQ6!$]a%66!#5>&!t6%!w#3HQ7JO4!tJ$!w[;f0O2S7KO!#iY<6!#{4=7K!wV%!tx&2Q68fAO6!#8U>8O2S7L!xH&I!sp,L!xH'!#j'06!zk$<Q!$G^'!sF3<!$GE2!$Z=4!$G5-7M!sV';Q1<f1!#jT$7N!|<-!#id1Mf!#M1-7OO3S7P!#iW@!sK%Q!xJ'!#iZ9!sL%R!%PE+7S!#Nx%!tj%!%Gs%7T!#3:;1Mf[!tj/UO3S7VO2S7W!#3L4!|z/U!z70X!wT&X!u>4!sw$YO!#3b,Y!#3bA!sX$ZQ1RQ7V!#3e&!sg$S7[O3S7\!#3k>YO2S7]!zJ>!t,%^!zM<]O!#4:,S7_!}D'!v`,7[O2Q7\O2i2_3IHl!}^$_i2`3IHs!s3$`i2a3HLp!s3$af!#~?96ZO3S7`!#n0$5n!yU?Y!wi/aO3S7b!yUB!sK$c!yUC!sL$d!yU-e!yU/Q1L!yV&f!ut-PO2!y0AO!y00g!y0&gQ7Q!xt/Q!xt27R!x`$P!x`'!sS$!#9G@QO2S7!#vY>7O!#3~=!#vS&7i!x\,j!uu%f0Q2_O1Q7jQ11Q7WQ7_!|O-R!wg6\!wg/kO3S7l!#i^8!sC%m!t=%nO2!w_:kO3Q7nO3S7oO2S7p!%4l%!}u7]!tI/qO3S7r!whB1Mf!{f-S7s!ww0t!ww&!#I[37sO3S7u!x3/u!~%B!sX$v!vQ67sO!#[F&!sx%!xXAuO2S7wO2S7x!x[=s!x[>w!w7%y!xY'!v>C_!v>/z!v>0!#KF%7{!v>4zO3S7|!v>/|!$#+$7}!vA=!s[$~!vA7zO3S80!vD'!$Ae%S8!#Fr?|O2S82O2S83!vG=z!vG=8!{o%84O2S85O2S86O2S87!{eB`!vM-88O!#rB988!#3m%89!{_;!sc$89O3O2S8:!#O/+!wk8a!tD/;!wk/8!#Im%8<!tR4;O3S8=!wk-!#c^2Mfb!s~/>O3S8?!{NA!sK%@!v:68>!v'+8?!{ND8?O2S8!$nT>!sv%!x&:!$nT,!uR<c!uR/BO3S8!#IaA!sK%D!uR7!s@$!$<V&8!#IxD8CO2S8F!uU?B!uU>F!uS3!zK:d!uY/G!zK<G!y{%HO2S8I!zN<GO3S8JQ8IO3!#Ka$!vs7e!t@/KO3S8L!vsA1Mf!$8--8MO3!w#7M!u3<MO3S8N!w8ENO2S8O!w8?M!w8>O!w80!u?:!#bE-8PO3S8Q!uB7!s@$R!uE:!sC$SO2S8T!uHC!sL$U!uH?P!uH>U!yXHh!uI/V!wK<VO3S8WO2O2S8X!yX<VO3Q8X!yU'!vc:!$<1-8Y!x|9Y!tW<YO3S8ZO2S8[!v]B!zz5!#ce,S8\O3S8]O2S8^!w$?!sM$_!w'<^O2S8`!w-$!$-5:!$p0,S8aO3S8bO2Q4G!tB$!$/Y<!$>p-8cO3S8d!wE%!#F6'!#{U,nO1Q18fl!$5s3!s?$!u2,\Q13fl!#<K$f!#{LEn!#{L'n!#{LEn!t@+!#{L&nO!$5p'!wc$c!s,%!#{IGlfl!#{I%l!$5p%jO4Q8f!#{F2qO1!vi'`fq!u^%zQ13fpO!$5p0pO!$5p0pO2S8gfp!#{J,p!#{J-8g!$5p2qO!$hTK!$:h,O!$hQAu!sQ2!$5a@v!y-/hO!${iR!#jP,S8iO3S8j!#zWE8j!t50!$5X>8h!upKRQ8i!uqNRQ1Mfx!u5/k!sd1!#}gRy!sr/!|}0mO3S8n!v6Gn!v63!%\L'!%\R6!s%8!$ks1:Q24!%S,&8o!%TU9nO2!%RB,4!%R9'S8p!sX&!s/,o!%Q|2!$leC!$k{&7!%%'%;O2O4f4!sD'!s:$9O2S8qf;!$lr+O4!%hx'5O2S8r!$m,-!s`-8O2S8s!s`/!$mD36!sW0:O2S8t!t91!$m`G!$ky\!%f;$JO2S8u!$kqHg018RS8v!sB7O5!%MkI!tK$!$&R+8O8!$m7C!uZZNQ!uOK!u%G!%PKR!tO$!u^Q!$pvM!%mM%!&L^'8wO1S8x!~9%y!$,%&8z!$q3e8y!$q3'!%|I+HQ2TO1S8{O1O2!t=+|!uYa!t+%qO2S8}Q2V!%2{&GQ6_O3S8~!t6'90!t6D!$0lb!$2B'qO1S91O2S92Q2UO3S93!$B1G93!yK0!$2zEI!uK[!%p<8=O6S94!w8H!x>$!yX$95!yX$96!u3$Z!u3L!t4AUQ2NQ96!}BK!#4&:96!s?5!#4;5g019ZO5S97Q97O6!$6pC!v]9>O6!sXR?!sXT@!sX=90!s[;AO6!$}M$!$Hq$!~=_\!xT0!$:9_!$;a$!}Y-8Q90!%^r+!s$1!%_$Ri2b4__x5!s4$bi2c4__x6!s4$ci2d4__x7!s4$di2e4__x!sp%ei2f4__x!sx%fi2g5__x1!#@x$gi2h!s5$!&,R$h!s+$!$~R&B012Ki2i4__p!%vj$ii2j4__p!tR%j!#A8S!#B5,f4O2S99!#CN0!#Dn%f8O2S9:Q1{!sE0!sB%;!#IR+R!%<L-f=!#M#&f7Q1Rf5f6O2S9;O3!#_U3f<f9O2S9!#_6%9<f;!#Iq$2f6f7O2Q11fBQ12f?f!$uZ%5f<f@O2Q7fQ11fFQ11fGQ11fH!#VB'f=Q1Rf;!sW$3fI!#Vb&!u1-!tM%!%58$1!%J3%Rf<f=O2S9=!uL'f>Q9=O3!$>F3!s+Y!%b~<b!s+$!$8p$d!s+$e!s+$f!s+$g!s+$h!s+$!%yg/!s+$i!s+$j!$$b?!#T|2lO3S9>O2S9!$xP>8l!#X5<9!$xP%!wy$>!#\y+!#dw78lO2S9@!s~&O2S9!#b_%9AQ9>!sm'!#n94!tv%B!sE%!$B?48mO2S9CO2f7Q1`f{O1Q9CQ9@!t_$!u|'!uy+D!uR6FQ1J!tP$S9DQ9BQ1Kf3f4f9f<f?fGfKf_f`fO!&A^%K!$C4,!$C-;i2k!$Tl%!%IN$ki2l2z!%I&$li2m2H!s2%m!$CK:!s+$!&FF%i2n2X!~K%n!&D}$!&D{'1012!s/$!#M<%Hi2o2X!&&I$o!sR+1!sR;p2X!$%E$p!sREq2X!#4?$q!sR=i2r1!#6<$r!sQ$_!s+$`!s+$a!|Z$<Q7`!$y2%!#xG$?!$$c$9EQ!#xa2?!#xa$9FQ!#v+'1!&\k&?O2S9GO1Q7S!#ah+7V!#zI17Y!z&'!#Z5&7Z!#yy%Q!#u@$!s;%r!s^3u!s^4v!s^'!sK,|!sK4!%k&$Q!#me$!#Wk$=!sK38@!sK%!$/'$1!&Yt'!#aZ%f0Q8HO2S9H!#6Q'8JQ9H!#4+$012F!s`%!{6+!sd0!#Ry'f0O2O2S9I!sl0I!sl3!s\$!sh5KO2S9J!#5T'0Q9J!s`-!#^8-e!#^8$c!#^83e!#^85cO2S9KO3S9L!#^;Ee!#^;'e!#^;Ee!tC+!#^;&eO!#^;'c!#^;$c!#^;Kcfc!#^;%c!#^;%aO4Q9L!#^;2h!#^;-hO!#^;+gO!#^;0gO!#^;0gO2S9Mfg!#^;,g!#^;-9M!#^;2hO!#^;9!#cV$!#[+&8dO!#]YBm!#Yb,9NO3S9O!#]\Qn!sh/PO3S9Q!#ZLE9Q!#]\K9!$E`-9R!#]_B9!$C&-9S!#]bH!$Nz-9T!#]b`!$xa-9!$m1,O3S9V!v9GV!v941!$\<4!%]P-!#G/[!&#a%MQ2!x#$W!#PAG!&#V$!sS+!%^>G1!$=t%RQ!&k?%9X!#3X-X!#B-%129f0Q1K!%^?&!s+$!$XTeQ8Df0O6Q8Cf1O6Q8Ef5O!#Hg$o!#;81!#<89!#;21!sL6!#;,8!%#_%1020101f0fQfP!$m#%!vO%U!#6n0!#@z069O3Q6XO2S9YO!#rG9!sJ$9Y!#3B+!sq:<!#q}:6<O3S9Z!#8q$[!t5<<O3Q9[O3S9\!t6-!t32!sF$!%-O:6d!#;E&2S9!#rG%9^Q6\O!#uq+6\!$T-A[O3!~C$]Q6]!#s{A6\O2S9_O!#FK<!st%!#FK9_!#J@&!s$%!$4y+!$/Y4MO3S9`!v}9!sC%a!v}%b!v}+7dQ1RQ7b!s[&7c!t4$3S9cQ2n!v|91RQ7!$Rj-9dO3S9e!w4:!#G7&9d!$,x-9!$`C%9f!tv3!st%g!tv%h!sv&9g!$2h$9i!wX<9d!wX&e!#4m&g!uA'j!wc>9gO2S9k!wc>!t#%!wc:!%2p%S9lO2S9mO2S9nO!&b{-if\!#?t$Z!#?t3\!#?t5Z!u$%o!#?qE\!#?q'\!#?qE\!t@+!#?q&\!#?q+Z!#?q$Z!#?qKZfZ!#?q%Z!#?q%XO4S9pQ9o!#?t2_!#?t-_!yG%q!#?w%^O2S9r!#?z/^O!#?z0!sI$sf^!#?z,^!#?z/s!$s[+9t!s[&_O2S9uQ!#@$8?O2S9v!#@',CO!#=/&8H!#<R0S9w!#<U/8L!$sG39x!#ra6L!#<$2S9y!#ut<G!|[/zO3O2S9{!#uz?!$hw-9|!#?AE8!$c{-9}!#?54S9~!#?8A8!#@^-:0O3S:1!v,4:2!v,6:!sX$3!v02:4!#[SH!&HN33s!%bW3!#tmD@Q!&ka$S:5f:Q8t!#sh,8sf:!%bd,:6!#td$!s^-6O2S:7f5!#u//!t;'3Wf:!#tZ1!s6'8q!t$18!#tSH!#nED!#mPb!#BS-U!#iM%95O2S:9O3S::!#hIJ!#mMV_!t;$6Q8}O3Q2W!%b@-!#f@8<O6S:;!t\\!#lCB!#l'$!uz%8wO2S:<!#l6h8}!#l6P!vT@GQ2VQ!w_53I!#gQ`!s+$!%Ej$c!s+$d!s+$!%E+$f!s+$g!s+$!%f=:!s%79:!#;-'!%|>-f:O3S:=!&H@%R!#dp$S:!&4h&2Q1Mf:f5O2f9O2f=!s=$f?Q12f;f!$j;%5f7!&/%$;!#f<':f;!#B^$2f7f8!#d<Q!#c|`!'5T,!#a96:0O2S:!#cK%:1!#@P$:@!#aG$iO1Q:?Q:1Q8TQ8R!#aJ5!#BS0!#6o$AQ1Kf9f<f>fCfMfNfXOC!xO$!#Khl2nQ9hQ9nQ!#=d;9qQ9rQ9tQ!#<Q49vQ9wQ9xQ9yQ9{Q9~Q:2Q:4!%,e?!%,U\!|??!%'D$!$#6'S:BQ!'?&0!#yL9!%,HC6aQ:B!%+0g!{Y&0f1!'=9$S:Cf3!%+:'!%'y&!&fh$!zvF;f0Q:@Q:!yX+:?fCfN!%'Or!y7$iQ9m!y7~!y7k!%3fG!#:/$!$%l%!yE+D!yB-:D!%1djQ1M!'#4%:EO2S:!$O3$f1Q6bO2S:G!xOD!yI$Q:?!#M`'Q:!'#5,!#LO+:1fCO5!xhvjQ9l!xhoQ!#954!s%&!&e#<!&e~4!sM,8!$;:+3p!sM,!$:M,!$:IK8Q8sO4f8Q:7!#D@$!&$$4!#Cl$rf8!$9o=!$;&&:5!sM/!#D8~!#D8M92!$2W,Z!#A<&{O2S:HO3S:I!#@Kf!&`g%[!t?&!|v-!#AJf!tq5!tZE!$&W+:J!#AstQ!{:<2Q!'+R0R!&qk/:Kf8!#Uz&f6!$$%$7!#@k$!s9$3!sW$f5!s9-5!s9%9!s90:>O3!#A1pf0!#@D+8TQ8QQ8RQ:3Q:A!#Y}2:0O3f9f<f=fSfXO=!#41pf5!|H'i2s3Hus!w7$si2t3Hn!#dq$t!#dK<i2u5Hprev!ss$ui2v2C!%bu$vi2w2C!#fk$wi2x2C!#zL$!'g:$v!sy'1!#y~9!s+$w!sL?!%d%$y2L!u{%yi2z3HL'!s3$z!sE%!s2'012DO!%Re$Gi2{2E!tY%{i2|2E!#uE$|!#|_D}2E!#{_$}!#|3>!#}e'T!yS$<Q4cQ1?O3g01::Q4XQ!&-@24zQ4{!s70}Q4|!#]o'50Q51!#s$&!sI'52Q5!#zh/55Q5!%qs+56Q57O3O2Q!%|O05A!sZ0CQ4M!sZ,DQ5EO!#{@/5GQ4O!sG,HQ5IO3Q!%sM1R!sG,TQ5U!#{8+!#H;04gO!#{I&!%q:$2eQ!%ok,!%o],!'GX$1Q!%nx$!%nm3f1Q!%na%!%mR2!#{914h!t>0!si%!td3lO3S:!%yf$S:M!sN+f!'t''3Q5`!t1,!tv/Q:LO2S:!%&C$1Q!%q/&f1!wq+2f1!#ii1!%q#$:!%x]%!sQ%O!#i_46!'U|%5jQ6nO!#hx,!u_8!#351!w04!uN-Q4m!uO,!u`&!%{h2!uY%!uN4Q4m!uO,Q4m!uP1f1!uO&4n!#l%A4mO2S:!%|-&!%rq+:O!u_/!ua5!%x<&5W!$+w$:P!xD=iO3S:Q!$'s14j!uq2!vW4!s]$R!v-4X!xa-!uj'!#kY:5!&7N-S:S!#Q`%SQ4j!v\/j!y-2:R!v]$QQ4k!v]CjO2S:!'z_$!#j{85YO3S:U!#j~::!'zA7Q:Pf?!&5R3!v/$V!%3p>!|O%W!%3s?5pO3S:X!sJ$!%3Z=6FO3S:Y!%+t@!sK%Z!x8B!sL%[!x83!%3;=6gO3S:\O2S:]!xO@6g!xO0!#uB%:^!tw4!sw$!&S9-:_!#uVA!}n$RQ:\!#fb&!&SJD:_O2S:`!x|>!s|%!xy:`!xw/S:!&#z1f!&k|$pB112_!s+$`!s+$W!%2]:1Mf!#k>-:bO3S:c!%2lC5!x6$!%{b?t!%{bD!s@$!%2T&:d!xa'!%2F,:Y!}sB6!&5F-S:!%XG%:eQ:Z!x6/Z!}s3[!w}$Y!w}'Z!w}EZO2S:f!w}?F!w}>f!w}/O2S:g!ud&!&%p76GO3Q5mf5Q1Lg01;\Q6FQ6GQ1[Q6JQ!%jDK6KQ!%i[+6LQ!%hy&S:h!%h|96PQ6QQ6RQ!%gs46TQ6UQ6WQ6Y!#d,2!&Qf:!&Q$2!s+%A!&Qp:!&Qc74pO4O4S:i!&QTY!&Q5b2SQ91!|&%j!&Q:3S:k!#Oy`!$_E,1H!t7+l!#NU'm!#P%`[!{R$l!$_0':j!t$+n!#`pB!'J>F!%x9,!$S|&Q2]Q!'yC%2_Q2`O4S:opB!&R=`!&Q|$4vQ11Q4wQ!'30%R!s+$!}#'O2!#il9!&R%=f0Q12fUQ!&Q~/U!&Q~&WO1fU!&Q~5!#O$:!#\#B!}+e!v,&!%~1lY!%~106?O8S:pQ2]Q!w{H!#`n-1f2Q6AO2Q6C!wA:;S:q!#`K%3fUO2!%|G,UfT!#OS%!w%`f2O5O6Q5nQ!&7c'5nf!&64,~2H!s{%~!u6$!$8'-!#Ad&:!#Ob$Q9EQ!#:1'9FQ!#7W'9G!sa5!$8f3Af@!$8f%W!s+$UO!#Q=$~Q5Xg01=<Q4i!$/E/GO1Q18fE!$/E3!s?$!$/E1EO2O3S:r!#8UEG!$/E'G!$/EEG!t@+!$/E&G!$/E+EO1Q1c!s,%!$/EGEfE!$/E%E!$/E%CO4S:sQ:r!{l3JO!#=w$3Q1`fJ!#5\$t!$/E%IO2S:u!$/E/!$Li+5vfI!$/;,I!$/;-5v!$/;+:vQ6LQ!%#HF6uO3O2S:w!$,Q;6~O3S:xO!$,D?73O3S:yO2S:z!#4G0S:{!$,:>78O3S:|!$,&4}!$,&6|O2S:~O!$,&0;0!#=8=!#<8D!#:sD!#:6D!#9V,!&cp`Q!&bL&P!#7L0P!#7L&RO1fP!#7Ln!z^;:tQ:uQ!y_8:wQ:{Q:}Q;0!#7LG!#6a$!'paHQ!#63,P!#63/PfO!#63g:f0O5!#GB&<Q:V!&S/%!#GP$U!#Ff24iO3!#\c-<Q:W!sX/5i!sX4lO!#JI&!#O/6:bO3S;!#\1%!#I`;1RQ:!%G:-;2!#Ip-;!t_$2Q;!}d4!t+%!'@w-;4!#O<@:b!#O<$;!&eQ&;!'A0D;4O2S;5O!#J=<;2!#J=<;5!#J=0!#`<%<Q:X!vx/!#V42uO!&7335tO3O3fCf1O1Q:gQ11Q:]Q:a!wC<6oO3S;6!wC+!%v[;!sN$7!ve/7!#R{Ao!ve&6!ve'7!veE7O2S;8!ve%!%v[,;8!v?5!uD8u!zX+!#P@;~!yN0!'e_$Q;9Q:x!uS-:x!uSB~O!%AU6!s=%!#7A$x!udD:xO2S;:!yK>!sv%!yK::!v0/!uj@7!+Z//;;!uj&;Q:y!uj/y!ujA73!uj8!s=$:z!ubCyO2S;<!ub>!t,%!ub:<!u`2!xk778O3S;=!v&+!%sp':!%X]-:|!u\B8!zu&=Q:~!uKC|O2S;!&kI%!%sT,;>O!zm4!wb;5!%Zw/;!$5?%;?Q5{!u+-5}!u+A5|!wb8!s=%!zN$5!'S\D5}O2S;@!wj>!sv%!wj:@!wj460!u+B!|T9!s=$61!t|B60O2S;!%WN>5!|L?A!yfD62O3S;!&GS&!x-07J!xb&!&Q<$!ug,3!#3=A2!ys&BQ64!uVC3O2S;C!t7&!%sh+;C!ys52Q6V!tH+9!%nZ>9ZO2S;D!vT>!$\J$!vT:D!vT0!uY8Z!xB8!s=%!$]H7ZO3S;!%{W$!#8j?EO2S;!%ZW>!t2%!u0:F!x\39`!xH7!#?X07!$OW-;!&K}/;H!tX%;HQ!$[V$!so&9a!#3fAMO3Q9b!ua@9aO2S;I!ua>;G!ua>I!y749cQ7i!%}[&^!td$!u}'7l!u}F!%IF-!uz/!{m&;JQ7!#sq-7!#sq+7o!u^>7mO2S;!%}K+3N!u@$S;L!uC,K!uC1pB012FfF!#AW%!&lw47!&Yu-;MO3!&d;?1RQ7!&=-,O2S;N!&dH1;NO2Q1SQ7xQ7y!tw$!v:1z!v::O!%j#$;Pf3Q83Q!&e,$8!&3+-;Q!#UZ/bO1Q18f`!#UZ3!s?$!xZ,\Q13f`O2O3S;R!#UZEb!#UZ'b!#UZEb!t@+!#UZ&bO!#UZ'`O1Q1c!s,%!#UZG`f`!#UZ%`!#UZ%^O4Q;R!#Mw2eO!z=%3Q!$x,&!#UT%dO!$vl0!s6$!v:%\!s6&S;Sfd!#U[,d!#U[-;S!$vl2eO2S;TQ!$]m8W!$vo/ZO!#U:08]O2S;U!#T~0!$]r0b!%QRFbO2S;V!#Td0Q6@Q!&[u1kfj!&[u/!%,c6302z6pB2130i312H!s2%1!#OS:S;W!}\+!$N&4;QO2S;!&%}%;X!}j,!v]%!zj-c!zj%a!zj4c!zj6a!zj%Y!zjFc!zj+c!zjFc!t@+!zj'c!zj,a!zj%a!zjLafa!zj&a!zj&_O4Q;Y!zj3f!zj/f!zj-e!zj2e!zD,Tfe!z`-e!z`0T!z`3fO2S;Z!z`:Z!z`0]!z`+!yf0!zU4d!zU:!%c:&!zB%!$W;9!$ar1TQ!+&e5!$D>>!%V:18rf6!#rT-S;[!$DF=!$D/37!sd/S;\!#sK2!#j&C!#qHD!$\\'S;]!#q8e96!%QB12SQ!%Kz%;^!t8+_!t8D!#q_9!+>[EWQ!$_uM!+P9E!t>?:<!%G{/!v^a\!u20!sr+:B!$`=o;!{_999!#51'!'oA-f6O3S;`Q11f8Q12f2!+=t$Q15!&[\$Q12f7Q9!#Sl%!s]&!+8<$2Q1M!$`@$!$_KM!$E:H!&\S;1RQ8c!#@q0aO2!#dk$nO1!#Bw,8!$}i&Q;af7f:f;f>f<!%@j%=!#:#@!#9y$!#9s@!s+$Hi322X5pB0132f0O1Q84g01>]Q;QQ!#:<,1!#bW3;QO3S;bQ1WO2g01@;S;c!#:V-!%55%;d!#GY%;b!#GH1!#Ex,!t+51RQ8!'as-;eO3S;f!#H%$!t7+eO2S;g!t7&g!t7'f!t74!#DV48>!#DV7Q8?!#]e'!tb8!'ip-;hO3!t_2h!z9&!s8+9zO!$|q:!&0A4!+aS'!sQ3|O!$?7$!s~-}O2S;iQ;L!#HS'!s]48KO3S;jfKO6!sa0|!ta+;!&\w2!x9$AFQ9}!#?F/h!#?F$f!#?F3h!#?F/;ZO3S;k!#??Eh!#??'h!#??Eh!t9+!#??&h!#??+f!#??$f!#??Kfff!#??%f!#??%dO4Q;k!#??2k!#??-k!#??,jO!#??0!s6$!#G',jO2S;lfj!#?I,j!#?I/!+Dh3!+Eo%!#?F49Q!%<>=9T!t0%!#uM<9UO!%uNR!#N=-3S;!'^jF;m!t20!#Gd8qfp!#GdB!#4cF!vp'!#QH'!%0\-!{z$!%A%,O2Q;i!~\&RQ;i!vC'M!#6d,;!$IU%!#RA+n!#4I0!t6,:?!t%1!|^&:0O2S;o!t6,o!t67:?!t62!s7%!#4H5V!#4H9W!#4H'!uq51RQ8!&IG-;pO2!t{8;p!tD+R!s;+1RQ8!&ED-;qO2!u:7!#K_'qO2S;r!vW3!s7$g01Ba!ti3a!uI8S;s!%G:$!#W9$!s4+5Q8bQ;s!t'%!#WT$MQ;a!s^-t!%Gd'8dQ;t!ve49R!t50uQ9OO2S;vf0Q;vf0i331YpB0133f0O!}}$9OQ;uO2Q37!sq3SO2S;w!wN,9Q!u[$CF!#[h-QO2S;x!tv$!%~w-;yg01D]!#Zl0!sq,!+i},GQ4s!sY%zO!#OB0q!#6z$o!#6z3qO!#OB4o!}l%{!#7%Eq!#7%'q!#7%Eq!t@+!#7%&q!#7%+o!#7%$o!#7%Kofo!#7%%o!#7%%mO4S;|Q;{!#7+2t!#7+-t!vA%}!#7/%sO2S;~!#72/sO!#720sO2S<0fs!#72,s!#72-<0!$,l+<!+Y+%ftO2S<!%O':jO2S<3!#7;;8k!#7;,9D!$,C1<4!#6}A!&f<-<5O3S<6!$,R3<7!#7'5<6O!#7'1S<8!#PPJ!$nD+!$mu6!$D=?2Q;[!#P433W!#O|-!&$E5;\!&$%I!$BNM!%zX%<9!#O&&<:!#P<e<9!#P<'!%{Z+<;!#P+Y!#MuE!+-8+3]!$mceN!''4+2P!$nbL!u5\!%4y%2!%Ql$<!#P:+!sa?<<Q!+zW-!tn/I!y-[!+T$+GO3S<=!tWI=Q!'-^/\!'-^1!#R@~0Q99Q;`!#8{0f2!#QS$Q15f4Q1Mf5f!#u8-!sL&Q1Mf7f4O2S<!#{E%<>!#Re&!#6=&!#R`&9;Q3kO2!#RNE!#RHL;z!#Qw$|!#>c,<5O2S<?!#>F-<!#Te,S<@O2S<AQ<6!#5U%!#RB%<fXO<!#DWd!s+$HO3!#Ag-;xO!s3-!$&K$!#9k;;}Q;~Q<1Q!#8X4<3Q<4Q<7Q!#6`;!#6l=mQ3U!#`>N3V!%Aq':5!#`90!%BM0!%B$$!%BV+!#7M1:6!sC-8r!s1,t!%Bn-!#7=H!#6XD!#5xE!#]L?HQ2WQ!#_u'!sr`;^!#a{/!sr`96Q2Ng01F<S<BQ!$TC+!#8s&!%#Q$xO2O3S<C!t@g<CQ2WQ:H!#7_~!#7_,3u!#6-%D!#6-HD!#cT::;!#aJ-!%Bc~!%BZG!%BA$7!+wP&:!s/%5f:Q1UQ:Kf8!#M,'UQ1R!+AH-f9O2!,9B$!#6p28f6O2S<!&~N%<E!%Bo$fA!#6WC!#6cT!%BL;f0Q3K!#6{,!#P%+<A!#Og7<@!#5Z,!#L0+!#Dm$Q1W!#\32<5O3Q<?!#7M3@fDfJfXOB!#7Qk2p!#NP'!,Ay,!$}n$11000i341o!sq$!%|Q$Di352AB!s]$5!$~|10!%$73362P!tK$36!sX$!%h1$D!s^Cp!#dH'!tc01!tc'Q!#To37s!#To87uO2!%av+8!+c$&!yl0;OO2S<FQ;PO2S<GQ87O!#Ot0a!#Ot$_!#Ot3a!#Ot/9uO3S<H!#OmEa!#Om'a!#OmEa!t9+!#Om&a!#Om+_!#Om$_!#OmK_f_!#Om%_!#Om%]O4S<IQ<H!#=$2d!#Om-d!#?#$J!#Om%cO2S<K!#Om/cO!%^J'Kfc!#Oc,c!#Oc-9K!#Oc,LQ;!'S998SO2S<M!#x6,WO!%^\'[!#OH2N!#x90]!#N}4!#_&0!$$O/!sF$P!vT&!$aOT!&CF,3I!#6rH!wh'2!%HB$Q3J!#4I4f!$s838\O3S<QQ1KfL!#`efQ2nQ!{U$!s/$FQ;PQ!xu<<JQ<KQ!wv8<MQ<NQ<OQ!vb_!#vn+6a!vbP3;!~%/:E!xF0!vi+!va';rf<!vYh!vGi1!%K&V:B!#xR/!#=zL!tC,:CQ12Q:Ef3!vM7!#;[$f0Q8]!vV-;!$Xw/!#gpZ4Q2nQ7}Q86!va~!vaED!va,D!vaZFQ!%M<<!$;k,!#yP+]fD!vagQ2nQ81Q85!v_m!s%&!#MJ&3s!$-WT5!#M'+!%hk0!$-TD5!#M5+!sa1!$-QO!$,|D!$,4D:J!y,,J!#Gh^!vy33cQ3e!#;F$!%bP$!,A,$!%9C&3Q1Rf4!%Gu$!#F-Rf0!#E_$lO1Q;UQ<Q!$GS28\O3f7f:f@!$fZ/!#5O~!#5OG!}u<!#T6/Wf2!%RT$1!y<,!$4YP!%$b898!#MzA!#Pw,8}!#Pw$:<!%m>$!,8x,S<R!yI+<R!#N/`!v961S!%ZK%R!%ZK$!#MD'3yf4O!$0C'S!%Ak%R!'e@$!sL,df5O2f!#hs2!#LjAf0Q8`Q1WQ8_!#8P,!#4w'f?O7!y^e!#XC&i374Hf!,z0$3!s~%!%KL/!$/#3MO3fA!&3q$3!$&c$n!&3qG!&H}C!s+$p!sLHq!%L8Ari382HP!tr$!xi%a!&5?GGO4!$Z}3VO3f0O6!%8&3VO3!+6q$@!s>5!&71&{!s+$|!v>H}!tpB!%N\%!$}=2!&9N%T!s+$Uf8!,`41!$}y%!%QG<i392I!xZ$3!|,%!tb%!,`f%!v`$!s>%3f1f3f2f0!z<&!td%3!sT/o").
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
      ltac2:(KReplay.run1z (kr_t_ItMath ()) [] "#%+9p%1p%2p%3p'2g0000S10Q10g000NS11g000iS12g01F_g00DKS13p,2wlp,4rootO2S14g00CB!s<35O2S16f1O2g001cS17f1g00;JS18g00;gS19g00<ES1:g00<jS1;O1O1S1<!sl-=O2O2Q11Q12g00A[S1>f2Q15O2f1O2Q17f1Q1>g00@dS1?f2Q19Q!sn$2S1@!sN$O2O2g01G<Q17g001ES1A!s?$g00bKQ10Q18Q1<g00?YS1!u=%!sf%C!sC$1Q12Q1Af4O2S1DQ17f4f0O2O2i201zpB0120S1Eg00aT!sW$>Q1=!t/$S1FQ1Eg01HW!uH'!ss&Q1!st$Gg01J0S1Hg004aS1I!sf$4!si$6!u3%3S1Jg01KO!s>$5g00F3Q1Ig003hS1Kg00JNQ10!u+%2S1Lg00JnS1MQ!s%Og00ETS1N!wF%OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1X!sZ%YO1S1Z!s2%[O3Q!uB$g00G\S1\Q1LO1S1]!wc$:!s%-!x_&^O1S1_O1S1`O1S1aO3S1bg00G7Q1!wh%IQ1KO1Q1\!t#%O1!s?$Kg00H<!s9%Q1\f1!sI$f0O1!tP&Kf1f0O3g00HY!s1$2O3i211y!w}$1i221x!s1$2Q1LQ1]g004GS1c!sv$]O2Q1[Q1aQ!s7&aO2O<p,4HlenO4S1dQ!tt$KM!uV&e!xK']O2S1fg00n8S1gQ!{70hQ17!sK$<O2S1i!sY%!sF+!sC'=O2pB1000!s+%S1j!t&'!s]$kg00n`S1lg00o<S1m!t2,f1O3pB0000i232Ha!uU$3S1nQ1kQ1l!sm'!t//!sF$og01L0S1p!z#%f5O3S1q!sU'5O2!s1'6O2S1r!tf'sQ!uW$Q!|G0tQ!uO'!s>/!uR'C!uR3u!ti'm!sp0!u@,!u:'v!u:1C!u:3w!z2%R2S1xg00M4S1yO1g00RRS1zQ!s3&SnS1{Q10f!tz$|g00TLS1}!ym$g00TjS1~g00UNS20!s;'V9S2!s-$XS22Q22g00W8S23g00X`S24Q!sQ&Q21Q!sG$Q!sB$YDS25!tc%YoS26!y]$AO2S27g00]HS28g00[9S29!sA$;O2S2:O4g00[\S2;O7S2<g00^SS2=Q22O1Q2<O8g00_5!tA,3O2S2>g00_Wf0f2Q1cg005\S2?g00=OS2@O2Q1IQ!s6$`If0f2O2Q2@O3dg00a5!td%f1O3O4S2Ai244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wk$7!sr$2Q1Af0O2S2B!s3&1O2S2C!wt-7f0Q14f9O2i287__arith!sw$8i296__sat2!s6$9i2:!s6%3!s6$:i2;!s6%4!s6$;i2<!s6%5!s6$<i2=!s6%6!s6$=i2>4cstr!s4$>i2?5Hlen0!s5$?Q!}|$Q1eQ1fQ1hQ1jQ1nQ1oQ1qQ1sQ1tQ1uQ1vQ!yr$Q1x!y[$Q!yc&Q1|Q!yO&Q1~!xr7Q!y19Q!y+$Q!xt$ZRS2DQ2:O4Q!x_%EQ!xZ+EO8Q2>Q2A!wR%!wF%!w=%!w5-7!w5+F!s3&1!|$0!w2$5f:O!vo%8!vu%!vk%!va%!vW%!vM%!vE%!v<%O4Q1rg00b0S2G!x9&6O2S2HQ17f6Q1FO2!v`=!#3Q&6O3S2I!vm2p-0!u3$!s%3g00LTS2JQ1yg00M`S2Kg00NLS2L!sD$1LaS2M!v\$!s7%0O5S2N!sc$VO2S2OQ!s4&UO2S2PO3S2Q!sR%!s?'TO2S2R!s4'SO2S2SO3S2TO3!sO'!t/%Q!sJ'RO2S2U!sE<QO2S2V!sE<NO2S2WO3S2X!sH/g01MJS2Y!sJ$aO2S2Z!s?+N3S2[!s1&\S2\!u`%\<S2]Q1^O1S2^g01O=!s>%PGS2_!sm$!#A3&Q1;Q!s9&AO2O4S2`O3O2!t`'OO2S2aO3!u%3!tO&Q2UQ2T!sE>VQ2V!sEA!t6%PO2S2b!sPAW!sE%!s?2WQ!s^%!s$5g00QFS2cO2!}E'O3Q!#8+,2S2d!si$!s+-!#8>$4O2S2ef2!s5&7O2S2fO4f7!sL05O2S2gf7g00SPS2h!}s$O4S2iO4f1!s}'!s=%!sa2!|%$jf3!sE'O4O4O4!#3%B!#3@XQ28Q!#9+%:Q2]!#B,,2kO1S2lO2S2m!#3[%!#3X+!s{K2]!s{$!sx&nO2S2o!ss&O8!su+!u1f!u4&!t7&pO1O2S2q!#5c'r!t:aqg00\aS2sQ!#<k%!|v$t!v53!t&X!vF+k!u'%uQ2sg01F<S2v!sA$oQ2mO3!t:h!vR%u!srkDQ!y1+S2w!suBg00X<S2x!t9Vv!vG,1_O2S2y!v1$!uC$!#;7&!siB:!t|$v!#5?$lGS2z!s=$y!x?'!#OU'2{O3!w7/!vEF!uIWo!u3$y!t3&g00]oS2|!sX7f9O6S2}!wuc{!|=-^O2!~04<O8!s$3!#>r@i2@4__x2!s4$@i2A4__x3!s4$Ai2B4__x4!s4$Bi2C4__x5!s4$Ci2D4__x!sl%Di2E4__x7!s4$Ei2F4__p!#D3$F!#=r:Q1D!#?'%3O2S2~!#@2$!s9&7O2S3!#OQ$0f8Q1aO3S31!s6,>f5!sJ%2O3!sY&9O2S33!#A&%!s3$4!#T^&>f9f:O2f6!#U{$6Q1>Q1?f9!yG,f:!#Ur$!sX%!sU&>!#LV%!sK%f9O2Q33!#Kt-!s+P127!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0Q17f?Q1=O2Q1]!#Ar%?Q16!#M%,>f3f6f7f9f:f;f<f=p,3HM1OA!#C`Rg01O^Q1?f7!|Q-35!#Wa$!#CY;!#CL3!xC$!#G;TE!z}0!#FaD2FQ!#J\45f;!#FPT!uQM!{'-!uW2!#>1-2O2f1!#>-+S36!usD!#3|9!#3J84O6!#5wG!#<='!x8&7!#8,&38!#>=Kz!sv'{O3S39Q28Q!sn+!wlC!#3S$!~]41f!}5$0f1!|y%2Q1?f1!};-2!#Kp0!|=-!{w$2Q16f?O2Q1=f?f=O4!x^SO5!~m%Q35!#Wl%!#KyG7O3!#KvD2JQ1yQ2K!#FZ&V!s/'a!#FT%S3:Q!#F#8!#Et/!#D{&2!s6'gf4!#Dq-f1!z'&3O2S3;!#E$D!#='F!x[%m!x[$!#@Z+!yU'<O3S3=Q28!sU&37Q!s:%>!#?il3<!srK!|@P7!|@I3=!#>fL!#=6J2p!#=6'S3?!}+J!t\%!vv'!#=YH!||-A!#=A$!#=9$!#<m<2!#;G%4!#8=-@f!}K$>f1f!#;Q%7!#=3&3AQ11f7Q17f!sa'6!sa/Bf4!#<,&!#;u+!#<[%4!#=C$6O2S3!#`{1!#;gQ!~b'>f!#l:$f?O2f@!#;V+Q15!~x%8!#;R,:!#3&,!~|6i2G!#[e$7!s6$G!#34-i2H2H!#9J$HO4i2I2H1!s4$Ii2J2H!#[z$Ji2K1H!s1$KQ1Cg01PLO6Q!#o~%!#d8/3Dp,2HCO6Q11Q2~Q17f3Q3D!#nQ%Qh!#ma$g01SFS3E!wr'1!sT$BQ17f0g002?S3F!sz+O2S3G!#ow&1@;S3H!sB$f0O2S3If5!wJ%5g01S`S3Jf0!s\%O2i2L1k!y8$LO2Q!t=/!sw'Q3I!#Ag+!sa/!s\%!sZ7!#b4%6<S3K!#r`-f0O3Q2@O3S3L!sO&10g00B8S3M!sO3S3Nf8O3!tS,7!tS%7!tS0!u:%M1j!t\$MO2f!u678!sa%8!sa0!vr'C!#s7$!vm0!sa'!ve&1O2f9!sj%9Q3Jf1!sL&!ur5!uO-Q3Nf<!u7/;!sh%;!u74!u2/!y%-!t_>4O2f<!su%<Q3Jf4!sL%g01U5!taB?!ta/>!sj%>!ta:!yH$UOf5f1Q1HQ1J!#;kCO2S3OQ1GQ1s!~/%S3P!#;x1!s%%Q1!s%:!#</2!#`e+!#\/&WO2S3QQ2OO3S3R!sB'PQ2WO3S3S!#\F13RQ2R!#\Z2!#_F$<O2!sK-!#]S43RQ2b!#]=:3SQ!#]\?[!s+$\!s+$lQ!#_Q&!#_F>R!swAU!#_FB3SO!#^t6V!uv$!s$7!#?nG!#^p38O2S3T!#?t-f8Q2fO4f2!s9-!sl2g!#^?-f8!s='jf8!#^VP!#\4L`O2S3U!#<h'V!#=g_3UQ2sQ!#[j'S3W!#>^`:!su$!#BS$yQ2u!#[XL!#A,O:O6S3X!tZBqQ2D!#IJ,!tQ\r!tT;;O6!#]5hu!vCb!#],J2^O2S3Y!w^$!yh$q!#],Hq!#],'!#Gq%3Y!#Gq%u!#\p~!y[&8Q3Y!tv+!wP9<!wPe!#FX-k!#FX,Z!s}+38!#\kR!#F8?D!s+$Ei2N4__x8!s4$N!#FR$i2O4__p!#:K$Oi2P4__p!#]K$P!#9_D30Q!#\9'2Q!#\0$1f;Q17f9!#FG$!#;n%1Af:O2f=!#G2':!sA,>f:f;!#<{-!#G=$:!#G=-[f;!#?X,2!sX&AO!#GM/:O2S3\!tK%:!#GF?!#\MlN!#Gv$!s+$O!s+$P!#\_$G!#\_%7fFQ3D!tw%!#?a&>O2fFO2Q1]fFQ15fG!#\{/Q3Jf>O1Q14f6f7f8f9fBfCfDfE!#HW%D!#HW,!#T[G!#Gz$!$12$2?Q!#E$15!#E$%Q2GQ11Q!#yz&!#Ar4!sc76!#Ee']!#AY,M!sJ3S3^f?O3S3_!#Bd16O2S3`!#A{/6!#H]&aO2S3bO2f2Q2GQ3]Q3bf0!s1$_Q3ag01>]f6f!y{->Q3^!#W4$3`!z$%3`!yd%!s?$!#wk+5!yc/!s^$!u$17O3S3c!sq&!tx&7O2S3d!s}&d!s}'c!s}4!uz98O3fAO3!#N6&!sE39O3!t<19!sq%7!s7+!|?$!tB%!sa1:O3!tR4g01Vnf;f7!xK$12Q3Jf;O1!sg9;!sg6!#E{;3OQ!#Ed6Q!#E[DUQ3:!#Af3S3e!#ZYH!s6&4Q2j!#ZY%!s?13!#A\+6!#AEn!#:$$:Q3!y%$f!#xl0n!#4K$g!#<B}3g!#tP/S3h!#:7:8O6S3i!#\0h!#cl+j!uK[}!t7Bu!#>#3<!#>#$!w0%k!#>&K!#[WJ3f!uQ$!t#+8S3l!#<JkF!#<-$!#;u<2Q1>!#f,$!#VH$1Q12f6f5O2f7O2Q!#[]$:!#TK$!#;F$5!#fL,!#[Z5!#Ty$Q3C!#e[$f6O!#fq'S3m!#:|c!#:p%!#[n'M!#[n$L!tD$fLQ3JfDO1!#4_,DO2fL!#p`,MQ15!#3p2DO3f:f?fIfJ!#:i%=!#:iRQ17!#6=5<!#6=&!vY%E!#4~v!#4XDe!#4FCj!#4Af!$%V'!#4,%nQ28!{>,!}fZ3i!}fG3n!~w+o!}PFj!#5hwf!$':1!#~H-!~1~!~15f5!z-$@!#q;&!#fV%!}B&!~2%!|M&3f4!~H%f:O2Q!}Vq7fM!{^&N!{^6!}X,EO2fMO2Q3JfE!}W%!#EH+!|]1E!|]$fNf9f@fJfK!}cafF!}R-!t93=!#?cx1!#^C:QQ2!#]t,X!#]i69Q1_!|h%p!s?'W!#[F%!#]N&!s?/S!#[S\2ff7!#Zq,!s2/!#A/'ef7!#A&23;f7Q2i!#3PF!#ZRD!#Y}b!#tu&2mO3S3!#Tm,39!s:&r!#3:'s!t9f2:!s}&t!#?#37!#|P%u!sH&v!tG+w!tG`3tQ28Q!#Cmb3hQ!$3{Gw!t-[X!#7hGv!#B7LZ!#B7H!#vh%!#Ey+xO8S3y!#Wft!#7=H0Q2H!#W9%7Q1aO!$46$>f3f!#43&@f!#3m%!s>&6!s>%3@!#7_$S3z!#7\%4f7!#nt&!#Vt%9!#WN%34Q11f?!#nJ$!#6{$8!#C6,!$4q&!#W4%Q3[!#W5~!#W5,!#C=2O!#C=$N!#C=$NQ3JfF!#6h$]!#8f'FO2fNQ15!#CC,O!#7M2FO3!#W3'<fAfKfL!#8c%B!#8cV!t+2>O3Q1?fG!v`,!#8SN!xs91!#omFZ!$N9+YO2O3S3{!s6'XO2S3|!#mA13{Q2W!s:3!#8[,3|!#8t93Q!#8t\3T!#lP-!s20!#8t,8!#8t5!#m:'g!#mu%!#9%~!#9%K3!#Pr$9!#36'}!t?D!#5jC!#9Qa!#Gj%v!#80J!#T`BD!srkq!#9pi!#H}F!#9p[!#<'E!#H},!#:BEr!#:B4!#9F4!#9Lo!~R%!s%7!#iY%7f3Q1@O2Q3zQ17Q3!#9$&7!#H4%!#8U$3Bf8!#9Q%!s7&5!#`X&2Q1>f8f:!#i_&1Q12f=!#ik'f>!#:1'A!sG,!#j;$=!$G#&7f>!s{$[f=O!#Ug3!#h<%<Q1?f=!#6H-!#9o[!#:%`Nf0Q1]Q3JfGO1!#9c'GO2fO!#9c/!#8[2GO3fP!#9c'!$Gu%fBfLfM!#ivZQ17fH!#KC5?!#KC-!#9iV!$EW1!$E;D!#5BEx!#BTLs!$D6-!{rI!u0'7f1Q1?f0!uv1!s<$!$nT%10f2f3O3!xq;f0fQ!vo3HO3f8f9!$D=/!wb;!$8//!s+$!$7b$I!s+$J!s+$Ki2Q2NS!s2$Qi2R1!}v%Ri2S1!~/%S!$y5$n20010!s#$12!s/&!sh%f!#g,%i2T2HL!s:$TO4i2U3Hjt!si$Ui2V2H!$4l$V!su?012K!s+$M!sL7122000i2W1e!t4$Wi2X3H!$oE%Xi2Y1!uh%Yi2Z2H!tI%Zi2[2HP!s2$[i2\1!s=%\i2]1!s<%]o").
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
