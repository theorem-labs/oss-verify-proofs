(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItMath.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItMath () := KReplay.lz_vm "##rYI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>tC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z6ItDefs2NZ!t2<6to_nat!uO29Datatypes3nat00K!un72eq01I!s@;0C!sy;7nat_ind!tB<4bool00!urh6islongK!t:A2!t:h4noff!spicurr!spiused!xl<3pow!z[@2!sD=8positive!sKI3!wIB!{m=3sub!xzilen_a!|bi4MAXL!u%=add!|$9or!#31=3mul!tlh3Pfx!#3AhGR!sniTMK!#3i?1C4!v3&9micromega;ZifyClasses7rew_iff!vZ>ax!sjB5mkrel!#5a<of_natC!w~77iff_sym!sc34Znat5Nat2Z7inj!tp$!tSDapp!sK68ZifyInst@!tV%_!#7@$_eq!#6H;6length!vxA2!u&>9is_nonneg!v4<8max_spec!}v=list02I!uI5:ZM!uy,!s}$!yV$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!#6:?3!u\N1!v|B1I!sFA!vp76VarMap1t!tX8!sD,1!sD@!xF7!sD,!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eK!#>q?uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!y~>5PExpr!sI8!st13Op2!tg8!sp22K!vbA1!#=cF!t]J!sMJ3!vmF!#>}<6option02!yR<8B!sl&!sH6!}G-CZ!sT$Checker_sound!sXA=!sX0!sR6!|7&4find!#9N76eq_ind!#H-73and01!s]88!s]%_r!{w=prod!#I/3!sF31!#9Q;3fst!sC=snd!#@6hlayC;!sobMath8SigFacts4Root5lay_0!vX89False_in!#G;=ltb!#>c<ltb_!#NVi4MINLC:!uuo8!#Fa$_!#Q`85!us$!#EW4!#>P,8inj_succ!#3PD3!sIE4!#ACA;!#C\%_rev!w9<>pow_po!#@8&!uP84True!#H$=:pow!#@x&!x%g8newtable!z|v9lay_S_new!tyh5cstar!tvv=!uz'_!#Sh5!w]/1!{Jq<!{J&rang!wFw:!vO$!#Fr%!#:7C!#?:F:!#?~A2!wdwlay_same_proj!t/v;!#YP$_mono!t,v<not_!|t~9Pfx_lowe!#Y^iApos!{Nq;Apos_bounds!#5/;;le_gt_case!tMr7TM!xJ{:roo!}v&!#9:D5!#=?<div!tlv6GR_!x;t9TM!#9v&!vnvTM_!vq$P!#;H<7div!uM$!w759SatDivModCZ_div!tw&!s,&!#I:C!#S4%5!sOK7!sOK!#?G>3Pol!#Tx7!sG03!v,<Dmul_le!{H$!uf'!#;kv7GR_MAXL!#4pvfind_code!#kK9x00!{'q5AnextK!t<;1!{Awfound_lon!|Gw;no_straddle".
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
      ltac2:(KReplay.run1z (kr_t_ItMath ()) [] "#-Gup%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16p,2wlO1O2O2S17g003GS18f1O1g003gS19g004FS1:Q19f0O2g004`S1;!s5$Q18f2O1O3g005:Q19Q10Q17Q!sE%2Q!sp%O3Q11Q1;g005[S1<g006;S1=!tJ$p,4rootf2O3S1>g007GS1?!sY'Q!uI$7gS1@!sT03O3S1AQ13!sO191S1B!sO5C!s4&O3!sP+:;S1D!sP5Eg00;ES1Fg00;bS1Gg00<@S1Hg00<eS1IO1O1S1J!sw'2S1KO3O2O2pB1000!t-$<Q!u?$=JS1L!tn&2Q1KQ1AO2!s4$!s7%GQ1I!w,$=jS1Mg00>GS1N!tb$f3O2!t1-OO2!sX$OQ1CO2!sk&2Q1CQ!s^$?SS1P!x7&!s\-Q!sO&;!w[$Eg00@]S1RQ1AQ1FQ1J!ss&!x'$A:S1S!sz$!so'Q1R!sr&!sN$S1T!tS$g00ATS1UQ1Rg00B1S1V!vd3!uP'!yB$C:!sE/O2S1W!s>$DBS1X!sA$Q1T!tU$!s$+!vh%O2i202HnpB1120i212Hk!s2$1i221!s1%2S1Yi231npB0123!z;/g00EJS1Z!zA+g00EiS1[!sE%Q!s@%!zz$!v@'3g00FPS1\Q13f!{v$]O3S1^g00FmS1_!{E';Q19!w~$GRS1`!sd%O1!sD$9g00H2!sw'`f1O1Q1`f0!t5+9f1f0!t[$HO!s1$2O3i241y!u8$4i251x!s1$5S1a!ts$3Q1:!tm%O2S1b!u+&!s8$!tw$0O2!sW'cf2O1S1dg00I2S1e!sK$!u&%0Q18Q10f0!sR%Q1`Q1cg00IWS1ff2f2!t4%f2O2O<S1gO<f0O4Q1^Q!vP'g00JDQ10!y5%2S1hg00JdS1iQ!s%QZ!|Q%jO1S1kO1S1lO1S1mO1!s$/S1n!s1,o!wj,`Q1hO1S1p!y{$H!s%-!}P&qO1S1rO1S1sO1S1tO3S1uQ!x'3Q!w~/aQ1hQ1p!w-'pO2Q1oQ1t!s7'tO2O<p,4HlenO4S1vQ1ug00KCS1w!t]&x!|I$3!sc$S1yg00KhS1zQ13f5O2Q1S!}?$5!s6&S1{!uF'\!s9+|f5O3!~9'f5!x^$!sL'|Q13!#3l$!sX&6O2S1}Q10p-0p-!xN%0g00LJS1~g00LjS20g00MVS21g00NBS22!sI%NkS!|8&ZO2S24Q!s?'OTS25!s1%P=!s-&^!~#&S26Q!s\&kO2S27O3S28Q!sV$Q!sB,jO2S29O3S2:O3!{L$Q<S2;!~O$QhS2<Q20!}B&RHS2=!s5$g00RhS2>!sq$>!tG%SFS2?!we$f2g00SdS2@!z]&S2AO4f1Q!sF&O4g00TBS2B!s5$g00T`S2Cg00UDS2D!s;'UoS2Eg00VNS2FQ2Fg00VnS2Gg00WNS2HQ!sQ&Q2EQ!sG$Q!sB$X2S2I!sB;VS2J!sB:Y:S2K!uA%YeS2LQ!}w'2Mg00ZHS2Ng00ZoS2O!sA$IO2S2P!uB$[RS2QO7S2RQ!t,9Q!t$$Q!s`&Hg00\2S2S!{h'2TO2S2Ug00\WS2VQ2PO4Q2QO7O7Q!uB9!t6BPg00]>S2WQ2M!sq&g00]eS2X!s]7f4O6S2YO7!sM$^IS2ZQ2FO1Q2C!tKVMQ2VQ2U!tF&Q!srCI!t1YW!vD,S2[Q!uO:5O6S2\!tT/!u1F!wD+8O8O8g00^k!s[,GO2S2]g00_MS2^f0!#7,%<Q1LO2S2_!#?4$g00`?f!{c$Q1LO3dg00`k!yi%f1O3S2`O4S2ai264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#9B$:i2;4__p!sB%;i2<4__p!sB%<!#3y-!#50/0O2S2b!#4b$!#;,$!#4}'!{d%f2!#4q$!#<]%f2O3S2c!#@[&!#<b$2d!#60$!sJ'3O3!#>N$!s+2129!s+$:!s+$;!s+$<f0Q15f8Q!#FU,!t]'Q13O3S2ef1f8f2f5f7O7i2=7__arith!v1$=i2>2z2!s2$>i2?2H!s2%?i2@4cstr!s4$@i2A5Hlen0!s5$Ai2B3H!s3&BQ2cg00aJS2f!u7%!s+$!#Bc$<Q!#Fq10O3S2gQ!#Fl/Q!#Fg1!xN$h!#Fg0Q!#Fb1!sJ$i!#Fb1Q!#F]1!sK$jQ!#F,72gQ!#F$02h!#F$5Q1MQ!#Ev&1!#Ev-2k!#Ev$2kQ2i!#Ev,2iQ!#E[02jQ1RQ2h!#EV%!sS%O3Q!#EQ<2iO2S2l!t-%1UQ1RQ!#EG11!#EG-Q1WO2Q!#E/&2l!#E/8!{-$2S2mg00afS2n!we8!yH&o!wf$S2p!wi;!sN&q!wj@!sK&r!wkA!sL&s!wl+S2t!wo1o!wo$S2u!wr-q!wrA!#9o%v!wv-w!wv&wQ2r!wv/r!wv3s!wv$q!wv'r!wvErO2S2x!wv=!vD&!ww:x!ww1S2y!uu&2pg00bAS2zg00b_S2{Q2{!#42$O2S2|!s-&}g00c?S2~Q!s9$Q2~!#4V&3!uu'4Q1KO4S30Q2}!u`+g00c_S3!#G}$0Q31!sf%!}X$3!uh$!#Pw1d<S33!sT'2O3!xF333!sh,!x<+i2C1p!z;$CQ!z3&!t:$!tC1Q3!tD$4!tD3Q!t?,4!t?-S35!tB2!sg$!tC$S36O2Q1bQ2nQ35Q36!#FQ$!xx+!#F`&KO2O4O4g00dY!ws4g00ebO6Q2tei2D2_H!u8$DQ2ug00g;S37Q2y!th&!tz&<g00gZS38!#LQ$!#3c%5f2f1O2S39!xC%S3:Q15!sI%S3;!{I&38!sM%!{O%3<!xo&3<Q15f3f!}}+g00h7!sc%f1n20010!s#$12!s-%0i2E1m!tz$E!#P,$S3=!v_'!#9+$E!s+$3S3>f!v2'Q2v!#3X$5!s7,O2Q!#7t$2v!sf$!sA'f0O2i2F1z!t,$Ff!ta$WS3?!{}&g00iap,3HM1O1O6!sz-!sI+O2Q!#QH17!#QH/!#Ie%7O2S3@O3S3A!#L9C!#PA$b!sr&Q1cf7O1S3BQ!#OvDQ1ff7f7!#Oq%7O2O<S3CO<f5O4Q3AQ1vQ1uQ1xQ1yQ!#LK$:O!#LK0!s6$!u2%\!s6&S3Df:!#>I,:!#LH-3D!#LH2;O2S3E!#LH1Q!#JX%Q!#JQ%!#JF$Q2A!#I~-S3FQ!#I|%!#EBX!#Gw%!#La&3GQ2N!#DG,3H!#EUwPQ2WQ3G!t4+IQ2Y!#E:-\O8O8Q2]Q2a!#C_$!#CS$!#CJ$!#CB$!#C:$!#C2$!#C&53;!wA&1f2O2S3Jf3O2f5!#B/Hg00k8S3KQ1!#>/&!#8F+!#>B'!{7,f6p,5HrootO!tw%=!#B+$!#A~$!#Av$!#Am$!#Af$i2G2HL!s2$G!s+%i2H1H!s1$H!#=@%GO4f3f0!sw&!#4,$!zv%!#Ev$2!{;$Y!ud$!#[D%Q1if3O1!#[C'f3Q1Mf!#;d'O2S3L!}0-if4!sS%!#[V/RQ1`!s?%!#:L+]O3S3M!};D!sw&0Q1Rf0!tD/N!|~%S3O!t'&O1!}O$9!}O-i!st$`Q3Og00kUS3Pf4!tY+!#7W$!sa%2S3QO<!#[X'dQ!#ZV&S3RQ3M!}f1w!~m%!#WM$`f7!sf%S!~#&6!~#26!~#,}f6!}u-6!}u/1}!}u,3@!}k+!#J=,!s%%~Q20Q21!#Vi$!#V'&lO2S3T!s:'7Q29O3O3S3UQ2;O2!~Q'O3!~S3!s+%!#Ut&Q!#Uo$3O2S3V!#Uo$!sG04!sG&4O2S3WO4O4!#3'CH!~;PR!#P=:6O6S3X!#S|=!s]97O6!#4VF2SQ!#UJ+3YO2S3ZQ2V!#TR+!#UG$!#T&aW!#T&M!sr>g00l9S3[!s}$UQ!#X^%!{|,\O3Q2VQ3Z!#U>a!vp98O6S3]!#7,DN!#7,-^!tT/!#VUZg00l\S3_!t0&3\O3S3`!t2+a!siA3`!tb0!#VB&!#8\Hi2I4__x3!s4$Ii2J4__x4!s4$J!#8x-i2K4__p!sN%K!}v:!~w$2bf4!~e$f!#EG%f!#Ew$S3b!#=V$2!#T^$2S3c!#6A'f4!xV/df5O3S3eQ11f9!#CV$4!#KF,13Q1M!sX1fO2Q15Q3ff5!#O$+!#UgEI!s+$J!#:j-!s+$Kf0!tw&9!u%$f9!#4~,f1f9O3f1Q1`f;O1!#VE+f9f2f3f6f8O;!#:t4i2L5cstr!#UY$L!#;'4g00m?!#8y$f4Q18Q3LO1S3g!#9a+!#8'%\Q13Q3LO2S3hO3!#9\A!#8c+3QQ3gQ3h!#CiHQ3LQ3L!#9@%3LO2O<O<Q!#9$;!#8q&Q1Mf6!wa/i!#9%0Q!s7%!#D'+!s7$S3jQ3i!#96+Q3i!#D-/j!#D-1Q1Mf7!t4/kO2!sx$zQ13f8!#:D18!t@1f8O2S3lf8!#:N,8!t=0l!#EE2!xt$!#:OImO2S3m!s:'9!s='!#o9%2S3nO3S3oO3!#:_$!sk2!s`,8!s8'nQ24O3S3pO3S3q!s^&S3r!tN4!#k,&3mO3!#;w,!sC2nO3!sw&sO3!tT1!sz5!t]+3TQ3q!sV3!tI,7!uf-!t&$t!sP'!#=7'!s$,!#=A8!s+$3Wf4!#Hz+f2Q!#=D&!s9'!#=,p3X!#IcGrO2S3u!#h2/!#jEZUQ!#j@-!#8$Au!#=AT!#?|P!#:9BNQ!#:4%U!#:4%v!u/IGQ2VQ!sS+!vJZ3v!vJOG!vJU[!#A/_!#@6%!#=F$!uf$u!#?~3!#?2BV!#=N,!#=LM!#=D$!#=</!#<z6f4!#<p&f2!#5B,2!#5B$!#<~&!#7B,1Mf!#_[,S3w!#5i&f2Q3w!#7E-w!#;V-2!#=w%x!sw$2d!#=m+!st0yf6!#:i&f4f5!#kx9!#==Cf0!#7}%;O2S3zf1f;f3Q1`f=O1f2f4f5f8O9!#<n$i2M2z3!s2$Mi2N2H!s2%N!#=--!#<}:O4!#_<+!#fs33LO3S3{!#k[?!vQ$S3|Q!#fp?!sK%}!#aP2!#fp1!sL%~!#k^83{!#k^13|O!#fj@3w!#k_-40O2Q12Q40Q3}!#BG,3}!#fg13~Q1RQ3|!#fg%!sS%O!#fg>3}O2S41O!#fg<3wO!#fg;41O!#k`7!w]=wO3S42!w]BfO3S43!w]B!sK$4!w]C!sL$5!w]942!w]243!w]Cf!w]06!w]&6Q4!#F~-44!w]245Q1RQ43!w]&!sS%!w]@44O2S47!w]?f!w]>7!w]7!w[;f4O3S48!#tn@5O3S49!wY@!sJ%:!wXA!sK%;!wW:8!wW39!wWAf5!wV0<!wV&<Q4:!wV/:!wV3;!wV$9!wV':!wVE:O2S4=!wV=f5!wU>=!wU7O2f0!|391Mf5!sr,O3!|<BiO!|9Ci!#o?4!|63!sk$!$@Q7=!sO6!$@]0!t^2kO3S4>!|XCk!x$0?!x$&?!u24!st$@!x</@!x<2!uA3kO3!xM$>!xM'@!xME@O2S4A!|}?k!xN>A!xN7!#bv/9O1!#m+3RQ1`!s?%!s}+3@O3S4B!#bvE9O1Q!#b[$9!#b[AQ3Pf9!t9+!#bV&9!yq$<!#mu&3BQ!#m8'4B!#PN2<O!x5%3Q1`f<!uw%z!#=x%!#@-%3z!uM&3Ef;!#@Z,;!#Nv/E!#Nv2!}h$0g00mjS4CQ!$Gw-4D!#A'&JO2S4E!tP%!sF+!sC'K!#VL0S4F!ty'!s]$Gg00nRS4Hg00nnS4I!t2,f1O3pB!#si$O2HapB012OS4JQ4GQ4H!sm'!t//!sF$KQ!tx$!#~X3Mf?!#B+,4LO3S4MO2Q!u1'!sW6@!sW/NO3S4O!uP,F!t39A!sZ/P!}h/!z6&!u4%!u`$!se6B!se/QO3S4R!v#,!uy%!uv1!|R%R!t501!#cC%!#r,2@Q10f!t$$S!#On+!#HrD3`!#L+$4T!$6&/!#H8@!|,'!|X%M!#kf-!s0,f0O3!#F+$f0fBO1!#EL&P6__sat!#ED$Pi2Q!s6%4!s6$Qi2R!s6%5!s6$Ri2S!s6%!tU%S!#EtF!tj,3k!t^-7O3!#y|%!u+%8!u+7S4UQ2mg00oRS4!#4604UO3Q1<!$8n$f0O2S4W!#<+&!$'#1!t-$9!t-7O3!$$^$<!s`?;!t^/X!s3/Y!sf'!#Ck9!sf%<!sY/Z!s3/[O3S4\!#:t@!sj%=!v<9]O3S4^!#;;@!sK%_!#36&!#;>9!sL%`!#?u9\!#?u2^O!#:t@4]!#:t/a!#9G$4aQ4_!#:`-_!#?v2`Q1RQ4^!|{'_!#:OD_O2S4bO!#:O<4]!#:O=b!#:O6O2i2T2HN!|>$Tf1!y3?:!ym9S4c!vQ$g010`Q4X!#;J/=!#;J$;!#;J3=!#;J0EO3S4d!#;JE=!#;J'=!#;JE=!t9+!#;J&=O!#;J';O1Q1c!s,%!$&>G;f;!$&>%;!#eP$f9O4Q4d!#<%2@!#<%-@O!#<%+?O!#d20!s6$!v3%\!s6&S4ef?!#<:,?!#<:-4e!#<:2@O2!s?$DQ4FQ4JQ!#:G=C!|\/f!t1$!#:D=D!sT/gO3S4hO!#:DBE!sZ/iO3S4jO2S4k!#:JOF!sk/lO3S4m!#:JFmO2S4n!#:M0!#ou3!#dN3!#fp+!#d@'S4o!#d9=!#d?%Vf3!#d?,!s2-S4p!sA0!#zq23!s65AO4!#zyx\O7S4q!#e<asO2S4r!#z<w!#{R&3YO1S4!t7$tO!#zOd!#?F%4t!#a:'4r!s}33a!#`fW!$0p61!#vb,!}m%f4Q!#_\$S4u!#__+3y!#Sz$v!zv&3wO2S4w!|$/!zz-!#_O4!#u`%S4xf0Q12fF!#`{-5fFO3f5Q1`fHO1fFf6f7f:O8!#A1$!#A#$!#@u$!#@k$!#@aLS4y!#>6-!#=J34YO3S4zQ1R!s@4XO3S4{!#348!sC%|!#;:&!#=f:!t'$}g012=S4~!#310V!sQ4!#=+/Y!#=+,!#al$!#>J7YO3S5!#:3$D!tp551!#3f&!#_<%!#=h'!v&8[O3S52!v&7ZO3S5!#689!sC%4!v&C!t'$5Q!u}B[!u}2[!u}I!t'$6!u}7!tk$7!u0&55!u}'!#D7;4]O3S58!#CpF>!#89,5!#F3,S5:O3S5;!#Cs@!sK%<!uT'!uP:!sL%=!#Cs85!#\j25;O!#Cs@5:!#Cs-5>O2Q12Q5>Q5<!#Cs,5<!#Cs15=Q1RQ5;!ve'<!#CsC5<O2S5!#Xq%!#Cs75:!#Cs<5?!#Cs8S5@!#\o%0!t\$!zg459O3S5A!zg959!vb%!w[>1RQ4L!x8/BO3S5C!ztB5B!zt15B!ztH!t'%D!zt7LO3S5E!w5'C!zt3!u-8N!u-/FO3S5G!u-CF!u-2F!u-I!t'$H!u-7NO3S5I!u-'G!w41!#N364P!#HZ/5J!}/D4Q!u^/KO3S5L!|xB!sK$M!uP'!uL;!sL$N!|x:J!|x3L!|xCK!|x0!${M%5OQ5M!|x/M!|x3N!|x$L!va'M!|xEMO2S5P!|x?!uP$Q!|{<P!|{;R!|{,M!ya35QQ5O!y:=1RQ4f!wo/SO3S5T!yJ7fO3S5U!}i:S!}i'g013!z1$4g!s}/V!$/m$!yt75VO3S5W!$T;$5XQ!$^j;RQ4i!sz/YO3S5Z!$^z$5[!zJ@l!s^/\O3S5]!zJB!sK$^!zJC!sL$_!$XW$5`O2S5a!zP3Z!uO&b!zS-]!zSC\!zS0cO2S5d!zF$cQ5^O2O2S5e!zY'^!zY$S5f!z\-_!z\$]!z\'^O2S5g!z_C!sL$h!z_?!ue$i!z_2S5j!zb,h!zZ%S5k!ze1Q5[Q2f!xl7!sz$l!#[w'f0!x?$i2U1bpB012US5mf0Q1Lf1O6!y0'L!xd&n!s{'L!s+$<p-0f0Q4HQ3Kn0112U0002!#e]$V1e!sv$Vg014iQ1?f0O6S5oQ3KQ37!yT?1MfH!yV/p!s3/qO!#p0A5q!#p0C!sk%!#4~%!%&L$212Hi2W1X!s1$W!u0$WQ5b!#Y1'5l!#5@$3=Q!$\J-!yX+qO2S5r!$\W15rO2g015ES5s!uP&I!uC/t!s3/u!#YX/K!#YX$I!#YX3K!#YX/!#V,$IO2S5vO3S5w!#YbEK!#Yb'K!#YbEK!tC+!#Yb&KO!#Yb'!|V$c!s,%!#YbGIfI!#Yb%I!#Yb%GO4Q5w!#Yb2N!#Yb-NO!#Yb+MO!#Yb0MO!#Yb0MO2S5xfM!#Yb,M!#Yb-5x!#Yb2NO2S5yQ10!#YY9!w}$O!wp/z!s3/{!#Yi@!sd$!#=c,S5|!s3/}O3S5~O!#Yy@!sj$!#=u-6!$N%-61O3S6!~Z-!#Z-E!sx$R!sk/!#EJ,O3S64!#Z;E64O2S65!#mb1!#]JFS!tH/6O3S67!#]M@T!sW/8O3S69!vRBMfU!sZ/:O3S6;O2S6<!#]MOV!sk/=O3S6>!v8G>O2S6?!#pt4!#pw5!$ciE!#[R9[Q!$R1hQ4T!$=MG4T!$SW06@O7!#YbHS6A!~u'1Q14Q15f!#sb$6B!}\'!v[$!zU$!#55/!wC,C!x_%6Cf2O2S6D!v{0!#YN%S6Ef0!$OJ,VfUO3!#X{,!#Xo%i2X!#rb$!ty%Xi2Y!s6%!#YO$Yi2Z!s6%!$:8$Zi2[7!s6$1!$Ov$[i2\2z!#sg$\i2]2H!s2%]!s+$!$:=6!u['!$e''!#9/+uO2S6F!#>D$6F!$e`-O2g016`!$vl3!vD$J!v:/G!s3/HO3S6I!#@m-6H!#@m-6J!#9_/L!#9_$JO1O3S6K!#9b/L!#9b-S6L!#60%JO2S6MO3S6N!#9eEL!#9e'L!#9eEL!tF+!#9e&L!v&$<S6O!tv&Q1c!s,%!#9hGJfJ!#9h%J!sm%PO<fHO4Q6N!#9k2O!#9k-O!uj%Q!#9n%NO2S6R!#9q/N!#9K+yfN!#9g,N!#9g/y!#9g'S6S!v`&OO2S6TQ!#9j'5~!#5V-62!#53'!#6]/!#7|D6!$T}-6UO3S6V!#4^FVO2!#7mC69!tr0;!tr,?!#6QOW!tq/WO3S6X!tqGXO2S6Y!#lx3!xk'!$sW?3VO4S6Z!#6gZ\!$J;D!#in,!uQ'[!$Mh,!#im@!$t5-!$N:V\Q2WQ!$bq+GO3S6\!#7L'!$dUA6!sd-6[!sd$!#m#+!#jjV!#ja/1f3Q12!%:H$O2Q39!#NC3f2f3O2S6^O2S6_Q12Q6^Q1Mf4f3O!#@c3!#jc:!$a9$!#6\41RQ6!z-0`O2S6aO!#NP,!zX'6af=f>!$u9/!#jn-!#J7$Y!#8_$!#8T$!#8N$!#8HA3!#Q/+6J!#V'26IQ6JO4S6!#~<%6bQ1QO!#XU&!#PH;6bO2S6cO!#PH,6!#Jv,!#Wm06c!ve%!wU%!sX$!%2f,RQ1MfK!v@/d!s3/e!#9//f!%+$$5f0!#_#A6eO3S6gQ6fO4S6h!uH+5!u;,!#>=$i!#;6-S6j!sI$!u/'iO2S6k!%399!u/$!#bq-6!#Vr-6mO3S6n!v22S6o!yg,i2^1c!yT$^!tn+!wm%fQ6!#TD%6h!wVIhO2S6p!wV0g!wV<p!wV>6m!w70q!w7<6nQ6qO!$K0'!vX%!vKAM!v>/r!s3/sO3S6t!u#2!#8`1!$/U&!$Cm6!w4%uO!#Y[56qO2S6v!vk$q!#8[2!s^%w!w#+2Q6w!$CW@6mO3!v}$u!#8e&!sd$!#Y^?6wO2S6!%9v%6o!wO,!%9P1f!wV7s!wV0y!wM4tQ6yO4S6z!t,&z!yGH!|LA!wu%!#i,-6{!s3/|O3S6}!tu0|!#ho02S6~!zL0}!zL<~!zL>5{!ut/70!~]K5{O3S71Q70O4S72!zcI5}O3S7!#oa2S74!zG:!v{<72O2S75!uv/71!uv;75!uv?}!uv06!uv<73Q76!}DK61O3S77!u_48!u_3!|~<!vI%!$Rn776O2S7:Q12Q76Q5~!zJ+2Q5~!|jA5}!|j%7!$Rj&!sd%!#cJ@~O2S7;!w2%74!vu,;O!|j4!{tK77!{A01!{A37!$U1%78!t=,<!x4>6U!x40=!#:cKUO3Q7=O4S7>O!#6fJ6!$CK,S7?O3S7@!xX4A!xX42zQ10Q7>!u787?!u70B!u7%!vr$Q!sp%012Ff5Q6Vf@O6!sg&7=Q6V!vH%6V!#4D&!t6%!w73@Q7BO4!tJ$!wk;f0O2S7CO!#h{<1RQ6!$>I,O!#zc;7!#w]$!u,'2!#8d2!vT%DfAO6!~D?DO2S7E!xy&A!t+,E!xy'!#in06:O3Q1<Q!$GI'!sF3=!$G02!$Z$4!$Fx-7F!sV';Q1<f1!#j?$7G!|m-!#iO1Mf!$Fx-7HO3S7I!#iB@!sK%!$Rg'!#iE9!sL%K!%P0+7L!#NG%!tj%!%G^%7M!#3W;1Mf[!tj/NO3S7OO2S7P!#3i4!zX/N!zX0Q!wT&Q!u>4!sw$RO!#4;+7R!#4;@!sX%SQ1RQ7O!#4>%!sg%S7TO3S7U!y2?RO2S7V!zk>!t,%W!za<VO!#4k,S7X!}e'!v`,7TO2Q7UO2i2_3IHl!~#$_i2`3IHs!s3$`i2a3HLp!s3$af!#~&96WO3S7Y!#ms$5n!yU?Y!wi/ZO3S7[!yUB!sK$\!yUC!sL$]!yU-^!yU/Q1L!yV&_!ut-IO2!y0A!#\a/7`!y0&`Q7J!xt/J!xt27K!x`$!$%`&!sS%!#9x?7JO2S7a!xZ?H!#4:=a!xQ'!$Lu'S7c!uu%f0Q2_O1Q7cQ11Q7PQ7X!|O-R!wg6\!wg/dO3S7e!#hl8!sC%f!t=%gO2!w_:dO3Q7gO3S7hO2S7i!%4W%!}u7]!tI/jO3S7k!whB1Mf^!s[/l!ww0m!ww&m!u14lO3S7n!x3/n!~%B!sX$o!vQ67lO!#Z}&!sx%!xXAnO2S7pO2S7q!x[=l!x[>p!w7%r!xY'!v>C_!v>/!#J$/7t!v>&t!v>4sO3S7u!v>/u!#~o$7v!vA=!s[$w!vA7!s@$x!vD'!s~$O3S7y!vG?uO2S7zO2S7{!vG=s!vG>z!vG%|O2S7}O2S7~O2S80!{eB`!vM-81O!#qP981!#3m%82!{_;!sc$82O3O2S83!#NV+!wk8a!tD/4!wk/8!#Iz%85!tR44O3S86!wk-!#c,4b!s~/7O3S88!{NA!sK%9!v:687!v'+88!{ND88O2S8:O!#5$<!sv%!x&98:!{D'!uR>c!uR/;O3S8<!uRB!sK$=!uR7!s@$!$pn&8!$@PD8<O2S8!$@P>8;!uU>?!uS3!zK:!#]]-8@!zK<@O3S8AO2S8BO2S8C!zQ<!sO$DQ8CO3!#L=$!vv7e!tC/EO3S8F!vvA1Mf!$7t-8GO3!w&7G!u6<GO3S8HO2S8I!w>C!sL$J!w>?G!w>>J!w>0!uB:!$99-8KO3S8L!uE7!s@$M!uH:!sC$NO2S8O!uHC!sL$!$=8>8K!uH>P!y^Hh!uI/Q!wN<QO3S8!#Ev$8S!y[<QO3Q8S!yX'!vc:!$;z-8T!y#9T!tW<TO3S8UO2S8V!v]B!z}5j!tH/WO3S8XO2S8Y!w$?!sM$Z!w'<YO2S8[!w-$!#rn:!$oy,S8\O3S8]O2Q4G!tB$!$'e<!#fm-8^O3S8_!wE%`!#F<&!#{',nO1Q18fl!$5d3!s?$!u2,\Q13flO2O3S8a!#zzEn!#zz'n!#zzEn!t@+!#zz&nO!$5a'!wc$c!s,%!#zwGlfl!#zw%l!$5a%jO4Q8a!#zt2qO1!vi'`fq!u^%zQ13fpO!$5a0pO!$5a0pO2S8bfp!#zx,p!#zx-8b!$5a2qO!$hE$!$5^<!#hF,!s0,!$5XEs!s^<!$5OCt!sa;O!$5FQu!so9S8c!#z^E8cO!#|QD!{L5v!vDKMfw!tc1d!v:BMfx!sW1e!v0PMfy!}7/fO3S8g!u~GgO2S8h!#}^3!s%/!{^'!s%>!$ky1:Q24!%S3&8i!%T[9nO2!%RH,4!%R?'S8j!sX&!s/,i!%R&2!$lkC!$l%&7!%%1%;O2O4f4!sD'!s:$9O2S8kf;!$lx+O4!%h~'5O2S8l!$m3-!s`-8O2S8m!s`/!$mJ36!sW0:O2S8n!t91!$mfG!$l#\!%fA$JO2S8o!$kwHg018>S8p!sB7O5!%MqI!tK$!$&L+8O8!$m=C!uZZNQ!uOK!u%G!%PQR!tO$!u^Q!$p|M!%mS%!&Ld'8qO1S8r!~<%s!$+{&8t!$q9e8s!$q9'!%|O+HQ2TO1S8uO1O2!t=+v!uYa!t+%qO2S8wQ2V!%3%&GQ6[O3S8x!t6+y!t6D!$0fb!$2<'!vv$zO2S8{Q2UO3S8|!$AtG8|!yK0!$2tEI!uK[!%pB8=O6S8}!w8H!x>$!yX%~!yX$90!u3$Z!u3L!t4AUQ2NQ90!}BK!#4&;b!s?5!#4;5g019FO5S91Q91O6!$6jC!v]9>O6!sXR?!sXT@!sX=8y!s[;AO6!$}S$!$H\$!~=_\!xT0!$:3_!$;[$!}Y,92Q8y!%^x+!s$1!%_-Ri2b4__x5!s4$bi2c4__x6!s4$ci2d4__x7!s4$di2e4__x!sp%ei2f4__x!sx%fi2g5__x1!#@{$gi2h!s5$!&,X$h!s+$!$~X&B012Ki2i4__p!%vp$ii2j4__p!tR%j!#A8S!#B8,f4O2S9!%_H/!#DV'f8O2S94Q1{!sE0!sB%;!#Ig+R!%<R-f=!#M<&f7Q1Rf5f6O2S95O3!#_p3f<f9O2S9!%We%96f;!#J-$2f6f7O2Q11fBQ12f?f!$u`%5f<f@O2Q7_Q11fFQ11fGQ11fH!#VW'f=Q1Rf;!sW$3fI!#Vw&!u1-!tM%!%5>$1!%J9%Rf<f=O2S97!uL'f>Q97O3!$>@3!s+Y!%c+<b!s+$!$8Z$d!s+$e!s+$f!s+$g!s+$h!s+$!%ym/!s+$i!s+$j!$%V?8gO2S98O!#T4=!%Z_=98!#X6&2Q8g!#\}+!#d~78fO2S99!s~&O2S9!#bf%9:!tU$!tR&!#n@38fO3S9!$+6%!$A}78!#]~,O2S9<O2f7Q1`f{O1Q9<Q99!tl$!uu'!#K-'D!u_58hQ9;Q1Kf1f2f9f<f?fGfKf_f`fO!&AR%K!$Bd,!$B^;i2k!$TE%!%IB$ki2l2z!%Hv$li2m2H!s2%m!$B{:!s+$!&F:%i2n2X!~9%n!&Dq$!&Do'1012!s/$!#M,%Hi2o2X!&&=$o!sR+1!sR;p2X!$%b$p!sREq2X!#4,$q!sR=i2r1!#6&$r!sQ$_!s+$`!s+$a!|H$<Q7Y!$x~%!#xP$?!$$l$9=Q!#xj2?!#xj$9>Q!#v5'1!&\_&?O2S9?O1Q7L!#ak+7O!#zR17!{N'!#Z8'7S!#z&%Q!#uI$!s;%k!s^3n!s^4o!s^'!sK,u!sK4w!sK$Q!#mn$!#Wn$6!sK389!sK%!$/U$1!&Yh'!#a]%f0Q8BO2S9@!#6?'8DQ9@!#3r$012F!s`%!{'+!#pH1!#Rj%f0!{q%A!sl0A!sl3!s\$!sh5KO2S9B!#5B'0Q9B!s`-!#^;-e!#^;$c!#^;3e!#^;5cO2S9CO3S9D!#^>Ee!#^>'e!#^>Ee!tC+!#^>&eO!#^>'c!#^>$c!#^>Kcfc!#^>%c!#^>%aO4Q9D!#^>2h!#^>-hO!#^>+gO!#^>0!#|w,\!s6&S9Efg!#^>,g!#^>-9!%\q3hO!#^>?8!$hU-9F!#^5B8!$Q0-9G!#^+E8!$#h-9H!#]{S8!#~P-9IO3S9J!#ZrE9J!#]rWm!t;/KO3S9L!#]x@!$NN,S9MO3S9N!v1BMfo!#]{/9O!#]{Qp!se1P!v+GPO2S9Q!v/21!$\O4!%]o-!#GH[!&$$%MQ2PO3S9R!#PZG!&#u$!sS+!%^]G1!$>q%RQ!&k^%9S!#4'-S!#BG%129f0Q1K!%^^&!s+$!$XWeQ8=f0O6Q8<f1O6Q8>f5O!#I$$o!#;c1!#<c9!#;]1!sL6!#;X8!%#~%1020101f0fQfP!$m'%!vO%U!#7A0!#AO06:O3Q6<O2S9TO!#ru9!sJ$9T!#3m+!sq:=O!$dZ$S9U!sq<=O3Q9UO3S9V!sr-!so2`O3S9W!t<&!#D926a!#;T&2S9XO!#D+$X!|%3!sj%YO!#v?+9Y!$T%A`!#ty$9W!|6'!sd$!#tQ?9YO2S9ZO!#Fx<!s|%!#Fx9Z!#JY&!s$%!$5U+!$054FO3S9[!#3L8!sC%\!#=C$]!wA+7]Q1RQ7!s['7!sG$O3S9^Q2n!w@91RQ7!%,q-9_O3S9`!wP:!#Gd&9_!$-T-9!$:J%9a!tv3!st%b!tv%!&uZ&9!$aI$S9d!w`<9_!w`&`!w`'b!uA'e!wc?bO2S9f!wc>!t#%!wc:f!w[%S9gO2S9hO2S9iO!&cB-if\!#@G$Z!#@G3\!#@G5Z!u$%j!#@DE\!#@D'\!#@DE\!t@+!#@D&\!#@D+Z!#@D$Z!#@DKZfZ!#@D%Z!#@D%XO4S9kQ9j!#@G2_!#@G-_!yG%l!#@J%^O2S9m!#@M/^O!#@M0!sI$nf^!#@M,^!#@M/n!$s_+9o!s[&_O2S9pQ!#@S>!$wy-9qO3O2S9r!#@V?!&N=-9s!#@VF!&H~-9t!#@V4S9u!#@YB!%n2-9vO3S9w!#=S2S9x!#=V6wO!#@\1S9y!#@_58AO2S9z!up,8F!uO+8I!t~3{!t~08N!tZ5|!tZ08O!tR3}!#[aH!&Hb33s!%bk3!#t{D@Q!&ku$S9~f:Q8n!#sv,8mf:!%bx,:0!#tr$!s^-6O2S:1f5!#u=/!t;'3Wf:!#th1!s6'8k!t$12!#taH!#nSD!#m^b!#BH-U!#i[%8~O2S:3O3S:4!#hWJ!#m[V_Q10Q90Q8wO3Q2W!%bT-!#fN8<O6S:5!t\\!#lQB!#l9$!uz&qO2S:6!#lDh8w!#lDP!vT@GQ2VQ!w_53I!#g_`!s+$!%E~$c!s+$d!s+$!%E@$f!s+$g!s+$!%fQ:!s%794!#:{'!%|R-f:O3S:7!&HT%R!#d~$S:8!#7t&Q1Mf:f5O2f9O2f=!s=$f?Q12f;f7O!#eB%7!&/=$;!#fJ':f;!#BS$2f7f8!#dJQ!#d2`!'5h,!#a[:!$y@-:9O2S:!$FF&!#8/0:9O3S:;!#@i$:<!#b$$iO1Q::Q:;Q8OQ8M!#b'5@!sk6=Q1Kf9f<f>fCfMfNfXOC!xs$!#L%l2nQ9cQ9iQ!#=};9lQ9mQ9oQ!#<j$9rQ9uQ9xQ!#9o19zQ9{Q9|Q9}!%-9?!%-%\!|c?!%'p$!$#h'S:>Q!'?b0!#y~9!%,tC6]Q:>!%+\g!{}&0f1!'=q$S:?f3!%+f'!%+M&f4!#?62!{B:;f0Q:<Q:;!yI+:fCfN!%'kr!y7$dQ9h!y7~!y7k!%4:G!#:S$!$&F%!yE+@!yB-:@!%28jQ1M!'#l%:AO2S:BO2Q12f1Q6^O2S:C!xOD!yI$Q:!&JK'2Q:;!#N/'!#Lh,:;fCO5!xhveQ9g!xhoQ!#9Y4!s%&!&e_<!&f^4!sM,8!$;l+3p!sM,!$;#,!$:{K8Q8mO4f8Q:!&f0$!&$`5!#D8$lf8!$:I=!$;\&9~!sM/!#D\~!#D\M8{!$31,Z!#A`&uO2S:DO3S:E!#@of!&aG%!$5f${!|v/!#Anf!tq5!tZE!$'1+:F!#B?tQ!{:<2Q!',20R!&rK/:Gf8!#V;&f6!$$[$7!#A7$!s9$3!sW$f5!s9-5!s9%9!s90:8O3!#AUpf0!#@D+8OQ8LQ!$Wy':;O2Q:=!#ZF2:9O3f9f<f=fSfXO=!#49pf5!|P'i2s3Hus!w?$si2t3Hn!#e:$t!#dl<i2u5Hprev!ss$ui2v2C!%c]$vi2w2C!#g4$wi2x2C!#{@$!'gz$v!sy'1!#zr9!s+$w!sL?!%di$y2L!u{%yi2z3HL'!s3$z!sE%!s2'012DO!%S2$Gi2{2E!tY%{i2|2E!#v9$|!#}SD}2E!#|S$}!#}#>!#~Y'T!y[$<Q4cQ1?O3g019fQ4XQ!&/$24zQ4{!s70}Q4|!#^8'50Q5!$iq%!sI,52Q5!#{\/55Q5!%r[+56Q57O3O2Q!%}705A!sZ0CQ4M!sZ,DQ5EO!#|4/5GQ4O!sG,HQ5IO3Q!%t51R!sG,TQ5U!#|++!#HC04gO!#|=&!%qz$2eQ!%pS,!%pE,!'H@$1Q!%o`$!%oU3f1Q!%oI%!%n:2!#|,14h!t>0!si%!td3lO3S:HQ13O3S:I!sN+f!'tk'3Q5`!t1,!tv/Q:HO2S:J!s7$1Q!%qo&f1!wq+2f1!#j:1!%qg$:H!#~G%!sQ$O!#j$46i!#Ll$5jQ6!u[+!u_<!#351!w04!uN-Q4m!uO,!u`&!%|P2!uY%!uN4Q4m!uO,Q4m!uP1f1!uO&4n!#lJA4mO2S:K!uW+!#g?&:K!u_/!ua5!%x|&5W!$,k$:L!xD=iO3S:M!$+g14j!uq2!vW4!s]$!&#X35!$}U,:MO!#kz@5!&86-S:!&#M%:OQ4j!v\/j!y-2:N!v]$MQ4k!v]CjO2S:!&#E?YO3S:!&#E;:!&#E7Q:Lf?!&6:3!v/$R!%4m>!|O%S!%4p?5pO3S:T!sJ$!%4W=6GO3S:U!%,q@!sK%V!x8B!sL%W!x83!%48=6dO3S:XO2S:Y!xO@6d!xO0!#tR%:Z!tw4!sw$[!xc-:[!#v#AdO3!xt$X!#>M&!sd$!x|@:[O2S:\!x|>!s|%!xy:\!xw/S:]!vH+!x6$f!&ld$pB112_!s+$`!s+$W!%3Z:1Mf!%g8-:^O3S:_!%3iC5!x6$!%|J?t!%|JD!s@$!%3Q&:!$l;&!%3C-:U!}sB6G!xJ0!#vo%:aQ:V!x6/V!}s3W!w}$!&/Y&!sS%!w}AVO2S:!&Y1>6!$vR=:!&Y11S:!$<1%!&&X86HO3Q5mf5Q1Lg01;GQ6GQ6HQ1[Q6KQ!%jiK6LQ!%j$+6MQ!%iF&S:d!%iI96QQ6RQ6SQ!%h@%!$29B63O3S:eO2S:f!%fo,7O!#s=069O2S:g!#Zg0S:h!#pw/6;!#pw3:i!#pw/!%w7/!sF$j!#f42!&T%:!&SC2!s+%A!&T3:!&S~74pO4O4S:k!&SoY!&SPb2SQ8z!}]%l!&SU3S:m!#Q\`!$aZ,1H!t7+n!#P8'o!#Qd`[!},$n!$aE':l!t$+p!#bSB!'LYF!%z9,!$V9&Q2]Q!'{^%2_Q2`O4S:qpB!&TX`!&T?$4vQ11Q4wQ!'5K%R!s+$!~Z'O!#c94!#]n=!s+$!#k1$fUQ!&TA/U!&TA&WO1fU!&TA5!#P[:!#]bB!~_W:fQ:hQ:iQ!}+$!v,&!&$1lY!&$106@O8S:rQ2]Q!w{H!#bQ-1f2Q6BO2Q6D!wA:;S:s!#b-%3fUO2!%~G,UfT!#Q-%!w%`f2O5O6Q5nQ!&9~'5nf!&8O,~2H!s{%~!u6$!$:#-!#C?&:_!$NY$9=Q!#;d'9>Q!#92'9?!sa5!$:b3Af@!$:b%W!s+$UO!#Rp$~Q5Xg01<fQ4i!$1A/GO1Q18fE!$1A3!s?$!$1A1EO2O3S:t!#:0EG!$1A'G!$1AEG!t@+!$1A&GO!$1A'EO1Q1c!s,%!$1AGEfE!$1A%E!$1A%CO4S:uQ:t!{l3JO!#?R$3Q1`fJ!#5\$v!$1A%IO2S:w!$1A/I!}e'Q5vfI!$17,I!$17-5v!$17+:xQ6MQ!#<LGrO3O2S:y!$1%;6{O3S:zO!$0t?5zO3S:{O2S:|!#<q2}!$0j>5|O3S:~!#=,3;0!$0Z5:~O2S;1!#=81;2!#=8=!#<8D!#:sD!#:6D!#9V,!&f3`Q!&dg&P!#7L0P!#7L&RO1fP!#7Ln!z^;:vQ:wQ!y_8:yQ:}Q;0Q!w@$Q!#7LC!#6a$!'r|HQ!#63,P!#63/PfO!#63g:f0O5!#Hu&<Q:R!&UJ%!#I'$Q!#HA24iO3!#^>-<Q:S!sX/5i!sX4lO!#K|&!#Pb6:^O3S;!sx'!#K;:1RQ:!$SE-;!%Jj/;!%Jj%;!%Jj3!t+%!%Jj-;6!#Po@:^!#Po$;!|t'!sd%!#Kp?;6O2S;!'CK>;4!#Kp<;!'CK1!#ao%<Q:T!vx/!#Wg2uO3!s:4tO3O3fCf1O1Q:cQ11Q:YQ:]!wC<6lO3S;!$/[&1Q!%xZ;!sN$9!ve/9!#TVAl!ve&8!ve'9!veE9O2S;!$-R%!%xZ,;:!v?5!uD8rO!y^C6!%v3/;!$jr%;;Q:z!uS-:z!uSB{O!%D#6!s=%!#7A$z!udD:zO2S;<!yK>!sv%!yK:<!v0/!uj@5z!uj0!'FZ%;=Q:{!uj/{!ujA5z!uj8!s=$:|!ubC{O2S;>!ub>!t,%!ub:>!u`2!xk75|O3S;!$tc&1Q!%ve':!%ve-:!%veB|!zu&?Q;1!uKC~O2S;@!uK%!%v],;@O!zm4!zN<0!wb0!'Eo%;A!}740!#oC,2Q:e!z_B3!z_93!z_,eO!z_DeO2S;B!w{>!sv%!w{:B!w{467!u+B6!u+96!u++67!u+D67O2S;!%ub>!sv%!u+:CO!z#C68O3S;DO!}'67!vK&7BQ6!#6'-6!#6'B8!z4&DQ:!&b7B69O2S;!%vY4;EO!z442Q6;!tH+9V!s|?>O2S;F!vT?=!vT>F!vT0!uY8W!xJ9WO3Q6Y!ujCXO2S;G!tl?W!tl>G!x@39[!x+7!#?U07!'4B-;!%p?/;I!tX%;IQ!$]O$!so&9\!xUA7FO3Q9]!ua@9\O2S;!%[O>;!%p@=;J!xs49^Q7b!&$Q&W!td$!u}'7e!u}F!%`9,!uz0!#tJ%;KQ!%p9$!sl&7f!uz+7h!u^>7fO2S;L!u^+3N!u@$S;M!uC,L!uC1pB012FfF!#AT%!&o747!&6T-;NO3!&fS?1RQ7!%YJ,O2S;O!&f`1;OO2Q1SQ7qQ7r!tw$!v:1s!v::P!%lT$;Qf3Q7{Q5sQ9q!#UG/bO1Q18f`!#UG3!s?$!xJ,\Q13f`O2O3S;R!#UGEb!#UG'b!#UGEb!t@+!#UG&bO!#UG'`O1Q1c!s,%!#UGG`f`!#UG%`!#UG%^O4Q;R!#Md2eO!z,%3Q!$zA&!#UA%dO!$y$0!s6$!v:%\!s6&S;Sfd!#UH,d!#UH-;S!$y$2eO2S;!#ju98R!$ue-8UO!#U#08XO2S;U!#Tk0!$\T0]!%SWF]O2S;V!#TQ0Q6AQ!&]b1kfj!&]b/!%/w6302z6pB2130i312H!s2%1!#O@:S;!$nC&!$Ov69qO2S;!$n@%;X!}Z,!v]%!zj-c!zj%a!zj4c!zj6a!zj%Y!zjFc!zj+c!zjFc!t@+!zj'c!zj,a!zj%a!zjLafa!zj&a!zj&_O4Q;Y!zj3f!zj/f!zj-e!zj2e!zD,Tfe!z`-e!z`0T!z`3fO2S;Z!z`:U!z`0X!z`+!yf0!zU4_!zU:!%eQ&!zB%!$Y/9!$cf1TQ!++m5!$Ef>!%X<18lf6!#rA-S;[!$En=!$EW2:1!sd/S;\!#s82!#ioC!#q5D!$^P'S;]!#p}e90!%SD12SQ!%M|%;^!t8+_!t8D!#qL9!+@cEWQ!$aiM!+RAE!t>?:6!%I}/!v^a\!u20!sr+:>!$b1o;!{_99!#51+!'qI-f6O3S;`Q11f8Q12f2!+?|$Q15!&]X$Q12f7Q9!&KU&!s]%f!%D;&M!$b4$!$a?M!$FbH!&^O;9IO2S;aO2!#dK$nO1!#BZ,8!'^a&Q;af7f:f;f>f<!%Bq%=!#9r@!#9l$!#9f@!s+$Hi322X5pB0132f0O1Q7|g01>FQ9qQ!#:/,1U!$zm3qO3S;bQ1WO2g01?cS;c!#:I-!%jP%;d!#G<%;b!#G'1!#E[,!t+6sO3S;e!#GT$!t#+sO2S;!+EH%;f!t#'e!t#4!#D%19t!#Ct,Q88!#]$'!tE5vO3!tB2v!yW&!s8+1RQ8!'m5-;gO!#Ip:g!#Ip3!+c1'!sQ21RQ8!'Z8-;hO!$@=$!tF1!$3O-;iO2S;jQ;M!#H9'!s}48EO3S;kfKO6!sq/;h!u%+;k!tp4g01@mQ;!#uI0h!#?<$f!#?<3h!#?</;ZO3S;l!#?5Eh!#?5'h!#?5Eh!t9+!#?5&h!#?5+f!#?5$f!#?5Kfff!#?5%f!#?5%dO4Q;l!#?52k!#?5-k!#?5,jO!#?50!s6$!#Fy,jO2S;mfj!#??,j!#??/m!#??2!+Gm%!#?<49N!#?<-9!'t5+!%;[/!%<jDq!#Lj,3S;n!#G3E;nO2!#G0Cqfp!#G0B!#4<F!vF'!#P\'!}v-!{P%!%?b-2Q;j!~E&RQ;j!#w{&!$oL,Q;o!#3i&!#QU&o!#3z0!t6,::!t%1!|4&:9O2S;p!t6,p!t67::!t62!s7%!#4111RQ8Q!#Q47Q8R!#4>'!uq59FO2!tk89F!t4+R!s;,GO2!tr7!st+GO2S;q!v73!s7$g01BG!tI0!#Y:0rQ8]O!{\%2Q!s4+5Q8]Q;!+zB%!#V;$MQ;!%;;,;sQ8_!sP&_Q;s!v879K!v88S;tQ9LO2S;uf0Q;uf0i331YpB0133f0O!}3$9LQ;tO2Q37!s~6!&k',O2S;!+|P+!|d$g01Bl!#Zi-NO2S;w!u8$!%~h,S;xg01DB!#Ym0!sq,!+k>,GQ4s!sY%yO!#NS0q!#6=$o!#6=3qO!#NS4o!}Y%z!#6DEq!#6D'q!#6DEq!t@+!#6D&q!#6D+o!#6D$o!#6DKofo!#6D%o!#6D%mO4S;{Q;z!#6G2t!#6G-t!vA%|!#6J%sO2S;}!#6M/!y<$!#6M,!sI$~fs!#6M,s!#6M/~!$+j+<!s['tO2S<1!#6S88dO2S<!#Nl-eO!%3t'h!$+01<3!#6YA!'?$-<4O3S<5!$+?3<6!#6_5<!+^r0!sN$7!#OPJ!$nl+!$nE6!$C&?2Q;[!#O433W!#N|-!&%G5;\!&%'I!$A;N!%{Z$<8!#N&&<9!#O<e<8!#O<'!%|\+<:!#O+Y!#LuE!+/@+3]!$n3eN!'+0+2P!$o2L!u5\!t<%8{!%RU$<;!t?+!sa?<;Q!+{_-!tn/I!y-[!+U0+GO3S<<!tWI<Q!'/Z/\!'/Z1!#Q@~0Q93Q;`!#8j0f2!#PS$Q15f4Q1Mf5f!#x[-!sL&Q1Mf7f4O2S<!#}y%<=!#Qe&!#6+&!#Q`&95Q3kO2!#QNE!#QHL;y!#Q+$|!#>_,<!t]$>!#<3-<!%EF-<?O2S<@Q<!,01'!#QO$<fXO<!#D3d!s+$HO3!#AC-;wO!s3-!+X7$!#9Z;;|Q;}Q<0Q!#8G4<2Q<3Q<6Q!#6`;!#6l=mQ3U!#_>N3V!%Be'9~!#_90!%CA0!%Bt$!%CJ+!#7M1:0!sC-8l!s1,n!%Cb-!#7=H!#6XD!#5xE!#\L?DQ2WQ!#^u'!sr`;^!#`{/!sr`90Q2Ng01E`S<AQ!$S0+3!#8s%!%#y$rO2O3S<B!t@g<BQ2WQ:D!#7_~!#7_,3u!#6-%C!#6-HC!#bT::5!#`J-!%CW~!%CNG!%C5$7!+xX&:!s/%5f:Q1UQ:Gf8!#Lq'UQ1R!+BP-f9O2!,:J$!#6p28f6O2S<D!#6p%D!%Cc$fA!#6WC!#6cT!%C@;f0Q3K!#6{,!#O]+<@!#OS7<?!#5Z,!#Kw+!#Dm$Q1W!#[=2<4O3Q<>!#7M3@fDfJfXOB!#7Qk2p!#NL'!,C%,!$~6$11000i341o!sq$!%}e$Di352AB!s]$5!%#D10!%$W3362P!tK$36!sX$!%hr$D!s^Cp!#cU'!tc01!tc'!#P947l!#TK87nO2!%b_+7xO!$&_5;PO2S<EQ;QO2S<FQ80O!#Oc0a!#Oc$_!#Oc3a!#Oc/9pO3S<G!#O\Ea!#O\'a!#O\Ea!t9+!#O\&a!#O\+_!#O\$_!#O\K_f_!#O\%_!#O\%]O4S<HQ<G!#=$2d!#O\-d!#?#$I!#O\%cO2S<J!#O\/cO!%_3'Cfc!#OR,c!#OR-9C!#OR,KQ;SQ!#OH8NO2S<L!#OH,RO!#OH'!#w61S<M!#w90!'Qy3S<N!#N}/!$#O/!sF$!'aG\!&DH,3I!#6rH!wh'2!%Hj$Q3J!#4I4f!$sX38WO3S<PQ1KfL!#`AfQ2nQ!{U$!s/$EQ;QQ!xu<<IQ<JQ!wv8<LQ<MQ<NQ!vb_!#un+6]!vbP3;!~%/:A!xF0!vi+!va';qf<!vYh!vGi1!%KRV:>!#wR/!#=zL!tC,:?Q12Q:Af3!vM7!#;[$f0Q8X!vV-;!$Wd/!#gLZ4Q2nQ7vQ7~!va~!vaE@!va,@!vaZBQ!%Md<!$:[,!#x]+XfD!vag!v_$yQ7}!v_m!s%&!#MJ&3s!$,WT5!#M'+!%i_0!$,TD5!#M5+!sa1!$,QO!$+|D!$+4D:F!y,,F!#Gh^!vy33cQ3e!#;F$!%cD$!,B5$!%9c&3Q1Rf4!%HE$!#F-Rf0!#E_$lO1Q;UQ<P!$FC28WO3f7f:f@!$eG/!#5O~!#5OG!}u<!#T6/Wf2!%R|$1!y<,!$3YP!%#O892!#MzA!#Pw,8w!#Pw$:6!%n2$!,:$,S<Q!yI+<Q!#N/`!v961S!%Zs%R!%Zs$!#MD'3yf4O!$/C'S!%B3%R!'f<$!sL,df5O2f6!#hs1!#LjAf0Q8[Q1WQ8Z!#8P,!#4w'f?O7!y^e!#XC&i374Hf!,{8$3!s~%!%Kl/!$&q3NO3fA!&4Z$3!$%m$n!&4ZG!&J9C!s+$p!sLHq!%LXAri382HP!tr$!xi%a!&6$GGO4!$]v3VO3f0O6!$s~3VO3!+7y$@!s>5!&7r&{!s+$|!v>H}!tpB!%N|%!$|&2!&:7%T!s+$Uf8!,a<1!$|f%!%Qg<i392I!xZ$3!|,%!tb%!,an%!v`$!s>%3f1f3f2f0!z<&!td%3!sT/o").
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
      ltac2:(KReplay.run1z (kr_t_ItMath ()) [] "#%+Up%1p%2p%3p'2g0000S10Q10g000NS11g000iS12g01FCg00DBS13p,2wlp,4rootO2S14g00C:!s<35O2S16f1O2g001cS17f1g00;ES18g00;bS19g00<@S1:g00<eS1;O1O1S1<!sl-=O2O2Q11Q12g00ATS1>f2Q15O2f1O2Q17f1Q1>g00@]S1?f2Q19Q!sn$2S1@!sN$O2O!u5$`Q17g001ES1A!s?$g00bAQ10Q18Q1<g00?SS1B!u=$!sf%C!sC$1Q12Q1Af4O2S1DQ17f4f0O2O2i201zpB0120S1Eg00aJ!sW$>Q1=!t/$S1FQ1Eg01H:!uH'!ss&Q1!st$Gg01IRS1Hg004`S1I!sf$4!si$6!u3%3S1Jg01K!s>%5g00EiQ1Ig003gS1Kg00JDQ10!u+%2S1Lg00JdS1MQ!s%Og00EJS1N!wF%OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[!si%\O3Q!uE$g00GRS1]Q1LO1S1^!wf$:!s%-!xb&_O1S1`O1S1aO1S1bO3S1cg00FmQ1K!v5$IQ1KO1Q1]!t#%O1!s?$Kg00H2!s9%Q1]f1!sI$f0O1!tP&Kf1f0O3g00HO!s1$2O3i211y!x$$1i221x!s1$2Q1LQ1^g004FS1d!sv$^O2Q1\Q1bQ!s7&bO2O<p,4HlenO4S1eQ!tt$KC!uV&f!xN'^O2S1gg00mjS1hQ1<Q!yq0iQ17!sN$<O2S1j!s\'!sI,!sF'CO2pB1000!s+%S1k!sR'!s`$lg00nRS1mg00nnS1n!t80f1O3pB0000i232Ha!u^$3S1oQ1lQ1m!sp'!t2/!sF$pQ!u%$!}=-qQ!ts'!s;+!tp'=!tp3r!t+'n!sj,!tX,!tR's!tR1=!tR3tg01KQS1u!{_%f7O3S1v!sU'5O2!s1'6O2S1w!tK'x!z2%QhS1yg00LjS1zO1g00RHS1{Q!s3&SdS1|Q10f!wS$}g00TBS1~!ym$g00T`S20g00UDS21!s;'UoS22g00VNS23Q23g00VnS24g00XVS25Q!sQ&Q22Q!sG$Q!sB$Y:S26!tc%YeS27!y]$AO2S28g00]>S29g00ZoS2:!sA$;O2S2;O4g00[RS2<O7S2=g00^IS2>Q23O1Q2=O8g00^k!tA,4O2S2?g00_Mf0f2Q1dg005[S2@g00=JS2AO!|3$!s6$`?f0f2O2Q2AO3dg00`k!td%f1O3O4S2Bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xJ$!uX%2Q1Af0O2S2C!s3&1O2S2D!xS-7f0Q14f9O2i287__arith!sw$8i296__sat2!s6$9i2:!s6%3!s6$:i2;!s6%4!s6$;i2<!s6%5!s6$<i2=!s6%6!s6$=i2>4cstr!s4$>i2?5Hlen0!s5$?Q!}|$Q1fQ1gQ1iQ1kQ1oQ1pQ1qQ1rQ1sQ1tQ1vQ!yr$Q1y!y[$Q!yc&Q1}Q!yO&Q20!xr7Q!y19Q!y+$Q!xt$ZHS2EQ2;O4Q!x_%FQ!xZ+FO8Q2?Q2B!wR%!wF%!w=%!w5-7!w5+G!s3&1!|_0!w2$5f:O!vo%8!vu%!vk%!va%!vW%!vM%!vE%!v<%O4Q1wg00afS2H!x9&6O2S2IQ17f6Q1FO2!v`I!~$'8O3S2JQ1xp-0!u3$!s%3g00LJS2KQ1zg00MVS2Lg00NBS2M!sD$1LBS2N!v\$!s7%0NkS2O!sc$VO2S2PQ!s4&UO2S2QO3S2R!s9'RO2S2SO3!sb%Q!sn&!sE+QO2S2T!sE<NO2S2UO3S2V!sH/g01LkS2W!sJ$bO2S2X!s?+MT!s-%N=!tz%\2S2YQ1_O1S2Zg01N^!s>%P=S2[!sg$!#@P&Q1;Q!s9&AO2O4O3O2S2\!tZ'WO2S2]O3!t{3!tI&Q!sP,OO2S2^!sP>TQ2T!sEA!so%PO2S2_!sPAU!sE%!s?2UQ!s^%!s$3g00Q<S2`O2!|h'O3Q!#7O+RhS2a!sg$!s+-!#7a$4O2S2bf2!s5&7O2S2cO4f7!sL05O2S2df7g00SFS2e!}>$O4S2fO4f1!s}'!s=%!sa2!{L$gf3!sE'O4O4O4!~LD!~cXQ29Q!#8O%:Q2Y!#AP,2hO1O2S2i!~{&!~x,!sxK2Y!sx$!su&jO2S2k!ss&O8!su,!u-e!u1&!t7&!#@x$2m!#5''n!t:amg00\WS2oQ!#5J%!|v$p!v54!t&W!vF+!w3&qQ2og01E`S2r!sA$kQ2iO3!t:h!vR%q!srkEQ!y1+S2s!suBg00X2S2t!t9Vr!vG,1`O2S2u!v1$!uC$!#:W&!siB;!t|$r!#5E$l9S2v!s=$u!x?'!#Nx'2wO3!w7/!vEF!uIWk!u3$u!t3&g00]eS2x!sX7f9O6S2y!wucw!|=-_O2!xq4=O8!s$3!#>:@i2@4__x2!s4$@i2A4__x3!s4$Ai2B4__x4!s4$Bi2C4__x5!s4$Ci2D4__x!sl%Di2E4__x7!s4$Ei2F4__p!#CS$F!#=::Q1D!#>K%3O2S2z!#?R$!s9&7O2S2{!#NS$f8Q1bO3S2|!s6,>f5!sJ%}O3!sY&9O2S2~!#@J%9O2S3!#T%'>f9f:O2f6!#UF$6Q1>Q1?f9!yG,f:!#U=$!sX%!sU&>!#JA%!sK%f9O2Q2~!#Kp-!s+P127!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$Ff0Q17f?Q1=O2Q1^!#A-%?Q16!#NZ,>f1f6f7f9f:f;f<f=p,3HM1OA!#C$Rg01O?Q1?f7!|Q-31!#W+$!#ByG2J!#F[\F!z}0!#F%D2GQ!#I|45f;!#EpT!uQM!{'-!uW2!#>--2O2f1!#>'+S32!usD!#3|9!#3J84O6!#5wG!#<='!x8&!#5\&S34!#>=Kv!sv'wO3S35Q29Q!sn+!wlC!#3S$!~]41f!}5$0f1!|y%2Q1?f1!};-2!#K80!|=-!{w$2Q16f?O2Q1=f?f=O4!x^SO5!~m%Q31!#UW%!#KAS9O3!#K>82KQ1zQ2L!#FU&T!s/'^!#FO%S36Q!#E|8!#Eq/!#Dx&2!s6'df4!#Dn-f1!z'&3O2S37!#D}E!#='E!x[%i!x[$!#@Z+!yU'8O3S39Q29!sU&33Q!s:%:!#?il38!srK!|@P7!|@I39!#>fL!#=6J2l!#=6'S3;!}+J!t\%!vv'!#=YH!||-A!#=A$!#=9$!#<m<2!#;G%4!#8=-<f!}K$>f1f!#;Q%7!#=3&3=Q11f7Q17f!sa'6!sa/>f4!#<,&!#;u+!#<[%4!#=C$6O2S3?!#`w0!#;gQ!~b'>f!#k]$f?O2f@!#;V+Q15!~x%8!#;R,:!#3&,!~|6i2G!#[,$7!s6$G!#34-i2H2H!#9J$HO4i2I2H1!s4$Ii2J2H!#[B$Ji2K1H!s1$KQ1Cg01OmO6Q!#oI%!#f1/3@p,2HCO6Q11Q2zQ17f3Q3@!#mt%QH!#m+$g01ReS3A!wr'1!sT$CQ17f0g002?S3!sz,O2S3C!#oB&1?cS3D!sB$f0O2S3Ef5!wJ%5g01S?S3Ff0!s\%O2i2L1k!y8$LO2Q!t=/!sw'Q3E!#Ag+!sa/!s\%!sZ7!#aT%6;S3G!#r'-f0O3Q2AO3S3H!sO&10g00B1S3I!sO3S3Jf8O3!tS,7!tS%7!tS0!u:%M1j!t\$MO2f!u678!sa%8!sa0!vr'D!#rZ$!vm0!sa'!ve&1O2f9!sj%9Q3Ff1!sL&!ur5!uO-Q3Jf<!u7/;!sh%;!u74!u2/!y%-!t_>4O2f<!su%<Q3Ff4!sL%g01TS!taB?!ta/>!sj%>!ta:!yH$Tmf5f1Q1HQ1J!#;kOO2S3KQ1GQ1x!~;%S3Lp-0!s%%Q1!s%:!#</2!#`,+Q2]Q2PO3S3M!s7'Q!#[l'!sS-3M!#\T&TO2S3N!sE6T!s:6^!#\z>^!#\z7^!#\z3!#=qG!#\p38O2S3O!#=w-f8Q2cO4f2!s9-!sl2d!#\?-f8!s='gf8!#\VQ!#Z7KaO2S3P!#:k'Q!#;j_3PQ2oQ!#Ym'S3R!#<a`;!su$!#@V$uQ2q!#Y[L!#?0O:O6S3S!tZBmQ2E!#GM,!tQ\n!tT;;O6!#[8hq!vCb!#[0J2ZO2S3T!w^$!yh$m!#[0Hm!#[0'!#Et%3T!#Et%q!#Zs~!y[&9Q3T!tv+!wP9<!wPe!#D[-h!#D[,U!s}+34!#ZnR!#D;?D!s+$Ei2N4__x8!s4$N!#DU$i2O4__p!#8N$Oi2P4__p!#[N$P!#7bE{Q!#Z<'2Q!#Z3$1f;Q17f9!#DJ$!#9q%1Af:O2f=!#E5':!sA,>f:f;!#:~-!#E@$:!#E@-Vf;!#=[,2!sX&AO!#EP/:O2S3W!tK%:!#EI?!#ZPlN!#Ey$!s+$O!s+$P!#Zb$G!#Zb%7fFQ3@!tw%!#=d&>O2fFO2Q1^fFQ15fG!#Z~/Q3Ff>O1Q14f6f7f8f9fBfCfDfE!#FZ%D!#FZ,!#R^G!#E}$!$-U$2@Q!#C'15!#C'%Q2HQ11Q!#wE&!#?u4!sc76!#Ch'X!#?\,I!sJ3S3Yf?O3S3Z!#@g16O2S3[!#?~/6!#F`&\O2S3]O2f2Q2HQ3XQ3]f0!s1$ZQ3\g01>Ff6f!y{->Q3Y!#U7$3[!z$%3[!yd%!s?$!#ut+5!yc/!s^$!u$17O3S3^!sq&!tx&7O2S3_!s}&_!s}'^!s}4!uz98O3fAO3!#L9&!sE39O3!t<19!sq%7!s7+!|?$!tB%!sa1:O3!tR4g01VKf;f7!xK$12Q3Ff;O1!sg9;!sg6!#C~G3KQ!#Cg&Q!#C^DSQ36!#Af3S3`!#X\H!s6&4Q2g!#X\%!s?13!#A\+6!#AEn!#:$$;Q33O3S3a!#vl0j!#4K$b!#<B}3b!#rS/S3c!#:7:8O6S3d!#Z3h!#ao+e!uK[y!t7Bq!#>#38!#>#$!w0%f!#>&K!#YZJ3a!uQ$!t#+8S3g!#<JkF!#<-$!#;u<2Q1>!#d0$!#TK$1Q12f6f5O2f7O2Q!#Y`$:!#RN$!#;F$5!#dO,!#Y]5!#R|$Q3?!#c^$f6O!#dt'S3h!#:|c!#:p%!#Yq'M!#Yq$L!tD$fLQ3FfDO1!#4_,DO2fL!#nc,MQ15!#3p2DO3f:f?fIfJ!#:i%=!#:iRQ17!#6=5<!#6=&!vY%E!#4~v!#4XDb!#4FCg!#4Af!$#Y'!#4,%iQ29!{>,!}fZ3d!}fG3!#~o'3j!}PFe!#5hwa!$%=1!#|K-!~1~!~15f5!z-$@!#o>&!#dY%5!}B%!~2%!|M&3f4!~H%f:O2Q!}Vq7fM!{^&N!{^6!}X,EO2fMO2Q3FfE!}W%!#EH+!|]1E!|]$fNf9f@fJfK!}cafF!}R-!t93=!#?cx1!#\F:!$<>'SO2S3k!#[I+!$<D/Q!$<?%9Q1`!|s%l!$9E+3N!#[b,!s?0k!#[^\2cf7!#Z|,!s2/!#A:'bf7!#A5237f7Q2f!#3[F!#Z]D!#Z0b!#s'&2iO3S3!#Tx,35!s:&n!#3E'o!t9f2;!s}&p!#?233!#z^%q!sH&r!tG+s!tG`3pQ29Q!#Cxb3cQ!$21Gs!t-[S!#7sGr!#BBLU!#BBH!#tv%!#F++tO8S3u!#Wqt!#7HH0Q2I!#WD%7Q1bO3!#4?%3f!#4>&@f!#3x%!s>&6!s>%3<!#7j$S3!$UN$>f4f7!#m&&!#W#%9!#WY%30Q11f?!#lX$!#7-$8!#CA,!$3#&!#W?%Q3V!#W@~!#W@,!#CH2O!#CH$N!#CH$NQ3FfF!#6s$^!#8q'FO2fNQ15!#CN,O!#7X2FO3!#W>'<fAfKfL!#8n%B!#8nV!t+2>O3Q1?fG!v`,!#8^N!xs91!#8[:!#83&!$Dj'O2!#n>0!#8y$[O2!s1'ZO2O3S3w!s6'XO2S3x!#nP4wQ2Q!#mu2!t<%<!t2+3w!#o36!$M[/!sE?!tO%YO2!#:/'!tO/!#:5&3xQ!tn7!sE-!$O/>3k!tRAU!t'+!s?4!#pP$!s$5!#;_R3O!#oF-!s20!#;_,8!#;_5!#p0'd!#pk%!#;l~!#;lK33Q2EQ35!#5y'y!t?D!#8UC!#<<a!#J`%r!#:sJ!#WVBE!srkm!#<[i!#KsF!#<[[!#>nE!#Ks,!#=,En!#=,4!#<14!#<7o!}j$!#668!#lO$7f3Q1@O2Q3vQ17Q2}!#;k%7!#K&%!#;@$3>f8!#<<%!s7&1!#cN&2Q1>f8f:!#lU&1Q12f=!#la'f>!#<t'A!sG,!#m1$=!$Gx&7f>!s{$Vf=O!#X]3!#k2%<Q1?f=!#93-!#<Z[!#<l`Nf0Q1^Q3FfGO1!#<N'GO2fO!#<N/!#;F2GO3fP!#<N'!$Hn%fBfLfM!#llZQ17fH!#N95?!#N9-!#<TV!$FP1!$F4D!#5BEt!#E?Lo!$E/-!{rI!u0'7f1Q1?f0!uv1!s<$@O!#l0%f2f3O3!xq;f0fQ!vo3HO3f8f9!$E6/!wb;!$9$/!s+$!$8[$I!s+$J!s+$Ki2Q2NS!s2$Qi2R1!}v%Ri2S1!~/%S!$yN$n20010!s#$12!s/&!sh%f!#i{%i2T2HL!s:$TO4i2U3Hjt!si$Ui2V2H!$5e$V!su?012K!s+$M!sL7122000i2W1e!t4$Wi2X3H!$o^%Xi2Y1!uh%Yi2Z2H!tI%Zi2[2HP!s2$[i2\1!s=%\i2]1!s<%]o").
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
