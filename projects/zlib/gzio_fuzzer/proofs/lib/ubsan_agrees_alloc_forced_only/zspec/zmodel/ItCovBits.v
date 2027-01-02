(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ItCovBits.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 68 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import Prog ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ItCovBits () := KReplay.lz_vm "##lTI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s~,4Init5Logic2eq00!s@29Datatypes4bool!tB>7testbitK!sgA2!tI83and!uF@!s}C1!sb<3div!sC=pow!vH@2!sD=8positive!sKI3!tS=add!sC<>pow_pos_nonnegK!x#;!xA94True!vw>:pow!t$&C4!sJ&9micromega9SatDivModCZ_div!sP&!sW'!xx<div_modC!xX8not!v$=mul!sC<6modulo!sF<=mod!vH$bound!sMAneg!sM25!uh$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!za=list01I!w$5:ZM!s1';!tv%Proof!}=?!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_s!zI$!sX@=!sX0C!xO<4find!y4@2!xnF8!vFI3!w8E2!vi<6option!t^8!sk23!#3Q78eq_ind_r!~J<4pre!~h=3sub!tJE4!v%I!#9w<4ones!#7$<ones_equiv!u[86!u[%!sf<9bits_inj'C!zr<andb!u|=le!sC?t!sC=8ltb_spec!~A<8BoolSpec!#9y=6eq_d!sj46Specif7sum!#?^A8le!tT%!{=F3!sJF:!sJF2!#4cA!|qG1!}[@!txG7!#>175False!#84G5!vs<A!#<:$w2_!yu$low!sQ<B!sQ1high!sR<<!#DR%_!{y$!to5!#?W/mod!#?W0!#<NA!w;7!#<N:2!~3D5Psatz06!sOK!#5><3nat!sEC1!u2N1!taK4!#53=3Pol01!#Fy?3!#FTF!#<bE5!sIE7!tW>N02!#5S<pow_add_r!#G>73and!#7?=Amul!{KJ>!zw'unique!#6-<b2z!#:J;tran!#8W39!sa%Def!#MY+C5!v++!u|&6!sI'3ad!#G~87f_equa!#Ge<=div!ud,!sM<4succ!u~Esucc!#<g==!vy0I!{b@0!uF3Peano2ltI!s>9!#L>>6of_natC:9OSSVerify6!|D$s4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only5zspec6zmodel9ItCovBitsBexists_first_clear!#SV9x00!tY~its;it_rev_incr!t8~its3brv!#7X5;ZifyClasses7rew_iff!sMB9and_morph!sOB5mkre!{744Znat5Nat2Z6inj_lt!sHDe!sH>9i!#Sa&!wp~its;brv_!~>'!t8~ts?shift_down_f!#Di>6to!|;$!wLA;!xD&_re!#Y>=max!#5N8!s`%fl!xZEapp!sK68ZifyInst@!~9%_!u'%_eq!t[<8max!#En6!}L&or!#ASG6!wl~its=it_!wo,!vw=eq!#HO<4la!xM>8eq!#HmA7reflect!#4T~Bits9succ!#9m$!#CI;xor!u_=<compare!uEA;C!sL%!#K7A7!ss&!sn<:!sG%ison!#:;4!#NS'sym!}~~its?!#<Z&lt_pow2!xWA!|r04Bool!s'$<xorb_false_!#8p~its@!t~'ad!#J/$!#E~J5!sOK7!u7~its@!#7I,!#L6@9land_!#U-?6!~;$!#Bm<:!sF%_1_l".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Local Open Scope Z_scope.


Fixpoint write_bits (n : nat) (v : Z) : list bool :=
  match n with
  | O => []
  | S k => Z.odd v :: write_bits k (v / 2)
  end.

Lemma write_bits_length : forall n v, (length (write_bits n v) = n)%nat.
Proof.
  induction n as [|n IH]; intro v; cbn [write_bits length]; [reflexivity|].
  now rewrite IH.
Qed.

Lemma write_bits_testbit : forall n v,
  write_bits n v = map (fun i => Z.testbit v (Z.of_nat i)) (seq 0 n).
Proof.
  induction n as [|n IH]; intro v; [reflexivity|].
  assert (Htail : write_bits n (v / 2)
                  = map (fun i : nat => Z.testbit v (Z.of_nat i)) (seq 1 n)).
  { rewrite IH, <- seq_shift, map_map. apply map_ext; intro i.
    rewrite Nat2Z.inj_succ. apply Z.div2_bits. lia. }
  cbn [write_bits seq map]. rewrite Htail. reflexivity.
Qed.

Fixpoint code_bits (v : Z) (w : nat) : list bool :=
  match w with
  | O => []
  | S k => Z.testbit v (Z.of_nat k) :: code_bits v k
  end.




Fixpoint it_shift_down (n : nat) (huff incr : Z) : Z :=
  match n with
  | O => incr
  | S k => if Z.eqb (Z.land huff incr) 0 then incr
           else it_shift_down k huff (Z.shiftr incr 1)
  end.

Definition it_rev_incr (huff len : Z) : Z :=
  let incr := it_shift_down 17%nat huff (Z.shiftl 1 (len - 1)) in
  if Z.eqb incr 0 then 0 else Z.land huff (incr - 1) + incr.



Fixpoint bits_val (l : list bool) : Z :=
  match l with
  | [] => 0
  | b :: r => (if b then 1 else 0) + 2 * bits_val r
  end.

Lemma bits_val_nonneg : forall l, 0 <= bits_val l.
Proof. induction l as [|b l IH]; cbn [bits_val]; [lia | destruct b; lia]. Qed.

Lemma bits_val_bound : forall l, bits_val l < 2 ^ Z.of_nat (length l).
Proof.
  induction l as [|b l IH]; cbn [bits_val length]; [cbn; lia|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  destruct b; lia.
Qed.

Lemma bits_val_app : forall l1 l2,
  bits_val (l1 ++ l2) = bits_val l1 + 2 ^ Z.of_nat (length l1) * bits_val l2.
Proof.
  induction l1 as [|b l1 IH]; intro l2; cbn [app bits_val length].
  - change (Z.of_nat 0) with 0%Z. rewrite Z.pow_0_r. lia.
  - rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Lemma bits_val_repeat_false : forall n, bits_val (repeat false n) = 0.
Proof. induction n as [|n IH]; cbn [repeat bits_val]; lia. Qed.

Lemma rev_repeat_false : forall n, rev (repeat false n) = repeat false n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  cbn [repeat rev]. rewrite IH. symmetry. apply repeat_cons.
Qed.

Lemma write_bits_bits_val : forall l, write_bits (length l) (bits_val l) = l.
Proof.
  induction l as [|b l IH]; [reflexivity|].
  cbn [length write_bits bits_val].
  assert (Hodd : Z.odd ((if b then 1 else 0) + 2 * bits_val l) = b).
  { rewrite Z.odd_add_mul_2. destruct b; reflexivity. }
  assert (Hdiv : ((if b then 1 else 0) + 2 * bits_val l) / 2 = bits_val l).
  { replace ((if b then 1 else 0) + 2 * bits_val l)
      with (bits_val l * 2 + (if b then 1 else 0)) by lia.
    rewrite Z.div_add_l by lia. destruct b; cbn; lia. }
  rewrite Hodd, Hdiv, IH. reflexivity.
Qed.

Lemma bits_val_write_bits : forall n v,
  0 <= v < 2 ^ Z.of_nat n -> bits_val (write_bits n v) = v.
Proof.
  induction n as [|n IH]; intros v Hv.
  - cbn in *. lia.
  - cbn [write_bits bits_val].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hv by lia.
    rewrite IH by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Hm : v mod 2 = if Z.odd v then 1 else 0).
    { destruct (Z.odd v) eqn:E.
      - apply Z.odd_spec in E as [k ->].
        replace (2 * k + 1) with (1 + k * 2) by lia. rewrite Z_mod_plus_full. reflexivity.
      - assert (Hev : Z.even v = true) by (rewrite <- Z.negb_odd, E; reflexivity).
        apply Z.even_spec in Hev as [k ->].
        replace (2 * k) with (k * 2) by lia. rewrite Z_mod_mult. reflexivity. }
    pose proof (Z.div_mod v 2 ltac:(lia)) as Hdm. lia.
Qed.


Definition brv (w : nat) (v : Z) : Z := bits_val (rev (write_bits w v)).

Lemma brv_nonneg : forall w v, 0 <= brv w v.
Proof. intros. apply bits_val_nonneg. Qed.

Lemma brv_bound : forall w v, brv w v < 2 ^ Z.of_nat w.
Proof.
  intros w v. unfold brv.
  pose proof (bits_val_bound (rev (write_bits w v))) as H.
  rewrite length_rev, write_bits_length in H. exact H.
Qed.

Lemma brv_range : forall w v, 0 <= brv w v < 2 ^ Z.of_nat w.
Proof. intros. split; [apply brv_nonneg | apply brv_bound]. Qed.

Lemma write_bits_brv : forall w v, write_bits w (brv w v) = rev (write_bits w v).
Proof.
  intros w v. unfold brv.
  pose proof (write_bits_bits_val (rev (write_bits w v))) as H.
  rewrite length_rev, write_bits_length in H. exact H.
Qed.

Lemma bits_val_testbit : forall l j,
  0 <= j -> Z.testbit (bits_val l) j = nth (Z.to_nat j) l false.
Proof.
  induction l as [|b l IH]; intros j Hj.
  - cbn [bits_val]. rewrite Z.bits_0. now destruct (Z.to_nat j).
  - cbn [bits_val].
    replace ((if b then 1 else 0) + 2 * bits_val l)
      with (2 * bits_val l + Z.b2z b) by (destruct b; cbn [Z.b2z]; lia).
    destruct (Z.eq_dec j 0) as [->|Hne].
    + cbn [Z.to_nat nth]. now rewrite Z.testbit_0_r.
    + replace j with (Z.succ (j - 1)) by lia.
      rewrite Z.testbit_succ_r by lia.
      rewrite IH by lia.
      replace (Z.to_nat (Z.succ (j - 1))) with (S (Z.to_nat (j - 1))) by lia.
      reflexivity.
Qed.

Lemma nth_write_bits : forall w x k,
  (k < w)%nat -> nth k (write_bits w x) false = Z.testbit x (Z.of_nat k).
Proof.
  intros w x k Hk. rewrite write_bits_testbit.
  rewrite (nth_indep _ false (Z.testbit x (Z.of_nat 0)))
    by (rewrite length_map, length_seq; lia).
  rewrite (map_nth (fun i : nat => Z.testbit x (Z.of_nat i)) (seq 0 w) 0%nat k).
  now rewrite seq_nth by lia.
Qed.

Lemma brv_testbit : forall w v j,
  (0 <= j < Z.of_nat w)%Z -> Z.testbit (brv w v) j = Z.testbit v (Z.of_nat w - 1 - j).
Proof.
  intros w v j Hj. unfold brv.
  rewrite bits_val_testbit by lia.
  rewrite rev_nth by (rewrite write_bits_length; lia).
  rewrite write_bits_length.
  rewrite nth_write_bits by lia. f_equal. lia.
Qed.

Lemma brv_testbit_high : forall w v j,
  (Z.of_nat w <= j)%Z -> Z.testbit (brv w v) j = false.
Proof.
  intros w v j Hj.
  pose proof (brv_range w v) as Hr.
  rewrite <- (Z.mod_small (brv w v) (2 ^ Z.of_nat w)) by lia.
  apply Z.mod_pow2_bits_high. lia.
Qed.


Lemma write_bits_mul_pow2 : forall k w v,
  write_bits (k + w) (2 ^ Z.of_nat k * v) = repeat false k ++ write_bits w v.
Proof.
  induction k as [|k IH]; intros w v.
  - cbn [repeat app Nat.add]. change (Z.of_nat 0) with 0%Z.
    rewrite Z.pow_0_r, Z.mul_1_l. reflexivity.
  - cbn [repeat app]. replace (S k + w)%nat with (S (k + w))%nat by lia.
    cbn [write_bits]. f_equal.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      rewrite <- Z.mul_assoc, Z.odd_mul. reflexivity.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      rewrite <- Z.mul_assoc, Z.mul_comm, Z.div_mul by lia.
      apply IH.
Qed.

Lemma brv_shift : forall k w v, brv (k + w) (2 ^ Z.of_nat k * v) = brv w v.
Proof.
  intros k w v. unfold brv.
  rewrite write_bits_mul_pow2, rev_app_distr, bits_val_app.
  rewrite rev_repeat_false, bits_val_repeat_false. lia.
Qed.



Lemma land_pow2 : forall a m, 0 <= m ->
  Z.land a (2 ^ m) = if Z.testbit a m then 2 ^ m else 0.
Proof.
  intros a m Hm. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, (Z.pow2_bits_eqb m n) by lia.
  destruct (Z.testbit a m) eqn:Ea.
  - rewrite (Z.pow2_bits_eqb m n) by lia.
    destruct (Z.eqb_spec m n) as [->|Hne]; [now rewrite Ea | now rewrite andb_false_r].
  - rewrite Z.bits_0.
    destruct (Z.eqb_spec m n) as [->|Hne]; [now rewrite Ea, andb_false_l | now rewrite andb_false_r].
Qed.

Lemma shiftr_pow2_1 : forall m, 0 < m -> Z.shiftr (2 ^ m) 1 = 2 ^ (m - 1).
Proof.
  intros m Hm. rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 1) with 2 by reflexivity.
  replace (2 ^ m) with (2 ^ (m - 1) * 2)
    by (rewrite Z.mul_comm, <- (Z.pow_succ_r 2 (m-1)) by lia; f_equal; lia).
  rewrite Z.div_mul by lia. reflexivity.
Qed.

Lemma shiftr_1_1 : Z.shiftr 1 1 = 0.
Proof. reflexivity. Qed.

Lemma shift_down_find : forall (d f : nat) (huff m k : Z),
  0 <= k <= m -> m - k = Z.of_nat d -> (d < f)%nat ->
  Z.testbit huff k = false ->
  (forall j, k < j <= m -> Z.testbit huff j = true) ->
  it_shift_down f huff (2 ^ m) = 2 ^ k.
Proof.
  induction d as [|d IH]; intros f huff m k Hkm Hd Hf Hk Hj.
  -
    assert (m = k) by lia. subst m.
    destruct f as [|f]; [lia|]. cbn [it_shift_down].
    rewrite land_pow2 by lia. rewrite Hk. cbn. reflexivity.
  - destruct f as [|f]; [lia|]. cbn [it_shift_down].
    assert (Hmk : k < m) by lia.
    rewrite land_pow2 by lia.
    rewrite (Hj m) by lia.
    destruct (Z.eqb_spec (2 ^ m) 0) as [Hz|_].
    { exfalso. pose proof (Z.pow_pos_nonneg 2 m ltac:(lia) ltac:(lia)). lia. }
    rewrite shiftr_pow2_1 by lia.
    apply (IH f huff (m - 1) k); try lia; auto.
    intros j Hj'. apply Hj. lia.
Qed.

Lemma shift_down_all : forall (d f : nat) (huff m : Z),
  0 <= m -> m = Z.of_nat d -> (S d < f)%nat ->
  (forall j, 0 <= j <= m -> Z.testbit huff j = true) ->
  it_shift_down f huff (2 ^ m) = 0.
Proof.
  induction d as [|d IH]; intros f huff m Hm Hd Hf Hj.
  - change (Z.of_nat 0) with 0 in Hd. subst m.
    destruct f as [|f]; [lia|]. cbn [it_shift_down].
    rewrite land_pow2 by lia. rewrite (Hj 0) by lia.
    change (2 ^ 0) with 1. cbn [Z.eqb].
    destruct f as [|f]; [lia|]. cbn [it_shift_down].
    rewrite shiftr_1_1, Z.land_0_r. reflexivity.
  - destruct f as [|f]; [lia|]. cbn [it_shift_down].
    rewrite land_pow2 by lia. rewrite (Hj m) by lia.
    destruct (Z.eqb_spec (2 ^ m) 0) as [Hz|_].
    { exfalso. pose proof (Z.pow_pos_nonneg 2 m ltac:(lia) ltac:(lia)). lia. }
    rewrite shiftr_pow2_1 by lia.
    apply (IH f huff (m - 1)); try lia.
    intros j Hj'. apply Hj. lia.
Qed.


Lemma least_false : forall (n : nat) (P : nat -> bool),
  (exists j, (j < n)%nat /\ P j = false) ->
  exists t, (t < n)%nat /\ P t = false /\ (forall j, (j < t)%nat -> P j = true).
Proof.
  induction n as [|n IH]; intros P (j & Hj & HP); [lia|].
  destruct (P 0%nat) eqn:E0.
  - destruct j as [|j]; [congruence|].
    assert (Hpre : exists i, (i < n)%nat /\ (fun i => P (S i)) i = false).
    { exists j. split; [lia | exact HP]. }
    destruct (IH (fun i => P (S i)) Hpre) as (t & Ht & Hf & Hl).
    exists (S t). split; [lia|]. split; [exact Hf|].
    intros [|i] Hi; [exact E0 | apply (Hl i); lia].
  - exists 0%nat. split; [lia|]. split; [exact E0 | intros; lia].
Qed.

Lemma all_ones_eq : forall (w : nat) (C : Z),
  0 <= C < 2 ^ Z.of_nat w ->
  (forall j, 0 <= j < Z.of_nat w -> Z.testbit C j = true) ->
  C = 2 ^ Z.of_nat w - 1.
Proof.
  intros w C HC Hall.
  replace (2 ^ Z.of_nat w - 1) with (Z.ones (Z.of_nat w))
    by (rewrite Z.ones_equiv; lia).
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.testbit_ones by lia.
  destruct (Z.ltb_spec n (Z.of_nat w)) as [Hlt|Hge].
  - rewrite Hall by lia. destruct (Z.leb_spec 0 n); [reflexivity|lia].
  - rewrite <- (Z.mod_small C (2 ^ Z.of_nat w)) by lia.
    rewrite Z.mod_pow2_bits_high by lia.
    destruct (Z.leb_spec 0 n); destruct (Z.ltb_spec n (Z.of_nat w)); cbn; lia.
Qed.

Lemma all_or_clear : forall (w : nat) (C : Z),
  (forall j, 0 <= j < Z.of_nat w -> Z.testbit C j = true)
  \/ (exists j, (j < w)%nat /\ Z.testbit C (Z.of_nat j) = false).
Proof.
  induction w as [|w IH]; intro C.
  - left. intros j Hj. cbn in Hj. lia.
  - destruct (IH C) as [Hall | (j & Hj & Hf)].
    + destruct (Z.testbit C (Z.of_nat w)) eqn:E.
      * left. intros j Hj. rewrite Nat2Z.inj_succ in Hj.
        destruct (Z.eq_dec j (Z.of_nat w)) as [->|Hne]; [exact E | apply Hall; lia].
      * right. exists w. split; [lia | exact E].
    + right. exists j. split; [lia | exact Hf].
Qed.

Lemma exists_first_clear : forall (w : nat) (C : Z),
  0 <= C < 2 ^ Z.of_nat w - 1 ->
  exists t, (0 <= t < Z.of_nat w)%Z /\ Z.testbit C t = false
            /\ forall j, 0 <= j < t -> Z.testbit C j = true.
Proof.
  intros w C HC.
  assert (Hex : exists j, (j < w)%nat /\ Z.testbit C (Z.of_nat j) = false).
  { destruct (all_or_clear w C) as [H|H]; [|exact H].
    exfalso. pose proof (all_ones_eq w C ltac:(lia) H). lia. }
  destruct (least_false w (fun j => Z.testbit C (Z.of_nat j)) Hex)
    as (t & Ht & Hf & Hl).
  exists (Z.of_nat t). split; [lia|]. split; [exact Hf|].
  intros j Hj. replace j with (Z.of_nat (Z.to_nat j)) by lia.
  apply Hl. lia.
Qed.


Lemma succ_bits : forall C t,
  0 <= t -> 0 <= C ->
  Z.testbit C t = false ->
  (forall j, 0 <= j < t -> Z.testbit C j = true) ->
  (forall m, 0 <= m < t -> Z.testbit (C + 1) m = false)
  /\ Z.testbit (C + 1) t = true
  /\ (forall m, t < m -> Z.testbit (C + 1) m = Z.testbit C m).
Proof.
  ltac2:(KReplay.run1z (kr_t_ItCovBits ()) [] "#'+^p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10Q10g000NS11g000jS12f0O2S13Q11Q12f2O2S14g001HS15g001bS16g002BS17f3f2O2g002cS18O3!su%3CS19Q13g003^S1:f0f4O2O2Q15Q16Q17f6f1!s]$4:S1;O3pB1000i201jpB1120g004ZS1<f5g0057S1=g005TS1>g0062S1?g006WS1@O1O1S1Ag007<S1Bf4Q1>Q!s=$2!tA%0g007YS1CQ1AQ1Bf5!sG,S1Dg008AS1EQ10Q1<f6Q1=!sN$DO2S1FO2S1G!u-&0f0Q1GO3S1HeS1IQ1HQ!sz+6!sz/JO2S1KQ1:Q12Q1AO2S1L!vk%Q1Bf7!sQ/MO2!sN'!tE%Bf8!sF/NO2S1OO2!v>%!s+%S1P!st'!t&$Qg008[S1Rg0097S1S!so&9!so/Tf1O3pB0!w+$12HapB0121S1UQ1QQ1R!sx'!tT%TO2S1V!tE-!sQ$Wg009[S1Xf9Q1Of6O3S1Y!s_'OO2!s1'<f:Q1VO2S1Z!si'S1[g00:LS1\!sC+]g00:mS1^!v|%Q1VQ12O3O1!w4&;Q1Bg00;FS1_!v=,:!uL/`O2S1aQ1<f;Q1aO!zH%;cS1b!s7&S1cO2!yu'S1dg00<CS1e!sE+f!wE'!s4$gQ19!u<'bf<!tD,;!tD/hO2S1iO2S1j!x,&jQ1iO2!uc,kg00<jS1lf<!s@$S1m!sN$iQ1!zQ$9!s4$!t''<!t'/nO2S1oQ1bf=Q1oO2S1p!vx&p!sc$!t3,qg00=QS1r!sP+s!vh'o!vh$S1t!s7'<f>!t>,=!t>/uO2S1vO2S1w!s[$!t+'xg00>7S1yf>Q!sF%z!ss'v!t+&{!s7'bf?!t+,>!t+/|O2S1}O2S1~f?!t'+2!t`$?Q!s@$21!sj&@!sj,?!sj-22O2S23O2S24!~'%>]S25g00?=S26O1g00?iS27Q!s3&@IS28Q10!s3%gS29!s3'AES2:g00AiS2;!s;'BTS2<g00C3S2=Q2=g00CSS2>g00D3S2?!tB%D^S2@!tw$!t]$Ag00EAS2BQ!s<&AO2S2CO4g00EhS2DO7g00FHQ!t6&Q2>O2S2Eg00Fjf0f2Q1EQ16Q1;!#5k&g00G\f0f!y6$;O3dg00HH!t@%f1O3O4S2Fi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q1Lf0i257__arith!s<$5S2Gi261r!s4$6i272q0!s2$7i282H3!s2$8i292H2!s2$9i2:2H1!s2$:i2;2H!sV%;i2<1H!s1$<i2=6__sat!sA%=i2>!s6%!s]%>i2?!s6%!sy%?i2@5heq_q!s5$@Q!#6N%KQ1PQ1UQ1WQ1YQ1[Q1]Q1dQ1fQ1kQ1mQ1qQ1sQ1xQ1zQ20Q!yR%!y-$!s/$5!xr$Q!xz,HgS2HQ10f!y`$IQ!xz,IES2J!we,<Q!xk$Q2>Q2:!s=9?!t1$Ag00IiS2Kg00JPS2L!tJ$@O2S2MO4Q2DO7S2Ng00K3S2OQ2=O1!sxCQ!ss$KUS2P!s7$M!yk'!{j,QO3S2R!t-+SO8Q2EQ2F!xw%!xk%!xb%i2A4__x1pB012AS2T!sp$3!#9v+1!s~/U!#82/AS2Vf0fAf@O!sz%5!y:%!y4%!y-%!y$%!xz%!xt%!xo%!xe%!x[%!xQ%!xH%O4!#6`&FO2g00L8S2W!|b%LV!~P%f6O2S2XO!~g%!#<X$g00M4S2Y!sH&7O2!u,/ZO3i2B1z!u[$BQ!#=T'7!#3I&JO2S2[O2S2\!#=T'1Q2\O3S2]eQ2]!#=Q&MO2Q!#=4+N!#<}+V!#<c0!#;l&!#<K$`!#<<+!#<6$!#<30a!#<$0!t:%f9!t9-f:O2S2^!#>:-f;O2S2_!tE=f<!tDA!sk$<O2S2`!tN3Xf<Q1if9O!xv+iO2S2a!#=H+!#99$!s^'Q1\!s8&Q1^Q1t!#=&'>Q1BQ1_Q1vQ1wO2Q1b!#8m&2b!#<W+Q1e!s=&!uW'v!#;<%!t=%~O2S2c!sB$~Q1}!tF/l!#8e%!sC$}!#;u-23Q24!#;Q$24!#;Q/Q1rf@Q23!xX'Q23!#:@$2d!#;F+A!#9T+@!ya/eO2S2fO2S2g!#;F,Q1yfAQ2f!sy,f!sy&h!#;;+B!sy,A!sy/!vz$jO2S2kfB!sx,<fBQ!s=%l!sg&C!sg,B!sg/mO2S2nO2S2oQ10f5f=O1!u|$3Q1:f0!s\,C!s\/pO2S2q!#Fr$Lf;f0fDO2i2C1!#Cr$C!z;$!z--EO2S2rO2S2s!y>$C!t1$4Q1:f!#Ee,E!t1/tO2S2u!v3,!}U'FO2S2v!sP/wQ2wO3f1!{U&4O2S2xQ1:f5!t%,H!sW,O2S2yO2!#7k5Q!#7\+!#6F?g00MQS2z!#6@&QO3S2{g00N4S2|Q2{!#6;%!#66:!#6-$!#40'Q2Yf!#7$/}Q2}!x:$12A!wI'fJO2S2~O1!#6'&012:!s+$;f1f0O2n20010!s#$12!s/&!#5s,!#69$!#6]Yi2D!#<@$!u7%Di2E!s6%4!s6$E!s+$@g00N[S30f!#;V$O9f6O1O6!u[&!s>%Q2YQ2X!uc-31O3g00O]S32!sM&7!#7D,Q1bf9Q1OO2f0O3!#7&$g00P9Q1bf8!xN'MO2S33O2S34!sg/3Q2W!#@}$P\S35g00Q:S36!#@t$2g00QWS37f1f9!{0%!ty%6Q17Q1cf2!tB%i2F1b!tG$Fg00R4S38f1Q1T!sg$RVS39Q1:!s8&!z@$Tf1O2Q37!s:&O3Q37f2Q1`!t1%!sV%3Q1h!sV&hf!#3T&!tH$2bf5O2S3:Q35Q!t{%!s6$;Q37!}U$2O2!{T%:f4Q1nO2!u\%Q17f>f5!u>-f0!si,6O2S3<Q37f6f>!si%!uJ%S3=g00S:!t%%g00SZS3>!#7%%5f=O3S3?Q1^Q3?O!uN$!sB'6f>O3S3@!sB$@!#7\%!tT$@f7O2!tI,!s3$7f7f?!u1&!#<g&7f?O3S3A!u6$0f!#?n$3!vl%2m!v2-fDf2!sx/!s3$7f2fC!sx%i2G3Hlt!|?$Gi2H2Hn!s2$Hi2I1n!u^$I!~{&@O2Q1:fAQ2i!vW,8!vQ8CO2S3BQ37fC!t7'!xu+T:S3CQ12fBO2!x@$1!s3&S3DQ1:fB!#9D$!so%B!xs%B!xl'!sR$DO2S3EQ1:fD!#9p%!uc%8Q35f1Q37fFfFO2S3F!x]'!s]$EO2S3GQ38!sE'H!yg&!s5$Q11!s/&3FO3S3IQ37fGfGO2S3J!z;,HfHO2S3KQ11!s2'L!tN/Q1;f!}R$MO3S3N!z&%IfIO2S3O!#A8+K!#6]+J!~0/PO2S3QO2S3R!#7e&fEQ3RO3S3SeS3TQ3S!#Wu+K!sa/UO2S3V!#A\,BfL!sF/WO!#Wj3M!#8$/3XO2S3Y!#@f-S3Z!#B00BfN!sz/[!#@y2S3\!#WO53[O2S3]!#WO13^Q1XfNQ3XfKO3S3_!sZ&3XO!#WJ,OQ3]O2S3!#Ac'S3aQ1\!s>+bQ!#W@'3]!#W@0P!#A<&!uf'O!u2/cO2S3dQ1<fPQ3d!#4t$b!s2&S3e!#W6,3fQ1e!s@+g!vd&3dO!#Ac-bfQ!t7,P!vw1hO2S3i!wF%3iQ3h!#Uv,3jQ1lfQ!s;$S3k!sI$h!#V~7Q!s{1lQ1bfRQ3lO2S3!~Q$1Q3m!#V{03nQ1r!sK+o!vF'l!vF$!#8t&<fS!t3,R!t31pO2!#Vm-3qQ1yfSQ3pO2S3r!sv'p!sv0bfT!sv,S!sv1sO2fT!su,tQ1<fTQ3sO2S3u!sd&U!sd,T!sd1vO2S3w!#6\$O!#BJ9U!sY/!s]%x!wm+!}Q%y!#9l%!sY'V!sY1S3z!~0,1;O3S3{f0!sg&3O2S3|!#97%!sg'Y!sg3}p-!#RH6!#A[/!#R4VMQ2BQ!#Qw+3~Q!#Qr%g00T\S40!sc7f3O6!#Q?<!#B/$i2J4__p!#QE$J!u4&1:f0f0O2S41f!#Q6/!s+$Jf0Q3{f[fAO!sq%!#B7$8!s+$9!#B7A!#Aq$!#B1%i2K2H!#Qz$Ki2L2H!#AQ$L!s+$!#BI4!#Qn-D!#Au$!#7$1Q1;O2S42O3S43e!#Cp%0O1Q11!#72%44Q!#6J$3VQ3ZQ3\Q3^Q3_Q3aQ3bQ3fQ3gQ3jQ3kQ3nQ3oQ3qQ3rQ3tQ!zd%!zC/!yu%3yQ!yM08O3S45f0Q3|Q3}!xw5!#^8$!#X7,U@S46!x,4g00Ud!s<7VHS47O5S48Q48O6S49!xO;Q45f!w;%5S4:!wj[!wd%!w^SS4;!wa48O2S4<O3S4=!wa-n200212F!tN%211000!s'$i2M2b!t_%M!s+$F!s[$<!x>%:fE!#>m%HQ3IQ!#=@'3KQ!#=-28!~[$4>O3S4?f1Q3O!xqx!xc-!~_X!~2,Q49!}mCQ10Q41Q45!}T/f0!}K$!#[a'!x_~!x_4!w92!}?&@O3S4A!}?/44Q!y138!y1&BO3S4C!y1G!tA$!y'4!sUHQ17fCfBO2f?O6!sb$G!s+$Hf8f0f7f3O8i2N1!tT%N!z&%^Q3AO1!#Fw&;!#Fw79O2S4DQ37f9fAO2S4E!#Fz+Q!#Fu$8!#Fu-!uh$FQ1:f8!#i%$4G!sp&8O2O3Q4D!{7&2^Q1:f:!#Fn/;!#Fn'<fDO2S4H!#Fn/!wA$IQ38!sE'J!#FB%!s5&KQ11fDf<O2S4LQ4HO3S4MQ37f=fEO2S4N!#Ft+>fFO2S4O!#GK$>O2S4P!tT-M!#Mk&?fGO2S4Q!#Fg+IQ2yO2S4!#FM+CQ4RO3S4SeS4TQ4!#FM,I!#B},4UO2S4!#FM,3PO2S4W!#FA/3!sK$X!#_r0S4Y!#F2/3W!#E{34Z!#E{6WO2S4[!#E{14\Q1XfLQ4XfIO3S4]!sZ&4!#E{/MQ4[O2S4^!#BX'4_Q1\!s>+`!#E{+4[!#]8$4a!#E~'N!#E~%3XQ1<fNQ3XO2S4b!#Eg$!s5'!#uw-4dQ1e!s@+eQ3Y!#E_/!#GA%4f!#EH$4f!s6$!ti,gQ1l!sK+hQ1:!#G`%!#EH&3dQ3e!#E#%e!#E#04iQ1r!#G1&4j!#D/&d!#E#1!#FM$!#Dh-4kQ1y!#Fe&4l!s_'h!s_/3mfR!sW,mQ1<!#F9&4n!#DJ%!#EQ%4!#_W%M!#D303sO!|R$p!#75%1:f1Q3vO2S4q!zm,1;O3S4r!#7M$!#CO0W!#CO14s!#=PBQ!#=K8Vh!#8'4!#=F$tQ4tO6!#=C<r!#=C&!#7_~!#7_<;Q42O!#Aj2Gf?O2S4uQ!}g%4VQ4YQ4ZQ4\Q4]Q4_Q4`Q4dQ4eQ4gQ4hQ4iQ4jQ4kQ4lQ4mQ!x+%!wz/!wh+!w^08O3S4v!w^%4s!#E[&!#s66WLS4w!s{$!s+$!#sB$!ww$xf2!wi'O4f!wu+O4S4y!#HJcKQ!#sN%?!s%$@O1!#4Z$z!#c;'!#sP&!t/8g00WjS4{!tKU4zQ2|!#Io+O6S4|!t;B!swEBQ!#tY+4}!#?\+!#Jc84O6S4~O8O8!#JjDO4__x2!s4$O!s+$!#Jp'0Q11f0f1!#8\'2f!#cK$XNS5!#7g&51Q!#`u$Bf!#sU-52O2S53f5!#8<-!#K]3O!#Kc'4vfQfYfAfIfLO6!|c~!|cG<!|c0!#@aQQ1:f;!#7H$4JQ4MQ!#=2'4OQ!#<x-4>O3f1Q4Q!}`x!}RFQ!|tb!zV&A!|_IQ!{lE!{?-!$#-XQ2KQ!~?5!{p'!{rC!{j::f1!x=%51Q53Q2xf6!{;8!{ABEfIfLfPO!z]%!{C~!{C7S54!z7-@!#9'04uQ!sE0B!{e_!#IHKAf8O2f<f8!#EV%2g!#3n';Q2gO3S55eS56Q55!#EL%2iO2S57!#E=+!#j[$:!s1$qO2S58!wS/S59!#d>2D!#4P-:!#EA35;!#EA55:O2S5<O2S5=!xT-1S5>Q1XfDQ2qfA!#~C'!tV%?!#ED+EQ!sb%@!#~F-!s;%!#E>+5<!#E>$5A!#E>'F!#E>%2uQ1<fFQ2uO2S5B!#E>$!s5'C!#~^0!s=%!v0'uO!#cy0G!#Aq+F!u~/DO2S5EO2S5FO2S5GQ1:Q5FQ5EO!$#&/G!s8$!sC$EQ!#cy6G!s{/HO2S5IQ1bfHQ5IO2S5J!#E{$5JQ!$#N2!sH%!v%'I!v%&K!s7&4RQ!$#&0!#Kl$!sD&2y!sU&!#V?$0Q1bfJ!tb&4UO2S5MO2S5NfJ!si,<fJQ!s=%O!sX&KQ3QO2S5P!#6J$E!#F$04XO!ue&!#E}&4[!s6&GQ1:fEfMO2O2!#Ez,!#h=$!#6r8!#AA$x!#@}/5Q!#7/B!#?oV2MQ2|!#A<,!wa&!#?-&O6!#6l`!#cf$P!w{$RQ2QO3!#@/&5S!t$DN!#d;,XkS5T!sM<!tRE!uH+S5UO7!#88L!wh&!|~%0f1O3Q!#@e&!xU%!#@S$VQ14!x[$!xK$3!$ML$!#8J@f0fQfIfAfDfHO!#d[$!$$XN!$$R_!s+$@O2O6i2P3Hn!#7q$Pf0O1i2Q1s!tD$12Q!#7D$12N1112I!s\$QQ3:g00YOf>Q1uf5!#Up&w!#7@'8Q1wO3S5WeS5XQ5W!#Uf&|O2S5Y!#7@,2!#46+fO2S5Z!#7@0[!#7@/2i!#714!#tI02jO2S5]!#6~0^Q1XfAQ2ff>O3S5!#tA&!t?%`!s4'l!#Rn'5aQ1\!$2O&5!#t:,2j!#3K%c!#6}'C!#6}&nQ1<fCQ2nO2S5dO2Q2o!#U3,5eQ1e!sE+!$L#&!s4%!$L#0D!#8i%h!#6B%h!s6$!tj,iQ1l!sK+jQ1:Q2q!#6e-5<Q1b!#9D'k!#6K%k!#UH05lQ1r!sK+mQ5A!#6T&B!#U6-5nQ1y!#9;'!#sp&2u!u|&p!s['FfG!sZ,qQ1<!#8S%S5r!sF$J!#6,$B!#6,02yO!|F$s!#60-!#6n$tQ1:fBQ3P!#6+/4[O2S5u!#6/9!#5rD!#3u,5S!~YQ!t~$UO2Q5V!}|8NfF!#pA1!}x~!}x24!#cs&!#U0%Q1nf4!$'S-3=!#c+%5!#c+-5!yw$f5!yS%3;O3Q3<Q!$&q-7O2S5vQ1:f7Q!$&q5!#d5$f1Q4FQ38!#dJ%5w!#b<%!s5$Q11f!$As$4EO3S5xQ37f:fBO2S5y!#bh+;fCO2S5zQ11fCf;O2S5{Q3Nf1Q4K!#3b%!#@`$!}%$@Q5BO3S5|eS5}Q5|!#3b%!#@-$~!#3b+5H!#3b+yO2S6!#7,/S61!#3b/4U!#3b362!#3b/5M!#a}163Q1XfIQ2yfFO3S64!#3Q&yO!#a}&5!$[F'S65Q1\!#?8&66!#C[,M!|^%67!#3\'K!#as&QQ3RO2Q5P!#3R,68Q1e!#?q&6!#B:$2!s4$!#3O/LQ4XO2S6:!u|%6:!#@-%!sl';Q1l!sK+<Q1:Q4X!#3O-4[Q1b!#cs&6=!uI%6=!#3O06>Q1r!sK+?Q4a!#Bl&b!#3O-6@Q1y!#cb&6!#3s&3!t>$!#a_&4ffO!sW,BQ3`!sJ$e!#3B$J!#aK1hO2O2S6C!#aK/lO2S6DQ3{!#BA-vO2S6E!#R;~!#}U-!#Aa`R!#QO>!#QKZf0O2S6FQ11Q2Uf2O2f4!{o/!#QB73{fNfVfAfI!#?}/!#Y[~!#Y[0!#}y04LQ!~I%5~Q61Q62Q63Q64Q65Q66Q68Q69Q6;Q6<Q6>Q6?Q6@Q6AQ!y[8!yI+6D!#w}'6EQ!#|3~!#|376GQ!#{rH!sV$!#\+44GQ5wQ5xQ!#6G'5zQ5{Q4?!#65$6GQ!#wD1L!s:$!#w'~212F!#DI$Z:!#DI&!#D,$5YQ5[Q5\Q5^Q5_Q5aQ5bQ5eQ5fQ5iQ5jQ5lQ5mQ5nQ5oQ5qQ!#>w4!#>e'5tQ19Q4WQ11Q3PfB!#Mi+!#>Y]!}MF!#J\+6H!#K}LQ!#Kx:SQ6H!#KK$!#?nN1Q1B!$LJ/6I!$GD$y!#8J+52!#C{%2f3!#KI5!#@E-FfNfAfMO!$0j$!#@G~!#@G9i2R3Hg!zQ%R!#[]NQ30f9O1!$K>%Zff9f1!#KM&Z!#>i'4Q1ZO3S6JeS6KQ6J!#KM&`O2S6L!$AM,h!#>i'1o!vP1S6M!#[d0u!#>f4N!#[U0vO2S6O!#>i0PQ1Xf=Q1of:!$Zg+oO2S6Q!s4'w!#[@-!$Yy&^Q1{!#>U'?!$@J&}Q21O!$Z'$!#Zv-!$Yu,2!$kg$6R!y-,24O2S6SQ1:Q24Q23!#ZU0!$Y{&:!$Yx%!$ZY'fQ1b!$YF%S6!$NR%6TQ!#Z;2!$Yh%!$YZ'2l!#Z,1!#Mf$Q5c!sG'ofC!sF+5d!~N$h!~N%>!#>'05<!#YN2!#]J$1Q12fF!#JA/!$W/F!}iD2N!}KCS6U!z$$3Q3y!|g/S6Vf0fJfIO!$0w-!|`~!|`23!#J%%H!s+$IO3Q2Zf0!#p6%<!w?&1bf7Q2[O2Q31O3Q1\f8Q33!$'d+8Q33O2S6W!|U+2Q6WO3S6XeQ6X!|R'NO!$eT-!y/$g!|G/!|D1h!$d-92a!|6/!$eD%:!t%%4I!#I5&`!}J1!$e0/=!$e0E=O2S6Y!#I50g00[LS6Z!}L,!}A+2b!{@,X!}A$f;O3Q6O!sF'1!}a/!}+'!${R'}!{`$!}l+@!#Uy&3Q1<!|v&S6[O!}H%!}v/!}:,12!s1&!}s'6TO2S6\Q1:Q6T!|y$!}s/!$cu&!}e%!}s-jQ2!#UY%2k!}i4!}H35d!}i2!#WV$!}f'n!#Km%]!sU'hfD!sT,<!#W;&6^!sC$k!~%%?!#UJ1u!~%%Lf<f0fFO!#yF$!$ce3GO2S6!$jm$!$cb1!#g$$^Q5LO1S6`f1Q!$by&!#Lo$!$H,tA!#IV8!#e?]!#u_&!$HPD!ye$:Q!%1M$!ye&1!#MK$5!#R+/!#4,$f0Q4[!vt%!#4'QD!#3e,!#41^!sn%Ei2S!$cV$!#J[$S!s+$@!#OQ&f8!#R=&3Q6WO2Q3!{n$!#40+!$c#$S6a!uk+3Q6aO3S6beS6cQ6b!#43&!{|$d!#46,`!|N+1i!#=_2e!#4A0n!#=_4f!sH&6Q!#30-S6g!#4G%;O2S6h!$rh+<!t<+!#3d/!t<$i!#4T/>!t;5j!#4W5>O2S6k!#4W0S6lQ6Z!#45'S6mQ6OQ2c!t7'nQ1Xf?Q1}f<O3S6o!sw'}O2S6p!#3F&!$:b'S6qQ1\!#46'rQ1^Q2d!#4\'A!#4\&f!#vh$6T!#Vy-sQ1e!#>K'tQ5Z!#?E,kO2S6uQ1:Q2kQ2j!#U|-vQ1l!#e#&6w!#4H%!#4V-nQ2o!#4V%o!#V`1xQ1r!#dh&6yQ!#4,'6^!#V`/zQ1y!#41'!%-\&!#dI$3S6|!#4b&kfE!sZ,}Q5@!s<$C!#4[$@!#?^1E!#Vc$~!#4^&G!#4^&S70!#4a2H!u&&!sD$1!#4a-2yO2S7!{0'J!v~%f4Q5MO2!$q=+IO2S73!$9a/3!#54,4XO2S7!%%c&!s%-g00\=S75Q26g00\]S76g00]IS77!sD%^2S78!s1&[S79Q!s%'g00_:S7:O1O1O1S7;O1O2S7<Q!s`$Q!s[$Q7;O2S7=!s4':O2S7>O3O3g00_YS7?O2Q!tK$Q76Q!tA'`ES7@!s1&n!s-%aO!#Kx&7AQ7<O3!t4'!wG$7AQ7=O3Q7>O3S7BO3Q!t#$!#7q%O3O3!#un2!$81,4O2S7Cf2!s5&6O2O4f1!sI05O2f3!#vF+O4!#8aC!#v\mL!ux&mS7D!u{+E!#8X1!#ES+!#97EP!sx%bRS7F!v]$EQ5RO3!#wi+!t7'!t9$G!#vo'O8!#]5_7G!tL$zQ!#^5%QO3S7H!#^7gAQ2BQ7E!srk!$=&&7D!$=&/7I!t/4!w4JQ!w/%5RQ7EO3Q7H!vr-!#y?Li2T4__x!$Oa$Ti2U4__x!sH%Ui2V4__x!#=K$Vi2W4__x!#ID$WQ!~T4!#Hg'!#>J/!#>`+BQ1_!%Hm$!{v$3!sF06Q2Y!%GQ/3!#?K%!|X$JQ5v!sO&4!so&5f6O2Q2Y!%F>-!s|,!s+8!#b10T!s+$U!s+$V!s+$Wf0f7fM!#5S%MO2Q3Xf8fNf=fFfGfLO!#?T$!v,%9!#@X$!#@RG!s^%!#@R-!#_|:!#@X$!#@R;!s+$!#@H%!s+$<!#@L0f2Q33O2Q2ZO2O3S7KeQ7K!$vy$!wF'!%G@$!#81'8O2S7!$q5-7M!#F1$!#:o%IQ1_!sa$!sG%!s4$A!w[%NO!#9^&9O2S7OO2S7PO3i2X1C!v;$X!tH'_Q7L!$0:&!t7,QO2S7R!t:,1B!#9}&f0!tq%7!$on,O!$B@,Q7PO!$~f%Q!#BY$6dQ6eQ6fQ6gQ6hQ6iQ6jQ6l!#Bq&!s_+!#Bs+!tV,S!#;z%7QO!#O8;!sV'!#O>?!sg0121Q6Zf@Q23f=!$5y+3O2S7TQ6\!t2&!#bW\Lf>f0!#U+$!#Ku02~!#Kk6!#KQ$!w/1F!$s{'fKO2S7U!u9$!wB&U!wB:!x~7F!sJ$7U!#>_1!$uw$!#d,C!#5F?P!s+,!#5F$2M!#5O'g00c!#B2$Cg00cX!tq%3!#=2$zQ!$1S,3!s,$Q2|!sk'!s}%Q!s5'CQ2MO3S7VO3S7WQ5RO3S7X!#7@'!$0^P!w#,0Q1_f1!vt,!%@{-!vsD0O2S7YO2S7Zf!zg$[O3!#4t-!%2T'!}0$\fJ!#MzE1!#4N1S!#3|,!#Mze!sz%i2Y!#N$$!sx%Yi2Z!s6%!t&%Z!s+$@!vJ33Q7RO2Q!#4-$!v7@3!z+%LO2S7]O3eQ1Og00d6Q1A!%WT+!~wB6mQ6nQ6oQ6qQ6rQ6sQ6tQ6vQ6wQ6xQ6yQ6zQ6{Q!#H]76~Q70Q!#Gw'7!#a,&IO2!{c%74Q6UQ6Vf0fMfL!#RY~!#RYH!s+$!#9,%!v6~!v657S!v/+!$]5B!#AvFQ!}GBQ7S!$]'/!w3~!w3IO5O6f9f0!%;#'1TQ7]O3g00dYS7^!s9$!#OC'f:O2O2S7_!sS$!%9Y$n!~Y%`Q18!#@j&i2[1m!~a$[!sc$!sR+`!%II$;O3S7a!t%$:f:!#3M$b!sM&7`Q17f<f1!#Aa/12[S7c!#7R$7_!#=L+!}046!to%dQ2_!#>d+6Q17!%V#&8!#=-&g00e4Q7df;!#oj+<!%\l&7e!#:&&f6Q7eO3S7feS7gQ7f!#=H&nO2S7!#W|+Q1uO2Q6R!#=6-S7!#Wu/Q22!#Wv37!#Wv&7T!#=/-S7k!#Y3%>O2S7l!#Y3+?O2S7m!#SK/@O!#t^1S7n!#Y=/A!tE5o!#Y=5A!sn0!sM$pQ6Z!$=[+7qQ5`Q6u!t4'rQ1XfBQ2jf?O3S7sQ5!$lB&5d!#W1'7tQ1\!#W1&7uQ1^Q6]!#Y/'D!#6Z$Q2qQ6^O2Q5h!#Y/,7vQ1e!#WE&7wQ58!#Y/+5kO2S7xQ1:Q5k!#oS%!s]'yQ1l!$<V&7zQ!$=6%!#Y/,uQ5CO!#x=$C!#Y/07{Q1r!$<k&7|Q!$<]+r!#Y/-7}Q1y!$<^&7~!sJ'E!#Y/$8!#<U&5JfH!sZ+81Q1<!$N/&8!z[%b!$r4&83!|x&!xJ$f?fIO2Q1:f@fJO2f>!xk&A!s;%BfLO2f9fG!#Yp$!#@[$4Q3!$Lx%Lf@f0fN!#BV47\!#Yc'84!vi+f6!s|%6!$M/%:fFfPO2!$9Y$1:f9Q!%4&$!#~cY5U!#}l+U!$>>S!$cf$:f1f!zZ1!#||+TfJf7O!$>CT!#6S'012K!s+$L!sXB!#6yr4Q1nf2O6i2\2Hm!tQ$\!s+$[Q7^Q7aQ7c!#5@%7P!#4y1:!#6E%!#4y+_Q7Pf9Q1;Q12f4Q7^!~9'2O2S85!xp'OO2Q!#}k$6LQ6MQ6NQ6P!#3q%<O2S86!#3q+=O!#e~'k!#3g187!#3g/?!#3g388!#3g5?O2S89!#3j18:Q6Z!#e`+8;Q6pQ6S!t7'<Q1X!#Kj'S8=Q7T!#Kp&g!}l+8>Q1\!#e8&8?Q1^Q2h!#3j'!#CF%Q2jQ2lO!#eJ$!}L,@Q1e!#e<&8A!#Kh&!s4$B!#e~,o!v'%2oQ2n!#36,8CQ1l!#54&8D!#em%!#3r-qQ!$Jt$1Q5h!#3r08EQ1r!#55&8FQ!#eF+@!#3r-8GQ1y!#4}&8H!$JU,CfF!sL,IQ5B!s<$F!#@~$A!#em1IO!xx$J!#em&H!~~'S8K!#3%,3!#3%+L!#N\-5MO2S8MQ85!#e6-[O2S8N!#AqgA!#AqB85!#Aq~!#AqT!%c'&!|^686Q87Q88Q8:Q8;Q8<Q8=Q8>Q8?Q8@Q8AQ8CQ8DQ8EQ8FQ8GQ8HQ!x-88JQ8KQ!wO+8MQ1L!wE%8NQ!%06%!#H~~!#H~I!uv~!uv41Q12fJ!#L6&8N!#L6'NfM!#L6~!#L6TO4O4!v:~!v:6!#I7$!#G<5E!#U4$~O2S8O!sE$2Q8O!#XZ+8N!#=uE!#i[?X!#fs+2AQ7X!#fh'!#WAS7[!to&7[!#7M%!#VN4NO2S8P!$2OW!~o~!u7'!%RK$!#Up%g00fGS8QQ1;O1Q7NO!#<s$O2O3eO7Q1`!#N:$0Q7bQ!#J~$7hQ7iQ7jQ7kQ7lQ7nQ7oQ7pQ7qQ7rQ7sQ7tQ7uQ7vQ7wQ7yQ7zQ7{Q7|Q7}Q7~Q81Q!#E3$83!yC%C!#8W1MO!$+{,J!#DT5UO!#`+5!%6d,2YQ2Y!#E[$!#[s-!#_=-]!#D_]!z#@5R!$O_9!#9XE!%i`$!%if&!#rZ$Q!#rE/!ziL!$O?$!v&+1f!#^k/S8R!#F'9PfF!#|9$!zt~!ztT!u?0;!xC1!s>&!$';%!#^3+0!#S9$!$00,0!sQ&3!#Df$!si+3!%fW+?Q!%|<$|O2S8SO!%hz/f@f5O2S8T!%j@'F!$yq&!%-a+9Q21O3S8UeS8VQ8U!$yq&2O2S8W!#T:+2eO2Q8B!#F10X!#T:0m!#F24Y!#F2/2n!#F$2Z!#>1%AO2S8[Q1LQ3D!#T8/C!#T838\!#GO/D!tC5]!#GO5DO2S8^!tM3_Q6Z!$zp'S8`Q5?Q7x!t7'aQ1XfEQ5<fBO3S8bQ5=!sz&5B!#EI+cQ1\!#R=&8dQ1^Q5p!#GO'G!#GO%5EQ5rO2Q5F!#GO-eQ1e!#RQ&8!$jk&!$yl$!#TC'JO2S8gQ1:Q5J!#EI%!se'hQ1l!#R\'i!sI$I!#GO/yQ83!#3j$83!#GO1jQ1r!#S0'kQ!$yE'5O!#GO/lQ1y!$`z&8mQ67!sM'PfK!sL,nQ3R!}z$:!#5v$F!#5v04[!#GO$o!#5y&M!#GO+p!#5|+8P!#GO+q!#6#-3]O2S8!%_w%fEQ1BfBQ3c!#n72lO2S8s!#3U%!s%%!$+@+B!$'P1S8t!$zA6!s1%7C!$'+0S8u!#6ac|!#6+27E!#6+0!$$Gf!$#>&S8v!$$Je!$%>'S8w!$$8T5R!#qy&E!#qF%!$$8/!$a<KT!s+$U!xF0!xx%!%y'$Y!#bf&!#5v,7J!y,$!sL$3Q!&Gw$D!#~h;!#~b7f0Q3sfSfFfIfEfMfR!%47/!#9ZHE!#96,!#9ZL!#9T@Y!s+$!#AP%f4Q8S!$?X&!%tr$!s=$@f!$@3+A!%0|$!s2$7!v&%2iO2O3g00fd!%{M$gBS8xfCf8O2S8yQ8yQ8xfCg00gfS8zf5Q8z!&+L-O2S8{O2g00hES8|!wX$6!vU$IQ16!s5/f0f9O1i2]1f!vP$]!t#$O1!s,'!#gL%!sc'!s<%O2O6Q!s}'!s:&f8Q8{f0O6!$P$%!#\T$<f0!&%/%!s0-Q17Q2!$YH&hbf?Q1|f1Q!#:}$8WQ8XQ8YQ8ZQ8[Q8\Q8]Q8_Q8`Q8aQ8bQ8cQ8dQ8eQ8fQ8hQ8iQ8jQ8kQ8lQ8mQ!#5A78oQ8pQ!#4b'8r!#7b%3c!#Mk'sQ2TQ2Vf0fSfR!#H2U!y`~!v7~!v753D!v/+!#Pt&F!$?u$!v/~!v/RO5O!#A{,?f4O2Q17f9!#pO$S8}eQ8}!#Ba+:!#4+$!&+R,2if6!&,n,F!#pk=!#r\$8~Q89O2S9!#53'!#bs%6!tI%;f3O2S91!#b|&!tK+Q8~Q2Yf5f?O2S9!tV/f0Q!sV+!#C}&6[!#3#':Q6[O3S93eS94Q93!#C}&eO2S95!#C},iO2Q5!$X^/S96!#C}0p!#B`39!#cR&5?!#BN/98!#Cu%BO2S99!#dF+CO!#dF&!#C&/!t<$:!#Cu/E!t;5!%?k02r!#Ck19<Q6Z!#CM+9=!#CM,C!#AG'9>Q1XfFQ2ufCO3S9!%?x&2uO2S9!#II&5!t'+S9AQ1\!#CC&9BQ1^Q80!#C~'H!#C~&IQ82O!#CM$!#Af'9CQ1e!#C?&9!#Fn&!$Uh$!#C~&!#C?$:Q83!%,6%!sb'EQ1l!#C?&9F!#Cm%!#C{,5MQ5N!#C{$5N!#C{09GQ1r!#CT&9H!#CT+3!%>q-S9IQ1y!$}-&9J!sJ'Q!#q@$9!%?N&6:fL!sZ,LQ1<!$|t&9M!sF$=!~g%G!#D;0!#pa$S9N!#D;&!#pd'S9OQ!#pS%!#D#&dO2S9!%Oi$0Q2pQ2Y!#pX$!#D#0pO2S9QQ!#>_-!#Cd,!#CBa!#@a%!#CB,!$As%S9R!#CEN!#BpD!#BCKRQ2|Q9R!#B,r0Q8R!#Ar0Q1Bf!$O1,Q2Yf4f5!#A~TvfTfJfGfFfNfS!#A~UY!#7o,!#8;L!#8/:Zi2^!$3b$!sf%^!s+$!#B0%g00iIS9Sf2O1Q92O3Q!&>}$9Sf3O!&>}'!$&Z$!#7s2<O2S9TO2S9U!#Tt$7f<f4O2S9V!#7`'!%N^$57Q59Q5;Q5>!#5h%CO2Q1LQ3EQ2s!vu/!#5S/F!$?1?2v!#5P0Q6Z!#5#'Q9@Q5G!sy'XfGQ5EfD!$?I'!#4s$W!#4&&!$e4,\!%K4'^Q5K!#56'I!#r_&yQ4RO!#4]$!y+'Q1e!%K:&60!#R$,!&QO%5N!#^o%!sT'l!#4A%!#4l%!#4z,3QQ5P!#4z%PQ!$fu2!#4P$Q!#4?'9MQ!$fu0!#4=$!sD&!%23$3S9X!#4n&=fM!sT+4^!sJ$c!#4a$H!#4a1]!#`n-OO!$fk9PO!$Y0'!#4s/hO!$A{-!y@$LO2S9!&0#,!yb/9Y!#562sO!&Js^!#ND&V!$@]+W!#gpG!~x+Q1BQ7!t|/7ZO!#gl%f0fP!&JYU!~/r!s+$!}}0!w1,;O2S9ZQ!#gU%!w12!$La$9[eQ9[!~G&1BQ9T!sU,S9\!~S/f!~h$5!so%7f=f5O2S9]!#Bw19V!#Bf/]!#Bf/6Q9V!sd$Q9\Q9Sf4O!#Kp$igf<Q1;f4!#`3&l!yN'f<Q2lO3S9^eQ9^!#C1&mO!$Ka,2pO!#Ax&5<!#Ax0!#C30t!#3I99@!#3A/!#4C$D!t1%3G!t%&!#3h/!#4K2G!#4K?6_!#4K4!#43'9WQ8g!#4K+HQ5IfE!#4K+IO!#jF&4R!#4H-!#3k&`!vE&!$bq%Q5MQ5OO!#3x$!#4C-!#3m+!%@T%!#4K,P!s?%5PQ3Q!#4K0!#3m%!#4=$!#4K,4XQ!%?:$1Q6:!#4K3!#4&%!#3t'4^!#4K1!%>j$!%>g,cfN!#4=+b!s9$f!#4=$I!#4=1d!#4=-P!#4=:Q!#4=9lO2Q3G!#3f-vO2!#NL'I!$J1G!~-~!~-3O4O6Q9U!$~<,2Yf6f@O2!$~O-7Q90f5!|V$jOQ8~f?f5Q!#LH$95Q96Q97Q98Q99Q9:Q9;Q9<Q9=Q9>Q9?Q9AQ9BQ9CQ9DQ9EQ9FQ9GQ9HQ9IQ9JQ9LQ!#FN49NQ!#F'-9!&zk%!$7K%2xQ9Q!vp+TfS!vp~!vp[2ef6O6Q8Tf0O6i2_3HC!ts%_i2`3Hjd!s3$`!s+$0i2a3Hj!tg%!&_o$!$5l%O4O4i2b5Hsucc!sE$bi2c3HC!&oy$ci2d4Hmo!ss%di2e4Hpow!s4$ei2f1!sM%fi2g5Hones!s|$gi2h6Hclear!s6$hi2i2H!$[e$ii2j2Ht!s2$ji2k1!s1%k!s+$Xo").
Qed.


Lemma testbit_lt_pow2 : forall a k j, 0 <= a < 2 ^ k -> k <= j -> Z.testbit a j = false.
Proof.
  intros a k j Ha Hj.
  rewrite <- (Z.mod_small a (2 ^ k)) by lia.
  apply Z.mod_pow2_bits_high. split; [|exact Hj].
  destruct (Z.leb_spec 0 k) as [|Hneg]; [assumption|].
  exfalso. rewrite Z.pow_neg_r in Ha by lia. lia.
Qed.

Lemma testbit_add_pow2 : forall a k j,
  0 <= k -> 0 <= a < 2 ^ k -> 0 <= j ->
  Z.testbit (a + 2 ^ k) j = xorb (Z.testbit a j) (k =? j).
Proof.
  intros a k j Hk Ha Hj.
  assert (Hak : Z.land a (2 ^ k) = 0).
  { rewrite land_pow2 by lia. now rewrite (testbit_lt_pow2 a k k Ha ltac:(lia)). }
  rewrite (Z.add_nocarry_lxor a (2 ^ k) Hak), Z.lxor_spec.
  now rewrite Z.pow2_bits_eqb by lia.
Qed.

Theorem it_rev_incr_succ : forall (w : nat) (C : Z),
  (0 < w <= 16)%nat -> 0 <= C < 2 ^ Z.of_nat w - 1 ->
  it_rev_incr (brv w C) (Z.of_nat w) = brv w (C + 1).
Proof.
  ltac2:(KReplay.run1z (kr_t_ItCovBits ()) [] "#,Wmp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g00k6S10g0000S11g003CS12g00kUS13g00_:S14f1O!s:$mS15f1g00^[S16Q!s%Q4O1O1S17O1S18O1S19O1S1:O1!s$7S1;O2O2Q!tZ$0NS1<g000jS1=f1O2S1>g003^S1?!t]$M4S1@g0057S1Ag005TS1Bg0062S1Cg006WS1D!s}%Eg00lGS1Ff2O1O2Q1BQ!sA$2O2!uZ$lgf3f2f0O3g00nXS1GQ11!s%$2!s%$<Q1=f0O2S1HQ1?f0Q1Ff4!sf%!t{%1HS1Ig001bS1Jg002BS1Kf3f0!t,$2cS1LO3!sw'!sj%!uI%MO2S1NQ1IQ1JQ1Kf5!w<&4:S1OO3pB1000i201jpB1120O2O2i211tpB012!uB$!tz2!tp,5!tp+!t-,4f0O2Q!t\+!tH-6f!st$!tC+!t>,!t9%!sP$1g00o2S1Pg010\S1Qf5f4O2!t<+Q1Qf5g007<S1Rf4!w/03f0!tu87!tu66!tu<8!tu<!t$'>Q1?f1Q1Ff8!t$67!sf%!wU5!xz$!sN,9!t6:!u}%Q1PQ1Qf9f8!us%9!us'9Q1Rf8!un5!y['3O2S1SQ1?f3Q1Ff:!tp6:!vp%!tp55!tp1<!tp<!sK-;f5!ss96!ss1=!ss8!uc0=f<!uc%=!uc'=Q1Rf<!uc5!s{,7!tK99!tK1@!tK:@!s%$Ff@O1!t3,f9O2!zG%8AS1T!t$$!sO'A!sO0:O2S1U!t7&1f0Q1UO3g012>S1V!t]$3Q14fBO2S1WQ15fBQ1;O2S1X!vc&?Q1=Q1FfBO!}b$Y!x2$!s5$!t4$C!s%-!#3o%ZO1S1[!s2%\O2S1]O2S1^g012eS1_Q1WQ1XQ1YQ1]g013NS1`Q1!{}%3Q1FQ1?g0143S1aQ14!tL$!uW%=O2S1bfB!tM+!s=%!ti+cO<Q!sq,5!sq$<g014US1d!s]-cQ1;Q1\!sf'!tq$eO<O6f@O4Q!tw$57S1ffCO1!zp%Q1FfCO!#4C$7YS1gQ1EQ1Ff!w%$!vA'EO2S1h!sW,E!sC/A!sX&F!y9%!xQ+000!sX'!sf$ig008[S1jg0097S1k!s^&GO1f1O3pB0000i222HapB0122Q1iQ1j!sj'A!sU,O2S1l!t8-!sR$!}8'?!th$f?!ta+!sA,6O2S1mQ1<f6!yg&G!yg/S1nO2O2f;!sU&AO2S1oQ1?!w#%I!sJ%p!sv,IO2S1qQ1?fI!sv$!tq'J!sP%r!|H/!s\,!zu$sQ1<f:!tT&K!tT1t!tT$G!sU&KO2S1uQ1?fL!t30M!sS%v!t3/S1wQ1hf:f0f;O2i231!vi%3S1xQ1h!wx3O!si%y!vi$12!}|%1!}3%\=S1zg00?=S1{g00\]S1|g00]IS1}!sI%^2S1~!sW$8O2S20Q!s?$Q!s:&!#>[%2S2!s9+4O2S22O3S23O3g00_YS2!s:$5Q1zQ1{Q1|Q!t''`ES26!s1&n!s-%aO!vA'27Q20O3S28!tB17O2S29Q!t2%:O3Q24!{?$>]S2;Q1{O1O!tH%?iS2<!s7$g00WLS2=!t1%HgS2>Q11f2O2S2?f1Q!s@$Q!s;%3O2S2@f3g00@IS2AQ11O1O4O4g00@gS2B!s7$g00IES2Cg00AiS2D!s;'BTS2Eg00C3S2FQ2Fg00CSS2Gg00AES2HQ!sQ&Q2EQ!sG$Q!sB$D3S2!#=0%JPS2J!u_$DO2S2Kg00N4S2Lg00MQS2M!tx$!s+%!sM%C!vO+Ng00D^S2O!s>$!z&+2PO3S2Q!sV%g00amS2R!#5G+O2S2SO3!uW$EhS2TO7g00K3S2UQ2FO1Q2C!u+7Q!uC9Q!u>$Q2Sg00EAS2VQ2NO4Q2TO7Q!sw`!uK%=O2S2Wg00IiS2XQ2S!t&&S2Y!t,'g00XkS2Z!t2VWQ2XQ2K!sz+[!sVBK!sV$Q!sV+\O7S2]O8O8O8g00F!sc-GO2S2^g00FjS2_f0f2Q1TQ1JQ1OO2S2`!#<7$g00G\!#@V$Q1OO3dg00HH!up%f1O3S2aO4S2bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#DA$8i294__x3!s4$9Q!~|'!#<^+@Q1@f!yf0cf2O2O3Q1?f3!ty%<Q1=f!~D$dQ12Q1SQ1<f3Q1@!#Dm-S2e!#922!#8+,7!s+$8!s+$9f0fIQ1FfPO1f?f>f6f7O6i2:7__arith!uM$:i2;6__sat1!s6$;i2<2H!uM%<i2=2H!ug%=f1f0O2n20010!s#$12!s/&i2>2H0!sL$>i2?1H!s1$?!sW?@!tA%0!tA$@!tG'A4cstr!s4$Ai2B3Hw!sG%B!#FL&<f!#@q$!#?`+!#BL&2g00L8S2f!#B#%B!#AA+C!#AA/2O2S2gO2!sN$IQ1Jf0Q1LO3i2C1b!u/$CS2hQ!#AM-CO2S2iQ15fC!#AM$2j!#AM1C!w`%k!#AM%!t@$\O2S2lO2S2mQ1_Q2iQ2jQ2kQ2lQ!#@y3Q!#@t+bfC!si+!#@i&!t,&n!#@i6Q1d!sX,2n!#@d&!#@Y$AO4S2oQ2mQ1ffD!#@W-!yb&pQ!#@U'E!s8%qQ!#@M-F!s;%r!ua'l!z81S2s!#?a&!#@2&H!#@2-!#@+$S2t!#@/8HO!#A>0!sR$u!#>>+@O2S2vQ1?f!#?i&O2S2w!|d&A!xQ,H!#>U/2xf7O2O3f<!sn&BO2S2yQ1?!vH%!#?[$2z!t7,JO2S2{Q1?fJ!#>x/K!sP%|!#>x/2}!tO&E!tO,L!yz0!y:$~O3fH!t-&LO2S30Q1?fM!t-0NO!#T21S31Q!#?g7P!tX$32!#?g&S3!#?j+!#>Q1Q26!s+$7Q21O3!#=y$34Q24O2Q!#=r'S35Q!#=n%!#=O&?f1Q2@O4Q!#=4%!#9XXJ!s+$R!wR'36Q2L!#<Y&QQ2KO3S37!#:j3!#8oB!si-36O3S38!si&O8S39Q2^Q2b!#7m$!#7a$!#7X$!#7P$!#7H$!#7@82Q1@Q2cf0!#71$!s:$!#M\%f!w_-S3:f3O2S3;!#NW/!#6l2!xy$QO1fJf?O!tX%:!#52$!#6M$!#6GB!#6A$!#6<B!#62-!#6&$!#5{&!u5$<Q2gO3g00O]S3<Q11f=!uf'JQ1KfD!#VO'i2D1z!t<$Df5!{2,D!{203O2f0O6!t1$?Q1KQ1QfCfB!#6H%3=g015\S3>fCfBf2Q!#3t/2pQ2qQ2sQ2tQ!~6%2vQ2w!}-,7O2S3?Q1?f7!~n-f<Q2yQ!}V%2{Q2}!sW,;O2S3@Q1?f;!},&!sW$HQ30Q!|I%!{~+!{Q&!{L8!#Ef&S3A!{TD]!zd,!#AD9!#@oE!#CG,S3BO7S3CO8!zuG!zl'!#V0$<f0Q2cO2S3DO2S3E!#;^&?f!#HV$3F!#6L/!z^&!#\K$QO1f@f>O3!zV~!zV8O4O6!z=&3=!#XR/?!#_k&<!#AY%FfE!#7p/3G!#5k$HQ!#=o'!#6s,F!zg0!sV$I!#=o1OO!#Bq$Cf6Q3I!#=l/FO2S3JQ15fF!#=l$3K!#=l1!#;C$3L!#=l%F!#=l&3MO2S3NQ1_Q3JQ3KQ3LQ3M!#=lAF!si+!#=l&!t,&O!#=l:!sX+3O!#=l0DO4S3PQ3NQ1f!#TF$!#=E&!#;h$3Q!#=l+!|a$S3R!#=l/IO!#W;,r!#=i13S!#=i2K!#=i53T!#=i/2|!#=]13U!}k,CO2S3VQ!#<_,!x/$tf6O2S3W!tY%3WfD!~&$?!s\&EO2S3XQ1?!v#%!#Ts$3Y!s},!wL$Z!~U$!s}/!y1$O!y]1[f:O2S3\!t9&\fH!t9$K!sp&OO2S3]Q1?fP!#=5/Q!sd%^!#=80_!#=88S!sS%`!#=8+a!#9d,!#=;40Q34!#S~%!#=,+!#4\2!s+%!#4]$f2!#Sc%4O2S3bO4!#=F%S3c!#4sCZ!#=`Z1C!#=c'!uU$d!#4z1e!skBNQ2X!#=R&KQ2PO3S3f!#=R&!#R'`3d!#>V+3fQ36O3!#?>3!#Qv\!s}'2NO3S3g!t$+!t`@gQ2VQ36!uV+O8S3h!#87H!#@-$i2E4__x4!s4$E!yV12!#P9$!}q$!#Lw$f0!{K/iO!#gq&1f4!#@f%3!#@f$!|-'3;!{h&;f4!#PT5!#@`1!s+$Ef0fCfM!#a\$TO1f>fB!#>M%!#9:~!#9:22!#?a%FfE!#8:&jQ3>fFfEf1Q!#5d/3QQ3RQ3SQ3TQ!#45$!#4'+mQ1?f6!#5'%!#3u%3XQ!#3]$!#3S+sQ1?f:!#3O%!#31%3]Q!~Y%3ap-0Q!~6225!}{M!}j$k!#?n-!}vw!}a&!#Y~&Q2\!|~F!|>\3d!~q+lg00T\S3m!s[7f5O6!tV-3CO8!|-QF4__p!#W9$F!wN1!|-$2f0O2Q3D!#=a%S!#sH$!#9%&2O2S3n!sN%3!#7t$o!{jFFf0Q1<fC!#9S%T!#Vz0!#Pc$T!#Y[%A!|'~!|';4O6i2G2Hj!sh$G!s+$!v8$3H!#BW&j!#s[3g017Fg0194S3pf>O!#hW$;O1S3qQ1QfEfDO2S3rQ3Gf4!#Ap/EO2S3sQ15fE!#Ap%t!#Ap1!#VJ$3u!#Ap%E!#Ap'vO2S3wQ1_Q3sQ3tQ3uQ3v!#ApA!#WD&!#Ap+!t,&x!#Ap:!sX+3x!#Ap0CO4S3yQ3wQ1ff!{n$r!#Aa+G!#AL$!#A^,HO!#qs5IO!#qs5!#Ag0J!#Ag4!#XO0r!#qI42yQ!#p?-9O2S3zQ1<f9!z4&J!#@a0{!z9$>!sU&!wq$|Q1?!ur%L!u/%2Q30Q1!#N-,=O2S3}Q1<f!#Ab$FfN!s|1~!s|$J!sU&NO2S40Q1?fOQ1@Q3!#WQ/!#A<8R!sn$4!s'$!#p:0!#NN2!#N9P]!#MEO!#M0+<f1Q3:!ww0!#M-1SO1fBf@!#M-~!#M-8g019TS4!#Vu%!w#$Gf4O2S44Q1FQ!}K%O1S45!#WA&Q44g01:?S46Q1=f>O2S47O3!{k$!#W{+O1Q11f0i2H1x!tj$H!s>-Q11g01:\!#X:&f0O3O1i2I1y!sR$I!sX&44Q44!}$&44O2Q45Q47g01;:S48!}&'!s%%F!s%$1f0!t<'!s1-0!}l,0O1!$/h%H!uS&Q47Q4!wz%!sv'3p!se0F!tN$!ud$0!sc'g01;_f>f>!t%%f>O2O<S49O<O<Q!~<2g01<LQ!#b%%4:g01<nS4;!#4['f@!#Ai&!t4&!sN$<f@O3!#9-&f@Q1=!sL,<Q1=O!#92$4=!s[&AO2S4>!u8$g!#3+-S4?!#3V/J!#3V,!#MH/000S4@!#3M2L!#N654A!#dy8!~P$S4B!#NE14C!~d$!~x$DQ!#cX'4D!uE&2~f3O3f@!~O&FO2S4EQ1?fG!~{&O2S4FQ12Q!~f%NQ1@Q1y!#M#/4G!{$,!#3[$P!#3[/4Hf?O2f7O3f!#SQ$=fPO2S4IQ1?fQQ1@Q4!#<>/S4J!#}1&=!xb&3S4K!#3s5T!sW'L!#N1%4M!#>Q0!#N46!s/&9Q23O3S4NO3S4O!#NE$!sS2!#{q%9O2S4P!s^'8!#e;39!#e;%O3S4Q!#O8&!sq+4Q!t&820Q!#|e'!#Dh+!s$%!#5y+!#O?Bg01=HS4R!#CSN!#Bv96O6S4S!#E%A6Q2L!#Cq+O7!#Eo[XQ2W!#MiH!#gf$W!#Mi+!#{HaN!#PC0d!#PC5!s}93l!#h}H3g!vC$!#Ok'8!#F`P!s+$E!s+$!#F^11Q4;Q12f4!#7b%2f3!#4T,3!#4T,f2!#4S'!s7,@Q2cf4!#Ov$!};$5O2S4T!}r/f3!}m/Uf4O2f5!#Dd,!#GNBE!#GT+?!#>~'VfNf<!#4'$UO1f=fCf7O8!#<[$i2J!#xW$2!s6$Ji2K2H!#`@$K!s+$<!#<kA=!s+$!#<kB;!t+'L2z!s8%L!s+$>!#<}-O4Q43Q13!#::&3q!#7R$47Q1BQ2RQ!$:+%4WO2!#F08!#:s,9Q3qQ4W!#</&WO2!#::4Q4:Q4=Q!#9/$4?Q4@Q4AQ!#7X'4DQ1?f3!sc$f@Q4EQ!#7/'4GQ1?f7!sA%LQ4IQ4JQ4KQ4Mp-0!s%+Q!#5^=4PQ4O!#\lI?f4Q!#\]&!s8%@f4!#Qr+!#QtD!#4NP!#43B!#rm%!#]4$ZO2S4X!#4>C!#5J97O6S4Y!t=H!#4/O!tSP8O6S4Z!tSBSQ2X!$14&\O2!#_#L!tY:l!t\;9!#TM/!#_}b!s+&SQ2PO3Q4X!#6k5!wBCV!um&!|R$!#6Q-!#6SZi2M4__p!#??$Mi2N4__p!#3z$Ni2O4__p!#_e$O!|[<!#7-00f1O3S4[O2Q12f5!s<'Q1=O3S4\!#7+$2f7!#7L%!s7'Q4Tf9O2S4]!sX&!$A`$@f5!#o;,!#7V%?f4!uw$!#707!#76C!s+$M!s+$N!s+$O!#Wv$D!#C5%U!#Wv0!#Tu+U!#F-$<fN!#9S$4V!#7n+Nf<f=f?fBfCO<!#7t$!#6d$!#7dz!#7^<!sf$:!vd%g01=lS4^Q3qQ3r!#DY%3G!ve%AQ1E!vq'gQ1Ef5!#ap3!#I7$2xO2S4_!#I3,@!#IK%!vG7!t2%{!#Ul2S4`!#IH0t!#ID4a!#ID6t!#Qe12S4b!#Jx+!$-<$4c!#Jx/K!#Jx,!#I{/!tV$d!#Jx2M!#Jx6e!tZ1v!tR3f!vS&;O2S4g!tM+f<O2S4!#Hj/f=!v&5i!tR/f>!tM5j!v%5!#R@$k!tW3l!#Ww+GO2S4mQ4FQ1hfCQ!$JA$JQ!#qr'4n!sR,QO2S4oQ!#J|$O!s;&SO2S4pQ1?fT!#rY/!{a$S4q!#K_0rQ1hf<f0f?!#K_+s!#K_5W!sd%tO!#rj&4u!$#v4!#</$!#<'+!#e;B!#5`&1EO2S4v!#6H'!#5[8Q1hf!|N%:i2P!#BD$!#X1$P!}R%!}8%!#X's!}^%Pi2Q!tB%!tc%Qi2R!s6%!tm%R!}x/!};44_Q4`Q4aQ4bQ4cQ4dQ4eQ4fQ4gQ4iQ4jQ!xq%!xg&<!#XZ'w!xq%!xc%!xY%2yfOQ4pQ4rQ4sQ4u!#7q%!wS4>Q11f!w{$x!#kSZ[!#<B:3O6S4y!#;;-[!#:[GFS4z!#9q&2Q1H!#rY$>!#8A3FS4{!#7x$G!#4W%X!#hp1GfE!#]v/!xq~!xq,!xg%!x]5O4!#32/!$_r$2f!u]$!|O%nO2S4|!s7$!#Kc$!$MJ$1?XS4}Q!#8'$1QfH!~]%~f0O3S50!#Lo%=Q1Rg01@5S51Q4~Q1@Q50!#7]/50O2n!u='20001!st$Q1RfG!~N052!$+m%D!tn/f6O2S53!tm2Q4}f!tQ/Q!tL%3iO2f!t>30Q!t$,g01@SS54Q5!#O$$g01A5S5!#?,%!s<&3Q4}!sG'O2Q4}!tX&7!t<$O2Q1JQ!sY+!sA%8!sA%3!tr/f1!tj,1QfKfJO2!#5L'f:O2S56!#Oh,57O2Q56!u341QfKQ1RfJ!vK/O3f1!tO09!tO&S58!#mT/KO2S59Q15fK!#mT$5:O!#mT0!#]:$5!$[c$!$ZR%\O2S5<O2S5=Q1_Q59Q5:Q5;Q5<!#mTAK!si+!#bf&!t,&>!#mT:!sX+5>!#mT0IO4S5?Q5=Q1f!$C8$!#<m&!#_d$5@!#=<&@!#<S%!yd1A!#=I+3~!#>}2[!#;y35B!#=M/4H!#;z35C!#>}54HO2S5D!#;{15E!#?$+!$\{$5F!#?$/P!#?$,3^!tY3G!#?$2R!#?$55H!t]041!tR3I!#?$%@O2S5J!tM$o!~j0BO2S5K!tK3L!#>y/C!tF5M!#>y5CO2S5N!tP3OQ!#o{%?fLQ!$1''5P!zx'=Q1QfTQ1RfS!{o/Q!{F$HQ!#os'FfV!s@%R!#?F+VO2S5SQ1?fVQ1@Q4t!xl1T!t20XQ1RfW!t2/U!t2$T!ss&XO2S5VQ1?fY!#?~/ZO!$Ih25WQ!#?j7\O!#tV&123S5X!#;@:!#UA-!s+$4x!$$%-!s2;!$I\e1[O2S5Y!#Sf/!#`k`WQ2VQ5Y!$#q&5Z!su+4y!#P@I!#_[&4\!#][%!wc$[f!#^D2!#<k'f0!xG0]Q1Rf\!xG/\O2S5]!#KF'LO2S5^fBfF!$IY/!#=%~!#=%Ci2S2H!$IA$Sf0O1g00:mS5_Q58O1!#;B$g00LVQ56!#sL%!#RB&!#93&;O2S5`!um/a!#<&'!#62/5@Q5AQ5BQ5CQ5EQ5FQ5GQ5HQ5IQ5JQ5LQ5MQ!}]+!}O,@Q5N!t+/bQ5b!}I'!};%5SQ5!#cT-!te$GO2S5c!s_/dQ5d!|v$5VQ!|I%5X!{~7!#D6-!#X=?fQ2LQ!$:2'!yxA!vY+Q3iQ3iO3!y_%f0Q5^O1!x|~!x|Pg00N[S5ef:!xx$O9f:O1!$HR%1Q!s>%Q57O3Q3<!s8&;!y,-!#?G+MfL!#A4$!wT&<O2S5fO2!sB$Q1RfL!w`/gO2S5h!#BP0g00;cS5iQ1QfL!#>y$jQ5`O2S5k!t?/f0Q!t#$!sf,g00<CS5lQ!sW$!#?h/!}8$mQ15fL!#?h%n!#?h1!#=f%o!#?h%L!#?h'pO2S5qQ1_Q5mQ5nQ5oQ5p!#?hAL!si+!#?h&!t,&r!#?h:!sX+5r!#?h0JO4S5sQ5qQ1f!#?F$!#=U&!$F]$5t!#=|%3~O2S5u!#?W,[!#=t'!#>Z/000S5v!#=t0!$W,&!wc/w!#<d4x!#?c55w!#Wb35y!#?`+!$\t$5z!#?`/QO1O2Q4!tb2{!#?X2S!#?X6|!tR0!$Gc%!tJ-}!#?X%AO2S5~Q1hQ2y!u}'N!u}26!$1>/fD!t<461!#?N5DO2S6!uj363Q!$>N$!$`@$!#zH%S6!#Lh&62O2fIQ!$JR'!#V0&65!#?5+WO2S66Q1?fW!#>@/X!sP%7!#>C/68!#A~/HO2S69O2fU!ss&YO2S6:Q1?fZ!ss0[O!#?526;!#?58]O!#?5-6<!#62B!#=U[!$rX+6=!#=U'6=!#=SB!|R$?Q!%8l%6>Q5[!#=B-f0!v9&MO2S6?fGO2!#6m~!#6mN!$H/-5k!}]%5kQ5`O2!#Ou$XfLfF!#4p/!u;$@Q15fM!#4p$6A!#4p1!~n%6B!#4p%M!#4p&6CO2S6DQ1_Q6@Q6AQ6BQ6C!#4pAM!si+!#4p&!t,&E!#4p:!sX+6E!#4p0KO4S6FQ6DQ1f!$93$!~e'!$,C$6Gg00[LS6HQ1QfOfNO2S6IQ4kO2S6!$9N%Q6IO2!};0?O!$uW'Q!#8{$QfP!#9m'@O2!#Ms36K!#4D%4!|:$L!#4@+5w!#NY1!#5f$R!#O40!su3M!#6A5S!#6A/6N!#3W4O!#6A56N!#6A36P!#6A+!$;g$6Q!#6A/S!#6A$L!tb1R!#6A2U!#6A56S!#Ns0q!tJ3T!#6A%!yO$UQ1h!$2m$!wC,EO2S6V!v/3W!#6K/F!tF5X!#6K5FO2S6Y!tP3Zg00:LS6[Q1QfVfUO2S6\Q6VO2S6]Q5_!#>D%6V!$%+$!#>T'QfWf!sK$^Q1Rg00;FS6_Q6Yg004ZS6`Q6^Q6Y!yQ$5i!s3,O!#Ia%S6aQ5l!s>'S6b!#7c&YO!$J1+!z,&X!#7U$cQ5cO2S6d!yY%6d!s6$!uF'S6eg00<jS6fQ!sQ+g!~M$c!#Ze%!s]%9!s|&YfXO2S6hQ69O2S6i!{J%6i!#[N%!s|'jg00=QS6kQ!sQ+l!v2'9!#[K-6`Q1QfZ!#8\$m!w:&IO2S6nO!#ZK$!sy'og00>7S6pQ6mQ6nO2S6q!sk'n!sy/!tw%[fZO2S6!#p~%fJO2S6sO2Q6r!sy,tQ6`Q6rQ6sO2S6u!sc,\f[!}a+K!#9z$v!x-$!%Er+5^O2S6wQ66f@Q!$N?$!#Me&OO2S6xO2S6y!#<&+!t\$z!#;5%Ffa!|B%{!sD&[O2S6|fV!s5&\O2S6}Q1?f]Q1Ffd!sS%~!st,dO2S70Q1?fd!#<'/e!sP$7!#[+07!s\'_O2fb!s2&fO2S73Q1?fg!sh0h!sh%!%Hl/S75fA!#3u$2Q4hQ1?f<!ub&XO2S76!sK%7Q1hfHf0fLO!#nI&78!#=N5k!t1%9!#=Q'7:!t#$wQ1?f>!t#&ZO2S7;O2S7!${9&eO2S7=f1Q!$|-$A!sO&]O2S7>O2S7?!#>?Y[!#i|MS7@!xw$H!#il1S7Af0fif<!#=[+!#yD'>!#=/A!#<u$>i2T2H!#~V$Ti2U2H!#~h$U!sd=i2V2H!#Uz$Vi2W2H!ts%W!sX?X2H5!sL$Xi2Y2H!$#>$Y!sX?Z1!%->$Zi2[1q!s1$[!s+$K!s+$!#|X$=!u:%!s+$?!s+$!#?UAi2\!#q4$!$VZ$\!s+$!#q4&!#<}/6GQ6JQ6KQ6LQ6MQ6OQ6PQ6QQ6RQ6SQ6TQ6UQ6WQ6XQ6ZQ6]Q6aQ6bQ6eQ6gQ6jQ6lQ6oQ6qQ6tQ!~B%!~&/6w!yt&!y]$B!~&%!}n%6zQ!}V+aO2S7CfVQ6}Q!}>%70Q72Q7=fbQ73Q!|/+77Q78Q!{7+!z{+kO2!zx%7?Q7@Q!yD$of8!yD]!y>%!y8C!y2%!y+C!x~%!xxC!tF$Z!s+$!xnf!s+$!xd0f>f=O6!w^$!%Ov/GO!%Ov-Q1Rf!#Ym-7Df!s,$EQ1L!#8$&i2]1m!}N$]!so$!sa'5gfFO!%;G$!t2$?fGf!%Td&JQ7EQ1KfNf1!#<^+!sj%O!%HP&!te0H!te4O!te,!tb%F!tb-!t]61RfM!u@/GfG!tl1H!tl/FQ1KfO!tl7!#X2,iQ!#Ep%!s'%1QfOQ7DO!%YV/!u6&J!u64Q!t[/H!%XY'!u6?P!ui-J!u31K!u3-!sS%R!t-/I!t-%KfR!uI9!sa-7HfK!t&1L!t&15Q!ss'S!ss5!v<01QfSfRO2Q5K!s''1QfSQ7IO!%WE0Q5QfM!tC1O!uG4V!x_1Q1KfV!tO5g00P9!wd'!#DS$!s'%1QfVQ1RfU!v6/!vd$!#9W$!#Mt,XO2S7KQ15fX!#Mt$7LO!#Mt0!#T2$7MQ1<!s5&!#Mt$7NO2S7OQ1_Q7KQ7LQ7MQ7N!#MtAX!si+!#Mt&!t,&P!#Mt:!sX+7P!#Mt0VO4Q7OQ1ffY!#Mq-YO1O2Q6H!#CS&!s@&6m!s1,s!s1,v!#IA0!#u&/[!#Lt0!$572\O!$57<!sH%]!#M&/7QO!$d9?!sY$^!sY1R!$dI@!t:$7R!#MZ2!#MW+]!v'$!#MT-^!t#%S!#Aq2_O1!tmAFf`!$f$BA!sO,!ta9fN!t\%3]!#Mk/PO2S7T!tK=fQ!tFEfQO2S7U!tD2!#M]$af`O2S7VQ7TO2!#MZ+7T!#MZ3b!#<~$WQ1RQ6_Q7UQ6`Q7WQ7UO!#MP%!s3&S7X!}D,Q5l!s>'!uN&!s1%!#MM0cfbO2S7Y!t~&RO2S7ZO2S7!#c4%7[Q7Z!vV,Q6fQ7Y!s9$!sD$Z!#ML-!si%SO2S7\!t,&dfcO2S7]Q7!}S$^!{J%7^!#MV/Q6kQ!sI&!u{'\!#MK4e!#I|$_!t5&TO2S7`O!#MK-Q6pQ7_Q!s<%!sn%`!#M@4f!#H$$a!sn&!vU$bO2Q7a!sn,`Q7aQ!s<$!s]+g!#Ja$c!s]&VO2S7!t_$e!#9_0!sF&WO2S7f!w6/1Rfh!|T/g!va&g!za,i!s@%hO!$zN%!#M}%7;!sn%7=Q1?feQ1Ffl!|Q%!t&-l!t&/iO2S7j!t,$i!t,,m!sC%kO2S7lO2fa!#C3%!tX%fhQ1Ffo!t#0foO2S7mQ1?fo!#MM/p!sq%n!#3r0!t]-p!t]/!sl$p!t]$o!sj,q!s]%S7qO2fm!t?&!$Ta$fr!t<0s!sm%!%aZ/fA!#4x$!#N`2!z-$s!t^$!#NL7v!sr%!$=o'Q!#NI3!y5$u!uF2!%aq,S7vO2S7w!uF$v!t$,w!sC%x!tl$!#Nu2hO2S7y!yg%1!$pYW!$M}EQ!#}YJ!#Oi,!$~nZg00KUS7z!tM'PO3S7{O!$aHF7{!%3I/!$Ou$!%AAN?!%A;%Q1>!wk0!%H~-7|!|n&|!$~f$!#7m-!#Qz$!s+$8!}h'Q1Ff{!s`%}fzf7f8!#~[+!#KsFi2^!#OG$7!s\$^!#J?&!#K}~!#K}e!#Ke4^i2_!u@%!$`q$_i2`!s6%9!s6$`i2a7!%[u$!t;%a!s+$!%KI'!#9V'!#9o%5UQ67O!%Z>$R4f2Q!#AE&g00RVS7~Q1?!s<-!sd$!s2$f!sZ%QWS80!sG-O3Q80!%y$$!$0Y%JQ!sk%4Q!#p^+<!s2&!%+l$!#FC+!#7t%]f\O2!#]k$81!s-&2f6O2S83Q1KQ5]!s3%4!$;[$?f5Q!$1G&!%E_'Q5\Q1@Q7Q!%y6&J!t76^f]O2Q6?!s'&S85f7O2S86f0O!#{n$CS87!sz%g01C@S88Q1KQ81f6O2Q4}fL!t,2f0!#H]%]!{T,!tV$Rf!w,$!s}'g01C^f6fLO2g01DDS89!#;N$!s:$3Q1?!sC%!#K#$6!sL%kS8:!s=%O4Q8:f7fM!s?$ELQ!se+8fN!se%8!#Ap$?fN!$@:$!us$!u5%5iQ!#@h%S8;f:O2S8<Q4}fP!s2%=O!%7t$Rf!$-/-8>Q1!$t/&a!#EI/8?f:O!$@1/f9fOO3!$$1$fPQ!#Ja%!&$z%c!v2%!t^-7^f!$BU$fS!&$k&!tM$!$,o-8@!tM,d!tM1A!s[%O3i2b3HltpB112bi2c2Hn!s2$ci2d1n!w?$dQ!$un'Ffb!yH/O!y9,!td+S!$&}&KQ!tN%8AfSO2S8BO2S8C!x;'!si'L!si/f0Q1OO2Q!sM-!#M[-cO2S8DQ15fc!#M[$8EO!#M[0!vF$S8!#LC$!s5$!#M[$8GO2S8HQ1_Q8DQ8EQ8FQ8G!#M[Ac!si+!#M[&!t,&I!#M[:!sX+8I!#M[0aO4S8JQ8HQ1f!wQ%!#JG&!#gA$8KQ6H!#Cq&S8!$z2%Q7_!~X&=!#CB%!s1%e!#8K0S8M!#Mg/f!xY1NO2S8O!#Mm2g!sK1PO!#Mp6h!sK1!#Mp3S8R!#Ms5i!s\1S!#q^38T!#L?58SO!#tR28U!#My+!#iM$8V!#M|/i!{}%!#AF0jO!#My3S8W!#M|2k!#tf58!#sF0!#iW%!t^-Y!#Mv%YO2S8ZQ1hQ6z!#My/[O2S8[!tK3\!#M|/\!tF5]!#N#5!zu$^!tP3_!#N&%lfkO2S8`Q8!tA$a!#N,+8[!$LQ$8b!#N0-mflO2S8c!#N0%8^Q6`Q8cQ8^O2S8d!#N3$!s6+e!#t`,8fQ5l!sA,g!uf&8^O!#N93nfmO2S8hQ7>O2S8i!wb%8i!s6$!u@'S8jQ6fQ!sL+kQ1?Q7>!#N54!t=$l!t%&ofnO2S8mQ8!u>$!#Vo%8n!#te08oQ6kQ!sL+p!v1'l!#N;4pfoO2S8q!t;&_O2S8rO!#t`/8sQ6pQ8qQ8rO2S8t!st'r!#NA4qfpO2S8u!st&!}{$vO2S8wQ8u!sw,x!w<$uQ!sB%y!sf,rfqO2S8z!sf&aO2S8{O2S8!$Vp$!#D@,!#JQ,S8}O2S8~!w'$}Q7rO2S9!$D$%fm!#8I+t!}F/fcO2O3!%;U&Q1Rf!$J2,S9!s'$!wK%Rfu!s@/3Q7!%AI%2d!#@&%!tz$fO!#be&1fq!tC,x!tC0g!tC$Z!%Ks%7!sa&iO2S9!%FK/tO2S95Q1?ftQ!#F=&!t&&u!t&,|!t&0k!t&$p!sh&vO2S96Q1?fwQ1Ff~O!#Od/~O2S97Q1?f~Q!#NN,p+01@!u]%!&=4/!tI&y!tI+p+01!&9=0o!tL$|!t-%!sE%2S99Q1?p+01B!t43C!t^%!t1,fEfl!#O\$!%rt'!v:$!x;$:!tS%hfLf0fPO!#w;&9;!#Om4p+01!&6B+123Q1hfKf0fT!s]'!sZ2fuO2S9<!#PD-3VQ1?fCQ9<!uq'!uG$!ut0!%tE/fv!ut$2Q!%]k'!t$$x!tT$!$tO1!%qS9!%PW/3Q3b!$}TF!#OJZ!%[,-9=Q4S!$OCg!%r~'!%\D-9>!t7+?!t2+39!%0Gl12Q5[!#J'$?Q!&&C%9@!zp&4Q1@Q4U!&&m&!s:$3Q1@Q2ef5!#iV/!#PQ7!s+$!%/f3<!xq&!$EQ&!x\&zO2fz!sA,p+01EfWftfy!%/y&!u7$!#usH!#Nv$!#Pz%i2e3H1!%Rw$ei2f3H1!#;y$f!#PbA!#QV~!#QVu!s+$_!s+$`!s+$!#Q71!x,$\!#5V+c!#B?/9AfRO2S9B!$Lk&f]!y6$I!#Hq&KQ1Rfd!sX/Cf0O!$fl-F2S9D!#OO%8@f]O2Q1Of?O4Q8B!%v$-!#I`'L!&3d$9E!t+&b!t+/FQ9BO2O3eQ1KQ7[fRO2g01FNS9G!s5$fRfFQ!#G4/8KQ8LQ8MQ8OQ8RQ8TQ8UQ8VQ8WQ8XQ8YQ8ZQ8\Q8]Q8_Q8aQ8fQ8gQ8jQ8kQ8oQ8pQ8sQ8tQ8xQ!#<D$!#;~'8~Q90Q1<fcfc!%Ol$2!#bd%!z}'dO2S9HO2Q1<fefeO2fX!#8~+pO2S9IQ1?fpQ!#^O'9JQ1<fgfgO2f!$xF,xO2S9KQ1?fx!#8D-fy!#8A2S9LQ1<fifiO2fvf=!#J/$!sm'8O2S9MQ1?f8!tp&jO2S9N!#8Y&D!#zY$!x&$3S9O!#aH5}!tu%P!#8Y-C!$1M-!#8Y2mO2S9Q!#8Y/!%z/%9Q!v8%nfnO2f2Q!$W<]!&:s%K!$W<-!&:N$2`Q2aO4S9!{|%!$Gp:<f0f0!ts&7f0fp!$WE&!#3TH!sL7!s:_!s|$!~V~O5O6Q4}fR!|O&H<fRO1O!v0%!&7=$cf:f0f9f4O8i2g3Heq!s=$gf0O1Q1?f9fO!#Z}-7Vf:O2!#Sw14}fQf;O2S9SO!#VC&a!zm,!#3|+b!#3|0Tf;O!#Z;,S9UQ54!#X]%9V!$rY'!s8$3Q8=O2S9WQ9SQ!$rv,fRf<O3S9X!#3a,KQ7_f>O2S9Y!#}&%Q9C!tT,e!tT1Z!sQ%[O2S9\!#YC,Sf=O3S9]!#V>/eO2S9^Q15fe!#V>$9_O!#V>0!$<,$9`!#;3$!t;%\O2S9aO2S9bQ1_Q9^Q9_Q9`Q9a!#V>Ae!si+!#V>&!t,&c!#V>:!sX+9c!#V>0cO4S9dQ9bQ1f!#U6$!#Ra&f!sy%eQ6HQ7cQ7dO2S9f!sF&7cO!#V3'fO!#Nk0ifhO2S9gQ76O2S9h!#Qk19i!#T&%8QO2S9j!#S~+8SO!#V&6j!w_/!#T/39k!#V#5k!x:1l!#Rw39m!#V#59l!#V#39n!#V#+j!ss%o!#V#/kO!#V#5lO!#V#49p!#V#2m!#V#59q!#V#0!%2,29!%eY%f!zV$sQ1hQ6}!tM&7>!tA3t!#Uu/^!t<5u!t<08!&Wc1S9vQ6[!#SW'9w!#|i,>!#Ub$9xO!#Ub&8m!#UY&lQ6`!#S2'9yO2Q8n!#UN,9zQ5l!sF,{!#UN&lO!#UN0!#R~&9!#n]%9|!s6$!tr'S9}Q6f!sL,!#Qd$r!#UE-8vQ8w!z\%8w!#U#0:0Q6k!#S8':!u;+v!#U#18zQ8{O!#Tl/:2Q6p!s?'S:!sS'8{!#Tl4sfrO2S:!#R0&bO2S:5O2Q:4!st,6Q6`Q:4Q:5O2S:7!sc,tfsO2Q7sO2S:!#r-$2Q!#SH$9!%+k'Ffu!#>9%:9!#5A/1QfvfuO2fOO2!#d%$1KQ93!#5E+v!#N,/OO2S::O2S:;O3fLQ!#wY$1Rfw!#7W-!tB'x!{p$:<O2S:=Q!#Tg,7yO2S:>!tX3zfyO2fS!tX-1Rfy!#8Y6z!td0SO2S:?O2S:@O3f\!#U;1kO2S:AO2S:B!v9$6Q1?fvQ!#@5':C!tV3~f}O2fW!tV1}!tV7~!tV0WO2S:DO2S:EO3frQ!#Bk$y!#Te+O2S:F!tS$!#TN&A!#C0-p+01!&d`$:!%0B0:H!tq2p+01C!sU%2!$P8$!tw+!#UL%!tz4!#US%!t}-[O2S:IO2S:JO3f~!|`%!sM%2S:K!tp&D!tp3!&dl%!tm/LfEfnO!#VC5t!#70$S:MQ!#V2:!&K6+123S:NQ!%qn%?fB!sk&v!si%O!uz6I!sh%2fa!uz4H!uz:!%EF/faO2S:PO2S:QO3f1Q!%rN'!tH$y!tH%R!#RY+!$~h9!&#n+!s6$3Af2!%T{N!%Q^CL!&I:,Z!y8%!&[f':T!#VA_:SQ2V!&\]+!#V%+!%<f84O6!#VAO!#V5,4[Q1?f2f1O2f4!#9x-!#UP3!$~~&!x[1Mp+01LO2fe!x[4L!x[:!%35/S:Ufe!x@%VO3fef{fWf[O!u0%!#UzN!$#p-e!s+$!#Uf~!#Uf~!#UfWi2h1!um%hf0O1Q5_Q9]O1S:W!#I`%9YQ!#|I3e!wh18N!$hn$!#I4':X!&D}+dQ9[O2S:YQ:XQ!#Un$9\Q:Yf?Q9[Q!#E]/9eQ9fQ9iQ9jQ9kQ9mQ9nQ9oQ9pQ9qQ9rQ9sQ9tQ9uQ9vQ9wQ9zQ9{Q9}Q9~Q:0Q:1Q:2Q:3Q:6Q!#<B$!#<1-:9Q1?foQ::O2!#;3$!#:e':>Q1?fsQ:?O2!#9h$!#9T':CQ1?fwQ:DO2!#8S$!#8B':HQ1?f{Q:IO2f~Q:KQ!#69'!#5x$!#5U':O!#f?':PO2!#4H$:R!%bc6!%bf623!%bfI!s+%>Q11f5O2f5!%4F,2Q3bO4S:Z!&@a&:[!#dEY9=Q4Y!#cpCg00WjS:\!#4qT!%^\$!%m4+6!%_R`6Q2V!%qG+!srC!%5f,!v4Q3lQ4ZO7S:]!t}a!us%!&Z]TVQ!&ZO,!s$,!#gCRi2i4__x!$`a$i!s+$F!s+$M!zk:2Q5[!''}$IQ11f4f!&u&$XNS:^!#8^$Q1?f4!sI%?Q!&W8$Q12Q3?!#V<$!s]$8!#86$f!%H&-:_!#h&$Q!&?6$!sF$!$~Q,S:`f8O2S:a!#Lo0!s+>!#h_<i!#:G$!s+$M!%P7${Q:UO2S:!$iW$!#9v+\O2S:!$E|&{O2S:df{fe!sI,p+01FfVfWf[fufyfzO!#7L$!#:2~!#:2~!#:2~!#:29O2O4Q9YQ3>fefdf>!#8t~!#8t52!%-5%O!#MI%!#?L$e!#9'52Q!%^X$S!#L5%!sP%f!#9:52Q!%-h'!#y=%!#9F72Q6|Q1?f[!#x/-!#9UF2Q7CQ1?fa!#G?+!s_$!#9a%Q!#Fo8!$G=D3B!$FkM!&EBLS:g!#3H&MQ1>Q!&DS<S:hf0!|l,fef_fd!$DiP!z1-!|a~!|a~!|ag4O6Q88Q9YQ1!$@@$H^Q9YO1O6i2j2n!tu%jf0O1n10212C12Z00021112h1112d!so$C!s+$ZQ8<g00YOQ7VfPf:!#dF/aO2S:iQ15fa!#dF$:!&ws2!$zL$:!&ws&a!#6V'lO2S:mQ1_Q:iQ:jQ:kQ:!&wsBa!si+!#dF&!t,&!&ws;!sX+:!&ws1_O4S:oQ:mQ1f!#ho$!#a$&b!sy%pQ6H!$Z>&S:q!#`?&YO!#dF'\O!#]c,!$<0%!#`01:!&G8&8AO2S:s!#b9+9!$[=%!#S['8N!sd5!#`n/Q8P!#`o3:u!$:n6PO!#cm2:v!#cm+!#fv$:w!#cm/gO!#cm+74!tV3x!#ca2i!#ca5:y!#ca0h!tR3z!#ca%WO2S:{Q1hQ5V!uy/fYO2S:|O2S:}!tN1~!#cn/Z!tI4;0!tI1;!tI2;1!$:[%jfiO2S;2Q!t5$;3!#cw+:|!#cw$;4O!$:[,kfjO2S;5!$ae&;Q6`Q;5!t0$S;6!$:[$!s6+7!#d3,;8Q5l!sA,9!vz'!$\n%!#d3+!$<7%;:!wF%;:!s6$!#cN';;Q6f!sL,<Q1?!$<W%!#d3'^Q8e!zI%8e!#d30;=Q6k!$<0';>!#cP&^!ub&?!#d6,!#g'%;@!#d9-;AQ6p!sB,BQ9x!sj'nQ8m!sN,CQ9yQ11Q9!#|,&7pQ7qQ1?fKfaO2fHQ!$8|$1Rfs!#bP6t!#:b$Q!#bJ,!#|I$?fO!#|I&!#aS/gO2S;D!vk-frO2S;EQ!$^0$!#|''?fSfiO2fnQ!$8+$uQ!$7m$!s`/!xz$FQ1?f|Q1@Q9!$tI,!si%WfmO2fzQ97!#OC%@!#_B2AO!#_B1fE!#o>$!#_?2pO2S;!$z6$!#_?:!sh&!#_?$Q!#_<,9!y:%f]fs!#>,&1?fE!$64%!#>4d3B!$\&PMQ3F!|v-!$[L'fwfafWO!%pr'!#=O~!#=O~!#=O~!#=O:i2k3Hnk!tY$k!#||&Of9!#||+LQ9UQ9VQ!#{Z-!#{N/Lf1O2Q!#zs%9]!#Gx~!#Gx5!tU$9EQ!#n#+!#Gm/!sE+!#l`'!#Gb/!sE+!#kO'!#GZ/!sE+!#io$!#GOA!sT+!#gI'!#Z#&!&LGB8!&KO%!#Z#D4x!&=U-f4!sC03b!#gu-f4Q2@!$?K~VQ!&=T'!$?HG!#hOa2SQ2VQ:S!#YfI!$?t,!unRY!#\t04Z!#XC\!s+$!#X5&B012N!y#:2Q6>!$cw'1f2f4!#WE$3!#X,,5O2S;HQ4]f;!#@>-!s+8!$@p=!#W1$!s+$N!#j^'9EQ:VO3Q:bQ:cfeQ:df{!#M1,!#Vr'!&8}+!#6d~!#6d~!#6d~!#6d6!tN$!#iw$:W!#ht+1LfD!#ht~!#ht8!#D8&:!#D,%::foO2!#i+7!sQ+!'[p$Q:?fs!sQ$!#W$6!sQ&D!sQ&Dfw!#W+;!sQ&I!sQ&If{!#W,J!s`&!$`P%:Pp!#zv$!#ilQ!&[_%:O2S;I!''M?!#i>[6!#i>GQ!#i9\!$w#+!#i9C3e!#6s`N!&z#1!#i[b!#i<,3h!#gv^!s+$!#gnH6>!#gn/2O3Q!#gi-5f3!#Fg$4!s/&!$Et%!zu$Mf;!sa+9Q1@Q:_f8O!'&w/:a!zP&a!'l@$!#7CC!#7OH!#g`2:bQ:cQ:df{!#g-$e!#7F3_!#g<%!#4^$!#g<~!#g<~!#g<~!#g<>!#FP,Q1L!#FQ%!v'%!#]SNQ9GQ8;fPf:fDQ!#[9/:pQ:qQ:rQ:sQ:tQ:uQ:vQ:wQ:xQ:yQ:zQ:{Q:~Q;0Q;1Q;3Q;8Q;9Q;;Q;<Q;=Q;>Q;AQ;BQ!#R\;<fafKO2fHQ!$Oc,:!{a$<fcfMO2fV!zu+fnO2S;JQ1?fnQ!$7_&S;K!$P,$OO2fjQ!$4u-@Q7x!#Q_0<fgfQO2ftf=!#]i$2Q!$O6&7y!#Q%$!$Ns,7}!#Pr-!'0t&9N!sp%kfUO2f!}j'!#gs`!$NZE!$^[';L!#4$$!$NP<!s+$!#Q:,1<!'H>%;M!#QC7WfmfM!#QC&!}#C!sF7!s:_!zD%!s+$!$Ni{!v/$kf0O1i2l1cn3!{u$2l!tP%311000!s',i2m2c!tf%m!s+$lQ83g01I>Q81fLf6!#f_/]O2S;NQ15f]!#f_$;OO!#f_0]!ze%P!{'$!%FQ%\O2S;QO2S;RQ1_Q;NQ;OQ;PQ;Q!#f_A]!si+!#f_&!t,&S!#f_:!sX+;S!#f_0[O4S;TQ;RQ1ff^O1Q7SQ!%pV$_f^O2S;U!#Z0%NO!yS$!%d/%Q;UO!#9>&6x!s1+8;!#dB1;W!${@/`!$3v-O2S;X!$K},!#C7%!$Jf+T!#:42S;Y!#e9/9A!#cj4Z!$KX6AO2S;[!#cu2\!#fl+!#iD$;]!#fl/cO!$K[5dO!$K[4;^!#fx2e!#fx5;_!#eU0!&@92;`!#fx%SO2S;a!tY+fT!tT+7b!tH3b!#fr/V!tC5c!tC1d!tC3dQ6[!%Dj&S;e!$Kb,bQ!%IM/7!$z:&7dQ6`!$R&&O2Q7!$z+-;fQ5l!$RG';!$z+&7dO!#fO01Qfh!#b|$hQ7fO2S;!$z+%;i!s6$!#es+jQ6fQ!sL+!$z+$f!#fX-76Q9h!zA%9h!#fX1lQ6kQ!$SJ&;m!uA'6!#fX%n!#fX+!#id'o!#fX/pQ6p!sB,qQ;!&eX%Q;7Q;!&tV'S;rQ;6!s=$:!#:z&jQ7lQ7BfD!yg'Rf!%ES,S;sO2S;t!v>$Rfo!#fl,7nO2S;!'\i$!#fc%8vO2S;vQ7CfT!#f`'7!sh$wQ12Q;JQ;KQ7=fjQ!$d<$qQ!$J~';xQ12Q9KQ9!'%@&iO2fv!s2&zO2S;yQ1?f{!#f'-!#fz$S;z!}e1{fE!$X+$!#f-2lO!$FG$;|!#f-/98!#<'&S;}Q!$F83!u_$~O2S<0Q7m!$E53qO2S<1O2S<2Q4zQ!&Vo&s!$@N+!'Yp/O2fsfq!#d~~!#d~~!#d~~!#d~@S<3Q!#8Q2;VQ;WQ;XQ;YQ;ZQ;\Q;]Q;^Q;_Q;`Q;aQ;bQ;cQ;dQ;eQ;fQ;gQ;jQ;kQ;lQ;mQ;pQ;qQ!{{;1!+==+!%,O$fDQ;tQ!{Y+;vQ12Q4TQ1?f5Q8!#So$!{^$!{T/12Q3zQ1?f9Q7u!sI$!{c$!{U02Q3}Q1?f=Q94!sI$vQ;yQ!{,+!zl%!zX+<0Q!$|S,!zB%o!{?%!zZ%<2Q:gQ!$&]$!sD$sO2S<4fGf?f@!$&`~!$&`~!$&`~!$&`@!z4~!z464m!y}6u!yn53]!y_54p!yPD6:!y:+!%sE&]f\O!%sET!#R2~!#R2~!#R2j6O6Q84Q3>f]Q5\f6!#4J~!#4J74mQ!'?3&n!#9N%!#4N6!+<d$KQ1Ffr!sM&!yb4:e!yb5:f!#44F!&Ao$Y!#{~-!#446!#;L&f]fWf\!$7k~!$7k~!$7k~!$7kD!tR$b!#y;$<Q!%S;$f5!#y@-!%RM%1Q6_Q5^!#A[&!#CQ'<5O2S<6!y^&!#L<%!#of%85f!+SL+D!{2:!#KM%!$'v+!#KK'!t2,7!#B1%<5!#Iy0!#K@0!sV%!%lU?!sg0!%oL+9T!tG/9A!#Lh18AO2S<8!tJ>9Z!%o<E9!%k`,!tM0!#Mp&!#N?/e!#N?6f!#N?4!#N<2g!%ppJg!vz%9!ta7fU!t\%5!%rB&7f!tD=fX!t?@76!t026[!#LA&!#N/,f!#N/09g!#N/&6Q6`!#L4&O2Q9hO!%pB/!s@&!tu'6O2S<:Q!#N+-!#L/&<!'jj%<;!s6$!tc'Q6f!sI'Q1?!$7K%!#Mu';Q;7!#Mu$;7Q!%ol2!$6y%!u9';!$rV2!$6P$!#Mi,Q6p!s<+8b!sP&8eQ8c!sH+8d!s:$i!|_&!#M;$;s!w},oO!$4u'!#Mr'1!$tn$<<!uX&<Q6_Q8r!{U$O2O2fFQ!%l?$1Rf!'&@,S<!x}-!#7n%S<>Q!#N;,!#bh$!t9-5!#N9$<!#WW%<?!wk$s!t9,V!#Nb+!%k\%9IQ9J!sk09Q;DO2S<@!sk&@Q6_Q;D!sk,lQ!$6e$sQ!$Lx&!v'$yQ1?fzQ1@Q7}!#c^0!t'-=Q:!}f$!}|&<AQ6_Q:A!t',xQ!$70$}!#O[/!%Gs%!$6]/h!#OU0;~O!%F1,RO!%3w3:G!#OY&Q!#OV,;G!tp2CQ!#O@$B!tp&BQ6_Q<1!tp,!#Os+<4O2!$,cE!'S+%g01Jm!s-%KV!sN$EO2Q;I!'RO'!$-,@!'oJ$!$nt/4!%F3I!$O?O!$-Rs!'o3+<C!$-UG!t}E9=!t}{XQ!%Ge'!#yi1!sw\!%r6+NO3S<D!#xH'!sa?<DQ2Vg00bR!sc$Ng00c5Q11Q4vg00cX!{o%3!'D1'!$aA`!s+$!#xC=M!%r|%9@f!#7u$f3f4O2Q;H!s<$Mf:!|S26f7O2S<E!|R&EQ6_f7!|Q+!#:J-!s+>!$0AC!#Yl$u!#Yl+!+^U/O!t^%!s?,\O2fu!s7-9<fGf1f2fXf?fofs!$0Y~!$0Y~!$0Y~!$0Y4i2n!%ta%!%A:$ni2o!s7&!#Pa$o!s+$!%tr382O2S<FQ1?Q82Q<6O2O2e!#80%5gO2S<Gg00d6Q1E!&op+Q!#[H~!#[H6<7!#Mi4<7!#MV4<7!#MV4<7!#MVC<7!#M@'!'@PcXQ2PO!%FP,!'@E6<7!'@E&!{;~!{;~!{;~!{;0!s+$!%F|-12Q!zj,!$Nm$!#N3'2h!+]~&LO2Q86Q9GQ85Q7Gf7f0!#v|/^O2S<HQ15f^!#v|$<IO!#v|0!&<\$<!%dC$!&=t%\O2S<KO2S<LQ1_Q<HQ<IQ<JQ<K!#v|A^!si+!#v|&!t,&M!#v|:!sX+<M!#v|0\O4Q<LQ1ff_O!$^Z,_O1!&Ar$1Qf`f_O2S<N!#ve-<N!s1+7T!s1,X!#Kf2!$^R$?O!#O?-!#sS+;[!#M\=8A!#PS@8!#O+77I!t:/5QO!#N|1RfT!#90-!tN>7J!#O$E7JO!#P\;!#PJ%hQ9e!tR&!#OM/!#PD5h!#PDA!$`?/!#P5+V!t5%66Q<:!t,;fY!t$@:|!#P,4!#O;&5_Q;n!#Oz';2!#Oz%:|Q;oO2Q<;!#Or0!#O,&:!+PO+!#N}%?Q;7Q7;O!#O\0!#N}&?!#Nz%!|F'8[Q!$^j$<Q;:!#O\3!#O#4d!#OI2!$^L$Q!$^;'8iQ8h!sH+;@!s:$nQ!#Y&-1Rf0!#O+%O!#@a%O!yP,_!yP1Q1<Q8>fJO2f!#;E,<=O2Q<>Q1<Q9FfLO2fIQ!#O1,7!&K9%9CfNO2fWQ12Q!&>''!$tH%!sp$Rff!t=,fPO2fk!t3+f!&qc$fwQ1@Q:<!#AA27gfRO2fuf?!%`V$!$2S,4!#MR&F!%ZK8;z!#MR-!&=|&:A!t#&ifVO2f1!$CuG;IQ4N!#L[B!%-:$!#L[$@!%-[-!$SC[<C!$D1G!$CrCX!+r[L!%,7[2[Q4Z!tzb!+`6/M!u4'PO3Q!+up$!u8H!+t0+!t;A7{!v70!#KQ2!$7rB!s+$!$DtT!zY$f3O2!$D{$<f4!+qp$!s=$6!#37%S!'MQ$I!%nZ':`f6O2O3Q3!+R:$R!%,`-f7!#Kde!%,85n!#Kj+@!#Kj:@!#>:%Q;~!s8,fxfXfnfPfRfhflfmf8!%,9&!#CEB!sF7!s:s!t8$!#Bivn!s+$!#Jh/O5O6i2p6Hsmall!s:$pQ84g01L?!#qG~!#qG<<Q!#q?$fG!#q?7<!#`G%fK!#~c7<!#7~%!$C`%!#~_2<!#_C%fS!#~[F<!#qE+fY!#qE,1!$CDY;L!~W+!$Bo&!$m'J<!,D1$Q!$Bl9]!#ry,!$m9~!$m9~!$m9~!$m9Gq3Hg!us%qf0O1n200212C!tQ%2!$Cr-r2b!tb%!&vG$Ci2s2H!x8%s!sg$c!s+$dO3i2t2S!%Hc$ti2u2S!#>C$u!v0B?i2v2S!%{p$v!v6B3i2w5Hhmo!$Na$wQ51Q5j!'Fp%O2g01MnQ5jf;Q!'Bu/5tQ5uQ5vQ5xQ5yQ5zQ5{Q5|Q5}Q5~Q60Q61Q!'>b'64Q3|!'>L$!'>>$66Q68!#AV%HO2fUQ6:Q!'=-$6<!$6|-MQ7RO2fMfKO!'f\~!'f\P3O6Q5a!%{P+i2x2_!,'Y$x!$RbK!'fb'GfFO2S<PQ4|O3f1O6g01N!&q2'Q1n!wK$!s0%!'Kj+1PQ<PQ!+NR+QfGQ1RfF!#Fu/3ei2y3Hpk!tB$yi2z5Hsca!#7o$zi2{3Hhj!s3${i2|3Hh!sO%|i2}2H!s2%}i2~5Hkde!,1z$~i301!s@$30i315Hone!zr$31i326Hclear!s6$2!zbD332Ht!sR$3!sRC!s+$1!sL712H!x1'hi342HC!sx$4i352Hw!s2$5i361!s=%6i371!s<%7o").
Qed.

Theorem it_rev_incr_last : forall (w : nat),
  (0 < w <= 16)%nat ->
  it_rev_incr (brv w (2 ^ Z.of_nat w - 1)) (Z.of_nat w) = 0.
Proof.
  intros w Hw.
  assert (Hall : forall j, 0 <= j <= Z.of_nat w - 1 ->
                 Z.testbit (brv w (2 ^ Z.of_nat w - 1)) j = true).
  { intros j Hj. rewrite brv_testbit by lia.
    replace (2 ^ Z.of_nat w - 1) with (Z.ones (Z.of_nat w)) by (rewrite Z.ones_equiv; lia).
    rewrite Z.testbit_ones by lia.
    destruct (Z.leb_spec 0 (Z.of_nat w - 1 - j)); destruct (Z.ltb_spec (Z.of_nat w - 1 - j) (Z.of_nat w)); cbn; lia. }
  unfold it_rev_incr. rewrite Z.shiftl_1_l.
  rewrite (shift_down_all (Z.to_nat (Z.of_nat w - 1)) 17%nat _ (Z.of_nat w - 1));
    try lia; [reflexivity | exact Hall].
Qed.


Lemma brv_mod_pow2 : forall (w u : nat) (C : Z),
  (u <= w)%nat -> 0 <= C ->
  brv w C mod 2 ^ Z.of_nat u = brv u (C / 2 ^ Z.of_nat (w - u)).
Proof.
  intros w u C Huw HC.
  assert (Hp : 0 < 2 ^ Z.of_nat u) by (apply Z.pow_pos_nonneg; lia).
  apply Z.bits_inj'. intros n Hn.
  destruct (Z.ltb_spec n (Z.of_nat u)) as [Hlt|Hge].
  - rewrite Z.mod_pow2_bits_low by lia.
    rewrite brv_testbit by lia. rewrite brv_testbit by lia.
    rewrite Z.div_pow2_bits by lia. f_equal. lia.
  - rewrite Z.mod_pow2_bits_high by lia.
    symmetry. apply brv_testbit_high. lia.
Qed.

Lemma brv_inj : forall (u : nat) (X Y : Z),
  0 <= X < 2 ^ Z.of_nat u -> 0 <= Y < 2 ^ Z.of_nat u ->
  brv u X = brv u Y -> X = Y.
Proof.
  intros u X Y HX HY H.
  assert (Hw : rev (write_bits u X) = rev (write_bits u Y))
    by (rewrite <- !write_bits_brv; now rewrite H).
  assert (Hw' : write_bits u X = write_bits u Y)
    by (rewrite <- (rev_involutive (write_bits u X)), Hw, rev_involutive; reflexivity).
  rewrite <- (bits_val_write_bits u X HX), <- (bits_val_write_bits u Y HY).
  now rewrite Hw'.
Qed.


Lemma it_rev_incr_succZ : forall (w C : Z),
  1 <= w <= 16 -> 0 <= C < 2 ^ w - 1 ->
  it_rev_incr (brv (Z.to_nat w) C) w = brv (Z.to_nat w) (C + 1).
Proof.
  intros w C Hw HC.
  assert (Hid : Z.of_nat (Z.to_nat w) = w) by lia.
  pose proof (it_rev_incr_succ (Z.to_nat w) C ltac:(lia) ltac:(rewrite Hid; lia)) as H.
  rewrite Hid in H. exact H.
Qed.

Lemma it_rev_incr_lastZ : forall (w : Z),
  1 <= w <= 16 -> it_rev_incr (brv (Z.to_nat w) (2 ^ w - 1)) w = 0.
Proof.
  intros w Hw.
  assert (Hid : Z.of_nat (Z.to_nat w) = w) by lia.
  pose proof (it_rev_incr_last (Z.to_nat w) ltac:(lia)) as H.
  rewrite Hid in H. exact H.
Qed.

Lemma brv_0 : forall w, brv w 0 = 0.
Proof.
  intro w. unfold brv.
  assert (Hz : write_bits w 0 = repeat false w).
  { induction w as [|w IH]; [reflexivity|].
    cbn [write_bits repeat]. rewrite Zdiv_0_l. now rewrite IH. }
  rewrite Hz, rev_repeat_false. apply bits_val_repeat_false.
Qed.



Lemma it_scan_loopZ_eq : forall (k : nat) (n : Z) (f : nat) (huff : Z),
  Z.of_nat k + 2 <= n -> (k + 2 <= f)%nat ->
  loopZ n (fun incr => if negb (Z.land huff incr =? 0) then (true, Z.shiftr incr 1) else (false, incr))
        (2 ^ Z.of_nat k)
  = it_shift_down f huff (2 ^ Z.of_nat k).
Proof.
  induction k as [|k IH]; intros n f huff Hn Hf.
  - rewrite loopZ_step by lia. destruct f as [|f]; [lia|]. cbn [it_shift_down].
    change (2 ^ Z.of_nat 0) with 1.
    destruct (Z.land huff 1 =? 0) eqn:E; cbn [negb].
    + reflexivity.
    + rewrite shiftr_1_1. rewrite loopZ_step by lia. rewrite Z.land_0_r. cbn.
      destruct f as [|f]; cbn [it_shift_down]; [reflexivity|]. rewrite Z.land_0_r. reflexivity.
  - rewrite loopZ_step by lia. destruct f as [|f]; [lia|]. cbn [it_shift_down].
    destruct (Z.land huff (2 ^ Z.of_nat (S k)) =? 0) eqn:E; cbn [negb].
    + reflexivity.
    + rewrite shiftr_pow2_1 by lia.
      replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
      apply IH; lia.
Qed.

Lemma it_incr_back_eq : forall huff len, 1 <= len <= 16 ->
  it_incr_back huff len = it_shift_down 17 huff (Z.shiftl 1 (len - 1)).
Proof.
  intros huff len Hlen. unfold it_incr_back.
  assert (Hs : shl32 1 (len - 1) = 2 ^ Z.of_nat (Z.to_nat (len - 1))).
  { unfold shl32. rewrite Z.shiftl_1_l. rewrite Z2Nat.id by lia. apply wrap32_id.
    split; [apply Z.pow_nonneg; lia|].
    apply Z.le_lt_trans with (m := 2 ^ 15); [apply Z.pow_le_mono_r; lia | reflexivity]. }
  rewrite Hs. rewrite Z.shiftl_1_l.
  replace (2 ^ (len - 1)) with (2 ^ Z.of_nat (Z.to_nat (len - 1))) by (rewrite Z2Nat.id by lia; reflexivity).
  apply it_scan_loopZ_eq; lia.
Qed.

Lemma it_huff_next_eq : forall huff len, 1 <= len <= 16 ->
  (let incr := it_incr_back huff len in
   if negb (incr =? 0) then Z.land huff (incr - 1) + incr else 0) = it_rev_incr huff len.
Proof.
  intros huff len Hlen. cbv zeta. rewrite it_incr_back_eq by exact Hlen.
  unfold it_rev_incr. destruct (_ =? 0); reflexivity.
Qed.
