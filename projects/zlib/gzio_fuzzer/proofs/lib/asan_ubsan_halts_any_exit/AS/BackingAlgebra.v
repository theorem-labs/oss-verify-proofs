(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/BackingAlgebra.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 50 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanCeil.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BackingAlgebra () := KReplay.lz_vm "##NYI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init5Logic2eq00I!tP=Z00C56Stdlib6ZArith6BinInt1Z6moduloC!uY@;bv_unsignedC4ELinuxProcessSemantics?!s<25State9page_size!v@>Z01!tn<2lt!sB>e!sB<3add!sC=pow!t^@2!v-AD!v--_in_range!wa83and00!stA:bv_!wL$us!u$<7di!sK$C4!sG&9micromega;ZifyClasses7rew_iff!sn<4of_N!skB9and_morph!sOB6eq_iffK!zR;1!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!|w>N00!si69SatDivModCZ_mod_nonneg!s,&!wq<>pow_pos!sN&!yu84True!~<>:pow!t6'!z]8no!|m=3mul!sC=div!sC<=mod!u1$bound!u029Datatypes:comparison!#6@-!sL>2K!u|=1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2AS9LiaFastAS9zify_don!#3k<7!ti%e!u2<4list01I!y'5:ZM!yy,!s|$!u$$!#7n-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'!{R7!su%5eKi!xf>4uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_s!|S@4bool!|M>!sF%1!t@A=!t@0C!y[<4f!xF5!}:%5False!#5VDdiv!#5V1!st76eq_ind!#8i8!sB%_r!#4J<sub!|5@2!xzE3!sIE5!sIE!#C[G!zXF4!ub<9div_add_l!uh@3!#?@Aul!yw=prod!#9Z=3ltb!#5WA2K!t'A1!#AW@7Z_to_bvC3!sL%7tactics<f_equal_help!siA5bv_eq!#8pg>BackingAlgebra6fg_lit!#4[E8!sJF5!#41H3!sMI!z`F7!wa<6opti!#<b$!u,D3!}`85proj2!yO<6ltb_lt!#JoP=lazy_interior".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.

Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Fixpoint zcount (P : Z -> bool) (lo : Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k => (if P lo then 1 else 0) + zcount P (lo + 1) k
  end.

Lemma zcount_nonneg : forall P lo n, 0 <= zcount P lo n.
Proof. intros P lo n. revert lo. induction n; intros lo; cbn; [lia|]. destruct (P lo); specialize (IHn (lo+1)); lia. Qed.

Lemma zcount_le_len : forall P lo n, zcount P lo n <= Z.of_nat n.
Proof.
  intros P lo n. revert lo. induction n; intros lo; [cbn; lia|].
  cbn [zcount]. rewrite Nat2Z.inj_succ. destruct (P lo); specialize (IHn (lo+1)); lia.
Qed.

Lemma zcount_mono : forall P Q lo n,
  (forall x, lo <= x < lo + Z.of_nat n -> P x = true -> Q x = true) ->
  zcount P lo n <= zcount Q lo n.
Proof.
  intros P Q lo n. revert lo. induction n; intros lo H; [cbn; lia|].
  cbn [zcount]. rewrite Nat2Z.inj_succ in H.
  assert (IH := IHn (lo + 1) ltac:(intros x Hx; apply H; lia)).
  destruct (P lo) eqn:EP.
  - rewrite (H lo ltac:(lia) EP). lia.
  - destruct (Q lo); lia.
Qed.

Lemma zcount_ext : forall P Q lo n,
  (forall x, lo <= x < lo + Z.of_nat n -> P x = Q x) ->
  zcount P lo n = zcount Q lo n.
Proof.
  intros P Q lo n H.
  pose proof (zcount_mono P Q lo n ltac:(intros x Hx HP; rewrite <- (H x Hx); exact HP)).
  pose proof (zcount_mono Q P lo n ltac:(intros x Hx HQ; rewrite (H x Hx); exact HQ)). lia.
Qed.

Lemma zcount_or_le : forall P Q lo n,
  zcount (fun x => P x || Q x) lo n <= zcount P lo n + zcount Q lo n.
Proof.
  intros P Q lo n. revert lo. induction n; intros lo; [cbn; lia|].
  cbn [zcount]. specialize (IHn (lo + 1)). destruct (P lo), (Q lo); cbn [orb]; lia.
Qed.

Lemma zcount_and_split : forall P Q lo n,
  zcount P lo n = zcount (fun x => P x && Q x) lo n + zcount (fun x => P x && negb (Q x)) lo n.
Proof.
  intros P Q lo n. revert lo. induction n; intros lo; [cbn; lia|].
  cbn [zcount]. specialize (IHn (lo + 1)). destruct (P lo), (Q lo); cbn [andb negb]; lia.
Qed.

Lemma zcount_const_false : forall lo n, zcount (fun _ => false) lo n = 0.
Proof. intros lo n. revert lo. induction n; intros; cbn; [lia|]. rewrite IHn. lia. Qed.

Lemma zcount_const_true : forall lo n, zcount (fun _ => true) lo n = Z.of_nat n.
Proof. intros lo n. revert lo. induction n; intros; [cbn; lia|]. cbn [zcount]. rewrite Nat2Z.inj_succ, IHn. lia. Qed.

Lemma zcount_false : forall P lo n,
  (forall x, lo <= x < lo + Z.of_nat n -> P x = false) -> zcount P lo n = 0.
Proof. intros P lo n H. rewrite (zcount_ext P (fun _ => false) lo n H). apply zcount_const_false. Qed.

Lemma zcount_true : forall P lo n,
  (forall x, lo <= x < lo + Z.of_nat n -> P x = true) -> zcount P lo n = Z.of_nat n.
Proof. intros P lo n H. rewrite (zcount_ext P (fun _ => true) lo n H). apply zcount_const_true. Qed.

Lemma zcount_split : forall P lo n1 n2,
  zcount P lo (n1 + n2) = zcount P lo n1 + zcount P (lo + Z.of_nat n1) n2.
Proof.
  intros P lo n1 n2. revert lo. induction n1; intros lo.
  - cbn [zcount Nat.add]. rewrite Z.add_0_r. reflexivity.
  - cbn [zcount Nat.add]. rewrite IHn1, Nat2Z.inj_succ.
    replace (lo + 1 + Z.of_nat n1) with (lo + Z.succ (Z.of_nat n1)) by lia. lia.
Qed.

Definition B (p : word * word) : Z := bv_unsigned (fst p).
Definition S (p : word * word) : Z := bv_unsigned (snd p).

Definition in_rng (lo hi x : Z) : bool := (lo <=? x) && (x <? hi).
Definition in_iv (p : word * word) (x : Z) : bool := in_rng (B p) (B p + S p) x.

Definition covered (C : list (word * word)) (x : Z) : bool := existsb (fun c => in_iv c x) C.

Definition iv_count (P : Z -> bool) (p : word * word) : Z := zcount P (B p) (Z.to_nat (S p)).

Definition iv_wf (p : word * word) : Prop := B p + S p <= 2 ^ 64.

Lemma S_range : forall p, 0 <= S p < 2 ^ 64.
Proof. intros p. unfold S. exact (bv_unsigned_in_range _ (snd p)). Qed.

Lemma fg_lit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. exact Hz. Qed.

Lemma live_bytes_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a s] l1 IH]; intros; cbn -[Z.add]; [lia|rewrite IH; lia]. Qed.

Fixpoint sum_count (P : Z -> bool) (l : list (word * word)) : Z :=
  match l with
  | [] => 0
  | q :: r => iv_count P q + sum_count P r
  end.

Lemma sum_count_app : forall P l1 l2, sum_count P (l1 ++ l2) = sum_count P l1 + sum_count P l2.
Proof. induction l1; intros; cbn -[Z.add]; [lia|rewrite IHl1; lia]. Qed.

Lemma sum_count_nonneg : forall P l, 0 <= sum_count P l.
Proof. induction l; cbn -[Z.add]; [lia|]. pose proof (zcount_nonneg P (B a) (Z.to_nat (S a))). unfold iv_count. lia. Qed.

Lemma sum_count_mono : forall P Q l,
  (forall x, P x = true -> Q x = true) -> sum_count P l <= sum_count Q l.
Proof.
  intros P Q l H. induction l; cbn -[Z.add]; [lia|].
  pose proof (zcount_mono P Q (B a) (Z.to_nat (S a)) ltac:(intros; auto)). unfold iv_count. lia.
Qed.

Lemma sum_count_ext : forall P Q l,
  (forall x, P x = Q x) -> sum_count P l = sum_count Q l.
Proof.
  intros P Q l H. induction l; cbn -[Z.add]; [lia|].
  unfold iv_count. rewrite (zcount_ext P Q) by (intros; apply H). lia.
Qed.

Lemma sum_count_or_le : forall P Q l,
  sum_count (fun x => P x || Q x) l <= sum_count P l + sum_count Q l.
Proof.
  intros P Q l. induction l; cbn -[Z.add]; [lia|].
  pose proof (zcount_or_le P Q (B a) (Z.to_nat (S a))). unfold iv_count in *. lia.
Qed.

Lemma live_bytes_sum_count : forall l, live_bytes l = sum_count (fun _ => true) l.
Proof.
  induction l as [|[b s] l IH]; cbn -[Z.add]; [lia|].
  unfold iv_count, B, S. cbn [fst snd]. rewrite zcount_const_true, IH.
  pose proof (bv_unsigned_in_range 64 s). rewrite Z2Nat.id by lia. reflexivity.
Qed.

Definition ivs_wf (l : list (word * word)) : Prop := forall q, In q l -> iv_wf q.

Lemma ivs_wf_nil : ivs_wf [].
Proof. intros q []. Qed.
Lemma ivs_wf_cons : forall p l, iv_wf p -> ivs_wf l -> ivs_wf (p :: l).
Proof. intros p l Hp Hl q [<-|Hq]; auto. Qed.
Lemma ivs_wf_cons_inv : forall p l, ivs_wf (p :: l) -> iv_wf p /\ ivs_wf l.
Proof. intros p l H. split; [apply H; now left|intros q Hq; apply H; now right]. Qed.
Lemma ivs_wf_app : forall l1 l2, ivs_wf l1 -> ivs_wf l2 -> ivs_wf (l1 ++ l2).
Proof. intros l1 l2 H1 H2 q Hq. apply in_app_iff in Hq as [Hq|Hq]; auto. Qed.

Lemma ivs_wf_filter : forall f l, ivs_wf l -> ivs_wf (List.filter f l).
Proof. intros f l H q Hq. apply filter_In in Hq as [Hq _]. auto. Qed.

Ltac in_rng_tf :=
  intros x Hx; unfold in_rng;
  first [ rewrite (proj2 (Z.leb_gt _ _)) by lia; cbn [andb negb]; first [reflexivity | rewrite ?andb_true_r; reflexivity]
        | rewrite (proj2 (Z.leb_le _ _)) by lia; rewrite (proj2 (Z.ltb_ge _ _)) by lia; cbn [andb negb]; first [reflexivity | rewrite ?andb_true_r, ?andb_false_r; reflexivity]
        | rewrite (proj2 (Z.leb_le _ _)) by lia; rewrite (proj2 (Z.ltb_lt _ _)) by lia; cbn [andb negb]; first [reflexivity | rewrite ?andb_true_r, ?andb_false_r; reflexivity] ].

Lemma count_outside_gen : forall P lo hi A Z_,
  0 <= Z_ -> lo <= hi ->
  zcount (fun x => P x && negb (in_rng lo hi x)) A (Z.to_nat Z_)
  = (if A <? lo then zcount P A (Z.to_nat (Z.min Z_ (lo - A))) else 0)
    + (if hi <? A + Z_ then zcount P (Z.max A hi) (Z.to_nat (A + Z_ - Z.max A hi)) else 0).
Proof.
  intros P lo hi A Z_ HZ Hlh.
  destruct (A <? lo) eqn:El; destruct (hi <? A + Z_) eqn:Er;
    rewrite ?Z.ltb_lt, ?Z.ltb_ge in El, Er.
  - destruct (Z.le_gt_cases (lo - A) Z_) as [H1|H1]; [|lia].
    replace (Z.to_nat Z_) with (Z.to_nat (lo - A) + (Z.to_nat (hi - lo) + Z.to_nat (A + Z_ - hi)))%nat by lia.
    rewrite !zcount_split.
    rewrite (zcount_ext _ P A) by in_rng_tf.
    rewrite (zcount_false _ (A + _)) by in_rng_tf.
    rewrite (zcount_ext _ P (A + _ + _)) by in_rng_tf.
    rewrite (Z.min_r Z_ (lo - A) H1), (Z.max_r A hi) by lia.
    rewrite !Z2Nat.id by lia.
    replace (A + (lo - A) + (hi - lo)) with hi by lia.
    replace (A + Z_ - hi) with (A + Z_ - hi) by lia. lia.
  - destruct (Z.le_gt_cases (A + Z_) lo) as [H1|H1].
    + rewrite (zcount_ext _ P) by in_rng_tf. rewrite (Z.min_l Z_ (lo - A)) by lia. lia.
    + replace (Z.to_nat Z_) with (Z.to_nat (lo - A) + Z.to_nat (A + Z_ - lo))%nat by lia.
      rewrite zcount_split.
      rewrite (zcount_ext _ P A) by in_rng_tf.
      rewrite (zcount_false _ (A + _)) by in_rng_tf.
      rewrite (Z.min_r Z_ (lo - A)) by lia. lia.
  - destruct (Z.le_gt_cases hi A) as [H1|H1].
    + rewrite (zcount_ext _ P) by in_rng_tf. rewrite (Z.max_l A hi) by lia.
      replace (A + Z_ - A) with Z_ by lia. lia.
    + replace (Z.to_nat Z_) with (Z.to_nat (hi - A) + Z.to_nat (A + Z_ - hi))%nat by lia.
      rewrite zcount_split.
      rewrite (zcount_false _ A) by in_rng_tf.
      rewrite (zcount_ext _ P (A + _)) by in_rng_tf.
      rewrite (Z.max_r A hi) by lia. rewrite !Z2Nat.id by lia.
      replace (A + (hi - A)) with hi by lia. lia.
  - rewrite zcount_false by in_rng_tf. lia.
Qed.

Lemma count_inside : forall lo hi A Z_,
  0 <= Z_ -> lo <= hi ->
  zcount (in_rng lo hi) A (Z.to_nat Z_) <= hi - lo.
Proof.
  intros lo hi A Z_ HZ Hlh.
  pose proof (zcount_and_split (fun _ => true) (in_rng lo hi) A (Z.to_nat Z_)) as Hsplit.
  cbn [andb] in Hsplit. rewrite zcount_const_true, Z2Nat.id in Hsplit by lia.
  rewrite (zcount_ext (fun x => negb (in_rng lo hi x)) (fun x => true && negb (in_rng lo hi x))) in Hsplit by reflexivity.
  rewrite (count_outside_gen (fun _ => true) lo hi A Z_ HZ Hlh) in Hsplit.
  rewrite !zcount_const_true in Hsplit.
  rewrite (zcount_ext (fun x => in_rng lo hi x) (in_rng lo hi)) in Hsplit by reflexivity.
  destruct (A <? lo) eqn:El; destruct (hi <? A + Z_) eqn:Er;
    rewrite ?Z.ltb_lt, ?Z.ltb_ge in El, Er; rewrite ?Z2Nat.id in Hsplit by lia; lia.
Qed.

Lemma iv_subtract_sem : forall a sz lo hi,
  iv_wf (a, sz) -> lo <= hi ->
  (forall q, In q (iv_subtract a sz lo hi) -> iv_wf q)
  /\ (forall P, sum_count P (iv_subtract a sz lo hi)
        = iv_count (fun x => P x && negb (in_rng lo hi x)) (a, sz))
  /\ (forall x, covered (iv_subtract a sz lo hi) x = in_iv (a, sz) x && negb (in_rng lo hi x)).
Proof.
  intros a sz lo hi Hwf Hlh. unfold iv_wf, iv_count, B, S in *. cbn [fst snd] in *.
  pose proof (bv_unsigned_in_range 64 a) as Ha. pose proof (bv_unsigned_in_range 64 sz) as Hs.
  unfold bv_modulus in Ha, Hs.
  set (A := bv_unsigned a) in *. set (Z_ := bv_unsigned sz) in *.
  unfold iv_subtract. cbv zeta. fold A. fold Z_.
  destruct (A <? lo) eqn:El; destruct (hi <? A + Z_) eqn:Er;
    pose proof El as El'; pose proof Er as Er';
    rewrite ?Z.ltb_lt, ?Z.ltb_ge in El', Er'; cbn [app].
  -
    assert (E1 : bv_unsigned (Z_to_bv 64 (Z.min Z_ (lo - A))) = Z.min Z_ (lo - A)) by (apply fg_lit; lia).
    assert (E2 : bv_unsigned (Z_to_bv 64 (Z.max A hi)) = Z.max A hi) by (apply fg_lit; lia).
    assert (E3 : bv_unsigned (Z_to_bv 64 (A + Z_ - Z.max A hi)) = A + Z_ - Z.max A hi) by (apply fg_lit; lia).
    split; [|split].
    + intros q [<-|[<-|[]]]; cbn [fst snd]; rewrite ?E1, ?E2, ?E3; lia.
    + intros P. cbn [sum_count]. unfold iv_count, B, S. cbn [fst snd]. fold A. rewrite E1, E2, E3.
      rewrite (count_outside_gen P lo hi A Z_) by lia. rewrite El, Er. lia.
    + intros x. unfold covered, in_iv, in_rng, B, S. cbn [existsb fst snd]. fold A. fold Z_. rewrite E1, E2, E3, orb_false_r.
      apply Bool.eq_true_iff_eq.
      rewrite orb_true_iff, !andb_true_iff, negb_true_iff, andb_false_iff, !Z.leb_le, !Z.ltb_lt, Z.leb_gt, Z.ltb_ge. lia.
  -
    assert (E1 : bv_unsigned (Z_to_bv 64 (Z.min Z_ (lo - A))) = Z.min Z_ (lo - A)) by (apply fg_lit; lia).
    split; [|split].
    + intros q [<-|[]]; cbn [fst snd]; rewrite ?E1; lia.
    + intros P. cbn [sum_count]. unfold iv_count, B, S. cbn [fst snd]. fold A. rewrite E1.
      rewrite (count_outside_gen P lo hi A Z_) by lia. rewrite El, Er. lia.
    + intros x. unfold covered, in_iv, in_rng, B, S. cbn [existsb fst snd]. fold A. fold Z_. rewrite E1, orb_false_r.
      apply Bool.eq_true_iff_eq.
      rewrite !andb_true_iff, negb_true_iff, andb_false_iff, !Z.leb_le, !Z.ltb_lt, Z.leb_gt, Z.ltb_ge. lia.
  -
    assert (E2 : bv_unsigned (Z_to_bv 64 (Z.max A hi)) = Z.max A hi) by (apply fg_lit; lia).
    assert (E3 : bv_unsigned (Z_to_bv 64 (A + Z_ - Z.max A hi)) = A + Z_ - Z.max A hi) by (apply fg_lit; lia).
    split; [|split].
    + intros q [<-|[]]; cbn [fst snd]; rewrite ?E2, ?E3; lia.
    + intros P. cbn [sum_count]. unfold iv_count, B, S. cbn [fst snd]. rewrite E2, E3.
      rewrite (count_outside_gen P lo hi A Z_) by lia. rewrite El, Er. lia.
    + intros x. unfold covered, in_iv, in_rng, B, S. cbn [existsb fst snd]. fold A. fold Z_. rewrite E2, E3, orb_false_r.
      apply Bool.eq_true_iff_eq.
      rewrite !andb_true_iff, negb_true_iff, andb_false_iff, !Z.leb_le, !Z.ltb_lt, Z.leb_gt, Z.ltb_ge. lia.
  -
    split; [|split].
    + intros q [].
    + intros P. cbn [sum_count]. unfold iv_count, B, S. cbn [fst snd].
      rewrite (count_outside_gen P lo hi A Z_) by lia. rewrite El, Er. lia.
    + intros x. unfold covered, in_iv, in_rng, B, S. cbn [existsb fst snd]. fold A. fold Z_.
      symmetry. apply andb_false_iff.
      destruct (Z.lt_ge_cases x A); [left|]. { apply andb_false_iff. left. apply Z.leb_gt. lia. }
      destruct (Z.lt_ge_cases x (A + Z_)); [right|left].
      { apply negb_false_iff. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
      apply andb_false_iff. right. apply Z.ltb_ge. lia.
Qed.

Lemma maps_subtract_sem : forall l lo hi,
  ivs_wf l -> lo <= hi ->
  ivs_wf (maps_subtract l lo hi)
  /\ (forall P, sum_count P (maps_subtract l lo hi)
        = sum_count (fun x => P x && negb (in_rng lo hi x)) l)
  /\ (forall x, covered (maps_subtract l lo hi) x = covered l x && negb (in_rng lo hi x)).
Proof.
  induction l as [|[a sz] l IH]; intros lo hi Hwf Hlh.
  - cbn. split; [apply ivs_wf_nil|]. split; [reflexivity|]. intros; reflexivity.
  - apply ivs_wf_cons_inv in Hwf as [Ha Hl].
    destruct (IH lo hi Hl Hlh) as (W & Sm & Cv).
    destruct (iv_subtract_sem a sz lo hi Ha Hlh) as (W1 & Sm1 & Cv1).
    cbn [maps_subtract]. split; [|split].
    + apply ivs_wf_app; [intros q Hq; apply W1; exact Hq|exact W].
    + intros P. rewrite sum_count_app, Sm1, Sm. reflexivity.
    + intros x. unfold covered. rewrite existsb_app. fold (covered (iv_subtract a sz lo hi) x).
      fold (covered (maps_subtract l lo hi) x). fold (covered l x). rewrite Cv1, Cv.
      cbn [existsb]. fold (covered l x). destruct (in_iv (a, sz) x), (covered l x), (in_rng lo hi x); reflexivity.
Qed.

Lemma maps_subtract_wf : forall l lo hi, ivs_wf l -> lo <= hi -> ivs_wf (maps_subtract l lo hi).
Proof. intros. apply maps_subtract_sem; assumption. Qed.

Lemma covered_app : forall l1 l2 x, covered (l1 ++ l2) x = covered l1 x || covered l2 x.
Proof. intros. unfold covered. apply existsb_app. Qed.

Lemma maps_subtract_all_app_cuts : forall l C1 C2,
  maps_subtract_all l (C1 ++ C2) = maps_subtract_all (maps_subtract_all l C1) C2.
Proof. intros l C1; revert l; induction C1 as [|[a n] C1 IH]; intros; cbn; [reflexivity|apply IH]. Qed.

Theorem live_msa : forall C l,
  ivs_wf l ->
  live_bytes (maps_subtract_all l C) = sum_count (fun x => negb (covered C x)) l
  /\ ivs_wf (maps_subtract_all l C).
Proof.
  induction C as [|[a n] C IH]; intros l Hwf.
  - cbn [maps_subtract_all covered existsb negb]. split; [apply live_bytes_sum_count|exact Hwf].
  - cbn [maps_subtract_all].
    pose proof (bv_unsigned_in_range 64 n) as Hn.
    destruct (maps_subtract_sem l (bv_unsigned a) (bv_unsigned a + bv_unsigned n) Hwf ltac:(lia)) as (W & Sm & Cv).
    destruct (IH _ W) as [Hl Hw]. split; [|exact Hw].
    rewrite Hl, Sm. apply sum_count_ext. intros x.
    unfold covered at 2. cbn [existsb]. fold (covered C x). unfold in_iv, B, S. cbn [fst snd].
    destruct (covered C x), (in_rng _ _ x); reflexivity.
Qed.

Lemma m_vmmaps_with_vmmaps : forall h m, m_vmmaps (with_vmmaps h m) = h. Proof. reflexivity. Qed.
Lemma m_vm_lazy_with_vmmaps : forall h m, m_vm_lazy (with_vmmaps h m) = m_vm_lazy m. Proof. reflexivity. Qed.
Lemma m_vm_materialized_with_vmmaps : forall h m, m_vm_materialized (with_vmmaps h m) = m_vm_materialized m.
Proof. reflexivity. Qed.

Lemma m_vm_lazy_with_vm_backing : forall l p m, m_vm_lazy (with_vm_backing l p m) = l. Proof. reflexivity. Qed.

Lemma m_vmmaps_vm_forget_range : forall lo hi m, m_vmmaps (vm_forget_range lo hi m) = m_vmmaps m. Proof. reflexivity. Qed.
Lemma m_vm_lazy_vm_forget_range : forall lo hi m,
  m_vm_lazy (vm_forget_range lo hi m) = maps_subtract (m_vm_lazy m) lo hi. Proof. reflexivity. Qed.
Lemma m_vm_materialized_vm_forget_range : forall lo hi m,
  m_vm_materialized (vm_forget_range lo hi m) = List.filter (page_outside_range lo hi) (m_vm_materialized m).
Proof. reflexivity. Qed.
Lemma m_vmmaps_vm_add_lazy : forall a n m, m_vmmaps (vm_add_lazy a n m) = m_vmmaps m. Proof. reflexivity. Qed.
Lemma m_vm_lazy_vm_add_lazy : forall a n m,
  m_vm_lazy (vm_add_lazy a n m) = lazy_interior a n ++ m_vm_lazy m. Proof. reflexivity. Qed.
Lemma m_vm_materialized_vm_add_lazy : forall a n m,
  m_vm_materialized (vm_add_lazy a n m) = m_vm_materialized m. Proof. reflexivity. Qed.

Ltac model_proj :=
  rewrite ?m_vmmaps_vm_add_lazy, ?m_vm_lazy_vm_add_lazy, ?m_vm_materialized_vm_add_lazy,
          ?m_vmmaps_vm_forget_range, ?m_vm_lazy_vm_forget_range, ?m_vm_materialized_vm_forget_range,
          ?m_vmmaps_with_vmmaps, ?m_vm_lazy_with_vmmaps, ?m_vm_materialized_with_vmmaps.

Definition model_ivs_wf (m : Model) : Prop :=
  ivs_wf (vm_maps (m_vmmaps m)) /\ ivs_wf (vm_noaccess (m_vmmaps m)) /\ ivs_wf (m_vm_lazy m)
  /\ init_sp_ok (m_vmmaps m).

Definition overlap_sum (l : list (word * word)) (lo hi : Z) : Z := sum_count (in_rng lo hi) l.

Lemma overlap_sum_cons : forall p l lo hi,
  overlap_sum (p :: l) lo hi = iv_count (in_rng lo hi) p + overlap_sum l lo hi.
Proof. reflexivity. Qed.

Lemma iv_count_in_rng_le : forall p lo hi, lo <= hi -> iv_count (in_rng lo hi) p <= hi - lo.
Proof. intros p lo hi H. unfold iv_count. apply count_inside; [pose proof (S_range p); lia|exact H]. Qed.

Lemma iv_count_in_rng_disjoint : forall p lo hi,
  (B p + S p <= lo \/ hi <= B p) -> iv_count (in_rng lo hi) p = 0.
Proof.
  intros p lo hi H. unfold iv_count. apply zcount_false. intros x Hx.
  pose proof (S_range p). rewrite Z2Nat.id in Hx by lia.
  unfold in_rng. apply andb_false_iff. destruct H; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia.
Qed.

Lemma vm_backing_used_sem_maps : forall m,
  ivs_wf (vm_maps (m_vmmaps m)) ->
  vm_backing_used m
  = sum_count (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) (vm_maps (m_vmmaps m))
    + Z.of_nat (length (m_vm_materialized m)) * page_size.
Proof.
  intros m Wm. unfold vm_backing_used, vm_backed_maps.
  rewrite <- maps_subtract_all_app_cuts. rewrite (proj1 (live_msa _ _ Wm)). reflexivity.
Qed.
Lemma vm_backing_used_sem : forall m,
  model_ivs_wf m ->
  vm_backing_used m
  = sum_count (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) (vm_maps (m_vmmaps m))
    + Z.of_nat (length (m_vm_materialized m)) * page_size.
Proof. intros m (Wm & _). apply vm_backing_used_sem_maps; exact Wm. Qed.

Lemma filter_length_le {A} : forall (f : A -> bool) l, (length (List.filter f l) <= length l)%nat.
Proof. induction l; cbn; [lia|]. destruct (f a); cbn; lia. Qed.

Theorem backing_forget_commit_le : forall m h' lo hi,
  model_ivs_wf m -> lo <= hi ->
  vm_maps h' = vm_maps (m_vmmaps m) ->
  vm_noaccess h' = maps_subtract (vm_noaccess (m_vmmaps m)) lo hi ->
  vm_backing_used (vm_forget_range lo hi (with_vmmaps h' m))
  <= vm_backing_used m + overlap_sum (vm_maps (m_vmmaps m)) lo hi.
Proof.
  intros m h' lo hi Hwf Hlh Hmaps Hna.
  pose proof Hwf as (Wm & Wn & Wl & _).
  assert (Hwf' : ivs_wf (vm_maps (m_vmmaps (vm_forget_range lo hi (with_vmmaps h' m))))).
  { model_proj. rewrite Hmaps. exact Wm. }
  rewrite (vm_backing_used_sem_maps _ Hwf'), (vm_backing_used_sem _ Hwf).
  model_proj. rewrite Hmaps, Hna.
  destruct (maps_subtract_sem _ lo hi Wn Hlh) as (_ & _ & Cn).
  destruct (maps_subtract_sem _ lo hi Wl Hlh) as (_ & _ & Cl).
  pose proof (filter_length_le (page_outside_range lo hi) (m_vm_materialized m)).
  unfold overlap_sum.
  eapply Z.le_trans.
  { apply Z.add_le_mono_r.
    apply (sum_count_mono _ (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x) || in_rng lo hi x)).
    intros x. rewrite !covered_app, Cn, Cl.
    destruct (covered (vm_noaccess (m_vmmaps m)) x), (covered (m_vm_lazy m) x), (in_rng lo hi x); cbn; congruence. }
  pose proof (sum_count_or_le (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) (in_rng lo hi)
                (vm_maps (m_vmmaps m))).
  unfold page_size in *. lia.
Qed.

Theorem backing_mprotect_le : forall m h' lo hi,
  model_ivs_wf m -> lo <= hi ->
  vm_maps h' = vm_maps (m_vmmaps m) ->
  vm_noaccess h' = maps_subtract (vm_noaccess (m_vmmaps m)) lo hi ->
  vm_backing_used (with_vmmaps h' m)
  <= vm_backing_used m + overlap_sum (vm_maps (m_vmmaps m)) lo hi.
Proof.
  intros m h' lo hi Hwf Hlh Hmaps Hna.
  pose proof Hwf as (Wm & Wn & Wl & _).
  assert (Hwf' : ivs_wf (vm_maps (m_vmmaps (with_vmmaps h' m)))).
  { model_proj. rewrite Hmaps. exact Wm. }
  rewrite (vm_backing_used_sem_maps _ Hwf'), (vm_backing_used_sem _ Hwf).
  model_proj. rewrite Hmaps, Hna.
  destruct (maps_subtract_sem _ lo hi Wn Hlh) as (_ & _ & Cn).
  unfold overlap_sum.
  eapply Z.le_trans.
  { apply Z.add_le_mono_r.
    apply (sum_count_mono _ (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x) || in_rng lo hi x)).
    intros x. rewrite !covered_app, Cn.
    destruct (covered (vm_noaccess (m_vmmaps m)) x), (covered (m_vm_lazy m) x), (in_rng lo hi x); cbn; congruence. }
  pose proof (sum_count_or_le (fun x => negb (covered (vm_noaccess (m_vmmaps m) ++ m_vm_lazy m) x)) (in_rng lo hi)
                (vm_maps (m_vmmaps m))).
  unfold page_size in *. lia.
Qed.

Lemma lazy_interior_aligned : forall (a n : word),
  bv_unsigned a mod page_size = 0 -> bv_unsigned n mod page_size = 0 ->
  0 < bv_unsigned n -> bv_unsigned a + bv_unsigned n <= 2 ^ 64 ->
  lazy_interior a n = [(a, n)].
Proof.
  ltac2:(KReplay.run1z (kr_t_BackingAlgebra ()) [] "#%58p%1p%2p%3p%4p%5p%6p'2g0000S10g000Sg0011S11Q!s%1g001VS12O1!s$,S13O1S14O1S15Q15g002;S16g002US17g0033S18g003SS19Q14f1O2g004=!s,$55S1:O3S1;Q1;g005SS1<Q1:Q!sR%2O2!sM%oS1=g006KS1>!sB&4O2!s0&3!sL&6hS1?g007ES1@!u'$!t{$S1AQ1@Q!ty%BO2S1C!sU$7cQ14f5O2S1Dg008VS1EQ1=!tL,!sA$FO2Q1<Q1Fg0091Q14O1O2O2S1GQ1DQ1Gg009ZS1H!sZ&7O2S1IQ!tN&!s%23!vZ/O1S1Jg00:;S1KQ!tI26O2S1LO2S1M!tL$LQ1?Q1Ag00:bS1N!tU$S1OO2S1PO2S1QO2!si$!sT+C!ts%Rg00;@S1S!sA$QQ!su1Q17f0i201xpB0120Q1BO1S1TO2S1U!vB$;iS1V!s\$Mg00<OS1Wp-0Q1MO2Q16!s1%Q1MO3eO3g00<iS1XQ17!s%$<!t,$!t$'<!s=%g00=NQ1<f1f0O2O1i211y!sJ$1!sP%S1Y!tn$LQ1W!sY$LO2Q1PQ1Ug00=l!t''!s%/?!t70!s19?!sS'W!tS%>R!t^+?5Q1?!t^&4O2i221m!s]$2i231n!s1$3!vL$A!tb'AO2Q1OQ1Tg00?Yg00@>S1Z!ta-N!s%$!tY9Z!sl'Nf0O1O2!s>'4Q1B!sA'BO2O<OBS1[O<O6f0O4Q1RQ!y>58O2S1\O2S1]!w%$\Q!x~%^!x~&!s<+!x~&_Q1S!s<$^!sB-UO2Q1V!s7$]Q!xO&]!xO,]Q1]!xO$Q!xJ>Y!sp$\!u6'\!w{'Q!u8&2O4Q1_g00@\S1`!u4&9O2S1aQ1JO2!uL'aO2S1b!s4'JO2S1c!s4'8!s]&;O2S1d!sD$O2pB1000!s+%g00AM!wm$!~E$eQ!#3R%AO2S1f!sm'B!~0&:!v4$!s`%S1g!s/'h!sN'!s\$ig00B5S1jg00BQ!t&%f1O3pB0000i242Ha!u}$4S1kQ1iQ1j!sf'CO2S1l!tn+!sI$mQ1`Q!u2&!sN'dO2S1nQ!u^5=O2S1o!u|&pO2S1q!ud/Q!#3{'<O2S1r!sO$g00C5Q16!wL$JQ!#6[$sO1S1t!s<'oQ1>g00CNS1uQ1Jg00CkS1vQ!t9+wO2Q1pO2O3!vu+DHS1x!sH%Q1Wg00DoS1yg00EU!vl,JO2eS1zO3!z9$q!s=$p!wm&g00F;S1{g00FWS1|!u0&>O2S1}!tF&~eQ1~!uL,@O2S20!vI&!u4+!sA$AO2S21Q1>Q!u9$Q1vQ21!sl%22O2Q18!s6,3!u?,Q1x!s>%Q!tt+!w8$23!u;%23!t|&Q1{Q!tr+BO2S24!st&5eQ25f0!xU$if9f0f1O2i251!xt%5!xq$l!x]$5S26f:!{x$yg00H0!yl'O2Q1feS27O1Q1gg00HQS28g00I1S29O1g00I]S2:Q!s3&J=S2;Q17!s3%[S2<!s3'K9g00K]S2=!s8'LHS2>g00LgS2?Q2?g00MGS2@g00MgS2AQ!sQ&Q2>Q!sG$Q!sB$NKS2B!#5e$O6S2C!yU%O2S2Dg00OYS2EQ!s<&:O2S2FO4g00P@S2GO7O6g00P`!t%,!x$$Hg00QBf0f2!yH%R4S2Ig00RTS2!xA$6Q!s6$S4f0f2O2Q2JO3dg00S`!t6%f1O3O4S2Ki264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q1sg00T?!xb%f0i297__arith!sG$9S2Li2:6__sat2!s9$:i2;!s6%1!s6$;i2<2z!sU%<Q1teS2Mi2=2H4!s9$=i2>2H3!s2$>i2?2H!sm%?i2@2H!si%@i2A2H0!s2$Ai2B1H!s1$Bi2C!t8%!sA%C!t>%!tT'D!sB%!t%%Di2E3Ra!sO%Ei2F3Rn!s3%FO3!{v'I!{l01I!{$+8!s3,O3S2N!|g$I!sN$!#9=-IO2S2O!}b$I!#93$2P!#93$!s<,!#93$2QQ1SQ2OQ2P!sB-!#93%2O!s:$Wp-0Q2O!#93'!s=$!#93FI!s%$!#93$I!#9321O4Q2Q!u-'b!sZ$a!t{&R!t{%!s<,!t{&SQ1SQ1bQ2R!sB-!#;0&b!s%$!#;0$b!t{+!s=$!t{Ga!s%$!t{%a!t{33O4Q2SQ!#;''!|>$T!#8@-2TO2!#8=0!#7b$!#:k3T\S2U!#8}+!#8r-w!sS1Q1eQ1hQ1kQ!#9Y%o!t?/1o!t?3!th$?O2S2V!tI6Q1HQ!s?&!#6x+20!#6n0!#7@$S2W!z'%!s6+X!#6n10!#6n5XO!#6n$X!#6n0!#7Z'YeQ2Y!tT$1!tT34!tT14!{V-!#7K'Z!tQ24!tQ6Z!tQ&Z!tQ1!v8%CO2S2[!st&\eQ2\Q2M!~Y%!~S%!~M%!~G%!~A%!~<%!~25!~$'G!~8%!#3G$G!~1%!~&+2Ng00UMS2]!yj$8Q!#AL'7!un'T!un1!yg%O2f0O2O3i2H1z!zb$Hf1Q1:f7O6S2^!#3&&a!#3&0a!ui+:!~z%_Q2^Q2_!sC$!z'%S2`!tD$`!#8b$UiS2a!sq$!sn&f1!se&S2b!ts,1uQ1vg00VGS2cQ1>f!#=T&@!#NI$2!s5&J!u-$3!u#%!|W'v!{m'S2dO2!sx%f0Q2dO3S2eeQ2e!sP-!#>q%2f!sP+2Q2fO3S2geS2hQ2g!#5<0}O2S2i!}v$}!#3?%jO!#5<$!s<+!#3?%kQ1SQ2iQ2j!sB-!#5<&i!s:$!#5<$iO!#5<'iQ2i!#3?F}!s%$!u<%}O!#3?18O4Q2k!u-020O2S2l!zg$0!u-&m!u-&!s<+!u-&n!u-$lQ2m!sB-!u-'l!s:$!u-%l!u-,lQ2l!u-F20!ss$!u-$!ta%o!u11:O4S2pQ2nQ1`!}j,!u9%1O2S2q!#4,/!|i&!#3{12U!}x'!sa'4O2S2r!sa-v!}V&DO2S2s!sk7!#5^1!sK&S2t!sz'sO2S2u!#5d5FO2S2v!sz6S2wQ2U!sL&EO2S2x!s{&y!s{'xO2S2z!tw6GO2S2{!sU&|!s~3}Q1HQ!tB&!#59,{!}e,2|O!#51$!sj'~!#511{!#515~O2S3!x&$2~!uF&!#54/HO2S3!#6i%32eQ32!#HC+!s:$3!t`2!sA%KO2S3!#6}03!#6p%35!tu%!s6+6!tu13!#7$536O2Q1<Q36!tr7LO2S3!#EZ%38eQ38!#HC':!#HC$!#H>$S39Q26f;Q27O1S3:Q1g!vb$8Q29O1Q!#Gk+VdS3;Q17f1O2S3<Q!#Gk%Q!#G98Q!#G4&WBS3=!s1&eS3>!s1%XHS3!#VP$2O2S3@Q2DO3!#GG&@g00XkS3AQ!s%A!#_10!#[_/3BO2O3Q2Eg00YPS3!t#$!tV$!s+'>!u\$DQ3@O3Q2FO3S3D!tT1!#6q%O3O4Q2GO7Q2HQ2KpB2126!s+$7!s+$8i2I4__x!#Yu$IQ!#7s+>Q1u!#7h%S3EQ3BO2Q2c!s>$!#8T&0O!#8T%3F!yI&!tE,pB112If0fEO!#G8$9!#;Q$!#;],<!t90A!si%!t67A!t6&!t34e!sn$!#='Y!s+$Gi2J!#=1$5!s6$J!s+$!#=1%i2K6heq_qa!s6$Ki2L!s6%n!s6$L!u601!u642b!u#4Q!#=y%!sX$2!sX,S3G!wA-uQ1v!#<''!wF$H!v',3!w;+I!#<2'!#=4&f2!}M$B!|a+!sy'3EQ!sU-!#9y%wO!#<+&1Q1wO3S3JeS3KQ3J!#<Y+!#D6%S3L!sS+3Q3LO3S3MeS3NQ3M!#:Q0VO2S3OQ1<!sa$PO2S3!#Jo%!s<,!#:Q$3QQ1SQ3OQ3P!sB-!#:Q%3O!s:$Wp-0Q3!#Jo+!s=$!#:QFV!ss$!#:Q$VO!#<Y19O4S3RQ3!#Jr&2q!tL$1!t~&S!t~%!s<,!t~&TQ1SQ2qQ3S!sB-!#<Q&q!s:$!#<Q$q!t~+!s=$!t~G1!ss$!t~%1!t~3;O4S3UQ3TQ1`!#Fe'3VQ!#;c/8Q!#;Y7S3WQ2U!#<b&S3X!wo'[O2S3Y!#:S/!#:x%!sg3Z!#<E3!#;H%3[Q!#;=$30!sX1\!tA$!#:x$S3]!tA'vO2S3^!tA0!#:#'_!tD3`Q1H!#;?'3a!#:,+3!#[@,3_O!#9p$!sm'b!#9p+S3cQ1x!sA%Q1zO3S3d!#9v,bO2S3eQ1<Q3!}^%O2S3f!#9|/IO2S3g!t$&heS3iQ3hQ1H!#;/+j!te-7!#;b07!};+8!s3'S3k!tm/l!tm$7!tm,m!tm-kO!#;e$k!tj+n!tj0MO2S3!#`A%3peS3qQ3p!#;k$39Q26Q!#;S:Q!#;DI!#9[%!#9g%@Q!#Kp$DO3Q2EQ3D!#9MA!#9E3u!#J/%!#7m'3F!#8s,F!#8sD!sg$B!#8V-!#5h&BO!#L:&!#8^e!s+$!#8T/!s+$!uY%L!xH$G!tN$g00Z3f2!zD$BQ!#65$!#5f$!#3a$!}g%3VQ3WQ3XQ!|T23[Q3\Q3]Q3`Q3aQ3cQ3dQ3fQ!yy%3jQ3lQ3mQ3nQ!xG:2L!u+-!vI+t!ux~!ux%O4O6!#=62!#P[&S3!#O%$!#;8+f0O!y,%BQ1of3O6!#;%-!sm'o!s[2!s5&!s'$oO3!#:|%3r!yd1v!yg&}O2S3s!sZ-3s!#;^1!#QZ3Q1>Q3If0O2S3t!s`/t!s`+!x>S2U!#>3&v!uD2S3u!s8&!~7%uO2!#6s0!s]$!#4o%!s]/!#KS6Q1`!t0+!#6H$3e!sF02U!#62&!#6s&{O2S3w!#6s0!#5&&x!#[?43!#Yi23g!#6m,xO!#4~$!sg'y!#I_1g!#I_5yO2S3zQ1<Q3y!uI&!#4x%!#K0%S3{eQ3{Q1H!v''7!v'2!ta2!sL&!yN3S3|!#7%0|!t=+8!s3'S3}!u%2|!u%6}O!#6{$}!t~1!zn&9Q14fNO2S3~!tP34!#GW%41eQ41!#Mn+OO2S4!u=3!sA%PO2S43!u/04!#nG+8!s3'S44!u/1!s>$!u/244!u/%44!u/1!t8%QO2S45!st&6eQ46!#Mk'>!#Mk/47Q26f?!#Mk$48!#9>%!#Mn7ZV!y:$;Q17f2O2f1Q!#nj%O4S49!#9_W!#Mq%1!vr+:O3S4;Q2DO3S4<Q2E!sR'D!#L}24:!#L}%!#LeC!#:>$i2M4__x!un%M!u[&!#:O/f!tP$=!vS&>!z6$FQ2b!#LQ+!s+$Mf0fIfJO!#lw$9i2N!#Js$!tB%N!#6Q,!#:n0FfEO!#:m,!#6O&FO!#L_&!s8'E!s8&O2O3ei2O2H!u?%Oi2P2H!t5%Pi2Q2H!#L6$Q!s+$!#8VF!#8J:Ni2R!u;%!t8%Ri2S!s6%8!s6$S!s+$!#;j7!uW-2f!}u,>Q3r!vY&!#Lv&!sJ$3f2O2S4?!w'&@!wK,3H!#a_,!#7s$4?!sE-E!sh&4!#M+$J!w\%!sT%!#a<$!#Gx$WO!#L'&4Q2WO3S4AeS4BQ4AQ!#]N%!#I~$rQ1<Q24!#I~$4CO2!s<1!#I~$4DQ1SQ2rQ4C!sB-!#I~&r!s:$!#I~$rO!#I~'rQ2r!#I~F4!ss$!u+%!~'$!#I~-<O4S4EQ4DQ1`!#IH'4FQ!#I=/8!#I=94GQ2U!#^P'4HQ!#^E/vQ!#^;84I!#;,9{!#5Q3J!t$&K!#4;&!sF$!#;04g!s`2!tE8L!uY$!#It%4MQ!#:`$3z!sL1NQ2U!#Ir'4O!#7e&!t]$P!#;90!#6D&Q!t83RQ1H!#:o'4S!#;?,!#7;,4QO!#9<$!sm'T!#I?,4UQ1x!sA%!#I?$4V!#79,TO2S4WQ1<Q4!#k|&S4X!#;H&!#Jg%4YeS4ZQ4Y!t[$!#:I%4[!t[,4!#q50!#9^%!tc%!#9k'\!tc/]Q1x!sA%!tc&^!tc-\O!#8v$\!t`+_!#;&/42!wk7S4`eS4aQ4`Q1H!#:7+b!tu-5!tu15!tu/!#9q&c!tu/d!tu$5!tu,e!tu-c!tu&c!tu+!#N_0RO2S4!x%'heS4iQ4h!#:s$47Q26Q!#:[=Q!#:=J!#9i$4<!#9HG!#9@54>Q4>!#8|3JfK!#8|&!#6m$!#6y,!#8r0G!#8]$!uZ$jQ4j!#LU&O!s+$P!s+$!#8=e!s+$R!s+$!#8%=vQ4@!tZ$g00[4Q4?Q1J!#6j%!#6N-!#4T$4FQ4GQ4HQ!#3L14KQ4LQ4MQ4NQ4OQ4RQ4SQ4UQ4VQ4XQ!{n%4[Q4]Q4^Q4_Q!z1%4bQ4dQ4eQ4fQ!xW:!#M'%!vj2t!vN~!vNAO3O6Q1>Q3IQ3r!#L|7}f4!#M'11>Q1}Q1oO2S4!#US$!s'%4k!#Ly'2V!yt&2:g00[UQ15Q15O2S4lO1S4mQ2IQ4mg00\5S4nf0!t$,20!#`0$4o!t$,S4p!x=$\RS4qQ4lg00]2S4rQ!$Hb&]RS4sQ14f0O2Q!s0$Q2cQ4pf0O2O2O4Q28Q!tH%tO3Q4tn010!s#$20100Q!s{$Q!sv'f@f?O4Q4tO3S4u!#=s11>!uR$}O2S4v!uZ&!uE'Q4nQ20!tR%!sx0!ta'0O2S4w!to+f0!s9$!to$!tg:!tM02IQ2JQ2I!tB/f!u43Q!t/-Q4o!tC&xO2S4y!t6@i2T1b!t;$Tg00^8S4z!uJ$m!uC:!wk${!t:-v!s:$O2S4|O4S4}!u}4f?f>O4S4~O2Q4t!s%$z!sF$mQ4m!#6l%5!uF&O1S51Q51Q4}Q4~Q1WQ4lQ5!#Ol&51O2Q4z!t\$!th/{O3!t<-O3Q4|f>!sO&!sR$!t4'2!sM+O2S53Q53Q4{f?Q1WQ15Q5!#<o%Q53O2Q1ZQ10f0O1Q10f1O1Q1E!{u$0f2O1f1f0!$4Z+9!#DX$!s/%1O2O3S54!sr&!sI+!#EG%9f!$%R%!ss&3O1!sA$!#9n&55Q54!sB&4O1!t$$!sB&g00^Uf2!tJ%f0n20!x='12!s-%0i2U2b!#JT$Ui2V2b!#pM$V!s+$3S56!uM555pB112U!s+$V!s+$3S57f0Q14Q4wf@!~:'0!#90'f0Q21!za,o!#;;$Q4w!}e$_9S58Q20!#WK%!#Db%!v>$!sc$5Q2!v@$9eS5:Q59!#Wg%!#Fh$3YQ1<Q2[!#Fh$5;O2!s<1!#Fh$5<Q1SQ3YQ5;!sB-!#kh&Y!s:$!#kh$YO!#kh'YQ3Y!#FhF[!ss$!u+%[O!#Fh1=O4S5=Q5<Q2tQ2wQ2yQ2}!#E`2!#Xp%S5>!#D#&vO!#EH73!#@[6!#D615?Q1`!#Dz'5@Q!#Do$4W!sL1A!tG$!#?Y%5B!tG'g!tG/35!t&3CQ2U!tX$4Q33O2S5D!sg&!#@x&5D!u02!#X-$37O2S5!#v[$S5G!s}3HQ1H!sP$7Q34O2S5!$=H$S5J!#Bp+5F!#Bp+5GO2Q18Q!sx+K!#Bh,5LQ1x!sA%!#Bh$5M!#Bh+5KO2Q1<Q5K!vZ&S5N!#Bh&>Q3~Q3o!#9D&5OeS5PQ5OQ1HQ!#Xp%S5Q!#DR,2!#DR0!wU'Q18!s3'S5R!th/SQ1x!sA%!th&T!th-R!th&R!th+U!th&!#Ew&5VeS5WQ5V!#\P+4!#KK2S5!$9C$S5Y!#\V2!#EA$SO!#G92S5Z!u?05!$8Z+8!s3'S5[!u?/\!w%$Z!u?,]!u?-[!u?&!$/D&S5^!#\f5TO2S5_!tY2!t:&`eS5aQ5`!#\f+UO2S5!#oE$S5c!#\i2VO2S5d!u;1d!u;/!$7t%5e!u;/f!u;$d!u;,g!u;-e!u;&e!u;+h!#I$/WO2S5i!s}&jeS5kQ5j!#\u'B!#\u/5lQ26fC!#\u$5m!#o5Cg00`TS5n!$Kk9a8S5o!#I^8!#Iu>2Fg00a\S5pQ3@!#Iz'!#]f?@g00bCS5qg00bj!sk$!$&t$AO2Q14O3S5r!sp&O7S5sg00cMS5tQ2?O1Q5sO8!#peE!w9&!$&c$<f!$7p&!s?,!y-$<f!#z^$S5u!#3D,12If0!wX&\O2S5vfH!#KT/S!#F\,<!xM,!sX%XO2S5w!xW&w!tF&ei2W3H1!$K#$Wi2X2H!sq%Xi2Y2H!#[z$Y!s+$!#HWX!#HQAi2Z!#]4$!tD%Zi2[7!$NQ$!ta%[!s+$!#Hr62O6O!$B6$BO8Q56Q!#=+'yf?!#\d&x!#=+/!#]'+!#<k$!#<O-!#:U@5>Q5?Q5@Q5AQ5BQ5CQ5EQ5HQ5JQ5LQ5MQ5NQ!#6<$5QQ5SQ5TQ5UQ!#4l$5YQ5\Q5]Q5^Q!~F%5cQ5fQ5gQ5hQ!|X-!|G$Q!|@+!#RZ]!$3A$4;Q3@O3S5xQ2EQ4:!#RhZ2cQ4=f0O!#Bg&!#Rn,!yq&[O2S5yQ5v!zL?!#7B,5wQ5iO2Q5wO2S5zQ5i!#R|&W!s+$X!s+$!z5~!s+$Z!s+$!yx<!#C>&yO2Q58Q4x!yL~!yLip-0!yOE!#6g8Q!#6b8g00c!s?8f4O6!#YvA:Q5qQ!#60,Q!#6$'n!#7uVQ5q!{&,S5{!su,!#8lWQ5pQ5x!#8gG5x!u@2O8!#89B!|T%i2\4__p!#K+$\!wd,1Ef2Q5u!#71$1:f!#8N-!|0%f2f3O2f2O2S5|!#7Y%|!#7Y%!#D{-!}D/!s+$\f0!#=j&!zv$yQ5vfIfXO!#mv$!#8u?5z!t8&z!#8k&!sH$!}I~!}IS!#8C0O8Q1WQ4mQ4tO2O8Q4nQ2VQ4vO2S5}g00dSQ16Q2IQ5}Q2JO3Q!$M5$4o!vb'!s7$!sX%!sP&4n!sH'!sX$!sM%g00d!t%+!#^te!#Js%3Q3gO2S5!#z+&!wJ%~O!#Jp0!#J;&60O!#~33!#KV%!#JT,!$aN,60!#D<%!sg'1!#z#0!s>$!#z#16!#?c$Q61!#D}'{Q1|!#K@'62eQ62Q1H!#}\+!#k='~!#Eg/3!$KJ+8!#Jm'6!$k\1!s>$!tQ3!$k\%6!$k\1!#K%&64eQ64!#J1,!#hm$!$#[;5X!#GO0!$\k+8!s3'S65!v92X!tf65!tf&5!v92!#JP%66eQ66!w\$_!tQ3b!tQ1b!tQ/!#I\%67!tQ2b!tQ67!tQ&7!tQ2!#If%68eQ68!#?2U!#8a:!#6b+!#G_AQ5qQ4;!#5v&8!#?HN<!#Fr0>f1!%+-$!#564!#?T'ZO2Q5yfWO!$jO$!#5&7<Q5iQ1>Q5iQ5d!#4z~!#4z\4O6!#f`%4!$3C&!x4$9f0!s@+!#w\%V!{J9!sU$:f1!#hY$!#eH-6:Q69!#eI:6:!#g7-69!s7$!#eG>!sk%~!sE$O3ei2]2E!#Co$]i2^2E!$=[$^i2_2!$M:%_i2`2!$MV%`i2a2D!s>%ai2b2D!s>%b!s8%!s2%i2c2R!sJ%ci2d2R!s>%d!uO%g00eNf5f4!#dm45f4!u/&!th$e3Hwf!yx$ei2f4Hpos!s4$fi2g2H!%']$g!s+$4!s+$!#J/$5o").
Qed.

Theorem backing_recommit_lazy_le : forall m h' (a n : word),
  model_ivs_wf m ->
  bv_unsigned a mod page_size = 0 -> bv_unsigned n mod page_size = 0 ->
  0 < bv_unsigned n -> bv_unsigned a + bv_unsigned n <= 2 ^ 64 ->
  vm_maps h' = vm_maps (m_vmmaps m) ->
  vm_noaccess h' = maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned a) (bv_unsigned a + bv_unsigned n) ->
  vm_backing_used (vm_add_lazy a n (vm_forget_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n) (with_vmmaps h' m)))
  <= vm_backing_used m.
Proof.
  intros m h' a n Hwf Hal Hnl Hpos Hend Hmaps Hna.
  pose proof Hwf as (Wm & Wn & Wl & _).
  set (lo := bv_unsigned a) in *. set (hi := (lo + bv_unsigned n)%Z) in *.
  assert (Hlh : lo <= hi) by (pose proof (bv_unsigned_in_range 64 n); lia).
  pose proof (lazy_interior_aligned a n Hal Hnl Hpos Hend) as Hli.
  assert (Hwf' : ivs_wf (vm_maps (m_vmmaps (vm_add_lazy a n (vm_forget_range lo hi (with_vmmaps h' m)))))).
  { model_proj. rewrite Hmaps. exact Wm. }
  rewrite (vm_backing_used_sem_maps _ Hwf'), (vm_backing_used_sem _ Hwf).
  model_proj. rewrite Hmaps, Hna, Hli.
  destruct (maps_subtract_sem _ lo hi Wn Hlh) as (_ & _ & Cn).
  destruct (maps_subtract_sem _ lo hi Wl Hlh) as (_ & _ & Cl).
  pose proof (filter_length_le (page_outside_range lo hi) (m_vm_materialized m)).
  apply Z.add_le_mono; [|unfold page_size; nia].
  apply sum_count_mono. intros x Hx.
  rewrite covered_app in Hx. rewrite covered_app in Hx. rewrite Cn, Cl in Hx. rewrite covered_app.
  revert Hx. unfold covered at 2. cbn [existsb]. unfold in_iv, B, S. cbn [fst snd]. fold lo. fold hi.
  destruct (covered (vm_noaccess (m_vmmaps m)) x), (covered (m_vm_lazy m) x), (in_rng lo hi x); cbn; congruence.
Qed.

Theorem mmap_fixed_rw_budget_ok_commit_intro : forall flags m (addr n : word),
  mmap_noreserve_b flags = false ->
  model_ivs_wf m ->
  vm_backing_used m
    + overlap_sum (vm_maps (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)
    <= vm_limit (m_vmmaps m) ->
  mmap_fixed_rw_budget_ok flags m addr n = true.
Proof.
  intros flags m addr n Hnr Hwf Hb.
  unfold mmap_fixed_rw_budget_ok, vm_backing_within_limit, with_mmap_replacement, with_mmap_backing.
  rewrite Hnr. apply Z.leb_le. model_proj. unfold mmap_fixed_rw_next. cbn [vm_limit].
  pose proof (bv_unsigned_in_range 64 n).
  pose proof (backing_forget_commit_le m (mmap_fixed_rw_next (m_vmmaps m) addr n)
                (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n) Hwf ltac:(lia) eq_refl eq_refl).
  unfold mmap_fixed_rw_next in *. lia.
Qed.

Theorem mmap_fixed_rw_budget_ok_recommit_intro : forall flags m (addr n : word),
  mmap_noreserve_b flags = true ->
  model_ivs_wf m ->
  bv_unsigned addr mod page_size = 0 -> bv_unsigned n mod page_size = 0 ->
  0 < bv_unsigned n -> bv_unsigned addr + bv_unsigned n <= 2 ^ 64 ->
  vm_backing_used m <= vm_limit (m_vmmaps m) ->
  mmap_fixed_rw_budget_ok flags m addr n = true.
Proof.
  intros flags m addr n Hnr Hwf Hal Hnl Hpos Hend Hb.
  unfold mmap_fixed_rw_budget_ok, vm_backing_within_limit, with_mmap_replacement, with_mmap_backing.
  rewrite Hnr. apply Z.leb_le. model_proj. unfold mmap_fixed_rw_next. cbn [vm_limit].
  pose proof (backing_recommit_lazy_le m (mmap_fixed_rw_next (m_vmmaps m) addr n) addr n
                Hwf Hal Hnl Hpos Hend eq_refl eq_refl).
  unfold mmap_fixed_rw_next in *. lia.
Qed.

Theorem mprotect_budget_ok_intro_gen : forall m (addr n : word),
  model_ivs_wf m ->
  vm_backing_used m
    + overlap_sum (vm_maps (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n)
    <= vm_limit (m_vmmaps m) ->
  mprotect_budget_ok m addr n = true.
Proof.
  intros m addr n Hwf Hb.
  unfold mprotect_budget_ok, vm_backing_within_limit, mprotect_model_next.
  apply Z.leb_le. model_proj. cbn [vm_limit].
  pose proof (bv_unsigned_in_range 64 n).
  pose proof (backing_mprotect_le m
                (mkVmMapsFull (vm_reserved (m_vmmaps m)) (vm_maps (m_vmmaps m))
                   (maps_subtract (vm_noaccess (m_vmmaps m)) (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n))
                   (vm_start_brk (m_vmmaps m)) (vm_brk (m_vmmaps m)) (vm_limit (m_vmmaps m)) (vm_mmap_base (m_vmmaps m)) (vm_init_sp (m_vmmaps m)))
                (bv_unsigned addr) (bv_unsigned addr + bv_unsigned n) Hwf ltac:(lia) eq_refl eq_refl) as Hle.
  cbv zeta in Hle. lia.
Qed.

Lemma lazy_interior_wf : forall a n, bv_unsigned a + bv_unsigned n <= 2 ^ 64 -> ivs_wf (lazy_interior a n).
Proof.
  intros a n H. unfold lazy_interior. cbv zeta.
  pose proof (bv_unsigned_in_range 64 a) as Ra. pose proof (bv_unsigned_in_range 64 n) as Rn. unfold bv_modulus in Ra, Rn.
  unfold page_size.
  set (lo' := (bv_unsigned a + 4096 - 1) / 4096 * 4096). set (hi' := (bv_unsigned a + bv_unsigned n) / 4096 * 4096).
  assert (Hhi : hi' <= bv_unsigned a + bv_unsigned n).
  { subst hi'. pose proof (Z.mul_div_le (bv_unsigned a + bv_unsigned n) 4096 ltac:(lia)). lia. }
  assert (Hlo : 0 <= lo').
  { subst lo'. apply Z.mul_nonneg_nonneg; [apply Z.div_pos; lia|lia]. }
  destruct (lo' <? hi') eqn:E; [|apply ivs_wf_nil].
  apply Z.ltb_lt in E. apply ivs_wf_cons; [|apply ivs_wf_nil].
  unfold iv_wf, B, S. cbn [fst snd]. rewrite !fg_lit by lia. lia.
Qed.

Lemma model_ivs_wf_with_vmmaps : forall h m,
  model_ivs_wf m -> ivs_wf (vm_maps h) -> ivs_wf (vm_noaccess h) -> vm_init_sp h = vm_init_sp (m_vmmaps m) ->
  model_ivs_wf (with_vmmaps h m).
Proof. intros h m (_ & _ & Wl & Wsp) Hm Hn Hsp. unfold model_ivs_wf. model_proj. repeat split; try assumption. eapply init_sp_ok_same; eassumption. Qed.

Lemma model_ivs_wf_vm_forget_range : forall lo hi m,
  lo <= hi -> model_ivs_wf m -> model_ivs_wf (vm_forget_range lo hi m).
Proof.
  intros lo hi m Hlh (Wm & Wn & Wl & Wsp). unfold model_ivs_wf. model_proj.
  repeat split; try assumption. apply maps_subtract_wf; assumption.
Qed.

Lemma model_ivs_wf_vm_add_lazy : forall a n m,
  bv_unsigned a + bv_unsigned n <= 2 ^ 64 -> model_ivs_wf m -> model_ivs_wf (vm_add_lazy a n m).
Proof.
  intros a n m H (Wm & Wn & Wl & Wsp). unfold model_ivs_wf. model_proj.
  repeat split; try assumption. apply ivs_wf_app; [apply lazy_interior_wf; exact H|exact Wl].
Qed.

Lemma model_ivs_wf_with_mmap_backing : forall flags a n m,
  bv_unsigned a + bv_unsigned n <= 2 ^ 64 -> model_ivs_wf m -> model_ivs_wf (with_mmap_backing flags a n m).
Proof.
  intros flags a n m H Hwf. unfold with_mmap_backing.
  destruct (mmap_noreserve_b flags); [apply model_ivs_wf_vm_add_lazy; assumption|exact Hwf].
Qed.

Lemma model_ivs_wf_with_mmap_replacement : forall flags a n m,
  bv_unsigned a + bv_unsigned n <= 2 ^ 64 -> model_ivs_wf m -> model_ivs_wf (with_mmap_replacement flags a n m).
Proof.
  intros flags a n m H Hwf. unfold with_mmap_replacement.
  apply model_ivs_wf_with_mmap_backing; [exact H|].
  apply model_ivs_wf_vm_forget_range; [pose proof (bv_unsigned_in_range 64 n); lia|exact Hwf].
Qed.

