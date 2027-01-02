(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/BackingAlgebra.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 50 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanCeil.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_BackingAlgebra () := KReplay.lz_vm "##t'I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2AS>BackingAlgebra5iv_wf!te,4Init9Datatypes4prod01C56Stdlib6ZArith6BinInt1Z2leC!vW@Dbv_unsigned_in_rangeI!t=15Logic3and!w&@Z01!t:A;!t:-!u$>t!slA:bv_modulus!sk<3ltbI!vR<bool!u@/!u[-2eq01I!s@;0I!wNA0C4!t_&5Lists4List2InC!s];3app!sz=list!tv4!sF32!vLA7Z_to_bv!vI=min!sC=sub!tNB!z:=3ad!xU=3max!v5=fst!sC=sn!s}>pow!za@2!}Uq9sum_count!s~q6z!s{%!wB<andb!sD=negb!t_rin_rng!w?<6to_na!u|r7covered!#6Qrn_ivK!~}A1C!#5Z7iff!s?,7Classes9MorphismsDiff_impl_subrelatio!|l=6ltb_l!yPsfg_lit!#48'9micromega;Zify!u%&7rew_iff!tj<4of_N!skB9and_morph!sOB6eq!t;$!sLA5mkrel!w>88iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~E!#7e/!#?[50!v~<8min_spec!#9c8or!sb>>pow_pos_nonneg!sh84True!sj>:pow!sf9!{p,:comparison!sp>7!sL%eI!vL5:ZM!vW,!s\$!{E$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!#98?3!t6K2!#3i;3nat!sEC1!vBN!sR76VarMap1t!u#8!sD,2!sD@1I!sD?!x675Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#A`<uni!t\?4kind!vD8!t|36!sJF5!sJF4K!ulL1!zM>5PExpr!#K]H1!tAD3Op2!u48!t=24K!w/A!t8J!w6G3!t9<6option!z^8!t~27!sIE!w'F3!uLI3!zc<8B!uL&!sH6!}p-CZ!sT$Checker_sound!sXA=!sX0!sR6!}H&4fi!#GA=8max_spec!#Lg73and!#A'96eq_ind!#=/8!sB%_r!#9{75False!#RqrAcount_outside_gen!t-q8iv_!#HL@3orb!#Q2=eb!#E3A!#@/+4Bool!s'$>eq_true_iff_eq!#E<>Mtrans_co_!wD$v!#EH$m!sE&!s`5?R!#E`&!s6%>iff_Tran!#3@$!t9??eq_proper_proxy!u/6<orb!u0+!sr5>!sr+_Prop?or!uX$!t|=!tK,Freflexive!tR2!sY=I!sY,!sc0!s\7!v53=iff_R!s\'!u`6=and!ua?!tU,N!sm+_partial_app!ukH:respectful!t0@!xr%sym_co!xsW?Equivalence_PER!sXF!zX%!s\+!xZD@and!x[2!vr5neg!vr/!{~5!w;$fals!w<DB!#N3,!yH&!sU?<PER!vO7Program6Basics4flip!sD=imp!wn@F!tb/!xII@!sY1f!sS@5flip2!{y@iff_flip!#QONeb_le!sFAgt!#R7@ge!#>>E9!x`6;or!x_'!#;3+!#_7,7existsb!t,F:!#DAA2!sjF!#@UF!wG-!#<#1sym!vE<;lt_ge_cases!#bl8or!#KS-!s@2!#9<7!|]$!|<-ELinuxProcessSemantics?!s<25State;iv_subtrac!xJ>modulo!t$Q9page_siz!yj=7div_mo!#AA69SatDivModCZ_mod!#Qn%!s,&!wA83no!u9=3mul!sC=di!#d[<=mod_pos_bound!#=|;!#S?-2!x-8!#TM$1!#@Ga9LiaFastAS9zify_don!}'G7!w&Cdiv!w&1!#GdD5!vR<9div_add_l!xjBulC3!#iA$7tactics<f_equal_help!#i^@5bv!#Al/!#E\-proj2!zoQ=lazy_interior".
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
  ltac2:(KReplay.run1z (kr_t_BackingAlgebra ()) [] "#+y?p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000g000Sg0011S10Q!s%1g001VS11O1O1S12O!s/$O1S13O1S14O1S15Q15g002;S16Q16g002YS17g003mS18Q!sG$f3f2O4O1g004MS19f2f1O2S1:g004iQ14f5O2S1;g005\S1<Q19g0067S1=g006US1>!sK+?O2g007?S1@Q1?g007[Q14O1O2O2S1AQ1;Q1AQ!sW%7O2S1BQ16Q!s+$g008DS1Cf1f7!sl$8aS1Dg009AS1EQ1Df0O2S1Fg009[S1GQ1DQ1Cf2f8O2S1Hf0O3!s9$!s?'4f:O2!s<%<g00:5!ud%O2S1Ig00:US1JQ1If0g00:lS1KQ1IQ!t?$;IS1LQ1IO1S1Mf2g00;iS1N!sF$!vR'>g00<IS1OQ14g00<oS1Pf5g00=LS1Qf<f6O2!s$$4g00=iS1R!sw&SO3Q1Sn010!s#$20100!u$$MQ1Cf;g00>IS1Tf6!vo%UO2S1VQ!tL1Q!tE'>fS1Wf6f;O2S1XO2!s?%Q1QQ1UQ1X!tO%Q!tB8O3S1YO3Q19Q1T!wX%g00?CS1Z!uY&1O3O2!s@,`S1[!s@/!wj$@=S1\g00@ZS1]!zU$!zB&^Q1]Q!zH%_O2S1`O2S1apB1000i201qpB1120Q1<!xo$D!s@%!x+$6g00A8S1bf0Q1Y!t5$BPS1c!s@%CeS1df1f0!zo$DCS1eg00DaS1ff=f<f0O3O1O2i211xpB0121f6g00F6S1gf5O1O3O3i221P!tO$2!tL$G!xf%FVS1hQ1Yf0O2Q1dg00GlS1i!xc-f=O4!sD%eQ1ff<f;!t>'O3!sv$!{O$i232El!s6$3f1!zP,3f9O2S1jg00I@S1kO3Q1Cf9Q1Tf4f!vp$S1l!sR$F!s[,:Q1Tf5f4O2!{4%S1m!{M0<Q1Tf7!z,%!sF%n!vs$IQ!{E&Q!{@&!z~1A!yA'Pf8Q1Qf?f9!tO%oO2S1p!yL+DQ1Mf2!z>8Q1Wf9f>O2S1qO2S1r!z<-Tf9f8O2Q1q!zB?S1sO3S1tO3Q!y2'!y,>Q!y$%tO2Q!x{$Q!xv'!wT&@f?!wT%S1uO2!xj&9Q1gf8O1O3S1v!wk&!xc,Q1hQ1t!x^&Q!xY/Af@!xY0?f>!xY'S1w!x\142Er!s6$4!x\,VQ1kO3S1xf3!wr,7f=O2S1y!sB&z!y3/=Q1Tf8f7!wL%{!sI&|g00I`S1}!sO,9f?O2S1~!sH$Q1@!s7&20!|8$J9S2!s|-:f@O2S22!sS+!s7$f0O3i255lemma!vG$5g00JjS23!st%f1O2Q20Q!tF/?Q1Tf:!{%$24O2S25!s{+?Q!s8%6O2Q!tL/@Q1Tf;f:O2S27O2S28!sY+@Q27!tW%!tN%Q23!sm&!tJ%6g00KJS29Q1Pf:Q1QfAf;!v:$2:Q1E!x0$>Q14fBO2S2;O2!y:%f:Q2;O3S2<eS2=Q2<!sR0DO2S2>!sR+<Q2>O3S2?eS2@Q2?g00L_S2A!z<$9Q1=f<O2S2BQ1@f<Q1\Q1^g00MFS2CQ14O1S2!sw$EO2S2FO2Q1<Q!sS+`!tz%Gg00MdS2HQ2BQ2FQ!ss0Q16f0!zf%Q1_O1S2IO2S2J!x7$NMS2K!s\$BQ1Ep-0Q2B!u0$!s1%Q2BO3eO3g00O3S2L!u[$6Q1@!s{0@Q!#>6&OXQ1@!|=$2S2MO1i261y!sM$6!sS%S2Nf<f!vN&f<O2Q2EQ2Jg00P6!t''!s%/\!t70!s19\!sS'E!tS%P\!t^+Q?Q1\!t^%O4O2i271m!s]$7i281n!s1$8!vB$^!x1'^O2Q2DQ2Ig00Qcg00RHS2O!ta,2CQ2C!tY:2O!sl&2Cf0O1!~}'Q14Q1_!t/'_O2O<OBS2PO<O6f>O4S2QQ2GQ!y%/>O2S2RQ1@f>Q!xi%S!xi&!s;&!xi'TQ2HQ2RQ2S!sA+2JO2Q2K!s<$R!xD'R!xD,RQ2R!xD$Q!x?=2Nf>f>!wm&>!wm'Q!u&&@O4S2UQ2Tg00RfS2Vf>Q1QfE!#3%$WO2S2Xg00SHS2Y!uJ$!te$W!{y'Q1P!s6&S2Zf>!#>?$!up$2Wf!|G+Q2ZQ2W!#>B$S2[Q1Pf?Q1QfFf@!s9%\!xR%Sb!x+$_O2S2]!u@$=!x4$S2^!vk%!sB$!s?'`O2!#8<$S2_!s/'`!sN'!s\$ag00TJS2bg00Tf!t&%f1O3pB0000i292H!#4|$9S2cQ2aQ2b!sf'!t'+pB1!sF$df1Q1Eg00UJg00V0!t4'O2Q2^eO1S2eQ2_p-0p-0Q!{b3Ng00VQS2fg00W=S2gg00WiS2h!un%XRS2i!s1%Y;!s-&\!#AP$2S2jg00Z:S2k!s@%ZcS2lQ!s%-g00[BS2mO1O1S2nO1S2oO1S2pO1S2qO2S2rO3S2sQ!t=$Q!sn$Q2nO2S2t!s4'mO2S2uO3S2vO3S2wg00[aS2xO2S2yQ1NQ2fQ2g!sh'r!sq1pO2S2z!s:1oO2S2{!s:1lQ!ts$2S2|Q!t;%}O3S2~O3O3Q2xO2!t74!s^+qO1S30O2S31!sB'{Q2|O3S32!sc&S33!sf&33Q1RQ2f!#CB$!t+$1L!s6$g00\MS34Q16Q!s+$g00\kS35Q16f4O2S36f2g00]IS37Q16O1O4S38f1!sT%Q!sO%5O2S39f3Q!sJ-:O4S3;g00]gS3<!s=$g00^ES3=g00^iS3>!s;'_TS3?g00`3S3@Q3@g00`SS3Ag00a3S3BQ!sQ&Q3?Q!sG$Q!sB%WS3C!sB:b;S3D!sB;_S3!#6M%cJS3F!s1&mS3G!yy'3Hg00dRS3Ig00e9S3J!uc$FQ16Q12O2S3K!s4'0!sZ+LO3S3MO4g00e\S3NO7Q!tR9Q!tM$!sg'!sb$Og00f<S3PQ3HO4Q3NO7S3QO7Q!uX<fcS3R!sB7f7O6S3S!tJBOQ3PQ3M!t:+TO7O7g00gGS3UQ3@O1Q3=!sg9!t`8Q!t[:8O6S3V!t[BHQ!w/$g!~Q&hLS3WQ!#:O&14O3S3X!tx+YO7Q!tqC!w=E3G!#N&+O2S3Z!tQ%hoS3[!sF$LQ3HO3S3\O4S3]!tJ&^!tHaLQ3IQ3KO4S3_!sx&`!sxaKg00iRS3aQ3Z!v@+b!sz,C!szV!wA%=O2S3cQ3aQ3O!t$+d!ylEIQ!wr+O7S3eO8!s$'g00j9!sd,AO2S3fg00j[f0f2Q1EQ1DQ1k!#;j%Dg00kMf0f2O!#HJ$dg00l9!tj%f1O3O4S3gi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x!#@X$>i2?4__x!#Gt$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__p!sl%Bi2C4__p!sl%C!#;68!#>i'2Q1Qf3f!z1$h!#Gm'0f2O3S3iO2Q1<f5!s<'Q3hO3S3jO!uy$<f7Q1@f3Q1`O2S3!vF$@f6Q1Tf3!#7Q$lO2S3mQ1@f4f6O2S3nQ19f7f8O2S3o!#B_+5!sa%5!#BG%!#=m'!s+;12=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf0!t-&DO2!s0$QfKfEO2S3pfDO2S3qfJfKfDfEf4f5f7f:f;fHO<i2D7__arith!wl$Di2E6__sat2!s6$Ei2F!s6%1!s6$F!s<'G2z0!s2$Gi2H2H!s2%Hi2I3Ha!s3%Ii2J3Hs!s3%Ji2K5heq_A!s5$Ki2L6heq_Z_!s6$L!#CI+>Q14!#T9%2:O2S3rO2S3sQ2:O3Q29Q1Wf<f!z~$t!#M4/CO2S3u!xE+;Q3uO3S3veS3wQ3v!sR0!v7$x!sR+=Q3xO3S3yeS3zQ3y!#GX/!}B${Q1@f=!#GX$3|!#E,$!s;'!#GX%3}Q2HQ3{Q3|!sA+!#GX&3{!s9$Ep-0Q3{O!#GX&!s=$!#GXE=f=!#GX%=!#GX2?O4S3~Q3}!u&0?O2S40Q!#R:$EO2S41!u&%!s;'!u&&42Q2HQ40Q41!sA+!u&'40!s9$!u&$40!u&+!s=$!u&F?f?!u&&?!u&3AO4S43Q42g00lXS44f@!wX$45!}b,!s8$!y%'W!sG'6fE!#IK+fEf@!sJ+46f@!#II%47Q1WfAfFO2S48!~`$VfAQ1QfHfBO2S49O2S4:!t:,AQ49!t;,P!s6&S4;fA!#Ja,49fA!t=,;Q49!t>'<Q1PfBQ1QfI!zD$4=O2S4>!tH$]Q2`Q2cQ2dQ!#Ha?!#E@/!#E,+z!#E6,!s/%tQ2}O3S4?O3S4@!#F'<i!s+$jQ31O3S4A!#GS,uO3O3S4B!#Fc@30O1S4!uE$DQ4B!t5:!tx0!tf$E!sP+!#Fs8Q3;Q!#Ei%!#<d;B!#A2O!#>4E!#=5'4F!#ByGZ!#<3+4G!tG<!#CmHL!tJ+HO7!#AuE!u\W!#>i$!t8,IQ3V!t9F!#B0D!#AXDb!#Az`\!u0$!#E7'4J!su,eO8S4K!#@Q+Q3fQ3g!#?S$!#?G$!#?>$!#?6$!#?-$!#>~$!#>v$!#>n$!#>f$!#>^G1f4!#8a'0f4!~Z&!#>Q+f!|Y$L!#>P%!#6i%!~`$Mf7O2Q3mQ3nQ3o!#nS$f6!s;$1`O2S4N!sW,6O!#>z&!#>?H!#>ES@fH!tD&OQ19fMfHO2S4PfMfNfGfHf6f7f8f=f>fKfLO=!#>5&M!#=}$5!s6$Mi2N!s6%4!s6$N!s<'O2z3!s2$Oi2P2H!s2%Pi2Q2z!#>o$Qi2R2H!s2%R!#>F$!#>?$!#>6$!#>+=3tO2S4QO2S4RQ3t!#>+%QQ1Tf!#cQ$4SQ1Wf=!#7k$TO2S4UQ2@Q2?!#=r/FO2S4V!x7+>Q4VO3S4WeS4XQ4WQ2UQ2T!#;t/@O2S4YQ!#fU$EO2S4Z!xP%!s;'!#;t&[Q2HQ4YQ4Z!sA+!#;t'Y!s9$!#;t$YO!#;t'YQ4Y!#;tE!t4$EQ16f@!#;t2BO4S4\Q4[Q44!#:t$!#:X,!s5$!#:1%8fF!#;c,F!#:L-8!#:h$O2Q1WfBfGO2S4]!{b$VfBQ4=!sz/!s6%S4^!sc'>fB!#;M-!wF$!sB+Q4=!t$'PfCQ1QfJfD!s6%!#;D8Q!#;A@2rQ4@!#:r:s!#9c,!#:d%_!#Yd$4`!#:854_!#Z'&4a!#[|<{!#[D$4b!sS+c!#:Z~!#:ZMO!#:Z/!#TuD!#:W1d!tDYZ!#Q,/!tDH!#QZ'4e!#;%^S!#=bG!#8z+f!#W3bZ!sw$[!w3'LO3S4gO4S4h!ur&!t'_O!#Vn&!srI!#V6a!#>@$JQ16Q4g!#Y4$4i!x2H4i!#V624j!#<ci!#<Z=0!#<Z,2!#<Z'Q19f!#zU%!s@&0O3S4k!#T3&6Q!#Tu$`O2S4lO!#T3+2f3O2S4m!s9%3f6O2Q!#S|,!#9=%5f6O2S4nf7O2S4o!sS$Q4o!#T9k!#T3'HO2S4pfNfOf6fHfIf7f9f>f?fLO;!#<^&S!#<N$6!s6$S!#<N$!s2%i2T2z!#<f$Ti2U2H!s2%U!s+$O!s+$P!#<HO4UO2S4qO2S4rQ4UO3g00m:S4s!$&F/!$&@0G!#T2&ZO2S4tO4S4u!$%~;?fDO2S4vO2S4w!$%~/?f>O2S4xQ!sC%yO2S4zO4S4{Q1S!#7i$|O3S4}!$%yL4|O!$%y9FfE!$$t&!#<L$f?Q1gf>O1O3S4~O3S5!t,%2S51!sf$!$%|&4|!$%|6GfFO4S52!$&#,EfD!$/Z+S5!$&#%S5!{4$IQ4}!{I$G!vi0H!vi'\O2O4f1O3!w;&1!vo946O2S55!vf0@f?O2S56!sC&7O2S58!$,o%!$4u0Q!$4p'2!$4p+Q!$4k'2!#=E&`O2S59f0!t|3I!$0%+@Q1QfGfAO!$7r%f2!yQ%US5:!sZ0J!u0';O2S5;O4S5!$1:$!te70O3O2S5=!th30!#SV%5!#y{$!x0$0S5?g00n1S5@Q!#S~$16!s}/fKO2S5A!wh%`O2i2V1z!sa$V!#DD/IO2S5!#@G'fAQ5BO3S5CeS5DQ5C!sR&5!#Aj'fCQ5AO3S5EeS5FQ5E!#D`/CO2S5GQ1@fC!#D`$5H!#4n$!s;'!v|%!tC$JQ2HQ5GQ5H!sD+!#Dc&5G!s9$Ep-0Q5GO!#Dc&!s=$!#DcECf!u-&fC!#Dc2EO4S5KQ5J!u,0!tx$LQ1@fE!u,&M!u,&!s;&!u,%NO2S5O!u,$LQ5M!sD+!u,+L!s9$!u,%L!u,,LQ5L!u,FEfE!u,&E!u,3GO4S5PQ5OQ2VfEQ1QfLfFO2S5Q!#Ex-EQ!s6$!~q&P!s6&S5R!#[d-Q5Q!#\1,5RQ5Q!#F#+FQ1QfMfG!#F#&44fHfMO2S5S!t5,!s8$!t4'W!sG'TfM!t3'4P!t+'TfH!z{'UQ1WfIf!vb$VQ1!#[IL!#[L=!#Zj&2zO3S5WQ!#[>=4D!#FV,t!sM-!#FP+!#FL+!#yp+Q36f2!#yG%6O2O4S5Xf1Q3:O4S5Y!#Fs~!#Fs2KQ3I!#@W%3Z!#@W$5!#G%ILQ3P!#BP+S5[!#wi;Q!#ulC!sr$!tG+S5\!#FW^!#wD89O6S5]Q!#vRF4e!#Eb`!#{t&!#|S&1O2S5^!#F|,HQ3KO3S5_!#F,J!#JaD5^!v[+!#vf`5_!#[j/!sr,!#FT?g!s[0O8S5a!#FTbi2W4__x!$9$$W!#Fb%B!#\G<!#Fn-3Q1Qf4f2O2S5b!#9['1f3O3S5cO!#F\&!s<%Q5bO3S5d!#Fu&8Q3!#w@&6!sk$3Q1@f8Q4nO2Q19f8f9!s/$!$G2$8O!#;Q$Q4N!#\KiW!#F]$!s+$!#sp+N!tB&QfTfNO2fMO2fSfTfMfNf!#<e&VO2f7f8f:fCfQfRO>!#F|&X!#F|$7!s6$X!#G&,Xi2Y2z!#\t$Yi2Z2H!s2%Z!s+$T!s+$U!#F|:!#?9%5;O2f6O6!#?f7Q5<!#AN5!s<&!vY&ef3f0O6i2[1H!xP$[!#E<$JQ1I!$J,:4!w>$!#C9,Af@O2S5e!s@$!$I|'O3!#DP4!sh']!sh2BfAO2S5f!s@$O2O4f3!#Dj'3!$Jr%!#B@64!#D#64!#D#/g!#D#3!#ID+CfHO2S5h!t\2CfBO2S5iQ5h!t\&4O3Q!#D80!sk,D!#BQ$jO2S5k!sn0D!#Au$lQ!sC%mO2S5nO4S5oQ5?Q!#Cn$5j!|O$!{8$0!#L:/!sj%EfDO2S5pQ1WfEfJO2S5!$N%$!uX'!#D1%!st&m!st+Q5q!#DZ'!sJ'FQ5E!#D[/MO2S5r!}$+EQ5rO3S5seS5tQ5sQ!#@1%!#B8,GO2S5uQ1@fG!#B8%v!}q$Q!s;'!#ay%5wQ2HQ5uQ5v!sA+!#B5'u!s9$!#B5$!#zg$!s1%Q5u!#B5EGfG!#B5%G!#B52IO4S5xQ5wQ5SQ5UQ!#@#%VfIQ1QfP!v^%y!#BA-IQ!s6$!#BA'!s6%S5zfI!#BA-yfI!sL+5zQ5y!#BA+JQ1QfQ!#Hm${O!#aE8!#6%,!#@,$!#@%25Q16!#62$|f1!s5&3O2S5}O4S5~!#?~B!#md-!#:O?!#[I'!#?^$\Q3O!}`$!#990!#9+LS6!#8[-!{+$1!u>$61!#7A$!s:&Q1QQ4mf1!zu-!#798S62f0fOfPf6fTO!#Uf$D!#6:4!#64$!#6-Tn!#6-&!s5%kO2f7!#6=;o!#6=7o!#6=/5f0O6!#683!#5X$g00nOS6!#4j96!#4j66!t'-f0!$Y<%100!t0,n211!s<&2!s/$!s'$!sFI!s+$0Q4sQ51Q5!z8$!#Vv'!#3G$2Z!s;$!{t%TQ1cf1f@Q1gf0O1O3!s9'!v]'5O2S64Q1g!s7'8O2S65O1S66O3Q1=!uB%!#Wh&2!#Wh,GfF!#Wh1!t5$?O1O3S67!$V,%!#5-&4v!te9Q2\!sW%8!s=+0Q!tJ/!sp5y!sp0!s_,Q46!u^-!sd:1TQ1D!s/$Cf?fEO2S69Q1cf0f?!t\$Z!sd&!$^=,0!$fu%!sZ$DQ4xO2S6:!s[$!uM$gQ4y!s\8O2!tx@Q57!uq%;!t|&S6<!$Y]'!t~%DQ1k!$az&6Q6<!u5+f0!su$!tu<EQ56O2Q!t%$!tc3O3i2\1b!t5$\!t5<68!t8,!sl9!sg&!#tY$!#:2-HO2S6=!#:2'@Q6=O3S6>eS6?Q6>Q!#s%$!#:2-BO2S6@Q1@fB!#:2$6A!#7`$!s;'!#:2%6BQ2HQ6@Q6A!sA+!#:2&6@!s9$Ep-0Q6@!#:2'!s=$!#:2EBfB!#:2%B!#:22DO4S6CQ6BQ44!#?X%6D!#9w+!s8$!#9P&h!#Se$!uQ%fHfCO2S6E!sD,C!#T'%6F!#>w%2VfDQ3pO2S6G!sz,!s9%!#:s+!sI'HfD!t,'3q!wv'HQ3p!s}'IQ5RQ!#:_>!#:\7!#:R$!$Mk'6J!#:M+!#:'H!$FJ'c!#:'$PQ4g!#Ls'!#:%D!tk'!|9&f0!#9i%!#4,%Tf0f1O2S6K!$fM%!#9g%f0Q1cf<f!|\$!#BL$KfJO2f6O2!}H%cf<fKQ1gf4O1O3O2!#:+k6:f8O6Q69f;O6Q4~g00nlS6Lf0fEfDf?f>!|#&!{Y/!y[%6DQ!xl+6GQ!wy=!#Nf&!wy35Q16!v-%M!#X=C!#U=9d!#U@:3O6!#Qn-d!#?1GBS6N!t{'!~1'0!$gF%!s4%1!#>n5BS6O!$+3$J!#;t$Jf9O3!whl!wEd!|@:!|'/!#vkY!$4o-6P!w4+6P!#C?HS6Q!tj'9!|$'RQ19!#C?&S!#By4S6Tf0fPfQfN!w%mO7!#Bf'4zO2S6Uf1!s8,wO2S6Vf2!s8,tO2S6Wf3O!#>G0!#MK%fGO2S6XQ1gQ6W!#@:,0Q6V!s;$U!#=o-4~O3e!sm7!#D++4u!#6%$g!#D/2!s?%!t10!sa3{O3O2S6Y!sd7!sB&Z!t]=g010LS6[f0Q4uO2Q1TQ!s3%{O2!sX150e!xB$2Q16!#CG3Dg011cS6\Q1dg012@S6]f@!x^%^Q1Cf1!#p}$0O!#P[$!sO$Q6]Q64!}1%!sH%Q64Q65!sJ%g012]S6_!#6V$d!sV$!sq&56O2S6`O2S6aQ1e!sq%fF!t=%b!sJ$!#Af$cO2S6dO1S6eO2S6f!#Cp;D!t`'!t{-Q2\O2S6gO2S6hO2S6i!u,+!{1'j!sT+0!u-$S6!#|C$!u+&!t?5y!t?0!sx-Q4!#5~%l!v&+46f0O2S6m!sy>D!sd'v!sR%nQ1Cf0!sd$vQ4yO2S6oO2S6pO2S6q!#Ao&!tK&f0!sw/\g013=S6r!u\,?!s{%s!s{'f?!#zW$6!|,$uO2S6vQ6qO2S6w!wi'!sS&!#EQ$!s'$y!wi,E!sw%z!sJ$fDO2S6{O2S6|O1S6}O2S6~!$xm+6w!$x#$!#Zw%DQ6v!$z_$70!s7'q!s7&1!yG&3_S72p-0Q1}g014YS73!w401dQ!w#0Q57O2S74O2S75O2S76O2!tC3i!t2&7!s7&76!s7&8O2S7!#x9&DQ6f!s>&:Q7:g015JS7;p-0Q7:O2S7<O9!w,$5g0166Q!vW&Q1}Q7!#},$!sk%s!sk&=!s7'u!s7&>!xm$!uT'Q73Q79!#Bc&!sP%^!sP&?!s7'h!s7&@O2S7AQ!u#%Bg016VS7CQ77Q7Af0Q78Q78g017GS7D!v[+8:!s1+90O3S7EQ78O4O6Q!uW$Q!uG09`S7FQ6sQ6u!uJ&1!tg-n!tV&G!s7'p!s7&H!uJ5BQ2YQ7A!sd-l!sS&I!wF'!$~a$S7JO2S7KO2S7Lg01:AS7M!#gX$p-0i2]1!#e0$]!u:%;<S7N!#gw&}Q1}O4S7O!t;$CQ7AQ!up'Q7EQ7AO4!v4$Kf0O;!uf4Q7FQ6nQ6p!ua%!tu&!%%q&!u-+!%&o%7P!s7'}!s7&Q!zk&;cS7R!w'+<^!s1+=PO3S7SQ7LQ7:!sx-a!sg&T!s7'e!s7&UO2S7Vf0O7!tp-yQ6}!wS&PQ1<Q!yi,x!s]&W!wE%!tR&Q!t@&V!t@$<Q!y^,`!sV&XO2S7YQ!t=%Zg01>BS7[Q7TQ7Yf0Q7U!s%$!vg/UO4O6!td0sQ6x!td&Q!t-'|Q6_O3S7\!t\6Z!tY$!}C+d!sQ&]O2S7^Q!x`-!x[+Q7O!sZ$[Q7Y!t\1YO4S7_!ts$]f0O;!tg'g01?4S7`Q6|O1!sS$\!~^-z!tA&a!s7'{!s7&b!v]8^!u#&!sg,b!sV&c!s7'c!s7&dO2S7eO2S7f!u@F_Q7]Q7e!u/3US7g!ts${!vu&=Q19!#7`$!y|$@7S7h!t&2i2^1!#nB$^S7iQ!|#'!sF%00!uE%OO4S7j!zP%@f!u[+O3S7k!sY2!t}'!|o,g01AO!sI+g01AmS7lO4S7mO4S7nO4S7oQ3Ng01BKS7p!st6!sk$C>!sv%O2S7qQ7OQ7nQ!sT'!sK%Q7q!s+$mg01Ck!s=%!sF&7l!#=>$!vK$!%,h%g01DMO4O8O8S7rQ7L!#6B&9!#@=%7sQ!#6/$tQ!#3c$u!#3$&t!wP$?Q7sf0Q7@!s%$!yu/@!#5t$K!s%$!s?/K!s?%f!|g'sQ!|Y%vQ!xl%w!xQ'v!t00X!s%$!so/X!so%e!s%$!s?/eO4S7xO6O=!y/+ECS7y!xv%!sL$GQ19!#>e%!#6r2uQ2YQ7t!u}%!#?o&7zQ!#6`${O2S7|!z_<!#6@%t!t_1tO4!u}${!uH$IQ7zf0Q7J!s%$!sN/JO4O6O;Q7w!s%$!#;v$wO2S7}!#6m+y!u-&!s[$>Q1@f0Q6t!u>5|!x:&7sQ1@f1Q6gO2S7~O2S80Q!u>$81!t{&80!}$Cs!tw1sO4S82!xb$~!#8d${!s%$!sJ/{!we%!uA%!u6,23!t~&!sN$H!u6&o!u6481Q2YQ80!tP$z!u9%74O2S83O2S8!s0$5!wNB80!ta080O4Q7{Q84!ueCz!uA1zO4Q7JQ83f0O;!wf,!uK3o!uK&W!uK%4x!#5i385Q7w!{_,!uK$56O2S8!s'$7!{i%88!tS$vQ87!w^E82Q7XQ86!wM%!{s%x!#9],!ti$4!#9\&a!ti$fE!th788Q1<Q87!yN$@f1fFO2S89Q7dO2S8:O2S8;!t^B87!w717O4S8<Q7eQ8:!z&$cQ89f0Q7d!s%$!w&/d!{b%!#7s,EcS8=!#GK$!sK$bQ19fD!}i'!u22;!u2,89!$k?$1O2S8>O2S8?O2!u/E8<Q8:Q8?!yjC9!uY19O4Q7dQ8>!y2%!u6-FCS8@!#IO$!#\Ag!tC$6!s%7!$6]1AQ2vO3S8A!$V&$8B!$j_;4CO1S8CO2S8D!$Vs,}O3S8!$jC&S8F!$l#;!%35+lQ8!sr$GO!w=$HO3S8I!sU&!t&+31!t&&J!$8C'S8K!t+&!s/,!t>4!tk0!%4k+S8L!sY'L!uY98GO2S8M!s:'t!%4o$8N!$:798IQ!sB=D!vt$!tG&O!v1<4DO3Q!$ZG+8P!$;D58A!sE+Q!u8'!s/+!sW'!t258H!si,2r!u}-R!sP4M!w8-z!$<w;!vv0{!sw-S!tR'S!wZ3!t:+!s/,!sA+B!$]&2!s$K!#iK2X!%8M+9f3!#df%7O2O4O4!$=~~!$=~2Z!$=~+5^Q3OO3S8T!#j<&5]!$=Q=!#ez8:O6!t@BHQ3PQ!t2+!$=fG!$`[s!%4m&!$<w-8U!$@mHK!u6$!sS'!v?>!sl?8U!$`mNK!$`m/!vQH!tKC!$_W-ZO3S8V!$?Yg!v}$!$?Y'!$?V`^Q3a!w/,!sr'g01FcS8W!y@f6P!uDBL!vF1HO3!wI+S8X!$H#[!#k%,!tONK!}]&8VQ3KO3!tZ-!zB>!uo_!y%+O7!vw<!slE!x{-!{wFL!uK-O7!$d-gWi2_4__x!#@D$_!s+$!$D^B1!$Da,4Q1Qf5f0O2S8YO2!$yD$<f8Q1GQ16f2Q8Y!$/}%!sY+1!sK%!sF$4f7!#|c,7!#is$!s@&!%i8%Q1@f8Q1Tf!#xk$!$dj%8O2Q19f9f:!#DK$!#Qm'!$dm$8ZQ!$eL&5!%`>$!t3+8!$z{,Tf8!$eL'9O2S8[f!$A=$!sW,<Q!sr'8[!u>+@f6!tG%9f;!%m\'2!$FAi_!s+$!$FG/5{fJ!v8-JO3fPfQfJf6f4f<fKf5f7f@fAfN!$F;&!#s&e2!s$>3Q6\Q6qQ6_O2g01GGS8\Q6qO1O6Q!#sS%!#sH%!#s=,!#ml'!#j`-6W!sy%!#oj,V!#Ih$!#l$%6VQ6U!sJ'_O2S8]O2!#j}1!sp$4V!sL'}O2!#r3&D!s~-X!ze%^!t%,X!tM,!s|-!sH1!s}9g01GfS8_Q1I!s%$!t0$5=!#qt+5>O2O2i2`1c!|]$`S8`Q4|O3!u1']!$:R32O3O2S8a!uu08a!$:d3!$dL%!tc053!#t=$1O4O4i2a2E!#x{$ai2b2E!$%t$bi2c2E!%@q$c!{C$!%n?AD!$e<+;Q1QfBf<O2O2S8bO2O4S8c!$IU%!$K004Q!$G+/<f;O2S8d!%%q$8eO2S8fO4S8g!sd$S8hO3S8iO!%mvM8iO!$j{9CfB!%mv%8j!$:<'<Q1gf;O1O3S8k!%mv78!#r[$!$jx1DfCO4S8lf!$jx+BfA!t-'mO2S8n!%m|-ei2d3Er'!w#$di2e3El!s3%e!s9%!s2'0124!tK'V!#d+$8of3Q!%n+-!#e,%8pQ29Q1o!$6e/@O2S8q!~o+8Q8qO3S8reS8sQ8rQ!%jt$!$6e-:O2S8tQ1@f:!$6e$8u!#56$!s;'!$6e%8vQ2HQ8tQ8u!sA+!$6e&8t!s9$Ep-0Q8tO!$6e&!s=$!$6eE:f!%m'%f:!$6e2<O4S8wQ8vQ!%fJ%Vf<Q1QfCf=O2S8x!#94-<Q8!%FR'Q1P!s6&S8yf<!#9@+Q8xf<!sL+8yQ8x!#9C&Pf=Q1QfDf!}V$S8zQ1!%+2F!#MN05WQ2}!#Mj9!%';+z!#T5%{!sP48{!sa85W!#PG+!%'e<!#M-$8f1Q5}O4S8|!#M$q!#L%86O6S8}Q!%[y=!#@~AMQ3a!%\j+Q!%[V$!$c3Z!t8@c!t82!$cBDg01HBS8~!sB6!t85g01HfS90Q!%YY%g01IF!s`590O5S91O6!tJ,e!#C5]!%$73!{x$f4Q!%U'%Q19Q3hf2O2Q!%T~'!~[&3O2Q3kO2S92!#3d&Cf3f5O2S93!#wN$92!#@?QBf0Q4^fIfBfC!%Ss%;O8!u>$!#?b$E!s+$F!s2-G!s+$H!s+$!$~SEpO2Q1oO3Q!$~@?CQ3rO4S9!$Nt$S95O3S96!#9AL95O!#9A38m!#91';Q1gf:O1O3S97O3S98!#94$S9!%[n$!#97&95!#976CfBO4S9:!#97,Af@!#97%9;O2O3S9<!#97$S9=O2Q1IQ96!#v'&IQ8c!$|w0!uY$>Q!${X6E!#<c%8y!${K&!$^41fF!sH'zO2S9?O4S9@!$]c+!#5_$!$RL$!#A`$!$\m-!%V0$!#9z$6X!wq'f?Q6XO3S9AeQ9AQ43Q42!#9m/AO2S9BQ1@fA!#9m$9C!zW%!s;'!#9m%9DQ2HQ9BQ9C!sA+!#9m&9B!s9$Ep-0Q9!%|M+!s=$!#9mEAfA!#9m%A!#9m2CO4Q9DQ4:Q4<Q!%R%<!}+0!#8Z4!%Qu5!#dL'tO3Q2}O3O3S9E!#8T39E!#883!%<s|SQ!$sq?!#Vj?!%;t$!%84'!$snH!$rm,!$o<$!%6dvf5Q!$nW%Q19Q5bf3O2Q!$nR&!za$3!|P%!&7$%5!{=&S9FQ19Q3l!$]g0!#NkNBf0Q!$dd$QfNfHO2O2!%KB%4!#C,%PO2f5f8fLO9!#5o,Ni2f!$mn$!#Hp$!%h$$!%KB$Q!s+$!%Jp;!#5q%9?O2f4!$^9:9@O!$^95!s<%O!$mP/!vy$!$mK1SO3Q63Q5g!$]X8S9G!$];H99Q9=Q1!$];4:Q1!$[T2<!$Z[0!$\c2!#I@7!$Z{=;!#3}$H!$Z{$;Q1gQ2:!$Z{>28!$D9%Wf;f@O2S9I!$Pe%27Q9I!$D_&!$[&@!u@+Q8bO1S9JO3S9K!%oL$9L!$Z|?9LQ!$Z|,!s[$!$Z|:AQ8dO2S9M!$\<$3t!t?$eO1S9NO3S9O!$ZN>!tH%6_!tH39K!tK,!sg@!#Jv%@Q2?!#Hx&!%Pv$XQ2[Q2\Q1!$Mc:!$M`2M!$VeRcO3S9PQ3PQ9P!#C_'!#3V>!wc/f0!wN&QQ9Q!$VG&f0Q1cf:fE!$U{+1!}]/!}ST28!}K$9Hf7O6Q97Q6Lf0fAf@f;f:!vZZ6NQ!$S1&D!$S1$Df7!$O-/!tvV!tXYQQ6Tf0fJfKfH!tPaO7O6Q3s!$PA$!|N-0Q3uQ1gQ3s!~j,97!$OTC94!$OT9!s?%!sr<6[f0Q94O2!sD/98!$NU4!#4a'!#\;+f<f1O2S9R!$F|&f<f!$NK'_O!#\8&!sF'!}k%SO2S9T!$I5+B!sj%U!sJ$!#4c$VO2S9WO1S9XO2S9Y!$Kd6f;f0O2S9Z!#^:';!%sK$9[O2S9\O2S9]!~B'Df0Q!sm+\Q6rQ9]!tk'!sg&27O2S9^O2S9_!tk,A!t3%`!sJ$!#5l$aO2S9bO1S9cO2S9dQ!$C5'9]!$C519Z!$@s$9!#_l&9\!s7&f!vB$!$1_-!sG%!vL-1Tf<Q8bO2S9gO2S9hO2!t,3R!st&i!s7'!$Hk%9jO2S9k!#GE%DQ9Y!s>&lQ9l!$5g%9lO2!$ES-9ZQ9\O!$ES,9d!t=3_!sl&m!s7'c!s7&n!uD%!$,b,9kQ9l!sa-T!sP&o!s7'X!s7&pO2S9q!$E<09_Q9c!tY%9mQ1<Q!v^,!$KU%9r!t@8q!t@$<Q!v/,S!sV&sO2S9tQ!t=%uQ7[Q9oQ9tf0Q9pQ9p!$-J/9p!$E729ZQ9^!t_&n!t%'!$B`%9v!tW6u!tT$t!sQ'W!sQ&wO2S9x!$0RA9!$;<09tO4S9y!tv$w!$C--Q7`Q9b!$E2$9v!#MD&DQ9`!t<&z!s7'a!s7&{!vS8x!tz&!sg,U!sV&|!s7'!#`+%9}O2S9~O2S:0!u;E9yQ9wQ9~!u&1gQ9`Q9a!vk&e!#mR$!$4:%hQ7iQ7j!so$kQ7oQ3NQ7rQ9k!#FW$!#3t%:1Q!{F$:2!t7$iQ:1f0Q9jQ9j!vW1jO4O6Q:!#RV$<Q:1Q!xu$:3Q!u:%4!tw&:3!so0sQ9!$==09s!so$9~Q9~!s?1~O4S:5!$AX+Q7y!uD%!uS$fQ1@f0Q9[!~J4:2!t_&1@f1Q!~=$:6O2S:!$:GB:1!tO0:1O4S:8Q9jQ:!$:X$:4Q:4!~@&:4!~@-23!tY&!ti$r!ti%27!y$4:7Q:4!vP,!to$8dO2S:9O2S::!vZ&;!t\$3Q::!u$E:8Q9sQ:9!to$!vd%!vS$!$<I/27!ti&z!ti$!%Q?$!th4;!te$:!$<I'BO2S:<Q!zW$:=O2S:>!t^C:!v`1:O4S:?!tb$=Q7CQ9|Q:<f0Q9}Q9}!x\1}!$<I0Q8=!#8m$!u,${!$Ic$0!u,8>!u,,:!{0$A!{0%@O2S:A!$<DC::Q:?Q:=Q:A!$<DA:<!uT1<O4Q9}Q:@!$<D0Q8@!#:l$!#FJ]!#Ud@r!$8P+S:!$<#34A!#g_<31!sa$S:C!sE<!#VB48E!sS84DQ:C!sS1!$=\':!$6e;!#Hn'!%L|~!%L|COO3S:D!$+1HH!%L|/!#X-Y:D!#X-0!tAF!tn+!#XXF!#g~IQ90!$1S,!$0%-KO3S:E!t@&g01Ij!sc7O5S:F!#h=-!t\9!%Ko,!$2F9!$13=!$/X^!u8+!$/X<!&-8B!$4d$!$/-,S:G!$/1+!$/,^Q!~852!%LE10O2S:!%'w'f2f3O3S:IO!#\l&:Hf3!sD,Q:!%X|%!#?1%1C!$,G$1!&lU$Q6_O3Q19!&%w$S:JQ1}!#>'%!&Ab$:KQ!$0,$T!#kq$O!#lA&<Q!sA0!$,T%!#8g%4!$0&$9f8!t5%S:LO2!#]wYW!#OT%Df4f:fEf5f<fH!#]a0!#O`S2!s$63Q6\Q9]!#MN$8\Q9]O1!#P/0!#N6&!#La/3sO!#N-4!#M&/;!sG&9c!$+>73u!xA%M!$&J'3u!s|8!sH1!s}:!$+9$8`Q95O!$'j<9:O3O2S:N!$'j/:N!#Qq3:!$'j,!t7'9<!$'j,!vo$!$'LGB!$'L+9Q1Qf@f:!t%&!&qi'O3S:OO!$&`M:OO!#pE39;!#`6':Q1gf9O1O3S:P!$&P7:O!#p?6BfA!&qH&uO2S:Q!$&=/!ui$!$%{/n0112\0102010!tT$!sD$!v;%\!sJ$!#Pn'j!}%&!&v|'!&vb$!&vH9SQ1sO3S:R!v4PRO2Q!&t19:R!uN%!&s^/!s0$4f1Q!&sJ-y!#K:$:Sf1Q1|Q29Q1qQ!$'_-!$%a-44!&2J$!#4\+!&-9/T!&-U-fBf=!sA/!&-S'Wf>fCO2S:TQ1!$%CK4c!s/'!&,m&!&,W74?!$$_H!%9?$!%e}&!&`7,O4S:U!#?uY!&?~<8}Q!&?Q_4IQ4fO7S:V!#><n!&Zd$Q!#~t/!&=t&!#~tm!#Ja$!#:K+0f3!y<&f4Q!&=R+4MQ4lO2S:W!#:b+5Q3lO!#Z,%9F!#;@%1=!&$w$@f4!#wx%!#9g7!$#:F6EfH!$#:'6f:fG!#9h/!$#<crO2Q1qO!&;}&24Q1Wf:f?O2S:XO2S:Y!$6$/AO2S:Z!vG+9Q:ZO3S:[eQ:[Q!&S9$!#{6-;O2S:\Q1@f;!#{6$:]!vi%!s;'!#{6%:^Q2HQ:\Q:]!sA+!#{6&:\!s9$Ep-0Q:\O!#{6&!s=$!#{6E;f;!#{6%;!#{62=O4Q:^Q!&Rh$44!~S%!y$,!s5%!vL%:T!%EF$!#3?%C!&rw,:T!&s;$O2!%1g%!$5SR2z!$4T-!$4p32vO3S:_!$5r::_!sa44E!#3g@!#3E\d!#3E>!&7mG!~~p!&6q&!~~1j!~~x0!~~$!#F]%f4Q!&3f%!~j1!&3R$!#dZ&!&3K&3lf5O2S:`!~r$Q:`!~s?!~mA19fIfDO2fIf4fCfD!$3/5!&2n$N!s2-!&2\V:YO2S:aO2Q:Y!$3:38hO3S:b!$E7MhO2Q8kO3S:c!#>J$S:d!sD$!#>M&8hf0O2Q8nO3S:e!#>P$S:fO2Q1IQ:b!$1y+!%j]2TO2Q4q!&00%!$2&8!uI'TO!%iR0>f=O2!s=$!$2A14{!$1~+!%<s%9Q6k!$1w-!%;w/9Q6m!sC/!$n[F!#sX50Q62f0fH!xK$M!%a#/!&89/!s+$!%MmCUf4!$PD$5!$%P'6YQ6ZO!$%&:!$$YJ:dQ:f!xX0!v'%3t!x@'!#~?+0Q1gQ4r!$$Z;!$7k$DfC!%^?1=Q1gf<!#GW$g!$$j18e!t64Q4T!$%j1!s\4!$%H-<!#ae$h!$%H$<Q9JO!$%C;!$#A$0Q3tQ9N!sM6O2S:i!t_:Q4U!u9%j!#|^$:k!$%-3!$#d-:k!$%--!v^$=Q1gQ8y!$'4>1CfBQ4SO2Q!t5$!tl5l!$%#1!$&I-!tA&=!tD+!sj:m!sj+!#={$!$:^$!#<$%3Q42Q45Q47Q!&di%!$%&n!$$t$!#[C%c!%kk$!$%#P9Q!u[%f0!'EJ'!$$|'4!%X?+FfEO2f4!#{h$!$%2/!}4U9M!},$:hf8O6Q8k!$%2$BfAf<f;!vbZ!$%2&5NfE!$%'1!toU!tQZ!$%'%KfLfI!tPa!%RQ,8fO2S:nf1O6Q4R!%RF$!|[-!$$o38g!$$o9!s?%!~c,8k!$$o48gO2!sD/:c!$$o3!#4w+!#Xl'!%M`-4rO!#Xa36]f=!#l8$o!sP%4SO2S:pO2S:q!$#'+C!sJ%r!sJ$!#43$sO2S:tO1S:uO2S:v!#5C;!#ZH,4T!sn%w!td'Q4T!$&M0!sn2!%NF&3t!#[%$x!#Z_+tQ8eO2S:yO2S:zO2S:{!~}'Df0!so,\Q6rQ:{!uf,<!sq%|!sq%!#rx$}O2S:~!$'X-0O2S;0!sJ$fAO2S;1O2S;2O1S;3O2S;4Q!$#M':{!$#M1:!%D8%;5!s7'z!s7&!$i/$!$%k7!v30!&L3$;7O2S;8O!$%l2:!%O$$S;9!s7&;!'H:$S;:O2S;;!$%l':!%O@%;<Q;<!#vR%;<!$%l0:xQ:zO!$%l,;4!t=3!%HR$S;!%Fh&;!$P;$S;!%MS%!#s2,;;Q;<!sa-!%PX%;!%Fs&:!%N6%;@O2S;A!$%l0:~Q;!|/$}Q;=!sk-|!sZ&B!s7'!%Ii%;C!tN8!#O-$!sd+o!sS&!%TR&:!%M=%;EO2S;FQ!tY%GQ7[Q;?Q;Ff0Q;@Q;!%?l0;@!$&02:|Q:!%J#%;>!v7'!#g5$S;H!te6GQ1<Q;!'UD&:t!sQ&IO2S;J!#v>A;F!t\1FO4S;K!tv$I!$&02;2!$&0$;H!$%G+;0!t<&L!s7'1!s7&M!va8J!tz&!sg+:r!sV&N!s7's!s7&OO2S;PO2S;Q!u;E;KQ;IQ;P!$&02;0Q;1!vk&5Q19!~O&!|:2;;!#Ke%!#3N%;RQ!{X%S!t,$9Q;Rf0Q;:Q;!#{i0;:O4O6Q;QQ;Q!{l'Q!{l/y!t>&!tN$B!$'/$!#{N4;SQ;Q!yr'9!#66%;TQ!y_%UQ!u|%V!ua'U!s/$DQ;Tf0Q;EQ;E!tc1E!tc%PQ;P!s?1PO4S;W!z+/y!t^%!tm$6!$%/$:y!v=5S!w|$R!$%%$!#3C$XO2S;Y!w_CR!tO1RO4!vd$Xf0O;Q;VQ;V!vU'V!$&o2:y!tf&C!tf%8d!vV5YQ;!%R\&;T!tl%4SO2S;ZO2S;[!vW&\!tY$UQ;[!t}CT!t}1TO4!v~$Z!t}%!vo$!v^0!tw$8d!tw&L!#Rt$B!tv8\!ts$[!$&}'CO2S;]Q!{L%^O2S;_!tlC[!tl1[O4S;`!tb$^Q7CQ;NQ;]f0Q;OQ;O!sQ1O!$&}4B!xf+M!$&T$0!u,8_!u,,;]!#gH$!z[$aO2S;b!$&}C;[Q;`Q;^Q;b!$&}A;]!u%1]O4!u@$a!$&}6AO2!#HE]!s%2!$%{3!%;a+;!#i8&!s/+!$%v-!$'7'4bO3S;d!#\e1y!t%62w!#]23;d!#]_:!'L4'!sB,8J!#]_7!$&}~!$&}EH!%,?M!''U$!sS+!$[wZ^!$kH1Q!$&Ew!uP%!&sB+!$%th!$%Z_!&<S15_!&<S%!vnE!xHZ!%yG-;e!tqG!&R]'O7Q!$&\~!$&\&2!$_[$!#ng%5!#hd,5!$nl$iO2!sG&DQ93!#x4$!$&-'!$%b-Q1QQ4nf!#|G+!#=&'5!#n~+4!$Ha$!$%naKfLfEfFf:f4f5f>fI!#o+/!#PKT2!s$83Q6\Q:{!$%p':{O1O6Q!#Pi4!#Mb-R!$#a/4RQ:nO!#M`+S;f!$%+&!#LX%1Tf<Q3u!sJ&!#L4$g!$%-+!sV+6]Q2>!t&02>!s^3h!$%f58hO!$%f<8lO!s_$i!t#0;i!#Rh3l!$%f,!t:%jO3eQ:e!$%i2a!s+$b!xg$!#~46!&Ql6:XO2Q:a!&QS'S;k!#~UN;kO2Q!$%>9;k!uP$!$$xCQ8of3Q:Sf1Q8pQ!'q&+~!$$d%9!'wD$S;lO!'pn,2!$3-+@!+$y&!#<X+!'q}+;l!sy,25!sZ'Q24f?O2S;m!sz08!sF,7!'s0&!s{,!'qW,;m!$vz2SO3S;n!'woMS!#jf&;o!v[%S;p!v^01S!#jf+;!'~o$1S;rO2Q1IQ;nQ63Q59!$hZ4!s+$0Q4sQ;pQ;r!tN0!#W/$!#ck/=!#cN?1=Q!#bS3!sF3!#b/D!#@\5!&6}2!$%I$!$d%Ic!#a}0c!#a}C!t|,!#dQ%=O2O3f!'Pi$!#4g$Fi2g!$n:$!s<%!sl%F!#4e:!#aMY!#aA=IfCf5!#_o/F!tWH!t9N!#a%%IfJfG!t8U!#`u$!vg'!zy%seQ!s&$o!#_`+g01JNQ!#Y+$!yA&DQ!#Vz'!$5i%2S;!#UD$!#SV'f!~-'!s3$!#T:&uO2S;v!z|&2YQ;u!sG&!#Tl$!#;c'1d!+6u%;w!s?$!sX%S;xQ;v!sI,3f2O2S;y!sI-Q7g!t_%f0n20!#jK&12!s-%0i2h2b!#o0$hi2i2b!'[~$iS;z!uP&;x!}P$h!s+$iS;{f0Q:qQ:ug01JjS;|f1f!';f&@!s2&;T!s7+2!$#e$9f>f2!s;&!t|&!&/=$!uY$Cf3!%ih&!vB,!&-j-!sL'!'<%$O!v\%O2f0Q1@f3f?O2g01KOS;}!t,0@!#>Z$Cf4Q56!t,<F!sL+!%iR$!t,&Q;zQ!ud$6]fAf5O2S;~Q1Cf5Q5eO2S<0Q!t<+;~!t#/<!x&%Q!#AF%!&#[']!y0&<!t-&!vM$2O2S<!#@;%!#Q\$1O2S<!&0;']!xf&<4!xf/<5Q<2!sI,!xf%<6!xf/8=!xf?!xT$!%wo%!tw&<5!xQ$6!#7/$!~J$6Q!&~{$!&ax$!&|^$!&aR%!#N~:!&A-tI!#Fe,<!#Jh+<!&]GI!uT'3Q<!&\l5f0fJf>f:!#34U!sX%HO3!s0,!#:?$!#x|$9!{C&;|!z<&!{w&!s3&19Q56!$J-%!s?%!yn%!s?$ef5!|:5B!%Q3$Cf6Q5f!{3<H!sL+!&~<$!|:2!sb%g01KiS<8!t-0C!$J^$Cf7Q5i!t-+S<9!t13I!sO+!%%1$!t1&S<:Q!#5`/e!v#$6!#5K-1kO3S<;!#>l,Df0!s<&!s^-1!s^&!{T'=Q<;!sD,2!sD0g01LCf0O1!{O>\!}M$!xa%\f0!u>&J!%U`$Cf8fI!uf$1!#7q0;t!#j40f!#k[%<;O2S<>!u;'<Q<;Q<!%Da&DQ;!#kq$!u2'?Q<!#gR'y!s@-Q7F!}WDh!#73$!tg&<?!#70-!#4G$Kf9O2S<@Q1Cf9fJO2S<AQ4s!t?&<@!u8&!s4%A!s4&!#4F0<!w]%Q1:!uH'9!tg%!sF'4!uF0BQ1:!s@'6!uF0y!uFD!#[q$8!}I'!%WN$7!s+$8f0fLf:Q!&n?$!$<v-OO2S<!$:='fGQ<CO3S<DeS<EQ<DQ!&lg$!$<y-IO2S<FQ1@fI!$<y$<GO2!wo$!s;&!$<y%<HQ2HQ<FQ<G!sA+!$<y&<F!s9$Ep-0Q<!'PS$!s1%Q<F!$<yEIfI!$<y%I!$<y2KO4S<IQ<H!#^C?!$;#'?!#\F1S<J!#\;+!&m8C;!'&7aO!#Zl1!sr&6P!#V5P!uO-:!yv%3O2Q19!'En$!#7='!#TS7f0fNfBfTf>fDO5!#7M,!$D?4!#7M7i2j2H!$%Y$j!{b31C!#=&&K!{k&@!#<^&L!{=&2M!sR,!sA&M!{w0NQ<L!sI,!#<y%O!|$/23!|$SN!|$2:fK!|$&!{Z/!y\E6Q!yD-!%OTE!#<zD!'/hh!'-q%L!sr3<7!#\}V!ug0!&/e$m!#<8$3l!'}8$@!z#G!s+$@f0fMfNfSfBf;fCO6!z/U!z%%O4!s0+!%_%$j!#>^%H!#>^%Q5ff6O2Q;}Q<9Q<:!#EF-Df8O2S<PQ1Cf8Q5lO2S<QQ!#=G'<P!#EF/Q!#EF7<K!s=%!&Zx&Q6R!s@'M!#<L/RQ6S!s@'O!#Dq/@!#DqRR!vb$!#Dq+9Q5p!#7s/LO2S<S!#7s'DQ<SO3S<TeQ<T!sO0NO2S<U!sO+FQ<UO3S<VeQ<V!#8;/FO2S<WQ1@fF!#8;%X!#8;%!s;&!#8;&YQ2HQ<WQ<X!sA+!#8;'W!s9$!#8;$W!#8;+WQ<W!#8;EFfF!#8;%F!#8;2HO4Q<Y!u#&4pQ1@fH!tu&!'dr&pQ4OO2S<!'dk$pQ<Z!sO,!'dk&p!s9$!'dk$p!tn+!s=$!tnFHfH!tn&H!tn3JO4Q<[!#3J?!#IH1!#9jD!~X@!'9n%!+8V'<\!~[,\!#9IY9Q6K!~F%9Q61!~G0!#9B4AfLfMf:!$EI/!~7Q3!s0,!~/,!|0-!$D~,i2k1o!sS$k!sQ$[!sQ=!sL%!t%&[O!%fc&6_Q!#f1-6_Q!#e`71SO3Q!#df$;q!#df,Q!#dZ:!},$]O!#d9M<]!#`_%!sP$!#d90<]!#`Y'!~Z%!#d95!$f?V!sJ:!vC%\!uS9!+dZ$H!#g51f:!$j%'!#3h%9O2S<^Q1Qf8f!#k\&!+\w9!s{'Cf7Q1Tf2Q<^O2S<_O2Q!'[8:2f7O2S<`O!$NF,<_Q<`!t6?O3S<a!wZPaO!%o499f8!$K-12Q1gf1!#Dq$b!x49!%sE%!$k_0:f9!+^%/8f7!t$'S<c!x_0!wW?C!w=&:O2S<d!#N9$!wh<!w^&Q<d!w_OQ<d!w`&e!w`=Q<d!wa%f!wa0eQ<f!waCg!waPgO2Q!w/;g!vn$!v\1S<heQ<h!vc2g01LeS<if:!xA$7O4S<j!tVPj!tV>j!tV6ei2l2!+9,%l!s+$^i2m2Hs!s2$m!s+$9!xX2<if6f5f4f3O4S<kO3S<l!tqNkO2S<m!{/95f4!{/1S<n!#sq2!yY+6f5O4S<o!$G[9!s?%!$&|$!v,7k!{f-<o!{Z-4f3f!+l81S<p!{Z/<lQ17f1O1!ujE<mQ6[Q<nQ<o!su+2Q!su&i2n3Hl!#UO$ni2o3Hwf!s3$oi2p2hi!s2$pi2q2lo!s2$qi2r2s!'`a$ri2s1!+X2$so").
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
  ltac2:(KReplay.run1z (kr_t_BackingAlgebra ()) [] "#%58p%1p%2p%3p%4p%5p%6p'2g0000S10g000Sg0011S11Q!s%1g001VS12O1!s$,S13O1S14O1S15Q15g009[S16g002;S17g01M_S18g006US19Q14f1O2g01N?O2g0067S1:O3S1;Q1;g007?S1<Q1:Q!sR%2O2!sM$4MS1=g00>IS1>!sB&4O2!s0&3!sL&@=S1?g00@ZS1@!u'$!t{$S1AQ1@Q!ty%BO2S1C!s{%iQ14f5O2S1Dg005\S1EQ1=!tL,!sA$FO2Q1<Q1Fg007[Q14O1O2O2S1GQ1DQ1Gg01O7S1H!sZ&7O2S1IQ!tN&!s%23!vZ/O1S1Jg00L_S1KQ!tI26O2S1LO2S1M!tL$LQ1?Q1Ag00MFS1N!tU$S1OO2S1PO2S1QO2!si$!sT+C!ts%Rg00MdS1S!sA$QQ!su1Q17f0i201xpB0120Q1BO1S1TO2S1U!vB$NMS1V!s\$Mg009AS1Wp-0Q1MO2Q16!s1%Q1MO3eO3g00O3S1XQ17!s%$<!t,$!t$'<!s=%g00OXQ1<f1f0O2O1i211y!sJ$1!sP%S1Y!tn$LQ1W!sY$LO2Q1PQ1Ug00P6!t''!s%/?!t70!s19?!sS'W!tS%P\!t^+Q?Q1?!t^&4O2i221m!s]$2i231n!s1$3!vL$A!tb'AO2Q1OQ1Tg00Qcg00RHS1Z!ta-N!s%$!tY9Z!sl'Nf0O1O2!s>'4Q1B!sA'BO2O<OBS1[O<O6f0O4Q1RQ!y>58O2S1\O2S1]!w%$\Q!x~%^!x~&!s<+!x~&_Q1S!s<$^!sB-UO2Q1V!s7$]Q!xO&]!xO,]Q1]!xO$Q!xJ>Y!sp$\!u6'\!w{'Q!u8&2O4Q1_g01OXS1`!u4&9O2S1aQ1JO2!uL'aO2S1b!s4'JO2S1c!s4'8!s]&;O2S1d!sD$O2pB1000!s+%g00Sb!wm$!~E$eQ!#3R%AO2S1f!sm'B!~0&:!v4$!s`%S1g!s/'h!sN'!s\$ig00TJS1jg00Tf!t&%f1O3pB0000i242Ha!u}$4S1kQ1iQ1j!sf'CO2S1l!tn+!sI$mQ1`Q!u2&!sN'dO2S1nQ!u^5=O2S1o!u|&pO2S1q!ud/Q!#3{'<O2S1r!sO$g01PIQ1!|6%JQ!#6[$sO1S1t!s<'oQ1>g01PbS1uQ1Jg01Q?S1vQ!t9+wO2Q1pO2O3!vu'1Q\S1x!sH%Q1Wg00UJS1yg01RC!vl,JO2eS1zO3!z9$q!s=$p!wm&g01RiS1{g01SES1|!u0&>O2S1}!tF&~eQ1~!uL,@O2S20!vI&!u4+!sA$AO2S21Q1>Q!u9$Q1vQ21!sl%22O2Q18!s6,3!u?,Q1x!s>%Q!tt+!w8$23!u;%23!t|&Q1{Q!tr+BO2S24!st&5eQ25f0!xU$if9f0f1O2i251!xt%5!xq$l!x]$5S26f:!{x$yg00V0!yl'O2Q1feS27O1Q1gg00=iS28g00VQS29O1g00;IS2:Q!s3&]IS2;Q17!s3%gS2<!s3&1TXg00^iS2=!sE'_TS2>g00`3S2?Q2?g00`SS2@g00b;S2AQ!sQ&Q2>Q!sG$Q!sB%_S2B!#5e$hLS2C!yU%O2S2Dg00f<S2EQ!s<&:O2S2FO4g00e\S2GO7O6g00j9!t%,!x$$Hg00j[f0f2!yH%8aS2Ig00I@S2!xA$6Q!s6$kMf0f2O2Q2JO3dg00l9!t6%f1O3O4S2Ki264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q1sg00nO!xb%f0i297__arith!sG$9S2Li2:6__sat2!s9$:i2;!s6%1!s6$;i2<2z!sU%<Q1teS2Mi2=2H4!s9$=i2>2H3!s2$>i2?2H!sm%?i2@2H!si%@i2A2H0!s2$Ai2B1H!s1$Bi2C!t8%!sA%C!t>%!tT'D!sB%!t%%Di2E3Ra!sO%Ei2F3Rn!s3%FO3!{v'I!{l01I!{$+8!s3,O3S2N!|g$I!sN$!#9=-IO2S2O!}b$I!#93$2P!#93$!s<,!#93$2QQ1SQ2OQ2P!sB-!#93%2O!s:$Wp-0Q2O!#93'!s=$!#93FI!s%$!#93$I!#9321O4Q2Q!u-'b!sZ$a!t{&R!t{%!s<,!t{&SQ1SQ1bQ2R!sB-!#;0&b!s%$!#;0$b!t{+!s=$!t{Ga!s%$!t{%a!t{33O4Q2SQ!#;''!|>$T!#8@-2TO2!#8=0!#7b$!#:k21U<S2U!#8}+!#8r-w!sS1Q1eQ1hQ1kQ!#9Y%o!t?/1o!t?3!th$?O2S2V!tI6Q1HQ!s?&!#6x+20!#6n0!#7@$S2W!z'%!s6+X!#6n10!#6n5XO!#6n$X!#6n0!#7Z'YeQ2Y!tT$1!tT34!tT14!{V-!#7K'Z!tQ24!tQ6Z!tQ&Z!tQ1!v8%CO2S2[!st&\eQ2\Q2M!~Y%!~S%!~M%!~G%!~A%!~<%!~25!~$'G!~8%!#3G$G!~1%!~&+2Ng00mUS2]!yj$8Q!#AL'7!un'T!un1!yg%O2f0O2O3i2H1z!zb$Hf1Q1:f7O6S2^!#3&&a!#3&0a!ui+:!~z%_Q2^Q2_!sC$!z'%S2`!tD$`!#8b$n1S2a!sq$!sn&f1!se&S2b!ts,1uQ1vg00=LS2cQ1>f!#=T&@!#NI$2!s5&J!u-$3!u#%!|W'v!{m'S2dO2!sx%f0Q2dO3S2eeQ2e!sP-!#>q%2f!sP+2Q2fO3S2geS2hQ2g!#5<0}O2S2i!}v$}!#3?%jO!#5<$!s<+!#3?%kQ1SQ2iQ2j!sB-!#5<&i!s:$!#5<$iO!#5<'iQ2i!#3?F}!s%$!u<%}O!#3?18O4Q2k!u-020O2S2l!zg$0!u-&m!u-&!s<+!u-&n!u-$lQ2m!sB-!u-'l!s:$!u-%l!u-,lQ2l!u-F20!ss$!u-$!ta%o!u11:O4S2pQ2nQ1`!}j,!u9%1O2S2q!#4,/!|i&!#3{12U!}x'!sa'4O2S2r!sa-v!}V&DO2S2s!sk7!#5^1!sK&S2t!sz'sO2S2u!#5d5FO2S2v!sz6S2wQ2U!sL&EO2S2x!s{&y!s{'xO2S2z!tw6GO2S2{!sU&|!s~3}Q1HQ!tB&!#59,{!}e,2|O!#51$!sj'~!#511{!#515~O2S3!x&$2~!uF&!#54/HO2S3!#6i%32eQ32!#HC+!s:$3!t`2!sA%KO2S3!#6}03!#6p%35!tu%!s6+6!tu13!#7$536O2Q1<Q36!tr7LO2S3!#EZ%38eQ38!#HC':!#HC$!#H>$S39Q26f;Q27O1S3:Q1g!vb$8Q29O1Q!#Gk+\kS3;Q17f1O2S3<Q!#Gk%Q!#G98Q!#G4'oS3=!s1$1UmS3>!s<%cJS3!#VP$2O2S3@Q2DO3!#GG&@g00cmS3AQ!s%A!#_10!#[_/3BO2O3Q2Eg00e9S3!t#$!tV$!s+'>!u\$DQ3@O3Q2FO3S3D!tT1!#6q%O3O4Q2GO7Q2HQ2KpB2126!s+$7!s+$8i2I4__x!#Yu$IQ!#7s+>Q1u!#7h%S3EQ3BO2Q2c!s>$!#8T&0O!#8T%3F!yI&!tE,pB112If0fEO!#G8$9!#;Q$!#;],<!t90A!si%!t67A!t6&!t34e!sn$!#='Y!s+$Gi2J!#=1$5!s6$J!s+$!#=1%i2K6heq_qa!s6$Ki2L!s6%n!s6$L!u601!u642b!u#4Q!#=y%!sX$2!sX,S3G!wA-uQ1v!#<''!wF$H!v',3!w;+I!#<2'!#=4&f2!}M$B!|a+!sy'3EQ!sU-!#9y%wO!#<+&1Q1wO3S3JeS3KQ3J!#<Y+!#D6%S3L!sS+3Q3LO3S3MeS3NQ3M!#:Q0VO2S3OQ1<!sa$PO2S3!#Jo%!s<,!#:Q$3QQ1SQ3OQ3P!sB-!#:Q%3O!s:$Wp-0Q3!#Jo+!s=$!#:QFV!ss$!#:Q$VO!#<Y19O4S3RQ3!#Jr&2q!tL$1!t~&S!t~%!s<,!t~&TQ1SQ2qQ3S!sB-!#<Q&q!s:$!#<Q$q!t~+!s=$!t~G1!ss$!t~%1!t~3;O4S3UQ3TQ1`!#Fe'3VQ!#;c/8Q!#;Y7S3WQ2U!#<b&S3X!wo'[O2S3Y!#:S/!#:x%!sg3Z!#<E3!#;H%3[Q!#;=$30!sX1\!tA$!#:x$S3]!tA'vO2S3^!tA0!#:#'_!tD3`Q1H!#;?'3a!#:,+3!#[@,3_O!#9p$!sm'b!#9p+S3cQ1x!sA%Q1zO3S3d!#9v,bO2S3eQ1<Q3!}^%O2S3f!#9|/IO2S3g!t$&heS3iQ3hQ1H!#;/+j!te-7!#;b07!};+8!s3'S3k!tm/l!tm$7!tm,m!tm-kO!#;e$k!tj+n!tj0MO2S3!#`A%3peS3qQ3p!#;k$39Q26Q!#;S:Q!#;DI!#9[%!#9g%@Q!#Kp$DO3Q2EQ3D!#9MA!#9E3u!#J/%!#7m'3F!#8s,F!#8sD!sg$B!#8V-!#5h&BO!#L:&!#8^e!s+$!#8T/!s+$!uY%L!xH$G!tN$g01VPf2!zD$BQ!#65$!#5f$!#3a$!}g%3VQ3WQ3XQ!|T23[Q3\Q3]Q3`Q3aQ3cQ3dQ3fQ!yy%3jQ3lQ3mQ3nQ!xG:2L!u+-!vI+t!ux~!ux%O4O6!#=62!#P[&S3!#O%$!#;8+f0O!y,%BQ1of3O6!#;%-!sm'o!s[2!s5&!s'$oO3!#:|%3r!yd1v!yg&}O2S3s!sZ-3s!#;^1!#QZ3Q1>Q3If0O2S3t!s`/t!s`+!x>S2U!#>3&v!uD2S3u!s8&!~7%uO2!#6s0!s]$!#4o%!s]/!#KS6Q1`!t0+!#6H$3e!sF02U!#62&!#6s&{O2S3w!#6s0!#5&&x!#[?43!#Yi23g!#6m,xO!#4~$!sg'y!#I_1g!#I_5yO2S3zQ1<Q3y!uI&!#4x%!#K0%S3{eQ3{Q1H!v''7!v'2!ta2!sL&!yN3S3|!#7%0|!t=+8!s3'S3}!u%2|!u%6}O!#6{$}!t~1!zn&9Q14fNO2S3~!tP34!#GW%41eQ41!#Mn+OO2S4!u=3!sA%PO2S43!u/04!#nG+8!s3'S44!u/1!s>$!u/244!u/%44!u/1!t8%QO2S45!st&6eQ46!#Mk'>!#Mk/47Q26f?!#Mk$48!#9>%!#Mn8M!y:$;Q17f2O2f1Q!#nj%O4S49!#9_W!#Mq%1!vr+:O3S4;Q2DO3S4<Q2E!sR'D!#L}24:!#L}%!#LeC!#:>$i2M4__x!un%M!u[&!#:O/f!tP$=!vS&>!z6$FQ2b!#LQ+!s+$Mf0fIfJO!#lw$9i2N!#Js$!tB%N!#6Q,!#:n0FfEO!#:m,!#6O&FO!#L_&!s8'E!s8&O2O3ei2O2H!u?%Oi2P2H!t5%Pi2Q2H!#L6$Q!s+$!#8VF!#8J:Ni2R!u;%!t8%Ri2S!s6%8!s6$S!s+$!#;j7!uW-2f!}u,>Q3r!vY&!#Lv&!sJ$3f2O2S4?!w'&@!wK,3H!#a_,!#7s$4?!sE-E!sh&4!#M+$J!w\%!sT%!#a<$!#Gx$WO!#L'&4Q2WO3S4AeS4BQ4AQ!#]N%!#I~$rQ1<Q24!#I~$4CO2!s<1!#I~$4DQ1SQ2rQ4C!sB-!#I~&r!s:$!#I~$rO!#I~'rQ2r!#I~F4!ss$!u+%!~'$!#I~-<O4S4EQ4DQ1`!#IH'4FQ!#I=/8!#I=94GQ2U!#^P'4HQ!#^E/vQ!#^;84I!#;,9{!#5Q3J!t$&K!#4;&!sF$!#;04g!s`2!tE8L!uY$!#It%4MQ!#:`$3z!sL1NQ2U!#Ir'4O!#7e&!t]$P!#;90!#6D&Q!t83RQ1H!#:o'4S!#;?,!#7;,4QO!#9<$!sm'T!#I?,4UQ1x!sA%!#I?$4V!#79,TO2S4WQ1<Q4!#k|&S4X!#;H&!#Jg%4YeS4ZQ4Y!t[$!#:I%4[!t[,4!#q50!#9^%!tc%!#9k'\!tc/]Q1x!sA%!tc&^!tc-\O!#8v$\!t`+_!#;&/42!wk7S4`eS4aQ4`Q1H!#:7+b!tu-5!tu15!tu/!#9q&c!tu/d!tu$5!tu,e!tu-c!tu&c!tu+!#N_0RO2S4!x%'heS4iQ4h!#:s$47Q26Q!#:[=Q!#:=J!#9i$4<!#9HG!#9@54>Q4>!#8|3JfK!#8|&!#6m$!#6y,!#8r0G!#8]$!uZ$jQ4j!#LU&O!s+$P!s+$!#8=e!s+$R!s+$!#8%=vQ4@!tZ$g01W3Q4?Q1J!#6j%!#6N-!#4T$4FQ4GQ4HQ!#3L14KQ4LQ4MQ4NQ4OQ4RQ4SQ4UQ4VQ4XQ!{n%4[Q4]Q4^Q4_Q!z1%4bQ4dQ4eQ4fQ!xW:!#M'%!vj2t!vN~!vNAO3O6Q1>Q3IQ3r!#L|7}f4!#M'11>Q1}Q1oO2S4!#US$!s'%4k!#Ly'2V!yt&2:g00:5Q15Q15O2S4lO1S4mQ2IQ4mg008DS4nf0!t$,20!#`0$4o!t$,S4pO2g00;iS4qQ4lg003mS4rQ!$Hb&<IS4sQ14f0O2Q!s0$Q2cQ4pf0O2O2O4Q28Q!tH%tO3Q4tn010!s#$20100Q!s{$Q!sv'f@f?O4Q4tO3S4u!#=s11>!uR$}O2S4v!uZ&!uE'Q4nQ20!tR%!sx0!ta'0O2S4w!to+f0!s9$!to$!tg:!tM02IQ2JQ2I!tB/f!u43Q!t/-Q4o!tC&xO2S4y!t6@i2T1b!t;$Tg01WTS4z!uJ$m!uC:!wk${!t:-v!s:$O2S4|O4S4}!u}4f?f>O4S4~O2Q4t!s%$z!sF$mQ4m!#6l%5!uF&O1S51Q51Q4}Q4~Q1WQ4lQ5!#Ol&51O2Q4z!t\$!th/{O3!t<-O3Q4|f>!sO&!sR$!t4'2!sM+O2S53Q53Q4{f?Q1WQ15Q5!#<o%Q53O2Q1ZQ10f0O1Q10f1O1Q1E!{u$0f2O1f1f0!$4Z+9!#DX$!s/%1O2O3S54!sr&!sI+!#EG%9f!$%R%!ss&3O1!sA$!#9n&55Q54!sB&4O1!t$$!sB&g01X!sS$f0O3f0n20!x='12!s-%0i2U2b!#JT$Ui2V2b!#pM$V!s+$3S56!uM555pB112U!s+$V!s+$3S57f0Q14Q4wf@!~:'0!#90'f0Q21!za,o!#;;$Q4w!}e$KJS58Q20!#WK%!#Db%!v>$!sc$5Q2!v@$9eS5:Q59!#Wg%!#Fh$3YQ1<Q2[!#Fh$5;O2!s<1!#Fh$5<Q1SQ3YQ5;!sB-!#kh&Y!s:$!#kh$YO!#kh'YQ3Y!#FhF[!ss$!u+%[O!#Fh1=O4S5=Q5<Q2tQ2wQ2yQ2}!#E`2!#Xp%S5>!#D#&vO!#EH73!#@[6!#D615?Q1`!#Dz'5@Q!#Do$4W!sL1A!tG$!#?Y%5B!tG'g!tG/35!t&3CQ2U!tX$4Q33O2S5D!sg&!#@x&5D!u02!#X-$37O2S5!#v[$S5G!s}3HQ1H!sP$7Q34O2S5!$=H$S5J!#Bp+5F!#Bp+5GO2Q18Q!sx+K!#Bh,5LQ1x!sA%!#Bh$5M!#Bh+5KO2Q1<Q5K!vZ&S5N!#Bh&>Q3~Q3o!#9D&5OeS5PQ5OQ1HQ!#Xp%S5Q!#DR,2!#DR0!wU'Q18!s3'S5R!th/SQ1x!sA%!th&T!th-R!th&R!th+U!th&!#Ew&5VeS5WQ5V!#\P+4!#KK2S5!$9C$S5Y!#\V2!#EA$SO!#G92S5Z!u?05!$8Z+8!s3'S5[!u?/\!w%$Z!u?,]!u?-[!u?&!$/D&S5^!#\f5TO2S5_!tY2!t:&`eS5aQ5`!#\f+UO2S5!#oE$S5c!#\i2VO2S5d!u;1d!u;/!$7t%5e!u;/f!u;$d!u;,g!u;-e!u;&e!u;+h!#I$/WO2S5i!s}&jeS5kQ5j!#\u'B!#\u/5lQ26fC!#\u$5m!#o5Cg00^ES5n!$Kk9aWS5o!#I^8!#Iu>2Fg00iRS5pQ3@!#Iz'!#]f?@g00dRS5qg00gi!sk$!$&t$AO2Q14O3S5r!sp&O7S5sg00gGS5tQ2?O1Q5sO8!#peE!w9&!$&c$<f!$7p&!s?,!y-$<f!#z^$S5u!#3D,12If0!wX&\O2S5vfH!#KT/S!#F\,<!xM,!sX%XO2S5w!xW&w!tF&ei2W3H1!$K#$Wi2X2H!sq%Xi2Y2H!#[z$Y!s+$!#HWX!#HQAi2Z!#]4$!tD%Zi2[7!$NQ$!ta%[!s+$!#Hr62O6O!$B6$BO8Q56Q!#=+'yf?!#\d&x!#=+/!#]'+!#<k$!#<O-!#:U@5>Q5?Q5@Q5AQ5BQ5CQ5EQ5HQ5JQ5LQ5MQ5NQ!#6<$5QQ5SQ5TQ5UQ!#4l$5YQ5\Q5]Q5^Q!~F%5cQ5fQ5gQ5hQ!|X-!|G$Q!|@+!#RZ]!$3A$4;Q3@O3S5xQ2EQ4:!#RhZ2cQ4=f0O!#Bg&!#Rn,!yq&[O2S5yQ5v!zL?!#7B,5wQ5iO2Q5wO2S5zQ5i!#R|&W!s+$X!s+$!z5~!s+$Z!s+$!yx<!#C>&yO2Q58Q4x!yL~!yLip-0!yOE!#6g8Q!#6b8g00fc!s?7f4O6!#YvA:Q5qQ!#60,Q!#6$'n!#7uVQ5q!{&,S5{!su,!#8lWQ5pQ5x!#8gG5x!u@2O8!#89B!|T%i2\4__p!#K+$\!wd,1Ef2Q5u!#71$1:f!#8N-!|0%f2f3O2f2O2S5|!#7Y%|!#7Y%!#D{-!}D/!s+$\f0!#=j&!zv$yQ5vfIfXO!#mv$!#8u?5z!t8&z!#8k&!sH$!}I~!}IS!#8C0O8Q1WQ4mQ4tO2O8Q4nQ2VQ4vO2S5}g01XUQ16Q2IQ5}Q2JO3Q!$M5$4o!vb'!s7$!sX%!sP&4n!sH'!sX$!sM%g00Jj!sO+!#^td!#Js%3Q3gO2S5!#z+&!wJ%~O!#Jp0!#J;&60O!#~33!#KV%!#JT,!$aN,60!#D<%!sg'1!#z#0!s>$!#z#16!#?c$Q61!#D}'{Q1|!#K@'62eQ62Q1H!#}\+!#k='~!#Eg/3!$KJ+8!#Jm'6!$k\1!s>$!tQ3!$k\%6!$k\1!#K%&64eQ64!#J1,!#hm$!$#[;5X!#GO0!$\k+8!s3'S65!v92X!tf65!tf&5!v92!#JP%66eQ66!w\$_!tQ3b!tQ1b!tQ/!#I\%67!tQ2b!tQ67!tQ&7!tQ2!#If%68eQ68!#?2U!#8a:!#6b+!#G_AQ5qQ4;!#5v&8!#?HN<!#Fr0>f1!%+-$!#564!#?T'ZO2Q5yfWO!$jO$!#5&7<Q5iQ1>Q5iQ5d!#4z~!#4z\4O6!#f`%4!$3C&!x4$9f0!s@+!#w\%V!{J9!sU$:f1!#hY$!#eH-6:Q69!#eI:6:!#g7-69!s7$!#eG>!sk%~!sE$O3ei2]2E!#Co$]i2^2E!$=[$^i2_2!$M:%_i2`2!$MV%`i2a2D!s>%ai2b2D!s>%b!s8%!s2%i2c2R!sJ%ci2d2R!s>%d!uO%g01Y0f5f4!#dm45f4!u/&!th$e3Hwf!yx$ei2f4Hpos!s4$fi2g2H!%']$g!s+$4!s+$!#J/$5o").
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

