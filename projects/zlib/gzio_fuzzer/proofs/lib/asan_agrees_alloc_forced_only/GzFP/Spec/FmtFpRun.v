(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/jsoncons/fuzz_json_cursor/proofs/lib/CJ/Spec/FmtFpRun.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 2 of its 412 lines of code are new or changed and 8 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFP/Spec/FmtFpRun.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_FmtFpRun () := KReplay.lz_vm "##fMK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z2le!s],7Numbers7BinNums1Z02!sD=8positive!sKI3!tR<3pow!sC<=pow_le_mono_r!uY82eq01I!u<?0C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzFP4Spec6Prelim4znthI!tb;0!t|29Datatypes4list01I4!uk&9micromega:ZM!s1';!v$%!t|$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr01!{d@!t:E3Op205K!uIA1!v0<8B!tz&C!xy@CZ!sT$Checker_sou!ve?bool!z;?!sF$1!t@A=!t@0C!yU<4find!#3d=t!zV@2!z8F8!sJF5!wnI3!x~E!t`G3!vy<6option02I!#71;0!#6&F1C!sf78eq_ind_r!#6H<div!#5Ar8FmtFpRun2NB!tG<Bdiv_le_lower_bou!y'>>pow_pos_nonneg!vI84True00!sj<:pow!sf&!xBE5!vN=mul!sC<6shift!w3=?!sF%_div_pow2I!y+C!#7j=prod!#:Dt7NumBase5wloop!u|=ltb!tIs5!yL$Dfmt_fp_dn_inn!y0$dy!t9y8BIG_FUELK!w'A1!#=E9x!#60=!x/'1C;!|jz7DnInner3DNK!xt{;!xt$_tota!{[=3sub!#3H|W9!#Bgy7zleng!#Bj:or!#3Q=3ad!#4Z<6ltb_lt!sF<4ones!#E3{upd!t&z3u32!uK=la!#7e=6modulo!#I#<mod_pos!#8T%!yb{=dn_word!t5&!xf76!#;v$!#9;<!#7g%0_!{v=7add!sG$!u>{7W9_zupd!#A^?!#@GE3!#A9H1!ygz<!}7&!uB&!#6a91!#B<E6!tpz=zn!tm&_neq!#NYA!#D56!#NY:2!w@D5Psatz06!sOK2!tl<3nat!sEC1!t5K4!yl>3Pol!#M3A3!vBN!xgG7!#7c75Fals!#D9>7!#B^$s!sG<!#Er&upp!#Er&!v@K5!sOK7!sOK3!w:C2!sGC3!viF!#[6<6eq_dec!w126Specif7sum!#PK$!#6N73not!#3E{!}S+eq!#9Q<div_small_iff!sM<9mod!sM%!#7}Br!#6VD4!#Bmz6u32_id!tPE7!}<>N0!#=]<9land_one!|%=!#LQ$!#:{}sh!tOBof_nat!#WRA2!#B~@ge!#Jqx?!#L+1!t4s:!t4$PropsB!#M?2eq".
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp NumBase FmtFpProps SoftFloatProps FmtFpDig.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Opaque zrepeat.
Local Opaque f128_mul f128_add f128_sub f128_div f128_of_d f128_to_d f128_le f128_ge f128_of_u32 f128_of_i32.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac dlia := Z.div_mod_to_equations; lia.
Local Ltac dnia := Z.div_mod_to_equations; nia.

Definition NB : Z := 1000000000.

Definition W9 (b : list Z) : Prop := forall i, 0 <= znth b i < NB.
Definition zeros_below (b : list Z) (a : Z) : Prop := forall k, k < a -> znth b k = 0.
Definition zeros_from (b : list Z) (z : Z) : Prop := forall k, z <= k -> znth b k = 0.

Lemma W9_W32 : forall b, W9 b -> W32L b.
Proof. intros b H i. pose proof (H i). unfold NB in *. lia. Qed.
Lemma W9_zupd : forall b i v, W9 b -> 0 <= v < NB -> W9 (zupd b i v).
Proof.
  intros b i v H Hv j. destruct (Z.eq_dec i j) as [->|].
  - destruct (Z.lt_ge_cases j 0). { rewrite znth_neg by lia. unfold NB; lia. }
    destruct (Z.lt_ge_cases j (zlength b)). { rewrite znth_zupd_eq by lia. lia. }
    rewrite znth_ge by (rewrite zlength_zupd; lia). unfold NB; lia.
  - rewrite znth_zupd_neq by lia. apply H.
Qed.
Lemma W9_zrepeat : forall n, W9 (zrepeat 0 n).
Proof. intros n i. rewrite znth_zrepeat. unfold NB. destruct (_ && _); lia. Qed.

Lemma strip_spec : forall big a z, z - a <= 129 -> a < z -> znth big a <> 0 ->
  exists z', fmt_fp_strip BIG_FUEL big a z = Some z' /\ a < z' <= z /\
    (forall i, z' <= i < z -> znth big i = 0) /\ znth big (z' - 1) <> 0.
Proof.
  intros big a z Hz Haz NZ. rewrite fmt_fp_strip_eq.
  destruct (wloop_total (fun z0 => (a <? z0) && (znth big (z0 - 1) =? 0)) fmt_fp_strip_body
             (fun z' => a < z' <= z /\ forall i, z' <= i < z -> znth big i = 0) (fun z' => Z.max 0 (z' - a)))
    with (fuel := BIG_FUEL) (s := z) as [z' (E & [Q1 Q2] & C)].
  - intros z1 [R1 R2] C1. apply andb_prop in C1. destruct C1 as [C1 C2]. apply Z.ltb_lt in C1. apply Z.eqb_eq in C2. unfold fmt_fp_strip_body.
    assert (z1 - 1 <> a) by (intros X; rewrite X in C2; exact (NZ C2)).
    split; [|lia]. split; [lia|]. intros i Hi. destruct (Z.eq_dec i (z1 - 1)) as [->|]; [exact C2|]. apply R2. lia.
  - split; [lia|]. intros; lia.
  - unfold BIG_FUEL. change (Z.of_nat 130) with 130. lia.
  - exists z'. split; [exact E|]. split; [exact Q1|]. split; [exact Q2|].
    apply Bool.andb_false_iff in C. destruct C as [C|C]. { apply Z.ltb_ge in C. lia. } apply Z.eqb_neq in C. exact C.
Qed.

Lemma up_inner_spec : forall sh a big z, 1 <= sh <= 29 -> a < z -> z - a <= 128 -> W9 big -> zlength big = 128 -> 0 <= a < 128 ->
  exists big' d' c', fmt_fp_up_inner sh BIG_FUEL a (big, z - 1, 0) = Some (big', d', c') /\
    W9 big' /\ 0 <= c' < NB /\ zlength big' = 128 /\ d' = a - 1 /\
    (forall i, (i < a \/ z <= i) -> znth big' i = znth big i) /\
    exists cin, 0 <= cin < NB /\ let x := znth big a * 2 ^ sh + cin in
      c' = x / NB /\ znth big' a = x mod NB.
Proof.
  intros sh a big z Hsh Haz Hza WB LB Ha. rewrite fmt_fp_up_inner_eq.
  assert (P2 : 2 <= 2 ^ sh <= 2^29). { split. { change 2 with (2^1) at 1. apply Z.pow_le_mono_r; lia. } apply Z.pow_le_mono_r; lia. }
  destruct (wloop_total (fun s : list Z * Z * Z => let '(_, d0, _) := s in a <=? d0) (fmt_fp_up_inner_body sh)
             (fun s => let '(b, d1, c1) := s in W9 b /\ 0 <= c1 < NB /\ zlength b = 128 /\ a - 1 <= d1 <= z - 1 /\
                 (forall i, (i <= d1 \/ z <= i) -> znth b i = znth big i) /\
                 (d1 < a -> exists cin, 0 <= cin < NB /\ let x := znth big a * 2 ^ sh + cin in
                      c1 = x / NB /\ znth b a = x mod NB))
             (fun s => let '(_, d1, _) := s in Z.max 0 (d1 - a + 1)))
    with (fuel := BIG_FUEL) (s := (big, z - 1, 0)) as [[[b' d'] c'] (E & (W' & C' & L' & D' & U' & X') & CND)].
  - intros [[b d1] c1] (W1 & C1 & L1 & D1 & U1 & _) CC. apply Z.leb_le in CC. unfold fmt_fp_up_inner_body.
    pose proof (W1 d1) as Wd. rewrite Z.shiftl_mul_pow2 by lia.
    set (x := znth b d1 * 2 ^ sh + c1).
    assert (XR : 0 <= x <= (NB - 1) * 2^29 + NB) by (subst x; unfold NB in *; nia).
    assert (XD : 0 <= x / NB < NB). { unfold NB in *. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
    change 1000000000 with NB.
    split; [| lia]. split. { apply W9_zupd; [exact W1|]. pose proof (Z.mod_pos_bound x NB ltac:(unfold NB; lia)). lia. }
    split; [rewrite u32_id by (unfold NB in *; lia); lia|]. split; [now rewrite zlength_zupd|]. split; [lia|].
    split. { intros i Hi. rewrite znth_zupd_neq by lia. apply U1. lia. }
    intros LT. assert (d1 = a) by lia. subst d1. exists c1. split; [lia|]. cbv zeta.
    rewrite u32_id by (unfold NB in *; lia). subst x. rewrite <- (U1 a ltac:(lia)).
    split; [reflexivity|]. apply znth_zupd_eq. rewrite L1. lia.
  - split; [exact WB|]. split; [unfold NB; lia|]. split; [exact LB|]. split; [lia|]. split; [intros; reflexivity| intros; lia].
  - unfold BIG_FUEL. change (Z.of_nat 130) with 130. lia.
  - rewrite E. apply Z.leb_gt in CND. eexists _, _, _. split; [reflexivity|]. split; [exact W'|]. split; [exact C'|]. split; [exact L'|].
    split; [lia|]. split. { intros i Hi. apply U'. lia. } apply X'. lia.
Qed.

Definition upm (e2 : Z) : Z := Z.max 0 ((e2 + 28) / 29).
Lemma upm_pos : forall e2, 0 < e2 -> 1 <= upm e2.
Proof. intros. unfold upm. assert (1 <= (e2 + 28) / 29) by (apply Z.div_le_lower_bound; lia). lia. Qed.
Lemma upm_step : forall e2, 0 < e2 -> upm (e2 - Z.min 29 e2) = upm e2 - 1.
Proof.
  intros e2 H. unfold upm. destruct (Z.le_gt_cases 29 e2).
  - rewrite Z.min_l by lia. replace (e2 - 29 + 28) with ((e2 + 28) + (-1) * 29) by lia. rewrite Z.div_add by lia.
    assert (1 <= (e2 + 28) / 29) by (apply Z.div_le_lower_bound; lia). lia.
  - rewrite Z.min_r by lia. replace (e2 - e2 + 28) with 28 by lia. change (28 / 29) with 0.
    assert ((e2 + 28) / 29 = 1). { symmetry. apply Z.div_unique with (r := e2 - 1); lia. } lia.
Qed.

Definition UPI (z0 : Z) (s : list Z * Z * Z * Z) : Prop :=
  let '(big, a, z, e2) := s in
  W9 big /\ zlength big = 128 /\ 0 <= a < z /\ z <= z0 /\ a <= 122 /\ 122 - a + upm e2 <= 36 /\ 0 <= e2 <= 1024 /\
  znth big a <> 0 /\ zeros_below big a /\ zeros_from big z.

Lemma up_body_spec : forall z0 big a z e2, z0 <= 126 -> UPI z0 (big, a, z, e2) -> 0 < e2 ->
  exists s', fmt_fp_up_body (big, a, z, e2) = Some s' /\ UPI z0 s' /\
    (let '(_, _, _, e2') := s' in e2' = e2 - Z.min 29 e2).
Proof.
  intros z0 big a z e2 HZ0 (WB & LB & AZ & ZZ & AR & RA & E2 & NZ & ZB & ZF) C1.
  pose proof (upm_pos e2 C1) as UP1. pose proof (upm_step e2 C1) as UPS.
  unfold fmt_fp_up_body.
  destruct (up_inner_spec (Z.min 29 e2) a big z ltac:(lia) ltac:(lia) ltac:(lia) WB LB ltac:(lia)) as [b1 [d1 [c1 (E1 & W1 & C1r & L1 & D1 & U1 & [cin (Hcin & X1 & X2)])]]].
  rewrite E1.
  assert (P2 : 2 <= 2 ^ Z.min 29 e2). { change 2 with (2^1) at 1. apply Z.pow_le_mono_r; lia. }
  pose proof (WB a) as Wa.
  set (ab := if negb (c1 =? 0) then (a - 1, zupd b1 (a - 1) c1) else (a, b1)).
  assert (AB : exists a2 b2, ab = (a2, b2) /\ W9 b2 /\ zlength b2 = 128 /\ a - 1 <= a2 <= a /\ 0 <= a2 /\ znth b2 a2 <> 0 /\
               zeros_below b2 a2 /\ zeros_from b2 z).
  { subst ab. destruct (Z.eqb_spec c1 0) as [C0|C0]; cbn [negb].
    - eexists _, _. split; [reflexivity|]. split; [exact W1|]. split; [exact L1|]. split; [lia|]. split; [lia|].
      split. { rewrite X2. rewrite C0 in X1. symmetry in X1.
        assert (znth big a * 2 ^ Z.min 29 e2 + cin < NB). { apply Z.div_small_iff in X1; unfold NB in *; lia. }
        rewrite Z.mod_small by lia. nia. }
      split. { intros k Hk. rewrite U1 by lia. apply ZB. lia. }
      intros k Hk. rewrite U1 by lia. apply ZF. lia.
    - assert (1 <= a). { destruct (Z.eq_dec a 0) as [A0|]; [|lia]. exfalso.
        lia. }
      eexists _, _. split; [reflexivity|]. split; [apply W9_zupd; [exact W1| lia]|]. split; [now rewrite zlength_zupd|]. split; [lia|]. split; [lia|].
      split. { rewrite znth_zupd_eq by (rewrite L1; lia). exact C0. }
      split. { intros k Hk. rewrite znth_zupd_neq by lia. rewrite U1 by lia. apply ZB. lia. }
      intros k Hk. rewrite znth_zupd_neq by lia. rewrite U1 by lia. apply ZF. lia. }
  destruct AB as [a2 [b2 (-> & W2 & L2 & A2 & A2p & N2 & ZB2 & ZF2)]].
  destruct (strip_spec b2 a2 z ltac:(lia) ltac:(lia) N2) as [z2 (Es & Z2 & Z2z & _)]. rewrite Es.
  eexists. split; [reflexivity|]. split.
  + unfold UPI. split; [exact W2|]. split; [exact L2|]. split; [lia|]. split; [lia|]. split; [lia|]. rewrite UPS. split; [lia|]. split; [lia|].
    split; [exact N2|]. split; [exact ZB2|].
    intros k Hk. destruct (Z.lt_ge_cases k z); [apply Z2z; lia| apply ZF2; lia].
  + reflexivity.
Qed.

Lemma up_spec : forall z0 s, z0 <= 126 -> UPI z0 s ->
  exists s', fmt_fp_up UP_FUEL s = Some s' /\ UPI z0 s' /\ (let '(_, _, _, e2) := s' in e2 = 0).
Proof.
  intros z0 s HZ0 HI. rewrite fmt_fp_up_eq.
  destruct (owloop_total (fun s : list Z * Z * Z * Z => let '(_, _, _, e2) := s in 0 <? e2) fmt_fp_up_body (UPI z0)
             (fun s => let '(_, _, _, e2) := s in upm e2)) with (fuel := UP_FUEL) (s := s) as [s' (E & HI' & C)].
  - intros [[[big a] z] e2] HI1 C1. apply Z.ltb_lt in C1.
    destruct (up_body_spec z0 big a z e2 HZ0 HI1 C1) as [s' (E & HI2 & He)].
    exists s'. split; [exact E|]. split; [exact HI2|]. destruct s' as [[[? ?] ?] e2']. rewrite He, upm_step by lia.
    destruct HI1 as (_ & _ & _ & _ & _ & RA & _). pose proof (upm_pos e2 C1). lia.
  - exact HI.
  - destruct s as [[[big a] z] e2]. destruct HI as (_ & _ & _ & _ & _ & RA & E2 & _). unfold upm in *. unfold UP_FUEL. change (Z.of_nat 40) with 40.
    assert ((e2 + 28) / 29 <= 37) by (apply Z.div_le_upper_bound; lia). lia.
  - exists s'. split; [exact E|]. split; [exact HI'|]. destruct s' as [[[? ?] ?] e2']. apply Z.ltb_ge in C.
    destruct HI' as (_ & _ & _ & _ & _ & _ & E2 & _). lia.
Qed.


Lemma dn_word_bound : forall sh w rm, 1 <= sh <= 9 -> 0 <= w < NB -> 0 <= rm < 2^sh ->
  0 <= Z.shiftr w sh + Z.shiftr NB sh * rm < NB.
Proof.
  intros sh w rm Hsh Hw Hrm. rewrite !Z.shiftr_div_pow2 by lia. unfold NB in *.
  assert (C : sh = 1 \/ sh = 2 \/ sh = 3 \/ sh = 4 \/ sh = 5 \/ sh = 6 \/ sh = 7 \/ sh = 8 \/ sh = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]; cbn -[Z.add Z.mul Z.div Z.le Z.lt] in *; dnia.
Qed.

Lemma sh_ones : forall sh, 0 <= sh -> Z.shiftl 1 sh - 1 = Z.ones sh.
Proof. intros. unfold Z.ones. rewrite Z.shiftl_1_l. lia. Qed.

Section DnInner.
  Variables (sh a z : Z) (big : list Z).
  Let v := znth big a.
  Hypothesis Hsh : 1 <= sh <= 9.
  Hypothesis Haz : 0 <= a < z.
  Hypothesis Hz : z <= 128.
  Hypothesis WB : W9 big.
  Hypothesis HL : zlength big = 128.
  Hypothesis Hv : v <> 0.

  Definition DNK (s : list Z * Z * Z) : Prop :=
    let '(b, d, c) := s in
    W9 b /\ zlength b = 128 /\ (exists rm, 0 <= rm < 2^sh /\ c = Z.shiftr NB sh * rm) /\ a <= d /\
    (forall i, (i < a \/ d <= i) -> znth b i = znth big i) /\
    (d = a -> c = 0) /\
    (a < d -> znth b a = Z.shiftr v sh /\
              (Z.shiftr v sh = 0 -> (d = a + 1 -> 1 <= c) /\ (a + 1 < d -> 1 <= znth b (a + 1)))).

  Lemma dn_inner_spec :
    exists b c, fmt_fp_dn_inner sh BIG_FUEL z (big, a, 0) = Some (b, z, c) /\ DNK (b, z, c).
  Proof.
    ltac2:(KReplay.run1z (kr_t_FmtFpRun ()) [] "#+gVp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000KS11g000gS12g001ES13g001jS14O1O1S15g002OS16Q15p,2shO2S17O2S18Q11Q17Q12Q13!s%=!sn&9!s,%:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1Ag002lS1BQ15!t'$4O1!tH$g003SS1Cg003mS1Dg004KS1Ep,3bigp,1aO2S1FO2g005gS1GQ1Dp,1vQ1FO3S1HeS1IQ1Hg006AS1Jg006aS1KO1g007MS1LQ!s3'mS1MQ1D!s3$8KS1N!s3+iS1Og009MS1P!s;':8S1Qg00:WS1RQ1Rg00;7S1Sg00;WS1TQ!ty$<BS1U!s1&eS1VO2S1Wg00=CS1XQ!sA$Q15O2S1YO4g00=jS1ZO7g00>JQ!t;&Q1SO2S1[g00>lf0f2Q!v+$?^S1\g00@>S1]O2Q1GQ!s6%^f0f2O2Q1]O3dg00AJ!t4$Vf1O3O4S1^i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00AiS1_Q1V!tz&`f0i237__arith!sL$3i245heq_v!s5$4S1aQ!w?$p-0!tM$J!w-$Q!w6,BES1bQ1Df1O2S1cQ!w6,BcS1d!ut,QQ!w#$Q!vz$CGS1e!sB7Q1O!s=9T!tM$!w0%!yn%O2S1fg00CkS1gg00DRS1h!sF$4O2S1iO4Q1ZO7S1jg00E5S1k!t$7f3O6S1lO7S1mg00EYS1nQ1RO1Q1jO8Q1[Q1^!w$%!vt%!vk%i254__x1pB0125i264__p!s4%6!vI%g00F;S1o!|w$!u#%f0O2S1p!vH%q!s?/!s8$rpB1000pB1125!s+$6f0Q1!|N%Q!~B$FVS1sQ!}F'tO2S1u!sE$p,3HshO3S1!x#%3!x,%O5Q!}A$!si&tQ!x=AQ!x-,Q!x%9Q!w|;l!x#BiQ1g!x,'tO2!wb+wO7Q!w7+w!w7=!w/%!w#/Q1of1Q11f0!sx%2Q11f1!s2$!vg:!#4?/O2!vW0!vT1O4Q1oQ18Q1AO2g00G;S1x!xC%GYS1yg00H6S1zQ17O2!tZ$pi271z!tn$7S1{g00IRQ!sG$!tD'Q!#4o&J>S1|!#78-}Q1`!tm$V!s9&Q!}\&7O2S1~!uD+000S2!u?%!}y&21g00JfS!~<$KBS23!s~'f1O3pB0000i282Ha!th$8S24Q21Q22!sk'7!vK08S25!y0t!y,@Y!y,$!}a'Q!}>$26!y$,!sc@WQ1X!sc,S27!yUIS28!yX+!u~$5f0O2!}:$29!wA%!s3%:!y^5S2;f0Q1AQ17f4!yL'i296__sat!s6%9i2:!s6%4!s6$:!yl%Q1~e!xr%Q1}Q20Q24Q!w5v!}?O@O2S2<!v^&!}?/!sh>g00KfS2=!ss'fO3!sx-!#?5@s!s+-!s/%s!s>1!sA2!s>/!#?q$2>O1S2?O1!s$WS2!ug$A!ug'!#3sY@!#3s%g00LIS2Bf!#3_'O2Q2@!#4,:8!yJ0!y@%!y611Q2B!#37,O2Q1zO2eO5g00LfS2CQ1z!#3;&2Dg00MFS2E!s;'!yrom!}8M!}u-S2F!vrQ!#;J$!||&G!vU5Q!#:l/!vL&S2H!vO%S2IO3O6!#8#,Q2DO2Q1xg00Mog00NQS2JQ2J!uq$!u9$DO2S2K!s-&LO1S2Mg00O1S2NQ2L!s%$JQ!sG$Q1\f0!sb1Q1\f1g00POS2Of0p,1zO2S2Pi2;1yi2<2y1i2=1dn200112;00012012<12=i2>1si2?2y0!sE&>!sE';12?!v6$>g00PlS2Q!xS%1g00RWS2Rg00T6S2S!tg&2S!tb-!#Gf,4Q1VO4S2TO5S2UQ!uP$TVS2V!sU,!s-&2V!uD$!#5W$GQ2Mf2g00U0S2W!uy$!t88f1!ug$4f0O4S2XO2S2YO3g00URS2ZQ2XO1S2[O2i2@1c!uF$@O2i2A1b!s3$AO2i2B1o!s3$Bg00W7!w8JQ2Pi2C1pi2D1l!v[&C!v['D12=S2\i2E2z!vx4C12ES2]!v{%S2^Q!vy+Q2LQ1oQ2Zf0O1!tP+p-0!tP3p-0!~W&!x]%!tN9_!tH7O2S2`!tJ%!u]1D!u]5D!yo$X[S2ap,1zf0O2S2b!t;9c!t;7!t662`!#Jk$!w#01Q2\!sf7Q1]O3!x~$oQ2Z!vG'f2O2S2d!vA1Q2dQ!uh;!#<A&V!ue/!sW$!u+8S2e!#@|$2e!v>02!sV:O2O2!#6^,00!wv$K!vl4!u<'!{/&f1!zs%fO1Q2_O2S2g!v9,!z+12Q2P!w=7!v>9!t0,3f2O4O2S2h!vK3h!vKSh!vK<i!vK&i!yU53Q!yE9!vP5pB1127f0!vP@!~Y22f1!~W'jO!{u$!~k%!y5$k!sbA!v8$f1O4S2lO1S2mQ11f2!#6;&n!wO'Of3!s:%!w0B!t+25f4O4f3O4S2oO2S2p!wE3p!wESp!wE<q!wE&qQ!}\&4!v|%!v~'f0!u#$oO1Q1og00Y8S2rf6!s5$!u]$Dg00ZTS2sQ1Df6O2Q12Q1=O1S2t!ui%!#7?/!tl&!~j%uQ1_f0Q17!w:%v!sv%f5Q2BQ2D!sJ%wO3O2i2F2rm!~m$F!uZ'p,1af5!s4&Dg00\3S2x!sx$!#Yp%2yQ11f6f0!#@j$G!tR$Ef8f1O2Q!#ZD&!#=>$zO3!ue%i2G1i!yd$G!uW+f5!sw$3!tm+1VO3S2{!sX%Q1_!tY0!t5'7!tT%Q2Cp,1v!#@q'|!sn'Q2|!so&}!t8,7g00\MS2~p,1a!#Uj,30O3!#Sb-7O2S31!tO+Q30f7O2!#>t-1Ef9Q30!x7,!s-5!s$'!vD$!zz&32!zz,7!zzW9f8O4f7O4S33O2S34!zz234!zzR34!zz;3!w9$_Q35!zz'8!zz1!{$,rf8!zp-Q!zk%9O2Q!zc7!zG+8Q!z=%!z768!z7'Q2xQ!z#%9!z#3;!z#$!yr,!ym38!ym08!x|%36!ym18!ym2:!ym'|O3Q!yQ/:Q!y;3:O2S37!y;0:!y;4<!y;L!v[1:!v[C9!v[=9!v[5:!v[3<!v[B9!v[09!v[&8!v[19!v[2;!v[;;!v[4;!uy'!vX&;!vX4=!vXH!uS$!|W'!|h';!|hW=f<O4f;O4O2S39!|e39!|eS9!|e<:!|e&:!|e'<!|e:!x~/<!x~C<!x~=<!x~5=!x~3?!x~B<!x~0<!x~$!x{1<!x{2>!x{;>!x{4>!x{2>O2S3;!x~2@!x~J!v>:=!v>==!v>5>!v>3@!v>B=!v>0=!v>6=!v>2?!v>;?!v>4?!v>2?!|;4A!v;F!uN$!|93?!|9WAf@O4f?!|9%<!|93<!|9S<!|9<=!|9&=!|9'@!|9:!xa8?!xa3!sL8@!sL0!y,-A!y,5B!y,3D!y,BA!y,0A!y,6A!y,2C!y,;C!y,4C!y,2C!y,4E!y,JB!y,3C!y,WEfDO4fC!y,%>!y,3>!y,S>!y,<?!y,&?!y,'D!y,7!y3+!x_2B!x_&!uN'GQ1_f1!#GM%!w3+!#GJ$1O2!uw&!y&%E!y&5F!y&3H!y&BE!y&0E!y&6E!y&2G!y&;G!y&4G!y&2G!y&4I!y&JF!y&3G!y&WIfHO4fG!y&%@!y&3@!y&S@!y&<A!y&&A!y&'H!y&A!#M@&3O2S3BQ1_f3!xq1F!xq&4!xq2H!xq5I!xq3K!xqBH!xq0H!xq6H!xq2J!xq;J!xq4J!xq2J!xq4L!xqH!uh+I!uh5J!uh3L!uhBI!uh0I!uh6I!uh2K!uh;K!uh4K!uh2K!uh4M!uhD!uL$!{Y3K!{YWMfLO4fK!{Y%C!{Y3C!{YSC!{Y<D!{Y&D!{Y'LO!#Dw9!x6%K!x65M!x63O!x6BL!x60L!x66L!x62N!x6;N!x64N!x62N!x64P!x6F!uX1N!uX3P!uXBM!uX0M!uX6M!uX2O!uX;O!uX4O!uX2O!uX4Q!uXB!uJ$!zf3O!zfWQfPO4fO!zf%E!zf3E!zfSE!zf<F!zf&F!zf'P!zf;!w~-P!w~3R!w~BP!w~0P!w~6P!w~2R!w~;R!w~4R!w~2R!w~4T!w~D!t+'Q!tw0Q!tw6Q!tw2S!tw;S!tw4S!tw2S!tw4U!tw@Q11!v6$!yu0S!yuWUfTO4fS!yu%G!yu3G!yuSG!yu<H!yu&H!yu'T!yu;!vR%!wE0S!wE6T!wE2V!wE;V!wE4V!wE2V!wE4X!wEDU!wE3V!wE0!#fj'!sE'!$82$3I!sF&_f!$,n$3J!sy%S3KQ1_!sL'L!s^,!sM&M!s^$S3N!tP&3NQ1_f3f2O2S3O!s;%g00\j!si%f1!wL$0!s#$12!s-%0i2H1!#gg$Hi2I1n!s1$I!x&'K!}b$H!s+$If0fX!wm$1!t|%!s3$O2fQfYO1!xk,1EfZfYO2S3P!xN&PQ1z!~q%!$5m%]JS3!#wC'!v3&!#ml=g00]hS3Rf\f[g00_DS3SQ2~Q2CQ1Ef\f[O2S3T!#gp&3UfZO2O1O3Q2~f[!x1'O2S3VO4S3WQ3SQ2BQ2CQ2@!s[+Xg00`_S3YQ3T!#4o$O1O!xh$1Q3!x6&S3Z!{L0!zs$Q3VO2S3[!ub&[!{2'[!{0%S3\O!#QX$7!uu+a=S3]Q1Ef[fZO2S3^!$7c$3_!v&9!u$+3X!th$!tf%!tZ$!t',g00a]Q!sq$!$+J4Q28Q!$4:,gO!$,n;!#3,%!uV$3_!uJ&_!#H-%g00bDS3`!#3D$3TfH!$;W$f1fDO6!v7-~Q3U!#HS%H!u{%a!sq&a!xy0!sJ&IO2!up'!sf'!xI%^f]O2S3b!wl+c!{r%d!st&d!st&!uy%f0f[!tW4!so%]f\!$=Y%O2!yE%!#z%%3e!t_2~Q3cf\O2S3f!zXFQ3Rf_f^f0!z'%^!z'/gO4!w~+Q!x^%_f^O2!x[&h!yx0g!yx%!yu7gO2S3!#x[%3i!yu'^!#6%+!yr$!w\'1VQ3]Q3b!t4&j!wh%!y%6!$2G3!$Lv$!$2L+!$=8V!$2A$W!$2A&3k!$='F!$6b+7!$2n:!#3d,!||$lQ!$A'$2@O2O2f0!{5;Q1oQ!sS+!w#%ef2!y96!$B'&S3m!zS%Q3j!zx%n!w@&n!sf&g00ckS3o!xl$m!zv2f0!sd'!x^$`f_!x^&O2S3pO2S3!#yM%3q!zy2Q1Vg00dG!#5l%!tq21V!s~'h!sr%r!sm&r!z}'!t_%!sQ%3p!|_+!#yA'!t;13pg00dkQ3p!t91!s`%_Q3p!}^6!uK&af`O2S3s!yx&tO2S3u!|:Jbfa!}K,bfaO2S3!#xQ'3wf`O2O3S3xQ2~f!#x5/y!$#x$!|<&y!|<=yO2S3z!u<&z!|<'a!|<210!tyDaf`!ty&3s!#3@&_O2S3{O3S3|Q2~f`!tp/}O4Q3uO4O1S3~!tt$}!#9+%40!tw7}O2S41!tw%41!tw'`!tu%Q10Q3~Q40Q10Q2rQ3|O!#wL2Q3|O2S4!#ms$S4!#mv;!x&,3v!zI'44!#di/S45O2S4!xv&p,1a!tm&7!s8$!#IR+Q3y!#;b$S48!#BD'Q3Rfcfb!xF,cfbO2S49!vT'aO2S4:O3f1O2S4;!#J$3S4<!uR,!vT$aO3S4=!s8&44!#Cp,S4>!#Cs%!tq&?!sa,1EQ3x!#Cx9Q2~fb!wu-4@!#D02!{J0dfcO2S4A!vO&!#DJ0Q4@O!#DK1Q3Rfdfc!uz&4A!{9'4BfbO2O3!#Di?S4CO2S4DO2S4EO2S4FO2S4GO2g00eL!zG$3{fX!#7j6D!s%1!$Yf3fmS4H!sA$bQ1Df!x$$If1Q!s;%!sA&!#8G$f4!sK&!xz$JO4S4Kf3!sD'O4O4!$O:wWQ1gg00gKS4L!s7$iQ!$Z6%3!wr+MO3S4N!#9K&4O!syA4NQ1X!sk's!sk+P!#9['S4Q!$F0+!uA:d!uAV!t@+3!$KJ,4R!tM%Sg00gnS4T!sN1!sK&UO2S4V!$R7'!$GuF4MQ4T!#<Z,4WO8!uMD!sw@VQ1gQ4S!tT34QO8O8!$HzBi2J4__x!s4%Ji2K4__x3!s4$Ki2L4__x4!s4$Li2M4__x!$IT$MQ!{&3!#<;-!#38$XO2S4YQ1_Q4Xf!#5u%GQ!$7u%3S4Z!s5&3!$$z$4[!#NP+5!$67$!sz-3f4O2S4\O2S4]!sz$\f5O!#Q%1!#4L,!$J{$J!s+$!#L|$L!s+$Mf0fdp,1aQ1zfc!#5P%efdO2S4^!~]+_f7f@fHO8!#H>;5Q10Q43Q4G!#<Y&sQ1Dfa!#=X%!uO$0Q2tO!vj%7fTQ42g00hU!~w&!$LD$0Q46Q4Fg00j9S4`!x>$5Q3t!#;0%!#=t%t!#;^%t!#jO/Q3uQ3uO3!#3gS!#3M/!#3S03Q4JO4f2!#3F+!#3|'!sI'5Q!#4I-!w\$af5!#3w-O4S4b!#3|Y2F!$X%DXQ4M!|M+cO7S4d!~w~3Q!~j'eQ!~e,9O2S4f!tT+g!$SRI!#3J&4U!sy%h!~k2iO8S4j!~naf!~n$e!sz+k!~q,d!~qG!~i%!~a%!~Y%!~Q<!#E}%!~N%l!~?-3O3Q!$>O&S4mQ11f4f6O2S4nQ1oQ!#r^%!yT%oO2S4p!}~Wfc!~$%7Q3]Q4!#T=$f9!}pAQ1CQ!|J$O2!#;c$0Q47Q4E!|T=!|K9If!#N:'O4S4q!{VD!$`?D!{<-r!yfJ!s^%L!t`$MQ1fO3S4sO!$^9MJ!u\'1!x5'tQ11f1Q2~f2!#BW-u!#6i,!w]+!#6K&fH!#WA<!w$$<Q4!t5$48!#6,%1Efcf1!#6+0!$EY'2O2!#66'Bf1!#57B!#54K4Q4aO4S4v!#571!#4y$3O2S4w!#AfCg00jSS4x!w]84c!}SB!wq%P!wq&y!$_A/!#?%-!#4ul4PQ4T!yr,!#@4Ie!#4G1z!#@4bM!zh$P!#@43!vfZP!vX2!#5/X!y^02xQ4lQ11Q4u!#oq-f3f2!#4|,Q11!#4g$!sV$o!#@<$3!#?pPf0feff!|G$5f4fBfJO7!|M;O2Q4;g00k7S4{fcfbf1Q4:!$g-<!s%,g00l\S4|Q1Kg00m<S4}g00mhS4~!sD%nQS5!$zd%o:S51Q!s%'g00oYS52O1O1S53O1S54O1S55O2S56g0108!s]$10aS57!s1%1B!#31%Q!sz$Q52O2S58O3O3g011`S59O2S5:Q!t_$Q!s/+4}Q!t^$Q56!s/'!sf%3O2S5;Q!si%Q!sd%<!sd'<!~T'O3S5=O3!sJ$!~_8K!#@[2!~@E!zS;!{GDXQ!#>Q'!~eG!$ph%S5>!#8L05?!~hy1i!~h$!#@D'5@!}=,!~>df!$m<05A!suD!#Q,Vf!#3L/S5BQ!%'w97O6S5CO7S5D!tW'g012LS5E!vW\!wg,FO6S5G!#3z$!#B,Z!s+$6!}m5Q!$ZS$1f3!#WT$2~f0!#<w,5Hf1!#4K,1f4!#vY'6!#M_$5I!#M_-!#_T,!#v1%!}|$Jf8O2S5K!sa&4f5!}^$30S5L!#C=%5M!#5$7!#BxC!s+$6f0Q1ufep,1ap,2shf5ff!#5B$!%&l%:!#5H;5O6i2N2Hi!vA$N!s+$GQ10Q4>Q4CQ4=!#5TF!#>U4b!#C%_!#=P%e!}i&N!|Y0!{RxWQ1gQ!$|r'4MO3S5O!zA+PQ5C!tGE!#JjD!#J=,!t]@5O!#>P/!{bz!#a''4!{Y/Qf2!#u7-2Bf1!#VO$!#U}$!{c%f4O3S5RQ!{e17!#S4'2B!{L$2!#bt,!{@]_!#bU/ffeO2S5S!#jy$5TO!$}k$fe!#Vi%5TQ2!|r$fAfI!{_=!%1A$Q4?!#GJ&y!#fz&S5!%&X$!#N0$1f0Q49!#j51!v8$5U!#3:$5UQ3vO2g013M!sj%!|AF!#Gm>vf4!#Ui=2!sM'w!sM/S5V!#b]]2F!#8%:6O6S5WO7S5X!#GVwe!~9$!#F$4i!#;ibP!#TG/!sr+2F!|Y^!|S5oQ2uf4!{~+4!|J%!s2%!#8o%Y!#FI-5O2Q3B!{qR!{k&5S!{O$S5Z!{R,Sf;!{M$!#T0=!$$vAn!#P[<S5[O4g013n!{=&3vQ5[!{C8!#3d6D!#EK1g014ZS5\!s1%5CS5]Q1DQ2tO2S5^Q!s?+lS5_!s1%6US5`!sr$4g0176Q1DQ57!s7$!#4^&Q14!s9'VO2O4S5aO3O2S5b!#F_&\Q!#Fe+4O2S5c!s4'!#HO$5!#HG$dO2S5eO3!sW'!tj$15O2Q5eO3O3S5fO3O3!s|1!u+&Q5b!#Ga&!sE0]!ty'sQ1<O1!#I#$!t^/1Q5d!#6t$gQ5c!sg>>!sb/g!t;8!tZ+cQ!ty&!s6,;!#I'$!#I1%!#IU$h!#IU&h!#IU+!#IN:!#U/1!#Tq$6O2!#cDA3!sf'Jf6!#c:0!#4VCd!#=ZZ1Y!#>eHg017W!s?7O5!#=:H!t=%!#E~,i!#3^$!#@'W!#7#<8O6S5j!#?cr!#ApmY!u}0!#W?F!%@o7!t`P!#KQ<9O6!#YmJ!#`^$!#Cz$4MQ1iO3!#BN1!#BR\i2O4__x6!s4$O!#93$i2P4__p!s`%P!#63;!%J+$!#8s0Q1oQ2G!#B>+f7f5!#9_'7!$C'/1f6!$w]'1Q15!#Bd$1f5!%E3$5k!sB%31!$nQ$1f6Q2Bf7!~+$2!#C0=!#C<NO!#:U$!s+$Pf0Q1uQ!#:S+!$6A%7Q5Sf1!#:]$fn!#Km%>!#:%:O5O4Q3wQ2EQ!$/2%Q!%?R&!#qo'w!#Bm$3wQ3vO2O2g018;S5lfb!$$~$g018[S5m!vU&!s<%3S5ng019;S5oQ5n!#6e$!sI'c!sI'pQ5oQ5pO1!$&#0RfefdQ2~Q4_fcO2O3!$&7=e!#H2-q!$&7?gffO2S5r!#Ed%s!$&:35qO!$&:5gff!$&:%5r!$,,&e!$&7=!$Ij'd!u]'t!#G2$!#lV$D!$Xg&0O2S5uQ!$-a,f2!$-`%5!$/f&1Efj!$Q89!t1$2!t1'w!s7&h!$Jx53O2S5x!w%/fk!vp%S5y!$J~45!vc$S5z!#Sv-kO2S5{!vL/!#T1$|!vN1fm!v3&S5}!v63!|X,4!$3c%5~Q1_f5!s4&6!#x|,1Efmf6O2S6!$3l%61Q!$642!xC%n!}t%7O2S62!sR&!$:U&!#N+,!$2>&of8!$B'+mO2S63!s[&3!t/4!yR/p!%#]$!$41$64!sZ&4!sZ5!t4$qf:O2S6!%XG'66!yo%66Q65!sW+!{V-rf;!tr,rf;!tr,p!{fB<!{f-67!{f@tf=O2S68!$2w867!{c7tf=!tg&68!ta'r!{c>i2Q2SR!zb$Qi2R3NB2!s3$Ri2S3NB1!s3$Si2T2R!sL%Ti2U2Wd!s2$Ui2V2CC!s2$Vi2W2Dz!s2$Wi2X2D!sb%Xi2Y2D!{l%Yi2Z2U!s>%Zi2[2AD!s2$[pB012=!|w&!{Q&69!|y,5uO2S6:!{v,i!|s>!sj+3S6;!|2&g!|u5!t5'<!|w0j!x%:!~j$!|v$6=!|v/jO2S6>!w_/!s~'?!|x2l!|x'6@!|x<!tf&!|l$A!tv,!s6$B!||0l!t5'C!{A&C!|~:m!uG&!}$%!$g3%6D!}$=n!sW%!yS'lO2S6E!s]&E!}&@o!t9-O2S6!$``%6F!}+:p!u:'G!}-+H!}-&HQ6G!sY%!#W;$!$?R$!}:2!wZ$!}<,!u-10!}>?30!x:&I!}2<!tj'J!}42S6K!}7&30O2S6L!}:6!tg-6J!t_'2!$=2?012@!$1K&!#4A$!tO'M!v;+N!u{;f0!ua76KQ!tl<f!tZB!#Z}$!t6-!t]$Q6N!t7'S6O!t:0!vg<s!sV'P!vg4Q!tn8!sW$!vY$P!up+R!t|2S6!$cH,!vS$!v;&!~K$0!th$!u>%S6T!yZ'F!sH+Q2Cf0!t'+U!w8$F!s6+V!sb'!$'<%6VO2Q6M!%:K$!#~O3!%]Y<!#r/V!$30$!%hE,!#I/D!#oe+6WO7!#Hu@Q!#lX'0f!z|$X!$&b$!s2$Y!vq$125!%HJ%1!#E[4S6ZO2O6Q6Og019TS6[!y/+!z{'t!zc'1Q1!$dA%S6\!#@i&!x2&!v|%!#Y6B!#wR;c!#wG-!#w;,6]!$/W64wO4S6^!$/RcX!#`-5!#_y\!%he$2tO2S6_!x0+`!#S>s5O6S6a!#mDyf!#UQ06bQ5W!t9/!$;u^!v4+!#lf[6!#Pp9_!&$N&1f3!wH$!zn+f2O2S6c!%Om'!#=~+4O2S6d!#F:$!sS'!s:$eQ1_f4!sm$!#4A&!s+8!#P:6!#P$/6Bp,!%jO%!|9$9p,2Hzp,3Haz!#O}%9!#O}:!$CO%qO2fdO6O4O6Q2}Q10Q6QQ6SQ6I!#5Z56U!#AJ%0127f1Q6P!%H$$Q!~B&!sL&R!sL$!sf05!#K@&0!#fY$6fO1S6g!sp%p,2HvQ6J!%CR$!ss'!sY'Q6J!sZ$O1!$\3&CQ1Efu!#3/&h!#7+%!sQ$f!tj+1yQ6h!#@Q%iQ2EQ!sO&Q2H!#R[$!t&%i!tz&!xU$6g!#;r,y!$o-$!sF%2xQ!$=e$3O!x=&_f2!#{@%!$IO$!#:E/j!sW&6cQ3JO2S6k!sZ&1!y\'2!sZ+!t>,3!sC%!v>$l!#:I%6l!sq'!yL%!$19$Q1o!$1J%4!tJ2g01;8f2f1f0O3!$pa8!#qu$!vG$Ai2\1!%|=$\!uz,6j!zA-A!s+$\f0Q1Efw!w;'mQ17!%qTg!%{f,!$%$\!#x<+6S6n!%qmO29!zW&1!xW%!$#<&!};46!#le&p+01C!#lh6f1O4!ws&!#F1$6mO!#FL$m!#Ga-_Q17!sA&1!sA$!xv+!$>o&!$[k%S6!{U$!#A[-w!#;P+!#;J2!#^P2!#;P2!#iG$_!s+$!$N>$RQ!#l_%6p!sK1;Q56!#jA+6!#iz%S6q!#jV16pQ58!#k>;3Q1!%zy$2S6r!#jo+6q!#kF4cQ5c!#k;'!sS,8!#lG%!#kD/!#=R+!#=O7!#jc2aO4S6s!#x+[5i!#:=1!sd:j!#edZC!{FBhQ1DQ2>O2!#f|Q!|[:4WO6!#g_\!#jk0!#=}D!$+5'!#g:a!#=+%i2]4__p!#9v$]!{]9!#fl$4O2Q1rQ1of7Q5kO2Q5Y!~8+!#=<16O2S6t!%^_22B!$Z:$!#=6?!#fPB!#=B%!s+$]!#=H$18!~_$Ef{!~B'u!#z8$6vQ17!#:?$6uQ2Df>p+01Cp+01Df6!#=c%<!#3{4Q3]Q6oQ17O2g01;_!s3%!~}@!$%v2q!$>eZ!#D,9!#E'84O6Q4cO7S6w!s`;6a!#L'G!#8;'!{mG!$&YC6n!sH+!$V5S!#D\&!zN82xQ1of2Q4lO2S6!s3$3!$/:$!#8@+!zk$5!#>B&!#>S$!#9z+Q!$V+G!y|36v!#9Z&u!{:&V!s1&7Q6uf3f>f6!$%'6O3O6i2^2VS!s6$^i2_1!&,s$_!s7'`2H!&-B$`!s8'a2_H!uu$aQ6L!&1'K!#7L01Q1cO4S6y!$:V`yQ1XQ4y!#N,3l!#>NO1_Q5HQ5HO2f2!#>B8!#V{2w!#V{'m!#E`%!#Vx+,1a!&5<>!#Bh$O!$hG$^O4Q2~Q6N!y6$g01<BQ6NO1O6fof8!#VW$!#3;$O1O!z8%Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[fef0fIfEfAf@f?f<f;f:f8f5f3OAi2b1e!sM$bf0O1Q5oQ5tO1f@!$WI?!$\/<!$$j9w!$qw0O4S6z!xsC!#DTV!$nJ%!#XD+{O6S6|!#;OC!#389{!#38+iO8S6}!soC!$]},4c!#;NR!w#-!#F#$f0!#3&-!#3@%f1O3Q!$5G-2f3O2S6~Q4o!#:UFf0fhfi!zo%fEfMO6!zs;O!#wp/!$U5$!%?j6f!#ng2ff!#_g+_Q30ff!#<b01Efh!#b?9!t@0g!t@;g!t@4g!t@2g!t@4i!t@8Q!#da1hfg!#g\+h!s}$!#ey%f!#qrAh!t;'O2S70!#qr?jfiO2S71!#qr870O!#qr5jfi!tg&7!&O0&fh!#zWE!uq$!vf;j!tu%!#nb0fjO2Q!#nF2!#fq2kfj!vF,kfj!vF,!uQ$!vI+S73!vL8k!vL/4!vL@mflO2S75!vL:4!vL7mfl!vL'!#w^&fk!vL<!#NO%5yQ6Tf1Q73Q4{fk!#rM$Q72!#5aN!#5,EG!#4<Y5F!#4<07!#IVD!$3,D!#6%+7!#<8+!$U_&!#4i\0!#4T$!#4i01f2!#4i1!#XV%!sD$3f4!#TD6!#4x@mp,1afnf9fJfR!#4x=5O6Q2}f1f0!#5',fk!z6%!$%A1kO2Q!$%#+!sT,l!#3{3l!#3{1l!#3{3n!z-0!{h0m!{h/8!{h@ofnO2S79!{h:8!{h7ofn!{h'!%4n'm!{h6!$-_'n!uU4n!uU2o!uU4q!uU2!%~o'~fp!uU/!&-8$S7;!uX;rfqO2S7<!uX::O2S7=!u[5rfq!u['<!u['p!u[4Q7;!#mf:!$PAO!#FJ14wO4f4Q4v!s,%!$CE1!#AJ'4!$BsQ!}j?!$ZC%!$ZW$f!$ZW$7>!#n6J!#3'VeQ4TQ!t16!#lhEh!#3`'?O8S7@!#4\_!#Xm%?O2!$q}07A!umZ!s_/!#Q[87@Q5WO7O8S7B!t3C!#Y{:g!#Y{E!w]WfQ1X!$T#5!#\j<7B!$|,$!#F=A!$F^N5j!#[3+!#[9d!s+$!#[1:G!uk$uQ5H!$Bo'3Q2~!&\q-S7C!#4l03!~]+2{Q5I!#7n+6Q5QO3Q6t!sE%f8!sO+5R!#:Q,_!$_R&of;Q38!sf,9Q2~f!&]E,S7D!tH19!sw'!&8q+!#5#+!si$8f6O3Q!&=_+1f7f9O2f!#Bf%!s+P!#]+M!#6z8vf!#V2$O!#nc/Efv!#Dd-!#8P$u!#8P3w!#6h02|fu!$+s%4f6f:f;f@fPfQfYO?!#=3:!$a[%7=Q5l!#9H%!$DL+!$CK$S7EQ5oQ7E!$Di0r!sC&F!sC$FO1!#8p4tfs!#E~+tfs!#E~+!$:W-!#;K's!sx&!%:b&3!$VA$u!s+$!$Bf,y!$8q8!$BX'w!$8a-!$BM1z!#H\4!$B=0z!zO,!$B02|!u#$S7H!yo3!sY,~Q!$Ar1|f6O2S7IO2Q1_Q7I!$7r9}!$Ar+7J!sR&J!$7p<~!$Ar-|O2S7K!s[&K!$7n>p+01@!$Au-7L!s]&L!$7o8p+01Af:O2S7!$4['7!%w<%7NQ7M!sZ$!#yl'!&CF$3O1!#LV/=!#@j2!#r9$!vR&S7O!{F&=!{F3p+01!&40&S7P!w227OQ!&=z2p+01F!wk&Q!#@U12~f?!#3=+O!#C;4p+01Gf@!w'+!s6&!w-+!t\$!zu-i2c2LT!z:$ci2d2!$B=%di2e2!$B<%ei2f2BS!s2$fi2g2NE!s2$g!s+$Q!s+$!$BZ$!sJ%!st%U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!$B60!}m%1!%Sh-0!%v=2x!$B6=!$@j&3S7R!w{&vQ!$B53!t4&!|[-y!|[-S7S!$9$6fy!wN+!$8a2f{!wq&T!|^<!u@$!$A]$Q!$Ba&z!zd/7T!{#&T!|g77H!|a&U!sL&U!|a=}!t[$!|b'{O2S7V!s\&V!$AR?~!v6&!|`&W!s[&W!|`=!&E`$S7X!|a+Y!zN%7YQ7X!|a'7R!|V+!vp0p+01B!|L,Z!vv4p+0!xA$O!#Sq4!sT%!|Y'!|$+Q30!|%1!%i;&2CQ7Q!{f-DO2S7[Q1{f2!%@G&0O2!#8I/!sM&!$jbG5=!#Ib=!s+&a!$rb/7\!$s@/!%0Z4S7]!#I[B6b!#G3e1:!#G33^!#E~C!#p4C!%,4+!#I[GN!#xF1!#D1_!#D$5rQ5Y!z>$cf6O2Q5K!z#/2~!${G$!ys'!s+8!#AVC!#wV%1!|+,K!|+&_!|++`Q7_O2Q2|!s8$p+01IQ7`f4fNf:!%++B!s+$e!#80+FQ30Q7[!#7l%Q6[!s;-!$@w7!~<&_!#6Q'!vM$7!{FH!$@D,!zUE!yVE!#QT@>!$@VO!$?vD!${UE!#yV9b!%+z1!%-+[5!#RY+!uqE!$?<5!{xt4[Q1_Q7C!$9I&4!$?K'3B!$?$&5J!&]n'!#9X%f!'E,'O2S7a!#8o%a!$?@D!|RP6B!|0$!$?O-Mf>!$?Q4;!|9;!$?Q$!{v$O2fx!$?T$!v%$!&|I$d!s+$!#t^$!$=W$!$>W$!#uu`tf0fXfTfPfOfNfKfJfIfGfDfBf?f:f5f4f3OF!sR$!#uz'7GO1!$7,+u!}X&{f4!$}OH!#v>B4vf4Q!%,C$S7b!#v#|!{D+S7c!#WP[7c!s_+!#[0$d!#3L_4S!#:s1e!tf[e!~^C7d!#[$'f!#4\C!#y;Z4c!tUC5CQ7f!#Z=F!#yvO!#7QFM!#=T1!#=\zGQ1Df1!#Z]$!#zn2Q7CO3Q6d!s<&!#ZK15!#ZK$!&tx&!#ZK,4Z!#ZK1!%j?$!#ZK18Q7DO3Q!&oK&!#Z0;7!#Z0$!&m4'1f7!$x0$_Q2~f8!#6<-g!#[#+!s+P!#6CF7S!#=~%xO!#Y`2z!#Gv/S7hQ2|fw!$D1$f4f9f=f>fCfSfTf\!$x2=!#Xg&uft!#K@+uft!#K?+sO2S7i!#@,&4{!sQ$30Q7i!#53W!#4nx!%KG%!%`h&S7jO6S7k!#31Zj!#4q1l!soC!#4D~l!#4D'm!t3C!#yC[!#xiC!'JA-7n!#4qFm!#4qF!#zSD!#y~,7k!#4G~!#4G'0!#41$!#zL2Q4u!#4G=4Q7a!#4G85MQ1_f6!$[-%!#4>17Q7g!#4>F6f7!#4>18!%,p,8Q2~f9!#S7,!#|#A!#4Gg!#3x%p,1afx!#3xM5O6i2h3NE!wl%hf0O1!&Lu,21112b1112I!sW$>!sL$c!$;2%!#Cx%!&I/$!$WJ'10121!&I,&i2a!xz%!%R|$^!s`&fi2j2BA!s2$j!sf=!s`-g!th01!th72!#EB&a!#wt$!#wz%3!'QZ6!#5l?!#V_/w!%=7?4Q7\!#D8$o!$HNCc!~mZ!%^7-!%ILE!%]b,5?!}PY!v<04l!}''!%u~/Q11f4!$^F%Q2~f3!{X,f4!#<r9!{38f0!%3,$p,1zfdf;f@fH!%h/=4!x;R!w_E!#6@-!#7No!%Yj7!%NWd!$kB0!#8LB!#SNDg01<cS7p!s7$iQ4sO3S7q!#SaG7qQ1XQ!sa,MO3S7r!#So1!z<`!&VP%Df2f3O3S7s!z?23!#SR/af3Q5QO2S7!&,[%7t!s;$f4O2S7u!#SV;!zW@fd!zY$!zWE3SQ3uO1g01=FS7vQ3u!zj7|!'sN&;O1S7wO2S7x!'d\'Q7w!u/%1VQ16Q15!s7$S7y!u/1S7z!%@u%23!sK%!'dK+!vc$8S7{!'dE/!sh0!sF$|!|E1!%baW!#?W9P!#LOAO!&Mg3!{vA!%HiP!tc^g01>e!v&$Yg01?H!wk$O3S7}!{:b!s+$M!w84!#mG+!&$^%7~!zv&~!&PD%Q4mQ!&,\$!sP+!{4%8!#bV%80!xJ$!{?O!s+$Mf0ff!%ih$Q5sQ3Xf6fBfJ!$VR6i2k!'f{$5!s6$ki2l!s6%!$=&$l!{g%!#dA,u!ti%3u!ti&eO2!$=V%R!s+/!|?$fO1Q7vQ3f!|:67xQ7zQ7{Q!zk3!#=G=6s!&%e2!s2'!{4Z!&CPH!{4N!{%;!&6T+!&A\F!{XE!u/I!{Ad!{83!&A;&!{#'!#Ha%f3O3Q!&A+-!%iU%oQ!&@p&!{-T!#7G'bQ4Bf6f?fG!#7F;k!zi:f!zi&f!zi4S!s+-TQ3YQ3^Q!&g6'O2g01?fQ3!&A|$!%Mb&2ag01@I!#uC'!#Td$!#AP+g01@i!sX+!t8'U!t^$!&o[FZfYO4fXO!~_$1O!&o[081!&o[Q81!&o[:82!#3c%2!&UI&YO2!s$%e!u%$V!s+$_!xp$!#fA5!#II'11!#II30!s^'Z!sLH[!sLCi2m2H!#hQ$mi2n4Hrm!s@%n!#Jw>!s`%o3!sS'o!sS%i2p1x!sX112p!sX+!tZEq2L!+%j$q!sREr2W!sR%r!sRC!u@C!s+$@!s+$=!s+$A!sX-12C!u@'D127!sF$C!sF9C!sF'>Q2RQ2TQ1!'[F$TO1S83Q6A!&[0$!&:W$O!&[32!s=&!&[3%8!|u$!&[371V!&Zx085O2S86Q1oQ69!s{$DQ!%I''2z!&Z&487!sR$;!sv,!$,e+S88Q!%Hj/F!%?V/!$K00!&vO+!%HE2!uC%!$%^7O2S89!t;':O2S8;O2S8<O2S8=O2S8>O2p,2WBQ10Q84Q8>p,2HL!s4$6Q8=Q!&Li$85!u/$0Q!&f}%~!#6'&!$+q+1VO2O3!$kXK!%'/O!#9+93kQ27O!'y@P29!u:&2:!#E</!%&R1f5!$jc<!#O<9!uW>!#LFA4T!&#t+1W!%bx'!uLA!sV$!wI,!$rD&3!uD%f0Q2D!%@l6!u9%!&H/&69Q8<!uFT6W!tiE6Y!tW'p,!%BF8!vk'0Q87Q8;!|W'C!|W%!}#$!#3;&G!sL$8Q8:!|W$!sI$!{v%012_!|Q$!z5J!$rRbP!$$%9!$rRP6X!$rJ989p!$qxI!#[|,83!+-X=!$|mV6w!#Ce+r!#BDM!%{y,6xQ11!%93$S8?!#AR96f0Q6\!#~#$1a!#}q$O4!up;O4!u\@!$,z/!%G0eg!$&e+!#GLC!#O,9iQ7n!sd]BQ!%FQ0!$,R[!#X4'!#XoArQ!+G4+2!&eK&;!+13%8@!+>5'!#HLY!&&/11!&_l$2Q!%?Q$6d!%Eg-VQ7!#NW%7uQ!tI$!#H:L!&;#$!$+i'!$+v%!$+i1!#Xj;!#EU,!sa&1aO2S8!'M'%8Ag01BJQ2R!$>_$eO:Q2V!+&%%!#=^$2MQ!+-M%!+%$/RQ2TO5S8BQ2WQ2Lf0!#;u$o!'~g,]g01BjS8CO3O!|G$Di2s2s'!v]$sS8EO2!t;&8EQ!+,/FQ2UQ2YO3Q2[!#6'%@!s-&AS8FO2S8Gf0!+$D/8DQ8!+2%%!'}r<!t&%!u@'Q2f!uA+!'}o'\Q!u<'!sv+!wc$!'{@7!sv3j!sv+k!sv'O!'{9&!s~,!s_6l!s_'1oQ2mQ2n!#@5%!'7K$!sg0Q!uq$!sg3o!sg/!'|B;6f5O4f4!&|+%!%mB&!t:/5!t:1!swC7f6O4f5!'3M$!so06!so-!u%&!so$33!tJ%8!tJ,!t/?:f9O4f8!u$'9!$J[&!t5':!t51!xo,!sx<<f;O4f:!sx'<!sx3=!sx/4`!sa+8Ff?!#E'%!zg3!+4l>@!su$!+%;$8H!wl$2ZQ8HO1!{?'f=!sz01\Q3I!uF&!#9v%S8IQ4t!sC'M!sC$S8J!#G{%8JQ6!+H{%g01CJ!#K<$!%KW;12;!s+$!#gv$DQ8I!{F$;!s+$pf0!'g5$!'=0$!zy$!'h9$!#l~:!#=:S7!#bhD!$1:+5F!#7VJ!t^'1!uu%Q8?Q7s!#6s:!+6T$fDf4f7!#=N<!w7$!x0'3!%yl'z!t6$!}62!xk9Cf0O4fAO4!xf'!sN:Df1O4fB!zR$2n!w>'3!#32-!y~C!'`$$4fEO4S8K!y~+KO1O2i2t1!%rf$t!s+$Wi2u2H!xf%ui2v1!$Wy$v!vh$=!uRJ!'gV$4f@!uTD!'go$!u~%1!uS&!|s%S8LQ8L!$uM%!u[F!'bn$4fDO4S8M!u[+MO!${P$!#{>$t!s+$!#Xy$u!s+$vfAf0f<f5f4f1!$K-%!%<X$!+]:$_O4!sb7!#UgB!#V/Gv!sL'1!#VU~!#VU-p!#X76!#YW&212bg01Cj!#^A%R!{7$2TO4g01EP!s<4O6i2w2Q!}#%wi2x2P2!s2$xo").
Qed.
End DnInner.

Definition dnm (e2 : Z) : Z := Z.max 0 ((- e2 + 8) / 9).
Lemma dnm_pos : forall e2, e2 < 0 -> 1 <= dnm e2.
Proof. intros. unfold dnm. assert (1 <= (- e2 + 8) / 9) by (apply Z.div_le_lower_bound; lia). lia. Qed.
Lemma dnm_step : forall e2, e2 < 0 -> dnm (e2 + Z.min 9 (- e2)) = dnm e2 - 1.
Proof.
  intros e2 H. unfold dnm. destruct (Z.le_gt_cases 9 (- e2)).
  - rewrite Z.min_l by lia. replace (- (e2 + 9) + 8) with ((- e2 + 8) + (-1) * 9) by lia. rewrite Z.div_add by lia.
    assert (1 <= (- e2 + 8) / 9) by (apply Z.div_le_lower_bound; lia). lia.
  - rewrite Z.min_r by lia. replace (- (e2 + - e2) + 8) with 8 by lia. change (8 / 9) with 0.
    assert ((- e2 + 8) / 9 = 1). { symmetry. apply Z.div_unique with (r := - e2 - 1); lia. } lia.
Qed.

Definition DNI (s : list Z * Z * Z * Z) : Prop :=
  let '(big, a, z, e2) := s in
  W9 big /\ zlength big = 128 /\ 0 <= a < z /\ znth big a <> 0 /\ zeros_below big a /\
  z + dnm e2 <= 127 /\ -1102 <= e2 <= 0 /\ znth big 0 < 2^29.

Lemma dn_body_spec : forall p t big a z e2, 0 <= p -> Z.lor t 32 <> CHR_f -> DNI (big, a, z, e2) -> e2 < 0 ->
  exists s', fmt_fp_dn_body p t 0 (big, a, z, e2) = Some s' /\ DNI s' /\
    (let '(_, _, _, e2') := s' in e2' = e2 + Z.min 9 (- e2)).
Proof.
  intros p t big a z e2 Hp Ht (WB & LB & AZ & NZ & ZB & ZM & E2 & B0) C1.
  pose proof (dnm_pos e2 C1) as DP. pose proof (dnm_step e2 C1) as DS.
  unfold fmt_fp_dn_body.
  set (sh := Z.min 9 (- e2)). assert (Hsh : 1 <= sh <= 9) by (subst sh; lia).
  change LDBL_MANT_DIG with 113. change (113 / 3) with 37.
  pose proof (u32_range (p + 37 + 8)) as UR.
  set (need := 1 + u32 (p + 37 + 8) / 9).
  assert (Hneed : 1 <= need) by (subst need; pose proof (Z.div_pos (u32 (p + 37 + 8)) 9); lia).
  destruct (dn_inner_spec sh a z big Hsh AZ ltac:(lia) WB LB NZ) as [b [c (E1 & (W1 & L1 & [rm [Hrm Hc]] & AD & U1 & D0 & D1))]].
  rewrite E1.
  destruct (D1 ltac:(lia)) as [BA BS].
  replace (Z.lor t 32 =? CHR_f) with false by (symmetry; apply Z.eqb_neq; exact Ht).
  assert (P2 : 2 <= 2 ^ sh). { change 2 with (2^1) at 1. apply Z.pow_le_mono_r; lia. }
  assert (Hc2 : 0 <= c < NB). { pose proof (dn_word_bound sh 0 rm Hsh ltac:(unfold NB; lia) Hrm) as X. rewrite Z.shiftr_0_l in X. lia. }
  assert (B0' : znth b 0 < 2^29).
  { destruct (Z.eq_dec a 0) as [A0|A0].
    - rewrite A0 in BA. rewrite BA. rewrite Z.shiftr_div_pow2 by lia.
      pose proof (WB 0). apply Z.div_lt_upper_bound; [lia|]. nia.
    - rewrite U1 by lia. exact B0. }
  set (a' := if znth b a =? 0 then a + 1 else a).
  assert (A' : (znth b a <> 0 /\ a' = a) \/ (znth b a = 0 /\ a' = a + 1)).
  { subst a'. destruct (Z.eqb_spec (znth b a) 0); [right| left]; auto. }
  clearbody a'.
  assert (ZB' : zeros_below b a').
  { intros k Hk. destruct A' as [[N ->]|[Zr ->]].
    - rewrite U1 by lia. apply ZB. lia.
    - destruct (Z.eq_dec k a) as [->|]; [exact Zr|]. rewrite U1 by lia. apply ZB. lia. }
  set (bz := if negb (c =? 0) then (zupd b z c, z + 1) else (b, z)).
  assert (BZ : exists b1 z1, bz = (b1, z1) /\ W9 b1 /\ zlength b1 = 128 /\ z <= z1 <= z + 1 /\
               a' < z1 /\ znth b1 a' <> 0 /\ a <= a' <= a + 1 /\ zeros_below b1 a' /\ znth b1 0 < 2^29).
  { subst bz. destruct (Z.eqb_spec c 0) as [C0|C0]; cbn [negb].
    - eexists _, _. split; [reflexivity|]. split; [exact W1|]. split; [exact L1|]. split; [lia|].
      destruct A' as [[N ->]|[Zr ->]]. { split; [lia|]. split; [exact N|]. split; [lia|]. split; [exact ZB'| exact B0']. }
      rewrite BA in Zr. destruct (BS Zr) as [B1 B2].
      destruct (Z.eq_dec z (a + 1)) as [E|NE]. { exfalso. specialize (B1 E). lia. }
      split; [lia|]. split; [specialize (B2 ltac:(lia)); lia|]. split; [lia|]. split; [exact ZB'| exact B0'].
    - eexists _, _. split; [reflexivity|]. split; [apply W9_zupd; [exact W1| lia]|]. split; [rewrite zlength_zupd; exact L1|]. split; [lia|].
      destruct A' as [[N ->]|[Zr ->]].
      { split; [lia|]. split; [rewrite znth_zupd_neq by lia; exact N|]. split; [lia|].
        split; [intros k Hk; rewrite znth_zupd_neq by lia; apply ZB'; lia|]. rewrite znth_zupd_neq by lia. exact B0'. }
      rewrite BA in Zr. destruct (BS Zr) as [B1 B2].
      split; [lia|]. split.
      { destruct (Z.eq_dec z (a + 1)) as [->|NE].
        - rewrite znth_zupd_eq by (rewrite L1; lia). exact C0.
        - rewrite znth_zupd_neq by lia. specialize (B2 ltac:(lia)). lia. }
      split; [lia|]. split; [intros k Hk; rewrite znth_zupd_neq by lia; apply ZB'; lia|]. rewrite znth_zupd_neq by lia. exact B0'. }
  destruct BZ as [b1 [z1 (-> & W2 & L2 & Z1 & AZ1 & N1 & AA & ZB1 & B01)]].
  eexists. split; [reflexivity|]. split; [| reflexivity].
  unfold DNI. split; [exact W2|]. split; [exact L2|]. split.
  { destruct (need <? z1 - a'); lia. }
  split; [exact N1|]. split; [exact ZB1|]. split.
  { replace (e2 + sh) with (e2 + Z.min 9 (- e2)) by reflexivity. rewrite DS. destruct (need <? z1 - a') eqn:CN; [apply Z.ltb_lt in CN|]; lia. }
  split; [lia| exact B01].
Qed.

Fixpoint dn_iter (n : nat) (p t r : Z) (s : list Z * Z * Z * Z) {struct n} : option (list Z * Z * Z * Z) :=
  match n with
  | O => Some s
  | S n' => let '(big, a, z, e2) := s in
            if e2 <? 0 then match fmt_fp_dn_body p t r s with Some s' => dn_iter n' p t r s' | None => None end
            else None
  end.

Lemma dn_iter_DNI : forall p t n s s', 0 <= p -> Z.lor t 32 <> CHR_f -> DNI s -> dn_iter n p t 0 s = Some s' -> DNI s'.
Proof.
  intros p t n. induction n as [|n IH]; intros s s' Hp Ht HI E.
  - cbn in E. inversion E. subst. exact HI.
  - cbn [dn_iter] in E. destruct s as [[[big a] z] e2]. destruct (Z.ltb_spec e2 0); [|discriminate E].
    destruct (dn_body_spec p t big a z e2 Hp Ht HI ltac:(lia)) as [s1 (E1 & HI1 & _)]. rewrite E1 in E.
    eapply IH; eauto.
Qed.

Lemma dn_spec : forall p t s, 0 <= p -> Z.lor t 32 <> CHR_f -> DNI s ->
  exists s', fmt_fp_dn DN_FUEL p t 0 s = Some s' /\ DNI s' /\ (let '(_, _, _, e2) := s' in e2 = 0).
Proof.
  intros p t s Hp Ht HI. rewrite fmt_fp_dn_eq.
  destruct (owloop_total (fun s : list Z * Z * Z * Z => let '(_, _, _, e2) := s in e2 <? 0) (fmt_fp_dn_body p t 0) DNI
             (fun s => let '(_, _, _, e2) := s in dnm e2)) with (fuel := DN_FUEL) (s := s) as [s' (E & HI' & C)].
  - intros [[[big a] z] e2] HI1 C1. apply Z.ltb_lt in C1.
    destruct (dn_body_spec p t big a z e2 Hp Ht HI1 C1) as [s1 (E1 & HI2 & He)].
    exists s1. split; [exact E1|]. split; [exact HI2|]. destruct s1 as [[[? ?] ?] e2']. rewrite He, dnm_step by lia.
    pose proof (dnm_pos e2 C1). unfold dnm in *. lia.
  - exact HI.
  - destruct s as [[[big a] z] e2]. destruct HI as (_ & _ & AZ & _ & _ & ZM & E2 & _). unfold dnm in *. unfold DN_FUEL. change (Z.of_nat 130) with 130.
    assert ((- e2 + 8) / 9 <= 124) by (apply Z.div_le_upper_bound; lia). lia.
  - exists s'. split; [exact E|]. split; [exact HI'|]. destruct s' as [[[? ?] ?] e2']. apply Z.ltb_ge in C.
    destruct HI' as (_ & _ & _ & _ & _ & _ & E2 & _). lia.
Qed.

Lemma upd_nat_same : forall l i, upd_nat l i (nth i l 0) = l.
Proof. induction l as [|h l IH]; intros [|i]; cbn; try reflexivity. rewrite IH. reflexivity. Qed.
Lemma zupd_same : forall l i, zupd l i (znth l i) = l.
Proof.
  intros l i. unfold zupd, znth. destruct (Z.ltb_spec i 0); [reflexivity|]. apply upd_nat_same.
Qed.

Definition POST (r0 : Z) (big : list Z) (a z : Z) : Prop :=
  W9 big /\ zlength big = 128 /\ 0 <= a < z /\ z <= 127 /\ znth big a <> 0 /\ zeros_below big a /\
  ((r0 = 0 /\ znth big 0 < 2^29) \/ (r0 = 122 /\ 86 <= a <= 122 /\ zeros_from big z)).


Theorem fmt_loops : forall d p t, dfin d -> 0 <= p -> Z.lor t 32 <> CHR_f ->
  let y1 := strip_sign (f128_of_d d) in
  exists (nz : bool) fr e0 y2,
    1 < fpclassifyl y1 /\ frexpl FREXPL_FUEL y1 0 = Some (fr, e0) /\ f128_mul fr (f128_of_i32 2) = y2 /\
    negb (f128_le y2 F128_ZERO =? 0) = nz /\
    let e1 := if nz then e0 - 1 else e0 in
    let y := if nz then f128_mul y2 (f128_of_d D_0x1p28) else y2 in
    let e2 := if nz then e1 - 28 else e1 in
    let r0 := if e2 <? 0 then 0 else 122 in
    -1102 <= e2 <= 995 /\
    exists big z, fmt_fp_dig DIG_FUEL (zrepeat 0 128, r0, y) = Some (big, z, f128_pack 0 0 0) /\ r0 + 1 <= z <= r0 + 4 /\
      W9 big /\ zlength big = 128 /\ (forall i, ~ (r0 <= i < z) -> znth big i = 0) /\
      (nz = true -> 2^28 <= znth big r0 < 2^29) /\
      (nz = false -> e2 = 0 /\ z = 123 /\ big = zrepeat 0 128) /\
      exists s1, fmt_fp_up UP_FUEL (big, r0, z, e2) = Some s1 /\
        (e2 <= 0 -> s1 = (big, r0, z, e2)) /\ (nz = true -> e2 < 0 -> DNI s1) /\
        (0 <= e2 -> exists b1 a1 z1, s1 = (b1, a1, z1, 0)) /\
        exists big2 a2 z2, fmt_fp_dn DN_FUEL p t r0 s1 = Some (big2, a2, z2, 0) /\
          (nz = true -> POST r0 big2 a2 z2) /\ (nz = false -> big2 = zrepeat 0 128 /\ a2 = 122 /\ z2 = 123).
Proof.
  intros d p t Hfin Hp Ht.
  destruct (prologue_ok_finite d Hfin) as [nz [fr [e0 [N0 (C1 & C2 & C3 & C4 & C5 & DIG)]]]].
  cbv zeta in C3, C4, C5. cbv zeta.
  exists nz, fr, e0, (f128_mul fr (f128_of_i32 2)).
  split; [exact C1|]. split; [exact C2|]. split; [reflexivity|]. split; [exact C3|].
  destruct nz.
  -
    destruct (C5 eq_refl) as (He0 & HN0 & EY). rewrite EY.
    set (e2 := e0 - 1 - 28).
    assert (He2 : -1102 <= e2 <= 995) by (subst e2; lia).
    split; [exact He2|].
    set (r0 := if e2 <? 0 then 0 else 122).
    assert (Hr0 : (e2 < 0 /\ r0 = 0) \/ (0 <= e2 /\ r0 = 122)). { subst r0. destruct (Z.ltb_spec e2 0); lia. }
    destruct (DIG DIG_FUEL r0 (zrepeat 0 128)) as [big [z (E & HL & Hz & _ & W0 & Ws & Oth)]].
    { unfold DIG_FUEL. lia. } { lia. } { rewrite zlength_zrepeat; lia. }
    rewrite E. exists big, z. split; [reflexivity|]. split; [exact Hz|].
    assert (WB : W9 big). { intros i. destruct (Z.lt_ge_cases i r0); [|destruct (Z.lt_ge_cases i z)].
      - rewrite Oth by lia. rewrite znth_zrepeat. unfold NB. destruct (_ && _); lia.
      - unfold NB. apply Ws. lia.
      - rewrite Oth by lia. rewrite znth_zrepeat. unfold NB. destruct (_ && _); lia. }
    assert (LB : zlength big = 128). { unfold zlength. rewrite HL. pose proof (zlength_zrepeat 0 128). unfold zlength in H. lia. }
    assert (ZO : forall i, ~ (r0 <= i < z) -> znth big i = 0). { intros i Hi. rewrite Oth by lia. rewrite znth_zrepeat. destruct (_ && _); reflexivity. }
    destruct (W0 eq_refl) as [W0a W0b].
    split; [exact WB|]. split; [exact LB|]. split; [exact ZO|]. split; [intros _; exact W0b|]. split; [intros X; discriminate X|].
    destruct Hr0 as [[Hneg ->]|[Hnn ->]].
    +
      exists (big, 0, z, e2). rewrite fmt_fp_up_eq. unfold UP_FUEL. cbn [owloop].
      replace (0 <? e2) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [reflexivity|]. split; [intros _; reflexivity|].
      assert (HD : DNI (big, 0, z, e2)).
      { unfold DNI. split; [exact WB|]. split; [exact LB|]. split; [lia|]. split; [lia|].
        split; [intros k Hk; apply ZO; lia|]. split; [| lia].
        unfold dnm. assert ((- e2 + 8) / 9 <= 123) by dlia. lia. }
      split; [intros _ _; exact HD|]. split; [intros X; lia|].
      destruct (dn_spec p t (big, 0, z, e2) Hp Ht HD) as [[[[big2 a2] z2] e2'] (E2 & HI2 & He2')]. subst e2'.
      rewrite E2. exists big2, a2, z2. split; [reflexivity|]. split; [| intros X; discriminate X]. intros _.
      destruct HI2 as (W2 & L2 & AZ2 & NZ2 & ZB2 & ZM2 & _ & B02). unfold POST.
      split; [exact W2|]. split; [exact L2|]. split; [exact AZ2|]. split; [unfold dnm in ZM2; change ((- 0 + 8) / 9) with 0 in ZM2; lia|].
      split; [exact NZ2|]. split; [exact ZB2|]. left. split; [reflexivity| exact B02].
    +
      assert (HU : UPI z (big, 122, z, e2)).
      { unfold UPI. split; [exact WB|]. split; [exact LB|]. split; [lia|]. split; [lia|]. split; [lia|].
        split. { unfold upm. assert ((e2 + 28) / 29 <= 35) by dlia. lia. }
        split; [lia|]. split; [lia|]. split; [intros k Hk; apply ZO; lia| intros k Hk; apply ZO; lia]. }
      destruct (up_spec z (big, 122, z, e2) ltac:(lia) HU) as [[[[big1 a1] z1] e21] (E1 & HI1 & He21)]. subst e21.
      rewrite E1. exists (big1, a1, z1, 0). split; [reflexivity|]. split.
      { intros Hle. assert (e2 = 0) by lia. rewrite fmt_fp_up_eq in E1. unfold UP_FUEL in E1. cbn [owloop] in E1.
        replace (0 <? e2) with false in E1 by (symmetry; apply Z.ltb_ge; lia). inversion E1; subst. reflexivity. }
      split; [intros _ X; lia|]. split; [intros _; eexists _, _, _; reflexivity|].
      rewrite fmt_fp_dn_eq. unfold DN_FUEL. cbn [owloop]. change (0 <? 0) with false. cbv iota.
      exists big1, a1, z1. split; [reflexivity|]. split; [| intros X; discriminate X]. intros _.
      destruct HI1 as (W1 & L1 & AZ1 & ZZ1 & AR1 & RA1 & _ & NZ1 & ZB1 & ZF1). unfold POST.
      split; [exact W1|]. split; [exact L1|]. split; [exact AZ1|]. split; [lia|]. split; [exact NZ1|]. split; [exact ZB1|].
      right. split; [reflexivity|]. split; [unfold upm in RA1; change ((0 + 28) / 29) with 0 in RA1; lia| exact ZF1].
  -
    destruct (C4 eq_refl) as [-> EY2]. rewrite EY2.
    change (0 <? 0) with false. cbv iota. change (0 - 28 <? 0) with true. cbv iota.
    split; [lia|].
    rewrite (dig_zero DIG_FUEL (zrepeat 0 128) 122) by (try rewrite zlength_zrepeat; unfold DIG_FUEL; lia).
    replace (zupd (zrepeat 0 128) 122 0) with (zrepeat 0 128).
    2:{ symmetry. etransitivity; [| apply (zupd_same (zrepeat 0 128) 122)]. rewrite znth_zrepeat. reflexivity. }
    exists (zrepeat 0 128), 123. split; [reflexivity|]. split; [lia|]. split; [apply W9_zrepeat|]. split; [apply zlength_zrepeat; lia|].
    split; [intros i _; rewrite znth_zrepeat; destruct (_ && _); reflexivity|]. split; [intros X; discriminate X|]. split; [intros _; repeat split; reflexivity|].
    exists (zrepeat 0 128, 122, 123, 0). rewrite fmt_fp_up_eq. unfold UP_FUEL. cbn [owloop]. change (0 <? 0) with false. cbv iota.
    split; [reflexivity|]. split; [intros _; reflexivity|]. split; [intros X; discriminate X|].
    split; [intros _; eexists _, _, _; reflexivity|].
    rewrite fmt_fp_dn_eq. unfold DN_FUEL. cbn [owloop]. change (0 <? 0) with false. cbv iota.
    exists (zrepeat 0 128), 122, 123. split; [reflexivity|]. split; [intros X; discriminate X|]. intros _. repeat split; reflexivity.
Qed.
