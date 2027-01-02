(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/jsoncons/fuzz_json_cursor/proofs/lib/CJ/Spec/FmtFpRun.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 2 of its 412 lines of code are new or changed and 8 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_FmtFpRun () := KReplay.lz_vm "##iBI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG1!sKG2!t[@1!u=>tC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP4Spec8FmtFpRun2NB!tG<3powC!w>78eq_ind_r!sa=div!sC=add!sC=mul!sC<6shift!tE=>pow_pos_nonneg!yK84True!yL>:pow!sf&K!sf19Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%!wu$!{#4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A1!sF<6option02!utF6!t~I1!x:<8B!sq&C!{'@CZ!sT$Checker_soundK!|e72eq01!y1=bool00K!sFA1I!t$;0!ttA=!tt0C!|;<4f!z~5!t3&or!~r>7div_mod!#5d73not!#4`<modulo!sF<=mod_pos_bound!sMAneg!sM25!uS$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#5:A!zJ7!#5::3!zRD5Psatz!z{F!sO&!|Z=3nat!sEC1!u2N2!taK5!sOK7!sOK4!#3Z=3Pol!#?D>1Z!w<M1!sOK3!t_C2!sGC3!w@N!te7!#:z+3!sD@!#7\I5!t~>!#7\%!#9hF7!smE3!#3c75Fals!#?Z>?!#@f$_div_pow!#8OF3!#7+73and!#Dy==pow_le_mono_r!#E+s6Prelim4znth!tR<Bdiv_le_lower!#4~$I!#;XB!#At=prod00!uAt7NumBase5wloop!#F+<ltb!tJt5FmtFpDfmt_fp_dn_inn!vI$dy!t:z8BIG_FUELK!w-A!#=7:x!#=q=!x2'1C;!#L3z7DnInner3DNK!xx|;!xx$_tota!#Kg<3sub!#Nk}W9!}j{7zleng!}m>6ltb_l!#@w<4ones!#3X|upd!t'{3u32!uM=land!x@}=dn_word!#C^%!|l76!#Ss$!#Qf<!#92%0_!zU=7add!sG$!u?|7W9_!wk~m<!z^&!t3$!#KG9x01!tM{=zn!tJ&_neq!#JF@pos!#;CCupp!#;C&!#>&E!#=g<6eq_dec!#7=16Specif7sum!#N6$!w\}!v5+!v4>=div_small_iff!sM<9mod!sM%!{-Cr!#BgD4!#8V{6u32_id!tQE7!#I,=N0!#3y<9land_one!y]=!#^F$!~,~7sh!tPBof_nat!#U#A2!#9E@ge!#@^y?!#Ar1!t5t:!t5$PropsB!#C-2eq".
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp NumBase FmtFpProps SoftFloatProps FmtFpDig.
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
  ltac2:(KReplay.run1z (kr_t_FmtFpRun ()) [] "#+0Vp%1p%2p%3p%4p%5p%6p%7p'2g0000S10Q!s%$g000NS11g000iS12g001ES13g001cS14O1f2O2Q12f2Q!s<$2HS15g002mS16Q16Q14O1O1S17!s,%8O!sV$1Q!sr$3RS19f2O2S1:g0040S1;f2g004LS1<!sQ+:Q!s=&5iS1=Q13!t#/>f4O2O2O2g006FS1?!u,%6dS1@f4Q1=Q1>f5O2S1AO2S1B!uO$1Q12Q19g007AS1Cf0g007^S1Dg008;S1EQ1<f6O2!t&%S1FO2Q1;Q1FQ!te%i201zpB0120Q!t@$Q1@Q1<Q!t2%G!t2/Q1CQ1@f5!tX&6!uL%Df0!t&'H!t&&H!t&&!s}%g008[!u1+I!sH$9Q1>!w4$Q19f6O2S1J!s>'!t&$7O2S1KO2pB1000!s+%S1L!tV'>O2S1Mg009CS1Ng009_Q1>f8f1O3pB0000i212Ha!tO$1S1OQ1MQ1N!se'!t1$!x-$!t-+!sM$P!w7%:CS1Qg00:cS1RO1g00;OS1SQ!s3'oS1TQ10f1O2S1Ug00<MS1VQ10!sE$<kS1Wg00=OS1X!s;'>:S1Yg00>YS1ZQ1Zg00?9S1[g00?YS1\Q!sQ&Q1YQ!sG$Q!sB$@=S1]!sB;aS1^!u#%ALS1_!wp$3!yc%2S1`g00AoS1ag00BVS1b!sF$4O2S1cO4g00C9S1dO7S1eQ!t29Q!t,$Q1cQ1aQ!t-&8O2S1fO4Q1dO7O7g00CYS1gQ1Z!u]$D;S1h!sr9!t1Ag00D_S1iQ1`!t'&Q!soYQ1i!tz'!y;$j!sul3Q15!}a+kO2!t#o7O1S1l!szq5!#3a-mO1S1n!t/q6!v//oO1S1p!u8t!t/,qO1S1r!u8t!w@$sO1S1t!t&-!skF!{k,!s$28g00EF!sg,[O2S1ug00Ehf0f2g00FZg00G4S1vg00GTS1wO2g00H4S1xQ!s;$HNf0!#:,$wO3dg00I:!tI$9f1O3O4S1yi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125!sr$!#7{$!#37$f0O2S1zQ12f!~C%O2S1{g00IYS1|Q1xQ10f1!#3e'3Q!s;/>!s62k!s62l!s62n!s62p!s62r!s62tO3!s3,8O3!#;j$!s$,!#7j,5f0f8f5O2i267__arith!uw$6i276__sat0!s6$7i28!s6%1!s6$8!t@,5!u]75!u]25!u]25!u]25!u]25!u]25!u]25!u]/5!u]8!sS,6!tp76!tp26!tp26!tp26!tp26!tp26!tp26!tp/6!tp6!#>e26Q1KO2Q1DQ1@!||'!s%;5!s+-6!~W'!s>/!sA2!s5%qO1!s$ES1}O1S1~O1S20O1S21O1S22O1S23O1S24O1S25O1S26!sU$27!u-$f5O2O2S28!#@a$28Q27O2O!|-$!uy$7!wK/?!#3X&4O1!s1${!v++f8O2S29Q1;f8!#?`%1O2S2:!vR7:!sH&!tI$;!v\+27Q2;O2S2<f9!te%=!te&=!te&i293Hrm!{k$9i2:3Hsh!s3$:i2;2sh!~V$;!~S1!#>l+!s;0!t~$>!tj-f7O2S2?Q1;f7!tn%!s`,S2@O!#F/$J3S2Af9!u$$!sG0B!sE%TS2C!vY%Q2BQ19O3S2DO1S2E!vo&:!uz$D!sD$@f:Q2B!t$'mS2F!s7+O3!~N%g00KMS2G!s?&!#Dl%2BO2S2H!vv,2Ff;!s<&I!vR&I!sp&!sn+L4S2J!sM&!sH$!tn$2S2K!sn$!s7$2Ff<!sn&L!vO%2L!sL$!sn/[S2M!sM&Q2D!ud&1@f=!t%&9!u3-MAS2N!s@'!sS+2Ff>!s9$f>!sR'Q1@!s:&!sG&?!s3,A!y1$!sh$!ve&Q27!vf/!sF'S2OO2Q2F!s6,P!vi,Q2G!sn,!vZ/P!v-&P!vP0Q2J!sU,!vA/P!v7&P!v70Q2M!sU,!u^+O!v+-Q2N!sH6PQ27!sH,O!s:&10!s%5g00MgS2QQ1Rg00NGS2Rg00O3S2S!sD%O\S2T!s1%PES2UQ!s%:g00PdS2V!~g%WO1S2XO1S2Y!s7%ZO1S2[O1S2\O1S2]O2S2^Q!t$$Q2\O2S2_O3S2`g00QCS2aQ!tN'QoS2b!s1%RXS2c!u,$lO2S2dQ!s?$!sk'VO2S2e!s4'WO2S2fO3S2gO3!ss%!sU'!s^+S!sd-!u<%]O1O1!|G$SAS2h!tE%SjS2i!s1%TK!}Q+jQ2^O3O3S2kg00TiS2l!so$e!t;1!t_+ZO2S2mO3S2n!sB'!uB%3Q26O1O2Q2mO3!sx%oO3!u'3kQ2kO3S2p!s=1!si%>O2!sN-!uM/[!s~&S2q!t%%r!v&:k!v#-V!uX%sO3S2t!tW3!t@%tO2S2uQ!w`'UR!s-%V;!sD$4g00V\!sU$iQ!#8++O2Q14!s9'9O2O4O3O2S2vQ!uh7!ti+vQ2qO3S2w!sH?!u3%XO2S2xO3S2yO3!sD'u!sM-!uJ$z!w-%!s$/g00W=S2{O2O2Q!{t$Q2RQ2`Q!zH'!wz3!#<>/!s%5!#<n:!#=74!sJ8!#=F4!#=p=!sw5!sh55Q1oO1S2|O1S2}O1S2~O1!s$MS30O1S3!s0$2!sUE!s$?S33!s/$2S34!|3-!xo6!w1'!sW$!{G/eO3S35!sU;!uz3!v-26!vp=!s;26!sD93!uYD!s$AS36!s/$2S37!uK-xO3S38!uK2!sH0fO3S39!umZ5!uR:!v,5!y}:30!uOC!s$1S3:O1S3;!s2%<!s,%=O1S3>O1S3?O1S3@!sQ$2S3A!uD'!uP%_Q2h!s/$j!#5k%S3B!y9A@!sn%C!vV'B!#3:$3D!vo3!sH/x!sw4!tW,q!#32$3EO3S3F!sK1!zv+!#3~'YO2O3S3G!tn<6!tn%H!s?'x!x=&I!x=W!s%A!{D8!xg1!}zc!uC%J!uC-!vJ$K!vl3!ue+f!ue&L!#7<'!sd,f!sd&M!#7<4!s$'Q!#7?%1QQ1RO1!s9$!#b2+WiS3N!sz$!s+$!#b>$4O2f2!s2&6O2O4f1!sF05O2f3g00XGQ10O1O4O4S3OQ!#bi%Q1W!#Wl8W!#Y/U!#Y%$9O2S3Pg00XeS3Qg00YLS3R!sA$jQ1`O3S3S!#Xe%S3TQ!#aN%Q!#ce8!t@A3PQ1aQ!#c<%oO2S3U!t$+V!saBUQ3QQ!tX+O7O8!tY,!v2Og00YoS3!vNV3SQ1iQ3P!tQ'6S3X!tR,!w0E27O2S3YQ1ig00ZSS3Z!s|$R!t&'!v5%!#`m%2S3[O3Q3UO3!t>'!ugZQ!w{omO2S3\!w{+]!saB\!w{jQ!w0L!tu%!w0$^!wu$!w'2cO3Q3\!vsO!vQc5!x?+_!vV+`!sfB_!vV2!ts}3^!#dNG3^!t`$Y!t`6!tI]!wa$1c!wd'[Q3_!#<B$a!tbIa!tb2O8S3bO8!s$'Q1uQ1y!#dz$!#dn$!#de$!#d]$i2<4__x!#t}$<i2=4__x3!s4$=i2>4__x!sP%>i2?4__x5!s4$?i2@4__x6!s4$@!u8$!s%1!#Ss%JQ1;f6!#Sj%S3c!#RR&Dg00[6S3d!#uV%3e!#U:4f3O2f7!#Tz-!sz$!#ZM&!#Tf/!sf'f!se-4O2f8!se-3c!se$!#]F%!#\K$!#]<-f6Q1Df7!#v<$S3f!#Ux$3f!sQ&!tx'g!s/%!s+>125!s+$<!s+$=!s+$>!s+$?!s+$@f0f1f8fHfGf2f9f6f7f=f>f?fEO<!#fR&A2r!#fN$Ai2B2q!s2%Bi2C2H8!s2$Ci2D2H7!s2$Di2E2H6!s2$Ei2F2H5!s2$Fi2G2H4!s2$Gi2H1r!s1$Hi2I1q!s1$Ii2J2H!y&%Ji2K2H!y<%Ki2L2H!#gh$Li2M2H!tP%Mi2N1H!s1$N!#`q29Q2@O!#`g-@!wH&2S3h!vl&h!vl&e!yP$9!s+$:f8f0f5f3O8!s6$Nf!{Q$|!xA,!#f}/7!#f}17!#f}17!#f}17!#f}17!#f}17!#f}-7!#f}7!sQ'8!tY28!tY28!tY28!tY28!tY28!tY28!tY/8!tY4!w73!#eL&9O2S3i!wA/3i!|J&2S3j!wA&j!#ff29!uD&!#fa$>!s+$!#f\,:!s^$f:Q!#fO8<Q!#fE&2<f;!t9%k!t9&k!|B,!xS$112:!#e~8!$%a&>Q!$,L-Q19f9!tM%!$$b%!#{:$3l!sJ$2Af;!#ed%2BO2S3mO2Q!#eZ'3m!#eZ$3nO1S3o!uc&<!~w&3m!u3%3m!sq%F!s2+!#aj,!s:&!#eP%3mO2S3p!#eP/=!s<&q!uh&q!sk&!#a~'!sH&!sC$m!#E6%r!#b0%3m!#d<$!si%s!uy%3s!#b:2!sH&Q3n!uP&1@f?!s|&!#b@-!s;'!sN+2Ff@!s9$f@!#eA-!s:%!sG&A!s3,A!yH$!sh$!vL&!#7,+!vM$!sF'S3t!#eA'!s6%u!#eA3!sn%!vK-3u!u|&u!vA3!sU,!v7-!sU%2Q3u!#eA6!u^13t!#eA4!sH2u!#eA-3t!s:&!#:N410!#\F?uQ!#c/4!#]O'kQ!#b;2!#az45!#az03vO!#R;,!#al'r!t04t!#Q8DsO1S3wO1S3xO1S3y!#BE$z!#Rd+!t;1!sm13w!sU%{Q!#`O33{Q!#`6,3zQ!#`$6Q!#_{Q!#Wn1!#RZ3!#R{86!sb46!sP4!s\>!t'56!s2=!sb/mO1S3|!#SvE!s$`S3}!sA:2S3~!vd'e!x6@1!#VJ15!s84!uc;!s+>!vh5!sn8!vV5!s25!s52!#z~G!s$3S4!#]{Q!s$82Q!#b{U!vs5!u}8!v$2!s5/5Q!u4f2S41Q!#be341Q!#bW<3?!s^%!#ex&3B!~nA=!sU%3Q!#`'34!#ky'q!#[v$44!sH32Q3EO3S45!#3O0~Q!#_b<!w05!{t1S4!#`'$47Q!#_uB!sP$!vE&8Q!#^-347Q!#]x,48Q!#]jYQ!#\wx3PQ3QQ!#\b'3SO3S49!#S3&4:!#PzB!#\&H!sx+!#W,^!uTV49!#[}24;!#WsH3Y!#Wh249Q!#[]k!vvF!#Z}G!vvg!v0L^!v06!#Zrk!#Z5H!uf-!t6+!#VuL!#Vm$!#Ve$!#V]$!#VU$!#VM;!#E#%!#VM%!#Dv$S4<!#C^&nQ!#VH'4=!#FA4!#VH3!su%!#VH&!#Em/!sf'f!se-!#VH24<Q!#U]mJfI!#U]1G!#U]&!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#TF$I!s+$J!s+$K!s+$L!s+$M!s+$!#Td3;Q3lO!#PI-lO2f:!w#%>!#I1$4>!#Td7:f0f7f5!#Td89!#Ry19!#Ry19!#Ry19!#Ry19!#Ry19!#Ry-9!#Ry5!sO':!tG2:!tG2:!tG2:!tG2:!tG2:!tG/:!tG2!vk3!$:D&;O2S4?!vu/4?O2!$:A%4@!vu&@!#T@2;!u2&!#T@$k!s+$!#T@,<!s^$f<!#T@9>!#T@-=!t9%A!t9&A!#T@Kk!#N>$1k!#T@3!t'$;f;!#T@&kO2S4BO!#T@%=!#T@%3mO2S4C!#T@-4C!#T@$4DO1S4!$:t&>!|o&4!u3&4C!sq%F!s2+!#T@-!s:%!#T@%4CO2S4F!#T@/?!s<&G!uh&G!sk&!#P}'!sH&!sC$!t_$2S4!#c+$!s7$2Ff@!si&I!uy%4I!#T@3!sH%Q4!$:`,A!s|&!#T@/A!sN22FfB!s9$fB!#T@-!s:%!sG&C!s3,A!yH$!sh$!$:[3!vM$!sF'S4J!#T@'!s6%K!#T@3!sn%!vK-4K!u|&K!vA3!sU,!v7-!sU%2Q4K!#T@6!u^14J!#T@4!sH2K!#T@-4J!s:&1!#T@Q3{!#T@43{!#DF&!#T@F4!#T@04LO!#T@D3{!#T@F3yO1S4MO1S4NO1S4O!#Ei$P!sW'vQ!t;1!t%%z!#T05z!#T0-4P!#T0j!#L?1!#N]1!sG/!#L<76!s_:!sn55!sn4!tCD!s/26Q1o!#J%+QO1!s$}S4R!sA:2S4S!vi'e!x'7!#T52!uq56!s%-!u}8!w3A!wc;!sz;!tC56!sV4!s+$!#X+VS4T!sKE!s$H!#T:T5!uOC!sP/!u|>5Q!u;h2S4U!#T?5U!#T?>>!s^%V!~C'B!yh@3<!sU%W!#T?5WQ!#T14V!#T1%X!s=1S!#T1G5Q!{j,S4Y!tH%ZQ!$4vE!sS$!v2+[!#T+5Z!#T+/[!#T+~!#T+d49O3S4!$'i'4]!#T+i\!#T+~!#T+=\!#T+3^!#T+[\!#T+m]!#T+i!vvf!v0L!#T+4\!#T+~!#T+7\!#T+~!#T+3!#Dk%!#T+%!#Db$S4_!#CJ&D!#T+,`!#F,4!#T+3!su%!#T+&!#EY/!sf'f!se-!#T+3_!#T+nLfK!#T+1I!#T+~!#T+2=Q4BO!#P5-BO2f<!w#%a!#Hu%a!#T+7<f0f9f7!#T+8;!#RS1;!#RS1;!#RS1;!#RS1;!#RS-;!#RS3!sM'<!t52<!t52<!t52<!t52<!t5/<!t50!vG3<!#S`%=O2S4b!vQ0bO2!$#g%4c!vQ&c!#S`2=!tx&!#S`$l!s+$!#S`,!#X7$f>!#S`9@!#S`-?!t9%d!t9&d!#S`Kl!#M^$1l!#S`3!$i&$f=!#S`&lO2S4eO!#S`%?!#S`%!#OG$f!#S`/f!#S`%gO1S4h!uc&@!|K'f!u3%4f!sq%F!s2+!#S`-!s:%!#S`&fO2S4i!#S`/A!s<&!$+w%4j!sk&!#PE'!sH&!sC$f!#S`%k!#PO&f!#R[%!si$!uy&4l!#S`3!sH%Q4g!uP&1@fC!s|&!#S`/C!sN22FfD!s9$fD!#S`-!s:%!sG&E!s3,!#S`$!sh$!vL&!#4Y,f!yh'!tz$m!#S`+!s6$n!#S`4!sn$!vK-4n!u|&n!vA3!sU,!v7-!sU%2Q4n!#S`7!u^04m!#S`5!sH1n!#S`/m!s:&1!#S`Q!#EP+x!#CS$o!#Sp44o!sS'!#SpF3!#Sp1pO!#SpD4o!#SpF4OO1S4q!#F,$r!t}%s!sT'vQ!t81!sj14N!sU%t!#S}44t!#S}/s!#S}m!#Nh7!#O@7!s/2!sP2!#Od:!s;2!sY25!sh4!#M;<2|O1S4u!#J++vO1!s${S4w!sA:2S4x!vl'e!x>@!u;0!uY85!s8:!vF/!s556!sY:!sA2!vd:1!w&55Q!#WmHS4y!sKE!s$R!#SvQ5!u34!s%M!vG5!sA-!uQp2S4z!#T25z!#T24!$$P'3B!yb@3;!s}%{!#Sz5{!#Sz53!#Sz%|!s=1x!#SzA5Q!{^%S4}!t>%~Q!$ahH4!$%X-2S50!#Su5~!#Su-50!#Su~!#Sue\O3S51!#Su&52!#Suh!sx+!#Su~!#Su551!#Su253!#SuZ51!#Sul!vvF!#SuG!vvg!v0L^!v06!#Su~!#Su5!uf-!#Su~!#Su'i!#Su/fO2O2S54!#C_&g!#Su+55!#FB4!#Su4i!#Su/!#En-!sf'!#Su+f!#Su354!#SunNfM!#Su1K!#Su~!#Su2?Q4eO!#PJ-eO2f>!w#%6!#I2$56!#Su7>f0f;f9!#Su8=!#RV1=!#RV1=!#RV1=!#RV-=!#RV1!sK'>!s{2>!s{2>!s{2>!s{/>!s{-!u{3>!#SQ%?O2S57!v,/57O2!#~x%5!%=5%5!%=53?!tf&!#SQ$!#K#$!#SQ,!$$k$f@!#SQ9B!#SQ-A!t9%!$TY$Q59!#SQK!#MO%1n!#SQ3?!tM%?!#SQ&nO2S5!tX%2AfA!#SQ&fO2S5;!#SQ-5;!#SQ$5<O1S5!$1|&B!|#&5;!u3%5;!sq%F!s2+!#SQ-!s:%!#SQ%5;O2S5>!#SQ/C!s<&!tt%Q5?!sk&!#P6'!sH&!sC$!t_$2S5@!#P@%5;!#RL$!si%A!uy%5A!#SQ3!sH%Q5<!uP&1@fE!s|&!#SQ/E!sN22FfF!s9$fF!#SQ-!s:%!sG&G!s3,A!yH$!sh$!$623!vM$!sF'S5B!#SQ'!s6%C!#SQ3!sn%!vK-5!$'1%5C!vA3!sU,!v7-!sU%2Q5C!#SQ6!u^15B!#SQ4!sH2C!#SQ-5B!s:&1!#SQQ3z!$$35!$S_'!#SAF2!#SA05DO!$$3Ez!#SAGrO1O1S5EO1S5F!#Dv$G!sT'vQ!t81!sj14q!sU%H!#SA45H!#SA-5G!#SAp!#Jx:!#Nq4!s/86!st=!t1>!#L47!t-5!s_1!#S?+O1S5IO1!s${S5J!sC<2S5K!vn'e!x@@16!u=4!v#26!sJ=!w+85!se4!vcD!vo;!sV1!#W-LS5L!sKE!s$N!#SCc!yB86!sM:!vh4!uDj2S5M!#S445M!#S4@!yS?3:!s}%NQ3DO3S5O!t$1NQ44O3S5P!s=&!#S+15K!#S+>5Q5JO1S5Q!t1%RQ!%5iK5Q!um3S!#S+45R!#S+/S!#S+~!#S+d51O3S5T!#S+'U!#S+iT!#S+~!#S+=T!#S+3V!#S+[T!#S+mU!#S+i!vvf!v0L!#S+4T!#S+~!#S+7T!#S+~!#S+3!#D[%!#S+%!#DR$S5W!#C:&<!#S+,X!#Eu4!#S+3!su%!#S+&!#EI/!sf'f!se-!#S+3W!#S+nPfO!#S+1M!#S+~!#S+2AQ5:O!#O}-:O2f@!w#%Y!#He%Y!#S+7@f0f=f;!#S+8?!#Qw1?!#Qw1?!#Qw-?!#Qw/!sI'@!si2@!si2@!si/@!si+!uW3@!#R`%AO2S5Z!ua0ZO2!#}x%5[!ua&[!#R`2A!tT&!#R`$p!s+$!#R`,!%cr$fB!#R`9D!#R`-!$/r$5\!t9&\!#R`Kp!#L^$1p!#R`3!$Ta$fA!#R`&pO2S5]!#H@$AfC!#R`%!#NG$^!#R`/^!#R`%_O1S5!$0X&D!{['^!u3%5^!sq%F!s2+!#R`-!s:%!#R`&^O2S5a!#R`/E!s<&b!uh&b!sk&!#OE'!sH&!sC$^!#R`%c!#OO&^!#Q[%!si$d!uy%5d!#R`3!sH%Q5_!uP&1@fG!s|&!#R`/G!sN22FfH!s9$fH!#R`-!s:%!sG&I!s3,!#R`$!sh$!$4f3!vM$!sF'S5e!#R`+!s6$f!#R`4!sn$!vK-5!$&1%5f!vA3!sU,!v7-!sU%2Q5f!#R`7!u^05e!#R`5!sH1f!#R`/e!s:&1!#R`Q!#PB+M!#Bc$g!#Rp45g!sS'!#RpF1!#Rp1hO!#RpD5g!#RpF5FO1S5iO1O1S5j!t}%k!sT'vQ!t81!#GH$s!#~{5s!#R`/k!#R`v!#Ja1!#JI1!#Mp46!#Jp8!sA9!s;5!s>5!sY86!s/4!s+$2!%$'3S5l!s93!s$iS5m!sG@2S5!yg+e!x?7!w;6!u^>5!v6@6!sk1!vE;!sq8!sM2!sk25!s;1!s+$!#VbHS5o!sKE!s$V!$T6c5!s+1!vr55!sn:!sV1!uUp2S5p!#S05p!#S05!$T:,!yl0!#Rj'!#R\+!$S^05n!#R\AmO1S5!#_V%rQ!%aGN5q!uF5s!#Ra5r!#Ra/s!#Ra~!#RaeTO3S5t!#Ra'u!#Rait!#Ra~!#Ra=t!#Ra3v!#Ra[t!#Ramu!#Rai!vvf!v0L!#Ra4t!#Ra~!#Ra7t!#Ra~!#Ra4a!#Ra/^!#Jj$w!#C;&_!#Ra,x!#Ev4!#Ra4a!#Ra/!#EJ-!sf'!#Ra+^!#Ra4w!#RanRfQ!#Ra1O!#Ra~!#Ra2CQ5]O!#O~-]O2f!%\4$5y!#Hf%y!#Ra7Bf0f?f=!#Ra8A!#Qf1A!#Qf-A!#Qf,!sG'B!sW2B!sW/B!sW&!u33B!#R=%CO2S5z!u=0zO2!#|d&{!u=&{!#R=2C!tB&!#R=$r!s+$!#R=,D!s^$fD!#R=9F!#R=-E!t9%|!t9&|!#R=Kr!#L;$1r!#R=3!#xf$fC!#R=&rO2S5}!#Gu$AfE!#R=&^O2S5~!#R=/~!#R=$60O1S61!uc&F!{7'~!#{2%~!sq%F!s2+!#R=-!s:%!#R=&~O2S62!#R=/G!s<&!w\$;Q63!sk&!#Nz'!sH&!v,$!t_$2S64!#O+&~!#Q8%!si$5!uy%65!#R=3!sH%Q60!#R=+I!s|&!#R=/I!sN22FfJ!s9$fJ!#R=-!s:%!sG&K!s3,!#R=$!sh$1!#3E3~!yh'!tz$6!#R=+!s6$7!#R=4!sn$!vK-67!vA&7!vA3!sU,!v7-!sU%2Q67!#R=7!u^066!#R=5!sH17!#R=-66!s:&1!#R=Q4t!$R:5t!#Bz&!#R,F0!#R,068O!#R,D4t!#R,Gj!#C~$S69O1O2S6:!sQ'vQ!t51!sg15E!sU%;!#R:46;!#R:-6:!#R:~!s%,!#MPF!#Jp7!#K#4!t$5!sS>!#KZ4!tX86Q2~O1S6<!#H7&S6=!#HH1!s$pS6>!sKD2S6?!w2'e!x\@1!v18!#NA=5!v71!vL>!vC1!t1E!s_5!s57!#V:DS6@!sIC!s$\!%Tkc!ud/!v05!sY5!v&2!s2-!u\r2S6A!#RL46A!#RL5!%Ty,!yq0!#RL5!%T706?!#RL@6>O1S6B!t\%CQ!&4mQ!s_$!uK4D!#RQ46C!#RQ-6D!#RQ~!#RQetO3S6E!#RQ&6F!#RQh!sx+!#RQ~!#RQ56E!#RQ26G!#RQZ6E!#RQl!vvF!#RQG!vvg!v0L^!v06!#RQ~!#RQ5!uf-!#RQ~!#RQ&!#Dp%!#RQ&~O2O2S6H!#CO&0!#RQ+6I!#F24!#RQ3!su%!#RQ'!#E^-!sf'!#RQ+~!#RQ36H!#RQnTfS!#RQ1Q!#RQ~!#RQ2EQ5}O!#P:-}O2fD!w#%J!#Hz%J!#RQ7Df0fAf?!#RQ8C!#Qh-C!#Qh'!sE'D!sE/D!sE$!tg3D!#R,%EO2S6K!tq/6KO2!#|1%6L!tq&L!#R,2E!t0&!#R,$t!s+$!#R,,!'&T$fF!#R,9H!#R,-G!t9%M!t9&M!#R,;S6N!#R02t!#L-$1t!#R03!uN$OQ1;fE!#R3&tO2S6P!#Gn$AfG!#R3&~O2S6Q!#R3-6Q!#R3%RO1S6S!ui&H!zq&6Q!u9%6Q!sq%F!s2+!#R3-!s:%!#R3%6QO2S6T!#R3/I!s<&U!un&U!sk&!#Np'!sH&!sC$Q!#R3%V!#Nz%6Q!#Q-$!si%W!#O+%W!#R33!sH%Q6R!#R3+K!s|&!#R3/K!sN22FfL!s9$fL!#R3-!s:%!sG&M!s3,A!yN$!sh$S!#3#2!vM$!sF'S6X!#R3'!s6%Y!#R33!sn%!vK-6!$/E%6Y!vA3!sU,!v7-!sU%2Q6Y!#R36!u^16X!#R34!sH2Y!#R3/X!s:&1!#R3RP!#R35!%PK'!#R3E1~!#R31ZO!#R3EP!#R3F69!#C`$S6[!#Ce$\!sQ'vQ!t51!sg15i!sU%]!#R35]!#R3/\!#R3~!#R3+!s%+5!s/75!s/:!s_2!#Jt:!s8A!sA/!#K$4!tX16<O1S6^!#H#2S6_!#H:3!s$fS6`!sKE!x7%a!w<'e!xf@1!w:;5!ul4!wL5!s//!vY5!sY5!t->!t=8!wd26!sn6!#VIDS6b!sIC!s$f!#RVW6!uk=5!uk=!sJ/!s82!sq4!urz2S6c!#Rj5c!#Rj4!&a#-!zF0!#Rj4!sW+3E!t#3a!#RuA`O1S6d!tg%eQ!&`dT!sb$!u[6f!#Rz5e!#Rz/f!#Rz~!#Rzd6EO3S6g!#Rz'h!#Rzig!#Rz~!#Rz=g!#Rz3i!#Rz[g!#Rzmh!#Rzi!vvf!v0L!#Rz4g!#Rz~!#Rz7g!#Rz~!#Rz4T!#Rz-!#EV$S6j!#D>&R!#Rz,k!#Fy4!#Rz4T!#Rz-!#FM/!sf'f!se-!#Rz3j!#RznVfU!#Rz1SO<S6l!vO$!#R}~!#R}'GQ6PO!#Q2-PO2fF!w&%!&M?%6m!#R}7Ff0fCfA!#R}0!#QQ&8!#QQ+8Q!#PD$2>!tG$8!#P7,!#P,18O2S6n!#P,2!#Kl$o!#P,/o!#P,%pO1S6q!#P,2o!#P,%o!#P,,o!#P,5o!#P,+oO2S6r!#P,2!s<$s!u|&s!sk&!#Lj'!sH&!sC$o!#P,%t!#Lt&o!#P,%!si$!&MS%6u!#P,6oO2Q6p!#P,/o!#P,6!sN0!#P,$o!#P,5o!#P,-o!#P,/!sh$q!|24o!xi'!tz$v!#P,+!s6$w!#P,4!sn$!vK-6w!u|&w!vA3!sU,!v7-!sU%2Q6w!#P,7!u^06v!#P,5!sH1w!#P,/v!s:&1!#P,Q5H!$NA5!&w1'!#P,F}!#P,1!&{o/!$NA:H!#P,G[!#@m-y!sN'vQ6!&|{45k!$yu5k!#Or/y!#Or~!#Or5!s%2!#Fs4!#Je7!sJ/!#G`-!#K:@!t$56!t$7!#Hw15Q!#Os4!s$yS6z!sKE!s$&2S6!&&Y'e!xZ7!wVN5!vN:!v{56!sJ4!wA2!w2;!s_55!sb:!w>/!#Sx=S6!&U:~!s$,!#OlZ!ug2!w%;!sM86!sY:!vB-!utz2S6}!#Ol5}!#Ol5!'1N&3B!z<1!#Ol4!'1c16{!#OaAzO1S6~!t\$70Q!'1GW6!'<:82S71!#Of470!#Of-71!#Of~!#OfegO3S7!'`k&S73!#Ofh!sx+!#Of~!#Of572!#Of274!#OfZ72!#Ofl!vvF!#OfG!vvg!v0L^!v06!#Of~!#Of5!uf-!#Of~!#Of'r!#Of/oO2O2S75!#Cw&p!#Of+76!#FZ4!#Of4r!#Of/!#F--!sf'!#Of+o!#Of375!#OfgQ!#OJ~!#OJ5n!#OJ/n!#OJ'7!$EE%77!#OJJn2001000010211000!s'$!sF~!sF51!sF~!sF:i2O1!w`%O!v|1B!vu$Gf3!vm%!%OE%78!+#7%eQ!+$^$5O2g00[SS79!s5$Q1IQ1LQ1OQ1Pp-!{Q%!#9e$!#9a'1U!#9aC!}|91eg00\<!sB7f3O6!'56-!#:3A1aQ1c!#3[,!'3z@P4__p!'qg$!uJ+1Q1zf1!#OV$19f1!|z'!|2-Pf0Q12!'&6$2f8f5O!s~%!|%%!'/p$8S7:O3O6Q1Ef4f5O2Q79f4f5Q!s=%!zr%i2Q2Hw!s2$Q!z~%i2R2rm!s2$Ri2S1!sC%S!s+$;o").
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
    ltac2:(KReplay.run1z (kr_t_FmtFpRun ()) [] "#+gVp%1p%2p%3p%4p%5p%6p%7p%8p'2g00\`S10g000iS11g001ES12g002mS13g001cS14O1O1S15g005iS16Q15p,2shO2S17O2S18Q11Q17Q12Q13!s%=!sn&9!s,%:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O2S1Ag00];S1BQ15!t'$4O1!tH$g00FZS1Cg0000S1Dg00]bS1Ep,3bigp,1aO2S1FO2g00H4S1GQ1Dp,1vQ1FO3S1HeS1IQ1Hg00:CS1Jg00:cS1KO1g00;OS1LQ!s3&XGS1MQ1D!s3$<MS1N!s3'@=S1Og00=OS1P!s;'>:S1Qg00>YS1RQ1Rg00?9S1Sg00@aS1TQ!ty$ALS1U!s1%3RS1VO2S1Wg00XeS1XQ!sA$Q15O2S1YO4g00C9S1ZO7g00EFQ!t;&Q1SO2S1[g00Ehf0f2Q!v+$G4S1\g00GTS1]O2Q1GQ!s6$HNf0f2O2Q1]O3dg00I:!t4$Vf1O3O4S1^i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g0040S1_Q1V!tz&`f0i237__arith!sL$3i245heq_v!s5$4S1aQ!w?$p-0!tM$J!w-$Q!w6,;oS1bQ1Df1O2S1cQ!w6,<kS1d!ut,QQ!w#$Q!vz$?YS1e!sB7Q1O!s=9T!tM$!w0%!yn%O2S1fg00AoS1gg00BVS1h!sF$4O2S1iO4Q1ZO7S1jg00\<S1k!t$7f3O6S1lO7S1mg00CYS1nQ1RO1Q1jO8Q1[Q1^!w$%!vt%!vk%i254__x1pB0125i264__p!s4%6!vI%g000NS1o!|w$!u#%f0O2S1p!vH%q!s?/!s8$rpB1000pB1125!s+$6f0Q1!|N%Q!~B%HS1sQ!}F'tO2S1u!sE$p,3HshO3S1!x#%3!x,%O5Q!}A$!si&tQ!x=AQ!x-,Q!x%9Q!w|;l!x#BiQ1g!x,'tO2!wb+wO7Q!w7+w!w7=!w/%!w#/Q1of1Q11f0!sx%2Q11f1!s2$!vg:!#4?/O2!vW0!vT1O4Q1oQ18Q1AO2g006FS1x!xC%6dS1yg004LS1zQ17O2!tZ$pi271z!tn$7S1{g00_?Q!sG$!tD'Q!#4o&8[S1|!#78-}Q1`!tm$V!s9&Q!}\&7O2S1~!uD+000S2!u?%!}y&21g009CS!~<$9_S23!s~'f1O3pB0000i282Ha!th$8S24Q21Q22!sk'7!vK08S25!y0t!y,@Y!y,$!}a'Q!}>$26!y$,!sc@WQ1X!sc,S27!yUIS28!yX+!u~$5f0O2!}:$29!wA%!s3%:!y^5S2;f0Q1AQ17f4!yL'i296__sat!s6%9i2:!s6%4!s6$:!yl%Q1~e!xr%Q1}Q20Q24Q!w5v!}?O@O2S2<!v^&!}?/!sh>g00YLS2=!ss'fO3!sx-!#?5@s!s+-!s/%s!s>1!sA2!s>/!#?q$2>O1S2?O1!s$WS2!ug$A!ug'!#3sY@!#3s%g007^S2Bf!#3_'O2Q2@!#4,:8!yJ0!y@%!y611Q2B!#37,O2Q1zO2eO5g008;S2CQ1z!#3;&2Dg00[SS2E!s;'!yrom!}8M!}u-S2F!vrQ!#;J$!||&G!vU5Q!#:l/!vL&S2H!vO%S2IO3O6!#8#,Q2DO2Q1xg00_kg00`MS2JQ2J!uq$!u9$DO2S2K!s-&LO1S2Mg00`mS2NQ2L!s%$JQ!sG$Q1\f0!sb1Q1\f1g00bLS2Of0p,1zO2S2Pi2;1yi2<2y1i2=1dn200112;00012012<12=i2>1si2?2y0!sE&>!sE';12?!v6$>g00biS2Q!xS%1g00dUS2Rg00f5S2S!tg&2S!tb-!#Gf,4Q1VO4S2TO5S2UQ!uP$fUS2V!sU,!s-&2V!uD$!#5W$GQ2Mf2g00foS2W!uy$!t88f1!ug$4f0O4S2XO2S2YO3g00gQS2ZQ2XO1S2[O2i2@1c!uF$@O2i2A1b!s3$AO2i2B1o!s3$Bg00i7!w8JQ2Pi2C1pi2D1l!v[&C!v['D12=S2\i2E2z!vx4C12ES2]!v{%S2^Q!vy+Q2LQ1oQ2Zf0O1!tP+p-0!tP3p-0!~W&!x]%!tN9_!tH7O2S2`!tJ%!u]1D!u]5D!yo$j\S2ap,1zf0O2S2b!t;9c!t;7!t662`!#Jk$!w#01Q2\!sf7Q1]O3!x~$oQ2Z!vG'f2O2S2d!vA1Q2dQ!uh;!#<A&V!ue/!sW$!u+8S2e!#@|$2e!v>02!sV:O2O2!#6^,00!wv$K!vl4!u<'!{/&f1!zs%fO1Q2_O2S2g!v9,!z+12Q2P!w=7!v>9!t0,3f2O4O2S2h!vK3h!vKSh!vK<i!vK&i!yU53Q!yE9!vP5pB1127f0!vP@!~Y22f1!~W'jO!{u$!~k%!y5$k!sbA!v8$f1O4S2lO1S2mQ11f2!#6;&n!wO'Of3!s:%!w0B!t+25f4O4f3O4S2oO2S2p!wE3p!wESp!wE<q!wE&qQ!}\&4!v|%!v~'f0!u#$oO1Q1og00k9S2rf6!s5$!u]$Dg00lVS2sQ1Df6O2Q12Q1=O1S2t!ui%!#7?/!tl&!~j%uQ1_f0Q17!w:%v!sv%f5Q2BQ2D!sJ%wO3O2i2F2rm!~m$F!uZ'p,1af5!s4&Dg00IYS2x!sx$!#Yp%2yQ11f6f0!#@j$G!tR$Ef8f1O2Q!#ZD&!#=>$zO3!ue%i2G1i!yd$G!uW+f5!sw$3!tm+1VO3S2{!sX%Q1_!tY0!t5'7!tT%Q2Cp,1v!#@q'|!sn'Q2|!so&}!t8,7g007AS2~p,1a!#Uj,30O3!#Sb-7O2S31!tO+Q30f7O2!#>t-1Ef9Q30!x7,!s-5!s$'!vD$!zz&32!zz,7!zzW9f8O4f7O4S33O2S34!zz234!zzR34!zz;3!w9$_Q35!zz'8!zz1!{$,rf8!zp-Q!zk%9O2Q!zc7!zG+8Q!z=%!z768!z7'Q2xQ!z#%9!z#3;!z#$!yr,!ym38!ym08!x|%36!ym18!ym2:!ym'|O3Q!yQ/:Q!y;3:O2S37!y;0:!y;4<!y;L!v[1:!v[C9!v[=9!v[5:!v[3<!v[B9!v[09!v[&8!v[19!v[2;!v[;;!v[4;!uy'!vX&;!vX4=!vXH!uS$!|W'!|h';!|hW=f<O4f;O4O2S39!|e39!|eS9!|e<:!|e&:!|e'<!|e:!x~/<!x~C<!x~=<!x~5=!x~3?!x~B<!x~0<!x~$!x{1<!x{2>!x{;>!x{4>!x{2>O2S3;!x~2@!x~J!v>:=!v>==!v>5>!v>3@!v>B=!v>0=!v>6=!v>2?!v>;?!v>4?!v>2?!|;4A!v;F!uN$!|93?!|9WAf@O4f?!|9%<!|93<!|9S<!|9<=!|9&=!|9'@!|9:!xa8?!xa3!sL8@!sL0!y,-A!y,5B!y,3D!y,BA!y,0A!y,6A!y,2C!y,;C!y,4C!y,2C!y,4E!y,JB!y,3C!y,WEfDO4fC!y,%>!y,3>!y,S>!y,<?!y,&?!y,'D!y,7!y3+!x_2B!x_&!uN'GQ1_f1!#GM%!w3+!#GJ$1O2!uw&!y&%E!y&5F!y&3H!y&BE!y&0E!y&6E!y&2G!y&;G!y&4G!y&2G!y&4I!y&JF!y&3G!y&WIfHO4fG!y&%@!y&3@!y&S@!y&<A!y&&A!y&'H!y&A!#M@&3O2S3BQ1_f3!xq1F!xq&4!xq2H!xq5I!xq3K!xqBH!xq0H!xq6H!xq2J!xq;J!xq4J!xq2J!xq4L!xqH!uh+I!uh5J!uh3L!uhBI!uh0I!uh6I!uh2K!uh;K!uh4K!uh2K!uh4M!uhD!uL$!{Y3K!{YWMfLO4fK!{Y%C!{Y3C!{YSC!{Y<D!{Y&D!{Y'LO!#Dw9!x6%K!x65M!x63O!x6BL!x60L!x66L!x62N!x6;N!x64N!x62N!x64P!x6F!uX1N!uX3P!uXBM!uX0M!uX6M!uX2O!uX;O!uX4O!uX2O!uX4Q!uXB!uJ$!zf3O!zfWQfPO4fO!zf%E!zf3E!zfSE!zf<F!zf&F!zf'P!zf;!w~-P!w~3R!w~BP!w~0P!w~6P!w~2R!w~;R!w~4R!w~2R!w~4T!w~D!t+'Q!tw0Q!tw6Q!tw2S!tw;S!tw4S!tw2S!tw4U!tw@Q11!v6$!yu0S!yuWUfTO4fS!yu%G!yu3G!yuSG!yu<H!yu&H!yu'T!yu;!vR%!wE0S!wE6T!wE2V!wE;V!wE4V!wE2V!wE4X!wEDU!wE3V!wE0!#fj'!sE'!$82$3I!sF&_f!$,n$3J!sy%S3KQ1_!sL'L!s^,!sM&M!s^$S3N!tP&3NQ1_f3f2O2S3O!s;%g00n6!si%f1!wL$0!s#$12!s-%0i2H1!#gg$Hi2I1n!s1$I!x&'K!}b$H!s+$If0fX!wm$1!t|%!s3$O2fQfYO1!xk,1EfZfYO2S3P!xN&PQ1z!~q%!$5m%nVS3!#wC'!v3&!#ml=g00o4S3Rf\f[g010QS3SQ2~Q2CQ1Ef\f[O2S3T!#gp&3UfZO2O1O3Q2~f[!x1'O2S3VO4S3WQ3SQ2BQ2CQ2@!s[+Xg011mS3YQ3T!#4o$O1O!xh$1Q3!x6&S3Z!{L0!zs$Q3VO2S3[!ub&[!{2'[!{0%S3\O!#QX$7!uu+JmS3]Q1Ef[fZO2S3^!$7c$3_!v&9!u$+3X!th$!tf%!tZ$!t',g00KMQ!sq$!$+J4Q28Q!$4:,gO!$,n;!#3,%!uV$3_!uJ&_!#H-%g012KS3`!#3D$3TfH!$;W$f1fDO6!v7-~Q3U!#HS%H!u{%a!sq&a!xy0!sJ&IO2!up'!sf'!xI%^f]O2S3b!wl+c!{r%d!st&d!st&!uy%f0f[!tW4!so%]f\!$=Y%O2!yE%!#z%%3e!t_2~Q3cf\O2S3f!zXFQ3Rf_f^f0!z'%^!z'/gO4!w~+Q!x^%_f^O2!x[&h!yx0g!yx%!yu7gO2S3!#x[%3i!yu'^!#6%+!yr$!w\'1VQ3]Q3b!t4&j!wh%!y%6!$2G3!$Lv$!$2L+!$=8V!$2A$W!$2A&3k!$='F!$6b+7!$2n:!#3d,!||$lQ!$A'$2@O2O2f0!{5;Q1oQ!sS+!w#%ef2!y96!$B'&S3m!zS%Q3j!zx%n!w@&n!sf&g0143S3o!xl$m!zv2f0!sd'!x^$`f_!x^&O2S3pO2S3!#yM%3q!zy2Q1Vg014O!#5l%!tq21V!s~'h!sr%r!sm&r!z}'!t_%!sQ%3p!|_+!#yA'!t;13pg0153Q3p!t91!s`%_Q3p!}^6!uK&af`O2S3s!yx&tO2S3u!|:Jbfa!}K,bfaO2S3!#xQ'3wf`O2O3S3xQ2~f!#x5/y!$#x$!|<&y!|<=yO2S3z!u<&z!|<'a!|<210!tyDaf`!ty&3s!#3@&_O2S3{O3S3|Q2~f`!tp/}O4Q3uO4O1S3~!tt$}!#9+%40!tw7}O2S41!tw%41!tw'`!tu%Q10Q3~Q40Q10Q2rQ3|O!#wL2Q3|O2S4!#ms$S4!#mv;!x&,3v!zI'44!#di/S45O2S4!xv&p,1a!tm&7!s8$!#IR+Q3y!#;b$S48!#BD'Q3Rfcfb!xF,cfbO2S49!vT'aO2S4:O3f1O2S4;!#J$3S4<!uR,!vT$aO3S4=!s8&44!#Cp,S4>!#Cs%!tq&?!sa,1EQ3x!#Cx9Q2~fb!wu-4@!#D02!{J0dfcO2S4A!vO&!#DJ0Q4@O!#DK1Q3Rfdfc!uz&4A!{9'4BfbO2O3!#Di?S4CO2S4DO2S4EO2S4FO2S4GO2g015T!zG$3{fX!#7j6D!s%1!$Yf3WiS4H!sA$bQ1Df!x$$If1Q!s;%!sA&!#8G$f4!sK&!xz$JO4S4Kf3!sD'O4O4!$O:wWQ1gg00ZSS4L!s7$iQ!$Z6%3!wr+MO3S4N!#9K&4O!syA4NQ1X!sk's!sk+P!#9['S4Q!$F0+!uA:d!uAV!t@+3!$KJ,4R!tM%Sg00D_S4T!sN1!sK&UO2S4V!$R7'!$GuF4MQ4T!#<Z,4WO8!uMD!sw@VQ1gQ4S!tT34QO8O8!$HzBi2J4__x!s4%Ji2K4__x3!s4$Ki2L4__x4!s4$Li2M4__x!$IT$MQ!{&3!#<;-!#38$XO2S4YQ1_Q4Xf!#5u%GQ!$7u%3S4Z!s5&3!$$z$4[!#NP+5!$67$!sz-3f4O2S4\O2S4]!sz$\f5O!#Q%1!#4L,!$J{$J!s+$!#L|$L!s+$Mf0fdp,1aQ1zfc!#5P%efdO2S4^!~]+_f7f@fHO8!#H>;5Q10Q43Q4G!#<Y&sQ1Dfa!#=X%!uO$0Q2tO!vj%7fTQ42g0176!~w&!$LD$0Q46Q4Fg018[S4`!x>$5Q3t!#;0%!#=t%t!#;^%t!#jO/Q3uQ3uO3!#3gS!#3M/!#3S03Q4JO4f2!#3F+!#3|'!sI'5Q!#4I-!w\$af5!#3w-O4S4b!#3|Y2F!$X%DXQ4M!|M+cO7S4d!~w~3Q!~j'eQ!~e,9O2S4f!tT+g!$SRI!#3J&4U!sy%h!~k2iO8S4j!~naf!~n$e!sz+k!~q,d!~qG!~i%!~a%!~Y%!~Q<!#E}%!~N%l!~?-3O3Q!$>O&S4mQ11f4f6O2S4nQ1oQ!#r^%!yT%oO2S4p!}~Wfc!~$%7Q3]Q4!#T=$f9!}pAQ1CQ!|J$O2!#;c$0Q47Q4E!|T=!|K9If!#N:'O4S4q!{VD!$`?D!{<-r!yfJ!s^%L!t`$MQ1fO3S4sO!$^9MJ!u\'1!x5'tQ11f1Q2~f2!#BW-u!#6i,!w]+!#6K&fH!#WA<!w$$<Q4!t5$48!#6,%1Efcf1!#6+0!$EY'2O2!#66'Bf1!#57B!#54K4Q4aO4S4v!#571!#4y$3O2S4w!#AfCg00D;S4x!w]84c!}SB!wq%P!wq&y!$_A/!#?%-!#4ul4PQ4T!yr,!#@4Ie!#4G1z!#@4bM!zh$P!#@43!vfZP!vX2!#5/X!y^02xQ4lQ11Q4u!#oq-f3f2!#4|,Q11!#4g$!sV$o!#@<$3!#?pPf0feff!|G$5f4fBfJO7!|M;O2Q4;g0195S4{fcfbf1Q4:!$g-<!s%,g00MgS4|Q1Kg00QCS4}g00O3S4~!sD%O\S5!$zd%PES51Q!s%'g00PdS52O1O1S53O1S54O1S55O2S56g00SA!s]%SjS57!s1%TK!#31%Q!sz$Q52O2S58O3O3g00W=S59O2S5:Q!t_$Q!s/+4}Q!t^$Q56!s/'!sf%3O2S5;Q!si%Q!sd%<!sd'<!~T'O3S5=O3!sJ$!~_8K!#@[2!~@E!zS;!{GDXQ!#>Q'!~eG!$ph%S5>!#8L05?!~hy1i!~h$!#@D'5@!}=,!~>df!$m<05A!suD!#Q,Vf!#3L/S5BQ!%'w97O6S5CO7S5D!tW'g00YoS5E!vW\!wg,FO6S5G!#3z$!#B,Z!s+$6!}m5Q!$ZS$1f3!#WT$2~f0!#<w,5Hf1!#4K,1f4!#vY'6!#M_$5I!#M_-!#_T,!#v1%!}|$Jf8O2S5K!sa&4f5!}^$[6S5L!#C=%5M!#5$7!#BxC!s+$6f0Q1ufep,1ap,2shf5ff!#5B$!%&l%:!#5H;5O6i2N2Hi!vA$N!s+$GQ10Q4>Q4CQ4=!#5TF!#>U4b!#C%_!#=P%e!}i&N!|Y0!{RxWQ1gQ!$|r'4MO3S5O!zA+PQ5C!tGE!#JjD!#J=,!t]@5O!#>P/!{bz!#a''4!{Y/Qf2!#u7-2Bf1!#VO$!#U}$!{c%f4O3S5RQ!{e17!#S4'2B!{L$2!#bt,!{@]_!#bU/ffeO2S5S!#jy$5TO!$}k$fe!#Vi%5TQ2!|r$fAfI!{_=!%1A$Q4?!#GJ&y!#fz&S5!%&X$!#N0$1f0Q49!#j51!v8$5U!#3:$5UQ3vO2g01:[!sj%!|AF!#Gm>vf4!#Ui=2!sM'w!sM/S5V!#b]]2F!#8%:6O6S5WO7S5X!#GVwe!~9$!#F$4i!#;ibP!#TG/!sr+2F!|Y^!|S5oQ2uf4!{~+4!|J%!s2%!#8o%Y!#FI-5O2Q3B!{qR!{k&5S!{O$S5Z!{R,Sf;!{M$!#T0=!$$vAn!#P[<S5[O4g01;<!{=&3vQ5[!{C8!#3d6D!#EK1g00QoS5\!s1%RXS5]Q1DQ2tO2S5^Q!s?'URS5_!s1%V;S5`!sr$4g00V\Q1DQ57!s7$!#4^&Q14!s9'VO2O4S5aO3O2S5b!#F_&!s\%!#Fe$4O2S5c!s4'!#HO$5!#HG$dO2S5eO3!sW'!tj$15O2Q5eO3O3S5fO3O3!s|1!u+&Q5b!#Ga&!sE0]!ty'sQ1<O1!#I#$!t^/1Q5d!#6t$gQ5c!sg>>!sb/g!t;8!tZ+cQ!ty&!s6,;!#I'$!#I1%!#IU$h!#IU&h!#IU+!#IN:!#U/1!#Tq$6O2!#cDA3!sf'Jf6!#c:0!#4VCd!#=ZZ1Y!#>eHg01;h!s?7O5!#=:H!t=%!#E~,i!#3^$!#@'W!#7#<8O6S5j!#?cr!#ApmY!u}0!#W?F!%@o7!t`P!#KQ<9O6!#YmJ!#`^$!#Cz$4MQ1iO3!#BN1!#BR\i2O4__x6!s4$O!#93$i2P4__p!s`%P!#63;!%J+$!#8s0Q1oQ2G!#B>+f7f5!#9_'7!$C'/1f6!$w]'1Q15!#Bd$1f5!%E3$5k!sB%31!$nQ$1f6Q2Bf7!~+$2!#C0=!#C<NO!#:U$!s+$Pf0Q1uQ!#:S+!$6A%7Q5Sf1!#:]$fn!#Km%>!#:%:O5O4Q3wQ2EQ!$/2%Q!%?R&!#qo'w!#Bm$3wQ3vO!$3K$<LS5lfb!$$~$g01<lS5m!vU&!s<%3S5ng00JTS5oQ5n!#6e$!sI'c!sI'pQ5oQ5pO1!$&#0RfefdQ2~Q4_fcO2O3!$&7=e!#H2-q!$&7?gffO2S5r!#Ed%s!$&:35qO!$&:5gff!$&:%5r!$,,&e!$&7=!$Ij'd!u]'t!#G2$!#lV$D!$Xg&0O2S5uQ!$-a,f2!$-`%5!$/f&1Efj!$Q89!t1$2!t1'w!s7&h!$Jx53O2S5x!w%/fk!vp%S5y!$J~45!vc$S5z!#Sv-kO2S5{!vL/!#T1$|!vN1fm!v3&S5}!v63!|X,4!$3c%5~Q1_f5!s4&6!#x|,1Efmf6O2S6!$3l%61Q!$642!xC%n!}t%7O2S62!sR&!$:U&!#N+,!$2>&of8!$B'+mO2S63!s[&3!t/4!yR/p!%#]$!$41$64!sZ&4!sZ5!t4$qf:O2S6!%XG'66!yo%66Q65!sW+!{V-rf;!tr,rf;!tr,p!{fB<!{f-67!{f@tf=O2S68!$2w867!{c7tf=!tg&68!ta'r!{c>i2Q2SR!zb$Qi2R3NB2!s3$Ri2S3NB1!s3$Si2T2R!sL%Ti2U2Wd!s2$Ui2V2CC!s2$Vi2W2Dz!s2$Wi2X2D!sb%Xi2Y2D!{l%Yi2Z2U!s>%Zi2[2AD!s2$[pB012=!|w&!{Q&69!|y,5uO2S6:!{v,i!|s>!sj+3S6;!|2&g!|u5!t5'<!|w0j!x%:!~j$!|v$6=!|v/jO2S6>!w_/!s~'?!|x2l!|x'6@!|x<!tf&!|l$A!tv,!s6$B!||0l!t5'C!{A&C!|~:m!uG&!}$%!$g3%6D!}$=n!sW%!yS'lO2S6E!s]&E!}&@o!t9-O2S6!$``%6F!}+:p!u:'G!}-+H!}-&HQ6G!sY%!#W;$!$?R$!}:2!wZ$!}<,!u-10!}>?30!x:&I!}2<!tj'J!}42S6K!}7&30O2S6L!}:6!tg-6J!t_'2!$=2?012@!$1K&!#4A$!tO'M!v;+N!u{;f0!ua76KQ!tl<f!tZB!#Z}$!t6-!t]$Q6N!t7'S6O!t:0!vg<s!sV'P!vg4Q!tn8!sW$!vY$P!up+R!t|2S6!$cH,!vS$!v;&!~K$0!th$!u>%S6T!yZ'F!sH+Q2Cf0!t'+U!w8$F!s6+V!sb'!$'<%6VO2Q6M!%:K$!#~O3!%]Y<!#r/V!$30$!%hE,!#I/D!#oe+6WO7!#Hu@Q!#lX'0f!z|$X!$&b$!s2$Y!vq$125!%HJ%1!#E[4S6ZO2O6Q6Og01=LS6[!y/+!z{'t!zc'1Q1!$dA%S6\!#@i&!x2&!v|%!#Y6B!#wR;c!#wG-!#w;,6]!$/W64wO4S6^!$/RcX!#`-5!#_y\!%he$2tO2S6_!x0+`!#S>s5O6S6a!#mDyf!#UQ06bQ5W!t9/!$;u^!v4+!#lf[6!#Pp9_!&$N&1f3!wH$!zn+f2O2S6c!%Om'!#=~+4O2S6d!#F:$!sS'!s:$eQ1_f4!sm$!#4A&!s+8!#P:6!#P$/6Bp,!%jO%!|9$9p,2Hzp,3Haz!#O}%9!#O}:!$CO%qO2fdO6O4O6Q2}Q10Q6QQ6SQ6I!#5Z56U!#AJ%0127f1Q6P!%H$$Q!~B&!sL&R!sL$!sf05!#K@&0!#fY$6fO1S6g!sp%p,2HvQ6J!%CR$!ss'!sY'Q6J!sZ$O1!$\3&CQ1Efu!#3/&h!#7+%!sQ$f!tj+1yQ6h!#@Q%iQ2EQ!sO&Q2H!#R[$!t&%i!tz&!xU$6g!#;r,y!$o-$!sF%2xQ!$=e$3O!x=&_f2!#{@%!$IO$!#:E/j!sW&6cQ3JO2S6k!sZ&1!y\'2!sZ+!t>,3!sC%!v>$l!#:I%6l!sq'!yL%!$19$Q1o!$1J%4!tJ2g01?1f2f1f0O3!$pa8!#qu$!vG$Ai2\1!%|=$\!uz,6j!zA-A!s+$\f0Q1Efw!w;'mQ17!%qTg!%{f,!$%$\!#x<+6S6n!%qmO29!zW&1!xW%!$#<&!};46!#le&p+01C!#lh6f1O4!ws&!#F1$6mO!#FL$m!#Ga-_Q17!sA&1!sA$!xv+!$>o&!$[k%S6!{U$!#A[-w!#;P+!#;J2!#^P2!#;P2!#iG$_!s+$!$N>$RQ!#l_%6p!sK1;Q56!#jA+6!#iz%S6q!#jV16pQ58!#k>;3Q1!%zy$2S6r!#jo+6q!#kF4cQ5c!#k;'!sS,8!#lG%!#kD/!#=R+!#=O7!#jc2aO4S6s!#x+[5i!#:=1!sd:j!#edZC!{FBhQ1DQ2>O2!#f|Q!|[:4WO6!#g_\!#jk0!#=}D!$+5'!#g:a!#=+%i2]4__p!#9v$]!{]9!#fl$4O2Q1rQ1of7Q5kO2Q5Y!~8+!#=<16O2S6t!%^_22B!$Z:$!#=6?!#fPB!#=B%!s+$]!#=H$18!~_$Ef{!~B'u!#z8$6vQ17!#:?$6uQ2Df>p+01Cp+01Df6!#=c%<!#3{4Q3]Q6oQ17O2g01?X!s3%!~}@!$%v2q!$>eZ!#D,9!#E'84O6Q4cO7S6w!s`;6a!#L'G!#8;'!{mG!$&YC6n!sH+!$V5S!#D\&!zN82xQ1of2Q4lO2S6!s3$3!$/:$!#8@+!zk$5!#>B&!#>S$!#9z+Q!$V+G!y|36v!#9Z&u!{:&V!s1&7Q6uf3f>f6!$%'6O3O6i2^2VS!s6$^i2_1!&,s$_!s7'`2H!&-B$`!s8'a2_H!uu$aQ6L!&1'K!#7L01Q1cO4S6y!$:V`yQ1XQ4y!#N,3l!#>NO1_Q5HQ5HO2f2!#>B8!#V{2w!#V{'m!#E`%!#Vx+,1a!&5<>!#Bh$O!$hG$^O4Q2~Q6N!y6$g01@;Q6NO1O6fof8!#VW$!#3;$O1O!z8%Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[fef0fIfEfAf@f?f<f;f:f8f5f3OAi2b1e!sM$bf0O1Q5oQ5tO1f@!$WI?!$\/<!$$j9w!$qw0O4S6z!xsC!#DTV!$nJ%!#XD+{O6S6|!#;OC!#389{!#38+iO8S6}!soC!$]},4c!#;NR!w#-!#F#$f0!#3&-!#3@%f1O3Q!$5G-2f3O2S6~Q4o!#:UFf0fhfi!zo%fEfMO6!zs;O!#wp/!$U5$!%?j6f!#ng2ff!#_g+_Q30ff!#<b01Efh!#b?9!t@0g!t@;g!t@4g!t@2g!t@4i!t@8Q!#da1hfg!#g\+h!s}$!#ey%f!#qrAh!t;'O2S70!#qr?jfiO2S71!#qr870O!#qr5jfi!tg&7!&O0&fh!#zWE!uq$!vf;j!tu%!#nb0fjO2Q!#nF2!#fq2kfj!vF,kfj!vF,!uQ$!vI+S73!vL8k!vL/4!vL@mflO2S75!vL:4!vL7mfl!vL'!#w^&fk!vL<!#NO%5yQ6Tf1Q73Q4{fk!#rM$Q72!#5aN!#5,EG!#4<Y5F!#4<07!#IVD!$3,D!#6%+7!#<8+!$U_&!#4i\0!#4T$!#4i01f2!#4i1!#XV%!sD$3f4!#TD6!#4x@mp,1afnf9fJfR!#4x=5O6Q2}f1f0!#5',fk!z6%!$%A1kO2Q!$%#+!sT,l!#3{3l!#3{1l!#3{3n!z-0!{h0m!{h/8!{h@ofnO2S79!{h:8!{h7ofn!{h'!%4n'm!{h6!$-_'n!uU4n!uU2o!uU4q!uU2!%~o'~fp!uU/!&-8$S7;!uX;rfqO2S7<!uX::O2S7=!u[5rfq!u['<!u['p!u[4Q7;!#mf:!$PAO!#FJ14wO4f4Q4v!s,%!$CE1!#AJ'4!$BsQ!}j?!$ZC%!$ZW$f!$ZW$7>!#n6J!#3'VeQ4TQ!t16!#lhEh!#3`'?O8S7@!#4\_!#Xm%?O2!$q}07A!umZ!s_/!#Q[87@Q5WO7O8S7B!t3C!#Y{:g!#Y{E!w]WfQ1X!$T#5!#\j<7B!$|,$!#F=A!$F^N5j!#[3+!#[9d!s+$!#[1:G!uk$uQ5H!$Bo'3Q2~!&\q-S7C!#4l03!~]+2{Q5I!#7n+6Q5QO3Q6t!sE%f8!sO+5R!#:Q,_!$_R&of;Q38!sf,9Q2~f!&]E,S7D!tH19!sw'!&8q+!#5#+!si$8f6O3Q!&=_+1f7f9O2f!#Bf%!s+P!#]+M!#6z8vf!#V2$O!#nc/Efv!#Dd-!#8P$u!#8P3w!#6h02|fu!$+s%4f6f:f;f@fPfQfYO?!#=3:!$a[%7=Q5l!#9H%!$DL+!$CK$S7EQ5oQ7E!$Di0r!sC&F!sC$FO1!#8p4tfs!#E~+tfs!#E~+!$:W-!#;K's!sx&!%:b&3!$VA$u!s+$!$Bf,y!$8q8!$BX'w!$8a-!$BM1z!#H\4!$B=0z!zO,!$B02|!u#$S7H!yo3!sY,~Q!$Ar1|f6O2S7IO2Q1_Q7I!$7r9}!$Ar+7J!sR&J!$7p<~!$Ar-|O2S7K!s[&K!$7n>p+01@!$Au-7L!s]&L!$7o8p+01Af:O2S7!$4['7!%w<%7NQ7M!sZ$!#yl'!&CF$3O1!#LV/=!#@j2!#r9$!vR&S7O!{F&=!{F3p+01!&40&S7P!w227OQ!&=z2p+01F!wk&Q!#@U12~f?!#3=+O!#C;4p+01Gf@!w'+!s6&!w-+!t\$!zu-i2c2LT!z:$ci2d2!$B=%di2e2!$B<%ei2f2BS!s2$fi2g2NE!s2$g!s+$Q!s+$!$BZ$!sJ%!st%U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!$B60!}m%1!%Sh-0!%v=2x!$B6=!$@j&3S7R!w{&vQ!$B53!t4&!|[-y!|[-S7S!$9$6fy!wN+!$8a2f{!wq&T!|^<!u@$!$A]$Q!$Ba&z!zd/7T!{#&T!|g77H!|a&U!sL&U!|a=}!t[$!|b'{O2S7V!s\&V!$AR?~!v6&!|`&W!s[&W!|`=!&E`$S7X!|a+Y!zN%7YQ7X!|a'7R!|V+!vp0p+01B!|L,Z!vv4p+0!xA$O!#Sq4!sT%!|Y'!|$+Q30!|%1!%i;&2CQ7Q!{f-DO2S7[Q1{f2!%@G&0O2!#8I/!sM&!$jbG5=!#Ib=!s+&a!$rb/7\!$s@/!%0Z4S7]!#I[B6b!#G3e1:!#G33^!#E~C!#p4C!%,4+!#I[GN!#xF1!#D1_!#D$5rQ5Y!z>$cf6O2Q5K!z#/2~!${G$!ys'!s+8!#AVC!#wV%1!|+,K!|+&_!|++`Q7_O2Q2|!s8$p+01IQ7`f4fNf:!%++B!s+$e!#80+FQ30Q7[!#7l%Q6[!s;-!$@w7!~<&_!#6Q'!vM$7!{FH!$@D,!zUE!yVE!#QT@>!$@VO!$?vD!${UE!#yV9b!%+z1!%-+[5!#RY+!uqE!$?<5!{xt4[Q1_Q7C!$9I&4!$?K'3B!$?$&5J!&]n'!#9X%f!'E,'O2S7a!#8o%a!$?@D!|RP6B!|0$!$?O-Mf>!$?Q4;!|9;!$?Q$!{v$O2fx!$?T$!v%$!&|I$d!s+$!#t^$!$=W$!$>W$!#uu`tf0fXfTfPfOfNfKfJfIfGfDfBf?f:f5f4f3OF!sR$!#uz'7GO1!$7,+u!}X&{f4!$}OH!#v>B4vf4Q!%,C$S7b!#v#|!{D+S7c!#WP[7c!s_+!#[0$d!#3L_4S!#:s1e!tf[e!~^C7d!#[$'f!#4\C!#y;Z4c!tUC5CQ7f!#Z=F!#yvO!#7QFM!#=T1!#=\zGQ1Df1!#Z]$!#zn2Q7CO3Q6d!s<&!#ZK15!#ZK$!&tx&!#ZK,4Z!#ZK1!%j?$!#ZK18Q7DO3Q!&oK&!#Z0;7!#Z0$!&m4'1f7!$x0$_Q2~f8!#6<-g!#[#+!s+P!#6CF7S!#=~%xO!#Y`2z!#Gv/S7hQ2|fw!$D1$f4f9f=f>fCfSfTf\!$x2=!#Xg&uft!#K@+uft!#K?+sO2S7i!#@,&4{!sQ$30Q7i!#53W!#4nx!%KG%!%`h&S7jO6S7k!#31Zj!#4q1l!soC!#4D~l!#4D'm!t3C!#yC[!#xiC!'JA-7n!#4qFm!#4qF!#zSD!#y~,7k!#4G~!#4G'0!#41$!#zL2Q4u!#4G=4Q7a!#4G85MQ1_f6!$[-%!#4>17Q7g!#4>F6f7!#4>18!%,p,8Q2~f9!#S7,!#|#A!#4Gg!#3x%p,1afx!#3xM5O6i2h3NE!wl%hf0O1!&Lu,21112b1112I!sW$>!sL$c!$;2%!#Cx%!&I/$!$WJ'10121!&I,&i2a!xz%!%R|$^!s`&fi2j2BA!s2$j!sf=!s`-g!th01!th72!#EB&a!#wt$!#wz%3!'QZ6!#5l?!#V_/w!%=7?4Q7\!#D8$o!$HNCc!~mZ!%^7-!%ILE!%]b,5?!}PY!v<04l!}''!%u~/Q11f4!$^F%Q2~f3!{X,f4!#<r9!{38f0!%3,$p,1zfdf;f@fH!%h/=4!x;R!w_E!#6@-!#7No!%Yj7!%NWd!$kB0!#8LB!#SNDg01@\S7p!s7$iQ4sO3S7q!#SaG7qQ1XQ!sa,MO3S7r!#So1!z<`!&VP%Df2f3O3S7s!z?23!#SR/af3Q5QO2S7!&,[%7t!s;$f4O2S7u!#SV;!zW@fd!zY$!zWE3SQ3uO1g01A?S7vQ3u!zj7|!'sN&;O1S7wO2S7x!'d\'Q7w!u/%1VQ16Q15!s7$S7y!u/1S7z!%@u%23!sK%!'dK+!vc$8S7{!'dE/!sh0!sF$|!|E1!%baW!#?W9P!#LOAO!&Mg3!{vA!%HiP!tc^g01B!&X-$Yg01CB!wk$O3S7}!{:b!s+$M!w84!#mG+!&$^%7~!zv&~!&PD%Q4mQ!&,\$!sP+!{4%8!#bV%80!xJ$!{?O!s+$Mf0ff!%ih$Q5sQ3Xf6fBfJ!$VR6i2k!'f{$5!s6$ki2l!s6%!$=&$l!{g%!#dA,u!ti%3u!ti&eO2!$=V%R!s+/!|?$fO1Q7vQ3f!|:67xQ7zQ7{Q!zk3!#=G=6s!&%e2!s2'!{4Z!&CPH!{4N!{%;!&6T+!&A\F!{XE!u/I!{Ad!{83!&A;&!{#'!#Ha%f3O3Q!&A+-!%iU%oQ!&@p&!{-T!#7G'bQ4Bf6f?fG!#7F;k!zi:f!zi&f!zi4S!s+-TQ3YQ3^Q!&g6'O2g01C`Q3!&A|$!%Mb&2ag01DC!#uC'!#Td$!#AP+g01Dc!sX+!t8'U!t^$!&o[FZfYO4fXO!~_$1O!&o[081!&o[Q81!&o[:82!#3c%2!&UI&YO2!s$%e!u%$V!s+$_!xp$!#fA5!#II'11!#II30!s^'Z!sLH[!sLCi2m2H!#hQ$mi2n4Hrm!s@%n!#Jw>!s`%o3!sS'o!sS%i2p1x!sX112p!sX+!tZEq2L!+%j$q!sREr2W!sR%r!sRC!u@C!s+$@!s+$=!s+$A!sX-12C!u@'D127!sF$C!sF9C!sF'>Q2RQ2TQ1!'[F$TO1S83Q6A!&[0$!&:W$O!&[32!s=&!&[3%8!|u$!&[371V!&Zx085O2S86Q1oQ69!s{$DQ!%I''2z!&Z&487!sR$;!sv,!$,e+S88Q!%Hj/F!%?V/!$K00!&vO+!%HE2!uC%!$%^7O2S89!t;':O2S8;O2S8<O2S8=O2S8>O2p,2WBQ10Q84Q8>p,2HL!s4$6Q8=Q!&Li$85!u/$0Q!&f}%~!#6'&!$+q+1VO2O3!$kXK!%'/O!#9+93kQ27O!'y@P29!u:&2:!#E</!%&R1f5!$jc<!#O<9!uW>!#LFA4T!&#t+1W!%bx'!uLA!sV$!wI,!$rD&3!uD%f0Q2D!%@l6!u9%!&H/&69Q8<!uFT6W!tiE6Y!tW'p,!%BF8!vk'0Q87Q8;!|W'C!|W%!}#$!#3;&G!sL$8Q8:!|W$!sI$!{v%012_!|Q$!z5J!$rRbP!$$%9!$rRP6X!$rJ989p!$qxI!#[|,83!+-X=!$|mV6w!#Ce+r!#BDM!%{y,6xQ11!%93$S8?!#AR96f0Q6\!#~#$1a!#}q$O4!up;O4!u\@!$,z/!%G0eg!$&e+!#GLC!#O,9iQ7n!sd]BQ!%FQ0!$,R[!#X4'!#XoArQ!+G4+2!&eK&;!+13%8@!+>5'!#HLY!&&/11!&_l$2Q!%?Q$6d!%Eg-VQ7!#NW%7uQ!tI$!#H:L!&;#$!$+i'!$+v%!$+i1!#Xj;!#EU,!sa&1aO2S8!'M'%8Ag01FEQ2R!$>_$eO:Q2V!+&%%!#=^$2MQ!+-M%!+%$/RQ2TO5S8BQ2WQ2Lf0!#;u$o!'~g,]g01FeS8CO3O!|G$Di2s2s'!v]$sS8EO2!t;&8EQ!+,/FQ2UQ2YO3Q2[!#6'%@!s-&AS8FO2S8Gf0!+$D/8DQ8!+2%%!'}r<!t&%!u@'Q2f!uA+!'}o'\Q!u<'!sv+!wc$!'{@7!sv3j!sv+k!sv'O!'{9&!s~,!s_6l!s_'1oQ2mQ2n!#@5%!'7K$!sg0Q!uq$!sg3o!sg/!'|B;6f5O4f4!&|+%!%mB&!t:/5!t:1!swC7f6O4f5!'3M$!so06!so-!u%&!so$33!tJ%8!tJ,!t/?:f9O4f8!u$'9!$J[&!t5':!t51!xo,!sx<<f;O4f:!sx'<!sx3=!sx/4`!sa+8Ff?!#E'%!zg3!+4l>@!su$!+%;$8H!wl$2ZQ8HO1!{?'f=!sz01\Q3I!uF&!#9v%S8IQ4t!sC'M!sC$S8J!#G{%8JQ6!+H{%g01GE!#K<$!%KW;12;!s+$!#gv$DQ8I!{F$;!s+$pf0!'g5$!'=0$!zy$!'h9$!#l~:!#=:S7!#bhD!$1:+5F!#7VJ!t^'1!uu%Q8?Q7s!#6s:!+6T$fDf4f7!#=N<!w7$!x0'3!%yl'z!t6$!}62!xk9Cf0O4fAO4!xf'!sN:Df1O4fB!zR$2n!w>'3!#32-!y~C!'`$$4fEO4S8K!y~+KO1O2i2t1!%rf$t!s+$Wi2u2H!xf%ui2v1!$Wy$v!vh$=!uRJ!'gV$4f@!uTD!'go$!u~%1!uS&!|s%S8LQ8L!$uM%!u[F!'bn$4fDO4S8M!u[+MO!${P$!#{>$t!s+$!#Xy$u!s+$vfAf0f<f5f4f1!$K-%!%<X$!+]:$_O4!sb7!#UgB!#V/Gv!sL'1!#VU~!#VU-p!#X76!#YW&212bg01Ge!#^A%R!{7$2TO4g01IL!s<4O6i2w2Q!}#%wi2x2P2!s2$xo").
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
