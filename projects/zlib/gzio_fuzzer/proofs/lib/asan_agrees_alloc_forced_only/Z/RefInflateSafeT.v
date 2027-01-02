(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeT.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateSafeT () := KReplay.lz_vm "##^`I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s~,4Init5Logic2eq!sz>6modulo!sF<3pow!tC@2!sD=8positive!sKI3!uo>tC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1Z?RefInflateSafeT8TBLfacts6lneedg!t6~!t6&T_root!wq83and00!vJG1!tv~!tv%<!v-%_range!v4~!v4&r!wD%!xp;;lt_ge_casesC9!t[i<!tX'tate9code_bits!|S9or00C4!tl&9micromega9SatDivModCZ_mod_nonneg!s,&!uE<>pow_pos!sN&!tA84True!}p>:pow!sf&K!sf19Datatypes4list02I!u/5:ZM!s1';!t#%!vh$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#6J2!sF3!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'!{:7!su%5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA!y5=6option!{cF!t7$3!u%E2!vCF5!sJF3!x:<8B!sJ&!sH6!|/-CZ!sT$Checker_soundK!#?9:!|/>bool!#:e-!sF81!tZA=!tZ0C!{y<4find!#:=~facts>rep_root_apply!t>~!t>%9!t:$cell!t9~!t9%:ridx!#=|%9!t:xD8is_linkb!#=Pw7code_op!#FA<su!tHy8!tH$val!tI=add!{nB2!#I'9x00!u'k@InftreesCoverage5nsymsC!#<;;fst!tJ|9sym_entry!tN=snd!#>pJ4!#6^=3Pol!#7p-!#L+53!#7lH!#:fF:!sJF1!#;vA2C!x{76eq_ind!y|=div!s_88!s_%_r!#3L~facts=same!#5x$idx!#3OyT<sub!#4\+!vi5!#H\/div!#H\1!vA79False_!#9;~!#9;&8sub_cell!~P85!tW$00!#9R~!#9R$T_rep_sub!#@%D!#@LE4!zq<sym!xw{:!xw&mod!t1|tblb!#A:%!#93{type02!u9k6ZIface7arr_get!#;:xlenfix_a!#>kz4tblb".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pow2_le : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.

Lemma pow2_divide : forall a b, 0 <= a <= b -> (2 ^ a | 2 ^ b).
Proof.
  intros a b H. exists (2 ^ (b - a)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma code_op_nonneg : forall e, 0 <= code_op e.
Proof. intros e. unfold code_op. apply Z.land_nonneg. right. lia. Qed.

Lemma code_val_nonneg : forall e, 0 <= code_val e.
Proof. intros e. unfold code_val. apply Z.land_nonneg. right. lia. Qed.

Lemma mod_down : forall a b x y, 0 <= a <= b -> x mod 2 ^ b = y mod 2 ^ b -> x mod 2 ^ a = y mod 2 ^ a.
Proof.
  intros a b x y Hab H.
  rewrite <- (Z.mod_mod_divide x (2 ^ b) (2 ^ a)) by (apply pow2_divide; lia).
  rewrite <- (Z.mod_mod_divide y (2 ^ b) (2 ^ a)) by (apply pow2_divide; lia).
  rewrite H. reflexivity.
Qed.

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

  Lemma lneedg_mono : forall h h' b, 0 <= b -> h' mod 2 ^ b = h mod 2 ^ b ->
    b < lneedg h -> b < lneedg h'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeT ()) [] "#&l]p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%$g000NS11g000jS12f0O2S13g001HS14!sH%1bS15f2g002BS16g002_S17g003=S18g003bS19O1O1S1:f1O2S1;O2Q15f3Q1;O2O3g004GS1<!sl$4cS1=f4O1O2g006Kg0083S1>Q11Q17Q19O1p,4rootO2Q1!s2'Q!t@$8NS1?Q!s%&!tA&@!s,%AO2S1B!sz$93f5O1Q1>Q!s|0Q1=f5O1!s|$!s2&Q1AO2!s7$g00:aS1C!s<%!sO&O2!sk86!sk-6!sk/Q1C!s7%!sJ+<f6Q1=f7O1O2f0!sq58!sq-8!sq3!sJ&9!vI&<IS1Df9g00<nS1Ep,3getQ15f:Q16Q1:!vT+S1FO2!v4%G!s`$>MS1HQ1<f9Q1G!t,&Gf9!t9%!s?$:Q!sw/;Q!sh,I!sV&If:!uG%;Q1=f<!uG'!s6$!sa-<!sa-J!tK%gS1Kf>!tr%f<!uV+2f>O2S1L!s3%!sE&=O2S1M!sH'Q15f@!s@&!sS$NO2O2pB1000!s+%Q!t%%!sX$!sp+N!sf7?O2S1O!sf7?!u%$!tb&?!sb,FO2S1P!sp,A!s9&Q!si1g00?XS1R!wH1SQ1<!s^$:O2S1T!sl%!{>-<!t1'!sq/S1U!t='!s]$Vg00@@S1Wg00@\S1X!t2,f1O3pB0000i202HapB0120S1YQ1VQ1WQ1P!t#+!s>$ZQ!tp$fAO2Q!t]'fBO2S1[!t['!vE$C!v@5!sv%XQ1:fD!tE,!t?%!sD'!x1-DO2S1\!sk-120p-!#3x%!s%/g00A@S1]g00A`S1^g00BLS1_g00C8S1`!sI%CaS1a!s1%DJS1bQ!s%'g00DiS1c!z&%dO1S1eO1S1fO2Q!sc$Q!s^$Q1eO2S1g!s4'cO2S1hO3S1iO3S1jg00EHS1k!zj$F4S1lQ1^O1O3g00FTS1m!s5$g00G4S1n!si$n!t]%GRS1oQ10O1f2g00H0S1pQ10f3O2S1qO4f1Q!sW-Q!sC%5O2S1rf6Q!sa&O4f6!sG06O2S1sf4!sG,O4O4g00HNS1t!s9$g00HlS1ug00IPS1v!s;'J;S1wg00JZS1xQ1xg00K:S1yQ1uQ!sL&Q1wQ!sB$Q1yg00KZS1z!sB:L>S1{!u`%LiS1|!tq$2O2S1}g00MLS1~Q!s<&:O2S20!tt$N3S21O7S22g00NSS23Q1xO1!tQ:Q!tL9Q!tG$Q!t7$O5S24g00O\S25!s<$9O2S26O4Q!t7%7Q!t2+!ssAQ1~Q!si&?Q18!s%$!#9:$28O1O2!sx&O8O8Q!u,C!s=922Q!ufaQ24!tq'8!#;&,2!ui$:!to&!ufY?!uf/;O1S2<!ui+S2=O8O8S2>!u6`26!tA-@O2S2?!u%4!s}W?!v519O1O2S2@!t&Ig00P?S2A!wUV!{C%7!t@+B!tV$!wM'S2Cg00PcS2D!sk7f8O6S2E!urE!{#K!v|&!um'S2FO8!s$,g00QG!sd,yO2S2Gg00QiS2Hf0f2g00R[S2Ig00S5S2Jg00SUS2KO2S2LQ14Q!s9$T5f0f2O2Q2KO3dg00T!#64$2f1O3S2MO4S2Ni214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__p!sz%:!#9U7!#;,+!x'$O!#;,$f6!#:}2!sL'4O2S2P!sL&8!sL3<f2f5O2Q11f6f4O2!#CQ0f6O2!#AV$!sq$!sO$<f6f7!sm1!s+>124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0Q1BQ1FQ1\!#BU/E!#BU%S2Q!#Ge'Q1=fEO1fDf2f4f8f;f@fCO=i2;7__arith!wf$;i2<6__sat3!s6$<i2=!s6%4!s6$=i2>!s6%5!s6$>i2?!s6%6!s6$?i2@!s6%7!s6$@i2A!s6%8!s6$Ai2B!s6%9!s6$Bi2C1X!x#$Cf!zk$1Q1Jf;O2Q1Df<!#AZ,HQ1<!s70!uP'!#Dt&!sG$=!sG7=!wH%>Q1=f?!#F&+>!sR+g00U@fAf@f?Q1KfAQ1O!x,+AO2S2R!#@c/@O2S2S!#DJ+5fC!s@&!sS$T!#E-6AQ!sX$!sp+2T!sf7BO2!sc7B!#Ek%[Q!#EY-D!#EY$2U!sW3SQ1UQ1YQ!#Cn'D!#Cn-EO2!#Ck/F!#Ck?G!#CkEG!sh0!sJ$!s%%!#At$Q!#Am%!#@h/2O2S2Vf1!#@h+Q!#@_%!#5q;F!#6;M!#81927Q2F!#=l&GQ2N!#4d$!#4X$!#4O$!#4G$!#4?$!u>'<f0f1O2Q2O!~H'2f!z2$<f2f3!v^3!}w/f0!zC'Gf8fFO!|T%;!|j%!|`%!|V%!|L%!|B%!|8%!|-%f=f3O6Q14Q10!~@'QO1S2W!~N,@!xw&X!#F$%W0S2YQ1Qg00X[S2ZfA!#Pg$!#Qt3EQ2WO1S2[!zJ%2[!#Q%'>!#8S'ZGS2\!sN&]Q2KO3!sD&10!#3{/!zb%S2^O1S2_O1S2`!|n'3!tI4g00[hS2aQ!sP%b!tN&bg00]ES2cQ1A!#MU+2d!tb+1Q1Fg00]bS2e!sb&f!sb$g00_@S2gQ2f!zS%Q2b!w^$,4use!sg$!wm,!uR%Q2]g00_]S2h!tp&1Q!u&,2Q1Hg00`=S2i!xu'!u;%3!x~$g00`Wp,2ty!#Ur$S2j!v6,2a!v6,C!v6&kO1S2lO1S2mg00b6!s{%g00bS!sm$f0O2S2nO3S2oO3!so'eQ!sZ%pg00d!sZ&Q!sL%qO!z8$i2D1s!zm$!~D$!s]%b!w/$8!s%,28!#Cr$rO1!s/%sO!zv-O!#X'72`!w]&`!y,3Q2\!wD&t!y$4!u#&u!xk=Q2m!t#&mQ!xJ2Q2p!sA&gQ2p!x8'm!x8DtQ!x3/u!#9,/!x-/!wk82UO1S2vO1Q!w@2!s9$!w,&!w$3mQ!va3Q1<fBQ1=fC!#Z~8E!sw$S2w!uX&w!vt8!~:$x!|v>F!#=s'yO1S2z!w-?aQ!sK%{!tA&{!w65e!sI&|!w>,|!w>'{!w>Dx!w>0z!w>Q15fG!uC+}O1S2~!wH3}O1S30!wK<{!wK6!vk/yO1S31!vk$S32!vn/!t%&3!v\?~!v1&~!vT430!vL+30!vL'~!vLC31!vL$S34!sp&!tM,!vOLH!#3T$35O1S36O1S37!vR2!s<%8!vR<~!vR2Q1<fFQ1=fG!zu'!v]'!sp%9!zJ>I!x,'3:O1S3;!zJA!sK%<!vY%3<!zJ7!sI%=!v|,=!v|&3<!v|<S3!xa-!sg%?!zU/!u#/J!u#+@O1S3A!wFTK!sg+BO1S3C!wC3!s<$D!wC<aQ!tG%E!wK2S3F!u4$!sC$G!uB$IQ2Jf0O2S3H!uU-!t-$If0O3Q2J!s>+!tn,M!tn+JO1S3K!sP$!sM$f1!x7>O!s]+LO1S3M!x7B!sK$!#e/%3N!x78!sI$O!x7,O!x7'N!x76S3P!|8/f2!x-;P!tv+QO1S3R!x-TQ!sg+SO1S3T!x-3!s<$U!x-?!tG$V!|S4!u-$3!u-$i2E2RNpB112Ei2F2RL!s2$Fi2G1!s1%Gf1!x&6L!tj+WO1S3X!#4f%Y!sQ'K!s7&Z!x29N!se+[O1S3\!x2B!sK$]!x2&]!x28!sI$^!x2,^!x2']!x28_!#8j0K!#5D%`!s{&!yl,!wt@3V!wZ3!w8$a!wZ;3N!wR+S3b!tQ%f1Q2LO1Q3P!s~-!yC+3S3c!v253V!v&&V!#8=4a!uz,a!uz'V!uz4S3dQ3`!#6@$!wb2R!wb+e!#u#+3S3f!wb7!s],S!s]+gO1S3h!tp&h!wt8!sI$i!tx,i!tx'h!tx4Q1KfU!#N{%S!s7%1Q12fU!s0'!sB&T!sB,Q15fW!s=&UO2S3jO!{d+!xf'KfV!u#$!st&VO2S3k!#Qi/X!#:]%l!sa73jO2Q3k!tP0V!tP1X!s=&WO2!tM7W!tM/WO2!tJ0Y!tJ&m!s^3!#S53YO!#S5,ZO!#S50[!tG5!#S5,\!#S5E\!sh0!sJ$RQ1:!xh0\!xh+n!#Nz$!t]&!sK0]!sK+oO1S3p!tx1!sQ0^!sQ+q!#Kv$!u8;!s\0_!s\+rO1S3s!uSEQ3sO2S3t!uW1p-!s%0!~W'!s%/]Q1^Q1_Q!#rH&dSS3u!s1%e<!s-&]!#eS&3v!#qw&bQ1fO1S3wO2S3xO3!#rK&!#r@'dO2S3yO3O3Q1kO2!#W:&O3!#W<2!s+5s!#qO2!#q[94O2!sD/!#rJ,2V!sQ,rf3!#q|0!#X>B!#mm[!#okV2r!#oY~!#oYU2;O2S3z!#iV&3{!#Zy+=!tpH!#m[@g00f;S3|Q!t1+!uiYg00fb!s?4g00gFS3}!s?8jO5S3~Q3~O6!#]ECE!s@<!#o%U!#nq%!#pI&2;!#u>,S40Q!#ny99O6O7!sC;:O6S41O7O7!wYc6Q1~!wTN!#s&E6!srJ!vj]!z^,42!v@;;O6S43!#rXO!sp:<O6S44!#rF-!#cNJ!s+$!#p;$7!s+$8!s+$9!s+$:i2H4__p!#B7$Hi2I4__p!sf%Ii2J4__p!sn%Ji2K4__p!sv%K!#7|ETQ!#py'7O2S45!#9m0!#<R&3O2Q!sB34Q10f4f3O3Q3ZQ1>f:!#Ab3!sz%6f;O2!#ls$!sb'<f4!#qV&7!s/%>Q46!$1E+f7O2fB!t>/!s+J!#qOI!s+$H!s+$I!s+$J!s+$Kf0Q3`Q1B!#C?0rO1S47O!#C?&47Q3t!#C7/Q11Q3sQ2dO!#Fs&1E!s]&8!#I\,6Q1:f^O2Q1FQ3sQ!sB+f^f4f6f<fAfOfRfZf]OC!#hURi2L7__sat10!s7$Li2M!s7&!z4%Mi2N!s7&!z?%Ni2O2_H!yA$Oi2P1Y!s1$Pf1f0O2n20110!s#$12!s/&i2Q1a!sb$Q!sQ$E!s+$F!s+$G!#Jt%3X!#Jt$49!#K,&h!#R5$!#KD2h!#PQ$!#J0&!#SV$Q2h!#J^%!t&0i2R1bn0112R01020101f0f3f2O!#u[$Gi2S2b!uo%S!tW'G!t/$g00hJS4:Q10Q3W!wa$<fKQ2JQ10Q2\f0O!xB$1E!#u3$!#J1&2gQ2ef!$0w$hfS4;!#Tj%!#C>$!sV+2af0!#h,%4<O!#BA&!sC%O2S4=O2O2O1!#DP$!s<$n0!vk&20000O2i2T1z!u\$TfGQ3Bf:O6Q1<fJ!tq&3I!t=%!#VX$4>!tq03DQ!th%L!th,4>Q3C!#Jd&!s;$4>!s5%!tV&4>!tR-100O2Q4:!x%'JQ1<fL!tJ%f0!tI'JO1S4?!v<2!s=&@!tQ&N!tQ-?Q2a!sE&A!tY1?!tY1?!tY3!v$$Rf0Q2hf1!v$%K!tQ$WO!$AM$iCS4B!yW'!t|$M!t|/3\!v?1^!tl53\!#R~%S4C!tg+3\O2S4D!tj-3\!tj<3Kf2O6i2U2Hn!z2$U!s+%!w~%1=fKO1O2ei2V2NL!sA$V!{:/!|o'1!|o6W1!}G%Wi2X3Hb'!s3$X!}I=!}D%i2Y2EQ!s2$Yi2Z2Br!s^$Z!#}G%!#3m&>!v`%a!#|7$f0f=O5!#Tu&XQ1QO3Q4B!s4$^!|7&A!|7+!vr%!{>$!|?&!s8/S4E!y42!sV0!wJ%B!y8-E!#L5'!sI%!y<1E!y<1E!|C3!|>%Q!~4%1Q!s+$1Q4EfA!sB'f4Q2^f0O6Q11Q2`f@!{L%!uR,1Q4E!#lz'!sZ&8Q2k!z4%1Q2uQ1=fB!tO$2\!#n%%JQ!#`z+x!#`r2Q2}O1!#`]$<fF!zS&!vJ&!#f%$4F!z[18!v7&H!v7-FQ37!v'1F!v'1F!}t41<fG!t=&2!s~$;!t51=!t553;!#f/%!{g,;!t503;!{d51!{O$!#^\%3!tF$E!ss$3!t>10!t>&G!t>-3!#kE%!t>,3!t>/O2Q2YQ35Q2ZfHO!#{R74!#V7%4F!#qM,!#h$'39!#bp-!#i_+!#]`@E!#]`2@O1S4G!#]`;<Q!#w=F3;!tx%3;!#sG33?!#fb1!#iX+!#a<53E!so&E!#\>34!$O?%2gQ4!w-'3!|E$!#oG83!v\$<fH!wT$A!ww04G!ww&I!ww-A!su&!ww,A!ww1!#v>34>!wg&>!wg/Y!ub,4?!ub>4A!sd&A!ub5@!ub,!$OF%!sU$!ub;49!sb&!t?,!xuA]!xu/3^!xm;4A!#t|=3K!#@u73K!zV0\!t_IN!t_0O!zN<]!#s15LQ!#;M=MQ4CO2Q!#;/-!#sY1LO!#nE+3cQ3dO!#j`/!sJ$QO1!#ln0!#k]$4H!#l\IQ3eO1S4I!}43!s<$J!ud<T!ud2f1f:O1!yv-H!|Z?!$75%3T!#gd4U!yv+3!#eK%!sU$!yv4!v2$!#g854!$Y+%4I!zz5J!zz,J!zz'I!t&4Q1<fQQ!#8y%gO1S4K!x/1i!x/&R!#8y,K!#g`%O!#8y'KO!}Y4!v8$!#i`-T!#ai%!#i],!uH5!#bB-U!#bB&4LO1S4!$ZM%4M!#iZ6!sI%N!uj,!#BV&4M!uj6!tD?V!tD+OO1S4P!tD&P!tD8!sI$Q!tD,Q!tD'P!tD2Q1<fUQ!#@M,Q!#jT$!t9&RO1S4S!#Ff24R!#@Q'V!wE-SQ2a!sB$!wJ1SO!#5}@!u[+3l!#Ap$!zW&4!zW5!#A|&Q3mO1S4UO1S4V!u\,!t[+aQ4U!t<%!ua0!sm415fZ!ub+WO1S4X!st,X!st-W!st2Q1<fY!vU3[!sq+YO1S4Z!vU4Y!vU+Z!vU-Z!t0$Y!vU3Z!vU5!#T-'!#k$%1!t#&3oO1!}]'p!tv13q!~g$!tC$_Q4<O2Q4=O2!s;/!tX+1Ef1!#O%$!#EV2!s@%!s7%0g00kPS4[faQ1Ef2!sX%!s,$I!s},`!s}0!sK,!s}3!s9&S4\O!#5,%f0Q4\O3S4]eS4^Q4]!s~%!w,,b!w,+_!sZ+3Q4_O3S4`eS4aQ4`Q1Kfc!t4%fa!t/%b!v^$2fc!vX%!#oB'bO2S4!s;-5fe!s@&cO2S4!yQ$!#YJ-S4eQ1Kfd!#qR$4f!s}&dO2S4g!#qu/f!sI&h!sg3i!sg&!v@-6!v@%6!v@'S4jQ4g!tw/!sO&7!sO%7!vi,!t=-!sN-8!sN%8!sN'!tR3kQ1K!u`+!u3$lO2S4m!uE&eO2S4n!vG0e!t=1g!s=&f!t+7o!#s#'!tP%S4p!#ro-!$lB$!#rY1f:!|s&!sp0q!#rI1f;O1!#r32S4r!#r65!sR%!sx0!sR$sQ1Kfh!wb&t!uf&hO!#vy0j!sF&u!t^3v!#v|4Q1Ef=!u\%w!u\,1Ef>!u\41E!$NM$S4x!t#3y!u_01Ef@!u_7z!u_6!sR%!yL%{!ub1|g00m5S4}Q15fn!y70?!y7%?!z0,~Q4xO2S5!#3p$2Q4~O2Q4{!s4'!~6$p!sj0A!sj%A!tL&51!~9/!s<&!u^252!#zQ%mO2S53!#e$+nO2S54!#zW/oO2S55!sg36!#z]/p!vB457!#z`5pO2S58O2S59!v@05:!zh'!uG$B!uG%B!wj$5;O2S5<!zw-!sJ$C!sJ%C!sJ%=!{-3!sJ$D!sJ%D!v7'>!u;3?!{=1!s[$E!s[%E!t#%@!uO5A!xk65@O2S5BO2S5C!uP1DQ!xe%rQ5>O2S5E!wa,!tf+F!sr&5E!#5l0!t]&!~P-!xm%t!u\0F!u#%F!st'G!xm/F!xm9HQ1KftQ!u$%I!xj&t!t5+5G!#3j-v!t=0G!t=%GO!#5%85J!#lA&!$T32pQ10f!vs$K!$SyC!#tT\!$kY'5L!#ov:3O6O7S5M!#pF+7!#ouG:S5N!uS'!#Ar-f0O!$`m$5OQ2O!xm-!#lb$:S5P!#>v%!v\%1AO2!s2&fZ!#gQ%!#jqM!s+$!#`N$M!s+$Ni2[!#ja%!ss%[i2\!s7&!$UN$\i2]!s7&!$^}$]i2^!s7&!$^~$^i2_!s7&!$_#$_i2`!s7&!$_$$`i2a!s7&!$_%$ai2b!s7%2!#`~$bi2c5heq_e!s5$ci2d6heq_y'!s6$dQ!#?/$!#>Y$4bQ4eQ4fQ4iQ4jQ4kQ4mQ4oQ4pQ4qQ4rQ4sQ4tQ!#8814wQ4yQ4zQ4|Q50Q52Q53Q56Q57Q5:Q5<Q5?Q5AQ5DQ5FQ5HQ5IQ5JQ5NQ!wI'!zx%!#oy$!s2%fM!wIg!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#ng$b!s+$c!s+$dO5Q1>!#uG$f1!#;}+!#C-+!#Cl&3!}1%3!#Cl1b!}V0!sK,O!#Cl1!s9&S5QO!#C8&2Q5QO3S5ReS5SQ5R!#Cl2c!#Cl&5T!sZ+4Q5TO3S5UeS5VQ5U!#A}$4cO2S5W!#Ae+4d!#AM04l!#324X!#A5%FO2S5YQ4n!#></g!s?&Z!s]3[!yBr1Kfs!#7E%\!#5b%sO2S5]Q5C!t],uQ5G!u95^!yt/!#74%!~?'FO1fY!yt~!yt5ci2e!}9$y!s5$eQ!xD%!wn%5WQ5XQ5YQ!v_t5\Q!v#1!#:-$!|u+FO1fL!v#~!v#6!s+$e!|i:!|'-Dfa!|G&4!#vg44O1f!#Od'S5_O!$l]&aQ!s3%1Q5_!#LI$!s?&b!ss&5!ss55O1f3!ss,!$]{%5`fbO2Q1<fc!#KK,!sa26O1f4!sa,aO2S5bf0Q5bf!#?}$P!$o&&5afcO2g00mfQ1<fdQ!#Kv+!sz27O1f5!#R8+g00nEQ4hf5Q2ZffO1fOf3!v]%!#V#0!#p^6Q4hO1!sv'S5cO1S5!~]&5d!#V>-!#`:&5cO!#`:&!$^gF!t8-5Z!t8$6!t8%eO1S5f!#`?15eO!$^~<a!tJ&!#`A%O!#[651E!si$S5g!u9&g!u98e!u9[15!#Lg%!u@$7!u@%hO!$a=2!s9%!u=95f!u8+g00ooS5i!$a/5!tJ9i!tJ,8!s-%S5j!u`&j!u`6!x]7u!se$9!u1%k!v#^k!#82%l!sw$:!sw%m!v&5m!xAAk!xA-g010LQ5lQ2Zfk!#;q1j!#;q/<!#;q$<!#;q4!s9&S5nO2S5o!#;@%:Q5nO3S5p!sz0l!sz0=!sz%=!sg'q!s}/!#QV$5rO2S5sO2S5t!t$&<Q5sO3S5u!#<o2m!#<o'vO2S5w!sV&>Q5vO3S5xQ1K!#P`&fl!t@%yQ54Q!#Jd,fmO!#V1/!#PK%!#OQ$zO!#:p3{Q1Kfo!w^&|!#;V%oO2S5}!#=5/q!ti%!sd2~!sd%51O2S60Q5}!tY/Q5;!tZ1q!s>'=O2S61!su462Q1KfpQ55O2S63!t[&pO2S64Q59!so,r!uK&qO2S65!sn56!#XY+!#PA$67!#XY/DO!#XY5!#N:%!sp18!#XY2F!#Ux569!#XY8F!sx2!sR$:!#?g$!w7$6;Q5]!w,0u!w,76<!#XO8H!uR%=!#XO/IO!#XO5J!sP%!#Rq26?!#XO2K!uU7@!#XO8K!{\&6A!uX1B!#Rc%y!|90J!|9%J!}5'S6CQ6>O2S6D!t#&6CO2Q6A!s4&!|}%{!sj0L!sj%L!sj,!#Sg,!s<$S6!v]6G!#XM%xO2S6H!#XM+y!vG1fzO2S6I!sd3J!#XJ/{!v=5K!#XJ5{!xg5L!#XD/M!uA%M!vb'M!#XA2N!sG%N!uL%NO!#XA6O!sJ%O!sJ%OO2S6P!u53Q!#XD5P!s^%P!s^%R!uI5S!x`66RO2S6T!uM3U!x\&}Q6PO2S6V!wX,O!uS'!so'6VO!#XA3!tS$O!#XA/p+01@!u_0Q!u#%Q!sw'XO2S6Y!sk,!s?$S6Z!xj5[Q1K!sv%6TO2S6!#Ii%!s9$!tD+6X!#4U,p+01B!tL0R!tL%R!t3%]O2S6^!t85_!$Ew<!s%%!$V{/!$VY,!s%-3wO1!s$+2Q1iO!$VO&!sc13xQ1jO!$Vk2O!$Vm2!%-y$!$Vr4!%Iy%8!#ZE%7O2S6`O4!$V:-f8!sY85!sY&8O2S6aO4f4!$Wn+8!$Vx0!$Vz[!$TlF0!#[?&6b!$LaB!$S#5Q1yO5S6c!$WhK!$R0+?Q18Q29O1S6d!x~%e!$Wx~!$WxLg0127S6f!y5$zQ26O3!%HKU!uD~!uDP!%Dc,6g!u7O!wm+2!#C\$!uD~!uD'!$[|,!toO1?!y^&h!tw~!tw0!w=G!%Lm3!$^GH!#fB95L!$Z-C!zx%Z!tQ$!%L+$AO2S6iQ2?!{$+!$ZHa3zQ3|Q!%O@K!uB:42Q4!$[-~!to-!$ZhF!{}-!wC_Q6i!w'+!$[;2!$[?'Hf0f2Q2LQ2MO4S6jpB!$[NVi2f4__x!s:%fi2g4__x!sB%g!s+$:!s+$H!#<6B!#@$+!#9}$k!#<v-!#A}-f4f!#OP%<Q12f9O2S6l!sS32PQ!s;5!t+%6O2S6m!sd&<!#>-0Q1TQ6k!sB&:O2S6n!sE1!#mJ/!$[m%5Q2cQ1Af8!#F=$!#OE%8f9!$9}+!sW&!tz$o!$\:$!s?0;O2!%d?$1!tG+p!sI2!s;$qQ11f:!$@S%!th/!s+V!$\~Hf!s+$g!#ol$!s+$H!%Oa%1!#A{&!~9%r!#C>+!#B1%sQ6!$~4%!#Bv%S6tQ1F!$8&%!sO&!#CL$!#Bf$f3f4f6f9f;fXf\fef{f~OD!zI$!#lG~!#lG>!#om$df:f;f8f9Q5oQ5pQ5tQ5uQ5wQ5xQ5yQ5{Q5|Q5~Q60Q62Q63Q66Q67Q68Q69Q6:Q6;Q!#OT16=Q6?Q6@Q6BQ6DQ6GQ6HQ6JQ6KQ6LQ6MQ6QQ6SQ6UQ6WQ6[Q6\Q6_!#w<9!#w2D!#u~,5L!~\%!~MB!%Wp&5O!zB/1!#JE/!#uq%!#jU&!#bx/RO1fP!#]0%6u!#gk$6ufG!#q^~!#q^E!x=&!t|3<!#]N'6vO1Q10g013=!w2$5!#Qi%kQ5qO2Q5rO2S6w!#Ov%0O2S6xO2Q15Q5sQ6xO2g013YflfkQ!#\7/f0fj!#\`%!tJ2=O1Q6w!vI'y!#3F'0Q6yO3S6zeS6{Q6z!z,%eS6|!z4~!z47!#m&'6r!}j&fe!x5~!x5Bi2h5heq_!x>%hQ!v:%!v3~!v3B1!#PS&!{J$S6}!#4z&X!{Q~!{QG!v9~!v9Lf!$Ut$fE!~W~!~WI!v+~!v+B!#@p+!%]$7!#T{$q!#S]E!#C{>!#P/$26Q2@O3!#R60!%-t$6~!#N7&70!#8Z'70!$xQN!u@-1Q2g!%],$!%\y$!s6$1f2O2S71f3!#8t5!#?K%f0p+01@fE!#3P&K!%]+T!s+$!y-~!y-`!#bq$wO!%7k,xO!#bn0y!#CB2!#bh/z!%5>?!#cN/120Q4}Q6EQ6FO2S7!#^6'!$995!#bp&7!#kF%!#:t%}!#a<&NO!#pJ/N!sU%!#^K174!#@$=!#IVB!s%%!#^/1u!s+$vQ3yO3Q1hO!%6#T!#]X%:!#]X%9O2!#]U$!#^0'2!sV86!sV&:!sV$5!sD&6af:!#^,0!#_P+!s_&3!sQ'`!sQ3!#^VY!#^%D!#]hW8Q!#]`$!#W$~!#W$M!#4-,5!#YNU8!#[?~!#[?1!w&L28O2S76!#_vU!wj,!#[lR!&%OD!#X6:0Q44!#X6~!v#-!$BQ8=!%7r$!tNX2C!s|;>!s|G!#Y#B3|!#bx,7!suD!{%-77!#YS9!%5l^f!#Y4$i2i4__x!s:%ii2j5__x1!#8e$j!#Nd%B012!$},$I!#7&KVQ1WQ6p!#9y0!#Y%$!#X<1TQ!#Xw'=!#Xw=;!sB3>Q6of>!#X438O2f@!s<%6qfB!#LY'7f8O3Q6p!s5&9f:O3!sw/!s+P!#W}Ti!s+$j!#R+$!s+$!%6=%!#X7$6rQ6}Q!#Wt$6tQ1F!#IX%!#Wn6!#sn&6tO!#s{&A!s3$f3f7!#X#%ef{f}f~OF!y+$!#A/~!#A/?O;O4i2k1!s5%k!$0W%!&GZ$!#>E%Q5mO1O2S78!uD$f:Q78O2O3eO9!sU%!#SK3;O2O1Q6vO3!%$a$!#RH2f<!sG$10Q1<fk!#w/%>O1Q!%3^&O!%%#&T!sa4!t&$S79!%%q$<fj!$0|,1EQ79!sf%!$1N=>!#T=$>!#@k&!#@~+!s9&S7:!zS+<Q7:O3S7;eQ7;!s{,!$Z:&7<!sP+>Q7<O3S7=eQ7=!$1s2o!$1s&7>!sW+@Q7>O3S7?eQ7?!$/C%zO2Q6!$1j&55!#CH+5frQ58!#Db4K!$13%!#E<%qO2S7@!$,L/s!$,L5!s^%61O2Q7@!t<'>!t</sQ5B!s\7rQ6!td+fr!#E80frO!$21/!$WC%fs!#Ds4!$1:+E!#{S$!$17,FO!$175!$Vc%!sj1!$140H!$-]4!$118H!sr2!sO$K!$0m%!uQ&uO!$b^0w!vd8!$1/6J!uG1!$/r&!uG&6F!u;>!#Hp$!u;:73!u#072Q74!#K/%z!t?-f{!v[1f|!vV?f}!%[tE}!vL5!uc$6O!u_/6R!u[,X!u[>6]!#LJ@^!#LJ5YQ6Z!yp+6Y!s1,s!s1+!$,3'!$'e0S!~K%S!~8'AO!~N-S!#LN6!$,&%B!tX$!t'%!s6$!t8+7!#ki'!t@&D!t@0T!t@%T!t&'!t+1!#=/0!&3d8!#Uh&!$'8-!sC+q!%Zc0!#V-e76Q3zO3S7B!%QjO!#B+B1~Q7B!#yg3!#CE85O6!#AiU!&A^11Q71f!%8}%1Q2g!&5/&f!%O=/!yl$!#>Z4:f0Q5i!#el2TO1fR!#ek$!xI&!xy$fMfFO!$^l$!#i9~!#i9E!s+$!%B{$!%LK$Oi2l2Sb!s2$l!%Bf<!sX$W!#<U%Pf0O1n20!%;V'!s-$!sZ$i2m1o!sS$mi2n3H!$`O%ni2o2H!$VX$oi2p2!s>&pi2q1!s=%qi2r1!tt%ri2s3Hv!t;%si2t3Hv!&Fh$t!%C~'!tJ%1!tp/!%DS$u3Hop!s3$u!%DS1!sS6v3Hb!%DH$v!sS?!%OF'O!s+$!%F-2!t#6w3Hb!s3%w!t#HU!s+$GQ34!%?'$33O2!$TO%!sA&!%OS/0f0!%C`$212G!s+$Si2x2R!s8%x!s+$CQ1Q!#A'&@Q1=!$r-$ei2y2EI!sH$y!t$$Z!x<41!x<'!x7%!sL$C!sLHxi2z2R!wr%z!wr2!yd4i2{2HR!s2${!u`%i2|1!%J1$|i2}2H!zU%}!s+$Ri2~2h!%Iu$~i301hpB0130o").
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
Proof. ltac2:(KReplay.run1z (kr_t_RefInflateSafeT ()) [] "##%/p%1g015<g016_S10g018?g0000g019VO2S11g002_S12g008Ng003=S13Q13g003bO1O1S14!s,%5Q12Q!sB$!s%4!sH$!s$/S16g00R[g00S5S17g00SUS18O2g001HQ17g01;4Q10Q11Q15Q16O4Q18O3dO5o").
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
  || (op =? 203) || (op =? 77).
Lemma lens_sym_cases : forall s, 0 <= s < 288 ->
  let '(op, v) := sym_entry LENS s in
  (op = 0 /\ 0 <= v < 256) \/ (op = 96 /\ v = 0)
  \/ (16 <= op <= 21 /\ 3 <= v /\ v + 2 ^ (op - 16) <= 259) \/ op = 203 \/ op = 77.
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
