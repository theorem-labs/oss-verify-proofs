(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeT.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateSafeT () := KReplay.lz_vm "##\AI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s~,4Init5Logic2eq!sz>6modulo!sF<3pow!tC@2!sD=8positive!sKI3!uo>tC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit1Z?RefInflateSafeT8TBLfacts6lneedg!t,|T_root!w_83and00!v8G1!tm{<!ut%_range!uz|r!w%%!xL;;lt_ge_casesC9!tR`<!tO'tate9code_bits!{~9or00C4!tc&9micromega9SatDivModCZ_mod_nonneg!s,&!u<<>pow_pos!sN&!tA84True!}C>:pow!sf&K!sf19Datatypes4list02I!u/5:ZM!s1';!t#%!v_$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#5u2!sF3!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'!{:7!su%5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA!y5=6option!{cF!t7$3!u%E2!vCF5!sJF3!x:<8B!sJ&!sH6!|/-CZ!sT$Checker_soundK!#>d:!|/>bool!#:J-!sF81!tZA=!tZ0C!{y<4find!#:'z>rep_root_apply!t5{9!t1$cell!t0{:ridx!#=O%9!t1oD8is_linkb!#<{n7code_op!#E?<su!t?p8!t?$val!t@=add!{8B2!#Gx9x00!tzb@InftreesCoverage5nsymsC!#;T;fst!tAs9sym_entry!tE=snd!#>$J4!#5n=3Pol!#7$-!#Jg53!#6|H!#9vF:!sJF1!#;-A2C!xi76eq_ind!yj=div!s_88!s_%_r!~n{=same!#50$idx!~qqT<sub!#3u+!vW5!#GZ/div!#GZ1!v/79False_!#89}8sub_cell!}{85!tN$00!#8P{T_rep_sub!#>mD!#?8E4!zM<sym!x\r:!x\&mod!t$stblb!#?l%!#8:rtype02!u#b6ZIface7arr_get!#:/olenfix_a!#=Eq4tblb".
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
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeT ()) [] "#&qpp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%$g000NS11g000jS12f0O2S13g001HS14!sH%1bS15f2g002BS16g002_S17g003=S18g003bS19O1O1S1:f1O2S1;O2Q15f3Q1;O2O3g004GS1<!sl$4cS1=f4O1O2g006Bg007aS1>Q11Q17Q19O1p,4rootO2Q1!s2'Q!t@$8<S1?Q!s%&!tA&@!s,%AO2S1B!sz$8af5O1Q1>Q!s|0Q1=f5O1!s|$!s2&Q1AO2!s7$g00:FS1C!s<%!sO&O2!sk86!sk-6!sk/Q1C!s7%!sJ+<f6Q1=f7O1O2f0!sq58!sq-8!sq3!sJ&9!vI&;eS1Df9g00<JS1Ep,3getQ15f:Q16Q1:!vT+S1FO2!v4%G!s`$=`S1HQ1<f9Q1G!t,&Gf9!t9%!s?$:Q!sw/;Q!sh,I!sV&If:!uG%;Q1=f<!uG'!s6$!sa-<!sa-J!tK$>:S1Kf>!tr%f<!uV+2f>O2S1L!s3%!sE&=O2S1M!sH'Q15f@!s@&!sS$NO2O2pB1000!s+%Q!t%%!sX$!sp+N!sf7?O2S1O!sf7?!u%$!tb&?!sb,FO2S1P!sp,A!s9&Q!si1g00>kS1R!wH1SQ1<!s^$:O2S1T!sl%!{>-<!t1'!sq/S1U!t='!s]$Vg00?SS1Wg00?oS1X!t2,f1O3pB0000i202HapB0120S1YQ1VQ1WQ1P!t#+!s>$ZQ!tp$fAO2Q!t]'fBO2S1[!t['!vE$C!v@5!sv%XQ1:fD!tE,!t?%!sD'!x1-DO2S1\!sk-120p-!#3x%!s%/g00@SS1]g00A3S1^g00A_S1_g00BKS1`!sI%C4S1a!s1&]S1bQ!s%'g00D<S1c!z&%dO1S1eO1S1fO2Q!sc$Q!s^$Q1eO2S1g!s4'cO2S1hO3S1iO3S1jg00D[S1k!zj$EGS1lQ1^O1O3g00EgS1m!s5$g00FGS1n!si$n!t]%FeS1oQ10O1f2g00GCS1pQ10f3O2S1qO4f1Q!sW-Q!sC%5O2S1rf6Q!sa&O4f6!sG06O2S1sf4!sG,O4O4g00GaS1t!s9$g00H?S1ug00HcS1v!s;'INS1wg00ImS1xQ1xg00JMS1yQ1uQ!sL&Q1wQ!sB$Q1yg00JmS1z!sB:KQS1{!u`%L<S1|!tq$2O2S1}g00L_S1~Q!s<&:O2S20!tt$MFS21O7S22g00MfS23Q1xO1!tQ:Q!tL9Q!tG$Q!t7$NHS24g00NoS25!s<$9O2S26O4Q!t7%7Q!t2+!ssAQ1~Q!si&?Q18!s%$!#9:$28O1O2!sx&O8O8Q!u,C!s=922Q!ufaQ24!tq'8!#;&,2!ui$:!to&!ufY?!uf/;O1S2<!ui+S2=O8O8S2>!u6`26!tA-@O2S2?!u%4!s}W?!v519O1O2S2@!t&Ig00ORS2A!wUV!{C%7!t@+B!tV$!wM'S2Cg00P6S2D!sk7f8O6S2E!urE!{#K!v|&!um'S2FO8!s$,g00PZ!sd,yO2S2Gg00Q<S2Hf0f2g00QnS2Ig00RHS2Jg00RhS2KO2S2LQ14Q!s9$S!sR$O2Q2KO3dg00T4!u{$2f1O3S2MO4S2Ni214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__p!sz%:!#9U7!#;,+!x'$O!#;,$f6!#:}2!sL'4O2S2P!sL&8!sL3<f2f5O2Q11f6f4O2!#CQ0f6O2!#AV$!sq$5O2S2QQ1<f6f7!sp1!s+>124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0Q1BQ1FQ1\!#BX/E!#BX%S2R!#Gh'Q1=fEO1fDf2f4f8f;f@fCO=i2;7__arith!wi$;i2<6__sat3!s6$<i2=!s6%4!s6$=i2>!s6%5!s6$>i2?!s6%6!s6$?i2@!s6%7!s6$@i2A!s6%8!s6$Ai2B!s6%9!s6$Bi2C1X!x&$Cf!zn$1Q1Jf;O2Q1Df<!#A],HQ1<!s70!uP'!#Dw&!sG$=!sG7=O2Q1<f>Q1=f?!#F,+>!sR+g00TSfAf@f?Q1KfAQ1O!x0+AO2S2S!#@f/@O2S2T!#E1-C!s@&!sS$U!#E16AQ!sX$!sp+2U!sf7BO2!sc7B!#En%[Q!#E\-D!#E\$2V!sW3SQ1UQ1YQ!#Cq'D!#Cq-EO2!#Cn/F!#Cn?G!#CnEG!sh0!sJ$!s%%!#Aw$Q!#Ap%!#@k/2O2S2Wf1!#@k+Q!#@b%!#5t;F!#6>M!#84927Q2F!#=o&GQ2N!#4g$!#4[$!#4R$!#4J$!#4B$!u>'<f0f1O2Q2O!~K'2f!z2$<f2f3!v^3!}w/f0!zC'Gf8fFO!|T%;!|j%!|`%!|V%!|L%!|B%!|8%!|-%f=f3O6Q14Q10!~@'QO1S2X!~N,@!xw&Y!#F'%V:S2ZQ1Qg00W\S2[fA!#Pj$!#Qw3EQ2XO1S2\!zJ%2\!#Q+'>!#8V'Y?S2]!sN&^Q2KO3!sD&10!#3{/!zb%S2_O1S2`O1S2a!|n'3!tI4g00ZWS2bQ!sP%c!tN&cg00[kS2dQ1A!#MX+2e!tb+1Q1Fg00\HS2f!sb&g!sb$g00]]S2hQ2g!zS%Q2c!w^$,4used!|e%!wm'!uR%Q2^g00^:S2i!tp&1Q!u&,2Q1Hg00^ZS2j!xu'!u;%3!x~$g00_4p,2ty!#Uu$S2k!v6,2b!v6,C!v6&lO1S2mO1S2ng00`J!s{%g00`g!sm$f0O2S2oO3S2pO3!so'fQ!sZ%qg00bA!tW&!sL%rO!z8$i2D1s!zm$!~D$!s]%c!w/$8!s%,28!#Cu$sO1!s/%tO!zv-O!#X-72a!w]&a!y,3Q2]!wD&u!y$4!u#&v!xk=Q2n!t#&nQ!xJ2Q2q!sA&hQ2q!x8'n!x8DuQ!x3/v!#9,/!x-/!wk82VO1S2wO1Q!w@2!s9$!w,&!w$3nQ!va3Q1<fBQ1=fC!#[%8E!sw$S2x!uX&x!vt8RO1S2y!|v>F!#=s'zO1S2{!w-?bQ!sK%|!tA&|!w65f!sI&}!w>,}!w>'|!w>Dy!w>0{!w>Q15fG!uC+~O1S30!wH3!s<$!wK=|!wK6!vk/zO1S3!#F@$S3!zd2!t%$4!v\>3!su$1Q30!vT431!vL+31!vL&30!vLC32!vL$S35!sp&!tM,!vOLH!#3T$36O1S37O1S38!vR2!s<%9!vR;30!vR2Q1<fFQ1=fG!zu'!v]'!sp%:!zJ>I!x,'3;O1S3<!zJA!sK%=!vt&=!zJ7!sI%>!v|,!#ac%Q3=!v|<S3?!u&-!sg$@!zU/!u#/J!u#+AO1S3B!wFTK!sg+CO1S3D!wC3!s<$E!zo<bQ!tG%F!wK2S3G!u4$!sC$H!uB$IQ2Jf0O2S3I!uU-!t-$Jf0O3Q2J!s>+!tn,M!tn+KO1S3L!sP$!sM$f1!x7>O!s]+MO1S3N!x7B!sK$!#GI%3O!x78!sI$P!x7,P!x7'O!x76S3Q!|8/f2!x-;P!tv+RO1S3S!x-TQ!sg+TO1S3U!x-3!s<$V!x-?!tG$W!|S4!u-$3!u-$i2E2RNpB112Ei2F2RL!s2$Fi2G1!s1%Gf1!x&6L!tj+XO1S3Y!#4f%Z!sQ'K!s7&[!x29N!se+\O1S3]!x2B!sK$^!x2&^!x28!sI$_!x2,_!x2'^!x28`!#8j0K!#5D%a!s{&!yl,!wt@3W!wZ3!w8$b!#5#;O!wR+S3c!tQ%f1Q2LO1Q3Q!s~-!yC+3S3d!v253W!v&&W!#8=4b!uz,b!uz'W!uz4S3eQ3a!#6@$!wb2R!wb+f!#u&+3S3g!wb7!s],S!s]+hO1S3i!tp&i!wt8!sI$j!tx,j!tx'i!tx4Q1KfU!#N{%S!s7%1Q12f!#QJ,!sB$T!sB,Q15fW!s=&UO!#6},!xc'KfV!t|$!sq&VO2!#Qc/X!#:W%k!s^3RQ1:!uk0V!uk+lO1S3mO!#Qr+!sN0W!sN+nO1S3oO!#R5/!sQ,3kO1O1S3p!u&5!#RF+!t$0Y!t$+qO1S3r!#RaDQ3rO2S3sO!#Re1KfX!vR&W!w,-X!w,2X!w,1Z!s=&Y!w,9Y!w,/Y!w,2[!w,&t!s^3!#Uj3[!vv-f\!v[1f]!vJ?f^!#UjE^O2S3u!v-1p-!s%0!~^'!s%/]Q1^Q1_Q!#rR&b^S3v!s1%cG!s-&h!#e]&3w!#r%&bQ1fO1S3xO2S3yO3!#rU&!#rJ'dO2S3zO3O3Q1kO2!#WA&O3!#WC2!s+5s!#qY2!#qe94O2!sD/!#rT,2W!sQ,rf3!#r-0!#XEB!#mw[!#ouV2s!#oc~!#ocU2;O2S3{!#i`&3|!#[$+=!tpH!#me@g00dFS3}Q!t1+!uiYg00dm!s?4g00eQS3~!s?7f5O5S40Q40O6!#]LCE!s@<!#o3U!#n{%!#pS&2;!#uH,S41Q!#o'99O6O7!sC;:O6S42O7O7!wYc6Q1~!wTN!#s4E6!srJ!vj]!z^,43!v@;;O6S44!#rbO!sp:<O6S45!#rP-!#cUJ!s+$!#pE$7!s+$8!s+$9!s+$:i2H4__p!#B>$Hi2I4__p!sf%Ii2J4__p!sn%Ji2K4__p!sv%K!#7|ETQ!#q''7O2S46!#9Q0!#9|&3O2S47Q!sE34Q10f4f3O3Q3[Q1>f:!#Al3!s}%8f;O2!#l}$!sb'<f4!#qc&7!s/%>Q48!$1R+f7O2fB!t>/!s+J!#qYI!s+$H!s+$I!s+$J!s+$Kf0Q3aQ1B!#CI-!#?g+_!#?g&49O1S4!#sU%2hQ4:!#@l'Q!sB%;!#Cc1Q11Q4;Q2eO!#GG&1E!sQ&!#TM,3uQ1FQ4;Q!s;+f^f2f4f<fAfOfRfZf]OC!#hzRi2L7__sat10!s7$Li2M!s7&!zR%Mi2N!s7&!z]%Ni2O2_H!y_$Oi2P1Y!s1$Pf1f0O2n20110!s#$12!s/&i2Q1a!sb$Q!sQ$E!s+$F!s+$G!#KA%3Y!#KA$4=!#KR&i!#RZ$!#Ki2i!#Pv$!#JU&!#S{$Q2i!#K'%!t&0i2R1bn0112R01020101f0f3f2O!#v$$Gi2S2b!uo%S!tW'H!t/$g00fUS4>Q10Q3X!wZ$<fKQ2JQ10Q2]f0O!xK$1E!#uX$!#JV&2hQ2ff!$1G$g1S4?!#U7%!xo%!sV+2bf0!#hR%4@O!#Eg&!sC%O2S4AO2O2O1!#lq$!s<$n0!vk&20000O2i2T1z!u\$TfGQ3Cf:O6Q1<fJ!tq&3J!t=%!#V}$4B!tq03EQ!th%L!th,4BQ3D!#F<$!s;&4!#u0%!tV&4B!tR-100O2Q4>!x%'JQ1<fL!tJ%f0!tI'KO1S4C!v<2!s=&D!tQ&N!tQ-CQ2b!sE&E!tY1C!tY1C!tY3!v$$Rf0Q2if1!v$%K!tQ$XO!$Au$gNS4F!yW'!t|$M!t|/3]!v?1_!tl53]!#SK%S4G!tg+3]O2S4H!tj-3]!tj<3Lf2O6i2U2Hn!z2$U!s+%!w~%1=fKO1O2ei2V2NL!sA$V!{:/!|o'1!|o6W1!}G%Wi2X3Hb'!s3$X!}I=!}D%i2Y2EQ!s2$Yi2Z2Br!s^$Z!#}l%!#3m&>!v`%l!#|\$f0f=O5!#UB&YQ1QO3Q4F!s4$_!|7&A!|7+!vr%!{>$!|?&!s8/S4I!y42!sV0!wJ%B!y8-I!#O['!sI%!y<1I!y<1I!|C3!|>%Q!~4%1Q!s+$1Q4IfA!sB'f4Q2_f0O6Q11Q2af@!{L%!uR,1Q4I!#mG'!sZ&8Q2l!z4%1Q2vQ1=fB!tO$2]!#nN%JQ!#aG+y!#a?2Q2~O1!#a&$<fF!zS&!vJ&!#fN$4J!z[19!v7&H!v7-JQ38!v'1J!v'1J!}t41<fG!t=&2!s~$<!t51>!t553<!#fT%!{g,<!t503<!{d51!{O$!#_%%3!u]$E!ss$4!t>1!x^'G!t>-4!#kj%!t>,4!t>/O2Q2ZQ36Q2[fHO!#{w74J!#<O%J!#qr,!#hM'3:!#c=-3<!#^,HF!#^,2AO1S4K!#^,;=Q!#wbF3<!tx%3<!#sl33@!#g/1!#i}+!#ol6!#Vj%3F!#\c34KO!#?~'K!vq'FO2!#ol:3G!y?%H!wT$!#9<04K!ww&I!ww-B!su&!ww,!#9</!#vc54B!wg&B!wg/Z!ub,4C!ub>4E!sd&E!ub5D!ub,D!{|'E!ub=4=!sb&!t?,!xuA^!xu/3_!xm;4E!#uI=3L!#@u73L!zV0]!t_IO!t_0P!zN<^!#sV5LQ!#;M=MQ4GO2Q!#;/-!#s~1MO!#nj+3dQ3eO!#k,/!sJ$RO1!#m;0!#l&$4L!#m%IQ3fO1S4M!}43!s<$N!ud<U!ud2f1f:O1!yv-L!|Z?!#e6%3U!#h14V!yv+3V!{T'U!yv6!v2$!#g]54!$X9%4M!zz5N!zz,!#?j&4M!t&4Q1<fQQ!#8y%hO1S4O!x/1j!x/&R!#8y,O!#h,%O!#8y'OO!}Y4!v8$!#j,-T!#LN%!#j&,!uH5!#eh-U!#M#'PO1S4Q!ub&Q!#j#6!sI%R!uj,!t~'4Q!uj6!wj4m!wj&m!#k'7lO1S4S!t&,S!wr'm!t&2Q1<fU!vl'nO1S4T!#F:3n!#?}'V!vq-TQ3o!vq1TO!#5L@3p!u&&p!u&8qO1S4U!u&,UQ3s!tz2!sU,!w:,Z!w:+VO1S4W!sg,!#lv%Q2bQ4V!tb%!st+Q1<fYQ!#B{,Q3tO1S4XO1S4Y!uy34X!uy+Z!uy-Y!t%$X!#Bq2Y!u~5!u+4\!yq+!t~+!sE/]!uK+ZO1!u=-Z!u=2!sX,^!sX&!~<$!tx$_Q4@O2Q4AO2!s;/!u5+1Ef1!#NV$!#E'2!s@%!s7%0g00iRS4[faQ1Ef2!sX%!s,$I!s},`!s}0!sK,!s}3!s9&S4\O!#4Z%f0Q4\O3S4]eS4^Q4]!s~%!uO,b!v%+_!sZ+3Q4_O3S4`eS4aQ4`Q1Kfc!t4%fa!t/%b!w;$2f!$<b%!#l_'bO2S4!s;-5fe!s@&cO2S4!z#$!#Y:-S4eQ1Kfd!#no$4f!s}&dO2S4g!#o:/f!sI&h!sg3i!sg&!v@-6!v@%6!v@'S4jQ4g!tw/!sO&7!sO%7!vi,!t=-!sN-8!sN%8!v~'k!u>5lQ1K!uc+!u6$mO2S4n!uH&eO2S4o!vJ0e!t@1!$?Y%ff!tY%!t+1pg00jnS4q!sP%4kO2S4r!xh,!th+s!sw&4r!w`1Q1E!$lg$!s=+!yq%i!u^0:!u^%:!yq5!s9+!tf1tQ1Kfg!wa&u!ub&gO!#t=0i!sF&v!sd3w!#t@4Q2b!$l{$S4x!#x@-f=!~&%!#x&/f>!}g&!s|0y!#wy1f?O1!#tZ2S4z!#wf5!sR%!sx0!sR${Q!w?%l!vK0>!vK%>!y|,|!vN,!s<$S4}O2S4~!w8'|!wZ5!t>$S50!w]2n!t80@!t8%@!sR%1!w`1@!w`852!#x0%lO2S53!#e5+m!vd1fnO2S54!sd35!#x9/o!v]456!#x<5oO2S57O2S58!v^059!xJ'!uD$A!uD%A!uD%:O2S5;!xY-!sJ$B!sJ%B!sJ%<!xh3!sJ$C!sJ%C!sJ%=O2S5>!u>3?!xz1!s^$D!s^%D!s^%@!uR5A!y165@O2S5BO2S5C!uS1D!uS&!t`%O2S5E!uD,!t=%!u521EfE!sP%!$qf25G!t~01EfF!zz65H!to6!sR%!zF$5I!tp1JQ1Kft!vZ0E!uz%E!sX'KO2S5!$uG%ftO2S5M!|$1h!t/&Q2b!t6,!$uo/v!sQ0G!sQ%G!|'+5O!ub3P!#m>&!$U72pQ10f!v>$Q!$T}C!#uQ\!$l`'5R!#ps:3O6O7S5S!#qC+7!#prG:S5T!uS'!#C&-f0O!$at$5UQ2O!wk-!#m\$:S5V!#@]%!v_%1AO2!s2&fZ!#h0%!#kPM!s+$!#a,$M!s+$Ni2[!#k@%!ss%[i2\!s7&!$VR$\i2]!s7&!$`%$]i2^!s7&!$`&$^i2_!s7&!$`'$_i2`!s7&!$`+$`i2a!s7&!$`,$ai2b!s7%2!#a]$bi2c5heq_e!s5$ci2d6heq_y'!s6$dQ!#@9$!#?c$4bQ4eQ4fQ4iQ4jQ4lQ4nQ4pQ4sQ4tQ4uQ!#9=14xQ4yQ4zQ4{Q4~Q52Q53Q55Q56Q59Q5;Q5?Q5AQ5DQ5EQ5GQ5HQ5JQ5LQ5PQ5TQ!wI'!z{%!#pQ$!s2%fM!wIg!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#oF$b!s+$c!s+$dO5Q1>!#vD$f!#F6+!#D8,!#Dv&3!}4%!s,$!#Dv,b!}Y0!sK,O!#>'1!s9&S5WO!#DB&2Q5WO3S5XeS5YQ5X!#Dv2c!#Dv&5Z!sZ+4Q5ZO3S5[eS5\Q5[!#C/$4cO2S5]!#Bo+4d!#3M-fQ4m!#:l4^!#B<%FO2S5_Q4o!#?G/!#?g%5`!s]3a!yBN!#;u$kO2S5b!#;u+l!#;u1mO2S5c!t63d!#;u/n!#7X4e!#7X/!#<^/!sF$f!#9;%5!~|$g!#97+5:!#9315<O2S5!#G+25i!#9//5=!tQ5j!tQ1>!tQ3k!#:f+!#<e%l!#:f/C!#:f6!#<3%m!t]3n!#:f2E!#:f6o!ta1F!ta3pQ1KfsQ!#<e$q!wX&s!yD+5K!yO/uQ5!%1E3S5r!~2/!#:a%!#6U&FO1fY!~2~!~25ci2e5heq_y!s5$eQ!|Z%!|+%5]Q5^Q5_Q!zuP5bQ5dQ5eQ5fQ5gQ5iQ5jQ5kQ5lQ5nQ5oQ5pQ5qQ!v#1!#=[$!#53'FO1fL!v#~!v#6!s+$e!#5#9!#4A,Dfa!#4]%4!#{\44O1f!#Ua'S5!y0$HQ1<faQ!s3%1Q5s!#Qi$!s?&b!ss&5!ss55O1f3!ss,!$r[$Q5tfb!{]$fcQ!#Pk+!sa26O1f4!sa,uO2S5vf0Q5vf!{R%P!$tD&5ufcO2g00k_Q1<fdQ!#Q>+!sz27O1f5!#X5+g00l>Q4hf5Q2[ffO1fOf3!v]%!#[M0!#uS6Q4hO1!sv'S5wO1S5!$aw%5x!#[t-!#e/&5wO!#e/&!$d%F!t8-5`!t8$6!t8%yO1S5z!#e415yO!$_s<b!tJ&!#e6%O!#`'51E!si$S5{!u9&{!u98y!u9[15fh!#\-'f7!u@%|O!$fW2!s9%!u=95z!u8+g00m_S5}!$fI5!wo7v!tC$8!tK%S5~!uY&~!uY6!u19j!u1,9!u1$60!v#^k!#<H$61!sw$:!sw%2!v&4!s9%!xA<!tQ%!v/,n<Q61Q2[fk!#@/1j!#@//<!#@/$<!#@/4!s9&S63O2S64!#?V%:Q63O3S65!sz0!#Tc0=!sz%=!sg'6!s}/!s<$S67O2S68O2S69!t$&<Q68O3S6:!#A,2m!#A,&6;O2S6<!sV&>Q6;O3S6=Q1K!#Tz&fl!t@%!xs%2f!$n}%12Q5!#^o/pQ54O!#:f26?Q1Kfo!wT&@!si&oO2S6A!#AA/q!t_%!sd2B!sd&!#?$$:!tW%CQ6A!tP'h!tP/qQ5>!sj5DQ1KfpQ5!v<$E!tP&pO2S6F!sa'!u]$!s9$G!sv/!#]>%fqO2S6H!t$5I!#YU%r!tF$S6J!wX,C!wn'K!su&6J!vU,mO!#Y'0tQ5KO2S6LQ5!uz6MQ1Kfr!v`&N!u6&rO2S6O!v`0t!v`8P!#]A8G!yH%Q!#]A/HO!#]A5I!u@%!s|1R!#]A2J!#A]56S!#]A8J!sx2!sR$T!vj&w!{\0I!{\%!tR&O2S6U!w&,!s<&S6V!w&'!$Z`1Q1E!t;'!w60y!t20K!t2%K!t2,W!se,!s<$S6X!uy5Y!#HG%wO2S6Z!#HG+x!va1fyO2S6[!sd3\!#HG/z!vZ5]!#]>5z!vU5^!#]8/L!uA%L!v7'_!#]52M!sG%M!uL%`O!#]56N!sJ%N!sJ%a!up5b!#]25O!s[%O!s[%c!uF5d!xz66c!uG5e!#ID+!tP&f!#ID/OO!#ID5P!zb7g!#IA2Q!zb7h!#]%8Q!zb7iQ1Kp+01@!vN0P!uq%!tR&S6jO2S6k!sw%!sT$!zS2!s\%Q!s\%!t6$S6!#6a%m!~++p+01B!sW0R!sW%R!t5'n!uh5o!$KJ<!s%%!$\N/!$\+,!s%'3xO1!s$&2Q1iO!$[u&!s^13yQ1jO!$\92O!$\;?!%OF%8!s65pQ10f8O2S6pO4O4f2!$\Q,!sqB!sa$7O2O4!$\E-!t3,rf4!$]]+8!$\g0!$\i}!$ZE,!%JxL!%-%$@!#G]%!$\sc!$\QF0!#b#&6q!uID~!s=7O5S6r!ubL!$Ym+?Q18Q29O1S6s!{f%t!$_]~!$_]Lg00o^S6u!{L${Q26O3!$Y53!x@E!uD~!uDP!%LR,6v!zQV?Q2<!zLi!uDi!%Rc3!$d3H!#k195R!$_rC24g010!%9-$!%Qz$AO2S6wQ2?!y/+!$`4a3{Q3}Q!%U6K!uB:43Q42!$`r~!to,!$`TF!z+-!wC_Q6w!w'+!$a#2!$a''Hf0f2Q2LQ2MO4S6xpB!$a:Vi2f4__x!s:%fi2g4__x!sB%g!s+$:!s+$H!#<OBTQ47!$`y%9!#=40!#?M-!sB5!#C++f5!%G9$!sl&:O2S6y!sS32QQ!s;5!t%%8O2S6z!sE4!#r+/!$aI%5Q2dQ1Af!$L\'4Q10f8f9!$?>+!sW&9O2S6{!$an$!s?0;O2!%j$$1!t{+|!sI2!s;$}Q11f:!$El%!th/!s+V!$bZHf!s+$g!#tN$!s+$H!%UG%1!#B+&!~+%~!#C{+RO1O2S70Q6!#RY%!#CE%S71Q1F!$=C%!sO&!#D6$!#Bo$f3f4f5f7f<fXf\fef{f~OD!z<$!#q%~!#q%>!#tO$df:f;f8f9Q64Q65Q69Q6:Q6<Q6=Q6>Q6?Q6@Q6BQ6CQ6DQ6EQ6IQ6KQ6MQ6NQ!#PI16QQ6RQ6SQ6TQ6VQ6YQ6ZQ6\Q6]Q6^Q6_Q6bQ6dQ6eQ6fQ6gQ6hQ6iQ6kQ6o!#{v9!#{lD!#z`,5R!~O%!~@B!%]Y&5U!zB/1!#I@/!#zS%!#jy&!#cD/RO1fP!#][%72!#h7$72fG!#v@~!#v@E!x=&!t|3<!#]r'73O1Q10g010d!w2$5!#RJ%kQ66O2Q67O2S74!#PW%0O2S7!~d$5Q68Q75O2g011@flfkQ!#\[/f0fj!#]+%!tJ2=O1Q7!#gc%S76!#3F'0Q76O3S77eS78Q77!z,%eS79!z4~!z47!#mN'6~!}j&fe!x5~!x5Bi2h5heq_!x>%hQ!v:%!v3~!v3B1!#P\&!{J$S7:!#4z&X!{Q~!{QG!v9~!v9Lf!$XQ$fE!~W~!~WI!v+~!v+B!#@c+!%bf7!%b\$q!#SME!#Cn>!#N%$26Q2@O3!#P00!%4S$7;!#L1&7<!#8Z'7<!$~0N!u@-1Q2h!%bk$!%b_$!s6$1f2O2S7=f3!#8t5!#?K%f0p+01@fE!#3P&K!%bjT!s+$!y-~!y-Z!#cL$vO!%:n,w!#cI1x!#C<2!#cC/y!%:n?!#d%/120Q4qQ6WQ6XO2S7!#mi%Q6WO!#f73!#cK%!s=&!#:k${!#ao&`O!#pe/M!sR%!#^N17?!#?}C!#IFB!s%%!#^=1v!s+$wQ3zO3Q1hO!%;[T!#]Y%:!#]Y%9O2O4!&-$-f2!#]N+5!s1&6pf:!#]Y0!#^]+!sv&3!t487!t4&:!t4$:!%<-~!%<-,!#[TK28O2S7@!#Y^U!&&r-29!#^xj!#^KD!#^2W8Q!#^&$!#YC~!#YCM!#6V,A!w:V8!#[aT!&/:D!#X':1Q45!#X'~!z;-!$G58=!%=S$!tNX2C!s|;>!s|G!#XtB3}!#`t,7B!suC!x[-7B!#YH9!%;M^f!#Y%$i2i4__x!s:%ii2j5__x1!#8m$j!#Nf%B012!%&H$I!#7/KTQ!&,/';O2S7C!#:361!sE&!sB1TQ2QQ!sW3TQ6z!s;4>Q6{f>!#X938O2f@!s<%6}fB!#L^'7f8O3Q6|!s5&9f:O3!sw/!s+P!#X&Ti!s+$j!#R1$!s+$!%;v%!#X<$6~Q7:Q!#Wy$7!$gU$bf!&-V-!#Ws,!#s|&71O!#t1&A!s3$f3f4f8f<fXfef{f}f~OF!y/$!#A4~!#A4?O;O4i2k1!s5%k!$1$%!&MH$!#>S%Q62!#Dp$D!uD$f:Q7DO2O3eO!$/C%!#SP3;O2O1Q73O3!%-#$!#RM2f<O!$j$%1<fk!#w=%>O1Q!%8|&O!%-E&T!sa4!t&$S7E!%/7$<fjQ!$1M+1EQ7!$W7%!$1w+4|Q4}O2S7F!z$+<Q7FO3S7GeQ7G!$2I/!$^t0?!#Tl$!$``%O2Q50O2S7H!so+>Q7HO3S7IeQ7I!$282o!$28&7J!sW+@Q7JO3S7KeQ7K!$/u%4O2Q6FQ58!#C?&5frQ6G!#DY4K!$1R%!}P&qO2S7L!$-8/s!$-85!s^%5>O2Q7LQ5C!sT/5K!sT7rQ6HO2Q6O!#Dx-fr!#Ds,!$/K$!s=$s!#D^4Q4qQ!$0Q%!#Em&LO2Q5I!#EY+5O!#EJ+G!#EJ6!$\_%FO2Q5M!uZ0v!uZ8!$0i6I!#|l$!$0f,JO!$0f5!$--%!sv1!$0c0L!$%#4!$0`8LO!$$|3Q7>Q7?!#J<%y!t_-fz!tZ1f{!tU?f|!%^+E|!tK4!v'%6a!v#/6c!tG+6j!uo>6l!tA:6m!t26!$+l&!$,;/Q!w7-70!t:>1EfS!w'H!sO%!u^5K!#6q$6!$;['!s6$O!$+`6S!~5%S!~5+!yr'p+01D!sQ0T!sQ%T!sQ'!u81!#<W0!&8t8!#U:&3!$&l6q!%_l0!#UXe7@Q3{O3S7M!%VsO!#ATB1~Q7M!#y+3!#Bm85O6!#A9U!&Fq11Q7=f!%=h%1Q2h!&:?&f5!wG0B!#>#7:f0Q5}!#e>2TO1fR!#e=$!xI&!y9$fMfFO!$bx$!#hc~!#hcE!s+$!%Gf$!%Q6$Oi2l2Sb!s2$l!%GQ<!sX$W!#;z%Pf0O1n20!%@A'!s-$!sZ$i2m1o!sS$mi2n3H!$d[%ni2o2H!$VN$oi2p2!s>&pi2q1!s=%qi2r1!tt%ri2s3Hv!t;%si2t3Hv!&K{$t!%Hi'!tJ%1!tp/!%I>$u3Hop!s3$u!%I>1!sS6v3Hb!%I3$v!sS?!%T1'O!s+$!%Jq2!t#6w3Hb!s3%w!t#HU!s+$GQ35!%Cn$34O2!$TE%!sA&!%T>/0f0!%HK$212G!s+$Si2x2R!s8%!#q+$CQ1Q!#@P&@Q1=!$tz$ei2y2EI!sH$y!t$$Z!x<41!x<'!x7%!sL$C!sLHxi2z2R!wr%z!wr2!yd4i2{2HR!s2${!u`%i2|1!%Nt$|i2}2H!zU%}!s+$Ri2~2h!%N`$~i301hpB0130o").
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
Proof. ltac2:(KReplay.run1z (kr_t_RefInflateSafeT ()) [] "##%/p%1g012Zg0144S10g015Kg0000g016YO2S11g002_S12g008<g003=S13Q13g003bO1O1S14!s,%5Q12Q!sB$!s%4!sH$!s$/S16g00Qng00RHS17g00RhS18O2g001HQ17g017nQ10Q11Q15Q16O4Q18O3dO5o").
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
