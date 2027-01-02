(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeT.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateSafeT () := KReplay.lz_vm "##\AI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s~,4Init5Logic2eq!sz>6modulo!sF<3pow!tC@2!sD=8positive!sKI3!uo>tC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z?RefInflateSafeT8TBLfacts6lneedg!t,|T_root!w_83and00!v8G1!tm{<!ut%_range!uz|r!w%%!xL;;lt_ge_casesC9!tR`<!tO'tate9code_bits!{~9or00C4!tc&9micromega9SatDivModCZ_mod_nonneg!s,&!u<<>pow_pos!sN&!tA84True!}C>:pow!sf&K!sf19Datatypes4list02I!u/5:ZM!s1';!t#%!v_$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#5u2!sF3!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'!{:7!su%5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA!y5=6option!{cF!t7$3!u%E2!vCF5!sJF3!x:<8B!sJ&!sH6!|/-CZ!sT$Checker_soundK!#>d:!|/>bool!#:J-!sF81!tZA=!tZ0C!{y<4find!#:'z>rep_root_apply!t5{9!t1$cell!t0{:ridx!#=O%9!t1oD8is_linkb!#<{n7code_op!#E?<su!t?p8!t?$val!t@=add!{8B2!#Gx9x00!tzb@InftreesCoverage5nsymsC!#;T;fst!tAs9sym_entry!tE=snd!#>$J4!#5n=3Pol!#7$-!#Jg53!#6|H!#9vF:!sJF1!#;-A2C!xi76eq_ind!yj=div!s_88!s_%_r!~n{=same!#50$idx!~qqT<sub!#3u+!vW5!#GZ/div!#GZ1!v/79False_!#89}8sub_cell!}{85!tN$00!#8P{T_rep_sub!#>mD!#?8E4!zM<sym!x\r:!x\&mod!t$stblb!#?l%!#8:rtype02!u#b6ZIface7arr_get!#:/olenfix_a!#=Eq4tblb".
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
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeT ()) [] "#&v8p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%$g000NS11g000jS12f0O2S13g001HS14!sH%1bS15f2g002BS16g002_S17g003=S18g003bS19O1O1S1:f1O2S1;O2Q15f3Q1;O2O3g004GS1<!sl$4cS1=f4O1O2g006Bg007aS1>Q11Q17Q19O1p,4rootO2Q1!s2'Q!t@$8<S1?Q!s%&!tA&@!s,%AO2S1B!sz$8af5O1Q1>Q!s|0Q1=f5O1!s|$!s2&Q1AO2!s7$g00:FS1C!s<%!sO&O2!sk86!sk-6!sk/Q1C!s7%!sJ+<f6Q1=f7O1O2f0!sq58!sq-8!sq3!sJ&9!vI&;eS1Df9g00<JS1Ep,3getQ15f:Q16Q1:!vT+S1FO2!v4%G!s`$=`S1HQ1<f9Q1G!t,&Gf9!t9%!s?$:Q!sw/;Q!sh,I!sV&If:!uG%;Q1=f<!uG'!s6$!sa-<!sa-J!tK$>:S1Kf>!tr%f<!uV+2f>O2S1L!s3%!sE&=O2S1M!sH'Q15f@!s@&!sS$NO2O2pB1000!s+%Q!t%%!sX$!sp+N!sf7?O2S1O!sf7?!u%$!tb&?!sb,FO2S1P!sp,A!s9&Q!si1g00>kS1R!wH1SQ1<!s^$:O2S1T!sl%!{>-<!t1'!sq/S1U!t='!s]$Vg00?SS1Wg00?oS1X!t2,f1O3pB0000i202HapB0120S1YQ1VQ1WQ1P!t#+!s>$ZQ!tp$fAO2Q!t]'fBO2S1[!t['!vE$C!v@5!sv%XQ1:fD!tE,!t?%!sD'!x1-DO2S1\!sk-120p-!#3x%!s%/g00@SS1]g00A3S1^g00A_S1_g00BKS1`!sI%C4S1a!s1&]S1bQ!s%'g00D<S1c!z&%dO1S1eO1S1fO2Q!sc$Q!s^$Q1eO2S1g!s4'cO2S1hO3S1iO3S1jg00D[S1k!zj$EGS1lQ1^O1O3g00EgS1m!s5$g00FGS1n!si$n!t]%FeS1oQ10O1f2g00GCS1pQ10f3O2S1qO4f1Q!sW-Q!sC%5O2S1rf6Q!sa&O4f6!sG06O2S1sf4!sG,O4O4g00GaS1t!s9$g00H?S1ug00HcS1v!s;'INS1wg00ImS1xQ1xg00JMS1yQ1uQ!sL&Q1wQ!sB$Q1yg00JmS1z!sB:KQS1{!u`%L<S1|!tq$2O2S1}g00L_S1~Q!s<&:O2S20!tt$MFS21O7S22g00MfS23Q1xO1!tQ:Q!tL9Q!tG$Q!t7$NHS24g00NoS25!s<$9O2S26O4Q!t7%7Q!t2+!ssAQ1~Q!si&?Q18!s%$!#9:$28O1O2!sx&O8O8Q!u,C!s=922Q!ufaQ24!tq'8!#;&,2!ui$:!to&!ufY?!uf/;O1S2<!ui+S2=O8O8S2>!u6`26!tA-@O2S2?!u%4!s}W?!v519O1O2S2@!t&Ig00ORS2A!wUV!{C%7!t@+B!tV$!wM'S2Cg00P6S2D!sk7f8O6S2E!urE!{#K!v|&!um'S2FO8!s$,g00PZ!sd,yO2S2Gg00Q<S2Hf0f2g00QnS2Ig00RHS2Jg00RhS2KO2S2LQ14Q!s9$S!sR$O2Q2KO3dg00T4!u{$2f1O3S2MO4S2Ni214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__p!sz%:!#9U7!#;,+!x'$O!#;,$f6!#:}2!sL'4O2S2P!sL&8!sL3<f2f5O2Q11f6f4O2!#CQ0f6O2!#AV$!sq$!sO$<f6f7!sm1!s+>124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0Q1BQ1FQ1\!#BU/E!#BU%S2Q!#Ge'Q1=fEO1fDf2f4f8f;f@fCO=i2;7__arith!wf$;i2<6__sat3!s6$<i2=!s6%4!s6$=i2>!s6%5!s6$>i2?!s6%6!s6$?i2@!s6%7!s6$@i2A!s6%8!s6$Ai2B!s6%9!s6$Bi2C1X!x#$Cf!zk$1Q1Jf;O2Q1Df<!#AZ,HQ1<!s70!uP'!#Dt&!sG$=!sG7=!wH%>Q1=f?!#F&+>!sR+g00TSfAf@f?Q1KfAQ1O!x,+AO2S2R!#@c/@O2S2S!#DJ+5fC!s@&!sS$T!#E-6AQ!sX$!sp+2T!sf7BO2!sc7B!#Ek%[Q!#EY-D!#EY$2U!sW3SQ1UQ1YQ!#Cn'D!#Cn-EO2!#Ck/F!#Ck?G!#CkEG!sh0!sJ$!s%%!#At$Q!#Am%!#@h/2O2S2Vf1!#@h+Q!#@_%!#5q;F!#6;M!#81927Q2F!#=l&GQ2N!#4d$!#4X$!#4O$!#4G$!#4?$!u>'<f0f1O2Q2O!~H'2f!z2$<f2f3!v^3!}w/f0!zC'Gf8fFO!|T%;!|j%!|`%!|V%!|L%!|B%!|8%!|-%f=f3O6Q14Q10!~@'QO1S2W!~N,@!xw&X!#F$%V:S2YQ1Qg00W\S2ZfA!#Pg$!#Qt3EQ2WO1S2[!zJ%2[!#Q%'>!#8S'Y?S2\!sN&]Q2KO3!sD&10!#3{/!zb%S2^O1S2_O1S2`!|n'3!tI4g00ZWS2aQ!sP%b!tN&bg00[kS2cQ1A!#MU+2d!tb+1Q1Fg00\HS2e!sb&f!sb$g00]]S2gQ2f!zS%Q2b!w^$,4use!sg$!wm,!uR%Q2]g00^:S2h!tp&1Q!u&,2Q1Hg00^ZS2i!xu'!u;%3!x~$g00_4p,2ty!#Ur$S2j!v6,2a!v6,C!v6&kO1S2lO1S2mg00`J!s{%g00`g!sm$f0O2S2nO3S2oO3!so'eQ!sZ%pg00bA!tW&!sL%qO!z8$i2D1s!zm$!~D$!s]%b!w/$8!s%,28!#Cr$rO1!s/%sO!zv-O!#X'72`!w]&`!y,3Q2\!wD&t!y$4!u#&u!xk=Q2m!t#&mQ!xJ2Q2p!sA&gQ2p!x8'm!x8DtQ!x3/u!#9,/!x-/!wk82UO1S2vO1Q!w@2!s9$!w,&!w$3mQ!va3Q1<fBQ1=fC!#Z~8E!sw$S2w!uX&w!vt8!~:$x!|v>F!#=s'yO1S2z!w-?aQ!sK%{!tA&{!w65e!sI&|!w>,|!w>'{!w>Dx!w>0z!w>Q15fG!uC+}O1S2~!wH3}O1S30!wK<{!wK6!vk/yO1S31!vk$S32!vn/!t%&3!v\?~!v1&~!vT430!vL+30!vL'~!vLC31!vL$S34!sp&!tM,!vOLH!#3T$35O1S36O1S37!vR2!s<%8!vR<~!vR2Q1<fFQ1=fG!zu'!v]'!sp%9!zJ>I!x,'3:O1S3;!zJA!sK%<!vY%3<!zJ7!sI%=!v|,=!v|&3<!v|<S3!xa-!sg%?!zU/!u#/J!u#+@O1S3A!wFTK!sg+BO1S3C!wC3!s<$D!wC<aQ!tG%E!wK2S3F!u4$!sC$G!uB$IQ2Jf0O2S3H!uU-!t-$If0O3Q2J!s>+!tn,M!tn+JO1S3K!sP$!sM$f1!x7>O!s]+LO1S3M!x7B!sK$!#e/%3N!x78!sI$O!x7,O!x7'N!x76S3P!|8/f2!x-;P!tv+QO1S3R!x-TQ!sg+SO1S3T!x-3!s<$U!x-?!tG$V!|S4!u-$3!u-$i2E2RNpB112Ei2F2RL!s2$Fi2G1!s1%Gf1!x&6L!tj+WO1S3X!#4f%Y!sQ'K!s7&Z!x29N!se+[O1S3\!x2B!sK$]!x2&]!x28!sI$^!x2,^!x2']!x28_!#8j0K!#5D%`!s{&!yl,!wt@3V!wZ3!w8$a!wZ;3N!wR+S3b!tQ%f1Q2LO1Q3P!s~-!yC+3S3c!v253V!v&&V!#8=4a!uz,a!uz'V!uz4S3dQ3`!#6@$!wb2R!wb+e!#u#+3S3f!wb7!s],S!s]+gO1S3h!tp&h!wt8!sI$i!tx,i!tx'h!tx4Q1KfU!#N{%S!s7%1Q12fU!s0'!sB&T!sB,Q15fW!s=&UO2S3jO!{d+!xf'KfV!u#$!st&VO2S3k!#Qi/X!#:]%l!sa73jO2Q3k!tP0V!tP1X!s=&WO2!tM7W!tM/WO2!tJ0Y!tJ&m!s^3!#S53YO!#S5,ZO!#S50[!tG5!#S5,\!#S5E\!sh0!sJ$RQ1:!xh0\!xh+n!#Nz$!t]&!sK0]!sK+oO1S3p!tx1!sQ0^!sQ+q!#Kv$!u8;!s\0_!s\+rO1S3s!uSEQ3sO2S3t!uW1p-!s%0!~W'!s%/]Q1^Q1_Q!#rH&b^S3u!s1%cG!s-&h!#eS&3v!#qw&bQ1fO1S3wO2S3xO3!#rK&!#r@'dO2S3yO3O3Q1kO2!#W:&O3!#W<2!s+5s!#qO2!#q[94O2!sD/!#rJ,2V!sQ,rf3!#q|0!#X>B!#mm[!#okV2r!#oY~!#oYU2;O2S3z!#iV&3{!#Zy+=!tpH!#m[@g00dFS3|Q!t1+!uiYg00dm!s?4g00eQS3}!s?7f5O5S3~Q3~O6!#]ECE!s@<!#o%U!#nq%!#pI&2;!#u>,S40Q!#ny99O6O7!sC;:O6S41O7O7!wYc6Q1~!wTN!#s&E6!srJ!vj]!z^,42!v@;;O6S43!#rXO!sp:<O6S44!#rF-!#cNJ!s+$!#p;$7!s+$8!s+$9!s+$:i2H4__p!#B7$Hi2I4__p!sf%Ii2J4__p!sn%Ji2K4__p!sv%K!#7|ETQ!#py'7O2S45!#9m0!#<R&3O2Q!sB34Q10f4f3O3Q3ZQ1>f:!#Ab3!sz%6f;O2!#ls$!sb'<f4!#qV&7!s/%>Q46!$1E+!s_%7fB!tA/!s+J!#qRI!s+$H!s+$I!s+$J!s+$Kf0Q3`Q1B!#CB0rO1S48O!#CB&48Q3t!#C:/Q11Q3sQ2dO!#Fv&1E!s]&9!#I_,6Q1:f^O2Q1FQ3sQ!sB+f^f4f6f<fAfOfRfZf]OC!#hXRi2L7__sat10!s7$Li2M!s7&!z7%Mi2N!s7&!zB%Ni2O2_H!yD$Oi2P1Y!s1$Pf1f0O2n20110!s#$12!s/&i2Q1a!sb$Q!sQ$E!s+$F!s+$G!#Jw%3X!#Jw$4:!#K0&h!#R8$!#KG2h!#PT$!#J3&!#SY$Q2h!#Ja%!t&0i2R1bn0112R01020101f0f3f2O!#u^$Gi2S2b!uo%S!tW'G!t/$g00fUS4;Q10Q3W!wa$<fKQ2JQ10Q2\f0O!xB$1E!#u6$!#J4&2gQ2ef!$0z$g1S4<!#Tm%!#CA$!sV+2af0!#h0%4=O!#BD&!sC%O2S4>O2O2O1!#DS$!s<$n0!vk&20000O2i2T1z!u\$TfGQ3Bf:O6Q1<fJ!tq&3I!t=%!#V[$4?!tq03DQ!th%L!th,4?Q3C!#Jg&!s;$4?!s5%!tV&4?!tR-100O2Q4;!x%'JQ1<fL!tJ%f0!tI'JO1S4@!v<2!s=&A!tQ&N!tQ-@Q2a!sE&B!tY1@!tY1@!tY3!v$$Rf0Q2hf1!v$%K!tQ$WO!$AP$gNS4C!yW'!t|$M!t|/3\!v?1^!tl53\!#S%%S4D!tg+3\O2S4E!tj-3\!tj<3Kf2O6i2U2Hn!z2$U!s+%!w~%1=fKO1O2ei2V2NL!sA$V!{:/!|o'1!|o6W1!}G%Wi2X3Hb'!s3$X!}I=!}D%i2Y2EQ!s2$Yi2Z2Br!s^$Z!#}J%!#3m&>!v`%l!#|:$f0f=O5!#Tx&XQ1QO3Q4C!s4$^!|7&A!|7+!vr%!{>$!|?&!s8/S4F!y42!sV0!wJ%B!y8-F!#L8'!sI%!y<1F!y<1F!|C3!|>%Q!~4%1Q!s+$1Q4FfA!sB'f4Q2^f0O6Q11Q2`f@!{L%!uR,1Q4F!#l}'!sZ&8Q2k!z4%1Q2uQ1=fB!tO$2\!#n+%JQ!#`}+x!#`u2Q2}O1!#``$<fF!zS&!vJ&!#f+$4G!z[18!v7&H!v7-GQ37!v'1G!v'1G!}t41<fG!t=&2!s~$;!t51=!t553;!#f2%!{g,;!t503;!{d51!{O$!#^_%3!tF$E!ss$3!t>10!t>&G!t>-3!#kH%!t>,3!t>/O2Q2YQ35Q2ZfHO!#{U74!$L<%4G!#qP,!#h''39!#bs-!#ib+!#]c@E!#]c2@O1S4H!#]c;<Q!#w@F3;!tx%3;!#sJ33?!#fe1!#i[+!#a?53E!so&E!#\A34HO!#?u'!xF'3EO2!#oJ:3F!y?%H!wT$A!ww04H!ww&I!ww-A!su&!ww,A!ww1!#vA34!#CG%4?!wg/Y!ub,4@!ub>4B!sd&B!ub5A!ub,A!{|'B!ub=4!#Eb$1!t?-!xuA]!xu/3^!xm;4B!#u#=3K!#@u73K!zV0\!t_IN!t_0O!zN<]!#s45LQ!#;M=MQ4DO2Q!#;/-!#s\1LO!#nH+3cQ3dO!#jc/!sJ$QO1!#lq0!#k`$4I!#l_IQ3eO1S4J!}43!s<$K!ud<T!ud2f1f:O1!yv-I!|Z?!$78%3T!#gg4U!yv+3!#eN%!sU$!yv4!v2$!#g;54J!zz&J!zz5K!zz,K!zz'J!t&4Q1<fQQ!#8y%gO1S4L!x/1i!x/&R!#8y,L!#gc%O!#8y'LO!}Y4!v8$!#ic-T!#al%!#i`,!uH5!#bE-U!#bE&4MO1S4!#s_%4!#s_7!sI%!#s_+4!#s_&4!#s_4!tDAV!tD+PO1S4Q!tD&Q!tD8!sI$R!tD,!vD'4Q!tD2Q1<fUQ!#@M,Q!#jW$!t9&!{+$T!#Ff24S!#@Q'V!wE-TQ2a!sB$!wJ1TO!#5}@!u[+3l!#Ap$!z<&4U!uQ6!sQ'mO1S4VO1S4W!u\,!#l_%!tU$V!t<%!ua0!sm415fZ!ub+XO1S4Y!st,Y!st-X!st2Q1<fY!vU3[!sq+ZO1S4[!vU4Z!vU+Z!vU-[!t0$Z!vU3[!vU5!#T-'!#k'%1!t#&3oO1!}]'p!tv13q!~g$!tC$_Q4=O2Q4>O2!s;/!tX+1Ef1!#O%$!#EV2!s@%!s7%0g00iRS4\faQ1Ef2!sX%!s,$I!s},`!s}0!sK,!s}3!s9&S4]O!#5,%f0Q4]O3S4^eS4_Q4^!s~%!w,,b!w,+`!sZ+3Q4`O3S4aeS4bQ4ag00jnS4c!sV&!tY-4!tY%4!tY'S4d!t\,!s<&S4e!w3$2Q4!xZ$!#mF,1E!$j<+!sH%!ue$d!t206!t2%6!ue5!s9+!#ZD-S4fQ1K!sj'fb!tQ%g!t/%f!tP2fc!tK-15f!$>>%fd!s~7hQ1Kfe!#sO$4i!sw&eO2S4j!#sr/g!sI&k!sg3l!sg&!uS-7!uS%7!v_,mQ4j!vC0!sO%8!sO%8!u|,!t=-!sN-!~b%!$lX$!u;7n!#sv'!sr%S4o!#sf-!s_%!#sP1f:!sP%p!ss3q!#sC1f;O1!#s,2S4r!#s05!sR%!tm0!sR$sQ1Kfh!wL&gO2S4tO2S4u!w4&hO2S4v!x00!s9$w!v//j!s@&i!uv7xQ1Kfi!wh&y!s}&iO!#x|0k!sF&z!sd3{!v\&1E!$nv$S4|!v\,1Ef=!v\41Ef>!sP%}!ss3~!v\01Ef?!v\65!#vf6!sR%O2S51!v_252!#zq5mO2S53!#eH+nO2S54!#zw/oO2S55!tp256!#z}/p!tk57!#{$5pO2S58O2S59!ti1:!z9'!zg$B!zg%B!u>%;O2S5<!zH-!sJ$C!sJ%C!sJ%=!zW3!sJ$D!sJ%D!sJ%>O2S5?!u>3@!zf1!s^$E!s^%E!s^%A!uR5B!w?65AO2S5CO2S5D!uS1EQ!#5v$sQ5?O2S5F!wq,!ti&GO2S5H!su&5F!#5a4!tY&I!#5d1u!ue0F!u,%F!|K%S5JO2S5K!sk,!s?&!ux3LQ1KftQ!u1%M!xv&tO2S5N!t`'J!|R/v!tC0G!tC%GO!#3[85O!#lp&!$Tb2pQ10f!uL$P!$TPC!#u'\!$l0'5Q!#pM:3O6O7S5R!#pu+7!#pLG:S5S!uS'!#BF-f0O!$aD$5TQ2O!xy-!#m6$:S5U!#?J%!v\%1AO2!s2&fZ!#g}%!#kEM!s+$!#`z$M!s+$Ni2[!#k5%!ss%[i2\!s7&!$U}$\i2]!s7&!$_T$]i2^!s7&!$_U$^i2_!s7&!$_V$_i2`!s7&!$_W$`i2a!s7&!$_X$ai2b!s7%2!#aR$bi2c5heq_e!s5$ci2d6heq_y'!s6$dQ!#?[$4bQ4aQ4eQ4fQ4gQ4hQ4iQ4lQ4mQ4nQ4oQ4qQ4rQ4sQ4uQ4xQ4yQ4{Q4|Q4~Q50Q!#5+153Q56Q57Q5:Q5<Q5@Q5BQ5EQ5HQ5LQ5MQ5OQ5SQ!wI'!zx%!#pM$!s2%fM!wIg!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#o;$b!s+$c!s+$dO5Q1>!#uv$f1!#;Z+!#CZ+!#D@&3!}1%3!#D@1!#Be0!sK,O!#AY1!s9&S5VO!#Cd&2Q5VO3S5WeS5XQ5W!#D@2c!#D@&5Y!sZ+4Q5YO3S5ZeS5[Q5Z!x30!#?7'7!#4o$\!#?7/8O!#?75!#@,%!#3L0]!#?42:!#;V6^!#7=/!#?z/!sF$_Q1K!#AJ&ff!us%`!#5G%g!#6Y+t!#5D-iQ4w!t^5a!#?r%FO2S5bQ4v!#>b/j!s?&c!s]3d!#>b+;!v/%e!#>b/<O!#>b5=!sP%f!ss3g!#>b2>!v27h!v21}!v23i!#>S5lO2S5j!#>S+m!tc1!#>c$!#FA25l!#>P/o!tY5m!tY0!#?9/!sF$n!#>C/A!zw%A!ut%oO2S5p!vK,5;!vG25=O2S5q!tc3r!vC05>!td5s!td1?!td3t!#=T%rQ5qO2S5u!w`,!#?c%vO2S5w!sg'u!yT+5G!#=E1!#<S$Q5I!yg5xQ1K!#>_'!#ER&sO2S5zQ5D!sw'K!s]3{!#4{-!#>A%!#9F&FO1fY!#4{~!#4{3ci2e5heq_y!s5$eQ!#3K$!~u55\Q5]Q5^Q5_Q5`Q5aQ5bQ5dQ5eQ5gQ5hQ!zU25jQ5lQ5mQ5nQ5pQ5rQ5sQ5tQ5wQ5xQ5yQ!v#1!#A;$!#7|'FO1fL!v#~!v#6!s+$e!#7p9!#72,Dfa!#S5,!#Wm0f4O1f2!#W?&S5|O!$t;&aQ!s3%1Q5|fa!sp%!s?$b!ss&5!ss55O1f3!ss,}!sf&}fb!|W$fc!#SY,!sa26O1f4!sa,~O2S60f0Q60f!|T%P!$v`&5~fcO2g00k_Q1<fdQ!#R$+!sz27O1f5!#Yk+g00l>!#Sl%FO2S61f5Q2ZffO1fOf3!vg%!#]d0!#xC6Q61O1!t$'S6!s'$3!u`%63!#]{-!#gw&62O!#gw&!$fOF!t8-4k!t8$6!t8%4O1S65!#g|164O!$ff<a!tJ&!#g~%O!#bs51E!si$S66!u9&6!u984!u9[15!#:a%!u@$7!u@%7O!$h}2!s9%!u=965!u8+g00m_S68!$ho5!tJ9i!tJ,8!s-%S69!u`&9!u`6!sl65c!se$9!u1%:!x:\z!sm$:!sm%;!ux5;!x7A:!x7-g00n<Q4zQ2Zfk!#Bx1j!#Bx/<!#;#$<!#Bx4!s9&S6<O2S6=!#BG%:Q6<O3S6>!sz0l!sz0=!sz%=!sg'?O2Q5fO2S6@O2S6A!sq&<Q6@O3S6B!#Cg2m!#Cg&6CO2S6D!sV&>Q6CO3S6!#R$&m!tC0?!tC%?!tC'!}w$GQ51O2S6!#R4&6!#;S+!u^+@O!sI$!#R42o!#=i&o!sv%J!sX,!#>L$6KO!#</26LQ1K!s`'fmO2S6MO2S6!#Qy%fo!t2+5k!tW,5fqQ55!ss5OQ1Kfp!#49%!#C_%fpO2S6Q!#Co/r!vM%!sd2R!sd&!u;%;O2S6SO2S6TQ6Q!tS'q!tS/rQ5?!sm5U!#Gd+!#?O$6V!#Gd/DO!#Gd5EO!#Gd46W!#Gd2F!#DX56X!#_r8F!tJ%Y!#AN16Z!#@@$!w7%rO2S6[O2S6\Q5z!si/fsO!#bq/!#Au%ftO2S6]!tz5^!#W4$!wA%_Q5N!w70v!w78`!#G}+G!t|%a!#G}/HO!#G}5I!vH7b!#Gz2J!vH7c!#_^8JO!#c<46d!#H-5xO2S6!#Ip+fy!tl1fz!tg5f!#H'/{!tb5g!#_U5{!t]5h!#H2/M!}p%M!}p'i!#_L2N!sG%N!sG%!#_I5O!sG%O!w=%jO2S6!#J726l!#_I5P!s^%P!s^%m!uF5n!w&66!~6$o!uJ3p!#4D%~Q6kO2S6q!wY,O!uP'r!so&6q!#454P!uT'!s=$4<Q15p+01A!u_0Q!u#%Q!sw'sO2S6t!sk,!s?$S6u!x%5vQ1Kp+01@Q6oO2S6!#JH%!s9$!tD+6s!|3-p+01B!tL0R!tL%R!t3%!yV$y!t85z!$MG<!s%%!$^K/!$^%,!s%-3wO1!s$+2Q1iO!$]w&!sc13xQ1jO!$^;2O!$^=2!%6I$!$^B4!%QI%8!#a>%7O2S6{O4!$]b-f8!sY85!sY&8O2S6|O4f4!$_>+8!$^H0!$^J[!$\<F0!#b8&6}!$T1B!$ZO5Q1yO5S6~!$_8K!$YX+?Q1?Q29O1S7!$Hz$71!$_H~!$_HLg00o^S72!y5$zQ26O3!%OsU!uD~!uDP!%L3,73!u7O!%Tl-!wm%!#{4$!uL~!uLO!%RL3!$c~I!tb[!$e8,!v[O2<!vSR!#m;95Q!$aVC24g010!%:c$!%ST$AO2S75Q2?!{$+!$apa3zQ3|Q!%VhK!uB:42Q4!$bV~!to-!$b8F!{}-!wC_Q75!w'+!$bc2!$bg'Hf0f2Q2LQ2MO4S7!#nd$!$bvSi2f4__x!s:%fi2g4__x!sB%g!s+$:!s+$H!#<6B!#@$+f9!#<s0!#Aw-f4f2!#Am+f:O2S77!sS32PQ!s;1S78Q1TQ47!s]&!t/6!sB+;!sB3!#t6/!$c0%5Q2cQ1Af8O!t\&4Q10f8f9!$A=+!sW&9O2S79!$cU$!s?0;O2!%kZ$1!u?+:!sI2!s;$;Q11f:!$Gk%!th/!s+V!$d>Hf!s+$g!s+$!$dJ%!%V|%1!#An&!~+%<Q6y!#B1$!#BW%S7=!#CD+!#B7$7>Q1F!$?B%!s<&!#C?$!#BY$f3f4f6f8f:fXf\fef{f~OD!z<$!#s3~!#s3>!#vY$df:f;f8f9Q6=Q6>Q6AQ6BQ6DQ6EQ6HQ6LQ6NQ6OQ6PQ6RQ6TQ6UQ6VQ6WQ6XQ6ZQ6\Q6^Q6_Q6`Q6aQ6bQ6cQ!#L$16eQ6fQ6gQ6hQ6iQ6lQ6nQ6pQ6rQ6vQ6wQ6z!#~$9!#}vD!#|j,5Q!~O%!~@B!%_3&5T!zB/!$-p0!#|]%!#j:&!#b]/RO1fP!#\c%7?!#gP$7?fG!#xJ~!#xJE!x=&!t|3<!#]3'7@O1Q10g010d!w2$5!#Y&%kQ!#[2+7!#L$%f0O2S7BO2Q15Q6@Q7BO2g011@flfkQ!#[t/f0fj!#\E%!tJ2=O1Q7A!vI'C!#3F'0Q7CO3S7DeS7EQ7D!z,%eS7F!z4~!z47!#lg'7<!}j&fe!x5~!x5Bi2h5heq_!x>%hQ!v:%!v3~!v3B1!#PF&!{J$S7G!#4z&X!{Q~!{QG!v9~!v9Lf!$]4$fE!~W~!~WI!v+~!v+B!#@c+!%dC7!#Tn$q!#SPE!#Cn>!#Oz$26Q2@O3!#R%0!%67$7H!#N&'I!#8Z'7I!%#lN!u@-1Q2g!%dH$!%d<$!s6$1f2O2S7Jf3!#8t5!#?K%f0p+01@fE!#3P&K!%dGT!s+$!y-y1Kfn!#8%%lO2O2Q54!#\,&!&3T/pQ5k!#B`2!#^b%n!#\E/@!#8O$@!#]k$O2S7KQ!#kU,7K!#]6+!s1,!#9g$pQ6SO!#_',!$BK$7L!tF4!{#/1KfqQ58!#Dx'qO2S7!$>q%!uO&!s9$!&52/sQ6!%@j5!#j9&!#i|%!#j6,EO!#fl+!#i,/0!%?83fG!#f]4!#i|8!#g~$7O!#bZ0!#Ajg!#K3B!s%%!#_d1u!s+$vQ3yO3Q1hO!%?+T!#_5%:!#_5%9O2!#_2$!#_e'2!sV86!sV&:!sV$5!sD&6|f:!#_b0!#a,+!s_&3!sQ'{!sQ3!#`3Y!#_^D!#_EW8Q!#_=$!#ZN~!#ZNM!#5p,P!#Y?U8!#Y?U>!uf~!ufD!%BD%8O2S7Q!#auU!x4,4!#\/h40Q44!#Yk~!u]-!$K#8=!%@w$!tNX2C!s|;>!s|G!#Z\B3|!#dU-R!suC!{%-7R!#[09!%>q^f!#Zi$i2i4__x!s:%ii2j5__x1!#8-$j!#PN%B012!%-/$I!#7&K!#[=,!#Yp2!#ZS'!#[$4!#ZL'=!#ZL479f>!#Yd38O2f@!s<%7;fB!#N1'7f8O3Q7:!s5&9f:O3!sw/!s+P!#YUTi!s+$j!#S\$!s+$!%?,%!#Yg$7<Q7GQ6yQ7>Q7=Q1F!#K0%!#YF6!#u9&7=O!#uF&A!s3$f3!#YW'ef{f}f~OF!xr$!#B_~!#B_?O;O4i2k1!s5%k!$1l%!&PM$!#A2%Q6!$H[$7S!uD$f:Q7SO2O3eO9!sU%!#T{3;O2O1Q7@O3!%1Q$!#Sx2f<!sG$10Q1<fk!#C3%>O1Q!%<N&O!%1o&T!sa4!t&$S7T!%2a$<fj!$29,1EQ7T!sf%!$2c=>!#DD$>!#DD&Q4}O2S7U!zG+<Q7UO3S7VeQ7V!so0nQ6FO2!$1q$7W!sW+>Q7WO3S7XeQ7X!$3:2o!$3:&7!$O{+@Q7YO3S7ZeQ7ZQ4cQ6J!#EY-6!$\?+7LO!#Eo0q!$0'$5v!#Db4K!$1e%Q7MQ59!#E8-7!&Sz7!$1U$!~P&rO2S7!&4W0t!$,d5!s^%5?O2Q7[!$HI+!$I4$J!#FF<E!#FF3F!#FF,!#EO/!#FF5H!#FFJHO!$,z3Q1KfuQ6]!u`+!$KH+!#Ha$uO!$18/w!s=&!w#$!us5v!vS/vO!$it0x!vP8!$13&I!uz1!$/y&!$102K!u:2!v-31EfL!v-H!sO%!v-5!$1#3z!te-f{!t`1f|!t[?f}!tVEf}!tQ5!v1$6j!v,/6!$SM+6s!uu>6x!tA@6y!t:24cQ6tQ6!xd,6!$Wg+7>O!|l0p+01C!#33/S!#33$!%#3%S7\O!v|-!%#I'!y;2!#8L$6y!t''!s6$!tC,\!z,-p+01D!t@0T!t@%!#4v%!t+3!#=]0!&=?8!#X$&!$,C-!sC+q!%d>0!#XFe7QQ3zO3S7]!%[EO!#BZB1~Q7]!#}c3!#Cs85O6!#B?U!&K911Q7Jf!%BU%1Q2g!&>b&f!%Xp/!yl$!#?B4:f0Q68!#h+2TO1fR!#h'$!xI&!xy$fMfFO!#lp$!#kQ~!#kQE!s+$!%LS$!%U{$Oi2l2Sb!s2$l!%L><!sX$WO!#==$Pf0O1n20!%E-'!s-$!sZ$i2m1o!sS$mi2n3H!$iS%ni2o2H!$XU$oi2p2!s>&pi2q1!s=%qi2r1!tt%ri2s3Hv!t;%si2t3Hv!&PC$t!%MV'!tJ%1!tp/!%N'$u3Hop!s3$u!%N'1!sS6v3Hb!%Mx$v!sS?!%Xv'O!s+$!%O^2!t#6w3Hb!s3%w!t#HU!s+$GQ34!%H[$33O2!$VL%!sA&!%Y'/0f0!%M8$212G!s+$Si2x2R!s8%x!s+$CQ1Q!#Ak&@Q1=!$JK$ei2y2EI!sH$y!t$$Z!x<41!x<'!x7%!sL$C!sLHxi2z2R!wr%z!wr2!yd4i2{2HR!s2${!u`%i2|1!%Sa$|i2}2H!zU%}!s+$Ri2~2h!%SM$~i301hpB0130o").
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
