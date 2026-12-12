(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeT.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateSafeT () := KReplay.lz_vm "##\&I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s~,4Init5Logic2eq!sz>6modulo!sF<3pow!tC@2!sD=8positive!sKI3!uo>tC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z?RefInflateSafeT8TBLfacts6lneedg!t+{T_root!w]83and00!v6G1!tlz<!ur%_range!ux{r!v~%!xH;;lt_ge_casesC9!tQ_<!tN'tate9code_bits!{y9or00C4!tb&9micromega9SatDivModCZ_mod_nonneg!s,&!u;<>pow_pos!sN&!tA84True!}>>:pow!sf&K!sf19Datatypes4list02I!u/5:ZM!s1';!t#%!v^$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#5p2!sF3!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'!{:7!su%5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA!y5=6option!{cF!t7$3!u%E2!vCF5!sJF3!x:<8B!sJ&!sH6!|/-CZ!sT$Checker_soundK!#>_:!|/>bool!#:G-!sF81!tZA=!tZ0C!{y<4find!#:%y>rep_root_apply!t4z9!t0$cell!t/z:ridx!#=J%9!t0nD8is_linkb!#<vm7code_op!#E5<su!t>o8!t>$val!t?=add!{2B2!#Gm9x00!tya@InftreesCoverage5nsymsC!#;M;fst!t@r9sym_entry!tD=snd!#=xJ4!#5f=3Pol!#6x-!#JZ53!#6tH!#9nF:!sJF1!#:~A2C!xg76eq_ind!yh=div!s_88!s_%_r!~hz=same!#5$$idx!~kpT<sub!#3n+!vU5!#GP/div!#GP1!v,79False_!#8/|8sub_cell!}v85!tM$00!#8FzT_rep_sub!#>aD!#?+E4!zI<sym!xYq:!xY&mod!t#rtblb!#?^%!#81qtype02!t}a6ZIface7arr_get!#9|nlenfix_a!#=7p4tblb".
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
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeT ()) [] "#&t'p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%$g000NS11g000jS12f0O2S13g001HS14!sH%1bS15f2g002BS16g002_S17g003=S18g003bS19O1O1S1:f1O2S1;O2Q15f3Q1;O2O3g004GS1<!sl$4cS1=f4O1O2g006Ag007_S1>Q11Q17Q19O1p,4rootO2Q1!s2'Q!t@$8:S1?Q!s%&!tA&@!s,%AO2S1B!sz$8_f5O1Q1>Q!s|0Q1=f5O1!s|$!s2&Q1AO2!s7$g00:CS1C!s<%!sO&O2!sk86!sk-6!sk/Q1C!s7%!sJ+<f6Q1=f7O1O2f0!sq58!sq-8!sq3!sJ&9!vI&;aS1Df9g00<FS1Ep,3getQ15f:Q16Q1:!vT+S1FO2!v4%G!s`$=[S1HQ1<f9Q1G!t,&Gf9!t9%!s?$:Q!sw/;Q!sh,I!sV&If:!uG%;Q1=f<!uG'!s6$!sa-<!sa-J!tK$>5S1Kf>!tr%f<!uV+2f>O2S1L!s3%!sE&=O2S1M!sH'Q15f@!s@&!sS$NO2O2pB1000!s+%Q!t%%!sX$!sp+N!sf7?O2S1O!sf7?!u%$!tb&?!sb,FO2S1P!sp,A!s9&Q!si1g00>fS1R!wH1SQ1<!s^$:O2S1T!sl%!{>-<!t1'!sq/S1U!t='!s]$Vg00?NS1Wg00?jS1X!t2,f1O3pB0000i202HapB0120S1YQ1VQ1WQ1P!t#+!s>$ZQ!tp$fAO2Q!t]'fBO2S1[!t['!vE$C!v@5!sv%XQ1:fD!tE,!t?%!sD'!x1-DO2S1\!sk-120p-!#3x%!s%/g00@NS1]g00@nS1^g00AZS1_g00BFS1`!sI%BoS1a!s1%CXS1bQ!s%'g00D7S1c!z&%dO1S1eO1S1fO2Q!sc$Q!s^$Q1eO2S1g!s4'cO2S1hO3S1iO3S1jg00DVS1k!zj$EBS1lQ1^O1O3g00EbS1m!s5$g00FBS1n!si$n!t]%F`S1oQ10O1f2g00G>S1pQ10f3O2S1qO4f1Q!sW-Q!sC%5O2S1rf6Q!sa&O4f6!sG06O2S1sf4!sG,O4O4g00G\S1t!s9$g00H:S1ug00H^S1v!s;'IIS1wg00IhS1xQ1xg00JHS1yQ1uQ!sL&Q1wQ!sB$Q1yg00JhS1z!sB:KLS1{!u`%L7S1|!tq$2O2S1}g00LZS1~Q!s<&:O2S20!tt$MAS21O7S22g00MaS23Q1xO1!tQ:Q!tL9Q!tG$Q!t7$NCS24g00NjS25!s<$9O2S26O4Q!t7%7Q!t2+!ssAQ1~Q!si&?Q18!s%$!#9:$28O1O2!sx&O8O8Q!u,C!s=922Q!ufaQ24!tq'8!#;&,2!ui$:!to&!ufY?!uf/;O1S2<!ui+S2=O8O8S2>!u6`26!tA-@O2S2?!u%4!s}W?!v519O1O2S2@!t&Ig00OMS2A!wUV!{C%7!t@+B!tV$!wM'S2Cg00P1S2D!sk7f8O6S2E!urE!{#K!v|&!um'S2FO8!s$,g00PU!sd,yO2S2Gg00Q7S2Hf0f2g00QiS2Ig00RCS2Jg00RcS2KO2S2LQ14Q!s9$SCf0f2O2Q2KO3dg00So!u{$2f1O3S2MO4S2Ni214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__p!sz%:!#9U7!#;,+!x'$O!#;,$f6!#:}2!sL'4O2S2P!sL&8!sL3<f2f5O2Q11f6f4O2!#CQ0f6O2!#AV$!sq$!sO$<f6f7!sm1!s+>124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0Q1BQ1FQ1\!#BU/E!#BU%S2Q!#Ge'Q1=fEO1fDf2f4f8f;f@fCO=i2;7__arith!wf$;i2<6__sat3!s6$<i2=!s6%4!s6$=i2>!s6%5!s6$>i2?!s6%6!s6$?i2@!s6%7!s6$@i2A!s6%8!s6$Ai2B!s6%9!s6$Bi2C1X!x#$Cf!zk$1Q1Jf;O2Q1Df<!#AZ,HQ1<!s70!uP'!#Dt&!sG$=!sG7=!wH%>Q1=f?!#F&+>!sR+g00TNfAf@f?Q1KfAQ1O!x,+AO2S2R!#@c/@O2S2S!#DJ+5fC!s@&!sS$T!#E-6AQ!sX$!sp+2T!sf7BO2!sc7B!#Ek%[Q!#EY-D!#EY$2U!sW3SQ1UQ1YQ!#Cn'D!#Cn-EO2!#Ck/F!#Ck?G!#CkEG!sh0!sJ$!s%%!#At$Q!#Am%!#@h/2O2S2Vf1!#@h+Q!#@_%!#5q;F!#6;M!#81927Q2F!#=l&GQ2N!#4d$!#4X$!#4O$!#4G$!#4?$!u>'<f0f1O2Q2O!~H'2f!z2$<f2f3!v^3!}w/f0!zC'Gf8fFO!|T%;!|j%!|`%!|V%!|L%!|B%!|8%!|-%f=f3O6Q14Q10!~@'QO1S2W!~N,@!xw&X!#F$%V4S2YQ1Qg00WUS2ZfA!#Pg$!#Qt3EQ2WO1S2[!zJ%2[!#Q%'>!#8S'Y7S2\!sN&]Q2KO3!sD&10!#3{/!zb%S2^O1S2_O1S2`!|n'3!tI4g00ZNS2aQ!sP%b!tN&bg00[aS2cQ1A!#MU+2d!tb+1Q1Fg00\>S2e!sb&f!sb$g00]RS2gQ2f!zS%Q2b!w^$,4use!sg$!wm,!uR%Q2]g00]oS2h!tp&1Q!u&,2Q1Hg00^OS2i!xu'!u;%3!x~$g00^ip,2ty!#Ur$S2j!v6,2a!v6,C!v6&kO1S2lO1S2mg00`>!s{%g00`[!sm$f0O2S2nO3S2oO3!so'eQ!sZ%pg00b!w:%0Q!sL%qO!z8$i2D1s!zm$!~D$!s]%b!w/$8!s%,28!#Cr$rO1!s/%sO!zv-O!#X'72`!w]&`!y,3Q2\!wD&t!y$4!u#&u!xk=Q2m!t#&mQ!xJ2Q2p!sA&gQ2p!x8'm!x8DtQ!x3/u!#9,/!x-/!wk82UO1S2vO1Q!w@2!s9$!w,&!w$3mQ!va3Q1<fBQ1=fC!#Z~8E!sw$S2w!uX&w!vt8!~:$x!|v>F!#=s'yO1S2z!w-?aQ!sK%{!tA&{!w65e!sI&|!w>,|!w>'{!w>Dx!w>0z!w>Q15fG!uC+}O1S2~!wH3}O1S30!wK<{!wK6!vk/yO1S31!vk$S32!vn/!t%&3!v\?~!v1&~!vT430!vL+30!vL'~!vLC31!vL$S34!sp&!tM,!vOLH!#3T$35O1S36O1S37!vR2!s<%8!vR<~!vR2Q1<fFQ1=fG!zu'!v]'!sp%9!zJ>I!x,'3:O1S3;!zJA!sK%<!vY%3<!zJ7!sI%=!v|,=!v|&3<!v|<S3!xa-!sg%?!zU/!u#/J!u#+@O1S3A!wFTK!sg+BO1S3C!wC3!s<$D!wC<aQ!tG%E!wK2S3F!u4$!sC$G!uB$IQ2Jf0O2S3H!uU-!t-$If0O3Q2J!s>+!tn,M!tn+JO1S3K!sP$!sM$f1!x7>O!s]+LO1S3M!x7B!sK$!#e/%3N!x78!sI$O!x7,O!x7'N!x76S3P!|8/f2!x-;P!tv+QO1S3R!x-TQ!sg+SO1S3T!x-3!s<$U!x-?!tG$V!|S4!u-$3!u-$i2E2RNpB112Ei2F2RL!s2$Fi2G1!s1%Gf1!x&6L!tj+WO1S3X!#4f%Y!sQ'K!s7&Z!x29N!se+[O1S3\!x2B!sK$]!x2&]!x28!sI$^!x2,^!x2']!x28_!#8j0K!#5D%`!s{&!yl,!wt@3V!wZ3!w8$a!wZ;3N!wR+S3b!tQ%f1Q2LO1Q3P!s~-!yC+3S3c!v253V!v&&V!#8=4a!uz,a!uz'V!uz4S3dQ3`!#6@$!wb2R!wb+e!#u#+3S3f!wb7!s],S!s]+gO1S3h!tp&h!wt8!sI$i!tx,i!tx'h!tx4Q1KfU!#N{%S!s7%1Q12fU!s0'!sB&T!sB,Q15fW!s=&UO2S3jO!{d+!xf'KfV!u#$!st&VO2S3k!#Qi/X!#:]%l!sa73jO2Q3k!tP0V!tP1X!s=&WO2!tM7W!tM/WO2!tJ0Y!tJ&m!s^3RQ1:!w=,3lO1O1S3nO!#S:+!sD-mO1S3oO1S3pO!#SN/!x#0Z!x#+qO1O2S3r!tC3!#Si+!s_0[!s_+sO1S3t!#T+DQ3t!v%0!sK$!#UX3[!uD-f\!u01f]!vj5!#UX,^!#UXE^O2S3u!tT1p-!s%0!~L'!s%/]Q1^Q1_Q!#r=&bQS3v!s1%c:!s-&[!#eH&3w!#ql&bQ1fO1S3xO2S3yO3!#r@&!#r5'dO2S3zO3O3Q1kO2!#W/&O3!#W12!s+5s!#qD2!#qP94O2S3{!sG/!#rB,2V!sT,rf3!#qt0!#X6B!#me[!#ocV2r!#oQ~!#oQU2;O2S3|!#iN&3}!#Zq+=!tpH!#mS@g00d9S3~Q!t1+!uiYg00d`!s?4g00eDS40!s?8hO5S41Q41O6!#]=CE!s@<!#nyU!#ni%!#pA&2;!#u6,S42Q!#nq99O6O7!sC;:O6S43O7O7!wYc6Q1!wTO!#rzE6!srJ!vj]!z^,44!v@;;O6S45!#rPO!sp:<O6S46!#r>-!#cFJ!s+$!#p3$7!s+$8!s+$9!s+$:i2H4__p!#B/$Hi2I4__p!sf%Ii2J4__p!sn%Ji2K4__p!sv%K!#8#ETQ!#pq'7O2S47!#9T0!#:#&3O2Q!sB34Q10f4f3O3Q3ZQ1>f:!#AZ3!sz%8f;O2!#lk$!sb'<f4!#qN&7!s/%>Q48!$1=+!s_%9fB!tA/!s+J!#qJI!s+$H!s+$I!s+$J!s+$Kf0Q3`Q1B!#C:-!#>5+_!#>5&4:O1S4;O!#CL&4;!#?D'Q!sB%!#Rg2Q11Q4!#SS$!#EO'!sQ&!#os'3Q3uQ1FQ4<Q!s;+f^f2f4f<fAfOfRfZf]OC!#hkRi2L7__sat10!s7$Li2M!s7&!zR%Mi2N!s7&!z]%Ni2O2_H!y_$Oi2P1Y!s1$Pf1f0O2n20110!s#$12!s/&i2Q1a!sb$Q!sQ$E!s+$F!s+$G!#K2%3X!#K2$4!#U`'h!#RK$!#KZ2h!#Pg$!#JF&!#Sl$Q2h!#Jt%!t&0i2R1bn0112R01020101f0f3f2O!#uq$Gi2S2b!uo%S!tW'G!t/$g00fHS4?Q10Q3W!wZ$<fKQ2JQ10Q2\f0O!xK$1E!#uI$!#JG&2gQ2ef!$15$fdS4@!#U$%!xo%!sV+2af0!#hC%4AO!#D5&!sC%O2S4!#sK$1!#lb$!s<$n0!vk&20000O2i2T1z!u\$TfGQ3Bf:O6Q1<fJ!tq&3I!t=%!#Vn$4C!tq03DQ!th%L!th,4CQ3C!#Jz&!s;$4!s5&!tV&4C!tR-100O2Q4?!x%'JQ1<fL!tJ%f0!tI'JO1S4D!v<2!s=&E!tQ&N!tQ-DQ2a!sE&F!tY1D!tY1D!tY3!v$$Rf0Q2hf1!v$%K!tQ$WO!$Ac$gAS4G!yW'!t|$M!t|/3\!v?1^!tl53\!#S<%S4H!tg+3\O2S4I!tj-3\!tj<3Kf2O6i2U2Hn!z2$U!s+%!w~%1=fKO1O2ei2V2NL!sA$V!{:/!|o'1!|o6W1!}G%Wi2X3Hb'!s3$X!}I=!}D%i2Y2EQ!s2$Yi2Z2Br!s^$Z!#}]%!#3m&>!v`%_!#|M$f0f=O5!#U3&XQ1QO3Q4G!s4$^!|7&A!|7+!vr%!{>$!|?&!s8/S4J!y42!sV0!wJ%B!y8-J!#N%'!sI%!y<1J!y<1J!|C3!|>%Q!~4%1Q!s+$1Q4JfA!sB'f4Q2^f0O6Q11Q2`f@!{L%!uR,1Q4J!#m8'!sZ&8Q2k!z4%1Q2uQ1=fB!tO$2\!#n?%JQ!#a8+x!#a02Q2}O1!#`s$<fF!zS&!vJ&!#f?$4K!z[18!v7&H!v7-KQ37!v'1K!v'1K!}t41<fG!t=&2!s~$;!t51=!t553;!#fE%!{g,;!t503;!{d51!{O$!#^r%3!tF$E!ss$3!t>10!t>&G!t>-3!#k[%!t>,3!t>/O2Q2YQ35Q2ZfHO!#{h74K!#<O%K!#qc,!#h>'39!#c--!#iu+!#]v@E!#]v2@O1S4L!#]v;<Q!#wSF3!#>r%3;!#s]33?!#fx1!#in+!#aR53E!so&E!#\T34LO!#?~'!#8K&3EO2!#o]:3F!y?%H!wT$A!ww04L!ww&I!ww-A!su&!ww,A!ww1!#vT34C!wg&C!wg/Y!ub,4D!ub>4!#[t%4F!ub5E!ub,E!{|'F!ub=4!t&'!t?,!xuA]!xu/3^!xm;4F!#u:=3K!#@u73K!zV0\!t_IN!t_0O!zN<]!#sG5LQ!#;M=MQ4HO2Q!#;/-!#so1LO!#n[+3cQ3dO!#jv/!sJ$QO1!#m+0!#ks$4!#g|H2aQ3eO1S4N!}43!s<$!ud=T!ud2f1f:O1!yv-!#p:>3!$7K%3T!#gz4U!yv+3!#ea%!sU$!yv4!v2$!#gN54!#q6%4!#q644!#q-+4!#q-&4!#q-4Q1<fQQ!#8y%gO1S4P!x/1i!x/&R!#8y,P!#gv%O!#8y'PO!}Y4!v8$!#iv-T!#LN%!#is,!uH5!#d6-U!#M#'QO1S4R!ub&R!#ip6!sI%S!uj,S!ti'R!uj6!tD?V!tD+TO1S4!wi&4U!tD8!sI$V!tD,V!tD'U!tD2Q1<fUQ!#@M,Q!#jj$!t9&WO1S4X!#Ff24W!#@Q'V!wE-XQ2a!sB$!wJ1XO!#5}@!#iD$1Q3n!#mQ7oO1S4Y!uA,Y!zO'p!uA4!s]/qO1S4Z!s],ZQ3r!sU-Q1<fY!yv'sO1S4[!#ID3s!u\+Z!u\-[!#iK%!uW,[!uW5!#SK3\!y{+!ta+!sE/]!w8+\O1!t;'aQ4\!sy%!u,+!sX,^!sX&!~F$!ts$_Q4AO2Q4BO2!s;/!u0+1Ef1!#N`$!#E52!s@%!s7%0g00iDS4]faQ1Ef2!sX%!s,$I!s},`!s}0!sK,!s}3!s9&S4^O!#4d%f0Q4^O3S4_eS4`Q4_!s~%!uO,b!v%+a!sZ+3Q4aO3S4beS4cQ4b!#o~%1E!$j|$S4d!#ou+1E!$ir&!#of,1E!$hv$O!#ma/S4e!#oS/1Ef7O1!#mi2S4f!#o@5!sR%O2S4gO!#mq/S4hQ1Kfe!sN%fc!uv%i!sc%fe!xm%!#n['dO2S4j!s;,5fg!s@&eO2S4k!u%5lQ1Kff!#s6$4m!s}&fO2S4n!#sY/h!sI&o!sg3pg00j_S4q!t<-!x7&8!x7%8!x7'S4r!ue,!s<$S4sO2S4t!t6&4r!uF1Q1E!$l4$S4u!s@+!yI%i!t80:!t8%:!y6'v!yL/!s<$S4w!us5xQ1K!u&2!#5~$!tD%O2S4yO2S4z!v6&gO2S4{!tV'v!w-/!t^1;!sl%;!sl'|!tJ5}Q1Kfh!wd&g!sM%~!t6&h!xE2h!{m%!t:'j!s=&i!vu%!s~050Q1Kfi!wt%5!$P3$2fiO!#xo0k!sF&!sd43Q!x7%j!uE0<!uE%<!x7+54!v},!s<$S55O2S56!t1&54!x75=!sN%7!x72l!t80>!t8%>!~Z5!s9&S5!$Va1S59!#xS5lO2S5:!#eU+m!}x1fnO2S5;!sp3<!#x\/o!}q45=!#x_5o!te%>!sq+!sP$?!#|[&!uM$A!uM%A!uy%@O2S5A!#|a,!sJ$B!sJ%B!sJ%B!#3y1!sJ%C!sJ%C!sJ%CO2S5D!u;3E!#|`0!s^$D!s^%D!s^%F!uO5G!#4B55!y9$H!#4>15I!$#,'!tV'J!#~|-!t3%!#~m1fE!sP%K!t{3L!#~]1fF!#6055M!tl6!sR%!{f0!sR$NQ1Kft!vT0E!ut%E!yX'OO2S5!{t&ftO2S5Q!t%1!s\$F!s\%!t3&S5R!}9/v!sQ0G!sQ%G!sQ'SO2S5T!ub3U!#mX&!$UB2pQ10f!v>$V!$U0C!#uk\!$lh'5W!#q5:3O6O7S5X!#q]+7!#q4G:S5Y!uS'!#Bk-f0O!$a|$5ZQ2O!wn-!#mv$:S5[!#@m%!vb%1AO2!s2&fZ!#hJ%!#kjM!s+$!#aG$M!s+$Ni2[!#kZ%!ss%[i2\!s7&!$V]$\i2]!s7&!$`4$]i2^!s7&!$`5$^i2_!s7&!$`6$_i2`!s7&!$`7$`i2a!s7&!$`8$ai2b!s7%2!#aw$bi2c5heq_e!s5$ci2d6heq_y'!s6$dQ!#@I$!#?s$4dQ4eQ4fQ4hQ4iQ4lQ4mQ4pQ4tQ4xQ4zQ4}Q4~Q50Q51Q53Q56Q!#5Y15:Q5<Q5=Q5?Q5AQ5EQ5GQ5IQ5JQ5LQ5MQ5NQ5PQ5UQ5YQ!wI'!z~%!#pk$!s2%fM!wIg!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#o`$b!s+$c!s+$dO5Q1>!#v^$f!#FF+!#DH,!#E-&3!}7%!s,$!#E-,b!}\0!sK,!#9R2!s9&S5\O!#DR&2Q5\O3S5]eS5^Q5]!#E-2c!#E-&5_!sZ+4Q5_O3S5`eS5aQ5`!#E-+5!#5U$b!#E-/6!#6#,!#C}/000S5c!#Dz28!#5p6d!#5p/4s!#5d2e!#Ce$4jO2S5fQ4n!sP'k!#4|-!#?m&fO!#?75g!#A[%FO2S5hQ4{!#?0/!#?P&i!s]3j!#?0%hQ4yO2S5kQ4uO2S5l!sb&5!tP,4w!#>R1jQ4|!wf/!#A~%!t13m!{n0!#>C4kO2S5n!#>C+l!#>C1mO2S5!#FO25p!#>C/n!w:5q!w:0!#?+/!sF$r!#>9/@!z4%@!yy's!xr,5@!#;o15B!u[5t!xv05C!t^5u!t^1D!t^3v!#=G+!#?C%w!#=G/C!#=G6D!#<J1!tZ$x!#=D2E!zR7y!t^1K!t^3zQ1KfsQ5HO2S5!#Gt%fsO2S5|!sZ'OO2S5}!y|,uQ5R!t]5~!#4n-!#=H%!#99&FO1fY!#4n~!#4n3ci2e5heq_y!s5$eQ!#3>$!~h%5bQ5cQ5dQ5eQ5fQ5gQ5hQ5jQ5lQ!{,>5nQ5pQ5qQ5rQ5sQ5tQ5uQ5vQ5wQ5xQ5yQ5zQ5{Q!v#1!#@B$!#7o'FO1fL!v#~!v#6!s+$e!#7c9!#6},Dfa!|3&4!#~Z44O1f!#XU'S60O!$tf&aQ!s3%1Q60fa!sp%!s?$b!ss&5!ss55O1f3!ss,!#Y+%61fb!{`$fc!sa&6!sa56O1f4!sa,2O2S63f0Q63f!{X%P!$w3&62fcO2g00kPQ1<fd!sz&7!sz57O1f5!#[%+g00koQ15!#T6&64f5Q2ZffO1fOf3!vg%!#]|0!#x[6Q64O1!t$'S65O1S66!u`&6!#^K-!#h7&65O!#h7&!$fzF!#\R0g!#\q'f6!t?%7O1S68!#hC167O!$g@<a!tQ&!#hE%O!#c:51E!si$S69!u@&9!u@87!u@[4o!u9$7!u9%:O!$iP2!s9%!u6968!u1+g00mOS6;!$iB5!tC65i!tC$8!v^%S6!$`w%6<!uR6!wD9j!wD,9!u1%=!ux[5!sm%:!sm%>!ux5>!x0A=!x0-g00mlQ52Q2Zfk!#Bk-54Q55O2S6?O2S6@!#Ag%:Q6?O3S6A!#C</!#Uh0!t,$a!#V<$O2S6BO2Q57O2S6CO2S6D!sq&<Q6CO3S6E!#C/2m!#C/&6!|i$G!sV&>Q6FO3S6H!#C'+?!~@%I!#C'/@O!#a35A!#;c56J!#C72B!#;c56K!#a38!#=/$6L!#;r16MQ1KfpQ5;O2S6N!#;r%pO2Q5>!#;d+!#_<%fpO2S6!%H93S6PQ1Kfq!#3b%!#RI%fqO!#[Y0s!vF%!sa2R!#CL%rQ5DO2S6S!u%,!#US$6TO2S6!%Ge&6!%'q,!sN'!#?0%S6V!s@&!xT%t!#=|$6W!sP,!#U{$6X!tU5YQ1Kfr!#>q$6Z!u8&rO2S6[Q!#>f-t!#>f66\!#?W$!vC%!s\$]O2S6^Q!#?W'!sA%sO!#_M/u!s=&tO2S6_!s}5`!#Vh%!vu$aQ5Q!vn0v!vn8b!vn&uQ5SO2S6c!ut,G!ut%dO2S6e!vn'c!vn5H!vn%!vk0w!|A0I!|A%I!#<X&S6f!se,!s<$S6g!tj5h!#Gi5wO2S6i!#Gi+x!{s1fy!sm5j!#Gf/z!{i5k!#_'5z!sn0!sM$l!#Gm/L!uJ%L!yc'm!#^}2M!sG%M!v<'!#^z3N!sG%N!uv%n!u/5o!#^w5O!s[%O!s[%p!uC5q!~-66p!uD5!#J3'!tP+s!#HS/OO!#HS5P!#3n6t!#HS2Q!#3n6u!#^q8Q!sx2!sR$vQ1Kp+01@!vN0P!uq%!tR&S6!xy$x!sw%!sT$!zY2!s\%Q!s\%!t6$S6!y5$S6z!{}+p+01B!sW0R!sW%R!t5'{!uh5|!$MT<!s%%!$^[/!$^9,!s%-3xO1!s$+2Q1iO!$^/&!sc13yQ1jO!$^K2O!$^ME!%QI%8!#`^%7O2S6}O4f8!$^W,2!sS5!$_2&8!$^90!%Q{+q!sL,!sb05!t7&8O2S6~O4!%Qq2!$^{Y!$\mF0!#b%&70!$TbB!$[$5Q1yO5S71!$_iK!$Z1+?Q1?Q29O1S72!yx$73!$_y~!$_yLg00oMS74!yY$|Q26O3!%PDU!uD~!uDP!%L\,75!u7O!%P;+8!wm$!~3$!uI~!uIO!%Rr3!$dTI!tb[!$ef,!vXO2<!vS-S76!trG!#m+95W!$b/C24g010!#6D$!%S}$AO2S77Q2?!{$+!$bIa3|Q3~Q!%W9K!uB:44Q43!$c/~!to,!$biF!{}-!wC_Q77!w'+!$c<2!$c@'Hf0f2Q2LQ2MO4S7!#n3$!$cOSi2f4__x!s:%fi2g4__x!sB%g!s+$:!s+$H!#<ZB!#?<+f9!#=?0!#Bp-f4f2!#Bf+f:O2S79!sS32PQ!s;1S7:Q1TQ49!s]&!t/6!sB+!#}S1!#S}0!$ca&5Q2cQ1Af8!#G/$!#Ob%8f9!$AS+!sW&9O2S7;!$d-$!s?0;O2!%l'$1!u?+<!sI2!s;$=Q11f:!$H%%!th/!s+V!$doHf!s+$g!s+$!$d{%!%WM%1!#B7&!~+%>Q6{!#BR$!#C>%S7?!#J/+R!#<7$@Q1F!$?X%!s<&!#DA$!#Bz$f4f5f7f9fBfXf\fef{f~OD!z<$!#r|~!#r|>!#vJ$df:f;f8f9Q6@Q6AQ6DQ6EQ6GQ6HQ6IQ6JQ6KQ6MQ6NQ6PQ6QQ6RQ6UQ6YQ6ZQ6\Q6^Q6`Q6aQ6bQ6eQ!#Ls16iQ6jQ6kQ6lQ6mQ6oQ6qQ6rQ6sQ6tQ6uQ6vQ6xQ6|!#}q9!#}gD!#|[,5W!~O%!~@B!%_\&5Z!zB/1!#IK/!#|N%!#j8&!#b[/RO1fP!#\h%7A!#gN$7AfG!#x;~!#x;E!x=&!t|3<!#]1'7BO1Q10g010S!w2$5!#R[%kQ!#[[+7!%Z}&0O2S7DO2Q15Q6CQ7DO2g010oflfkQ!#\E/f0fj!#\n%!tJ2=O1Q7C!vI'E!#3F'0Q7EO3S7FeS7GQ7F!z,%eS7H!z4~!z47!#le'7>!}j&fe!x5~!x5Bi2h5heq_!x>%hQ!v:%!v3~!v3B1!#Pg&!{J$S7I!#4z&X!{Q~!{QG!v9~!v9Lf!$]J$fE!~W~!~WI!v+~!v+B!#@c+!%dl7!%db$q!#SPE!#Cn>!#Oz$26Q2@O3!#R%0!$Eq$7J!#Ic'K!#8Z'7K!%$EN!u@-1Q2g!%dq$!%de$!s6$1f2O2S7Lf3!#8t5!#?K%f0p+01@fE!#3P&K!%dpT!s+$!y-y1Kfn!#8%%lO!#d,'fn!#\s'5o!#\~+5!#jQ%!#DQ2!#lX&!#lC%!#lU,A!#_e,!#kL/!%=91Q!#io$!%=>?6T!#_G0!#?\~0!#H}B!s%%!#]z1v!s+$wQ3zO3Q1hO!%=RG3{!#]U+!#\w/6!#\w%:O2O4f5!sD&6~f:!#]i:!s_&3!sQ'}f:!sA'!sp$9O2!sc3!#]f[!#]9D!#\xW8Q!#\p$!#X+~!#X+M!#3K,M!#3K+!#V;H>!u/~!u/D!%?q%8O2S7N!#^qU!#6L'!#Y-/!#Y']42Q46!#Vg~!u]-!$Gl8=O!tN]2C!s|;>!s|G!#WXB3!&//-7O!|hD!zJ-O!#X+9!%<F^f!#We$i2i4__x!s:%ii2j5__x1!#7A$j!#MJ%B012!%'A$I!#64K!#X9,!#Vl2!#WO'!#W|4!#WH'=!#WH47;f>!#V`38O2f@!s<%7=fB!#K,'7f8O3Q7<!s5&9f:O3!#V,7!s+G!#VQTi!s+$j!#PX$!s+$!%<Z%!#Vc$7>Q7IQ6{Q7@Q7?Q1F!#H+%!#VB6!#rV&7?O!#rc&A!s3$f4f7f9fAfXfef{f}f~OF!xr$!#?[~!#?[?O;O4i2k1!s5%k!$-f%!&Mr$!#Y$%Q6>!#C?$P!uD$f:Q7PO2O3eO9!sU%!#Qw3;O2O1Q7BO3!%-c$!#Pt2f<O!$jZ%1<fk!#uo%>O1Q!%9`&O!%/%&T!sa4!t&$S7Q!%/s$<fj!$/^,1EQ7!#x@%!#R@%58!yu+<Q58O3S7ReQ7R!$0O/n!#wG/?!#S0$?!sn%O!$#p,!s9&S7S!s{+>Q7SO3S7TeQ7T!$0Y2o!$0Y&7U!sW+@Q7UO3S7VeQ7V!#C$+A!#C$3B!#C$-T!#C$@D!#C$;6V!{x-0!$,+$6OO2Q6[!t9'6Q1:fqO!$+9/tQ6!%ZX5K!$/[%Q5|!$+%/u!$+%5Q4qQ6WQ6X!s}+6WO!$'b3!$[s%!s=&4@Q5TQ6d!tH7!$-h$Q!$\h'5!&5;/!$\M0H!x0%!$+g%!st7uQ6_!sf'fu!tf1fu!v&1!$,B%fv!sq9!$-v$!sq&vO!$3'0x!v8;fQ6g!v8,f!v85J!v8315fy!u\0K!u\%K!zf5!s9+!tz1!$-k3y!z1-fzO!$-h0!$#~3!$-e/|!%`HE!$l30!sJ$!{U$6!%d-/6!%cs+6w!{M>6y!{I;z!t26!$'O&!$,J/QO!$,J5!$&g%!tF<2afS!#LoA!sr+S!sr2!}%%!#8Z$6!&%`%!$+{$B!x`2!xA%S!xA%S!xA,!y_&p+01D!sQ0T!sQ%T!{J9!#>'0!&;28!#UJ&!%az,!$&c-!%b9/!#Uhe7NQ3|O3S7W!%Y@O!#C$B1~Q7W!#{03!#DA85O6!#BeU!&I+11Q7Lf!%@5%1Q2g!&<U&f5!wG0B!#?h7:f0Q6;!#eN2TO1fR!#eM$!xI&!y9$fMfFO!$e'$!#hs~!#hsE!s+$!%J3$!%S[$Oi2l2Sb!s2$l!%Iv<!sX$W!#=c%Pf0O1n20!%Bf'!s-$!sZ$i2m1o!sS$mi2n3H!$ff%ni2o2H!$Uu$oi2p2!s>&pi2q1!s=%qi2r1!tt%ri2s3Hv!t;%si2t3Hv!&N6$t!%K6'!tJ%1!tp/!%Kc$u3Hop!s3$u!%Kc1!sS6v3Hb!%KX$v!sS?!%VV'O!s+$!%M>2!t#6w3Hb!s3%w!t#HU!s+$GQ34!%F;$33O2!$Sl%!sA&!%Vc/0f0!%Jp$212G!s+$Si2x2R!s8%x!s+$CQ1!#B9'@Q1=!#@$$ei2y2EI!sH$y!t$$Z!x<41!x<'!x7%!sL$C!sLHxi2z2R!wr%z!wr2!yd4i2{2HR!s2${!u`%i2|1!%QA$|i2}2H!zU%}!s+$Ri2~2h!%Q,$~i301hpB0130o").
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
Proof. ltac2:(KReplay.run1z (kr_t_RefInflateSafeT ()) [] "##%/p%1g012Hg013aS10g0157g0000g016DO2S11g002_S12g008:g003=S13Q13g003bO1O1S14!s,%5Q12Q!sB$!s%4!sH$!s$/S16g00Qig00RCS17g00RcS18O2g001HQ17g017XQ10Q11Q15Q16O4Q18O3dO5o").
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
