(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateSafeT () := KReplay.lz_vm "##a>I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1!s~,4Init5Logic2eq!sz>6modulo!sF<3pow!tC@2!sD=8positive!sKI3!uo>tC:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z?RefInflateSafeT8TBLfacts6lneedg!t@~!t@4T_root!x,83and00!v^G1!u$~!u$3<!vB%_range!vH~!vH4r!wb%!y@;;lt_ge_casesC9!tes<!tb'tate9code_bits!},9or00C4!tv&9micromega9SatDivModCZ_mod_nonneg!s,&!uO<>pow_pos!sN&!tA84True!~J>:pow!sf&K!sf19Datatypes4list02I!u/5:ZM!s1';!t#%!vr$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#6|2!sF3!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'!{:7!su%5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA!y5=6option!{cF!t7$3!u%E2!vCF5!sJF3!x:<8B!sJ&!sH6!|/-CZ!sT$Checker_soundK!#?k:!|/>bool!#;'-!sF81!tZA=!tZ0C!{y<4find!#:Q~!#:Q1>rep_root_apply!tH~!tH39!tD$cell!tC~!tC3:ridx!#>V%9!tD~SafeD8is_linkb!#>&~ate7code_op!#GM<su!tR~!tR$8!tR$val!tS=add!|RB2!#JA9x00!u5u@InftreesCoverage5nsymsC!#=%;fst!tT~!tT'9sym_entry!tX=snd!#?hJ4!#7V=3Pol!#8h-!#MV53!#8dH!#;^F:!sJF1!#<nA2C!y776eq_ind!z8=div!s_88!s_%_r!#40~!#401=same!#6p$idx!#43~!tG%<sub!#5J+!v}5!#Ih/div!#Ih1!vU79False_!#:G~!#:G48sub_cell!#3&75!ta$00!#:^~!#:^2T_rep_sub!#AID!#AlE4!{A<sym!y=~!y=&:!y=&mod!t;~!t;'tblb!#Bn%!#:5~!#:5%type02!uMu6ZIface7arr_get!#<P~ate8lenfix_a!#@G~!#@G$4tblb".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pow2_le : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.

Lemma pow2_divide : forall a b, 0 <= a <= b -> (2 ^ a | 2 ^ b).
Proof.
  intros a b H. exists (2 ^ (b - a)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma code_val_nonneg : forall e, 0 <= code_val e.
Proof. intros e. unfold code_val. apply Z.land_nonneg. right. lia. Qed.

(* [comment removed for export] *)
Lemma mod_down : forall a b x y, 0 <= a <= b -> x mod 2 ^ b = y mod 2 ^ b -> x mod 2 ^ a = y mod 2 ^ a.
Proof.
  intros a b x y Hab H.
  rewrite <- (Z.mod_mod_divide x (2 ^ b) (2 ^ a)) by (apply pow2_divide; lia).
  rewrite <- (Z.mod_mod_divide y (2 ^ b) (2 ^ a)) by (apply pow2_divide; lia).
  rewrite H. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma subidx_range : forall h r o, 0 <= r -> 0 <= o -> 0 <= h mod 2 ^ (r + o) / 2 ^ r < 2 ^ o.
Proof.
  intros h r o Hr Ho. pose proof (pow2_pos r Hr). pose proof (pow2_pos o Ho).
  pose proof (Z.mod_pos_bound h (2 ^ (r + o)) ltac:(apply pow2_pos; lia)) as Hm.
  set (M := h mod 2 ^ (r + o)) in *. clearbody M.
  rewrite Z.pow_add_r in Hm by lia. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [lia|]. lia.
Qed.

(* [comment removed for export] *)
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

(* [comment removed for export] *)

Lemma cl_ext_nonneg : forall v, 0 <= cl_ext v <= 7.
Proof. intros v. unfold cl_ext. repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. Qed.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

  (* [comment removed for export] *)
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
    - (* [comment removed for export] *)
      pose proof (sym_entry_not_link ty s Hs) as NL. rewrite <- Hop in NL.
      split; [lia|]. split.
      + intros L. apply is_linkb_true in L. exfalso. exact (NL L).
      + intros _. split; [lia|]. left. exists s. repeat split; try assumption; lia.
    - exfalso. lia.
    - (* [comment removed for export] *)
      split; [lia|]. split.
      + intros _. repeat split; lia.
      + intros L. apply is_linkb_false in L. exfalso. apply L. lia.
    - (* [comment removed for export] *)
      split; [lia|]. split.
      + intros L. apply is_linkb_true in L. lia.
      + intros _. split; [lia|]. right. exact Hop.
    - (* [comment removed for export] *)
      split; [lia|]. split.
      + intros L. apply is_linkb_true in L. lia.
      + intros _. split; [lia|]. right. exact Hop.
    - exfalso. lia.
  Qed.

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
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
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeT ()) [] "#&k<p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q!s%$g000NS11g000jS12f0O2S13g001HS14!sH%1bS15f2g002BS16g002_S17g003=S18g003bS19O1O1S1:f1O2S1;O2Q15f3Q1;O2O3g004GS1<!sl$4cS1=f4O1O2g006Ug008GS1>Q11Q17Q19O1p,4rootO2Q1!s2'Q!t@$8bS1?Q!s%&!tA&@!s,%AO2S1B!sz$9Gf5O1Q1>Q!s|0Q1=f5O1!s|$!s2&Q1AO2!s7$g00;?S1C!s<%!sO&O2!sk86!sk-6!sk/Q1C!s7%!sJ+<f6Q1=f7O1O2f0!sq58!sq-8!sq3!sJ&9!vI&=1S1Df9g00=VS1Ep,3getQ15f:Q16Q1:!vT+S1FO2!v4%G!s`$??S1HQ1<f9Q1G!t,&Gf9!t9%!s?$:Q!sw/;Q!sh,I!sV&If:!uG%;Q1=f<!uG'!s6$!sa-<!sa-J!tK%YS1Kf>!tr%f<!uV+2f>O2S1L!s3%!sE&=O2S1M!sH'Q15f@!s@&!sS$NO2O2pB1000!s+%Q!t%%!sX$!sp+N!sf7?O2S1O!sf7?!u%$!tb&?!sb,FO2S1P!sp,A!s9&Q!si1g00@JS1R!wH1SQ1<!s^$:O2S1T!sl%!{>-<!t1'!sq/S1U!t='!s]$Vg00A2S1Wg00ANS1X!t2,f1O3pB0000i202HapB0120S1YQ1VQ1WQ1P!t#+!s>$ZQ!tp$fAO2Q!t]'fBO2S1[!t['!vE$C!v@5!sv%XQ1:fD!tE,!t?%!sD'!x1-DO2S1\!sk-120p-!#3x%!s%/g00B2S1]g00BRS1^g00C>S1_g00CjS1`!sI%DSS1a!s1%E<S1bQ!s%'g00E[S1c!z&%dO1S1eO1S1fO2Q!sc$Q!s^$Q1eO2S1g!s4'cO2S1hO3S1iO3S1jg00F:S1k!zj$FfS1lQ1^O1O3g00GFS1m!s5$g00GfS1n!si$n!t]%HDS1oQ10O1f2g00HbS1pQ10f3O2S1qO4f1Q!sW-Q!sC%5O2S1rf6Q!sa&O4f6!sG06O2S1sf4!sG,O4O4g00I@S1t!s9$g00I^S1ug00JBS1v!s;'JmS1wg00KLS1xQ1xg00KlS1yQ1uQ!sL&Q1wQ!sB$Q1yg00LLS1z!sB:M0S1{!u`%M[S1|!tq$2O2S1}g00N>S1~Q!s<&:O2S20!tt$NeS21O7S22g00OES23Q1xO1!tQ:Q!tL9Q!tG$Q!t7$OgS24g00PNS25!s<$9O2S26O4Q!t7%7Q!t2+!ssAQ1~Q!si&?Q18!s%$!#9:$28O1O2!sx&O8O8Q!u,C!s=922Q!ufaQ24!tq'8!#;&,2!ui$:!to&!ufY?!uf/;O1S2<!ui+S2=O8O8S2>!u6`26!tA-@O2S2?!u%4!s}W?!v519O1O2S2@!t&Ig00Q1S2A!wUV!{C%7!t@+B!tV$!wM'S2Cg00QUS2D!sk7f8O6S2E!urE!{#K!v|&!um'S2FO8!s$,g00R9!sd,yO2S2Gg00R[S2Hf0f2g00SMS2Ig00SgS2Jg00TGS2KO2S2LQ14Q!s9%gf0f2O2Q2KO3dg00US!u{$2f1O3S2MO4S2Ni214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__p!sz%:!#9U7!#;,+!x'$O!#;,$f6!#:}2!sL'4O2S2P!sL&8!sL3<f2f5O2Q11f6f4O2!#CQ0f6O2!#AV$!sq$!sO$<f6f7!sm1!s+>124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:f0Q1BQ1FQ1\!#BU/E!#BU%S2Q!#Ge'Q1=fEO1fDf2f4f8f;f@fCO=i2;7__arith!wf$;i2<6__sat3!s6$<i2=!s6%4!s6$=i2>!s6%5!s6$>i2?!s6%6!s6$?i2@!s6%7!s6$@i2A!s6%8!s6$Ai2B!s6%9!s6$Bi2C1X!x#$Cf!zk$1Q1Jf;O2Q1Df<!#AZ,HQ1<!s70!uP'!#Dt&!sG$=!sG7=!wH%>Q1=f?!#F&+>!sR+g00V2fAf@f?Q1KfAQ1O!x,+AO2S2R!#@c/@O2S2S!#DJ+5fC!s@&!sS$T!#E-6AQ!sX$!sp+2T!sf7BO2!sc7B!#Ek%[Q!#EY-D!#EY$2U!sW3SQ1UQ1YQ!#Cn'D!#Cn-EO2!#Ck/F!#Ck?G!#CkEG!sh0!sJ$!s%%!#At$Q!#Am%!#@h/2O2S2Vf1!#@h+Q!#@_%!#5q;F!#6;M!#81927Q2F!#=l&GQ2N!#4d$!#4X$!#4O$!#4G$!#4?$!u>'<f0f1O2Q2O!~H'2f!z2$<f2f3!v^3!}w/f0!zC'Gf8fFO!|T%;!|j%!|`%!|V%!|L%!|B%!|8%!|-%f=f3O6Q14Q10!~@'QO1S2W!~N,@!xw&X!#F$%WlS2YQ1Qg00YaS2ZfA!#Pg$!#Qt3EQ2WO1S2[!zJ%2[!#Q%'>!#8S'[WS2\!sN&]Q2KO3!sD&10!#3{/!zb%S2^O1S2_O1S2`!|n'3!tI4g00]BS2aQ!sP%b!tN&bg00^iS2cQ1A!#MU+2d!tb+1Q1Fg00_FS2e!sb&f!sb$g00`nS2gQ2f!zS%Q2b!w^$,4use!sg$!wm,!uR%Q2]g00aKS2h!tp&1Q!u&,2Q1Hg00akS2i!xu'!u;%3!x~$g00bEp,2ty!#Ur$S2j!v6,2a!v6,C!v6&kO1S2lO1S2mg00c!{q%0g00dK!sm$f0O2S2nO3S2oO3!so'eQ!sZ%pg00f8!tW&!sL%qO!z8$i2D1s!zm$!~D$!s]%b!w/$8!s%,28!#Cr$rO1!s/%sO!zv-O!#X'72`!w]&`!y,3Q2\!wD&t!y$4!u#&u!xk=Q2m!t#&mQ!xJ2Q2p!sA&gQ2p!x8'm!x8DtQ!x3/u!#9,/!x-/!wk82UO1S2vO1Q!w@2!s9$!w,&!w$3mQ!va3Q1<fBQ1=fC!#Z~8E!sw$S2w!uX&w!vt8!~:$x!|v>F!#=s'yO1S2z!w-?aQ!sK%{!tA&{!w65e!sI&|!w>,|!w>'{!w>Dx!w>0z!w>Q15fG!uC+}O1S2~!wH3}O1S30!wK<{!wK6!vk/yO1S31!vk$S32!vn/!t%&3!v\?~!v1&~!vT430!vL+30!vL'~!vLC31!vL$S34!sp&!tM,!vOLH!#3T$35O1S36O1S37!vR2!s<%8!vR<~!vR2Q1<fFQ1=fG!zu'!v]'!sp%9!zJ>I!x,'3:O1S3;!zJA!sK%<!vY%3<!zJ7!sI%=!v|,=!v|&3<!v|<S3!xa-!sg%?!zU/!u#/J!u#+@O1S3A!wFTK!sg+BO1S3C!wC3!s<$D!wC<aQ!tG%E!wK2S3F!u4$!sC$G!uB$IQ2Jf0O2S3H!uU-!t-$If0O3Q2J!s>+!tn,M!tn+JO1S3K!sP$!sM$f1!x7>O!s]+LO1S3M!x7B!sK$!#e/%3N!x78!sI$O!x7,O!x7'N!x76S3P!|8/f2!x-;P!tv+QO1S3R!x-TQ!sg+SO1S3T!x-3!s<$U!x-?!tG$V!|S4!u-$3!u-$i2E2RNpB112Ei2F2RL!s2$Fi2G1!s1%Gf1!x&6L!tj+WO1S3X!#4f%Y!sQ'K!s7&Z!x29N!se+[O1S3\!x2B!sK$]!x2&]!x28!sI$^!x2,^!x2']!x28_!#8j0K!#5D%`!s{&!yl,!wt@3V!wZ3!w8$a!wZ;3N!wR+S3b!tQ%f1Q2LO1Q3P!s~-!yC+3S3c!v253V!v&&V!#8=4a!uz,a!uz'V!uz4S3dQ3`!#6@$!wb2R!wb+e!#u#+3S3f!wb7!s],S!s]+gO1S3h!tp&h!wt8!sI$i!tx,i!tx'h!tx4!#O}$!t90T!t9+j!#JK$!#P=%!sK0U!sK+kO1S3lO!#PX/!sQ0V!sQ+mO1S3nO2S3oO!#Pv;!sb0W!sb+pO1S3q!#Q9DQ3q!}C,!#Q:&KfW!#QW%U!uk%1Q12fW!s0'!sB&V!sB,Q15fY!s=&WO2S3r!s{0!#T;%X!tl$!st&XO2S3s!#TE/Z!sF$S3t!sa73rO2Q3s!tP0X!tP1Z!s=&YO2!tM7Y!tM/YO2!tJ0[!tJ&u!s^3!#Ui3[!xR-f\!x71f]!tG5!#Ui,^!#UiE^O2S3v!wX1p-!s%0!~]'!s%/]Q1^Q1_Q!#rN&fUS3w!s1%g>!s-&_!#eY&3x!#q}&bQ1fO1S3yO2S3zO3!#rQ&!#rF'dO2S3{O3O3Q1kO2!#W@&O3!#WB2!s+5s!#qU2!#qa94O2!sD/!#rP,2V!sQ,rf3!#r&0!#XDB!#ms[!#oqV2r!#o_~!#o_U2;O2S3|!#i\&3}!#[#+=!tpH!#ma@g00h=S3~Q!t1+!uiYg00hd!s?4g00iHS40!s?8lO5S41Q41O6!#]KCE!s@<!#o/U!#nw%!#pO&2;!#uD,S42Q!#o#99O6O7!sC;:O6S43O7O7!wYc6Q1!wTO!#s0E6!srJ!vj]!z^,44!v@;;O6S45!#r^O!sp:<O6S46!#rL-!#cTJ!s+$!#pA$7!s+$8!s+$9!s+$:i2H4__p!#B=$Hi2I4__p!sf%Ii2J4__p!sn%Ji2K4__p!sv%K!#7|ETQ!#q#'7O2S47!#9Q0!#9|&3O2Q!sB34Q10f4f3O3Q3ZQ1>f:!#Ah3!sz%8f;O2!#ly$!sb'<f4!#q\&7!s/%>Q48!$1K+f7O2fB!t>/!s+J!#qUI!s+$H!s+$I!s+$J!s+$Kf0Q3`Q1B!#CE-!#A3+_!#A3&49O1S4!#sN%2gQ4:!#BE'Q!sB%;!#C_1Q11Q4;Q2dO!#GC&1E!sQ&!#pG'3Q3vQ1FQ4;Q!s;+f^f2f4f<fAfOfRfZf]OC!#hvRi2L7__sat10!s7$Li2M!s7&!zO%Mi2N!s7&!zZ%Ni2O2_H!y\$Oi2P1Y!s1$Pf1f0O2n20110!s#$12!s/&i2Q1a!sb$Q!sQ$E!s+$F!s+$G!#K=%3X!#K=$4=!#KN&h!#RV$!#Ke2h!#Pr$!#JQ&!#Sw$Q2h!#K#%!t&0i2R1bn0112R01020101f0f3f2O!#u|$Gi2S2b!uo%S!tW'G!t/$g00jLS4>Q10Q3W!wZ$<fKQ2JQ10Q2\f0O!xK$1E!#uT$!#JR&2gQ2ef!$1@$jhS4?Q!#U3$!xo%!sV+2af0!#hN%4@O!#G3&!sC%O2S4AO2O2O1!#IH$!s<$n0!vk&20000O2i2T1z!u\$TfGQ3Bf:O6Q1<fJ!tq&3I!t=%!#Vy$4B!tq03DQ!th%L!th,4BQ3C!#K,&!s;$4!#u+%!tV&4B!tR-100O2Q4>!x%'JQ1<fL!tJ%f0!tI'JO1S4C!v<2!s=&!tQ'N!tQ-CQ2a!sE&E!tY1C!tY1C!tY3!v$$Rf0Q2hf1!v$%K!tQ$WO!$An$kES4F!yW'!t|$M!t|/3\!v?1^!tl53\!#SG%S4G!tg+3\O2S4H!tj-3\!tj<3Kf2O6i2U2Hn!z2$U!s+%!w~%1=fKO1O2ei2V2NL!sA$V!{:/!|o'1!|o6W1!}G%Wi2X3Hb'!s3$X!}I=!}D%i2Y2EQ!s2$Yi2Z2Br!s^$Z!#}h%!#3m&>!v`%c!#|X$f0f=O5!#U>&XQ1QO3Q4F!s4$^!|7&A!|7+!vr%!{>$!|?&!s8/S4I!y42!sV0!wJ%B!y8-I!#Q#'!sI%!y<1I!y<1I!|C3!|>%Q!~4%1Q!s+$1Q4IfA!sB'f4Q2^f0O6Q11Q2`f@!{L%!uR,1Q4I!#mC'!sZ&8Q2k!z4%1Q2uQ1=fB!tO$2\!#nJ%JQ!#aC+x!#a;2Q2}O1!#`~$<fF!zS&!vJ&!#fJ$4J!z[18!v7&H!v7-JQ37!v'1J!v'1J!}t41<fG!t=&2!s~$;!t51=!t553;!#fP%!{g,;!t503;!{d51!{O$!#^}%3!tF$E!ss$3!t>10!t>&G!t>-3!#kf%!t>,3!t>/O2Q2YQ35Q2ZfHO!#{s74J!#<O%J!#qn,!#hI'39!#c9-!#j$+!#^%@E!#^%2@O1S4K!#^%;<Q!#w^F3;!tx%3;!#sh33?!#g'1!#iy+!#a]53E!so&E!#\_34KO!#?~'K!vq'EO2!#oh:3F!y?%H!wT$A!ww04K!ww&I!ww-A!su&!ww,A!ww1!#v_34B!wg&B!wg/Y!ub,4C!ub>4!ub&4!ub6D!ub,D!{|'!ub>4=!sb&!t?,!xuA]!xu/3^!xm;4E!#uE=3K!#@u73K!zV0\!t_IN!t_0O!zN<]!#sR5LQ!#;M=MQ4GO2Q!#;/-!#sz1LO!#nf+3cQ3dO!#k%/!sJ$QO1!#m70!#k~$4L!#l}IQ3eO1S4M!}43!s<$N!ud<T!ud2f1f:O1!yv-L!|Z?!$7V%3T!#h,4U!yv+3U!{T'T!yv6!v2$!#gY54!$X2%4M!zz5N!zz,!#?j&4M!t&4Q1<fQQ!#8y%gO1S4O!x/1i!x/&R!#8y,O!#h%%O!#8y'OO!}Y4!v8$1EQ3j!#io,!v=6l!v=&l!#iR7kO1S4P!uA,P!vE'l!uA6!t&4n!t&&n!t&8mO1S4Q!t&,QQ3o!#Mm1<fU!v;'pO1S4R!#Ea3p!#?L'V!v@-R!#hf%!v@,RO!#4s@!#i}-!#h7$!#@m$!$>l%4S!u96!sX,Y!#PJ'TO1S4!yn,4!yn'2aQ4T!tJ%!uX0!st43tO1S4VO1S4W!sm,W!sm-V!sm2Q1<fYQ!#By,Q3uO1S4XO1S4Y!vP34X!vP+Z!vP-Y!t%$X!#Bo2Y!vU5!us4\!vM+!t~+!sE/]!v:+ZO1!u=-Z!u=2!sX,^!sX&!~:$!tx$_Q4@O2Q4AO2!s;/!u5+1Ef1!#NT$!#E%2!s@%!s7%0g00m\S4[faQ1Ef2!sX%!s,$I!s},`!s}0!sK,!s}3!s9&S4\O!#4X%f0Q4\O3S4]eS4^Q4]!s~%!uO,b!v%+_!sZ+3Q4_O3S4`eS4aQ4`Q1Kfc!t4%fa!t/%b!w;$2fc!v~%!#lZ'bO2S4!s;-5fe!s@&cO2S4!yx$!#Y8-S4eQ1Kfd!#nj$4f!s}&dO2S4g!#o5/f!sI&h!sg3i!sg&!v@-6!v@%6!v@'S4jQ4g!tw/!sO&7!sO%7!vi,!t=-!sN-8!sN%8!sN'!tR3kQ1K!u`+!u3$lO2S4m!uE&eO2S4n!vG0e!t=1g!s=&f!t+7o!#wJ'!tP%S4p!#w:-!$l6$!#v|1f:!{2&!sp0q!#vf1f;O1!#qx2S4r!#vS5!sR%!sx0!sR$sQ1Kfh!wb&t!uf&hO!#t90j!sF&!#t91S4v!#t<4Q1Ef=!u\%w!u\,1Ef>!u\41E!$NA$S4x!t#3y!u_01Ef@!u_7z!u_6!sR%!yL%{!ub1|g00oKS4}Q15fn!y70?!y7%?!z0,~Q4xO2S5!#4M$2Q4~O2Q4{!s4'!~6$p!sj0A!sj%A!tL&51!~9/!s<&!u^25!#}U%fmO2S53!#dn+nO2S54!#wo/oO2S55!sg36!#wu/p!vB457!#wx5pO2S58O2S59!v@05:!zh'!uG$B!uG%B!wj$5;O2S5<!zw-!sJ$C!sJ%C!sJ%=!{-3!sJ$D!sJ%D!v7'>!u;3?!{=1!s[$E!s[%E!t#%@!uO5A!xk65@O2S5BO2S5C!uP1DQ!xe%rQ5>O2S5E!wa,!tf+F!sr&5E!#5l0!t]&!~P-!xm%t!u\0F!u#%F!st'G!xm/F!xm9HQ1KftQ!u$%I!xj&t!t5+5G!#3j-v!t=0G!t=%GO!#5%85J!#l/&!$T#2pQ10f!vs$K!$SmC!#tB\!$kM'5L!#od:3O6O7S5M!#p4+7!#ocG:S5N!uS'!#BO-f0O!$`a$5OQ2O!xm-!#lP$:S5P!#?S%!v\%1AO2!s2&fZ!#f|%!#jDM!s+$!#_y$M!s+$Ni2[!#j4%!ss%[i2\!s7&!$UB$\i2]!s7&!$^q$]i2^!s7&!$^r$^i2_!s7&!$^s$_i2`!s7&!$^t$`i2a!s7&!$^u$ai2b!s7%2!#`Q$bi2c5heq_e!s5$ci2d6heq_y'!s6$dQ!#?/$!#>Y$4bQ4eQ4fQ4iQ4jQ4kQ4mQ4oQ4pQ4qQ4rQ4sQ4tQ!#8814wQ4yQ4zQ4|Q50Q52Q53Q56Q57Q5:Q5<Q5?Q5AQ5DQ5FQ5HQ5IQ5JQ5NQ!wI'!zx%!#oE$!s2%fM!wIg!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#n:$b!s+$c!s+$dO5Q1>!#u5$f!#E++!#C-,!#Cl&3!}1%3!#Cl1b!}V0!sK,O!#Cl1!s9&S5QO!#C8&2Q5QO3S5ReS5SQ5R!#Cl2c!#Cl&5T!sZ+4Q5TO3S5UeS5VQ5U!#A}$4cO2S5W!#Ae+4d!#AM04l!#324X!#A5%FO2S5YQ4n!#></g!s?&Z!s]3[!yBr1Kfs!#7E%\!#5b%sO2S5]Q5C!t],uQ5G!u95^!yt/!#74%!~?'FO1fY!yt~!yt5ci2e!}9$y!s5$eQ!xD%!wn%5WQ5XQ5YQ!v_t5\Q!v#1!#:-$!|u+FO1fL!v#~!v#6!s+$e!|i:!|'-Dfa!|G&4!#v:44O1f!#PA'S5_O!$lQ&aQ!s3%1Q5_!#LI$!s?&b!ss&5!ss55O1f3!ss,!$]o%5`fbO2Q1<fc!#KK,!sa26O1f4!sa,aO2S5bf0Q5bf!#?}$P!$nv&5afcO2g010<Q1<fdQ!#Kv+!sz27O1f5!#Rm+g010[Q4hf5Q2ZffO1fOf3!v]%!#V\0!#p16Q4hO1!sv'S5cO1S5!~]&5d!#Vl-!#_e&5cO!#_e&!$^[F!t8-5Z!t8$6!t8%eO1S5f!#_j15eO!$^r<a!tJ&!#_l%O!#[251E!si$S5g!u9&g!u98e!u9[15!#Lg%!u@$7!u@%hO!$a12!s9%!u=95f!u8+g012OS5i!$`{5!tJ9i!tJ,8!s-%S5j!u`&j!u`6!x]7u!se$9!u1%k!v#^k!#82%l!sw$:!sw%m!v&5m!xAAk!xA-g012lQ5lQ2Zfk!#;q1j!#;q/<!#;q$<!#;q4!s9&S5nO2S5o!#;@%:Q5nO3S5p!sz0l!sz0=!sz%=!sg'q!s}/!#QV$5rO2S5sO2S5t!t$&<Q5sO3S5u!#<o2m!#<o'vO2S5w!sV&>Q5vO3S5xQ1K!#P`&fl!t@%yQ54Q!#Jd,fmO!#V1/!#PK%!#OQ$zO!#:p3{Q1Kfo!w^&|!#;V%oO2S5}!#=5/q!ti%!sd2~!sd%51O2S60Q5}!tY/Q5;!tZ1q!s>'=O2S61!su462Q1KfpQ55O2S63!t[&pO2S64Q59!so,r!uK&qO2S65!sn56!#XY+!#PA$67!#XY/DO!#XY5!#N:%!sp18!#XY2F!#Ux569!#XY8F!sx2!sR$:!#?g$!w7$6;Q5]!w,0u!w,76<!#XO8H!uR%=!#XO/IO!#XO5J!sP%!#Rq26?!#XO2K!uU7@!#XO8K!{\&6A!uX1B!#Rc%y!|90J!|9%J!}5'S6CQ6>O2S6D!t#&6CO2Q6A!s4&!|}%{!sj0L!sj%L!sj,!#Sg,!s<$S6!v]6G!#XM%xO2S6H!#XM+y!vG1f!|,56I!#XG/{!v:5J!#XG5{!xd5K!#XA/M!u>%M!v_'L!#X>2N!sG%N!uI%MO!#X>6O!sJ%O!sJ%NO2S6O!u53P!#XA5P!s^%P!s^%Q!uI5R!x]66QO2S6S!uM3T!xY&}Q6OO2S6U!wU,O!uS'V!xM'UO!#X>3!tS$O!#X>/p+01@!u_0Q!u#%Q!sw'WO2S6X!sk,!s?$S6Y!x+5ZQ1K!sv%6SO2S6[!t7%!s9$!tD+6!$Z>,!tL$B!tL0R!tL%R!t3%\O2S6!$WS3S6^!$Eb<!s%%!$Vf/!$VD,!s%-3yO1!s$+2Q1iO!$V:&!sc13zQ1jO!$VV2O!$VX2!%-j$!$V]4!%Ij%8!#ZB%7O2S6_O4!$U}-f8!sY85!sY&8O2S6`O4f4!$WY+8!$Vc0!$Ve[!$TWF0!#[<&6a!$LLB!$Rj5Q1yO5S6b!$WSK!$Qs+?Q18Q29O1S6c!x~%d!$Wc~!$WcLg014aS6e!y5$|Q26O3!%H<U!uD~!uDP!%DT,6f!u7O!wm+2!#CY$!uD~!uD'!$[g,!toO1?!y^&g!tw~!tw0!w=G!%L^3!$^2H!#f?95L!$YqC!zx$5D!tQ$!%Ku$AO2S6hQ2?!{$+!$Z3a3|Q3~Q!%O1K!uB:44Q43!$Zq~!to,!$ZSF!{}-!wC_Q6h!w'+!$Z~2!$[&'Hf0f2Q2LQ2MO4S6ipB!$[9Vi2f4__x!s:%fi2g4__x!sB%g!s+$:!s+$H!#<6B!#@$+!#9}$j!#<v-!#A}-f4f!#OM%<Q12f9O2S6k!sS32PQ!s;5!t+%6O2S6l!sd&<!#>-0Q1TQ6j!sB&:O2S6m!sE1!#mG/!$[X%5Q2cQ1Af8!#F:$!#OB%8f9!$9M+!sW&!tz$n!$[}$!s?0;O2!%d0$1!tG+o!sI2!s;$pQ11f:!$?{%!th/!s+V!$\iHf!s+$g!#oi$!s+$H!%OR%1!#A{&!~9%q!#C>+!#B1%rQ6]!s;%!#Bv%S6sQ1F!$7a%!sO&!#CL$!#Bf$f3f4f6f9f;fXf\fef{f~OD!zI$!#lD~!#lD>!#oj$df:f;f8f9Q5oQ5pQ5tQ5uQ5wQ5xQ5yQ5{Q5|Q5~Q60Q62Q63Q66Q67Q68Q69Q6:Q6;Q!#OQ16=Q6?Q6@Q6BQ6DQ6GQ6HQ6IQ6JQ6KQ6LQ6PQ6RQ6TQ6VQ6ZQ6[Q6^!#w99!#w/D!#u{,5L!~\%!~MB!%Wa&5O!zB/1!#JE/!#un%!#jR&!#bu/RO1fP!#],%6t!#gh$6tfG!#q[~!#q[E!x=&!t|3<!#]K'6uO1Q10g015g!w2$5!#Qf%kQ5qO2Q5rO2S6!#|9%f0O2S6wO2Q15Q5sQ6wO2g016CflfkQ!#\4/f0fj!#\]%!tJ2=O1Q6v!vI'x!#3F'0Q6xO3S6yeS6zQ6y!z,%eS6{!z4~!z47!#m#'6q!}j&fe!x5~!x5Bi2h5heq_!x>%hQ!v:%!v3~!v3B1!#PS&!{J$S6|!#4z&X!{Q~!{QG!v9~!v9Lf!$R`$fE!~W~!~WI!v+~!v+B!#@p+!%\q7!#T{$q!#S]E!#C{>!#P/$26Q2@O3!#R60!%-_$6}!#N7'~!#8Z'6~!$x<N!u@-1Q2g!%\v$!%\j$!s6$1f2O2S70f3!#8t5!#?K%f0p+01@fE!#3P&K!%\uT!s+$!y-~!y-~!y--!${+?!s%/!#[i1w!s+$xQ3{O3Q1hO!%3LT!#[:%:!#[:%9O2!#[7$!#[j'2!sV86!sV&:!sV$5!sD&6`f:!#[g0!#]2+!s_&3!sQ'_!sQ3!#\8Y!#[cD!#[JW8Q!#[B$!#Tb~!#TbM!}h,71!#W0U8!#Xy~!#Xy1!w&L28O2S72!#]XU!wj,!#YNR!%~zD!#Up:2Q46!#Up~!v#-!$@08=O!tN]2C!s|;>!s|G!#VaB3!%~0-73!suC!{%-73!#W59!%39^f!#Vn$i2i4__x!s:%ii2j5__x1!#of$j!#LF%B012!$z7$I!#7&KVQ1WQ6o!#V$22PQ!#Uv2TQ!#VY'=!#VY=;!sB3>Q6nf>!#Un38O2f@!s<%6pfB!#J;'7f8O3Q6!$$`&9f:O3!#UMI!#U_fi!s+$j!#Of$!s+$!%3b%!#Uq$6qQ6|Q!#UV$6sQ1F!#G:%!#UP6!#qP&6sO!#q]&A!s3$f3!#Ua'ef{f}f~OF!y+$!#>i~!#>i?O;O4i2k1!s5%k!$-6%!&E,$!#XI%Q5mO1O2S74!uD$f:Q74O2O3eO9!sU%!#Q,3;O2O1Q6uO3!$}k$!#P&2f<O!$an%1<fk!#ti%>O1Q!%0h&O!$~1&T!sa4!t&$S75!$~{$<fj!$-[,1EQ7!&J&&!$/,<>!#Qw$>!sO%O!#x/,!s9&S76!zS+<Q76O3S77eQ77!s{,!$Wq&78!sP+>Q78O3S79eQ79!$/R2o!$/R&7:!sW+@Q7:O3S7;eQ7;!$+z%zO2Q6!$/I&55O!$,f,rQ58!#^`2Q1K!$-j%!#_L%qO2S7<!$''/s!$''5!s^%61O2Q7<!t<'>!t</sQ5B!s\7rQ6!td+frO!#{j/frO!$/h/!$Tz%fsO!$SR3!$-q+E!#y5$!$-n,FO!$-n5!$TB%!sj1!$-k0H!$+<4!$-h8H!sr2!%Wt%u!vg/uO!$`=0w!vd8!$-f6J!uG1!$,Q&!uG&6F!u;>!$&K$!u;F!sO%!zj%=!u>04}Q6E!t4$!sW&6EO2Q7=!s4&!{v%}!sm&6M!{f1N!{y'!wq5fz!uK-f{!wg1f|!wb?f}!%WwE}!wX5!vo$6N!vk/6Q!vg,W!vg>6\!tA@6]!t:24}Q6XQ6Y!vT,X!s1,!{L,!$'y'!$&S0S!#3W$S!wX'>!vr/S!vr9K!#8p%!%gH%!$'m$B!t8+7!}C/p+01D!t@0T!t@%!$tX%!t+3!#>;0!&2C8!#TV&!$%~-!sC+q!%Y<0!#Tte72Q3|O3S7!%PCP!#C8B1~Q7!#xU4!#DQ85O6!#BuU!&@=11Q70f!%7;%1Q2g!&3f&f5!wG0B!#?f7:f0Q5i!#dZ2TO1fR!#dY$!xI&!xy$fMfFO!$]W$!#h#~!#h#E!s+$!%A9$!%Ja$Oi2l2Sb!s2$l!%@|<!sX$W!#=a%Pf0O1n20!%9l'!s-$!sZ$i2m1o!sS$mi2n3H!$_:%ni2o2H!$UC$oi2p2!s>&pi2q1!s=%qi2r1!tt%ri2s3Hv!t;%si2t3Hv!&EG$t!%B<'!tJ%1!tp/!%Bi$u3Hop!s3$u!%Bi1!sS6v3Hb!%B^$v!sS?!%M\'O!s+$!%DD2!t#6w3Hb!s3%w!t#HU!s+$GQ34!%=A$33O2!$S:%!sA&!%Mi/0f0!%Av$212G!s+$Si2x2R!s8%x!s+$CQ1Q!#B7&@Q1=!$pq$ei2y2EI!sH$y!t$$Z!x<41!x<'!x7%!sL$C!sLHxi2z2R!wr%z!wr2!yd4i2{2HR!s2${!u`%i2|1!%HG$|i2}2H!zU%}!s+$Ri2~2h!%H3$~i301hpB0130o").
Qed.
End TBLfacts.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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
  { (* [comment removed for export] *)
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
Proof. ltac2:(KReplay.run1z (kr_t_RefInflateSafeT ()) [] "##%/p%1g0180g019]S10g01;Gg0000g01<hO2S11g002_S12g008bg003=S13Q13g003bO1O1S14!s,%5Q12Q!sB$!s%4!sH$!s$/S16g00SMg00SgS17g00TGS18O2g001HQ17g01>PQ10Q11Q15Q16O4Q18O3dO5o").
Qed.

Lemma distfix_TBLg : TBLg DISTS (arr_get distfix_a) 5 32.
Proof. apply tblb_sound. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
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
