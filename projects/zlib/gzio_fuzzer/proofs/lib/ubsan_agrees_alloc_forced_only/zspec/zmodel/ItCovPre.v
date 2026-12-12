(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ItCovPre.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 23 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import Prog ZIface InflateState Inftrees ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ItableModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ItCovPre () := KReplay.lz_vm "##k5I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00!t+25Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG2!tm82or!u/:2eq!u->6of_nat!sF<3add!sC=sub!w225Peano2ltK!wi@1!sz=powC;9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only5zspec6zmodel8ItCovPre4Lens5kraft!wx@1!y{<6option00C:!tvu;ItableM!u&$left_rec!v/~!v/'count!ui<4bool!y]>3ltb!z{G1K!vsC2!sHD1C4!tT&9micromega;ZifyClasses7rew_iff!}b>t!siB8or_morph!sNB5mkrelC!},78iff_refl!siEappK!}p;!ucC9and!tyH6eq!v374Znat5Nat2Z6inj_l!~i=>pow_pos_nonneg!#3s74True!y>>:pow!sf&!xV<4list02I!uF5:ZM!uQ,!t#$!{r$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!{[/!#3n53!t6K2!#6Q@2!u{N1!wCB!#5R<!sF%!w776VarMap1t!uH8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vnC7!sQ'0C!su;5eK!#>e/!u|3uni!t\?4kind01!t|F6!sJF4K!uHL1!zJ>5PExpr!sI8!st13Op2!spG3!sIE4!sIE!{==!w+%!vdG5!sJF3!unI5!sMI3!yQ<8B!t@&!sH6!}F-CZ!sT$Checker_soundK!#<m@1!sxA=!sx0!sR6!|V&4find!#:R8eq_ind_r!#=~=eb!#A+v<InflateState7MAXBITS!#F3<shiftl!tWw6ZIface7arr_ge!#;S<8leb_spec!#3&;8BoolSpec00!#CE~!#CE$3cn!#I:=mul!vj=eq_d!u=46Specif7sum!#D$%!yF73not!#?7=8inj_succ!sJ>9i!#?6&!#30D5!x_w!vf,sumZ!t0~re8sumZ_nil!x~~!x~&7kraft_1!t8~!t8&:!t8%step!#7'E7!#Dd75Fals!#De>4!y\$!#A|+!#F{&MorphismsMtrans_co_eq_inv_impl!#G>$ism!s`5?Relation!s6&=eq_Tran!#Km$!t8?NReflexive_partial_app!t9>!sa,:respectful!sM?@r!t0,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!vJE<eq_R!sU=!t4,?eq!u8&!t`;!t%38symmetry!tTIS!sT%ic!#K6@succ!#:r=8lt!#7q$!#P?<ge!#>TH4!si<7add_0_r!#NdA;!#Qr%_rev!#O7Bmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#8-76!#>N$!#3K~!#3K$9cnt_ran!w-F!#L{%5!sOK7!#;@<to!#^9@max!vY?@!#^y$_!sm%_eq!yx=max!yx8!#;O$Z2Nat2i!#Br<transC5!{y+!#PK%6IntDef!#^r%!sE>add!sE?!#`T5!tI$7f_equa!#>z<9pow_add_r!yU<sym!wG=ltb_lt!#9,E!#KSE7!#Sk=N!#K'3!#dc+!#bh<7pow_1!#3?=?!#E]$_mul_pow2!#<[~!#<[%count!ya%!#bZ~del:!#bZ&_S".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Fixpoint sumN (f : Z -> Z) (lo : Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k => sumN f lo k + f (lo + Z.of_nat k)
  end.

Definition sumZ (f : Z -> Z) (lo hi : Z) : Z := sumN f lo (Z.to_nat (hi - lo)).

Lemma sumZ_nil : forall f lo hi, hi <= lo -> sumZ f lo hi = 0.
Proof. intros f lo hi H. unfold sumZ. replace (Z.to_nat (hi - lo)) with 0%nat by lia. reflexivity. Qed.

Lemma sumZ_snoc : forall f lo hi, lo <= hi -> sumZ f lo (hi + 1) = sumZ f lo hi + f hi.
Proof.
  intros f lo hi H. unfold sumZ. replace (Z.to_nat (hi + 1 - lo)) with (S (Z.to_nat (hi - lo))) by lia.
  cbn [sumN]. f_equal. f_equal. lia.
Qed.

Lemma sumZ_ext : forall f g lo hi, (forall j, lo <= j < hi -> f j = g j) -> sumZ f lo hi = sumZ g lo hi.
Proof.
  intros f g lo hi H. unfold sumZ.
  assert (A : forall n, Z.of_nat n <= hi - lo -> sumN f lo n = sumN g lo n).
  { induction n as [|n IH]; intros Hn; [reflexivity|]. cbn [sumN]. rewrite IH by lia. f_equal. apply H. lia. }
  destruct (Z_le_dec lo hi); [apply A; lia|]. replace (Z.to_nat (hi - lo)) with 0%nat by lia. reflexivity.
Qed.

Lemma sumZ_split : forall f lo mid hi, lo <= mid <= hi -> sumZ f lo hi = sumZ f lo mid + sumZ f mid hi.
Proof.
  intros f lo mid hi H.
  remember (Z.to_nat (hi - mid)) as n eqn:Hn.
  assert (Hhi : hi = mid + Z.of_nat n) by lia. rewrite Hhi. clear Hhi Hn.
  induction n as [|n IH].
  - rewrite Z.add_0_r. rewrite (sumZ_nil f mid mid) by lia. lia.
  - replace (mid + Z.of_nat (S n)) with (mid + Z.of_nat n + 1) by lia.
    rewrite !sumZ_snoc by lia. rewrite IH. lia.
Qed.

Lemma sumZ_nonneg : forall f lo hi, (forall j, lo <= j < hi -> 0 <= f j) -> 0 <= sumZ f lo hi.
Proof.
  intros f lo hi H. unfold sumZ.
  assert (A : forall n, Z.of_nat n <= hi - lo -> 0 <= sumN f lo n).
  { induction n as [|n IH]; intros Hn; [cbn; lia|]. cbn [sumN].
    assert (0 <= f (lo + Z.of_nat n)) by (apply H; lia). specialize (IH ltac:(lia)). lia. }
  destruct (Z_le_dec lo hi); [apply A; lia|]. replace (Z.to_nat (hi - lo)) with 0%nat by lia. cbn. lia.
Qed.

Lemma sumZ_mono : forall f g lo hi, (forall j, lo <= j < hi -> f j <= g j) -> sumZ f lo hi <= sumZ g lo hi.
Proof.
  intros f g lo hi H. unfold sumZ.
  assert (A : forall n, Z.of_nat n <= hi - lo -> sumN f lo n <= sumN g lo n).
  { induction n as [|n IH]; intros Hn; [cbn; lia|]. cbn [sumN].
    assert (f (lo + Z.of_nat n) <= g (lo + Z.of_nat n)) by (apply H; lia). specialize (IH ltac:(lia)). lia. }
  destruct (Z_le_dec lo hi); [apply A; lia|]. replace (Z.to_nat (hi - lo)) with 0%nat by lia. cbn. lia.
Qed.

Lemma sumZ_scale : forall c f lo hi, sumZ (fun j => c * f j) lo hi = c * sumZ f lo hi.
Proof.
  intros c f lo hi. unfold sumZ. induction (Z.to_nat (hi - lo)) as [|n IH]; cbn [sumN]; [lia|]. rewrite IH. lia.
Qed.

Lemma sumZ_add : forall f g lo hi, sumZ (fun j => f j + g j) lo hi = sumZ f lo hi + sumZ g lo hi.
Proof.
  intros f g lo hi. unfold sumZ. induction (Z.to_nat (hi - lo)) as [|n IH]; cbn [sumN]; [lia|]. rewrite IH. lia.
Qed.

Lemma sumZ_zero : forall lo hi, sumZ (fun _ => 0) lo hi = 0.
Proof. intros lo hi. unfold sumZ. induction (Z.to_nat (hi - lo)); cbn [sumN]; lia. Qed.

Lemma sumZ_one : forall f lo j hi, lo <= j < hi ->
  (forall i, lo <= i < hi -> i <> j -> f i = 0) -> sumZ f lo hi = f j.
Proof.
  intros f lo j hi Hj H0.
  rewrite (sumZ_split f lo j hi) by lia. rewrite (sumZ_split f j (j + 1) hi) by lia.
  rewrite (sumZ_snoc f j j) by lia. rewrite (sumZ_nil f j j) by lia.
  rewrite (sumZ_ext f (fun _ => 0) lo j) by (intros; apply H0; lia).
  rewrite (sumZ_ext f (fun _ => 0) (j + 1) hi) by (intros; apply H0; lia).
  assert (Z0 : forall a b, sumZ (fun _ => 0) a b = 0).
  { intros a b. unfold sumZ. induction (Z.to_nat (b - a)); cbn [sumN]; lia. }
  rewrite !Z0. lia.
Qed.


Section Lens.
  Variables (lens : arr) (lens_ofs codes : Z).
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall s, 0 <= s < codes -> 0 <= arr_get lens (lens_ofs + s) <= 15.

  Definition L (s : Z) : Z := arr_get lens (lens_ofs + s).

  Definition cntk (k l : Z) : Z := sumZ (fun s => if L s =? l then 1 else 0) 0 k.
  Definition cnt : Z -> Z := cntk codes.

  Lemma cntk_0 : forall l, cntk 0 l = 0.
  Proof. intro l. unfold cntk. apply sumZ_nil. lia. Qed.
  Lemma cntk_step : forall k l, 0 <= k -> cntk (k + 1) l = cntk k l + (if L k =? l then 1 else 0).
  Proof. intros k l Hk. unfold cntk. apply sumZ_snoc. lia. Qed.
  Lemma cntk_range : forall k l, 0 <= k -> 0 <= cntk k l <= k.
  Proof.
    intros k l Hk. remember (Z.to_nat k) as n eqn:Hn. replace k with (Z.of_nat n) by lia. clear k Hk Hn.
    induction n as [|n IH]; [rewrite cntk_0; lia|].
    replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. rewrite cntk_step by lia. destruct (L _ =? l); lia.
  Qed.
  Lemma cnt_range : forall l, 0 <= cnt l <= codes.
  Proof. intro l. unfold cnt. apply cntk_range. lia. Qed.


  Lemma count_k_spec : forall k, 0 <= k <= codes ->
    arr_len (itm_count_k lens lens_ofs k) = 16 /\
    forall l, 0 <= l <= 15 -> arr_get (itm_count_k lens lens_ofs k) l = cntk k l.
  Proof.
    intros k Hk. remember (Z.to_nat k) as n eqn:Hn.
    assert (Hk' : k = Z.of_nat n) by lia. rewrite Hk'. assert (Hn' : Z.of_nat n <= codes) by lia. clear k Hk Hn Hk'.
    induction n as [|n IH].
    - rewrite itm_count_k_0 by lia. split; [apply it_zero_count_len|].
      intros l Hl. rewrite it_zero_count_spec, cntk_0. reflexivity.
    - destruct (IH ltac:(lia)) as [IHlen IHv].
      replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
      rewrite itm_count_k_step by lia. cbv zeta. split; [rewrite arr_len_set; exact IHlen|].
      intros l Hl. rewrite cntk_step by lia.
      pose proof (Hlens (Z.of_nat n) ltac:(lia)) as HL. fold (L (Z.of_nat n)) in HL |- *.
      rewrite arr_get_set. unfold arr_inb. rewrite IHlen.
      destruct (Z.eq_dec l (L (Z.of_nat n))) as [->|Hne].
      + rewrite !(Z.eqb_refl (L (Z.of_nat n))). replace ((0 <=? L (Z.of_nat n)) && (L (Z.of_nat n) <? 16)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
        cbn [andb]. rewrite IHv by lia.
        pose proof (cntk_range (Z.of_nat n) (L (Z.of_nat n)) ltac:(lia)). apply wrap16_id. lia.
      + replace (L (Z.of_nat n) =? l) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
        rewrite IHv by lia. lia.
  Qed.

  Definition count : arr := itm_count lens lens_ofs codes.

  Lemma count_len : arr_len count = 16.
  Proof. unfold count. rewrite itm_count_eq. apply (proj1 (count_k_spec codes ltac:(lia))). Qed.
  Lemma count_spec : forall l, 0 <= l <= 15 -> arr_get count l = cnt l.
  Proof. intros l Hl. unfold count, cnt. rewrite itm_count_eq. apply (proj2 (count_k_spec codes ltac:(lia))). exact Hl. Qed.


  Definition max : Z := it_find_max count.
  Definition min : Z := it_find_min count max.

  Lemma max_spec : 0 <= max <= 15 /\ (max = 0 \/ cnt max <> 0) /\ (forall j, max < j <= 15 -> cnt j = 0).
  Proof.
    unfold max. change (it_find_max count) with (itm_max count). rewrite itm_max_rec.
    destruct (find_max_rec_spec count 16 15 ltac:(lia) ltac:(cbn; lia)) as (A & B & C).
    split; [exact A|]. split.
    - destruct B as [B|B]; [left; exact B|right]. rewrite <- count_spec by lia. exact B.
    - intros j Hj. rewrite <- count_spec by lia. apply C. lia.
  Qed.


  Lemma min_spec : 1 <= max ->
    1 <= min <= max /\ (min = max \/ cnt min <> 0) /\ (forall j, 1 <= j < min -> cnt j = 0).
  Proof.
    intros Hm. pose proof max_spec as (A & _ & _). unfold min.
    change (it_find_min count max) with (itm_min count max). rewrite itm_min_rec by lia.
    destruct (find_min_rec_spec count max 16 1 ltac:(lia) ltac:(change (Z.of_nat 16) with 16; lia)) as (A' & B & C).
    split; [exact A'|]. split.
    - destruct B as [B|B]; [left; exact B|right]. rewrite <- count_spec by lia. exact B.
    - intros j Hj. rewrite <- count_spec by lia. apply C. lia.
  Qed.


  Definition kraft (k : Z) : Z := sumZ (fun l => cnt l * 2 ^ (k - l)) 1 (k + 1).

  Lemma kraft_step : forall k, 1 <= k -> kraft (k + 1) = 2 * kraft k + cnt (k + 1).
  Proof.
    intros k Hk. unfold kraft. rewrite (sumZ_snoc _ 1 (k + 1)) by lia.
    rewrite Z.sub_diag, Z.pow_0_r, Z.mul_1_r. f_equal.
    rewrite <- sumZ_scale. apply sumZ_ext. intros j Hj.
    replace (k + 1 - j) with (Z.succ (k - j)) by lia. rewrite Z.pow_succ_r by lia. lia.
  Qed.
  Lemma kraft_1 : kraft 1 = cnt 1.
  Proof. unfold kraft. rewrite (sumZ_snoc _ 1 1), sumZ_nil by lia. rewrite Z.sub_diag, Z.pow_0_r. lia. Qed.
  Lemma kraft_nonneg : forall k, 0 <= kraft k.
  Proof.
    intro k. unfold kraft. apply sumZ_nonneg. intros j Hj. pose proof (cnt_range j).
    apply Z.mul_nonneg_nonneg; [lia|]. apply Z.pow_nonneg. lia.
  Qed.

  Lemma left_rec_spec : forall n len lft,
    1 <= len <= 16 -> Z.of_nat n = 16 - len + 1 \/ (len = 16 /\ (0 < n)%nat) ->
    lft = 2 ^ (len - 1) - kraft (len - 1) \/ (len = 1 /\ lft = 1) ->
    0 <= lft ->
    left_rec count n len lft =
      if 2 ^ 15 <? kraft 15 then None else Some (2 ^ 15 - kraft 15).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ItCovPre ()) [] "#'fMp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000OS11Q!s1$10S12Q12g001NS13g001iS14g002ES15g002cS16O1f1O2S17Q14f1Q!s?$3HS18Q!s%,6O1O1S19O1S1:O1S1;O1S1<O2S1=O2S1>g003mS1?g004GS1@!tF%4aS1Af3O1g005AS1Bg005^S1CQ1<f2O2Q15!t&%2S1DO3Q13Q!sa$f2Q1<O3S1Eg006;S1Fg006SS1Gf3O2O!s`$?!sQ,Cg0072S1H!sv$!t},IQ1Cf3!t3/JO2g007OS1KQ1JO1O2!tD/!sQ,!tV-!s8'S1LO2O2S1MQ!vb$97S1Nf3O2S1OQ1@g009US1PQ12!ue$:7S1Qg00;`S1Rf6f5f4O4g00=HS1SQ!sN,=hS1TQ1HQ1I!wA%>ES1UQ!s%&!u?&VO1S1WO1S1XO2S1YQ1KQ1XO1S1ZO2S1[g00>jS1\!s{'?LS1]Q12Q1CQ1YQ!sL%^O2S1_n010!s#$2!yK%`O3pB1000!s+5i203lftpB1120i213len!s3$1S1ai221npB0122!t7$2Q1>!w[+Q1AQ1GO1Q!xD+EQ1FQ1GQ1GO2S1b!x1%MQ1Og00?nS1c!sb6B!u5$<f5!y?1dO3S1e!w|,5!yB&fQ1bO2S1g!y4-Q1NQ1d!tR&fg00@US1h!s<$NO2S1iO2S1jO2S1kg00A1S1lQ1eQ1g!se'2f0i231x!u`$3Q1NO1S1m!sz&jg00AYS1n!ux'@!wG$!s\$!sW'!s9+!{x%B>S1o!u/&1f0O3O1i241y!sU$4!s[%S1p!u{,mg00B\S1qQ10!t5'!vB%A!t60!s1-0g00CAS1r!sP%f0O1O2!t%'s!wL$NQ!sD&!u|$tO<Q1d!s%$!s<%dO2O<g00C[S1uQ!vx$!s+$ig00DDS1v!s4$fQ1rp-0Q1fO2Q1@!s1%Q1fO3eO3Q1n!u$'F!tz$hg00DjS1w!tO't!s/+O<O6O6f2O4Q!wN$ELS1x!{w$Cf6!xi,O2Q!x&&IO2S1yQ14!s4$Cf7!sK7!|a%Cf8!sC/O2!{H/!sh'!sv$zg00F4S1{g00FPS1|!sf&9!z;/}f1O3pB0!|,$52Ha!vv$5Q1zQ1{!su'!tH%}O2S1~!t?-125p-0!vE$2g00G4S20g00GTS21g00H@S22g00HlS!x?$g00IUS24!s1%J>!s-&_!tZ'25g00K=S26!s@%KfS27Q27!yO$O1S28O2S29O3Q!sH$!}1%2:O3g00LES2;O2g00M1S2<Q21O1!s?$MQS2=!s5$g00N1S2!tE&NOS2?!zs$O2S2@f!sE$mS2A!{E$O4S2Bg00OKS2C!#43&OiS2Dg00PMS2E!s;'Q8S2Fg00QWS2GQ2Gg00R7S2Hg00RWS2IQ!sQ&Q2FQ!sG$Q!sB$S;S2J!sB;_S2K!tt%TJS2L!{>+2Mg00TmS2Ng00UTS2O!sL%V7S2PQ12Q!sR&<O2S2Qg00VZS2R!s9$8!w'+SO3!sN'!xt+2TO3S2UO4g00W=S2VO7g00W]S2W!tr:XAS2X!sB7f3O6S2YQ!uT9Q!uO$Q!u?$XeS2ZQ2MO4Q2VO7O7O7Q1\Q2GO1Q2D!sd9!t]8!t:BTg00YLS2[Q2S!t:&S2\!s[BSQ2[Q2Q!tj+!th,!ul94O6S2]O8O8g00Z3!sJ,HO2S2^g00ZUf0f2Q1rQ1Sg00[GS2_O!#6a$!s6$gf0f2O2Q2_O3dg00\S!xf%f1O3O4S2`i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!~-$9i2:4__p!s4%:i2;4__p!#6B$;!}z+!#9\0!#:L&0!#:L-O3Q13f1Q1i!#4H$>f4!#<V1129!s+$:!s+$;f0!sy$!#>]$Q1QQ1RQ1Gf9f8O4Q1`!#@#'9!#;;$2af9f3f7O5i2<7__arith!uG$<i2=6__sat0!s6$=i2>!s6%1!s6$>i2?3Hn!sC%?i2@4Hpos!uX$@i2A4Hlft!s4$Ai2B2H!#>%$Bi2C4Hle!s4%C!s+$!#9m$1Q10Q1aQ1!#>I627f4O1!#>M6!s@&2!#>N/]2S2b!uz,!#Ad-]PS2cf5g00]mO2!sB-Q1T!#D6$_VS2df4!wI,g00`6S2e!tZ$Rf5O3O2S2fQ1NO2Q!#Ai%!w/%f7Q1Bf5!sa,Q2fO4!#Ag0Q1]Q12f4O2!#B#12g!tY,!x/+f0!wz$i2D1o!vE$Dg00aYf5Q1X!th$b;S2hQ14!s8&Q1hQ1Xf5O2Q2c!s:&O3Q2cf6!sF&SQ!sV%7!s6$S2i!sY&7!|&&!vS4f1!vD4Q2d!#;[-S2jQ!v=+9O3S2kO2S2l!v@7;Q1B!#;W-Q2l!v@:8!v@3!v$$f1Q14f8!uC%2b!#76$b_S2mf9!#A\%!u;7!u-,!tJ-f0O2S2n!tu7<Q1Bf:!uY/oQ2n!tx5!wb$E1z!wb$E!t_+dES2pf8!#Hd'!sl+qO2!trBf0Q2mf:!sU%r!tj92oQ2r!t[8!tV/!tI$!v-Bpf9f0O2!tA-s!tA=s!tA?!#Me'8Q1CQ1~Q1KQ1}O!#M71!wD,3S2t!sX,!s;'!zC&2!tk'Q1I!tl0u!t'$HQ1If:O2Q1K!s?'vO3f5!t3,C!#CD+!x40w!s[$Q2w!tg&!vG&!sU-;!sU/x!sU&x!s5%y!sS$4Q1N!yQ%z!t{01!#D5$2{Q2mf=!{C$!t{+=!t{%!s<$S2|O3pB112@!#5V$!#C|%2y!~0$dbf<!#4'/eBS2}!uQ&<!v^/~g00ebS30Q2~!|Z%!sM'=!sM-31Q30Q31!#3^%!t|&!uj0>!uj-32O2S33Q1KQ32!u;%!wI&>!uI1>!uI%!s<$S34O3!#9p%2!su-3S35!w&'!s9%!s1$3!uh$!s7%!vh$36Q14f0Q1<O!tM$7!#8L2CO1O1S38!#;l+!tZ$!u+,9!y|/1!#:z$3:!#8s+C!sM%;!#8v$!#Im%!ux,!sr0<!xd%3<!s5%!x&$4f3!#6?%!vb:!#9#,S3!v:%Q3>!v_04!v_14!v_%!s<$S3?O3i2F1H!y/$F!y5'112B!s+$C!#;k&!vZ/!tA,!s;0<O2S3@O2S3A!vf3B!vf%B!vf+!u+/C!s3/!#YD-!t%/3S3!#<j,B!sS%F!vu9!tv5S3GO2S3H!v<$GO1S3IO2S3J!u82XO2S3K!yP&2m!sf+1S3L!#5&&!wK'3J!w#%3L!v{%2q!yi%M!#5d2N!s`3!to,!#BR$!sl/1I!s1$S3N!#58+c!vl3E!ta%OQ3DO3S3PQ13Q!v</E!ui%QO2S3RO2S3S!sh-BQ1AfE!v;1TQ!w>'3E!#Q<%3TO2S3U!{~%VQ1lQ3PQ3R!sl'!#To-Q1Bf0!su/W!sA%S3X!t:&O1S3YO1S3Z!t76YO2S3[O2Q!#W5GpQ3OQ3ZQ!#VVNs!v3&Q3Y!s^'!sa'27!sa&3Xg00f;S3\fE!v@+!#W/&!vo$O<S3]O<S3^Q3DQ3D!sE&3D!}T+!s=$O3eO<Q1uQ3EQ3Q!s+$[Q1v!s/$E!#Vw%3EO!#Vw&!s=$!#Vw9Q!#Vr-!u9,!tT%_O6O6S3`f2O4S3aQ3Vg00f_S3bfFO1!{{'AfF!wZ%cQ!#W@$!{o%dQ!#W+'3GO!#Vx&3H!#Vd0S3e!#Uv&|!sb%!#VC+!vz$5S3f!#V@/!sh,S3g!#V8$S3hf0f5O1Q3g!w8$!#Tc$Q!#T\%Q2@Q!#T%%!#NiAP!#@r$gDS3i!s7+Q2TQ2M!#RI+!~5$jO3Q!#Rn%6O2S3kO3Q2N!sW&3jQ3kO3S3l!#O[%Q2^Q2`!#N+$!#Mx$!#Mo$!uX$9Q!}s<!#@?%I!#CW$!}s%!~a%m!#<V%9f0Q3LO1S3n!#LI$!#L?$!s+->i2G4cstr!s4$G!#LB$g00g!vI%pQ2mf0O1!#50+3Gf0!#K<$i2H1l!tr$HS3o!tc,BQ3G!}C/pO3g00iIQ!sK-3pQ!yH$Q!yC&3cQ3dQ3eQ3fQ!wu/!wr4!#Y+$!wwJO!wl1TO3!s'&[Q2T!wCBQ14Q3p!u>,f0!v`;!vX/O4O6!wt;3I!#6j/3NO3eQ1K!#82-qg00joS3rO6!vw$F!s+$!#Ad$B!s+$Cf?f0f=f<f3f6O:i2I1e!s?$I!wm$30Q35O1g00lYS3sQ1Cf?!wR/t!#7s5A!tJ%u!#?I+?O!#>U/vO3S3w!#?L+?!#;U%x!#8?+A!sP%yO2S3zO2!#8<2A!#8<0{Q3v!#7'%x!~X'{!yk%S3|Q1lQ3wQ3z!#894!#7v$!u#&}O1S3~!sq6}O2S40!#7vMuQ3~!#7vTAO1Q3}!#7v=Q3\fA!uu+!#7q&A!#7q%41O<Q3vQ3v!#7n&vO2!#7_%xQ3yQ3xQ40Q1v!s5$x!#7_&x!#7_+xQ3x!#7_I!tz&41!#gW%<O4S42Q3|Q3bfB!#7T-!#@g$43Q!#gn'A!x%-44O2S45Q!#gi-B!sF/6O!#gl3!#B<-47O2S48!#84149!#84/1CfD!sZ/:!#8C34;!#g]54:O2S4<!#g]0S4=!#\a%!#8E>D!#b[9nF!#a=T3kQ2N!#3f+O6!#bJxQ2[Q3k!#bE&4>Q2YO7S4?!t<,!sfE!#:-%kQ2TO3S4@!u%'8O8!#:2@!s+$:!#`Z&!~s$!#B^+3g00nj!#m=&3Q17f2O2S4A!#Fh-3<!xr1!#`^-f0Q14fDQ1<O2fDf5fBO4!#6{,>i2J!#_v$2!s6$J!#7#/!#;s'KQ1BQ3t!y_/!{O$BQ2p!y|$KQ3tO1O2Q2mQ4!{]$O3!#5u/!#JL,f@!#5i/4CO3S4D!#5i+@!#5i$4EQ3FO2S4F!#5Z4B!#5Z/4GQ4C!#4g$4!#E_&4G!#5Z%4HQ1lQ4DQ4F!#5Z:!#L>$4IO1S4J!sq6IO2S4K!#5ZMBQ4J!#5ZTBO1Q4I!#5ZA!uu,!#5Z&B!#5Z&LO<Q4CQ4C!sB&4C!#5Z&!vi$Q4EQ4KQ1v!s/$!#F;&4!#F;+!s=$!#5ZI!tz&4L!#5Z%=O4Q4HQ3bfC!#5W-C!y&$!#5T$!#4}$!#5B&47!#53'4!z}2!#4n2E!xY/M!#4n2!#4k6M!#v`/!sK$!#F%\!#42%O!vq$@!~=&N!#EEPf0!{d%!#Mp-!uL/O!#E:+fEO1!}W/!}M5!|5,!sy$@!so/P!s3,!#]/+BQ4!#VW,!tc+Q1K!#Ee$!}|-4!sI%!#F#$O2!#Qm&f1fAf0!#Bm+K!#<u$!s_/4!s_'A!~\6!#AS$D!|v%Q!~h,B!u}1RO3S4S!~h,B!~h&T!#AS+D!sP%UO2S4V!~w5D!~w1WQ4R!~+&T!z+'W!~w'X!~w$SQ4V!~w;!u#&YO1S4Z!sq6YO2S4!#RKM4QQ4!#RKUDO1Q4Y!~wBD!uu+!~w'D!~w'\O<Q4RQ4R!~w'R!~w+TQ4U!s+$[!~w$T!uS$!~w%T!~w,TQ4T!~wJ!tz&4\!~w&?O4S4]Q4XQ3b!#T5$!~z'!#W~$4^!~}':O2S4_!#3$,M!#A54F!xK/`O!$%~1S4a!#3B2!#MS-4b!#A24c!#3E6bO2S4d!#A22eQ!#3K]4NQ2N!#?J+!#Q\J4Of0!~y-G!~yIg00oGS4f!~+$fBO!#_g&4fQ47O1S4gfCO3g00oe!zr-g010_!zi&HQ1IfDO2S4h!v3'fQ4:O1S4iO2g011O!{#+!tl$4!sl-2JS4jQ!{v2!s-%O4S4kQ1Hg0131!sh2!x2'lQ!sd,!t'2Q4kO4S4mg013^Q4lQ!s1$4TS4n!sX34kQ4!}K2g015K!tU&O4O3Q1HO4Q1Ig016:S4o!sQ$IO2fDQ4ig016f!sc17Q!tS&ifDf0O6O;!#5U%4<O2S4pQ4pQ!sl%4pO2O9i2K5lemm!$0k$Kf0!#bi&!s[%8O2S4q!t1+f0Q4p!#a]+!}_%qO2!wF'g!w>$8@S4r!s6$7!#B=0O!#6S+C!#6S0sO3S4t!#6S+C!#6S%uQ3QO2S4v!#6D-3TQ4s!#5=%uQ!#ah%4wQ1lQ4tQ4v!sM'Z!sM0!#`~S3^Q4sQ4s!u^'s!#4?'uQ3Q!sz%Q1vQ4!s8$!#4?%u!#4?+uQ4u!#4?$!#^x$f@O4S4xQ4w!#XS,!#3^%MO2S4y!#3^,`!#?`+d!#3G2z!#3G2H!vi/{!#3G4|!#3G6{O2S4}!#3G2~!#MSZQ!#KPKMQ2[Q!#KB,!#K@N3Q36f1O2S5!$9G'Cf!#<<,!uE0!#J|/H!#J|$HfFO3!#4N@O3O6O2i2L2H!#[I$L!yg&!#3x$BO!|+'!vg&6O2S5!#@Z1!#?Y+7!#?Y&C!#@f1!#[t&4<!sN$:O1S52O!#pR+!#?'$53!sJ$hf0!#@w+!t5&!}N-Q!sM$!#CG$!tI%!sq$!sl'!sa-!z>34yQ4zQ4|Q4~!zJ%fGO2S54!zI+fH!#;$0fIO2S55!zR256!zR/fJ!zB457!zB5fJO2S58!zA259!}Z'!zD6>!s<$?Q12f2O2S5:f1!s5&3O2S5;O4!#fYMQ!#fT-3kQ2SO3S5<Q!#fL-!$J7%2S5=!#fQ/!s`$!#fW&5>!#HI%!s=+2SO3Q5=O3O3!#<<Gi2M4__x!$5M$Mi2N4__x!wz%N!v,,!yP1f0!{p%?!#8_$!yR$!sA%I!#gE$!xz&f1!sD%!xt%!{~+M!s+$N!$&d$JO1Q1KQ1CfJ!#3R,5@!#<V&Q5@O2S5A!|J7i2O!#TL$!sB%Oi2P!s6%!#Tr$P!|j/!xg&CO2S5B!#H{$KfCO1f1O6i2Q1!sS%Qi2R1E!s1$R!}8%!s2%i2S2n!yh%Sf0O1i2T1sn200112T00021112I1112!#V#$T!sQ$@f:f0f6O7!s4$L!#Jm$!#9_&!$%j+3S5CQ2tO2!sC,;!sC/DQ5C!wH/f;!}a+<O!#{5/!#|D$!s<%S5EO3f0Q31!#~\4!#~;-3BQ!#}p&3:Q!#y]'f2!#xq$5!#Un%!#`&,3!t[0B!#|j13?O!$P{+!#|U&!#|O0!#{z-3u!#u}-3y!tM$3K!tC&!#N|+3!u<5!$+J/{!#z;,Q3q!z1+!$+-0!yx-G!sw&!#{44!t1+IO2S5H!#jb%!#{2+1cQ3SQ3VQ3`f3O4!#mr01!#rTa!~y'T!~k%!#r-&!#qxV5H!}D$!#qY+Q!#qR/!|#'3qQ!#lt'@fAf0f=!zp'!s+$!#m0$!#m&&>f0f<f;f5O!#;g$Lf1f0O2!{r$!$3}$12!s/&!{\,!sD-211000!s'$!y]08!y]+9!{:19!{:%!s<$!xt+2v!u`'!$656f0!$5w6=Q1B!$3A-f0!$6&=g018dS5I!t8$NO2Q2hQ1h!s4+!yd%2vO2Q1T!s<'O3!$7Y%!u/%;!u/%;!uE%!s\$!$=o$hQ5E!sm/5!#\S$!$=n9!u:0@Q1B!$2i/5JQ34!u>8f1!u#$|!t8&0Q!$ai%19FS5K!#c;$f@Q!$V9&O1!{a$!#PY$!s:&S5LQ1Kf@!#=`$S5Mi2U1d!v?$U!wO%f?Q12Q!su$f0!si1!$QX$2!sg-!|M&!#l{/43Q45Q49Q4;Q4=!#>G%CO!#^I+fDO!#>D0EO2S5N!#^R<fF!#^BDfF!#^Apg019bS5O!}s-k!#<nI!v^%f0!#4#,!#{<$!}i%f0Q1KfFO1!#R:;O!s+$!#;21Bf?!xf$g01:If?O1O6Q10Q5Mg01:jS5P!}2'BQ1B!#s@$1O!#_\05Q!sA'Q27!sD$1S5RO2S5SO3S5T!sh&!sM+B!sk&!si/UO2S5V!#Xg%!#LmE5Q!sv$r!t#%O2Q5SQ5Vg01;US5W!si'!s%/B!#[a:!s1-B!sS'rQ12g01<;S5X!s:%g01<^S5YQ1B!#4v$O4O2i2V1m!sc$V!s+$2S5ZfAfA!sg%fAO2Q5RQ5U!#]AT1O1!s^-!#]A91!vg+!#]A&!wa$O<O<OBO<!#R70!$<\,A!x,1[O3S5\!#?9+A!#R7$5]Q3;O2S5^O!#aU3C!x+1_Q5[!#=0$5]!}9&5_!#aU%5`Q1lQ5\Q5^!si'!#aU2!$>N$5aO1S5b!sq6aO2S5cO!#RzL8Q5b!w:UCO1Q5a!w:BC!uu+!w:'C!w:%S5dO<Q5[Q5[!zV'[!#T<&!vi$Q5]Q5cQ1v!s/$]!#T<%5]O!#T<&!s=$!#aUI!tz&5d!#aU%>O4S5eQ5`Q3b!#cD$!#aU&!#Nb%fQ3bf3!s?/3!}}$4_Q4aQ4cQ4e!#6R%F!#6R-G!#6R1H!#ab2!#6O/I!#6O?!#NP/!sC$!#}d$Af8!#3X$!#}V'A!#=q&!#c<-A!$J<$!#oJ>Af;O1!#o?E!sO%O2S5g!ta3yf2f0f7O2i2W1!#\`$WS5h!tk$!zL%gO2S5i!sV$!#3o&!#Oj8!#O`$!$dA'5j!$2@O!#Nk$!#OX&!#{U$!#pO+3k!sN'S!#pX$5l!#9=I!s+$MQ!|V-!#8&%0!$HT0!$?f%B!#Wa0!#N]0f0Q1Af<O1fLO2!#9l,J!#9r:i2X!#N6$5!s6$Xi2Y!s6%!tw%Yi2Z5cstr!#W{$Z!#:I-O4Q5Tg01=BS5m!u+,BQ1Af2!x;%n!#4B-oQ!#?V;27!{c$1S5p!#?]$!$Jn$5q!#?`'!#Xs45n!v3$2mQ5o!v=%!#<|%!s\-!#;s'4f!td'1S5r!tA&!s5&sO3S5t!#6L/2!#6L0uQ5u!#;PMrQ5u!#3x&uO2Q5s!s7$!#5TR2O1!s^-!#5T92!t}+!#5T&!wA$O<O<O<Q!#n^/4^Q3bf4!#3x-!$M3$5v!#Zp/54Q56Q57Q59!~o,!~]$S5w!~r0!~]$Q!}1$!#Zt,x!~a3<!~a5S5y!~d9!#R^%z!#Z~2{Q!~Q0zO2S5|!~Q%S5}Q!#Ny^!}u+!}l$~Q2NQ5~!#NqQ3WQ3WO!$AE+1Af=!#D#1!}9<!}/%!|}%!|t9tQ!|o%!{+%!|8%6!y#$5K!{z01B!#v+$!xF%61!|0'1BQ6!#3<-!sD$2!}9+f0O2S63Q1K!#a1&!}+0!#c?-!#:E&!|~'Q!sm$!#Fi$!sb0g01=^!~q&C!s]+!|d-6!zH$3!#NN&mQ64O1S65O2Q14Q65p,5codes!t:%!#|a3F!u|%6!#A{+D!t,17O3S68!#A{+D!#A{$69!#|a+!$JR$6:O2S6;!#B24F!~d06<Q67!#A?$69!zF&6<O2S6=O2O2S6>Q1lQ68Q6;!#B5:!u&&?O1S6@!st6?O2S6A!#B5L66Q6@!#3_TFO1Q6?!#3_AF!ux+!#3_&!vL$O<S6BO<S6CQ67Q67!sE&67!#B8&69Q6:!s+$AQ1v!s/$9!#B8%69!#B8'!s=$!#B8I!t}&!tE%DO6O6fAO4S6EQ6>Q3bfG!#5$-G!wr%FQ3bf6!s?/!#<1%!#pH$bO2S6G!#pH,{!#@j2Cf!$h#-6HO2S6I!#i616J!#5@/5@!#5<36K!#BN0A!#5,16L!#Ci%IO2S6M!#Cl+J!t^1fKO2S6!#S@1S6O!#Cr/L!tM5P!#SF5L!#SF2S6Q!#86+!#XA%!#83,!#78$6R!#D&2!$eC$6SO2S6T!#D0>>!#D0J!$cr$6U!#D01!#8G-!sC&12W!$x4,!s%720Q21Q22Q!{g$!%&@%!%&]$27Q28O1S6VO1S6WO1S6XO2S6Y!sR%g01?JS6Z!s1%@3S6[!sz$IO!sm'6WO2S6\O3Q2:O3O3Q2;O!#9v'O3!#n72!#n=,4O2S6]f!s;17O2f5!#Em+O4f!sa+!s:%f3!sV08O2f6!sV/!#n~-!$D'mMQ!%#J/6^!$~k::O6!%$zE!$9@A!#Yx'5=!#pU&9O2S6_!#Gl+!t0_!#ew/!t,%VO2!#ql/8Q1U!%?D,6`!zM%a!#qy-!#r?'!sD%Q!tml!tQ/!tN$O2S6b!wH$!#i[$!za$c!t:K!$Ic[6b!#A0'!x[9;!x[1!#B8D5>!#u/%!xO'!#uF'5=O3!v`/O8!s$'!#MGF!s+$Ni2[4__x!%<H$[i2\4__x5!s4$\i2]4__x!#j=$]i2^4__x!#j=$^i2_4__x!sx%_!s+$:!s+$;!#3_A!#@@&f!wh$df8O2Q5Kf1Q2pf3f4!#@<$!#>=$CQ2pf7!#vg$8O2Q1Cf9f5!#j%$iQ!$q]08O2S6ef=O!#CZ/f5O2f6!#~z$!s7%7!sr%!#8X0!s+8!#wY1!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!%-a,4fOQ1<!#Bi$!#Dn$1BfOQ1Af?!zY%f!#D|-S6g!#C4+!#9]%OO2S6hQ2mfOO1fNfOQ1KfOO!$`r'!sp&Q6gQ1KQ6fO1f;f>fEfFfMO?!#G^,O!#GX@i2`!#Qg$!y9%`!#Gh4i2a2H!#HX$a!tL&60O2Q!$35$!#Ep$!$$q33bf5!#>}-5!#>}-`!#;i-4b!#=B'!$/@/!#;P26H!#;L?!#?D/!#Z&'!$&#$!#>T&I!t8+58!t8=fK!t7ANO!#[;9:!#>:3!#>L$5|!#=u>=!#=uA6S!#=f76T!#=^$Q1!$2VV!#:XE!$W]+6i!#4^'6i!#3cB!sg$zQ6d!|W/!#O8$>!}^%!zZ-!#O:Z3O6Q5pf0O6!zU'KQ5oO1Q3sQ5n!#Te:!#TV=5wQ5xQ5yQ!#S/$5}!#4q+!#A@29!#AI2!#rK$S6j!#@]A!#^m-!w\96^!#:7Y4>Q2]O7S6k!$\GN5kO!$\9O!#9%$!$7}'2Q6dQ!$\$$3O!${g0Bf2!%W/$!#6R?!$83%M!#6$%!{q%Mf8fKO5!y;f2O6!#_6$5sO2!yB,i2b3IH!#wq$b!s+$Uf0O!#;G$UQ10Q!#xp'?Q!#xp0!#xa$?O!#f2&!s`$g01@\S6lQ1CQ1Xf?!#7v$mO1!sn1Q6mO1S6n!#yd06nO2!sz-!#_V+1XQ!#zA%Q!t%+@O2S6oO1S6pO1S6qO2S6rO3S6s!s[1g01A<S6tQ1NQ6oO2S6uO2S6v!#_hL1X!s%$!#Qo$XO2Q6rQ6vQ!#t5^5Zf@f@!#sM%@O2Q6qQ6!#`cR6p!sZ'2!s],6l!sL0A!s:$t!%4s%!s<%S6wg01AYS6xQ6oQ6o!#S|&o!#T?$y!#se+!w{%6rO1S6z!wo-!w4${!#}h'S6|!#?P$!sK0uO!#~2-S6}!w7,5K!tt/!s4$!s%$oQ5K!#v}%!%Gs$!%X2&6~Q6zQ6z!ty'zO2Q6|!#ft,!st,6wQ!y-$70O1S71O2S7!tV,!w|92p!w|E!sJ$!s%$!#ea$!#y-%Q5YQ2p!#y%+!sT$!#x|&73Q6{Q7!tD:1H!yBFH!tD<1H!tD;4!v0$I!zq'IO2S75Q6qQ71!yyU70Q!y$%!vb&!s,+!t'%!xN'BO<f0O4Q6}Q!#tV/5fg01BFS76Q1!%35$XfCO2S77O!#^`$3!#?j%7!%Ej&!zn&!s7$S78Q77!%>h$3Q14Q77!$-D%!sO$78Q1NO3O2O!s['!t/%DO2S79O!uX$!#hZ?f4O2S7:!#AJ+5O!#Xx06!#7]2S7;!#AT/7!#Xu37<!#Xu57!#Xu37=!#<C<!#Un$VO2S7>!#<W,!#<>-!sX16\!sM'4!s+$5Q7>!#VO%S7?!s[47?!#=+1!t#%!#=0K!%Yo8!#Un[Z!#Rm%6c!$Eb$7!$Mo&!saBSQ2NQ!sS+O7!tOX7@Q2[!%Xw+!tAG!%YLP!#WPA2[Q!#T7'S7A!suC!#@bJ6cQ2N!#@b0!#@dX!}Z/!|l%0O2S7B!};'f1Q7B!}X/B!}X-f1!}W,!%s5$XO!%DA22O2!%AT$!#=L,!#RY$!%n%8!#Al7L!%A?$7Cf7fLf8fCfJ!#@p%<!#A`E`i2c2z!#O;$c!#AN$!#Ar-i2d2K!#zQ$dO4Q6s!#y6'!$5+$!#?z'AO!#xS$7D!#4&$!#z=8!sU+BO2S7EO1S7FO1S7GO2S7HQ1K!%$^%7I!#8#%E!vW$f0O6!sx$Z!st,!t7%K!$lz%2!#r7%7G!tK'!sQ$!#qA$CO!#p],f0Q7Eg01BhQ7E!#>#&ZQ7IO2!t13!#73%E!x2%!tj&O2S7J!#=e=6~Q1Z!s%$!#8t$ZO2Q7I!#=E:!uz%KO1S7LO2S7M!t6+!#=E_73Q7HQ7M!#<l_!#<;'75Q7GQ7L!#<0Q7FQ7K!#C'C6wQ6xQ7E!wT$!vQ$!w7$<!#<f&B!#<f$!$z-,!wO'!#<f&7J!#Vs3!#<a-EO2S7N!#<a2N!#<a2NO2S7OQ7N!~//N!#<a/O!#<a8FO2S7P!{]%6GQ6JQ6KQ6LQ6MQ6OQ6PQ6QQ7:Q7;Q7<Q7=Q1!#TVV!#5u-!#TaD7!$`-JS7Q!vr$4f0!#dH$7R!#=S&!uR$1!#=S19S7Sf0fNfE!#Tm5!#3j;!#3d:!#3^%2!~<6E!}%0!~<&!|P&BQ77!#B$$T!w<%!#6>%Y!$o0$!$^h7!#Z:$!xT%U!#Z9+!w~%!#t^/Q1Xf!%'`%!#A40V!#ZO0!sO$HO2S7W!#A?4X!#qO57W!#A@4Y!yH<1!$&g\!#;G$!#g[$7@!$GmP!#:%,Q7B!$c>&!$r{%L!$GgG!xi/!$s;/Q1XQ7TO3Q7!%]X%!#3f$O3S7ZQ7Z!tJ1PfFO2O3g01CF!#sH$CdS7[!sY$!zg$\Q7\Q!s7$g01DCg01Db!x&&fGO2S7]O2g01EAS7^!s~$!#TX$4Q!#4n&!s5%!{_%1i2e1f!u}$e!s{%O1S7_Q7_!#3|&!sd'7_!zn$!sz'!sH$XQ7]f0O6O6i2f2H!#9`$!st%af0!vS&!s0-!{N-7O2Q5BO2S7`g01E^!s;%fC!#5%4UQ7VQ7XQ!yJ>7QQ!}U$LfC!}U0!wpO!tFV!$n3f!#b-D!s+$!#B|&50!#b71!#AH'7CfLfJO3!uuYO5!%,X+YQ7`O!%AO&79Q!$%^/6F!#fm&!zK$a!#fl,X!#3Y+Y!~N'S7b!s/'c!#3M0X!#3C4d!#3C0!sk-e!#3>&f!te'WO2S7g!tL-CQ1XfI!#@A$!#5-3JO2S7h!#514i!#515KO2S7j!tl5k!#516j!#514l!tq&5@O2S7m!tq/fK!$Ao-!$+^2L!$+^,7n!t{5o!t{2fM!sW/p!u$5q!u$7p!u$5r!#Rx%LO2S7s!#Rx+!%+T1fN!tb5t!#Rx/O!tR5u!#l90h!tJ3v!|M5!%RZOMQ2ZQ3j!#86AQ1yf!%R7-!#J:Cg!#rq$8!s6$gi2h!s6%9!s6$h!|H/!|,47aQ7cQ7dQ7fQ7gQ7iQ7kQ7lQ7mQ7oQ7qQ7rQ7sQ7tQ7uQ7v!#4k'OfF!#?BSg!t^5O4!yn079O2O2g01FAQ1SQ1[Q2_!#8X&!#cy$SQ1T!#\E$Q2_O3Q1hf!&1;$7w!wq%Q1h!sF&!sU+!sG$!sU$!xw'xQ7w!sF,3!&&X'!sF%g01F]!sk%f0!$fm/!s-%!yE%!#]d%!#9W&x!y:$V!s+$2f0!&?N$!$<w5H!#N?$y!$<w+FO!$<w-7zO3S7{!$<w+F!$<w$7|!$<w+H!sP%}O2S7~O!$<w3H!$<w/80Q7z!$<%$7|!w4&80O2S8!#M>$82Q1lQ7{Q7~!sl'!#Iq+!$<w$!u&%83O1S84!st63O2S85O!$<wK7yQ84!$<wTHO1Q83!$<wAH!ux+!$<w&!vL$O<S86O<S87Q7zQ7!#e~&7z!$<w&7|Q7}Q7|Q85Q1v!s5$|!$<w%7|O!$<w&!s=$!$<wI!t}&!tE%8O6O6fCO4Q82Q3bfI!#|\-I!wo%9!}D0!#91%hO!#zB,7j!#9#7L!#G/4!#8y5MO2S8:!$9RE8:!#6t2!t['n!t[0p!#8d4!$s~,!t`BfO!zb/;!teG;!te9fN!td-fO!#8U1P!tV?fQ!tFEfQO2S8!%Wh1!$/Y5!#cx2Z!s+$!$;S$5Q!&PM/!s%8;O1!s$:2S8=!sv&!$=/16XO1S8>O1S8!$,5$7>!#dX$!tQ-!sY%8?O2S8@!s4'>!$0e$!sM-8@Q!$=:$!s:12:O3!s4'=Q6Y!#ea$!$=]K!$\6$;!$=G-f5!$=5/5!$=e<!s+$6]!sc02!sQ/!#g,C!$&+\!#=:&S8!#cxBg01G=!s?7O5S8B!#UfN6a!#}w-!#f5B!s=9!t}DQ!tbPg01GaQ12Q3jg01HDQ1WO1O3S8C!tyO!#AJD!uq+!sr`8CQ2N!$;w%6a!$>d&:O2S8D!$?_h!$BX-!t0,UQ1!$[7$8E!$B]n8DQ8EO3Q!&Ff-!s}`5=!#l</!srD!$AM[5=!#Fa'!$AM87!$AML8CQ2Z!$4M+!$A++!$A2R!s+$[!s+$\!s+$:!$@G6!#8M+f6!#9/47e!#E<'!sH&!#Q>+2pf7!$@>%5Kf4Q2pf8!#vV$!sT$Cf7!$@e$NO2!$@_%6e!%46$hQ1Yf!$:A1!s+J!$@EB!#n=%Q!$1'%!#>s,Q!th%KfQO1Q8<fQQ1Zf5f7f<f=f>fCfHfOO>!#IY,!#ISGi2i7!&G}$!#L0$i!#Id/3i2j2H!#UL$jO!%NM$SQ2_Q1[O3Q5m!s4'S!s@$!%+S&!%+F&S!&Dv-!s;'!&`P1O3i2k1!$2G$kQ1r!sl3O2Q1[!$2|'j!s+$!&M&$ai2l1K!s1$l!s+-a!s81!%:<+4Q1NQ2|O2f?Q5JQ34!#Ic5@!#G_$F!#Ic+>O!#Ic-8GO3S8H!#Ic+>!#Ic$8I!#Ic+!$-?$8JO2S8KO!#Ic3@!#Ic0LQ8G!#Hm$8I!#Hm&!#DM%S8MQ1lQ8HQ8K!#I`:!u#&NO1S8O!sq6NO2S8PO!#I`K8FQ8O!#I`T@O1Q8N!#I`A@!uu+!#I`&!vI&QO<S8RO<Q8GQ8G!sE&8G!#I`&8IQ8J!s+$PQ1v!s/$I!#I`%8IO!#I`&!s=$!#I`I!t}&8R!$zk%;O4S8SQ8MQ3b!%cg$!#I`&!%}%$8T!$GA&PO2S8!#i`,44!#F='51!#We18!#iQ04!$'`48W!#F=/4!%I,28X!#GX%BO2S8Y!#G[+C!tD+4h!tD3Z!#GW/E!tC5[!tC05!$GV1S8\!#bX[!$#TD!%R/-!#:L\!$n}+!#<+?~Q!&Zt0O!%w9P7RQ4A!$#B0Q1B!&C3/8]O2Q14Q8]Q!&Dk$!#8<9!#7|%E!$#;$8^fEf<fC!%w70!s+$!#Z54!#[O&5P!#4[-!|V%!&A|&5J!#4T-O3S8_!#4Q'Q5J!#4R%`!#4R$f@O2S8aO2S8b!#4M$!sT%8`!#NF&!}O+cO2S8dO2Q1lQ8_Q8b!s+$d!}<$_!s]$!}<%_!%>`$uQ8`Q8a!s+$c!sK$`!s|$!sK%`!sK%!}R?!#3%+8Q!}Q%Q!}M08TQ8UQ8VQ8WQ8XQ8YQ8ZQ8[Q!zq$!$4l<!$41&6\O3S8e!#M:$2;O2S8f!sS38e!$4X%!sE$g!sE&!s/,!sW76j!sW+h!sN'h!$4z0!$5$k!{WCNQ2U!|++!|pW!$3W$!|C'Q2]!$3Zc!&e4$!#FDc\!#Er:5!#Er0!vWV!%x8-!$d7%QQ5lO!&:H$!vm_5l!vm2!#MqD!#G`+7!$5}UB!$`r4!%<@'W!%Rm,!%Wc$Q5F!$5S13O2!$?Z$!s\&f3!#3m+1B!&Pv/8i!#3|0!#3y+8iQ1<O!$+D%!'%%&!#G5E!$`0+8^!#4;&BQ!$uM$!#]?-!&Hj$GO1f6f<fCO7!#6FLO4g01Hb!v1'4!uQ$!#H4&5!%ZG-8jO2Q1KQ8j!uU3!sM-3!so-!s9'O2!#4dJQ1!%Hi^!$k}+5~!zg1!$#uGf0Q1CQ3W!x1/!wX%!&#r?!#::6!#G2&8j!#J4%!%MT%!#:L%!%PE&@O!$Lf,1C!$8V%!&#V/!#DJ&!sY'?O!$T//1C!$T_%!u%'!s0,!$V@+O3!wFO!wI6!#7DE!}}C[Q5<!wU&S8!$AX+8k!~'I!tg&!#C$%!u{$!#Eh$Cf1f!|\1!%:z/KfEO1Q5Nf7!#}AG!{z'!$mY$!%Wv'212k00001!%Wy-i2m2b!#P2$m!s+$kQ2uf0O6i2n3Hl'!s:$nQ2qg01I<Q1IO1O6Q2jg01I]!&e;+!#N35;!#L2$l!#N3+9!xG/S8mO3S8nQ13Q2a!#M~+!%AG$8oO2S8pO!#M~3;!#M~0qQ8m!}z%2a!#M3&q!#M~&rQ1lQ8nQ8p!#M~:!tr&sO1S8t!sq6sO2S8uO!#M~LlQ8t!#M~T;O1Q8s!#M~A;!uu+!#M~&!vI$O<S8vO<Q8mQ8m!#M{&m!#M{&2aQ8o!s+$uQ1vQ2a!uS$rp-0Q2aO!#M{&!s=$!#M{I!tz&8v!#M{%6O4S8wQ8rQ3bf<O1Q6R!#Ml%2xO2S8x!$$Z/!&aQ,O!#nt3=!sC/!#Ln2y!#N4/32!#Lo4z!#Lo/33!#Lo2{!#~td!&R:F5Gf!&R,4>!}O03O6Q2kg01JFf9Q!v\38xQ8yQ8zQ8{!#Nq~!#NqC6iQ7A!#Mu`Nf!#?t$!#MXB>!%yh$>f5f<!#MU/!v\72!&To&!#[G$hQ1Xf8O2!vfx!y$@6c!#C_/!#G$ZY!#>PD!'-D9!#?/EQ!#f-,!x4N!vt%0O2Q13f2Q1=O2Q1E!x3@!#EB'>!x8KQ2a!$R@&<!u%$!&qX3>O1O1!%rL-!#8u'>!#3+&!#FQ+<Q3=!#CV%LQ2~!#3h'Xf!&xP&!#bb&]Q12!#a9$`O3S8!%Gx$!%rV$A!s+$!&p,33@!uX$<!#Uf%!tv3=!tv$!#Gx+<!#;00}!#E=-!sF%3S8~!uD,=!uD5;!#FA+3CO2Q1KQ3!%P-$90!su3!#Ey&S91Q5D!uo,!tW&!sy'=Q!sa'91Q31O2Q8|f1!#Cm'!sC$!wV&^!|=$z!vT51!vT&!v?$!%tY1^O2Q5I!'Hi&!%mP%!'Hw&9!#@{$ZQ1YO2S93!#h:$1[!%mz%92Q93Q!#;w%!'0v/!%|_$!'0q1fJ!#={%94!'0o$!tx0QQ1RfM!'Kc$S95!#i%-7!#i%=!#L97!{Q'!s+%!'/m-Q1_!t$/2!#j'?o2I!&w+$of1Q9!#>Y'>Q!u7795!#jF'!tcJ!#B\,7yQ8}O3S96Q13Q8~Q7}O2S97!zt/80Q!zS'8~Q!$3H%98Q1lQ96Q97!sM'4!sM0!$2yS87Q8}Q8}!#?}&}!}>&2!s=%O3eS99!#g4%~Q7}!t4%Q1v!s/$~!#\Q&~O!#g4'~Q8~O3eO3S9:Q!$1D%:O4Q98!$1D&!$150f1f<O1Q7b!#8P:B!#8P_!#uk$!%>l'!#YF`!#?F$P!s~'S!#zb5Y!#7mUY!#7m$!#B`%Q1Y!$Vf$f3!#7t>!{K1!zJ'Q1Zf7f;!#7~/!$~f4!$Vn'012!'8n$!#qa$!~>/!{\;_!{WK!#sX,_O2!t:3!#L];fD!#R`%!#L[%!sY$@f?f0f;O7i2p2H!#sd$p!&-z&91Q3!{_$!s1$!#6&$?!#V#1!#5x/@!#5x%f0!sW,B!sW/!}b-66!}b&;!|r&6:O2S9!#7\-Q6<!};/!%S}%9=!}b$;Q9<!sM'@!sM0!%SVS6C!}b&!}H-6:!sr%Q9:Q!%Q:%8O4Q9=!$EP+p-0!#G}D!{tWQQ!&fh-!{i,!#ac82O6!|#B!{y$91f1!yd-!{Q3!x-$F!x-'4O!$G@-!$kj'q2_H!sx$q!z-&!&+}01!&+}?!zK0!sF$!&-'$A!s+$!&-1&:f0f8f7f6f1O:!tF$!&-W%!{B@!{>/!uM/2g!uF$e!'HF%27f7O1!'`H&1L3Q1Rf7!s6%!&/{&!tb5!s+$!u$%!%%h$!||%2!%1;'2o").
Qed.

  Lemma left_check_spec :
    it_left_check count = if 2 ^ 15 <? kraft 15 then None else Some (2 ^ 15 - kraft 15).
  Proof. rewrite it_left_check_rec. apply (left_rec_spec 16 1 1); lia. Qed.




  Lemma sum_cntk : forall k, 0 <= k <= codes -> sumZ (cntk k) 0 16 = k.
  Proof.
    intros k Hk. remember (Z.to_nat k) as n eqn:Hn.
    assert (Hk' : k = Z.of_nat n) by lia. rewrite Hk'. assert (Hn' : Z.of_nat n <= codes) by lia. clear k Hk Hn Hk'.
    induction n as [|n IH].
    - rewrite (sumZ_ext (cntk (Z.of_nat 0)) (fun _ => 0)); [apply sumZ_zero|]. intros j _. apply cntk_0.
    - replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
      rewrite (sumZ_ext (cntk (Z.of_nat n + 1)) (fun l => cntk (Z.of_nat n) l + (if L (Z.of_nat n) =? l then 1 else 0)))
        by (intros j _; apply cntk_step; lia).
      rewrite sumZ_add. rewrite IH by lia.
      pose proof (Hlens (Z.of_nat n) ltac:(lia)) as HL. fold (L (Z.of_nat n)) in HL.
      enough (E : sumZ (fun l : Z => if L (Z.of_nat n) =? l then 1 else 0) 0 16 = 1) by lia.
      rewrite (sumZ_one _ 0 (L (Z.of_nat n)) 16); [| lia | intros i Hi Hne; destruct (Z.eqb_spec (L (Z.of_nat n)) i); lia].
      rewrite (Z.eqb_refl (L (Z.of_nat n))). reflexivity.
  Qed.

  Definition N : Z := sumZ cnt 1 16.

  Lemma N_eq : N = codes - cnt 0.
  Proof.
    unfold N. pose proof (sum_cntk codes ltac:(lia)) as S. unfold cnt.
    rewrite (sumZ_split (cntk codes) 0 1 16) in S by lia.
    replace (sumZ (cntk codes) 0 1) with (0 + cntk codes (0 + Z.of_nat 0)) in S by reflexivity.
    replace (0 + Z.of_nat 0) with 0 in S by lia. lia.
  Qed.
  Lemma N_range : 0 <= N <= codes.
  Proof. rewrite N_eq. pose proof (cnt_range 0). unfold N. pose proof (sumZ_nonneg cnt 1 16 ltac:(intros; pose proof (cnt_range j); lia)). lia. Qed.


  Definition coff (l : Z) : Z := sumZ cnt 1 l.

  Lemma coff_1 : coff 1 = 0.
  Proof. unfold coff. apply sumZ_nil. lia. Qed.
  Lemma coff_step : forall l, 1 <= l -> coff (l + 1) = coff l + cnt l.
  Proof. intros l Hl. unfold coff. apply sumZ_snoc. lia. Qed.
  Lemma coff_range : forall l, 1 <= l <= 16 -> 0 <= coff l <= N.
  Proof.
    intros l Hl. unfold coff, N. split.
    - apply sumZ_nonneg. intros j _. pose proof (cnt_range j). lia.
    - rewrite (sumZ_split cnt 1 l 16) by lia. pose proof (sumZ_nonneg cnt l 16 ltac:(intros; pose proof (cnt_range j); lia)). lia.
  Qed.
  Lemma coff_mono : forall l l', 1 <= l <= l' -> coff l <= coff l'.
  Proof.
    intros l l' H. unfold coff. rewrite (sumZ_split cnt 1 l l') by lia.
    pose proof (sumZ_nonneg cnt l l' ltac:(intros; pose proof (cnt_range j); lia)). lia.
  Qed.
  Lemma coff_16 : coff 16 = N.
  Proof. unfold coff, N. reflexivity. Qed.

  Definition offs : arr := itm_offs count.

  Lemma offs_spec : arr_len offs = 16 /\ forall l, 1 <= l <= 15 -> arr_get offs l = coff l.
  Proof.
    unfold offs. rewrite itm_offs_eq. unfold MAXBITS.
    assert (G : forall n, (1 <= n <= 15)%nat ->
      arr_len (itm_offs_k count (Z.of_nat n)) = 16 /\
      forall l, 1 <= l <= Z.of_nat n -> arr_get (itm_offs_k count (Z.of_nat n)) l = coff l).
    { induction n as [|n IH]; intros Hn; [lia|].
      destruct (Nat.eq_dec n 0) as [->|Hn0].
      - change (Z.of_nat 1) with 1. rewrite itm_offs_k_1. split.
        + rewrite arr_len_set. apply arr_len_make.
        + intros l Hl. assert (l = 1) by lia. subst l. rewrite arr_get_set. cbn. rewrite coff_1. reflexivity.
      - destruct (IH ltac:(lia)) as [IHlen IHv].
        replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. rewrite itm_offs_k_step by lia. cbv zeta. split.
        + rewrite arr_len_set. exact IHlen.
        + intros l Hl. rewrite arr_get_set. unfold arr_inb. rewrite IHlen.
          destruct (Z.eqb_spec (Z.of_nat n + 1) l) as [<-|Hne].
          * replace ((0 <=? Z.of_nat n + 1) && (Z.of_nat n + 1 <? 16)) with true
              by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia). cbn [andb].
            rewrite IHv by lia. rewrite count_spec by lia. rewrite coff_step by lia.
            pose proof (coff_range (Z.of_nat n + 1) ltac:(lia)) as R. rewrite coff_step in R by lia.
            pose proof N_range. pose proof (coff_range (Z.of_nat n) ltac:(lia)). apply wrap16_id. lia.
          * cbn [andb]. apply IHv. lia. }
    destruct (G 15%nat ltac:(lia)) as [A B]. split; [exact A|]. intros l Hl. apply B. lia.
  Qed.


  Definition zseq (lo : Z) (n : nat) : list Z := map (fun i => lo + Z.of_nat i) (seq 0 n).

  Lemma zseq_S : forall lo n, zseq lo (S n) = zseq lo n ++ [lo + Z.of_nat n].
  Proof. intros lo n. unfold zseq. rewrite seq_S, map_app. reflexivity. Qed.
  Lemma in_zseq : forall lo n x, In x (zseq lo n) <-> lo <= x < lo + Z.of_nat n.
  Proof.
    intros lo n x. unfold zseq. rewrite in_map_iff. split.
    - intros (i & <- & Hi). apply in_seq in Hi. lia.
    - intros H. exists (Z.to_nat (x - lo)). split; [lia|]. apply in_seq. lia.
  Qed.

  Definition blkk (k : Z) (l : Z) : list Z := filter (fun s => L s =? l) (zseq 0 (Z.to_nat k)).
  Definition blk (l : Z) : list Z := blkk codes l.

  Lemma blkk_step : forall k l, 0 <= k ->
    blkk (k + 1) l = blkk k l ++ (if L k =? l then [k] else []).
  Proof.
    intros k l Hk. unfold blkk. replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    rewrite zseq_S, filter_app. cbn [filter]. replace (0 + Z.of_nat (Z.to_nat k)) with k by lia.
    destruct (L k =? l); reflexivity.
  Qed.
  Lemma blkk_0 : forall l, blkk 0 l = [].
  Proof. intro l. reflexivity. Qed.
  Lemma blkk_length : forall k l, 0 <= k -> zlength (blkk k l) = cntk k l.
  Proof.
    intros k l Hk. remember (Z.to_nat k) as n eqn:Hn. replace k with (Z.of_nat n) by lia. clear k Hk Hn.
    induction n as [|n IH].
    - rewrite blkk_0, cntk_0. reflexivity.
    - replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. rewrite blkk_step, cntk_step by lia.
      rewrite zlength_app, IH. destruct (L _ =? l); rewrite ?zlength_cons, ?zlength_nil; lia.
  Qed.
  Lemma blk_length : forall l, zlength (blk l) = cnt l.
  Proof. intro l. unfold blk, cnt. apply blkk_length. lia. Qed.
  Lemma in_blkk : forall k l x, 0 <= k -> In x (blkk k l) <-> 0 <= x < k /\ L x = l.
  Proof.
    intros k l x Hk. unfold blkk. rewrite filter_In, in_zseq. rewrite Z.eqb_eq. lia.
  Qed.

  Fixpoint Wmid (m : Z) (n : nat) : list Z :=
    match n with
    | O => []
    | S k => Wmid m k ++ blk (m + Z.of_nat n)
    end.
  Definition W : list Z := Wmid 0 15.

  Lemma Wmid_length : forall m n, 0 <= m -> zlength (Wmid m n) = sumZ cnt (m + 1) (m + Z.of_nat n + 1).
  Proof.
    intros m n Hm. induction n as [|n IH].
    - cbn [Wmid]. rewrite sumZ_nil by lia. reflexivity.
    - cbn [Wmid]. rewrite zlength_app, IH, blk_length.
      replace (m + Z.of_nat (S n) + 1) with (m + Z.of_nat n + 1 + 1) by lia. rewrite (sumZ_snoc cnt (m + 1) (m + Z.of_nat n + 1)) by lia.
      f_equal. f_equal. lia.
  Qed.
  Lemma W_length : zlength W = N.
  Proof. unfold W, N. rewrite Wmid_length by lia. apply sumZ_ext. intros; reflexivity. Qed.

  Lemma Wmid_app : forall m a b, Wmid m (a + b) = Wmid m a ++ Wmid (m + Z.of_nat a) b.
  Proof.
    intros m a b. induction b as [|b IH].
    - cbn [Wmid]. rewrite Nat.add_0_r, app_nil_r. reflexivity.
    - rewrite Nat.add_succ_r. cbn [Wmid]. rewrite IH. rewrite <- app_assoc. f_equal. f_equal. f_equal. lia.
  Qed.

  Lemma W_block : forall l, 1 <= l <= 15 ->
    exists P S, W = P ++ blk l ++ S /\ zlength P = coff l.
  Proof.
    intros l Hl. unfold W.
    replace 15%nat with (Z.to_nat (l - 1) + (1 + Z.to_nat (15 - l)))%nat by lia.
    rewrite Wmid_app. rewrite (Wmid_app (0 + Z.of_nat (Z.to_nat (l - 1))) 1).
    exists (Wmid 0 (Z.to_nat (l - 1))), (Wmid (0 + Z.of_nat (Z.to_nat (l - 1)) + Z.of_nat 1) (Z.to_nat (15 - l))).
    split.
    - cbn [Wmid]. cbn [app]. replace (0 + Z.of_nat (Z.to_nat (l - 1)) + Z.of_nat 1) with l by lia.
      reflexivity.
    - rewrite Wmid_length by lia. unfold coff. f_equal; lia.
  Qed.

  Lemma znth_app_r : forall (P Q : list Z) i, zlength P <= i -> znth 0 (P ++ Q) i = znth 0 Q (i - zlength P).
  Proof.
    intros P Q i Hi. unfold znth, zlength in *. pose proof (Zle_0_nat (length P)).
    destruct (Z.ltb_spec i 0); [lia|]. destruct (Z.ltb_spec (i - Z.of_nat (length P)) 0); [lia|].
    rewrite app_nth2 by lia. f_equal. lia.
  Qed.
  Lemma znth_app_l : forall (P Q : list Z) i, 0 <= i < zlength P -> znth 0 (P ++ Q) i = znth 0 P i.
  Proof.
    intros P Q i Hi. unfold znth, zlength in *. destruct (Z.ltb_spec i 0); [lia|]. rewrite app_nth1 by lia. reflexivity.
  Qed.

  Lemma W_nth_block : forall l r, 1 <= l <= 15 -> 0 <= r < cnt l -> znth 0 W (coff l + r) = znth 0 (blk l) r.
  Proof.
    intros l r Hl Hr. destruct (W_block l Hl) as (P & S & E & HP). rewrite E.
    rewrite znth_app_r by lia. rewrite HP. replace (coff l + r - coff l) with r by lia.
    apply znth_app_l. rewrite blk_length. lia.
  Qed.

  Lemma W_block_spec : forall l i, 1 <= l <= 15 -> coff l <= i < coff l + cnt l ->
    0 <= znth 0 W i < codes /\ L (znth 0 W i) = l.
  Proof.
    intros l i Hl Hi. replace i with (coff l + (i - coff l)) by lia. rewrite W_nth_block by lia.
    replace (coff l + (i - coff l) - coff l) with (i - coff l) by lia.
    assert (In (znth 0 (blk l) (i - coff l)) (blk l)) as HIn.
    { unfold znth. destruct (Z.ltb_spec (i - coff l) 0); [lia|]. apply nth_In. pose proof (blk_length l). unfold zlength in *. lia. }
    unfold blk in *. apply in_blkk in HIn; [exact HIn|lia].
  Qed.

  Lemma W_index_block : forall i, 0 <= i < N -> exists l, 1 <= l <= 15 /\ coff l <= i < coff l + cnt l.
  Proof.
    intros i Hi.
    assert (G : forall n, (n <= 15)%nat -> i < coff (Z.of_nat n + 1) -> exists l, 1 <= l <= Z.of_nat n /\ coff l <= i < coff l + cnt l).
    { induction n as [|n IH]; intros Hn Hlt.
      - change (Z.of_nat 0 + 1) with 1 in Hlt. rewrite coff_1 in Hlt. lia.
      - replace (Z.of_nat (S n) + 1) with (Z.of_nat n + 1 + 1) in Hlt by lia. rewrite coff_step in Hlt by lia.
        destruct (Z_lt_le_dec i (coff (Z.of_nat n + 1))).
        + destruct (IH ltac:(lia) ltac:(lia)) as (l0 & A & B). exists l0. split; [lia|exact B].
        + exists (Z.of_nat n + 1). split; [lia|]. lia. }
    destruct (G 15%nat ltac:(lia)) as (l0 & A & B).
    - change (Z.of_nat 15 + 1) with 16. rewrite coff_16. lia.
    - exists l0. split; [lia|exact B].
  Qed.

  Lemma W_spec : forall i, 0 <= i < N -> 0 <= znth 0 W i < codes /\ 1 <= L (znth 0 W i) <= 15.
  Proof.
    intros i Hi. destruct (W_index_block i Hi) as (l & Hl & Hb).
    destruct (W_block_spec l i Hl Hb) as [A B]. rewrite B. lia.
  Qed.

  Lemma W_sorted : forall i j, 0 <= i <= j -> j < N -> L (znth 0 W i) <= L (znth 0 W j).
  Proof.
    intros i j Hij Hj.
    destruct (W_index_block i ltac:(lia)) as (l & Hl & Hb). destruct (W_block_spec l i Hl Hb) as [_ ->].
    destruct (W_index_block j ltac:(lia)) as (l' & Hl' & Hb'). destruct (W_block_spec l' j Hl' Hb') as [_ ->].
    destruct (Z_lt_le_dec l' l); [|lia].
    pose proof (coff_mono (l' + 1) l ltac:(lia)). rewrite coff_step in * by lia. lia.
  Qed.

  Lemma sort_k_spec : forall work k, N <= arr_len work -> 0 <= k <= codes ->
    let ow := itm_sort_k lens lens_ofs k offs work in
    arr_len (fst ow) = 16
    /\ (forall l, 1 <= l <= 15 -> arr_get (fst ow) l = coff l + cntk k l)
    /\ arr_len (snd ow) = arr_len work
    /\ (forall l r, 1 <= l <= 15 -> 0 <= r < cntk k l -> arr_get (snd ow) (coff l + r) = znth 0 (blkk k l) r)
    /\ (forall i, N <= i -> arr_get (snd ow) i = arr_get work i).
  Proof.
    intros work k Hw Hk. remember (Z.to_nat k) as n eqn:Hn.
    assert (Hk' : k = Z.of_nat n) by lia. rewrite Hk'. assert (Hn' : Z.of_nat n <= codes) by lia. clear k Hk Hn Hk'.
    destruct offs_spec as [OL OV].
    induction n as [|n IH].
    - rewrite itm_sort_k_0 by lia. cbn [fst snd]. split; [exact OL|]. split; [|split; [reflexivity|split]].
      + intros l Hl. rewrite OV, cntk_0 by lia. lia.
      + intros l r Hl Hr. rewrite cntk_0 in Hr. lia.
      + intros; reflexivity.
    - destruct (IH ltac:(lia)) as (A & B & C & D & E).
      replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. rewrite itm_sort_k_step by lia.
      set (ow := itm_sort_k lens lens_ofs (Z.of_nat n) offs work) in *.
      destruct ow as [o w]. cbn [fst snd] in A, B, C, D, E. unfold sort_body.
      pose proof (Hlens (Z.of_nat n) ltac:(lia)) as HL. fold (L (Z.of_nat n)) in HL |- *.
      change (arr_get lens (lens_ofs + Z.of_nat n)) with (L (Z.of_nat n)).
      destruct (Z.eqb_spec (L (Z.of_nat n)) 0) as [HL0|HL0]; cbn [negb].
      +
        cbn [fst snd]. split; [exact A|]. split; [|split; [exact C|split]].
        * intros l Hl. rewrite B, cntk_step by lia. rewrite HL0. replace (0 =? l) with false by (symmetry; apply Z.eqb_neq; lia). lia.
        * intros l r Hl Hr. rewrite cntk_step, HL0 in Hr by lia. replace (0 =? l) with false in Hr by (symmetry; apply Z.eqb_neq; lia).
          rewrite blkk_step, HL0 by lia. replace (0 =? l) with false by (symmetry; apply Z.eqb_neq; lia). rewrite app_nil_r.
          apply D; lia.
        * exact E.
      + cbv zeta. cbn [fst snd].
        remember (L (Z.of_nat n)) as l0 eqn:El0.
        assert (Hcnt : 0 <= cntk (Z.of_nat n) l0 < cnt l0).
        { pose proof (cntk_range (Z.of_nat n) l0 ltac:(lia)). split; [lia|].
          unfold cnt. replace codes with ((Z.of_nat n + 1) + (codes - (Z.of_nat n + 1))) by lia.
          assert (M : forall d a, 0 <= a -> cntk a l0 <= cntk (a + Z.of_nat d) l0).
          { induction d as [|d IHd]; intros a Ha; [rewrite Z.add_0_r; lia|].
            replace (a + Z.of_nat (S d)) with (a + Z.of_nat d + 1) by lia. rewrite cntk_step by lia.
            specialize (IHd a Ha). destruct (_ =? _); lia. }
          pose proof (M (Z.to_nat (codes - (Z.of_nat n + 1))) (Z.of_nat n + 1) ltac:(lia)) as M1.
          rewrite Z2Nat.id in M1 by lia. rewrite cntk_step, <- El0, Z.eqb_refl in M1 by lia. lia. }
        pose proof (coff_range l0 ltac:(lia)) as CR.
        pose proof (coff_range (l0 + 1) ltac:(lia)) as CR1. rewrite coff_step in CR1 by lia.
        assert (CM : forall l, 1 <= l <= 15 -> cntk (Z.of_nat n) l <= cnt l).
        { intros l Hl. unfold cnt. replace codes with (Z.of_nat n + Z.of_nat (Z.to_nat (codes - Z.of_nat n))) by lia.
          assert (M : forall d a, 0 <= a -> cntk a l <= cntk (a + Z.of_nat d) l).
          { induction d as [|d IHd]; intros a Ha; [rewrite Z.add_0_r; lia|].
            replace (a + Z.of_nat (S d)) with (a + Z.of_nat d + 1) by lia. rewrite cntk_step by lia.
            specialize (IHd a Ha). destruct (_ =? _); lia. }
          apply M. lia. }
        split; [rewrite arr_len_set; exact A|]. split; [|split; [rewrite arr_len_set; exact C|split]].
        * intros l Hl. rewrite arr_get_set. unfold arr_inb. rewrite A.
          rewrite B, cntk_step, <- El0 by lia.
          destruct (Z.eqb_spec l0 l) as [<-|Hne].
          -- replace ((0 <=? l0) && (l0 <? 16)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
             cbn [andb]. pose proof N_range. rewrite wrap16_id by lia. lia.
          -- cbn [andb]. rewrite ?B by lia. lia.
        * intros l r Hl Hr. rewrite arr_get_set. unfold arr_inb. rewrite C. rewrite B by lia.
          rewrite blkk_step, <- El0 by lia. rewrite cntk_step, <- El0 in Hr by lia.
          destruct (Z.eqb_spec l0 l) as [El|Hne].
          -- subst l.
             destruct (Z.eqb_spec (coff l0 + cntk (Z.of_nat n) l0) (coff l0 + r)) as [Heq|Hne'].
             ++ assert (r = cntk (Z.of_nat n) l0) by lia. subst r.
                replace ((0 <=? coff l0 + cntk (Z.of_nat n) l0) && (coff l0 + cntk (Z.of_nat n) l0 <? arr_len work)) with true
                  by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia). cbn [andb].
                rewrite znth_app_r by (rewrite blkk_length; lia). rewrite blkk_length by lia.
                rewrite Z.sub_diag.
                change (znth 0 [Z.of_nat n] 0) with (Z.of_nat n). rewrite wrap16_id by lia. reflexivity.
             ++ cbn [andb]. rewrite znth_app_l by (rewrite blkk_length; lia). apply D; lia.
          -- rewrite app_nil_r.
             destruct (Z.eqb_spec (coff l0 + cntk (Z.of_nat n) l0) (coff l + r)) as [Heq|Hne'].
             ++ exfalso.
                pose proof (CM l Hl).
                destruct (Z_lt_le_dec l0 l).
                ** pose proof (coff_mono (l0 + 1) l ltac:(lia)) as M. rewrite coff_step in M by lia. lia.
                ** pose proof (coff_mono (l + 1) l0 ltac:(lia)) as M. rewrite coff_step in M by lia. lia.
             ++ cbn [andb]. apply D; lia.
        * intros i Hi. rewrite arr_get_set. unfold arr_inb. rewrite B by lia.
          destruct (Z.eqb_spec (coff l0 + cntk (Z.of_nat n) l0) i) as [Heq|Hne']; [exfalso; lia|].
          cbn [andb]. apply E. exact Hi.
  Qed.

  Lemma sort_spec : forall work, N <= arr_len work ->
    let work' := snd (it_sort lens lens_ofs codes (offs, work)) in
    arr_len work' = arr_len work
    /\ (forall i, 0 <= i < N -> arr_get work' i = znth 0 W i)
    /\ (forall i, N <= i -> arr_get work' i = arr_get work i).
  Proof.
    intros work Hw. rewrite it_sort_eq. change (forZ 0 codes (sort_body lens lens_ofs) (offs, work)) with (itm_sort_k lens lens_ofs codes offs work).
    destruct (sort_k_spec work codes Hw ltac:(lia)) as (A & B & C & D & E). cbv zeta.
    split; [exact C|]. split; [|exact E].
    intros i Hi. destruct (W_index_block i Hi) as (l & Hl & Hb).
    replace i with (coff l + (i - coff l)) by lia. rewrite W_nth_block by lia.
    unfold blk. apply D; [lia|]. unfold cnt in Hb. lia.
  Qed.

End Lens.
