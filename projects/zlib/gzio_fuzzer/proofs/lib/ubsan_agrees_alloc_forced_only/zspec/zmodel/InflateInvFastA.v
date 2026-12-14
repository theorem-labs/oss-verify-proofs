(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvFastA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InflateGarbBase InflateGarbFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import InflateInv InflateInvRun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InflateInvFastA () := KReplay.lz_vm "##i}I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only5zspec6zmodel;InflateFast3ffs00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01C!u1~Fast5f_len!tn>t!sB<3pow!u3@2!sD=8positive!sKI3!tS<6to_na!ts>div!t0G1!x+29Datatypes3nat!x0>6moduloI!v#?!sd==mod_pos_boundK!yX72eq!tl4!s@,0C4!t%&9micromega;ZifyClasses7rew_iff!u6=of!v_Amax!t2B5mkrelC!tq77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3Dapp!sK68ZifyInst@!u@%_!y$%_eq!tC>9is_nonneg!uo<8max_spec!wB9or!wB89SatDivModCZ_mod!t4&!t;'!sWBdiv!sW2!tl;>pow!yO$!sN%!tr84True!z;>:pow!t6C7div_mod!xL83no!yO>add!yl>ul!{{Aneg!{{%!sM+5!x]%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!~C;4list01I!wf5:ZM!zM,!tv$Proof!#8=3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!zf7!su%5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA1!sF<6option02!uQF5!t[I3!uME2!wn<8B!t<&C!z_@CZ!sT$Checker_sou!xK?bool00K!sFA1!t@A=!t@0C!{;<4fin!#3J88eq_ind_r!|>@!yzG7!wOI!#<:85Fals!#6'5!#9&$Z2Nat2id!#5}@pos!#C5~Fast8fset_len!t7w?!t7&InvFastA3cpn!wz23Nat3mul!yL<3nat!#CZ-!sE7!#FS~!vD$9copy_tai!#?{86!z1%!uQ7add!#?nA;!#B/%_rev!sQB6mkapp2!#:9+!yJ$8PeanoNa!t?,!#ARA!sI/!si7!#<95!si3!#<\><eq_decidab!#KS-!#:s7!#5f6!#;g:2!}ED5Psatz06!sOK5!sOK7!sOK!trL4!#7d=3Pol!#9B-!#Iw53!vVN1!#5_?3!#5_E6!sJF!#:,E!sIF5!#S`~!#S`%x00!#9/;transC5!w@+!w8&6IntDef!#P++!sf77f_equal!#6H~!#6H&7cpn!}~$!t:~!t:';cpn_!#8t&;!t>~!t>&5Loops<!#6q'_eq!u]~!u]+=f_le!u_,!zF~Fast;!uU$while3!vs~!vs2>!tD-_eq!}FE7!#44=N02!u0~!u026cps_ok!#Ww73and!#>Bx!tZ'GarbFast<!v^-G!t?~!t?+:!{l+G!w2~!w22?!u\/_ok!tH~!tH29!xT%_le!#Gz2Peano2l!#Gw;Nat2Z6inj_le!t~~!t~2=!we,!vF~!vF5>!vF&!#7<~!#7<9!tG&hift".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Fixpoint cpn (x : ffx) (n : nat) (f : ffs) : ffs :=
  match n with O => f | S n' => cpn x n' (cp1 x f) end.

Definition from_add (fr : fromptr) (n : Z) : fromptr :=
  match fr with FWin j => FWin (j + n) | FOut j => FOut (j + n) end.

Lemma from_add_0 : forall fr, from_add fr 0 = fr.
Proof. intros [j|j]; cbn; rewrite Z.add_0_r; reflexivity. Qed.
Lemma from_succ_add : forall fr n, from_add (from_succ fr) n = from_add fr (n + 1).
Proof. intros [j|j] n; cbn; f_equal; lia. Qed.

Lemma cpn_add : forall x m n f, cpn x (m + n) f = cpn x n (cpn x m f).
Proof. induction m as [|m IH]; intros n f; cbn; [reflexivity | apply IH]. Qed.


Lemma cpn_fields : forall x n f,
  f_in (cpn x n f) = f_in f /\ f_hold (cpn x n f) = f_hold f /\ f_bits (cpn x n f) = f_bits f
  /\ f_len (cpn x n f) = f_len f /\ f_dist (cpn x n f) = f_dist f /\ f_op (cpn x n f) = f_op f
  /\ f_out (cpn x n f) = f_out f + Z.of_nat n /\ f_from (cpn x n f) = from_add (f_from f) (Z.of_nat n)
  /\ arr_len (f_ob (cpn x n f)) = arr_len (f_ob f).
Proof.
  intros x. induction n as [|n IH]; intros f.
  - cbn [cpn]. rewrite from_add_0. repeat split; try reflexivity. lia.
  - cbn [cpn]. destruct (IH (cp1 x f)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
    rewrite A1, A2, A3, A4, A5, A6, A7, A8, A9. destruct f as [i o h b l d op fr ob]. unfold cp1. cbn.
    rewrite from_succ_add, arr_len_set. repeat split; try reflexivity; try lia. f_equal. lia.
Qed.

Lemma cp1_set_op : forall x f v, cp1 x (fset_op f v) = fset_op (cp1 x f) v.
Proof. intros x [] v; reflexivity. Qed.
Lemma cp1_set_len : forall x f v, cp1 x (fset_len f v) = fset_len (cp1 x f) v.
Proof. intros x [] v; reflexivity. Qed.
Lemma cpn_set_op : forall x n f v, cpn x n (fset_op f v) = fset_op (cpn x n f) v.
Proof. induction n as [|n IH]; intros f v; cbn; [reflexivity|]. rewrite cp1_set_op. apply IH. Qed.
Lemma cpn_set_len : forall x n f v, cpn x n (fset_len f v) = fset_len (cpn x n f) v.
Proof. induction n as [|n IH]; intros f v; cbn; [reflexivity|]. rewrite cp1_set_len. apply IH. Qed.
Lemma fset_op_op : forall f a b, fset_op (fset_op f a) b = fset_op f b.
Proof. intros [] a b; reflexivity. Qed.
Lemma fset_len_len : forall f a b, fset_len (fset_len f a) b = fset_len f b.
Proof. intros [] a b; reflexivity. Qed.
Lemma fset_len_same : forall f, fset_len f (f_len f) = f.
Proof. intros []; reflexivity. Qed.
Lemma f_op_set_op : forall f v, f_op (fset_op f v) = v.  Proof. intros [] v; reflexivity. Qed.
Lemma f_len_set_len : forall f v, f_len (fset_len f v) = v.  Proof. intros [] v; reflexivity. Qed.
Lemma f_len_set_op : forall f v, f_len (fset_op f v) = f_len f.  Proof. intros [] v; reflexivity. Qed.
Lemma f_len_cp1 : forall x f, f_len (cp1 x f) = f_len f.  Proof. intros x []; reflexivity. Qed.


Section Loops.
  Variable x : ffx.

  Lemma copy_op_eqN : forall n f, f_op f = Z.of_nat (S n) -> f_op f < 2 ^ 32 ->
    loopZ (f_op f) (copy_op_step x) f = fset_op (cpn x (S n) f) 0.
  Proof.
    induction n as [|n IH]; intros f Hop Hlt.
    - rewrite loopZ_step by lia. unfold copy_op_step at 1. rewrite f_op_set_op.
      assert (Eop : f_op (cp1 x f) = f_op f) by (destruct f; reflexivity). rewrite Eop, Hop.
      change (wrap32 (Z.of_nat 1 - 1)) with 0. cbn. reflexivity.
    - rewrite loopZ_step by lia. unfold copy_op_step at 1. rewrite f_op_set_op.
      assert (Eop : f_op (cp1 x f) = f_op f) by (destruct f; reflexivity).
      rewrite Eop, Hop. rewrite (wrap32_id (Z.of_nat (S (S n)) - 1)) by lia.
      replace (Z.of_nat (S (S n)) - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      replace (Z.of_nat (S (S n)) - 1) with (Z.of_nat (S n)) by lia.
      specialize (IH (fset_op (cp1 x f) (Z.of_nat (S n)))). rewrite f_op_set_op in IH.
      rewrite (IH eq_refl ltac:(lia)). rewrite cpn_set_op, fset_op_op. reflexivity.
  Qed.

  Lemma copy_op_eq : forall f, 1 <= f_op f < 2 ^ 32 -> copy_op x f = fset_op (cpn x (Z.to_nat (f_op f)) f) 0.
  Proof.
    intros f H. change (copy_op x f) with (loopZ (f_op f) (copy_op_step x) f).
    destruct (Z.to_nat (f_op f)) as [|n] eqn:E; [lia|].
    apply copy_op_eqN; lia.
  Qed.

  Lemma copy_while3_eqN : forall q f fuel r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat q + r -> f_len f < 2 ^ 32 -> Z.of_nat q <= fuel ->
    loopZ fuel (copy_while3_step x) f = fset_len (cpn x (3 * q) f) r.
  Proof.
    induction q as [|q IH]; intros f fuel r Hr Hl Hlt Hf.
    - cbn [cpn Nat.mul]. destruct (Z_le_gt_dec fuel 0).
      + rewrite loopZ_le0 by lia. rewrite <- (fset_len_same f) at 1. f_equal. lia.
      + rewrite loopZ_step by lia. unfold copy_while3_step at 1. replace (2 <? f_len f) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite <- (fset_len_same f) at 1. f_equal. lia.
    - rewrite loopZ_step by lia. unfold copy_while3_step at 1. replace (2 <? f_len f) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite !f_len_cp1. rewrite (wrap32_id (f_len f - 3)) by lia.
      specialize (IH (fset_len (cp1 x (cp1 x (cp1 x f))) (f_len f - 3)) (fuel - 1) r Hr).
      rewrite f_len_set_len in IH. rewrite (IH ltac:(lia) ltac:(lia) ltac:(lia)).
      rewrite cpn_set_len, fset_len_len. replace (3 * S q)%nat with (3 + 3 * q)%nat by lia. rewrite (cpn_add x 3). reflexivity.
  Qed.

  Lemma copy_while3_eq : forall f q r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat q + r -> f_len f < 2 ^ 32 ->
    copy_while3 x f = fset_len (cpn x (3 * q) f) r.
  Proof. intros f q r Hr Hl Hlt. change (copy_while3 x f) with (loopZ (f_len f) (copy_while3_step x) f). apply copy_while3_eqN; lia. Qed.

  Lemma copy_do3_eqN : forall q f fuel r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat (S q) + r -> f_len f < 2 ^ 32 -> Z.of_nat (S q) <= fuel ->
    loopZ fuel (copy_do3_step x) f = fset_len (cpn x (3 * S q) f) r.
  Proof.
    induction q as [|q IH]; intros f fuel r Hr Hl Hlt Hf.
    - rewrite loopZ_step by lia. unfold copy_do3_step at 1. rewrite !f_len_cp1, f_len_set_len. rewrite (wrap32_id (f_len f - 3)) by lia.
      replace (2 <? f_len f - 3) with false by (symmetry; apply Z.ltb_ge; lia).
      change (cp1 x (cp1 x (cp1 x f))) with (cpn x 3 f). cbn [Nat.mul Nat.add]. f_equal. lia.
    - rewrite loopZ_step by lia. unfold copy_do3_step at 1. rewrite !f_len_cp1, f_len_set_len. rewrite (wrap32_id (f_len f - 3)) by lia.
      replace (2 <? f_len f - 3) with true by (symmetry; apply Z.ltb_lt; lia).
      specialize (IH (fset_len (cp1 x (cp1 x (cp1 x f))) (f_len f - 3)) (fuel - 1) r Hr).
      rewrite f_len_set_len in IH. rewrite (IH ltac:(lia) ltac:(lia) ltac:(lia)).
      rewrite cpn_set_len, fset_len_len. replace (3 * S (S q))%nat with (3 + 3 * S q)%nat by lia. rewrite (cpn_add x 3). reflexivity.
  Qed.

  Lemma copy_do3_eq : forall f q r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat (S q) + r -> f_len f < 2 ^ 32 ->
    copy_do3 x f = fset_len (cpn x (3 * S q) f) r.
  Proof. intros f q r Hr Hl Hlt. change (copy_do3 x f) with (loopZ (f_len f + 1) (copy_do3_step x) f). apply copy_do3_eqN; lia. Qed.

  Lemma copy_tail_eq : forall f r, 0 <= r <= 2 -> f_len f = r -> copy_tail x f = cpn x (Z.to_nat r) f.
  Proof.
    intros f r Hr Hl. unfold copy_tail. rewrite f_len_cp1, Hl.
    assert (E : r = 0 \/ r = 1 \/ r = 2) by lia. destruct E as [-> | [-> | ->]]; reflexivity.
  Qed.

  Lemma copy_w3_tail : forall f, 0 <= f_len f < 2 ^ 32 ->
    copy_tail x (copy_while3 x f) = fset_len (cpn x (Z.to_nat (f_len f)) f) (f_len f mod 3).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflateInvFastA ()) [] "#$h2p%1p%2p%3p%4p'2g0000S10g001VS11g0021S12g002MS13g002kS14f0O1O2g004QS15Q!s7%g004mg005JS16g005hS17g006MS18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2!t7$72S1?g007RS1@Q14f1O1Q!t5$7oS1A!sl+BO2!tX$8TS1Cg0093S1DQ14f2O1Q1B!sr$9SS1Eg00:1S1FQ14f3!sB&Q15Q13!s1$S1GQ11Q12!s7$!sh$4!sL&S1H!sQ&H!s6$O2pB1000g00:XS1IQ1CQ1?Q!tu%!s[,JO1S1K!tO$;2S1LQ1Cf2Q1KO3S1MeQ1Mg00;LS1NQ!sB%3!sk,5!sk+OO1S1PO3!sJ$Eg00<3S1Qf3!uj$<SS1R!t~$OO2O3S1Sg00=0S1T!ta$E!t#%O1Q1Q!sf%O1!s?$Cg00=U!s9%Q1Q!vy%Q!xR$!t7%Cf1f0O3g00>2!s1$2O3i201ypB0120i211x!s1$1S1Uf3Q!t`%Q1I!sw&3O1O2Q1P!s5$RQ13f0O2!sW'VQ1O!u5$>US1W!sI$!t{%E!uw$Ef0!sP%!u+$Vg00?:S1XQ1O!s%$!t1%OO2O<O<f0O4Q!ul$?gS1Y!wC%!x0%Qf4!zq&@LS1Z!s:$!vz$7!vz+[!sE%nS1\!xi$!xz%[O2!v8'R!s7'S1]Q1[O3O2!y:'[Q13!sO,]Q13O3O2O2!s['!t9$8!t9+^O2!x,%AHS1_Q14f9!zA+!t~%!s8$!s5,!s\$`!zM0;!sX&!z='!zC+B9S1aQ14f:!sz4:!sz%!so+!te$<!te+b!sr5jQ19Q!}A%c!v1'9!sy,=!|C,>!sc1S1d!sK'9O2S1eg00CRS1fg00Cn!s|%f1O3pB0000i222Ha!xW$2S1gQ1eQ1f!sf'!t$/!sF$hg00DRS1iQ14f=!~7,E3S1j!wK'B!wK$S1kO1S1l!s<'4f>!z'$ELS1mg00EiS1n!sS$@!sC&!v&&oO2!w/&!s:'O2O3!tV%Q!#3=$!s?'Q!#324?!sn+p!v@&p!#322FFS1q!sR/!sM$!u+$2S1r!zA'B!sx&@!sx+s!wE&s!sQ$!sx/mS1t!sR/Q1k!un'!uT$A!s>+3!uA'g00GSS1u!sE1!s]+!tI$B!tI+v!s5&!v#,@!sG/!sY,C!sY+w!s;$!v<+4fD!zB%5!s2&!xM$!sG+f1O2S1xQ12f1!yO$O2S1yfC!se,FO!sI$z!sh&G!sh&S1{f=!#4h$!{D&f6!v9'S1|f?!#8O$|!},%H9S1}g00HYS1~!x~$IES20Q!s3'eS21Q1E!t\$22g00JCS23Q1E!sE$JaS24g00KES25!s;'L0S26g00LOS27Q27g00LoS28Q24Q!sL&Q26Q!sB$Q28g00MOS29!sB:N3S2:!tz%N^S2;!vc$3O2S2<g00OAS2=Q!s<&BO2S2>O4g00OhS2?O7S2@g00PHS2AQ27!tl$PjS2B!t:7Q!tQ9Q!tL$Q!t<$QNS2Cg00R5S2D!tA$8O2S2EO4Q!t<%F!skBEQ2=Q2>!sV&O7O8Q!th&Q!tc;!syFC!uw'9O2S2G!t+-g00RX!sd,!t|$Hg00S:S2If0f2Q1Ig00SlS2Jg00TLS2KO2S2LQ1LQ!s9%lf0f2O2Q2KO3dg00UX!wH%f1O3S2MO4S2Ni234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126!su$!#3=$xQ15f!#7r0Q1y!#5H,6f0f7fGO2i277__arith!sz$7i286__sat4!s6$8i29!s6%3!s6$9i2:2H7!t@$:i2;2H6!s2$;!#=[$n20010!s#$12!s/&i2<1r!sc$<i2=2q0!s2$=i2>2H5!s2$>i2?2H!t?%?i2@2H!t;%@i2A2H2!s2$Ai2B2H1!s2$Bi2C!tc%!s6%Ci2D!s6%!sR%D!ty%!u7'E2z!tB%Ei2F2H!s2%Fi2G4cst!th%Gi2H6heq_!tl&Hi2I5!s6$!s5$Ii2J1H!s1$J!#3_+0O2S2OQ12f0!#3_%g00V7S2!#?|$J!s+$!#8r&5O1Q1mQ1nQ1Bf0!#8X'!#Bf'2Q!#A9$K1z!vo$KQ!#:&$!#Ct$Q!#=i$!#D%'2R!#4m+4!#<p1!s~$6O!xm1!#4e%2SQ1cQ1dQ1gQ1h!t1&!#@>'2TQ!#:u-8!u%-Q!#?G$DQ!#?[,!#:\+S2U!#:_%!#?w'2V!#:b5!#?y&S2W!#7W$2W!tt0S2XQ!#:`$!sP,YQ!#:X4!#?m&S2Z!#:X$2Z!#:X/S2[Q!#:V$!sP,\!#:Y2!#@|&!#:Y,S2]Q!#:W$!sC'S2^!#:Z2!#@k&!s2&!sb,_Q1b!sM,!#?'&S2`Q!#:N1>O1O2S2a!#9g%>O!#9g%2bQ1lf=!sO,@!sO%!#A]$!#<<%!sO$d!#:825!uq,eQ1}Q1~O1Q!#9u+VUS2f!#4k%!#9k'W3S2g!#7hU>g00WWS2hQ2<!#5z&6S2iQ2HQ2N!|4$!}v%!~0%5Q1kg00X>S2j!tr'kf!|v%7!}f'012>!s+$?!#3O<!sR$<i2L1!}L%L!s+$@!s+$A!s+$B!~9%!}_%i2M!~s%!s_%M!s+$C!t?%O3Q1QQ1K!u~$X[Q1Jg00Y9Q!}#,2RQ!|;22TQ2UQ2VQ2XQ2YQ2[Q2\Q2]Q2^Q!xi+!xZ+2aQ2b!x7,?O1O2f=Q2cQ!x&+2e!sR$!wr1Q22!wh'!#=}9Q2F!#;2+FO8!w<;!#8c+2OQ1x!#8K0Q!#A`$f3O2!wN[!wIG!w?5!vvjG!vj6!vg3!{V1Q2@!z^=G!zM]!u}YO4O2O6!#6i+4!#6i/Qf2!yF$1O2O3Q2PQ10g00YZS2lg00[CS2mp,1xg00\kS2ng00]BS2oQ!s%$g00]aS2pO1O1S2qO1S2rf3O2S2sf5O3S2tf2O2S2uQ10!tO$0g00^@S2vp,1xf0O2Q2lQ!t0%Q1?Q!#9C$O1f6O3S2w!sq%xO3i2N1f!vB$N!tq%!sZ,f2O1Q2uO3S2y!t4+f0Q2xO3!sX%S2z!s['l!s^3tO3S2{!#Ab$zg00_j!t',g00`FS2|Q2s!sV&O2f5O3!t4+Q2lf0f3O2!t;-!#U%$!sw$!w7$f2f2O3!s<$0f6!s<&0f6f6!s<&!#7i&!#;_+}!sb+4Q2}O3S2~eQ2~Q!#Z9+^O1S30!sM&Cf6Q30O3S31eQ31g00`]!s?%Q2|Q2nQ2rf7O2S32Q1?!v}$2S3!#Z<$!#TT$1S34!#Z1&!y/07!sR%5!#XC%6O2S3!s'$7!#Un&!#U=%S38O3Q!#ZF?UQ33Q37g00aHS39!#ZW$!#Xy,Eg00an!sY$!s%%mg00bNQ32Q35Q!sW:c1!sW-ng00cQQ2r!u4$!vx%BO2f7!uA&!#Zn+!uN&:OB!v0&Q36Q!#ZZDQ1Xf6f6!xP&!v#$;O<OBQ34Q38!sgI!vQ&!s,+!ta%!ve&O<O<Q!#_#'7!#_#+!#@/'3<O1S3=!wt,!uP&!wT$3<O2S3>O3S3?!wSB!v3,3:Q3=Q1VQ3<O1!u:J3<Q3<!u2&3<!#]R,3?Q1Y!#Bu$!#:'$Qf8!#D_$!#]H$4f;!s5%!#]8-!s;+!uH%R!s;/S3!#At&!#]D-!#Ah%!#]H+3@!#]H3!#Ae$!#U%$ZQ13f:!tF1f:O2S3A!tD/!s9%Bf:!t:,f:!t50B!t52f;!t0-!wr&!#Y1'3C!u`2!s7%!u\-3CO2S3DQ3C!uT-3C!tA0D!#_r8!#YE'3E!tQ&_Q!#XQ/!#>K&A!#I#1w!#Hs0Q!#_Q$B!s^4BO!#_Q5D!tD+F!sm3!#I_3E!sy+!#I\,FO!#9q-@!s9+B!uW%D!s71!#]F1!s?'!#Ib5G!tg+GO2Q15Q3G!sj&!sh'q!sM/!#I\5H!sh+H!u}%3H!#I\/!#IY%!sM'!#IV2I!s>+!#IV'!#IS%I!sX5!t?$J!s>+!s2$!#]%1!sD,!sV'K!s8/!#IV,LO!#\~+LO!#\~&!#7r3KO1O2f>O2f@O3fK!sf,N!sf-O!sf&!#Ig&!#\f+g00d4S3IQ1QfPO1f7O!{B%!#44&!s:%3S3JQ1jQ3J!}s%KeQ3Kp-0p-0Q!#3X%!s%3g00dZS3LQ1~g00e:S3Mg00efS3N!sD%fOS3O!s1%g8!sZ$!wl$Pg00gaS3QQ1EQ!#?u&!s%4rO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO2S3ZO3S3[Q!tG'hJS3\!s1%i3S3]!s1&TS3^!#qe$2S3_Q!tO%3WO2S3`O3!sd%!s<&2qO2S3aQ!ts,p!s]%bO3S3cO3O3g00j2S3dO2S3eQ!u}$Q!s/cM!tS'O!s+$P!tN,3Y!tN%f!tw,\!s+$!u>+XO2S3gO3Q!tm%Q!th%h!t%'!s/b!th+Z!tq4`O3S3i!td1]!s+$^Q!#uv'O2S3j!ty'VO2S3kO3S3l!w<03SO2S3m!sq1!s\'2rO2S3nO3S3o!uy4aO3S3p!s7-!wn$qO3S3rO3!s$'!v2&s!uK's!uT4f!s/'kQ3n!sY-t!sP'!s/>!sk+!v&+!uT2UO2S3u!s:'!u]+oQ3q!tp'S3v!tB+w!t#'w!t04!{Q&Q3`Q!uV%!sY&x!sP'!s/b!v@>u!wB4!uS%TO2S3yO3S3z!ul1RO2S3{!s:'b!x<'pO2S3|!ul'}!u9+~!t@4!z0+y!tI4{O3S40!s='p!s/'qQ3|O3S41!t,&42!t,&!t&4!sy'40Q!sT%!tT%43!sP-}!s:&4!wV4!w_/v!sL&5!s:&!s/,!s^'!s{0!tM%gQ!ti4!uv5!y\+!vw+!vl+oQ!va'!uW;!}\+k!#3?+!uk-!sL3nO3!sy4!#S8%!s;'!s${!#\u,j^S46!tp$!s+-!#o~$8O2f4!#Tc&O4f2!s>&6O2O4f1!sR05O2f3!s2&7O2O4O4!#Y'Ag00k<S47!#^+UEQ2hQ!#nd%;O2S48!#nd&49Q!#^~949O6O7!#ZE+!#Zg9!s=:@!#o2C!#po@Q2C!u#'7!#7O/4:!u1&g00k`S4;!sm7f:O6!#p_0!u4Qi!s_,!tu@!to%:O2S4<Q2hg00lDS4=!#=i$lgS4>!sM$>Q48O3Q4:O3!#bJ&!tiD!xV;!vlZ=Q!xb+!uJHA!w;1?Q2h!sh,O7!tV;!wU:;O6!tDA!t/%!#ea+7!z8E!v?t!up,7!up-@!vTO!s_&2S4A!vO$@!vOD!v4A@!{m$<!tQH!tA%!va~!vaF4<!yzR!vL&B!vL$<!vLb<!vLOB!vLT!#6aE4?!tK+!sr^4@!sr$:!srh<!sr$=!s2$!#4<&2EO3S4CQ4@!#4?'!#5GH!sn&CQ4AO3!t#$B!#5#'!s$3!#lB@i2O4__x!$:M$Oi2P4__x!#cr$Pi2Q4__x4!s4$Qi2R4__x!s^%Ri2S4__x!#}G$Si2T4__x!#}a$Ti2U4__x8!s4$Ui2V4__p!$#?$Vi2W4__p!t>%W!#PJ@!#Q8'f0f7O3S4DQ4DQ!#rW&!#V#0f7O2f:!#T|'2!#T;%f6!#{o+:O2f8!#Vt-\Q11Q!#[j&f9!#[_'f<!s9'!#Z;,!#\I,8O2S4!#|}%f5f8!#\>,8!$/,$4F!sD'!sh3!s^+7!s^,!sT+7!sT-!u4%f<!#aB&f;!s2/!uL,8O2f<O2!#f_3f9!v/%f;!ug'!s+V126!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wf0Q12!v^%2Q15f8Q1BO2f9fCf8fQQ14fTO1fGfEQ1QfRO1f1f=f>fDfFfHfJfLfOO!#oD$7i2X2H!$&]$Xi2Y!#w+$6!s6$Yi2Z!s6%!$+%$Zi2[2H!z5%[!s+$:!$+x>\2r!#q-$\!s+$=!s+$;!s+$>!s+$?!s+$!#q@$!#q-$!$+5%!t<%!tR']2z!#uO$]!s+$Ai2^2z!$+{$^!s+$!#qv$E!s+$!#q|$G!s+$HO!}A%Ii2_5heq_!$+n$_!x8$!#lL,5O2Q1?!$&z$S4G!#lI%7O1O1S4HO3!$2N$mJS4Ip,1x!yT%!s2%!s6$3S4JQ4J!s}3!{,$KQ1?!#jO$!s}&:O1!$G?'0f;f;O3g00o0S4L!#qN,!sk+:O2g00oNS4M!#mB%4N!zg$!sO&4MQ!#f&%1S4Of<O3S4PQ4Pg0100S4QQ10Q1!z%%N!s2%!s5+f0f=O1i2`2!#hq%`!s{+NO2S4R!s5+OO2S4SQ!tp%!st+4R!s%$SQ4QQ1C!sA/i2a1n!s1$aS4T!s[1Tf0!uT,;O2Q4M!$E-$O1!tS0O1!s/,1IQ4T!s5+O2O6!tB5!sT,4NQ4Of1O6O6!sO&!um$4Sf<f!#k=$0!~0$6O!#6\$B!s+$F!s+$Jf0O!yq%!s08!w|%!wk44!yW%3O1O2f6O3Q2w!xP'!vb+Gf7!w|-Hf7O3!#3u'5f5O3!v}&!#vb+2|Q3!v=$6!s~$9O3S4Uf6!#xB/!xm%9O1O1!sG%Vf6O2S4WQ4W!uq$EQ10i2b1v!vD$b!v&$E!vS'bf0f7!w>,lQ4UO1S4X!s1$VO1S4Y!td$!sW,Q4X!s%$Y!vv'!sA,!wM%S4Z!sV1Zf!vN/4KQ4M!{v%f:O3!tJ/2l!xV$ZQ2l!xP+!t/0!to%Q4V!xJ0E!xJ$Yf6f6Q3;!xC+!x=>Q2{g010M!tb%!#z:&f5O4O6Q2yg0129p!#{'/f2!sB%v!sY%uO2g013iQ2uf2f1g015`!sL%!sN$g017Rp,1xf5!sO$9>f5f3f2f1f0!#rT%2Q!#9y'2Q2Q!#zi%!$UN,!$7y'1S4!$PQ&Cf4Q4[O3!#u9+5!sW$[O1S4\!#u&-5O1Q1]O3S4]!#twB5!sV+I!sc,O2Q4\Q1]!#w:J[!s%$!sg%[!#t~,4]Q1Y!uB%!#t~&!{2$!#rO%3<!#>70!s7&!u<$3>Q3<!#r5-<!#r5/>!#r58!$8P&O!#r2,!$8I+!#ky&!#v-%!#qR&2`!#r27<!s^4<!s^11o!#q{C!$NZ+!#q{,@O!#q{,!#t-$s!#qc3!$NB+!#qc3!#tS&S4^O2Q15Q4^!uk&!sh'q!sM/!#qc0v!uG&v!#qT6!#tu+!#qT0!$NM&!#qT4CO!#qT8!#u@&!s2&!s\+3F!sJ,EO!#qH0!$NR&FO!#q<&{fEf;!$;B04!$;B'4_f=!}V$4_Q!#pg$H!}|$!#pg0!s:%3S4`Q1jQ4`O!#zs&!$71T!#M,B=g01;7!s4$Gg01;ZQ1<O1!#K@'S4a!#KC'4a!#JV%!$Jn$2LQ2M!#@;%!$7~915f0!v4&5f1!$W{2!$84%LO1!v?%!$55':!s+$!#B/$9!$5/;!#C#-!#Bs-!$55-!#C#$!$5%%!sv%!t&-!#B[5!s+$I!s+$_O6O6i2c2H!$=c$ci2d2H!#Bl$d!s+$!$6Y%i2e2Hl!ul$e!s+$No").
Qed.

  Lemma copy_d3_tail : forall f, 3 <= f_len f < 2 ^ 32 ->
    copy_tail x (copy_do3 x f) = fset_len (cpn x (Z.to_nat (f_len f)) f) (f_len f mod 3).
  Proof.
    intros f Hl.
    set (q := Z.to_nat (f_len f / 3 - 1)). set (r := f_len f mod 3).
    assert (Hr : 0 <= r <= 2) by (subst r; pose proof (Z.mod_pos_bound (f_len f) 3); lia).
    assert (Hq : f_len f = 3 * Z.of_nat (S q) + r).
    { subst q r. pose proof (Z.div_mod (f_len f) 3 ltac:(lia)). pose proof (Z.div_le_lower_bound (f_len f) 3 1 ltac:(lia) ltac:(lia)).
      rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia. }
    rewrite (copy_do3_eq f q r Hr Hq ltac:(lia)).
    rewrite (copy_tail_eq _ r Hr) by apply f_len_set_len.
    rewrite cpn_set_len. rewrite <- cpn_add. f_equal. f_equal. lia.
  Qed.

  Variable ON : Z.

  Definition cps_ok (f : ffs) (n : nat) : Prop := forall k, (k < n)%nat -> cp1_ok ON (cpn x k f) = true.

  Lemma cps_ok_intro : forall f n, 0 <= f_out f -> f_out f + Z.of_nat n <= ON ->
    match f_from f with FWin _ => True | FOut i => 0 <= i < f_out f end -> cps_ok f n.
  Proof.
    intros f n H0 Hn Hfr k Hk. unfold cp1_ok.
    destruct (cpn_fields x k f) as (_ & _ & _ & _ & _ & _ & Eo & Efr & _). rewrite Eo, Efr.
    apply andb_true_intro; split.
    - apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
    - destruct (f_from f) as [j|j]; cbn [from_add]; [reflexivity|].
      apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
  Qed.

  Lemma cps_ok_le : forall f n m, (m <= n)%nat -> cps_ok f n -> cps_ok f m.
  Proof. intros f n m H C k Hk. apply C. lia. Qed.
  Lemma cps_ok_shift : forall f n m, cps_ok f (m + n) -> cps_ok (cpn x m f) n.
  Proof. intros f n m C k Hk. rewrite <- cpn_add. apply C. lia. Qed.
  Lemma cps_ok_set_op : forall f n v, cps_ok f n -> cps_ok (fset_op f v) n.
  Proof. intros f n v C k Hk. rewrite cpn_set_op. specialize (C k Hk). destruct (cpn x k f); exact C. Qed.
  Lemma cps_ok_set_len : forall f n v, cps_ok f n -> cps_ok (fset_len f v) n.
  Proof. intros f n v C k Hk. rewrite cpn_set_len. specialize (C k Hk). destruct (cpn x k f); exact C. Qed.

  Lemma cps_ok_at : forall f n k, cps_ok f n -> (k < n)%nat -> cp1_ok ON (cpn x k f) = true.
  Proof. intros f n k C Hk. apply C. exact Hk. Qed.
  Ltac cps k C := let H := fresh in pose proof (cps_ok_at _ _ k C ltac:(cbn; lia)) as H; cbn [cpn] in H; rewrite H; clear H.

  Lemma copy_opG_okN : forall n f, f_op f = Z.of_nat (S n) -> f_op f < 2 ^ 32 -> cps_ok f (S n) ->
    loop_okN (S n) (copy_op_step x) (cp1_ok ON) f = true.
  Proof.
    induction n as [|n IH]; intros f Hop Hlt C.
    - cbn [loop_okN]. cps 0%nat C. cbn [andb]. unfold copy_op_step. destruct (negb _); reflexivity.
    - cbn [loop_okN]. cps 0%nat C. cbn [andb]. unfold copy_op_step at 1. rewrite f_op_set_op.
      assert (Eop : f_op (cp1 x f) = f_op f) by (destruct f; reflexivity).
      rewrite Eop, Hop. rewrite (wrap32_id (Z.of_nat (S (S n)) - 1)) by lia.
      replace (Z.of_nat (S (S n)) - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      apply IH; [rewrite f_op_set_op; lia | rewrite f_op_set_op; lia |].
      apply cps_ok_set_op. apply (cps_ok_shift f (S n) 1). exact C.
  Qed.

  Lemma copy_opG_ok : forall f, 1 <= f_op f < 2 ^ 32 -> cps_ok f (Z.to_nat (f_op f)) -> copy_opG x ON f = true.
  Proof.
    intros f H C. unfold copy_opG, loopZ_ok.
    destruct (Z.to_nat (f_op f)) as [|n] eqn:E; [lia|]. apply copy_opG_okN; [lia | lia | exact C].
  Qed.

  Lemma ok3_of : forall f, cps_ok f 3 -> ok3 x ON f = true.
  Proof.
    intros f C. unfold ok3. cps 0%nat C. cps 1%nat C. cps 2%nat C. reflexivity.
  Qed.

  Lemma copy_while3G_okN : forall q f fuel r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat q + r -> f_len f < 2 ^ 32 ->
    cps_ok f (3 * q) ->
    loop_okN fuel (copy_while3_step x) (fun f => if 2 <? f_len f then ok3 x ON f else true) f = true.
  Proof.
    induction q as [|q IH]; intros f fuel r Hr Hl Hlt C.
    - destruct fuel as [|fuel]; [reflexivity|]. cbn [loop_okN].
      replace (2 <? f_len f) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb].
      unfold copy_while3_step. replace (2 <? f_len f) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    - destruct fuel as [|fuel]; [reflexivity|]. cbn [loop_okN].
      replace (2 <? f_len f) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite (ok3_of f) by (apply (cps_ok_le f (3 * S q)); [lia | exact C]). cbn [andb].
      unfold copy_while3_step at 1. replace (2 <? f_len f) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite !f_len_cp1. rewrite (wrap32_id (f_len f - 3)) by lia.
      apply (IH _ fuel r Hr); [rewrite f_len_set_len; lia | rewrite f_len_set_len; lia |].
      apply cps_ok_set_len. change (cp1 x (cp1 x (cp1 x f))) with (cpn x 3 f). apply cps_ok_shift.
      replace (3 + 3 * q)%nat with (3 * S q)%nat by lia. exact C.
  Qed.

  Lemma copy_while3G_ok : forall f q r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat q + r -> f_len f < 2 ^ 32 ->
    cps_ok f (3 * q) -> copy_while3G x ON f = true.
  Proof. intros f q r Hr Hl Hlt C. unfold copy_while3G, loopZ_ok. apply (copy_while3G_okN q f _ r); assumption. Qed.

  Lemma copy_do3G_okN : forall q f fuel r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat (S q) + r -> f_len f < 2 ^ 32 ->
    cps_ok f (3 * S q) ->
    loop_okN fuel (copy_do3_step x) (ok3 x ON) f = true.
  Proof.
    induction q as [|q IH]; intros f fuel r Hr Hl Hlt C.
    - destruct fuel as [|fuel]; [reflexivity|]. cbn [loop_okN]. rewrite (ok3_of f C). cbn [andb].
      unfold copy_do3_step. rewrite !f_len_cp1, f_len_set_len. rewrite (wrap32_id (f_len f - 3)) by lia.
      replace (2 <? f_len f - 3) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    - destruct fuel as [|fuel]; [reflexivity|]. cbn [loop_okN].
      rewrite (ok3_of f) by (apply (cps_ok_le f (3 * S (S q))); [lia | exact C]). cbn [andb].
      unfold copy_do3_step at 1. rewrite !f_len_cp1, f_len_set_len. rewrite (wrap32_id (f_len f - 3)) by lia.
      replace (2 <? f_len f - 3) with true by (symmetry; apply Z.ltb_lt; lia).
      apply (IH _ fuel r Hr); [rewrite f_len_set_len; lia | rewrite f_len_set_len; lia |].
      apply cps_ok_set_len. change (cp1 x (cp1 x (cp1 x f))) with (cpn x 3 f). apply cps_ok_shift.
      replace (3 + 3 * S q)%nat with (3 * S (S q))%nat by lia. exact C.
  Qed.

  Lemma copy_do3G_ok : forall f q r, 0 <= r <= 2 -> f_len f = 3 * Z.of_nat (S q) + r -> f_len f < 2 ^ 32 ->
    cps_ok f (3 * S q) -> copy_do3G x ON f = true.
  Proof. intros f q r Hr Hl Hlt C. unfold copy_do3G, loopZ_ok. apply (copy_do3G_okN q f _ r); assumption. Qed.

  Lemma copy_tailG_ok : forall f r, 0 <= r <= 2 -> f_len f = r -> cps_ok f (Z.to_nat r) -> copy_tailG x ON f = true.
  Proof.
    intros f r Hr Hl C. unfold copy_tailG. rewrite f_len_cp1, Hl.
    assert (E : r = 0 \/ r = 1 \/ r = 2) by lia. destruct E as [-> | [-> | ->]]; cbn [Z.eqb Z.ltb negb Pos.eqb Z.compare Pos.compare].
    - reflexivity.
    - cps 0%nat C. reflexivity.
    - cps 0%nat C. cps 1%nat C. reflexivity.
  Qed.

  Lemma copy_w3_tailG : forall f, 0 <= f_len f < 2 ^ 32 -> cps_ok f (Z.to_nat (f_len f)) ->
    copy_while3G x ON f = true /\ copy_tailG x ON (copy_while3 x f) = true.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflateInvFastA ()) [] "#%;,p%1p%2p%3p%4p%5p'2g0000S10g001VS11g0021S12g002MS13g002kS14f0O1O2g004QS15Q!s7%g004mg005JS16g005hS17g006MS18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2O2g01<8S1?f1g0072S1@Q14f1O1O1O2Q1@g007RS1AQ14f2O1Q!tM$7oS1B!t++CO2!tp$8TS1Dg0093S1EQ14f3O1Q1C!uC$9SS1Fg00:1S1GQ14f4!sB&Q15Q13!s1$S1HQ11Q12!s7$!sh$5!sL&S1I!sQ&I!s6$O2pB1000g00:XS1JQ1DQ1@Q!tu%!s[,KO1S1L!tO$;2S1MQ1Df2Q1LO3S1NeQ1Ng00;LS1OQ!sB%3!sk,6!sk+PO1S1QO3!sJ$Fg00<3S1Rf3!uj$<SS1S!t~$PO2O3S1Tg00=0S1U!ta$F!t#%O1Q1R!sf%O1!s?$Dg00=U!s9%Q1Rf1!sI$!xj$!t7%Df1f0O3g00>2!s1$2O3i201ypB0120i211x!s1$1S1Vf3Q!t`%Q1J!sw&3!x-%Q!s5$SQ13f0O2!sW'WQ1P!u5$>US1X!sI$!t{%F!uw$Ff0!sP%!u+$Wg00?:S1YQ1P!s%$!t1%PO2O<O<f0O4Q!ul$?gS1Z!xF%!x0%Rf4!{1&@LS1[!s:$!vz$8!vz+\!sE%nS1]!xi$!xz%\O2!v8'S!s7'S1^Q1\O3O2!y:'\Q13!sO,^Q13O3O2O2!s['!t9$9!t9+_O2S1`!x0%AHS1aQ14f:!zD+!u%%!s8$!s5,!s_$b!zP0<!sX&!z@'!zF+B9S1cQ14f;!sz4;!sz%!so+!th$=!th+d!sr5jQ19Q!}\%e!v4'9!sy,=!|F,>!sc1S1f!sK'9O2S1gg00CRS1hg00Cn!s|%f1O3pB0000i222Ha!xZ$2S1iQ1gQ1h!sf'!t$/!sF$jg00DRS1kQ14f>!~:,E3S1l!wN'C!wN$S1mO1S1n!s<'4f?!z-$ELS1og00EiS1p!sS$A!sC&!v&&qO2!w/&!s:'O2O3!tV%Q!#3@$!s?'Q!#354@!sn+r!v@&r!#352FFS1s!sR/!sM$!u+$2S1t!zD'C!sx&A!sx+u!wE&u!sQ$!sx/mS1v!sR/Q1m!un'!uT$B!s>+3!uA'g00GSS1w!sE1!s]+!tI$C!s>+!s2$!u|,A!sD/S1x!sY,D!s;+y!s;$!v<+4fE!zB%5!s2&!xM$!sG+f1O2S1zQ12f1!yO$O2S1{fD!se,G!se-H!se&f=!#4e$!{>&f6O2S1|!zF'}f?!#9#$}!}&%H9S1~g00HYS2!#:p$IES21Q!s3'eS22Q1F!tY$23g00JCS24Q1F!sE$JaS25g00KES26!s;'L0S27g00LOS28Q28g00LoS29Q25Q!sL&Q27Q!sB$Q29g00MOS2:!sB:N3S2;!tz%N^S2<!v`$3O2S2=g00OAS2>Q!s<&CO2S2?O4g00OhS2@O7S2Ag00PHS2BQ28!tl$PjS2C!t:7Q!tQ9Q!tL$Q!t<$QNS2Dg00R5S2E!tA$8O2S2FO4Q!t<%G!skBFQ2>Q2?!sV&O7O8Q!th&Q!tc;!syFD!uw'9O2S2H!t+-g00RX!sd,!sF$Ig00S:S2Jf0f2Q1Jg00SlS2Kg00TLS2LO2S2MQ1MQ!s9%lf0f2O2Q2LO3dg00U!#:7$3f1O3S2NO4S2Oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB01!tj$!#3:&zQ15f!#7o0Q1{!#5E,6f0f7fGO2i277__arith!sz$7i286__sat4!s6$8i29!s6%3!s6$9i2:2H7!t@$:i2;2H6!s2$;!#=[$n20010!s#$12!s/&i2<1r!sc$<i2=2q0!s2$=i2>2H5!s2$>i2?2H!t?%?i2@2H!t;%@i2A2H2!s2$Ai2B2H1!s2$Bi2C!tc%!s6%Ci2D!s6%!sR%D!ty%!u7'E2z!tB%Ei2F2H!s2%Fi2G4cst!th%Gi2H6heq_!tl&Hi2I5!s6$!s5$Ii2J1H!s1$J!#3\+0O2S2PQ12f0!#3\%g00V7S2!#?|$K!s+$!#8o&6O1Q1oQ1pQ1Cf0!#8U'!#Bf'2R!#A9$K1z!vo$KQ!#:#$!#Ct$Q!#=f$!#D%'2S!#4j+5!#<m1!s~$7!sP+T!#<012UQ1eQ1fQ1iQ1j!t4&!#@A'2VQ!#:u-9!u+-Q1_!u,+!#?^&!#:\+S2W!#:_%!#?z'2X!#:b5!#?y&S2Y!#6p$2Y!zf0S2ZQ!#:`$!sP,[Q!#:X4!#?m&S2\!#:X$2\!#:X/S2]Q!#:V$!sP,^!#:Y2!#@|&!#:Y,S2_Q!#:W$!sC'S2`!#:Z2!#@k&!s2&!sb,aQ1d!sM,!#?'&S2bQ!#:N1?O1O2S2c!#9j%?O!#9j$S2dQ1nf>!sO,A!sO%!#A]$!#<<%!sO$f!#:>25!uq,gQ1~Q20O1Q!#9x+VUS2h!#4n%!#9n'W3S2i!#7kU?g00WWS2jQ2=!#5}&6S2kQ2IQ2O!|7$!}y%!~3%5Q1mg00X>S2l!tr'mf!|y%7!}i'012>!s+$?!#3R<!sR$<i2L1!}O%L!s+$@!s+$A!s+$B!~<%!}b%i2M!~v%!s_%M!s+$C!t?%O3Q1RQ1L!u~$X[Q1Kg00Y9Q!}&,2SQ!|;22VQ2WQ2XQ2ZQ2[Q2]Q2^Q2_Q2`Q!xi+!xZ+2cQ2d!x7,@!x7%nf>Q2eQ!x,+2g!sU$!wu1Q23!wk'!#>'9Q2G!#;8+GO8!w?;!#8i+2PQ1z!#8Q0Q!#Ac$f3O2!wQ[!wLG!wB5!vyjH!vj6!vg3!{Y1Q2A!za=H!zP]!u}YO4O2O6!#6l+5!#6l/Rf2O1O2f1O2O3!#QM%2RO!#Oy%f2Q2RO3S2oeQ2oQ!#Uz1!#8M&O1S2p!sY&Df4Q2pO3S2qeQ2qg00`]S2r!sB%!sa$4f!#XA$2sg00`FS2tg00\kS2ug00]BS2vQ!s%$g00]aS2w!sS%xO1S2yf5O2S2zQ1@!#Ru$S2{!#VR&!#Qh&!t,%2S2|!u\05!s;%}!#Tv%4O2S2~O2S30O3Q!#Vg?VQ2sQ2|Q!#U:DQ1Y!tN&!s,+!#U=$!tb&O<Q2{Q30g00aHS3!#Wk%!sy-Fg00anS32!sv$!s%%og00bNS33Q2zQ2}Q!s]:c1S34!s]-pg00cQS35Q2y!uy$!tX%CO2S36f5!v1&!#X9+!v>%37OB!v{&Q2~!uiIf4f4!sn%f4O2O<OBO<Q!#[T'5!s\$\O1S38O3S39!wt'!tN&^O3S3:!wHB!t~,37Q38!tF$\O1!wYK\!s%$!u`%\!#Yh,3:Q1Z!#AS$!#6>$Rf6!#@u$[!#NI%Q!#YI,!s6%!z%,f6O2S3;f6!#YF+f6!#YE-3;!#YE1f7O2!se$!#Ze$4f<!w;%<!t5/!s>+!{=3!sS&=!s2'!#Zd,!#?,%!tI-=!tI+S3>!sj,=!sj%?!tT-!~$$!#?&'3@!uk1Q!s7%!tX-3@O2S3AQ3@!tP-3@!tL0A!#\63q!up&aQ!#V4-2n!#E$2!#Tv&!#D}0Q!#[[$!#Ur'2e!s^-x!sR3!#EN3!#U$&!#EK/EO!#5]-A!s9+!u|$BO!#EZ&!s:'!#Y83!s?'!#ET5F!sn+!#Xi%3C!uK0!#EQ%!sM'!#EN5G!sh+DO2!w#$D!#EN/!#EK%!sM'!#EH2H!s>+!#EH'!#EE%H!sX5!t?$I!t?+!s5'!#Xy1!sG'!sY,J!s8/!#EK,K!#X4,KO!#Xs&MQ1Ff>!#79/IO1O2f@O2O3fJ!sf,M!zb%F!si&N!si&S3G!#Eb&!#Xd+g00d4S3HQ1RfNO1!|o%]!#3i+!s:%3S3IQ1lQ3!t@$S3JeQ3Jp-0p-0Q!#3@%!s%3g00dZS3KQ20g00e:S3Lg00efS3M!sD%fOS3N!s1%g8!sZ$!v\$Og00gaS3PQ1FQ!#:h&!s%4yO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO2S3YO3S3ZQ!tG'hJS3[!s1%i3S3\!s1&TS3]!#mc$2S3^Q!tO%3VO2S3_O3!sd%!s<&2xO2S3`Q!ts,w!s]%aO3S3bO3O3g00j2S3cO2S3dQ!u}$Q!s/cL!tS'N!s+$O!tN,3XO1S3eO2S3fO3S3g!sP'[!s+$!uD+WO2S3hO3Q!ts%Q!tn%i!t/'!s/b!tn+Y!tw4_O3S3j!td1\!s+$]Q!#qz'O2S3k!ty'UO2S3lO3S3m!wB03TO2S3n!sq1!s\'2yO2S3oO3S3p!uy4`O3S3q!s7-!wt$rO3S3sO3!s$'!v2&t!uK't!uT4!u=+!tg+n!tp1RO2S3u!s:'pQ3r!t''S3v!t0+w!t#F!sv%SO2S3x!s:'u!xJ:QO2S3yO3S3z!tI-!v5%wO2S3{!tP%|!tY'}!tY+~!tY4f!s/'lQ3o!v5,40!sP&!s/>!sk,!}%&Q3_Q!w$%!sk&1!sY'!s/a!wj6!vr+!uH5!v^+!v<+aQ!v1&42!ti+3!s^4!w++xO3S44!s='y!s/'r!sl$S45!uW-6!sl4!{x'!sg6qQ!sb%O3S47!si&!u4=uQ42!t8-8!v3'8!sY4hQ!su3!tf+!u]0}!t@3v!tQ9!~&+lO3S49!uG=!sO+oO3!w%&!u$+!s|4m!uX-|!sM,!#P-%!sb'!s${!#Yn,j^S4:!uH$!s+-!#lz$8O2f4!#QY&O4f2!s>&6O2O4f1!sR05O2f3!s2&7O2O4O4S4;!#U|Ag00k<S4<!#[$U!#k]$!$&B%2S4=Q2j!s<';O2S4>!#ks&4?Q!#\294?O6O7!#WN+!#Wp9!s=:A!#lAC!#m~@Q2D!u=-!#8Z,4@!u1&g00k`S4A!sm7f:O6S4B!#mq0!u7Qk!s_,!w1F:O2S4CQ2jg00lDS4D!#>}$lgS4!sG$2?Q4>O3S4FQ4@O3!#_\&!tlD!xl;!vrZ>Q!xh-G!uPHB!wD1HQ2j!sk,O7!tY;!w^:;O6S4I!tGA!t2%!#by'S4J!t7%!vH~!vH8C!tO+K!#t+Dj!sV,!v3=!umAC!{Z$!um'!tAG!#f=+!v?~!v?<!y7,7!y7-L!u6I!sb+!#4P%M!va$L!vabL!vaN!tA%!vaP!svA=!u9$!#yo&!sraL!sr$@!srhC!sr$D!s2$!#4;'=O3S4NQ4L!#4;'!#5FIF!st-NQ4M!#4{,!s$3!#iM@i2N4__x!$7^$Ni2O4__x3!s4$Oi2P4__x4!s4$Pi2Q4__x!s^%Qi2R4__x!#zX$Ri2S4__x!#zr$Si2T4__x8!s4$Ti2U4__p!#|P$Ui2V4__p!t>%V!#Q]@!#RK'f!#RF$4OQ4OQ!#oe&!#WC0f7O2f:!#V@'2!#UW%f6!#y$+:O2S4Pf8!#X;-!#^?,!sE$Q!s]&9f:!#[G%f<!s9'!#[=,!s]-7O2S4!#`]%f4f7!#^n,7!#[},f4!se99!sG+7f9!sb-!t<$2S4S!sD'!se-!sU&<O3S4T!s5&;!s5%!$>-%f;!um,9O2f<O2O3S4V!uA,oQ4Pf;!v%,!s+V126!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vf0Q4SQ15f8!#VV$4Wf9fCf8fOQ14fSO1fGQ1RfPO1fEf1f=f>fDfFfHfJfLfMO!#lh$7i2W2H!$$/$Wi2X!#tS$6!s6$Xi2Y!s6%!$%S$Yi2Z2H!zN%Z!s+$:!$&J>[2r!#nR$[!s+$=!s+$;!s+$>!s+$?!s+$!#nd$!#nR$!$%_%!t<%!tR'\2z!#rs$\!s+$Ai2]2z!$&M$]!s+$!#oB$E!s+$!#oH$G!s+$HO!}Z%Ii2^5heq_!$&@$^!x,$!#m~&6O1O1Q2tQ2uQ2yf!yQ$@!#oV$O3g01=iQ!$/_%1>Dp,1xp,2ONf7O3Q2L!#mn$!sC$@5S4X!sF+g017Rp,1x!{?%Y!sT&g01Adf7f4f3f2f!#jx&2TO2S4Z!yl&3Q2TO3S4[!#pX%38O2S4\Q39!#jO+6!u3$_O1S4]O3S4!uI%F!#hk%Q1`O3S4_!#jOB6!sV+J!sc,O2S4`Q4]Q1`!#jYJ_!s%$!sj%_O2O<S4a!#j\%4_!u'+!w6&:O1O1S4b!w9,!v@$cQ1@!tM'dO3S4e!uI'!#he&:!sC%f!#aU/7!s;%gQ3;O2S4hO3S4i!#qaB4bQ4f!#qaL:O1!s,+!#qa&!t[$O<S4jQ4dQ4h!#q$7Q!#qZ0Q33Q4cQ4g!sS:!#qP/Q!#qK'36f7!ua&!wo,!un$OBS4k!vV&Q3;!#q@I6f6!#q@%6!u9%lOBO<f3O4Q4iQ1Z!#tB$!#oR&!#@`%m!#oU%8!#6v18O!#oU0!zj$nf8!#7%,8!#ld-4n!#oU29O!#oU0>O1!t21!s;-!y#1!s;$S4o!s2'!#oR/>O!#oR/4o!#n+3!$-x%!tK-AQ!$Ep-4pO2S4q!tY04p!tU2!sK%rQ4p!tM-4p!tI0r!#pu+4s!$Lb/!#nj&O2S4t!s{$aQ!#oF,S4u!#ih+BO!$5r0y!$5c14v!#og%!$EF'4w!sd,C!sd13B!sd3x!#oy5F!sp+y!#o|/GO!#o|3!#m{&O2Q3D!$6I,4z!#op%!#nk'4{!#os5!#n0&S4|O2Q15Q4|!su&!sn'}!#ov%!sP,~!#oy/3EO!#oj$E!#oj/S5!#om&!#n{'51!#op2!#nc+!$6:+52!#os%!sC'S53!#ov2K!s^+!#o7$!sb+4!t#&!sG'S55!s\,L!s;+6!s;$1Q!#o,'MO!#o,%57Q3GfLf;!$5n04!uM,8f=f2O1Q58Q!#o@+5O!#o@45O3S59Q1lQ59!{V+!$1ZT!#GmB>g01;7!s4$Hg01;ZQ1!#yv$!#Q,%5:!#Ha'5:!#Gt%!$EE$2MQ2N!#=@%!$2O915f0!#s%%5f1!$RO2!$2]%SO1!v?%!$/^'W!#?$$!s+$Y!$/X;!#@+_!s+$!#?~%!s+$!#?x;i2_3En!tA%_!s+$!$Bd$I!s+$^S5;g01C^f7!#;n%7O1O1S5<!#;k%4O2S5=Q4ZQ4[eQ4[Q4\Q39eQ39Q2rg01ERS5>!sR&6O2S5?!sn&9!sn%@!|,%!#<#'!#<Y$5A!#5d+!y4$S5BO2!#<-+5>Q1RQ12g01ElQ5?Q5A!#:[S!#?L'4`OBQ5@Q5B!#<jL9O1!s,+!#<j&!tw$O<!$+o$4^Q!#@wM!#@h%WQ1_O1Q!#@414eQ!#>zG1WQ!#@V&Q!#>>$1oQ4gQ1Wf6O1S5CO2!#>MP!#=[+5CQ!#<}74mQ3<Q3>Q!$&t,f:!~L&1Q!#N-&!#<A%:O2S5D!#N9'Q12f:!#:0-5D!#<s2;!~v%4qQ4sQ!#:%$4uQ4vQ4wQ!#8i14yQ4zQ4{Q4}Q4~Q50Q51Q52Q53Q54Q!#5?$!#50-57!z60KO!#}f%fL!#:<+OO!#~L+PO!$WZ0!$WD,!#5?$P!#}Y5!s:%3S5EQ1lQ5E!{1%FeQ5F!#Rz$!#S$A!#lw;hO3S5G!s='!#p7'l!#yV0!sf'!#ze'i!s8=!#{$=e!u,%HO3!t?4Y!t?9!t65!t,'!#n|'!#y5+n!s~+!#o8+!#vh'zQ3p!#mK,3cO2S5I!#p[&!#uO35H!s_'_!#v<-!u[4!#{m'!#xG3!tR9!s/%pQ3q!#o+1!t_%J!t_'1!t84!#~N'h!#w0-!sV<!xC,l!sV6!up+!#u{5!ve,3z!#uo$5KO3S5L!tr&M!sa4lQ5L!u9+N!t1'J!sN4n!v9,!sy%O!td2!sb+!t2-5O!#sU_!#>B'!#qxCQ!#qsWF!#k%/S5P!#qX:5P!#qX~!#qXF!#fl+!#p{~!#p{'!#gL%!#b[$F!#cC-!#pXr!#p'B4@!#onJI!soG!#l7}!#n{B!#r0%!#n{D!#r09<O6Q!#qX~!#qX>M!#lWH!#k_$M!uX[=O6!t/G!#m`s!#kx02FO3S5QQ4H!#kx5!#KHY!#myqL!srh!~B-5QQ4C!#n_Q5QQ2DQ4=!#nT;!#nVB!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vi2`4__p!#n~$`i2a4__p!#n~$a!#B-G!#n0'0!#Bu$RQ5R!#n05|!#n%65!#jt%7!#mw3!#mm'8!#mm48!#m-2!#mc':!#mc'f>!s9'!sS<6!sS,@!s9'!#mI3!#m'+6!#m'&Q4TQ4UQ4VQ12!#m%%!#lU1!#m,~!#m,/!s+$`!s+$af0!#^M%UO!#^M&2fQ!s0%4SQ4Wf9fEfCf8fQ!sL&!#mJ$RO1!#mH1KfMfOO!#R&$!#Sd5!y2$!#m&C!sR$!#Sv~!#Sv,!s+$!#So%!#lv&!s+$^f5O5O7Q2QQ10g00YZg00[Cp,1xQ5=!zn%Sf3O2S5TQ10Q1MQ2KQ!#lJ,f0!#l<%i2b1f!uj$bg01FNQ5Tf3f2g015`Q!sj%g01HFQ5SQ1@f3O1f3g01J?f7!s6&Q5=g00_jQ1DQ5<Q1DQ1?f8f0O2i2c1n!t&$cf5Q2tQ5=!sZ&O2f0O6O4O4O5Q4Yg019>!#mi,5;O6O6O4i2d2En!uh$di2e2H!$h5$ei2f2H!#oo$!$wC$!$a$%i2g1C!t?$gi2h2Hl!s2$h!uU%o").
Qed.

  Lemma copy_d3_tailG : forall f, 3 <= f_len f < 2 ^ 32 -> cps_ok f (Z.to_nat (f_len f)) ->
    copy_do3G x ON f = true /\ copy_tailG x ON (copy_do3 x f) = true.
  Proof.
    intros f Hl C.
    set (q := Z.to_nat (f_len f / 3 - 1)). set (r := f_len f mod 3).
    assert (Hr : 0 <= r <= 2) by (subst r; pose proof (Z.mod_pos_bound (f_len f) 3); lia).
    assert (Hq : f_len f = 3 * Z.of_nat (S q) + r).
    { subst q r. pose proof (Z.div_mod (f_len f) 3 ltac:(lia)). pose proof (Z.div_le_lower_bound (f_len f) 3 1 ltac:(lia) ltac:(lia)).
      rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia. }
    assert (En : Z.to_nat (f_len f) = (3 * S q + Z.to_nat r)%nat) by lia.
    split.
    - apply (copy_do3G_ok f q r Hr Hq ltac:(lia)). apply (cps_ok_le f (Z.to_nat (f_len f))); [lia | exact C].
    - rewrite (copy_do3_eq f q r Hr Hq ltac:(lia)). apply (copy_tailG_ok _ r Hr); [apply f_len_set_len|].
      apply cps_ok_set_len. apply cps_ok_shift. rewrite <- En. exact C.
  Qed.
End Loops.


Definition obytes (ON : Z) (ob : arr) : Prop := arr_len ob = ON /\ forall i, 0 <= i < ON -> 0 <= arr_get ob i < 256.

Definition src_ok (x : ffx) (ON : Z) (f : ffs) (n : Z) : Prop :=
  match f_from f with
  | FWin j => 0 <= j /\ j + n <= arr_len (x_window x)
  | FOut j => 0 <= j /\ j + n <= ON
  end.

Lemma cpn_obytes : forall x ON n f,
  (forall i, 0 <= i < arr_len (x_window x) -> 0 <= arr_get (x_window x) i < 256) ->
  obytes ON (f_ob f) -> src_ok x ON f (Z.of_nat n) -> obytes ON (f_ob (cpn x n f)).
Proof.
  intros x ON. induction n as [|n IH]; intros f Hw OB SRC; cbn [cpn]; [exact OB|].
  apply IH; [exact Hw | |].
  - destruct f as [i o h b l d op fr ob]. unfold cp1. destruct fr as [j|j]; cbn; cbn in OB, SRC; destruct OB as [L B];
      (split; [rewrite arr_len_set; exact L|]);
      intros k Hk; rewrite arr_get_set; unfold arr_inb; rewrite L;
      (destruct (Z.eqb_spec o k); cbn [andb]; [| apply B; exact Hk]);
      (destruct ((0 <=? o) && (o <? ON)); [| apply B; exact Hk]); [apply Hw; lia | apply B; lia].
  - destruct f as [i o h b l d op fr ob]. destruct fr as [j|j]; cbn in SRC |- *; lia.
Qed.
