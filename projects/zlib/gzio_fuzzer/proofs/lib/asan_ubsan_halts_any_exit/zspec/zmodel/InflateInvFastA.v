(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/InflateInvFastA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms InflateGarbBase InflateGarbFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.zspec.zmodel Require Import InflateInv InflateInvRun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_InflateInvFastA () := KReplay.lz_vm "##hqI:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit5zspec6zmodel;InflateFast3ffs00I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s]+7Numbers7BinNums1Z01C!u+}5f_len!ti>t!sB<3pow!u-@2!sD=8positive!sKI3!tS<6to_na!ts>div!t0G1!x#29Datatypes3nat!x'>6moduloI!v#?!sd==mod_pos_boundK!yS72eq!tl4!s@,0C4!t%&9micromega;ZifyClasses7rew_iff!u6=of!v_Amax!t2B5mkrelC!tq77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3Dapp!sK68ZifyInst@!u@%_!y$%_eq!tC>9is_nonneg!uo<8max_spec!wB9or!wB89SatDivModCZ_mod!t4&!t;C>pow!xv$!sN%!tA84True!yb>:pow!t6'!tgBdiv!tgJ7div_mod!xL83no!yO>add!yl>ul!{{Aneg!{{%!sM+5!x]%PreOmega1Z;div_0_r_ext!sL>mod!sL'K!~C;4list01I!vV5:ZM!zM,!tv$Proof!#883!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'!zf7!su%5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA1!sF<6option02!uQF5!t[I3!uME2!wn<8B!t<&C!z_@CZ!sT$Checker_sou!xK?bool00K!sFA1!t@A=!t@0C!{;<4fin!#3J88eq_ind_r!|>@!yzG7!wOI!#<:85Fals!#6\5!#9&$Z2Nat2id!#5}@pos!#C0}8fset_len!t2r?!t2&InvFastA3cpn!wp23Nat3mul!yB<3nat!#CP-!sE7!#FD~9copy_tai!#?l86!yz%!uL7add!#?_A;!#Ax%_rev!sQB6mkapp2!#:&+!y;$8PeanoNa!t?,!#ACA!sI/!si7!#<&5!si3!#<M><eq_decidab!#K?-!#:d7!#5W6!#;X:2!}6D5Psatz06!sOK5!sOK7!sOK!trL4!#7U=3Pol!#93-!#Ih53!vVN1!#5P?3!#5PE6!sJF!#9vE!sIF5!#SG~ffx00!#8s;transC5!w;+!w3&6IntDef!#Op+!sf77f_equal!#69~stA7cpn!}t$!t5~stA;cpn_!#8[&;!t9~tA5Loops<!#6]'_eq!uS~astA=f_le!uU,!z,};!uK$while3!vd~!vd,>!t?-_eq!|{E7!#3i=N02!u'~!u',6cps_ok!#W@73and!#=ms!tU'GarbFast<!vT-G!t:~Fast:!{N+G!v{~!v{,?!uR/_ok!tC~!tC,9!x@%_le!#G/2Peano2l!#G+;Nat2Z6inj_le!ty~!ty,=!wV,!v<~!v<0>!v<&!#6]~!#6]4!tB&hift".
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
    ltac2:(KReplay.run1z (kr_t_InflateInvFastA ()) [] "#$gpp%1p%2p%3p%4p'2g0000S10g001QS11g001lS12g002HS13g002fS14f0O1O2g004GS15Q!s7%g004cg005@S16g005^S17g006CS18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2!t7$6hS1?g007HS1@Q14f1O1Q!t5$7eS1A!sl+BO2!tX$8JS1Cg008iS1DQ14f2O1Q1B!sr$9IS1Eg009gS1FQ14f3!sB&Q15Q13!s1$S1GQ11Q12!s7$!sh$4!sL&S1H!sQ&H!s6$O2pB1000g00:NS1IQ1CQ1?Q!tu%!s[,JO1S1K!tO$:hS1LQ1Cf2Q1KO3S1MeQ1Mg00;BS1NQ!sB%3!sk,5!sk+OO1S1PO3!sJ$Eg00;iS1Qf3!uj$<IS1R!t~$OO2O3S1Sg00<fS1T!ta$E!t#%O1Q1Q!sf%O1!s?$Cg00=K!s9%Q1Q!vy%Q!xR$!t7%Cf1f0O3g00=h!s1$2O3i201ypB0120i211x!s1$1S1Uf3Q!t`%Q1I!sw&3O1O2Q1P!s5$RQ13f0O2!sW'VQ1O!u5$>KS1W!sI$!t{%E!uw$Ef0!sP%!u+$Vg00?0S1XQ1O!s%$!t1%OO2O<O<f0O4Q!ul$?]S1Y!wC%!x0%Qf4!zq&@BS1Z!s:$!vz$7!vz+[!sE%dS1\!xi$!xz%[O2!v8'R!s7'S1]Q1[O3O2!y:'[Q13!sO,]Q13O3O2O2!s['!t9$8!t9+^O2!x,%A>S1_Q14f9!zA+!t~%!s8$!s5,!s\$`!zM0;!sX&!z='!zC+AoQ19Q!|M%a!u='9!sr,=!{O,>!sc1S1b!sK'9O2S1cg00BWS1dg00C3!s|%f1O3pB0000i222Ha!wc$2S1eQ1cQ1d!sf'!t$/!sF$fg00CWS1gQ14f<!ud4<!ud%!uY+!vO$>!vO+h!u\4DHS1iQ14f=!~7,DiS1j!wK'B!wK$S1kO1S1l!s<'!s{$g00EBS1mg00E_S1n!sS$hO2!vx&!tE'O2O3!t>%Q!#3-$!s?'Q!~{5?!ty+oO2S1p!w$$o!~~3F<S1q!sU/!sM$!tx$2S1r!z5'B!s{&@!s{+s!vJ&s!sQ$!sx/cS1t!sR/Q1k!ub'!vb$A!s>+3!uD'g00GIS1u!sE1!s]+!tI$B!tI+v!s5&!v&,@!sG/!sY,C!sY+w!s;$!v?+4fDO1O2S1x!uT$!s5$!y8$!sJ+f!sE$yQ12f1!z:$O2S1zfC!sh,F!sh%{!sh&G!sh&S1|f;!#4_$!yQ&f6!v<'S1}f?!#8F$}!||%GoS1~g00HOS2!#:O$I;S21Q!s3'[S22Q1E!t\$23g00J9S24Q1E!sE$JWS25g00K;S26!s;'KfS27g00LES28Q28g00LeS29Q25Q!sL&Q27Q!sB$Q29g00MES2:!sB;iS2;!tz%NTS2<!vf$3O2S2=g00O7S2>Q!s<&BO2S2?O4g00O^S2@O7S2Ag00P>S2BQ28!tl$P`S2C!t:7Q!tQ9Q!tL$Q!t<$QDS2Dg00QkS2!#74$8O2S2FO4Q!t<%G!skBFQ2>Q2?!sV&O7O8Q!th&Q!tc;!syFD!uw'9O2S2H!t+-g00RN!sd,!sF$Ig00S0S2Jf0f2Q1!s5$bS2Kg00TBS2LO2S2MQ1LQ!s9%bf0f2O2Q2LO3dg00UN!wH%f1O3S2NO4S2Oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB01!tj$!#3C&yQ15f!#7i0Q1z!#63,6f0f7fGO2i277__arith!sz$7i286__sat4!s6$8i29!s6%1!s6$9i2:2H7!t@$:i2;2H6!s2$;!#=R$n20010!s#$12!s/&i2<1r!sc$<i2=2q0!s2$=i2>2H5!s2$>i2?2H!t?%?i2@2H3!s2$@i2A2H2!s2$Ai2B2H!tS%B!tY'C!ti%!sH%Ci2D!s6%!sd%D!u7'E2z!tB%Ei2F2H!s2%Fi2G4cst!th%Gi2H6heq_!tl&Hi2I5!s6$!s5$Ii2J1H!s1$J!#3_+0O2S2PQ12f0!#3_%g00UmS2Q!wQ$J!s+$!#8i&5O1Q1mQ1nQ1Bf0!#8^'!#B]'2R!#A0$K1z!vo$KQ!#9y$!#Ck$Q!#=`$!#Cx'2S!#4m+4!#:}1!s~$6O!xm1!#4e%2TQ1aQ1bQ1eQ1f!t1&!#@5'2UQ!#:l-8!u%-Q!#?>$DQ!#?R,!#:b+S2V!#:e%!#?n'2W!#:h5!#?p&S2X!#:>$2X!tt0S2YQ!#:c$!sP,ZQ!#:[4:!sD+[!#:[$2[!#:[/S2\Q!#:Y$!sP,]!#:\2!#@s&!#:\,S2^Q!#:Z$!sC'S2_!#:]2!#?G+!#?A$!sb+`!t#&!sG'S2a!s\,!#?1&S2bQ!#:`1>O1O2S2c!#9v%>O!#9v%2dQ1lf=!sO,@!sO%e!sO&A!sO+ff=!#:G05!v$,gQ1~Q20O1Q!#:++VKS2h!#4z%!#9z'ViS2i!#7wU?g00WMS2jQ2=!#61&6S2kQ2IQ2O!|C$!}G%!~?%5Q1kg00X4S2l!tr'mf!},%7!~#%!{g$>!s+$?!#3^<!sR$<i2L1!}[%L!s+$@!s+$A!s+$!#3-$F!}n%i2M!~|%!s_%M!s+$9!t?%O3Q1QQ1K!u~$XQQ1Jg00XoQ!}6,2SQ!|J22UQ2VQ2WQ2YQ2ZQ2\Q2]Q2^Q2_Q2`Q!xi%!xZ+2cQ2!#F>'4f?O1O2f=Q2eQ!x&+2g!sR$!wr1Q23!wh'!#>49Q2G!#;A+GO8!w<;!#8r+2PQ1y!#8Z0Q!#Ao$f3O2!wN[!wIG!w?5!vvjG!vj6!vg3!{V1Q2A!z^=G!zM]!u}YO4O2O6!#6x+4!#6x/Qf2!yF$1O2O3Q2QQ10g00YPS2ng00[4S2op,1xg00\WS2pg00\nS2qQ!s%$g00]MS2rO1O1S2sO1S2tf3O2S2uf5O3S2vf2O2S2wQ10!tO$0g00]lS2xp,1xf0O2Q2nQ!t0%Q1?Q!#9R$O1f6O3S2y!sq%zO3i2N1f!vB$N!tq%!sZ,f2O1Q2wO3S2{!t4+f0Q2zO3!sX%S2|!s['n!s^3vO3S2}!#Aq$|g00_!t'-g00_mS2~Q2u!sV&O2f5O3!t4+Q2nf0f3O2!t;-!#U/$!sw$!w7$f2f2O3!s<$0f6!s<&0f6f6!s<&!#7i&!#;n'30!sb+4Q30O3S31eQ3!#W<$!#Z?$^O1S3!t1'Cf6Q32O3S33eQ33g00`D!s?%Q2~Q2pQ2tf7O2S34Q1?!v}$2S35!w4&9!x$$36!#Z7&!y/07!sR%7!#XI%6O2S38O2S39!#Ut&!#UC%S3:O3Q!#ZL?UQ35Q39g00`oS3;!#Z]$!#Y#,Eg00aU!sY$!s%%mg00b5Q34Q37Q!sW:bX!sW-ng00c8Q2t!u4$!vx%BO2f7!uA&!#Zt+!uN&<OB!v0&Q38Q!#Z`DQ1Xf6f6!xP&!v+$=O<OBQ36Q3:!sgI!vQ&!s,+!ta%!ve&O<O<Q!#_,'7!#_,+!#@>'3>O1S3?!wt,!uP&!wT$3>O2S3@O3S3A!wSB!v3,3<Q3?Q1VQ3>O1!u:J3>Q3>!u2&3>!#]X,3AQ1Y!#C+$!#:'$Qf8!#Dn$!#]N$4f;!s5%!#]>-!s;+!uH%R!s;/S3B!s2'!#]J,!#Aw%!#]N+3B!#]N3!#Z7'E!tK%f:!tF1f:O2S3C!tD/!s9%Df:!t:,f:!t50D!t52f;!t0-!wr&!#YF'3E!u`2!s7%!u\-3EO2S3FQ3E!uT-3E!tA0F!#_x8!#YW'3G!tQ&_Q!#Xc/!#>K&A!#I61w!#I&0!#I#0gQ!#X2&!sj$x!#]m2F!tD+H!sm3iQ14fE!sa+!#I_,!s[$!#3\&3HO!#I_&!ss'!#]C3!s?'!#IY5G!tO+IO2Q15Q3I!sj&!sh'q!sM/!#IS5H!sh+J!vE%3J!#IS/!#IP%!sM'!#IM2I!s>+!#IM'!#IJ%I!sX5!t?$J!s>+!s2$!#\{1!sD,!sV'K!s8/!#I>,L!x7%5!s2&!#\u%!#7Z3KO1O2f>O2f@O3fK!sf,N!sf-O!sf&!#\p&!#\]+g00c[S3KQ1QfPO1f7O!{&%!#3t&!s:%3S3LQ1jQ3!tc$S3MeQ3Mp-0p-0Q!#3@%!s%3g00dAS3NQ20g00daS3Og00eMS3P!sD%f6S3Q!s1&_!sZ$!wl$Rg00gHS3SQ1EQ!#?]&!s%4tO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O2S3\O3S3]Q!tG'h1S3^!s1&ZS3_!s1%i;S3`!#qS$2S3aQ!tO%3YO2S3bO3!sd%!s<&2sO2S3cQ!ts,r!s]%dO3S3eO3O3g00iYS3fO2S3gQ!u}$Q!s/cO!tS'Q!s+$R!tN,3[!tN%h!tw,^!s+$!u>+ZO2S3iO3Q!tm%Q!th%j!t%'!s/b!th+\!tq4bO3S3k!td1!x]$3`Q!#ud'O2S3l!ty'XO2S3mO3S3n!w<03UO2S3o!sq1!s\'2tO2S3pO3S3q!uy4cO3S3r!s7-!wn$sO3S3tO3!s$'!v2&u!uK'u!uT4h!s/'mQ3p!sY-v!sP'!s/>!sk+!v&+!uT2WO2S3w!s:'!u]+qQ3s!tp'S3x!tB+y!t#'y!t04!{Q&Q3bQ!uV%!sY&z!sP'!s/b!v@>w!wB4!uS%VO2S3{O3S3|!ul1TO2S3}!s:'d!x<'rO2S3~!ul&40!u9'41!t@4!z0+{!tI4}O3S42!s='r!s/'sQ3~O3S4!vs'44!t,&!t&4!sy'42Q4!y9-45!sP,40!s:&6!wV4!w_/x!sL&7!s:&!s/,!s^'!s{/!tM&iQ!ti3!uv6!y\+!vw+!vl+qQ!va'!uW;!}\+m!#3?+!uk-!sL3pO3!sy4!#Rx%!s;'!s${!#\],jES48!tp$!s+-!#ou$8O2f4!#TK&O4f2!s>&6O2O4f1!sR05O2f3!s2&7O2O4O4!#XkAg00jcS49!#]lUFQ2jQ!#n[%;O2S4:!#n[&4;Q!#^f94;O6O7!#Z,+!#ZO9!s=:A!#o%C!#pf@Q2D!u#'7!#7O/4<!u1&g00kGS4=!sm7f:O6!#pV0!u4Qk!s_,!tu@!to%:O2S4>Q2jg00kkS4?!#=i$lNS4@!sM$?Q4:O3Q4<O3!#b2&!tiD!xV;!vlZ>Q!xb+!uJHA!w;1AQ2j!sh,O7!tV;!wU:;O6!tDA!t/%!#eI+7!z8E!v?t!up,7!up-B!vTO!s_&2S4C!vO$B!vOD!v4AB!{m$=!tQH!tA%!va~!vaF4>!yzR!vL&D!vL$>!vLb>!vLOD!vLT!#6aE4A!tK+!sr^4B!sr$<!srh>!sr$?!s2$!#4<&2FO3S4EQ4B!#4?'!#5GH!sn&EQ4CO3!t#$D!#5#'!s$3!#l&@i2O4__x!$:;$Oi2P4__x!#cZ$Pi2Q4__x4!s4$Qi2R4__x!s^%Ri2S4__x!#}>$Si2T4__x!#}X$Ti2U4__x8!s4$Ui2V4__p!$#6$Vi2W4__p!t>%W!#PJ@!#Q8'f0f7O3S4FQ4FQ!#r?&!#V#0f7O2f:!#T|'2m!s`&6!#{f+:O2f8!#Vt-\Q11Q!#[R&f9!#[G'f<!s9'!#Y{,!#\1,8O2S4G!sJ&5f8!#[~,8!$-|$4H!sD'!sh3!s^+7!s^,!sT+7!sT-!u4%f<!#a&&f;!s2/!uL,8O2f<O2!#fG3f9!v/%f;!ug'!s+V126!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wf0Q12!v^%2Q15f8Q1BO2f9fCf8fQQ14fTO1fGfEQ1QfRO1f1f=f>fDfFfHfJfLfOOC!#p<$i2X2H!#o8$Xi2Y!#vl$6!s6$Y!s+$Di2Z2H!z'%Z!s+$:!$+e>[2r!#pd$[!s+$=!s+$;!s+$>!s+$?!s+$!#pv$!#pd$!$'z'\!tL%!$,6$\!tR%i2]2z!#u7$]!s+$Ai2^2z!$,&$^!s+$!#q^$E!s+$!#qd$G!s+$HO!}A%Ii2_5heq_!$+e$_!x8$!#l4,5O2Q1?!$&q$S4I!#l1%7O1O1S4JO3!$2E$m1S4Kp,1x!yT%!s2%!s6$3S4LQ4L!s}3!{,$MQ1?!#j7$!s}&:O1!$G,'0f;f;O3g00nRS4N!#q6,!sk+:O2g00o0S4O!#m&%4P!zg$!sO&4OQ!#ej%1S4Qf<O3S4RQ4Rg00oRS4SQ10Q1!z%%!t-$!s5-f0f=O1i2`2!#hY%`!s{+PO2S4T!s5+QO2S4UQ!tp%!st+4T!s%$UQ4SQ1C!sA/i2a1n!s1$aS4V!s[1Vf0!uT,;O2Q4O!v2$2O1!tS0O1!s/,1IQ4V!s5+O2O6!tB5!sT,4PQ4Qf1O6O6!sO&!um$4Uf<f<!#s8%<O2O6O!#6\$B!s+$F!s+$Jf0O!yq%!s08!w|%!wk44!yW%3O1O2f6O3Q2y!xP'!vb+If7!w|-Jf7O3!#3u'5f5O3!v}&!#vJ+2~Q34Q4O!#sb$f9O3S4Wf6!#x&/!xm%9O1O1!sG%Xf6O2S4YQ4Y!uq$EQ10i2b1v!vD$b!v&$E!vS'bf0f7!w>,nQ4WO1S4Z!s1$XO1S4[!td$!sW,Q4Z!s%$[!vv'!sA,!wM%S4\!sV1\f!vN/4MQ4O!{v%f:O3!tJ/2n!xV$\Q2n!xP+!t/0!to%Q4X!xJ0E!xJ$[f6f6Q3=!xC+!x=>Q2}g00o!tb&!#yz&f5O4O6Q2{g011Vp!#zk/f2!sB%!~M$Q2wO2g013AQ2wf2f1g0153!sL%!sN$g016`p,1xf5!sO$8Gf5f3f2f1f0!#r<%2R!#9y'2Q2R!#zQ%!$U<,!$7p'1S4]!sR&Cf4Q4]O3!#ty+!#yd$[O1S4^!#tj-5O1Q1]O3S4_!#t_B5!sV+I!sc,O2Q4^Q1]!#vzJ[!s%$!sg%[!#tf,4_Q1Y!uB%!#tf&!{2$!#r7%3>!#>70!s7&!u<$3@Q3>!#qu->!#qu/@!#qu8!$8G&O!#lU$!#q:-_Q!$76,!#l,+=O!#q~&p!#=2-!#qj%!$N^'2c!#qj+3G!#q[7!$N@+!#q[,@O!#q[-GO2Q1s!#qO3!$N$+!#qO3!#t#&S4`O2Q15Q4`!uW&!sh'q!sM/!#qO0v!u_&v!#q@6!$N,+!#q@0!$N3&!#q@4CO!#q@8!#u/+!$NV$!#q@0!sD,!sV'EO!#q@0!$NA&FO!#q4&|fEf9!$:z04!$:z'4af;!}N$4aQ!#p_$H!}t$!#p_0!s:%3S4bQ1jQ4bO!#zS&!$6iT!#L}B>g01:!s4%Hg01:^Q1<O1!#K8'S4c!#K;'4c!#JN%!$J]$2MQ2N!#@3%!$7^915f0!v4&5f1!$XU2!$7l%LO1!v?%!$4m':!s+$!#Ci$9!$4g;!#C%-!#Bu-!$4m-!#C%$9!sv-!#C5%!s+$!#BS5!s+$I!s+$_O6O6i2c2H!$=C$ci2d2H!#Bd$d!s+$!$69%i2e2Hl!ul$e!s+$No").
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
    ltac2:(KReplay.run1z (kr_t_InflateInvFastA ()) [] "#%;Wp%1p%2p%3p%4p%5p'2g0000S10g001QS11g001lS12g002HS13g002fS14f0O1O2g004GS15Q!s7%g004cg005@S16g005^S17g006CS18O1O1S19Q16Q17!s%1!sB&:O1S1;!s2%<O1S1=O2S1>O2O2g01;<S1?f1g006hS1@Q14f1O1O1O2Q1@g007HS1AQ14f2O1Q!tM$7eS1B!t++CO2!tp$8JS1Dg008iS1EQ14f3O1Q1C!uC$9IS1Fg009gS1GQ14f4!sB&Q15Q13!s1$S1HQ11Q12!s7$!sh$5!sL&S1I!sQ&I!s6$O2pB1000g00:NS1JQ1DQ1@Q!tu%!s[,KO1S1L!tO$:hS1MQ1Df2Q1LO3S1NeQ1Ng00;BS1OQ!sB%3!sk,6!sk+PO1S1QO3!sJ$Fg00;iS1Rf3!uj$<IS1S!t~$PO2O3S1Tg00<fS1U!ta$F!t#%O1Q1R!sf%O1!s?$Dg00=K!s9%Q1Rf1!sI$!xj$!t7%Df1f0O3g00=h!s1$2O3i201ypB0120i211x!s1$1S1Vf3Q!t`%Q1J!sw&3!x-%Q!s5$SQ13f0O2!sW'WQ1P!u5$>KS1X!sI$!t{%F!uw$Ff0!sP%!u+$Wg00?0S1YQ1P!s%$!t1%PO2O<O<f0O4Q!ul$?]S1Z!xF%!x0%Rf4!{1&@BS1[!s:$!vz$8!vz+\!sE%dS1]!xi$!xz%\O2!v8'S!s7'S1^Q1\O3O2!y:'\Q13!sO,^Q13O3O2O2!s['!t9$9!t9+_O2S1`!x0%A>S1aQ14f:!zD+!u%%!s8$!s5,!s_$b!zP0<!sX&!z@'!zF+AoQ19Q!|h%c!u@'9!sr,=!{R,>!sc1S1d!sK'9O2S1eg00BWS1fg00C3!s|%f1O3pB0000i222Ha!wf$2S1gQ1eQ1f!sf'!t$/!sF$hg00CWS1iQ14f=!ud4=!ud%!uY+!vR$?!vR+j!u\4DHS1kQ14f>!~:,DiS1l!wN'C!wN$S1mO1S1n!s<'!s{$g00EBS1og00E_S1p!sS$jO2!vx&!tE'O2O3!t>%Q!#31$!s?'Q!~~5@!ty+q!v}&q!~~3F<S1r!sR/!sM$!tu$2S1s!z5'C!sx&A!sx+t!vG&t!sQ$!sx/cS1u!sR/Q1m!u_'!v_$B!s>+3!uA'g00GIS1v!sE1!s]+!tI$C!s>+!s2$!u|,A!sD1!sV'D!ty+w!s;$!v9+4fEO1O2S1x!uQ$!s5$!y2$!sJ+f!sE$yQ12f1!z4$O2S1zfD!sh,G!y0%!se$H!se&f;!#4V$!yE&f6O2S1{!{''|f?!#8p$|!|s%GoS1}g00HOS1~!xl$I;S20Q!s3'[S21Q1F!tY$22g00J9S23Q1F!sE$JWS24g00K;S25!s;'KfS26g00LES27Q27g00LeS28Q24Q!sL&Q26Q!sB$Q28g00MES29!sB;iS2:!tz%NTS2;!vc$3O2S2<g00O7S2=Q!s<&CO2S2>O4g00O^S2?O7S2@g00P>S2AQ27!tl$P`S2B!t:7Q!tQ9Q!tL$Q!t<$QDS2Cg00QkS2!#71$8O2S2EO4Q!t<%F!skBEQ2=Q2>!sV&O7O8Q!th&Q!tc;!syFC!uw'9O2S2G!t+-g00RN!sd,!t|$Hg00S0S2If0f2Q1Jg00SbS2Jg00TBS2KO2S2LQ1MQ!s9%bf0f2O2Q2KO3dg00UN!wH%f1O3S2MO4S2Ni234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126!su$!#3:$yQ15f!#7`0Q1z!#6&,6f0f7fGO2i277__arith!sz$7i286__sat4!s6$8i29!s6%1!s6$9i2:2H7!t@$:i2;2H6!s2$;!#=L$n20010!s#$12!s/&i2<1r!sc$<i2=2q0!s2$=i2>2H5!s2$>i2?2H!t?%?i2@2H3!s2$@i2A2H2!s2$Ai2B2H!tS%B!tY'C!ti%!sH%Ci2D!s6%!sd%D!u7'E2z!tB%Ei2F2H!s2%Fi2G4cst!th%Gi2H6heq_!tl&Hi2I5!s6$!s5$Ii2J1H!s1$J!#3\+0O2S2OQ12f0!#3\%g00UmS2P!wQ$K!s+$!#8`&6O1Q1oQ1pQ1Cf0!#8U'!#BW'2Q!#A&$K1z!vo$KQ!#9p$!#Ce$Q!#=W$!#Cr'2R!#4j+5!#:t1!s~$7!sP+S!#<m12TQ1cQ1dQ1gQ1h!t4&!#@2'2UQ!#:f-9!u+-Q1_!u,+!#?O&!#:\+S2V!#:_%!#?k'2W!#:b5!#?j&S2X!#6p$2X!zf0S2YQ!#:`$!sP,ZQ!#:X4;!sD+[!#:X$2[!#:X/S2\Q!#:V$!sP,]!#:Y2!#@m&!#:Y,S2^Q!#:W$!sC'S2_!#:Z2!#?A+!#?;$!sb+`!t#&!sG'S2a!s\,!#?'&S2bQ!#:`1?O1O2S2!#B$$!#>B%>O2S2dQ1nf>!sO,A!sO%e!sO&B!sO+ff=!#:M05!v$,gQ1}Q1~O1Q!#:/+VKS2h!#4}%!#9}'ViS2i!#7zU>g00WMS2jQ2<!#64&6S2kQ2HQ2N!|F$!}J%!~B%5Q1mg00X4S2l!tr'mf!}0%7!~&%!{j$>!s+$?!#3a<!sR$<i2L1!}^%L!s+$@!s+$A!s+$!#31$F!}q%i2M!#3#$!s_%M!s+$9!t?%O3Q1RQ1L!u~$XQQ1Kg00XoQ!}9,2RQ!|J22UQ2VQ2WQ2YQ2ZQ2\Q2]Q2^Q2_Q2`Q!xi%!xZ+2cQ2!#Fx'4f@!x7%nf>Q2eQ!x,+2g!sU$!wu1Q22!wk'!#>:9Q2F!#;G+FO8!w?;!#8x+2OQ1y!#8`0Q!#Ar$f3O2!wQ[!wLG!wB5!vyjH!vj6!vg3!{Y1Q2@!za=H!zP]!u}YO4O2O6!#6{+5!#6{/Rf2O1O2f1O2O3!#QM%2QO!#Oy%f2Q2QO3S2oeQ2oQ!#Uz1!#8\&O1S2p!sY&Df4Q2pO3S2qeQ2qg00`DS2r!sB%!sa$4f!#XA$2sg00_mS2tg00\WS2ug00\nS2vQ!s%$g00]MS2w!sS%xO1S2yf5O2S2zQ1@!#Ru$S2{!#VR&!#Qh&!t,%2S2|!u\05!s;%}!#Tv%4O2S2~O2S30O3Q!#Vg?VQ2sQ2|Q!#U:DQ1Y!tN&!s,+!#U=$!tb&O<Q2{Q30g00`oS3!#Wk%!sy-Fg00aUS32!sv$!s%%og00b5S33Q2zQ2}Q!s]:bXS34!s]-pg00c8S35Q2y!uy$!tX%CO2S36f5!v1&!#X9+!v>%37OB!v{&Q2~!uiIf4f4!sn%f4O2O<OBO<Q!#[T'5!s\$\O1S38O3S39!wt'!tN&^O3S3:!wHB!t~,37Q38!tF$\O1!wYK\!s%$!u`%\!#Yh,3:Q1Z!#Ab$!#6>$Rf6!#A+$[!#NX%Q!#YI,!s6%!z%,f6O2S3;f6!#YF+f6!#YE-3;!#YE1f7O!#Q0$!#Ze$4f<!w;%<!t5/!s>+!{=3!sS&=!s2'!#Zd,!#?<%!tI-=!tI+S3>!sj,=!sj%?!tT-!~$$!#?&'3@!uk1Q!s7%!tX-3@O2S3AQ3@!tP-3@!tL0A!#\63j!up&aQ!#VC-2n!#E72!#U,&!#E40!#E10iQ!#Tx/!#;A&CO!#Y}5E!uO+B!sy3kQ!#UU,!#Eu/!s[$!#3B&3BO!#Eu&!ss'!#YS3!s?'!#Eo5F!tO+!s'$DQ15Q3C!uZ0!#Eo%!sP'!#El5G!sk+E!uh%3E!#El/!#Ei%!sM'!#Ef2H!s>+!#Ef'!#Ec%H!sX5!t?$I!t?+F!s5&!#Y?1!sG'!sY,J!s8/!#EZ,KO!#XR+KO!#Y9&MQ1Ff>!#7H/IO1O2f@O2O3fJ!sf,M!zq%G!si&N!si&S3H!#Y@&!#Y&+g00c[S3IQ1RfNO1!|~%]!#3x+!s:%3S3JQ1lQ3J!t%%KeQ3Kp-0p-0Q!#3O%!s%3g00dAS3LQ1~g00daS3Mg00eMS3N!sD%f6S3O!s1&_!sZ$!v\$Pg00gHS3QQ1FQ!#:w&!s%4yO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO2S3ZO3S3[Q!tG'h1S3\!s1&ZS3]!s1%i;S3^!#mr$2S3_Q!tO%3WO2S3`O3!sd%!s<&2xO2S3aQ!ts,w!s]%bO3S3cO3O3g00iYS3dO2S3eQ!u}$Q!s/cM!tS'O!s+$P!tN,3YO1S3fO2S3gO3S3h!sP'\!s+$!uD+XO2S3iO3Q!ts%Q!tn%j!t/'!s/b!tn+Z!tw4`O3S3k!td1]!s+$^Q!#r1'O2S3l!ty'VO2S3mO3S3n!wB03UO2S3o!sq1!s\'2yO2S3pO3S3q!uy4aO3S3r!s7-!wt$sO3S3tO3!s$'!v2&u!uK'u!uT4!u=+!tg+o!tp1SO2S3v!s:'qQ3s!t''S3w!t0+x!t#F!sv%TO2S3y!s:'v!xJ:RO2S3zO3S3{!tI-!v5%wO2S3|!tP%}!tY'~!tY'40!tY4g!s/'mQ3p!v5,41!sP&!s/>!sk,!}%&Q3`Q!w$%!sk&2!sY'!s/a!wj6!vr'!uH6!v^+!v<+bQ!v1&4!ti,4!s^4!w++yO3S45!s='z!s/'s!sl$S46!uW-7!sl4!{x'!sg6rQ!sb%O3S48!si&!u4=vQ4!ze-49!ug'9!sY4iQ!su3!tf+!u]0~!t@3w!tQ9!~&+mO3S4:!uG=!sO+pO3!w%&!u$+!s|4n!uX-}!sM,!#P=%!sb'!s${!#Y},jES4;!uH$!s+-!#m@$8O2f4!#Qh&O4f2!s>&6O2O4f1!sR05O2f3!s2&7O2O4O4S4<!#V3Ag00jcS4=!#[7U!#I?$!$&Q%2S4>Q2j!s<';O2S4?!#l9&4@Q!#\A94@O6O7!#W]+!#X#9!s=:@!#l_C!#nD@Q2C!u=-!#8Z,4A!u1&g00kGS4!t+8f:O6S4C!#n70!u7Qk!s_,!w1F:O2S4DQ2jg00kkS4E!#>}$lNS4F!sM$>Q4?O3S4GQ4AO3!#_k&!tlD!xl;!vrZ=Q!xh-H!uPHB!wD1IQ2j!sk,O7!tY;!w^:;O6S4J!tGA!t2%!#c0'S4K!t7%!vH~!vH8D!tO+L!#tJDj!sV,!v3=!umAD!{Z$!um'!tAG!#fL+!v?~!v?<!y7,7!y7-M!u6I!sb+!#4P%N!va$M!vabM!vaN!tA%!vaP!svA>!u9$I!tK+!sr_M!sr$A!srhD!sr$E!s2$!#4;'>O3S4OQ4M!#4;'!#5FIE!st-OQ4N!#4{,!s$3!#i\@i2N4__x!$7m$Ni2O4__x3!s4$Oi2P4__x4!s4$Pi2Q4__x!s^%Qi2R4__x!#zv$Ri2S4__x!#{8$Si2T4__x8!s4$Ti2U4__p!#|n$Ui2V4__p!t>%V!#Q]@!#RK'f!#RF$4PQ4PQ!#ot&!#WF0f7O2f:!#V@'2!#UW%f6!#yF+:O2S4Qf8!#X>-!#^N,!sE$!#`5%f9f:!#[V%f<!s9'!#[L,!s]-7O2S4S!sJ&4f7!#^},7!#\4,f4!se99!sG+7f9!sb-!t<$2S4T!sD'!se-!sU&<O3S4U!s5&;!s5%V!s5'!um,9O2f<O2O3S4W!uA,oQ4Qf;!v%,!s+V126!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vf0Q4TQ15f8!#VV$4Xf9fCf8fOQ14fSO1fGQ1RfPO1fEf1f=f>fDfFfHfJfLfMOC!#n/$i2W2H!#m'$Wi2X!#tb$6!s6$X!s+$Di2Y2H!zD%Y!s+$:!$&^>Z2r!#nW$Z!s+$=!s+$;!s+$>!s+$?!s+$!#ni$!#nW$!$%s'[!tL%!$'/$[!tR%i2\2z!#s&$\!s+$Ai2]2z!$&{$]!s+$!#oQ$E!s+$!#oW$G!s+$HO!}Z%Ii2^5heq_!$&^$^!x,$!#n5&6O1O1Q2tQ2uQ2yf!yQ$@!#oe$O3g01<hQ!$/}%1=Cp,1xp,2ONf7O3Q2K!#m}$!sC$>oS4Y!sF+g016`p,1x!{?%Z!sT&g01@Yf7f4f3f2f!#k/&2SO2S4[!yl&3Q2SO3S4!#hk$DQ38O2S4]Q39!#j^+6!u3$_O1S4^O3S4_Q!#]d'6O1Q1`O3S4`!#j^B6!sV+J!sc,O2S4aQ4^Q1`!#jhJ_!s%$!sj%_O2O<S4b!#jk%4`!u'+!w6&:O1O1S4c!w9,!v@$dQ1@!tM'eO3S4f!uI'!#ht&:!sC%g!#aU/7!s;%hQ3;O2S4iO3S4j!#qpB4cQ4g!#qpL:O1!s,+!#qp&!t[$O<S4kQ4eQ4i!#q77Q!#qi0Q33Q4dQ4h!sS:!#q_/Q!#qZ'36f7!ua&!wo,!un$OBS4l!vV&Q3;!#qOI6f6!#qO%6!u9%mOBO<f3O4Q4jQ1Z!#tQ$!#oa&!#@`%n!#od%8!#6v18O!#od0!zj$of8!#7%,8!#ls-4o!#od29O!#od0>O1!t21!s;-!y#1!s;$S4p!s2'!#oa/>O!#oa/4p!#n;3!$//%!tK-AQ!$F6-4qO2S4r!tY04q!tU2!sK%sQ4q!tM-4q!tI0s!#q++4t!$Lq/!$E|&O2S4u!s{$!#o8-aQ!#nI/!#iq&D!u+%bQ3D!#9@-!#oh%!#oA'4vQ1x!#o_2!#mI'4w!$6h14x!#ob%F!sI+y!#oe/!sa$!}0'4wO2Q3E!$6P,4z!#o\%!t1,{!#o_5!#mq&S4|O2Q15Q4|!ux&!sn'}!#o_%!sP,~!#ob/3F!v'%3F!#oS/S5!#oV&!#nd'51!#oY2!#nL+!$6A+52!#o\%!sC'S53!#o_2K!s^+!#nx$!sb+4!t#&!sG'S55!s\,L!s;+!$@}$1Q!#nn'MO!#nn%57Q3HfLf9!$5f04!uM,8f;f2O1Q58Q!#o%+5O!#o%45O3S59Q1lQ59!{?+!$1RT!#GVB=g01:!#[T$Gg01:^Q1!#yn$!#Pn%5:!#HJ'5:!#G]%!$EL$2LQ2M!#=%%!$2G915f0!#rj%5f1!$S;2!$2U%SO1!v?%!$/V'W!s+$8!s+$D!$/P;!#?wS!s+$!#?m%!s+$!#?g%!s+$!#?a;i2_3En!tA%_!s+$!$Bk$I!s+$^S5;g01BNf7!#;W%7O1O1S5<!#;T%4O2S5=Q4[Q4\eQ4\Q4]Q39eQ39Q2rg01D=S5>!sR&6O2S5?!sn&9!sn%@!#32%!#;h&!#<B$5A!#5M+!y4$S5BO2!#;o+5>Q1RQ12g01DWQ5?Q5A!#:DS!#?5'4aOBQ5@Q5B!#<SL9O1!s,+!#<S&!tw$O<!$+g$4_Q!#@`M!#@Q%WQ1_O1Q!#?u14fQ!#>cG1WQ!#@?&Q!#>#$1oQ4hQ1Wf6O1S5CO2!#>6P!#=D+5CQ!#<f74nQ3<Q3>Q!$&l,f:!~L&1Q!#Mo&!#<&%:O2S5D!#Mz'Q12f:!#9q-5D!#<\2;!~v%4rQ4tQ!#9j%aQ!$XH/!#9^&BO!$%p0w!$&\=4vQ4xQ4yQ4zQ4{Q4}Q4~Q50Q51Q52Q53Q54Q!#5q$!#5b-57!zh0KO!#~%%fL!tT,OO!#~g+PO!$X;0!$W},!#5q$P!#}t5!s:%3S5EQ1lQ5!$Yu$5FeQ5F!#S=$!#SCA!#m:;iO3S5G!s='!#pR'm!#yq0!sf'!#{$'j!s8=!#{C=f!u,%HO3!t?4Z!t?9!t65!t,'!#o?'!#yP+o!s~+!#oS+!#w''{Q3q!#mf,3dO2S5I!#pv&!#uj35H!s_'`!#vW-!u[4!#|0'!#xb3!tR9!s/%qQ3r!#oG1!t_%J!t_'!t85!#~i'i!#wK-!sV<!xC,m!sV6!up+!#v>5!ve,3{!#v2$5KO3S5L!tr&M!sa4mQ5L!u9+N!t1'J!sN4o!v9,!sy%O!td2!sb+!t2-5O!#sp_!#>t'!#r;CQ!#r6WE!#kD/S5P!#qs:5P!#qs~!#qsF!#g/+!#q>~!#q>'!#gg%!#bv$G!#c^-!#psr!#pFB4A!#p1JJ!soG!#lR}!#o>B!#rK%!#o>D!#rK9<O6Q!#qs~!#qs>N!#lrH!#kz$N!uX[=O6!t/G!#m{s!#l;02EO3S5QQ4I!#l;5!#KzY!#n<qM!srh!~B-5QQ4D!#nzQ5QQ2CQ4>!#no;!#nqB!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$Vi2`4__p!#oA$`i2a4__p!#oA$a!#B-G!#nK'0!#Bu$RQ5R!#nK5{!#nD65!#k7%7!#n:3!#n0'8!#n048!#mI2!#m~':!#m~'f>!s9'!sS<6!sS,@!s9'!#md3!#mF+6!#mF&Q4UQ4VQ4WQ12!#mD%!#Gn-!s+V!#mH[!s+$`!s+$af0!#^h%UO!#^h&2fQ!s0%4TQ4Xf9fEfCf8fQ!sL&!#me$RO1!#mc1KfMfOO!#R\$!#T>-!#mU%!y2$!#mOC!sR$!#TP~!#TP,!s+$!#TI%!#m9&!s+$^f5O5O7Q2PQ10g00YPg00[4p,1xQ5=!zn%Sf3O2S5TQ10Q1MQ2JQ!#le,f0!#lW%i2b1f!uj$bg01E9Q5Tf3f2g0153Q!sj%g01FlQ5SQ1@f3O1f3g01H`f7!s6&Q5=g00_QQ1DQ5<Q1DQ1?f8f0O2i2c1n!t&$cf5Q2tQ5=!sZ&O2f0O6O4O4O5Q4Zg018G!#n+,5;O6O6O4i2d2En!uh$di2e2H!$h_$ei2f2H!#p2$!$w|$!$aR%i2g1!$b1$gi2h2Hl!s2$h!uU%o").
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
