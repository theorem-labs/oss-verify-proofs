(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/OverlayLarge.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayTF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayLP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayBlock.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayRows.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayFacts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayTrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayRowsOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import OverlayExcess.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_OverlayLarge () := KReplay.lz_vm "##v3C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1Z<OverlayFacts5ok_TLI47Corelib4Init5Logic2ex00I!tCrIface5ztree00!tE83and!tFm9!tF&TF:tree_facts00K!tH+7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!xGsBlock2fLK!v}19Datatypes4list01I!u{?0C!wHt8zt_kraftC56Stdlib6ZArith6BinInt1Z2le!w`@1!s`>t!{':q!uAm!w#07ob_lenLC!|0w6zt_len!ue<3mul!tGsHuff14lsum!t$k=!t$&Excess4hexL!wQx6zrange!{V<3nat!}g/!sE7!yq=3add!u,x4NSYM!w2sRowsOk4TL_W!zXx3g!t#z4zt_g!#;&w4ok_N!xM=sub!{Wy=tree_e!s2$_LC!#4M68eq_ind_r!wryfib!#8SA2I4!v6&9micromega:ZM!s1';!vK%!t_$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1I!ulA!u@76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr!z<F3Op2!tg8!sp24!sIE1K!w,A!sF=6option!t}8!t323!uHI5!y$<8B!v^&!sH6!|U-CZ!sT$Checker_soundK!#B7:!|u>bool!#H5-!sF81!tZA=!tZ0!sR6!|g&4fin!#=8lRefDeflSafeZ4z!#ADm!#G/+5ffreq!#:0;6to_nat!#9#76!#9#$!#>tx;lsum_!#B'$!#E4w8!t/$ext!x;+5Lists4List2InI!#C%?0!vP=of!vP$!v4x9!v/%_in!zA6;ZifyClasses7rew_iff!sMB9and_morph!sOB!xZ$!suD5mkrel!#?D8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#5HD5!#5HH1!xcz!}Y$_nil!#Eiw5ok_TD!#Jtw2g!s~y9ob!sD&!t,x!#SU%D!#HYx4hexD!y@y4TD!#M$l!t%12W!u&z5WD_le!t&y<!sB&factsI!#8655NoDup!#a44Peano2le00C!#Ag;length!|FyvP!v/y=scount_le_lenI!u2w4osym!#BMC2!}o|syms!t'x6!vZ%!#>724Znat5Nat2Z6inj_le!sH>9is_nonneg!#3bx!#U=/!#6zsHuff17lsum!}hn!x/1!sA%DC:!t'qLarge5!s+$;hexD!wKz!#=F%g!t-~!#5++D_spec!#@$C!#WY%!#PK>3Pol!#Q7?!sG$!#@ly6ffreqD!#5F~t!wU&!uX6!#ZT:3!vvK5!sOK7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Large.
Variable b : oblock.
Variable lbs : Z.
Hypothesis OK : oblock_ok b lbs.
Hypothesis LBS : 1456 <= lbs <= 32768.

Notation lenL := (ob_lenL b).
Notation lenD := (ob_lenD b).
Notation BC := (ob_BC b).
Notation BD := (ob_BD b).
Notation syms := (ob_syms b).

Lemma Hc1_crude : 0 <= ob_Hc1 b <= 4495.
Proof.
  pose proof (ok_Hc1 b lbs OK) as E. pose proof (ok_blc b lbs OK) as [BL _]. pose proof (ok_WB b lbs OK) as WB.
  assert (S1 : 0 <= zsum (fun x => BC x * (BD x + xb_of_bl x)) 0 19 <= 14 * zsum BC 0 19).
  { rewrite <- zsum_scale. split.
    - apply zsum_nonneg. intros x Hx. pose proof (BC_nonneg b lbs OK x ltac:(lia)). pose proof (BD_range b lbs OK x ltac:(lia)).
      assert (0 <= xb_of_bl x <= 7) by (unfold xb_of_bl; destruct (x =? 16); [lia|]; destruct (x =? 17); [lia|]; destruct (x =? 18); lia). nia.
    - apply zsum_mono. intros x Hx. pose proof (BC_nonneg b lbs OK x ltac:(lia)). pose proof (BD_range b lbs OK x ltac:(lia)).
      assert (0 <= xb_of_bl x <= 7) by (unfold xb_of_bl; destruct (x =? 16); [lia|]; destruct (x =? 17); [lia|]; destruct (x =? 18); lia). nia. }
  lia.
Qed.

Lemma exS_split s0 : In s0 syms ->
  exS b s0 <= match s0 with OLit _ => 0 | OPair lc dc => hexL lc (lenL lc) + hexD dc (lenD dc) end.
Proof.
  intros I. pose proof (sym_ok_in b lbs OK s0 I) as SO. unfold exS. destruct s0 as [c|lc dc]; cbn [dcostS]; cbn in SO.
  - pose proof (in_syms_fL b _ I) as U. cbn [keyL] in U. pose proof (lenL_used b lbs OK c ltac:(lia) ltac:(lia)). lia.
  - unfold hexL, hexD.
    replace ((257 <=? lc) && (lc <=? 285)) with true by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
    replace ((0 <=? dc) && (dc <=? 29)) with true by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
    lia.
Qed.

Lemma EX_split : vEX b <= lsum (fun c => hexL c (lenL c) * fL b c) (zrange 0 286) + lsum (fun d => hexD d (lenD d) * gD b d) (zrange 0 30).
Proof.
  unfold vEX. rewrite (lsum_fL_w b lbs (fun c => hexL c (lenL c)) 0 286), (lsum_gD_w b lbs OK (fun d => hexD d (lenD d))).
  replace (existsb (Z.eqb 256) (zrange 0 286)) with true by (symmetry; apply existsb_exists; exists 256; split; [apply zrange_in; lia|reflexivity]).
  replace (hexL 256 (lenL 256)) with 0 by reflexivity. rewrite Z.add_0_r, <- ssum_add.
  apply ssum_le. intros s0 I. pose proof (exS_split s0 I) as X. pose proof (sym_ok_in b lbs OK s0 I) as SO.
  destruct s0 as [c|lc dc]; cbn [keyL]; cbn in SO.
  - replace (existsb (Z.eqb c) (zrange 0 286)) with true by (symmetry; apply existsb_exists; exists c; split; [apply zrange_in; lia|apply Z.eqb_refl]).
    unfold hexL. replace ((257 <=? c) && (c <=? 285)) with false by (symmetry; apply Bool.andb_false_iff; left; apply Z.leb_gt; lia). lia.
  - replace (existsb (Z.eqb lc) (zrange 0 286)) with true by (symmetry; apply existsb_exists; exists lc; split; [apply zrange_in; lia|apply Z.eqb_refl]).
    lia.
Qed.

Lemma EXL_bound : 540000 * lsum (fun c => hexL c (lenL c) * fL b c) (zrange 0 286) <= (NSYM b + 1) * (540 * 1602 + 2000 * 286).
Proof.
  ltac2:(KReplay.run1z (kr_t_OverlayLarge ()) [] "##o8p%1p%2p'2g0000p,1bp,3lbsp,2OKO3g001KS10g001eS11Q11g003BS12g003]S13f0g005<S14g005ZS15g006?S16Q!s%,5!s%%g006dS17O1O1O1S18!s/%!s5'9Q14!s[-!sM+:O1S1;g007IS1<p,1bO1g008aS1=g009AS1>O1O5Q!td$9_S1?f0O1Q1>!s8%;:S1@g00;VS1Af0O2S1Bg00<4S1Cf0Q19O2O2S1Dg00<PS1EQ1>g00<jS1Fp,1bf1O2S1Gg00>GS1Hf2f1O2O3pB1000i201cpB1120!sl%Ii212zLpB0121S1JO2Q10Q11Q1JQ!tT$?cS1K!u`$5!s%1!vI+6!s5-!v^/8O1S1LO1S1M!vW/!s$5S1Ng00@@S1O!u{$Kg00AZS1Pf0Q!uJ&!t|$Q!vl%!s3%!u$$0S1Qg00C5S1RQ1Ag00DQS1SQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Fg00E0S1T!}j%U!~3A!s$~!s$~!s$~!s$~!s$~!s$vS1VO2S1WO2S1XO2!#8>$EOS1Yg00ElS1Z!#;z$Q14!#<D$2S1[Q1YQ!#9~/!#9c'L!t&/!sG'6!#:J3!s/+!#=>'\!ti42Q!#;15!#:}':!sV3!#<y']O2S1^O2S1_f!#<'$IQ12Q13f1Q19Q1;!#:X%O1Q1=Q!#><'Q1?f1!#>7%DQ1E!s/$GQ1Hf3!#=J-!#=E&Q!t+%3f3!s{C4!s{86!s{9!sX$5!sX87!sX5!tS&?f7!sX8:!sX5g00GF!#C11f9f5O5Q!#@J&HaS1`g00J:S1af9!vz%[O3g00KT!#Cl3!u%$@!y4'Q!yE'O2S1b!s?$Z!#BR'LnS1c!sc%!yd,O2O2g00MKf!va5f7g00NoS1d!uJ$[!s+$Cf0g00OM!y1'!yO'2i221zpB0122p-0p-0!sU$>g00Pfg00QFS1eg00R2g00R^S1f!sC%SGS1g!sQ$UO2Q!s<$Q!s7&SQ1T!zG%!s6%TO2O3!v#$T!ws$=Q1eO1!s7%\S1h!s5$g00U<!t%%UZS1iQ1>f2O2f1g00V8!y1%4S1jg00VVS1k!s8$g00W4S1lg00WXS1m!s;'XCS1ng00XbS1oQ1og00YBS1pg00YbS1qQ!sQ&Q1nQ!sG$Q!sB$ZFS1r!sB7f4O6g00ZjS1s!sb:[NS1t!u6%\9S1u!up$7O2S1vg00\\S1wg00]C!s>$!sD%5!~x+xg00]fS1y!s>$!#38+zO3O4g00^IS1{O7O7g00^iS1|Q1oO1Q1l!t[7Q!uV9Q!uQ:5O6Q!uL9Q!uG$Q1xQ1wQ!tj,5!s%@!#GM9S1}O2O4Q!u=%Q!u8+!tG>g00_KS1~!tF$vQ1z!yH$_nS20!t\=6!s/1!#IM-5!#65'!t_$21!tx:22!tx,8O8g00`U!tt,pO2S23g00a7f0f2g00aiS24g00bCS25g00bcS26O2Q1EQ!s6$cCf0f2O2Q26O3dg00co!u3$Af1O3O4S27i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!}k$6i274__x!#Jj$7i284__p!sB%8i294__p!sB%9!~=/Q12f2Q1@f0Q1cf1!#3_0Q12f4Q1@f2Q!w}$2Q1CQ1Yf2!sM,Q22O2!#5x'!#5~&6!s+$7!s+$8!s+$9f0!#5>&!wm1!wE1!#55$O2Q!#5}&!#5W'f1p,3LBSO6i2:7__arith!u~$:Q1`Q1af;!w|%8f1O6O5!t<$KQ1Ng00dNS29!uc$Kg00ehS2:!#6'40O3S2;Q!#Ng$Hf<!#NX$!#NZ&!#NO$g@Q19O1S2<O3!#<O$28Q1]!#7'%g`S2=!t5$!t^$<O!#;V&!tX&Q!tS'Q!t6->!t61S2>Q1AQ!t/+f0!t-&!#7@$f0Q1[f2O6!s{A=!u34!sx+^O2Q!#8_$29Q!t;%1VO3!tv/f0!sO&!tB%S2?f0Q1O!sT$WO2S2@g00h<!sd-!t^0@!t5'!v'&O!tn5?!uk3A!t$$Q!t8%Xg00i^Q2AQ1QQ1W!~a%k<S2BQ1>f0Q1W!t~$g00kSS2!#6H$2Q!sD+R!#U|&!#<J$!#?f$Q1Cf1Q1Yf3g00l2S2Df2!{M'!zw%S2E!sW&2!uw%Cf0!{S%2Df1!{y+!t5%1Q1Rf3f2O2O3S2F!sh%Q2F!sh&4!~F$1Cf2Q1Yf4Q2Df3!t<1g00l!tw$f0O3f1n20010!s#$12!s-%0i2;1x!v?$;i2<1n!s1$<i2=2lo!s2$!v}$!uv%2E!|t$;!s+$<!s+$=f!xf$1V!v,$4!#?O&A!ti/!y/$DQ1VO1S2GO2S2H!u[$!#>p%!#WH$!yM$>!#AP&!zP$Pf4Q1HfCf4!v4&1K!s;&!#X0$!s=$!sf'4O2S2IO2S2JO3!yi%!y1'F!t/7Q2I!ss$!#Xv%!s\,g00n2!u>,3O2S2KQ1Cf3Q2HO2S2LO!sE$!s;'!uV%19O2S2MO2O2S2Ng00nYQ2KQ2L!sN3>f0!w4%!~B&OO2S2P!~8$oB!sY$KQ24p-0Q2KO2Q1E!s1%Q2KO3eO3g00oh!u8$>Q1C!su0!za%>g010M!zG$!uQ$1i2>1y!sJ$>!sP%f3f3Q24Q1>!v2$2HQ2Pg010k!s}'!s%/Y!t10!s19Y!sS&!sz$g011Q!tX+24Q1Y!tX&4O2i2?1m!s]$?!y~%!v1$A!s`%Q1AO2Q2GQ2Og012X!z3&!t&&D!yY$!tO82C!sg&2Df0O1!~N&;Q1VQ19!t&'9O2O<OBO<O6f0O4S2QQ2N!t-'!#DR$Q!#DK%Q1jQ!#Cy%!#>qA13=S2R!si$vQ1xO3g013`Q!s9&xQ1vO3!#=s%Q23Q27!#<b$!#<V$!#<M$!tz$6!s+$7!t]'!{j+!#3Z$K!v_&3!#;<-!|/%5!{D'5!{r/!s3$!#:T$i2@3Hc0!s3$@Q1HfBf3O2f9f3Q!ux,!uu3iQ1>!tI%!u|'!#D%P!#Cf?y!xY'S2SQ1wQ1v!v@&S2T!saBvQ20Q!#C%$2S!sp'!}/$U!w-+!#Cu-!tm9!t5I2U!sw+O8!x'A!s[$2Q1B!#7t$!~d%!#3H+!#8f+9O!#@U-126f0f5f1!wr'!wk%O2O6Q!#>y63!yu$4G!s@+f3O2O6i2A2Hc!sb$Ai2B2H!x[%B!tj$A!s+$0O4O6Q1_f0i2C1X!sF$C!s+5i2D1H!s1$Di2E1W!s1$Ei2F2E!#id$Fi2G2_H!s2$G!zS%!#9I'1012!#9R%!sF$Di2H2TF!s2$H!sRC!s+$1!sL+1!sL,12;000i2I1e!t]$Io").
Qed.

Lemma hexD_nonneg d L : 0 <= hexD d L.
Proof. unfold hexD. destruct (_ && _); lia. Qed.

Lemma EXD_bound : 540000 * lsum (fun d => hexD d (lenD d) * gD b d) (zrange 0 30) <= (NSYM b + 2) * (540 * 2114 + 2000 * 30).
Proof.
  ltac2:(KReplay.run1z (kr_t_OverlayLarge ()) [] "#$<|p%1p%2p%3p'2g015gp,1bp,3lbsp,2OKO3g001KS10g001eS11Q11g003BS12g003]S13f0g005<S14g005ZS15g006?S16Q!s%$g006dS17O1O1O1S18O1S19O1S1:Q14Q!s6%;g017BS1<p,1bO1g018ZS1=!s4%O5Q!t=$9_S1>f0O1g009AS1?!s=%;:S1@g00;VS1Af0O2S1Bg00<4S1Cf0Q1:O2O2S1Dg00<PS1EQ1?g01:9S1Fp,1bf1O2S1Gg00>GS1Hf2f1O2O3pB1000i201dpB1120!sl%Ii212zDpB0121S1JO2Q10Q11Q1JQ!tT$?cS1K!uO$5!s%1!v,%5!s+-6!s;-!s%/!vI$S1L!s,%MO1S1N!v\%!s$;S1Og00@@S1PQ1?Q1Kg01;VS1Qf0Q!u\&!u6$Q!w#%!s3%!u:$0S1Rg00C5S1SQ1Ag00DQS1TQ!s%yg00E0S1U!u&%VO1S1WO1S1X!uUA!s$9S1YO2S1ZO2S1[O2!ul$0EOS1\g00ElS1]!yU%!wS'!vu&^O2S1_Q1\Q!wn0!wS+!w6$`!t5/a!sM'!wq2`!t^3b!tT$!xk4!x_+8O!u94c!z^+d!s,%ef!ye%IQ12Q13f1Q1:Q1;!x$&O1Q!{|0Q1>f1O1!xc$DQ!{B$Q1GQ1Hf3!{,/!{$'Q!t,%3f3!s|D4!s|86!s|9!sX$5!sX87!sX5!tT&>f7!sX8:!sX5g01=1!#4K1f9f5O5!s`%g00HaS1fg00J:S1gf9O1O1g01>LS1h!uP&3g01?e!#593Q1@Q!sJ'Q1\!sB%!x2$7O1O2O2g00KT!s]62!s`$!sN%Q!z''O!s<%!s4&g00Ln!sx5O2g01AA!sz4S1iQ12g01Bd!v,$!wZ'2S1j!s?%C@S1kg01CZS1l!sJ3mQ1VO2S1n!v0%k<S1oQ1?f0!sL,3S1p!u0$!tu%A!#5S$qQ1@f1Q!|%%rO2!wU'!#33$!uJ$AO3O2!wY/S1sO2S1tO2S1u!sv$jQ1t!s|$\g01D:!ux+l2S1vQ1mO1S1wO2S1xQ1_O2S1yf0!s\'2Q1nQ1sQ!s:%nQ1sg01ERg01G6S1zQ1zg00bCS1{f0g01HRS1|g00bcS1}i221si231ci242lci252dcn0112200021012320124125pB0122S1~g01I2S20!w}-g01JOQ1~Q!s<,S21Q1vQ1lQ1z!s=02O1S23!y3$n2S24!u'$@Q1w!vd%25g00ohS26g00kSS27!vo$k!ss$@g01KkQ1mQ1wg00aiS28!sE$wO2Q1VQ1^Q!s7&^O2O<f2O4Q25g01LMS29Q22O1!x+%Q23O2Q29!v{%2:!s<&!w+$2;!sh$?!xz%PfS2<g00QFS2=g00R2S2>g00R^S2!sI&SGS2@!sW$VO2S2AQ!s?$Q!s:&TQ1U!vE$!s6&UO2S2BO3S2CO3g00T0S2D!v,$8aS2EQ2=!z+$2Fg00T\S2G!s8$g00U<S2H!t@%UZS2IQ1?f2O2S2Jf1Q!s5%3O2S2KO4g00VVS2LQ1?!sa$W4S2Mg00WXS2N!s;'XCS2Og00XbS2PQ2Pg00YBS2Qg00ZjS2RQ!sQ&Q2OQ!sG$Q!sB$[NS2S!tU%\9S2T!uK$!#8s%2S2Ug00\\S2Vg00]fS2W!wU'S2X!tg$^IS2YO7g00^iS2ZQ2PO1Q2M!t<7Q!tS9Q!tN$Q!tI&7O2S2[Q2V!s7'6!tZ+\O4Q2YO7Q!t5+!sv>g00_KS2]!t%$[Q2UO3S2^!s~$!s:%\Q2XO3!sy&O8O8g00`U!sw,QO2S2_g00a7f0f2!zH${Q1}!~t&{g00cCf0f2O2Q1}O3dg00co!u%$Af1O3O4S2`i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!}S$9i2:4__x!#@-$:i2;4__x3!s4$!{:,Q1rQ1@f1f3!#6p%\f2!yO%aQ1\f4!ws&b!#4c,!#4i&9!s+$:!s+$;f0Q23Q1wQ21f3f4O5i2<7__arith!tk$<i2=5cstr0!s5$=i2>4cstr!s4$>i2?3LF!sA%?!tV%Q21!~$&_O2ei2@2H!sF%@Q1yei2A3_H0!uD$Ai2B2LF!s2$Bf1f0O2n20010!s#$12!s/&!sF$@i2C2_H!s2$C!sR=i2D1a!t<$D!#:v0_O2S2ceQ2cg01M2f=!#>94f9g00NoS2!#9s$!sa+?Q1Cf0g00OM!#@i0!za&1S2e!#@a'2i2E1z!tu$Ep-0!ws&2FQ!~`&Q!~[$Q2Jf1g00V8S2f!z7$O4S2gQ!~J&!|WY[!{L-UQ!}i&!#<c&S2h!{\+Q!}fAg00YbS2i!sB:ZF!s?7f4O6!tnBU!tn$!te+5!s%@!#Ig9S2jO2!}s'!~pIQ2[g00_nS2k!tL=6!s/1!#Ki-!#G`'2l!tR'm!tk;n!tk,8O8Q2_Q2`!~b%!~V%!~M%!~E%!~='F4__p!~Y%F!yH,1@f0Q1\f1!#An-Q12f3Q1@f2Q!u~$2Q1Cf2Q2n!~DBFf0!#C2&!uk1!u@1!#Bj$O2!#C7&!{h&f3p,3LBSO5!~o%Q1fQ1gf=!ui%of3O6O5!t-$KQ1Og00dNS2p!u;$Kg00ehS2q!||60O3S2rQ!#Nb$Hf>!#NS$!#NU&!#NJ$g@Q1:O1S2sO3!#Jz$2oQ!#JH$g00g`S2t!t6$!t_$>O!#J$&!tY&Q!tT'Q!t6-@!t61S2uQ1AQ!t/+f0!t-&!}y%f0!u},4O6!t%A?!u94!s~,!#3V,dO2S2vO2Q!#3o$2pQ!tR%1YO3!u5/f0O2Q2v!tY/P!sQ$ZO2S2wg00h<!sa-!tl0w!sa&g01NVQ1R!t{5A!u~3xQ1Z!sM$!#GZ&Z!t]%!#CA%2!s?,S!#Uz&!#Gm$!#N%$Q1Cf1Q1\f3Q1vf2!#I_&!zP%S2y!sR&2!uL$!#W?$\f2Q1vf1!sR'!t0&1Q1Sf3f2O2O3S2z!sh%Q2z!sh&4f!{_+!#;/$vf3!t<1g00lRf2f!yz$f1!#8v/0!#8v&G1x!up$Gi2H1n!s1$Hi2I2lo!s2$I!uq,2y!|S$G!s+$H!s+$If!xL$1Y!v$$4!#Jm+!ti-!sG$vQ1YO1S2{O2S2|!u[$!zq&!#W<$3O2S2}!xd-Qf4!sB'4O2O2S2~!#KN&4O2S30O2S31!x:$!|c74O3!sj$!xK0E!z$&1{!#[A$P3S32!tM'!#O$+<!s9'n!vM'!vL$!tk&!tC$f0Q2~!s~,g01QPf3Q2}!#?k%AQ1Q!s6&!z:$S7!u0'!sE&30O2Q!tK&5O2Q1{!#B?$!y+%EQ1{!sD'6O2f0O3!u'$!s>/8!s>'!vN'9!vN'9!vN$33!u@'9O2S34!}4&{!yp&!uc&34!u[233O2O2i2J2F!#^-$Jf1!tG17O2S35Q1}!}\&!t~2!u7$!sB$!{''!#Q&'!{j&36Q1p!s[11!s[&S37!{M&37!sg&2!sg4g01TW!t:'!{=9!#4#&?Q36!#Q]$f0f9!t5%!s|$9!s|-Q1iQ!#Qq2!vp$<!vp'<!vp%8!vp'!s6$!#[$&!ve$8O2O2!#Q}5!sq'@!sq'@!sq%9!sq'@!sq49!sq'nQ1sf0fCf9O2!#TZ/C!y]$fC!#O~$!#TT1!sC$A!#6l$!sZ-D!sZ%D!sZ8D!sZ&!t~,E!t~'E!t~%:!sQ'E!t~4:!t~'!t9'F!t9%F!t98G!t9'2!#34,HO2S3;Q1CfHQ2|O2S3<!u5%!s;'!#3L%:O2S3=!t`%>g00nYS3?Q3;Q3<!sQ3?f!xs%G!#<#$3@O2S3AO2g00oBS3B!s\$;Q28p-0Q3;!tu$!s1%Q3;O3eO3Q26!u-$?Q1C!sv0C!s=%g010MQ1!#HS%O1i2K1y!sJ$K!sP%S3CfHfH!#Tr$fHO2Q2|Q3Ag010k!t$'!s%/\!t40!s19\!sS&!sz$g011Q!t[+24Q1\!t[&4O2i2L1m!s]$L!#7{$!v5$A!#VP&AO2Q2{Q3@g012X!#:{&!s%%v!s%$!tO827!sg'vf0O1!#5W%GQ1YQ1:!sA':O2O<OBS3DO<O6fEO4Q3>!u/'<Q2=Q2>!#VT$g01V:!s-&c!s-%WDS3!yG%!#Cv&Q17Q!s9&A!#E-$!yV$CO3Q2DO2Q!#Vd'!#Jz+!#J`aUg013`!#GL&AO2S3F!#JRH!t#A3FQ2VQ2[!sr&S3G!#TzI13=S3!#MG$!#Tz%3IQ2VQ!s:&hQ2[!#Tz/!#H@F!x\'E!#7M%!~^$q!~a%!#SJ$!~E-f!#?=,!#H'4f0!~='JO2Q1QfJ!#3E&J!~{$2fFO4!#SL&M3Hd!#Rg$Mi2N2H!#U$$Ni2O2H!ye%O!#Rb>212Di2P2F!#S6$P!s+$A!#S<AO!s+$C!s~C!s+$J!s+$!sX%J!#:E&5Q1|!#4c18O2S3JQ1Cf8!#4c%K!#4c%!s;&!#4X&LQ3?Q3JQ3K!sA,AO2Q3B!s<$J!#43&J!#43+JQ3J!#43B3Cf8f8!#3d%8!#3d&Q!}'&5O4Q3L!}''!|0%!|-8!zn@!y{/U!y{/!ywO!yg$0!#<k$K!#4O%2!yU9:!yU%:!yU':O!z6&212<!yJ%!w^%i2Q1bn0112Q00020101f0O1!x/%i2R2b!xA%Ri2S2H!s>%S!s+$@!#D_83O3g01We!tE$3O2O6Q1HfDf3O2f;f!xh13O2S3MQ1Cf3!xh&N!xh&!s;&!xh'O!xh$MQ3N!sA,!xh'MQ3M!xh'M!xh,MQ3M!xhF3f3!xh&3!xh30O4Q3O!xe8I!~I$O2!#5tC!#XB7Q3G!#YpDk!#Yp%3F!#6=&:O2S3P!#4M+!#6A,!t5_3P!sw+!#5FB!tU$2Q1B!#N-$!wd%!s8$q!#Nl%:!#54/129f0f5f1!z81O2O6i2T2Hd!s6$T!ye%!t1$T!s+$0O4!y8$[Q1PQ2xQ1ZO!#Iu$YB!#md0!#I{%2!wQ$:Q!#cU'!#^]-!#:a`!#9`%U!#:TI!#:#I!s}'^!#9aYq!#9W&AQ2a!#9E@wQ21f1f2!#9-&!s+$>!}x&!si%1xO2e!s2'!#x'&2S3QeQ3!#AM%!vv'<Q2=g01ZfQ2B!#?c-[RS3R!s1%\;S3!uZ$!#[d+9!#[W%2Q2BO3!#on%!sV$Q!sQ&O!#oo+XO2!sJ+!s9&WO2!sU1!#dc16!s24!s+5!s/%LO1!s$H2Q2AO3!s$%Q2D!{N$!#AU5!#7w$!s+%!#eM$f2!~|&4O2O4f!sJ+Kf4!sI'O4O4!#eofT!s2$eO2S3T!#B3g!tx%W!wW'S3UQ3TO3!#:Y,!tA%lO2S3!#g@&!s\0aO2!s1'b!x5$!sD0cO2Q3PO3O3S3W!#gcJ!u&BV!#hr0XO3S3XO!#r>M!tq&3!#=+$!ub,3XQ!ts-O8!}YK!s+$;i2U4__x4!s4$UQ!|R/1@f0!#ps'KQ1O!#Wt$Kf3!#a_%Q1@f4!#^7%!#O_%!sP'!#c:&b!#b2'!~W0!#qG7!s+$U!#`{$1!#`C2D!#b@2ZO2!#b8,!$1g'[f2f3f6O7!#3K,@i2V1Y!s1$Vi2W1X!s1$W!s+/i2X5WDle!#8M$Xi2Y1H!s1$Yi2Z4WDle!s4$Zi2[1!sY%[i2\2E!#N$$\!s+$!#EC21!#Ei1Yi2]2T!#FC$]!sRC!s+$1!sL+1!sL,12G000i2^1!tb%^o").
Qed.

Theorem overlay_bound_large : vH b + vEX b <= 8 * lbs - 10.
Proof.
  pose proof Hc1_crude as [H0 H1]. pose proof EX_split as E. pose proof EXL_bound as XL. pose proof EXD_bound as XD.
  pose proof (ok_N b lbs OK) as N. unfold vH.
  set (A := lsum (fun c => hexL c (lenL c) * fL b c) (zrange 0 286)) in *.
  set (B := lsum (fun d => hexD d (lenD d) * gD b d) (zrange 0 30)) in *.
  clearbody A B. nia.
Qed.

End Large.
