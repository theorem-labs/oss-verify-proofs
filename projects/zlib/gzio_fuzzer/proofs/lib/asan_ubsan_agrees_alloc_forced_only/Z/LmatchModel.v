(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/LmatchModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LmatchModel () := KReplay.lz_vm "##MUI47Corelib4Init9Datatypes3nat00C!sE;7nat_indC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface3arr!tg,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2le!sB<3addK!s}?2!sD=8positive!sKI3!vv25Logic2eq!u1>6modulo!u5=sub!u5@1!tC83and00!wnq9DeflateLz;lm_cmp_loopC4!u0&9micromega9SatDivModCZ_mod_nonneg!s,&!ua<7div_modC!uG8not!vC=mul!sC=div!sC<=mod_pos_bound!yw>t!siAneg!si25!v%$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!}>;4list01I!wA5:ZM!s1';!tv%!xe$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op203K!v=A1!sF<6option!tZ8!v?35!wj<8B!sJ&!sH6!{?-CZ!sT$Checker_soundK!#6x:1!xa=bool00K!sFA1!tZA=!tZ0C!{Q<4fi!ts4!#<e11!#7Tz7!#7T$k!tMA2!vG=prod!#>T=4andb!#6}<ltbK!t%A!upr;LmatchModel=!ur&!#8-A6of_nat!tV}<!tV'true!#;#78eq_ind_r!ts<8ltb_spec!wp<8BoolSpec!#4x7!~s24!~sI1!t|86!t|%!{W+!tz&4Zdiv:Zminus_mod!~mF7!#@N75False!#7v7!#?D/div!#?D0!#;zA!#4O6!#;z:3!v?D5Psatz06!sOK4!w\>3Pol!#6`-!#Cq5!t_L2!sOK5!sOK7!vVN!w&O!#;IE5!#HIF!#;$I5!#8<A!#:^F3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition wb (w : arr) (i : Z) : Z := (arr_get w i) mod 256.
Definition pb (p : arr) (i : Z) : Z := (arr_get p i) mod 65536.

Lemma wb_range : forall w i, 0 <= wb w i < 256.
Proof. intros. unfold wb. apply Z.mod_pos_bound. lia. Qed.
Lemma pb_range : forall p i, 0 <= pb p i < 65536.
Proof. intros. unfold pb. apply Z.mod_pos_bound. lia. Qed.

Lemma wb_eqI : forall w i j, arr_get w i = arr_get w j -> wb w i = wb w j.
Proof. intros w i j E. unfold wb. rewrite E. reflexivity. Qed.

Section ArrFacts.
  Variable w : arr.
Variable pv : arr.
  Hypothesis Hwb : forall i, 0 <= i < arr_len w -> 0 <= arr_get w i < 256.
  Hypothesis Hpb : forall i, 0 <= i < arr_len pv -> 0 <= arr_get pv i < 65536.

  Lemma wb_neI : forall i j, 0 <= i < arr_len w -> 0 <= j < arr_len w ->
    arr_get w i <> arr_get w j -> wb w i <> wb w j.
  Proof. intros i j Hi Hj N. unfold wb. rewrite !Z.mod_small by (apply Hwb; lia). exact N. Qed.

  Lemma wb_get : forall i, 0 <= i < arr_len w -> wb w i = arr_get w i.
  Proof. intros i Hi. unfold wb. apply Z.mod_small. apply Hwb. exact Hi. Qed.

  Lemma pb_get : forall i, 0 <= i < arr_len pv -> pb pv i = arr_get pv i.
  Proof. intros i Hi. unfold pb. apply Z.mod_small. apply Hpb. exact Hi. Qed.
End ArrFacts.

Fixpoint lm_curs (fuel : nat) (s : deflate_state)
  (cur_match chain_length best_len nice_match limit scan_end1 scan_end : Z) : list Z :=
  cur_match ::
  match fuel with
  | O => []
  | S f =>
      let '(s', b', se1', se', cur', ch', cont) :=
        longest_match_body s cur_match chain_length best_len nice_match limit scan_end1 scan_end in
      if cont then lm_curs f s' cur' ch' b' nice_match limit se1' se' else []
  end.

Definition lm_visited (ds : deflate_state) (cur : Z) : list Z :=
  let pl := ds_prev_length ds in
  let mc := ds_max_chain_length ds in
  let chain := if ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let nice := if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds in
  let limit := if ds_w_size ds - MIN_LOOKAHEAD <? ds_strstart ds
               then ds_strstart ds - (ds_w_size ds - MIN_LOOKAHEAD) else NIL in
  lm_curs (Z.to_nat chain) ds cur chain pl nice limit
          (arr_get (ds_window ds) (ds_strstart ds + pl - 1))
          (arr_get (ds_window ds) (ds_strstart ds + pl)).

Lemma lm_cmpk_true : forall k wa sc mt sc' mt',
  lm_cmpk k wa sc mt = (sc', mt', true) -> sc' = sc + Z.of_nat k /\ mt' = mt + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros wa sc mt sc' mt' H; cbn [lm_cmpk] in H.
  - injection H as <- <-. lia.
  - destruct (arr_get wa (sc + 1) =? arr_get wa (mt + 1)); [|discriminate].
    apply IH in H. lia.
Qed.

Lemma lm_cmpk_bound : forall k wa sc mt sc' mt' ok,
  lm_cmpk k wa sc mt = (sc', mt', ok) -> sc <= sc' <= sc + Z.of_nat k /\ mt' - mt = sc' - sc.
Proof.
  induction k as [|k IH]; intros wa sc mt sc' mt' ok H; cbn [lm_cmpk] in H.
  - injection H as <- <- <-. lia.
  - destruct (arr_get wa (sc + 1) =? arr_get wa (mt + 1)).
    + apply IH in H. lia.
    + injection H as <- <- <-. lia.
Qed.

Lemma lm_cmp_loop_bound : forall n wa sc mt se,
  sc + 8 <= se -> (se - sc) mod 8 = 0 -> sc <= lm_cmp_loop n wa sc mt se <= se.
Proof.
  ltac2:(KReplay.run1z (kr_t_LmatchModel ()) [] "#%B/p%1p%2p%3p%4p%5p'2g0000S10g000OQ!s-$10S11g002IS12Q!s%$g002gS13g003CS14f2g003`S15g004>S16Q!s%$g004cS17O1O1S18O1S19O1S1:O2S1;f0O2S1<g005HS1=!s~%5bS1>g006BS1?f1f3O2Q1:O2g006_S1@O3S1Ag007=S1BQ13f4g007XS1Cf6f5f4f3f2O5S1DO2Q13Q1Df2O2O2pB1000!s+%i202sepB1120i212mt!s2$1i222sc!s2$2i232wa!s2$3S1Ei241npB0124Q11Q!u~'Q1<Q!t\$9<S1FQ1?f2f4O2S1G!u&$!tO$@Q1G!s1,!up$H!s4'>Q1?f4f6O2S1I!sC&J!t{1g009mS1KQ1?f3f5!v+,:NQ!vR$Q1:Q!v5%LO1S1M!s<'IQ14g00:gS1NQ1:g00;DS1OQ!t7&O2Q1JO2O3!t5+;aS1P!sE'g00<HS1Q!u',RQ!w6$!u-,5f7O2S1S!sF&TO2Q1QQ1T!t,&!s~+<dS1UQ!sN&!sI$!u#$2S1V!sy$!s7%!sy$6f8O2S1W!sy&X!vV&X!sV$!sy-=KS1YQ!sN&Q1L!uj'OQ1?f7f9O2S1Z!sC&@!uY->1S1[Q!sA+!s^+!tK$8f!tC$\!sC&\!s^'!s}$!s<'!sS'9f;!wQ&Q!{{->WS1]g00?7S1^O1g00?cS1_Q!s3&@CS1`!sP%@aS1aQ12f2O2S1bf1g00A?S1cQ12O1O4S1dg00A]S1e!s8$g00B;S1fg00B_S1g!s;'CJS1hg00CiS1iQ1ig00DIS1jg00DiS1kQ!sQ&Q1hQ!sG$Q!sB$EMS1l!tX%F8S1m!s1&[S1n!uC$!xH$og00G>S1p!y|%O2S1qO3S1rg00GaS1sQ!sT&6Q!~A$2S1tO4g00HHS1uO7S1vg00HhS1wQ1i!t}$IJS1x!tb7Q!ty9Q!tt$Q1oQ1sQ1oO4Q1uO7!sSHt!sS&S1yO7O8g00In!s\,jO2S1zg00JPf0f2g00KBS1{g00K\S1|g00L<S1}O2!y9$!s6$\f0f!|E$}O3dg00MH!t<$@f1O3O4S1~i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9!yk'3Q14f0!wC%20f1O2S21!}?%f1f1!|-$f1!y[$2!#5<-128!s+$9f0f;f=f:O3i2:7__arith!tN$:i2;1r!s1$;i2<1q!s1$<i2=2H5!s2$=i2>2H4!s2$>i2?2H3!s2$?i2@2H0!s2$@i2A1H!s1$Ai2B6__sat!sM%B!tv&4Q1Cg00MgS23!#7H,24!~<%24!#7H$ei2C2H!uv%Ci2D2H!v8%D!s+$0!s+$!s8%!sJ%3Q10Q1E!#757NFS25g00OfS26Q!s%93O1O1S27O1S28O1S29O1S2:O1S2;O1S2<O1S2=!u#%!{<$PES2>Q2>!t:%O2S2?Q1|O2S2@Q1{Q2@f0!yE%2@Q25Q2=!#:/$O4f0O3Q2>Q!sV$!sG08f7f6!sG&!vK%8!sO-2f1!t=+!s4%!s<$g00PeS2A!zt$QCS2Bf1f!#7x%Cf?f=f1f0f:O5f1n010!s#$20000i2E1pi2F4scani2G4mtchn200112E00012012F12Gi2H1xi2I2ok!sE&H!sE'E12IS2C!x%&Cf6O2O2i2J2Hk!z/$Jf1Q2?!u,-!ug1<f;f:!vl$Q`S2D!u`%f1f0O4!uy+<!uk0!si%2Q2Af3Q!ua$<!ua'Af?!ua$<!ua5!uL7S2E!u,&Ef!#:@&12Ji2K1b!s1$Kf0!u+9?f>f=O4Q!u#'Q2D!tl'f1!x,$4O3g00R@Q2=f@!sV$3f2!uN$8!uL$!uO$?!#@[$3f!~4$?g00ShQ2=O1S2FO!{j$!#:-&?f2f>O!s/$3f?O2O!s_$!tc1BfAf@!tc8!z3'!vq,B!vc,1Q2Bf6f@!vc'Ef!#Ao$@O5f6!vc1S2!#@G%2Gf@!vO,f!{K1Af@f?O4S2H!tY6!|J$S2IQ1}!vB&TH!u3+!|j$0O7!ts$=!u0$Q14fAQ!v,$3S2J!s=&4Q14f@!s=&O2!sV,6Q14fB!s?&Q2J!ue&C!ue'Bf7fA!u^%FfDf7f6fAO5f7!u^3K!u^&KfAO2O2f0!t-&8Q14fD!t-&g00UoS2L!uQ$4fE!s=$S2M!s6$!v/-GfFfE!w_80f9O4!v%&!y,,G!#7n'Q14f!#Dh$!x{1:fF!x{%1fG!uy'!tn$;!sX%!tW%N!x]+I!uv,3f!x2$CfLfJf3f<fGO5f3!uv3O!uv&O!t-$!#9=%i2L2H!|$%L!|9'M3sc'pB012M!uj0FfEfD!uj7Q2Mf8!uk6FQ14fF!u0&P!tM&P!s;%!uw59f!}q$?Q2PfF!ux0:Q2PO3Q!w\%2N!sV$B!u},4fI!t2&Q!t2&Q!s;%!t250fH!t2&QfI!t2,!uY+KfJfI!uY814fJ!t4$f1!u`13fK!wP+Q14fK!tZ&RfI!w[%NfLQ2Rf2fIO5Q2R!w]3S!u&&S!t_$!}5&!wW%i2N3mt!wQ%N!ui,HQ14fH!t5&T!se&T!s;%!ui4Q2N!y4%?Q2TfH!uj6JfIfH!xE9QQ2T!ud+g00VM!u~%!#@9$UfHO2g00VoS2VQ1QQ!s8%!tq%2UO!v0$!s:%O3!v<+1:O2!v9%|Q!s]%14fL!sy&WfJ!sg%JQ2WO!xU%3fNQ!#;p&1CfQfOQ14fN!sX&XQ14fM!s3&YfLO5Q2X!w&3Z!vC&ZfL!~Y$1!t|$Yf!~q$FQ1?fLfNO2S2[!so&\!#Ls%2[O2Q!#O11NfPO2S2]!sQ&^!#O10S2_Q!#O/$MfOO2S2`!sN&aQ!#Nu'2]Q14Q1NQ1:Q1OQ!sq&O2Q2^!#Nk+S2bQ1P!sC'S2cQ!#N\4OfQO2S2d!sI&eO2!uO$e!sv&!so'fQ1UQ!sL+gQ!#NR4PfRO2S2h!sI&i!vN&i!#NR/S2jQ1YQ!sL+k!#NS2QfSO2S2l!sF&m!#NV,S2nQ1[Q!sB+o!#NW2RfTO2S2p!sF&qQ2p!sb,r!vE$!sB's!s\,SfUO2S2t!s@&u!}c'2Q1]Q1^O1Q!#NW%Q1dQ!#M|%!#Jw?g00WSS2v!wm$!s+$1oQ1tO3S2wQ1qO3S2xg00X6S2y!sG-m!s/$t!sH&zO3!#L3'zQ1~!#JJ$!#J>$!#J5$!#J,$!#I}$S2{!u&'!}j'1?f0!#9#$:!}q$f0Q14f1!u\&|!y;&!#Iv'S2}f0fWfUO2!#Il$!#Ig$!#Ib&O2H!tE%O!#Ih$!#Ib$!#I\$!#IV$!#IA&!#3:'[!tH+LQ2XO2S2~!~_$X]!sH'!{=&30!u/->!#L4%!xf$i2P1z!uX$PS31!#7c%!w|$Q1>!sf,!s:%:!s4&!#[O&!s{+f0!y[&012P!sk'@!tB/!v=%!s`-!sU,1!vw%@O2Q32fKO6Q1>Q3!#N$%34g00Y9!tX%Q1:O3O6!}m$Q14fO!sJ&5O2S36f0O!v_%@!tD,2~!t=,Q1K!s}%Q1FQ36!s?&!}^$36!#3G4OQ14fQ!sL$O2S37!s0&!#3L-Q1F!~X'!#48&]!so/2i!sV3K!~?'!#3m,h!#3m0!}n%O2!sd$!#XG+P!s@'!#3g2!}c'38O2S39Q1QQ38!t{0Q1U!sL'!#3[/2q!u-%2q!#3G/Q1Y!}|'!#3A/!}v&!#35,Q1[!s<,!#3/0TfVO2S3!yH';Q3:!#Zc-!s?+<!sY,UfWO2S3=!s@&!#K?$KQ1?fVQ14fX!v6'!v]11?fWQ14fY!sE&S3?!vn03?!s^+>!s3,!vv/!s;&!#7_5XQ14fZ!t#+!#_e%3AO2!w+$A!w+4!sI&!#7a5YQ14f[!sq+B!sq&!#N|%3C!wH4!sI&!#7c2ZQ14f\!sn+D!sK&!wY0!s<+!wY1[Q14f!#:c&S3E!tQ&FQ3E!wa0!s?'G!sa,\Q14f^!sa+!#@O$S3I!sH$!#7i2!#^v$Q!#^l+YY!#\UUqQ2yQ!#^-%@O2S3J!#7S%O6S3K!#7X:Q1Lg00Z=!#:1%3Lf!#Xj$:i2Q2r!s2%Qi2R2q!s2%Ri2S3H11!s3$Si2T3H1!s@%Ti2U2H9!s2$Ui2V2H8!s2$Vi2W2H7!s2$W!s+$!#7h%!s+$!#7b;i2X!#Z/$!sx%Xi2Y7!s6$!t=&YO3!ws&30!z~10!w=+MQ34O2O3!#AC%NQ14fP!wQ&NO2S3!#5f&P!#5,&OO!#5,3PQ14fR!sz&!s,&!#4R-S3Q!t-%!#?q'3!sT%!sz'RO2S3S!s}2!#44+T!sz6g00ZZS3U!sO$!#?~%3V!s-&W!t#'VO2S3X!t#-O!sV$!#?6%3!~?%S3Z!t~3[Q1F!tN,!#DB'l!ur/2uO2S3]!s_1^Q1KQ!s~+_!#3Z-!#5,&S3`!wT1!#;W&a!#3W%!s6'b!#DA,3cQ1P!sA,d!#3`4!#5V+!#D3$S3f!#3Z%f!v]0S3gQ1UQ!sL+h!#3`4Q!#6/'i!s-&j!#3Z%j!#DE03kQ1YQ!sL+l!#3`1Q1?fVfXO2S3m!sI&n!s-&o!#DP-3pQ1[Q!sB+q!#3l1Q1?fWfYO2S3r!sI&s!s-&tQ3s!sm,u!vm$!sB'v!sg0XfZO2S3w!sC&x!s-&y!#8`+Yf[O2S3z!s@&{!#8^/Zf\O2S3|!x$1|!vx&!w}$!s3%S3}!w}/~!w}$!sA&40!#8_5[f]O2S4!#Ci%4!st$QQ4!|V1S43Q1UQ!sL+4!#8]5\f^O2S45!sI&6!wy%46!wy147Q1YQ!sL+8!#8[2]f_O2S49!sF&:!wn/4;Q1[Q!sB+<!#8\2^f`O2S4!yS&4>Q4=!sb,?Q1OQ!sB+@!s\,_faO2S4!#;@$S4B!wX,`Q14fb!s>&CO2S4!#9|$S4E!wc0aQ14fc!vO&S4F!wk04F!wk-!s3&S4G!wk-4HQ1P!sA,I!wk6bQ14fd!t0+!#Rf%4K!ws&!#R:$!w&,L!ws$!sL'M!ws6cQ14f!#Nl&S4!#R2%4!#ZH%4O!w{2P!w{$!sL'Q!w{3dQ14f!~E'S4!#6[$S4S!x'0T!x'$!sB'U!x'3eQ14fg!sj+!#6I%4WQ4V!sj,X!vp$!sB'Y!sd,fQ14f!#E='!sE%ZQ12Q2{Q2}f0fjfh!#Kj&i2Z2r!#;e$Zi2[2q!s2%[i2\3H1!#;M$\i2]3H1!#<q$]i2^3H1!#=+$^i2_3H1!#nv$_i2`3H1!#nP$`!s+$Q!s+$Ri2a3H1!t@%a!s+$S!s+$T!s+$U!s+$V!s+$!#<Z-!#<l$!#<`:X!s+$Yi2b!#<V%!u/%bi2c!s7&!t>%c!#8B,!#Ts%4[Q3O!#]`'37Q31f2Q3Rf0O6!wM,!#;]'@!#=$$!#:o%Q!#:a/>!#9V'4\!#J&13UQ!#;s%!#;G&T!#:P-3aO!#K24p!sV/2p!sV0;!sV3K!#9y&!}6,3e!#5j0!{;'Q3f!#G:1!s@%!|l0!#9O$QQ3j!s\&!sU'U!#9L&!|J3!#8t&4]!|9&]!#Fe4!sI%!{G,3v!#FL2s!sH3yQ3x!#F0/!#8o$!{G+Q!#8f%!s<,K!#7}&!v%,41!#4$01!v%'4!#J=1!s@&!v%0!#7W$QQ46!v%4!#7T%!v%3!#7/'^!v%&^!v%4!sI&!u_,4@!v%2!#78%!sH-BQ4A!v%/!#7@%!~J,`fbO!$%S1!s%/g00[KS4_Q1^g00[kS4`g00\WS4a!sD%]@S4b!s1&iS4c!s1%^JS4d!$#P&4eg00^hS4fQ12Q2;O2S4gO3Q!si$Q!sd$Q4eQ!sE&7O2S4hO3!s6'3O2S4iO3S4jO3Q4`Q!tH'_QS4k!s1%`:S4!#J4$!va$mQ!sW%n!t1'k!s+$m!sy'<O2S4o!tP3c!s+$dQ19!u+%p!sU'!sz$q!sU3!sE+9O2S4rO3!t548O2S4sO3O3S4tO3O3O3g00`cS4u!sq'n!u{:=O2!t>,g!s/'q!sN-r!sw%!s{&aOS4vO!#gY$!ws$!vG+!se-h!v5$O3Q!tN?!v5-q!s/'r!sF-s!tF,Q!tA%!#OG&!s9$!#OK'`Q12!s+'aQ1!$6&$4wf!s5'5O2S4xO4f!sR+!#O}$f3!sG&6O2O4O4!#`}+f!#Ot8!s=93KQ!$-H%!#PU@2wQ2yQ!$/{&b;S4!#Ds$q!$/V$g00b^S4zQ4z!{4%1!#Mv$!$/r$!xO${O3S4|!#Q2&8!tE,!t~yx!t~+Q!ty1!tq+2S4}O3S4~!$1i+!u4-S50!#c]'S51!u#E51!uID!u#?50Q2yQ!#TK'!sr`4{!sr0S52!su`2z!$3p1!wGM4~!x_+!s$,!#gLFi2d4__x!#ca$di2e4__x4!s4$ei2f4__x5!s4$fi2g4__x6!s4$gQ!#7C43!#Cy'?!$2u$!#:N'f6O!|~$!#8G'!sQ-Q1?f2!$BH'!sY,4O!}%%3S5!s\'5!#Vp%f7Q1@O3S54Q54Q13Q14f!#:v$!$@2$!t$-6f7!t$+!s}$8!tT,!s+D!#j#'!s+$d!s+$!$CA$f!s+$gf0f2f8f1f9fdfbf7f>fDfBf`faO!#Cx$!#jP$!#Dc%!s+$!#D\q!s+$bi2h3Hm!#[5$h!sK-!#g~&30Q3MO3Q3PQ3QQ3U!#D9'!#Xe/OQ!#XZ7Q1F!#XR'55!#CQ&hO!#WS-qO2S56!s\/S57Q1K!#D_+!#CW'Y!#@T+3ZO2Q4\!#CO1Y!#@L43bO!#CO$b!#@L3!#D`'!#@L,!#WB$3Q3f!#CD4e!#?w11O!#D:+!#CL0i!#@I2]Q3n!{$,o!uD$t!sj$KQ!#UQ%!u^-z!#F70!#Cg$O!#HW$!s3'!un0z!un6}!un&}!un5|!un5!#U5$3Q42!#C141!un5!#D#'!#C905!un3^Q49!sH+4:!s:$!#ib,_Q14fa!s[$S58O!#ie24D!#F50D!v#-!s3+!#F=/D!v#54G!v#%4G!v#4!#S`%!v#1!$0b%4K!v#5J!v#6N!v#8N!sP3>!#R?&Q4R!v/,S!u\$WQ!#5a-!#A%2sQ4hO3S59!#@y0!#B~1!$>W%2!#@Z7!#@X2bf1!#@#%3O2S5:O4S5;!#@'C!#9@?!#z<,4}Q1tO3Q1qO3Q2y!#=q,o!#y{,!#;2_g00cCS5<Q4}!swiQ1s!sr7!s[?3JQ5<!#<`+!#;}L!#;u$!xb-!#:l/1O2S5!#Li&NQ1:f0!#C,$QQ1;!$<w%Q14f3!|D&>f4!{F%1@f3!#6|0!s++!#:'1f0fgfif@fIfKff!#y>%!#9e$Z!s+$[!s+$]!s+$^!s+$_!s+$!#Wn$!#9}$!#:7-!#:1:!#mIM!s+$!#:7/!uJ%!|r$!#sQ&Q1FQ!#z:%S5?!#5?&7O!#lf3QQ14fS!s\+!#:63S5@Q3WQ3[Q3\Q3^Q3_Q3cQ3dQ3gQ3hQ3kQ3lQ3pQ3qQ3uQ!#f/$!#eh$3{Q3~Q40Q43Q44Q47Q48Q4;Q4<Q4?Q!#at$!#a`$4EQ4HQ4IQ4LQ4MQ4PQ4QQ4TQ4UQ4XQ!#]9$!#\x$!s%2!~_3!#Ku'qO3S5AQ!#PJ$u!#Ov0!#P@$5Q!$]X&!#O`$1!#GN&BQ4i!#L{+!#3B'g!s:25B!t4$Q!#OI&!#3PC!s+-4xf5!#Lg&O4f2Q4wO4f1Q5:!#Lg~!#Lg$!#jp$tQ1oO3S5C!#Ju;19!#QB$}!#47'!#LSE!~cE50!#44g!u<$5C!#674!#LU,!#K:`}!#L-Pv!wEI!$31%r!u/%!$Wj/5D!#JqP!#5r$!#Ja$!#JY$Q1!#JH95=!#Ig+5O2S5Ef3!#>L-QQ1@!#5r$!#6^,3f!~o'Q5E!#y|&f5!#J2%F!#6Z%4!sH$!#J/$3!t4$4f!#@i&:!#Jz$!#6f7!#IwIf0f9f@f8fhfjf>fIfJfffgO!#7$$!#7-4\!s+$!#74:!#J?~B212b!s+$@i2i1E!s1$i!v2&3!v0%fMO2fRfQQ3NQ35fN!#JG%1F!$1s+!#I^$d!#7M$39!vG/Q1K!$1a+!$2C'l!#C}+2mO2Q38!#Cm0!$1V'RQ1BQ56Q1QQ2q!#86/Q1U!#gh+!$1}-u!t`%2u!#Ce3!$1S33<!#IN2:!sH3>Q3=!#bq-!#z>&5!$+~&!#yV&5!$_[$K!$0O+!#Id'@!#Id0!$/|$O2Q3A!#I\1@!ul/!#;C%CO!#I\$C!ut4!$/z'!#hu1!#tX%5I!v#%5I!#LW4!$/y23G!v#3E!sH3IQ3H!v#0!$/]%5J!v#&1?f]Q14f_!tw&S5!#tJ$S5L!~>-!$@p=!#Zp9D!#4R'5D!#3jH!t:'!{+$2!$,H$!$R%%!s8$!#M4$f!#>q-!$bu-_fafAO!#r7$!#TR~B212Yf1O6!x\&3NQ1CfS!|x,O5S5M!x3&MfN!yJ$5?Q5@Q55Q!#SI$!|7+!|i+p!|i-sO2Q2q!|i2p!y{/3]!|i$u!ys4!|:+!#SA-;!t[%3;!yh5!|G35!yh4!#l\25HQ3m!yh0!|X%!|f'r!s4,K!|%,!|c+B!|c1!{r%O2!|?$!|c0B!uf/!|c%!|%%Q!|%$!|c3D!un6F!un&F!un5!|635J!un3H!sH3LQ5K!un/!|6&!|U,^Q14f`!uG'!sB+!|R;!#O@Ex!#>=;!#>5?t!#ML/S5N!#?9-!sz:yQ5NO7S5O!#MBYBQ21Q2!uo$BQ22Q13!#a8$!}c7!#L\'`Q1CfefcQ4CQ58f`O5fbfAO!#}@$!}z~!}z%i2j2I!$n%$j!s+$!#L[$h!uR$Af0O1!$Yh$2YO2Q2\Q2_Q2aQ2bQ2cQ2fQ2gQ2jQ2kQ2nQ2oQ2rQ!$P<$!$P$J!#CbD!$u/\r!#Dx'v!#Gq$!#6|K!$rl+Q2|!|N%2|!%%%1!#6t-UfWfT!#6t/!#PeLB!w0,n200212K000010211000!s'$i2k2b!$?D$k!s+$K!s[$J!s+$Lf;f0f1f2O!u;%A!s<%!sH%f9f0f4f5!sB'f1f0O2n20!$ZO&12!s/&i2l1!yr%l!us&A!$iV'Q1}Q2Bf5f?O2S5PO2Q1CfDfBf5f4f?O5S5Qf5!$[J15R!vW%5Rf?O2O!#GX%JQ!$^H%!$iN-Ig00cjS5S!$`r$FQ1?f?fAO2S5!$&u/5!$&u/!#3v$AfCO2S5U!sN$S5V!#F{0!#`X%@fBO!#`M25U!#7'/!sh&O2Q5V!#7'0!s@&!$4M5BfDO2S5!%&7%5XO!#7?$X!#7?3!sI&!$4?5CfEO2S5!$,p%5!$^v%5Z!#7S3!sI&!#`m/1?fDfFO2S5!$V=&!#7d/!s<+!#`v,1?fEfGO2S5!%&Z%5!%&p/5!%&p2F!$b?$!s:%p-0Q!#7s/!#Ue35A!#aO,j!#{I:gQ59!#ToL!#zi$!#Ti'!#zd44x!#z]~!#z]&!#at'o!#R^%!#z$Mx!s=Py!#:xF!#54'O7g00dJ!sW7f7O6!#SOD!#x&a1r!#b}85O!#Sa`i2m4__p!%$'$m!z96!#w<-3!#GI$4Q5E!#w5/1B!#<x,Q2|O2!#S#$Q!#ST$5>!#SM$BQ13f4!#SY%f5!$|n$!#3N-!s+2!#v>Bm!$uB&Q1?f=!$kC$?f>fJO2O!$za$Hf>fJf7f:fFfG!#Sc/!#90-!#9&:A!#90$!#7N45SQ5PO2Q!#766!$7`%5]!#76/n0112K01020101f1O!$<K$L!#9W,I!s+$N!s+$M!#97,12E01012112P12P!sF$E!sF9E12Kf0!t&&J!s+$E!w='Q1CQ26f7O1!%-F,5!$6[%5^!%-F%!t+$C!s+$!%-:;!s+$j!s+$4f0O!#~'$4o").
Qed.

Lemma set_ms_twice : forall s a b, set_match_start (set_match_start s a) b = set_match_start s b.
Proof. intros. reflexivity. Qed.
Lemma set_ms_self : forall s, set_match_start s (ds_match_start s) = s.
Proof. intros s. destruct s; reflexivity. Qed.

Lemma land_upper_both : forall a b, 0 <= a -> 0 <= b -> 0 <= Z.land a b <= b.
Proof.
  intros a b Ha Hb. split; [apply Z.land_nonneg; lia|].
  rewrite Z.land_comm.
  apply Z.ldiff_le; [lia|]. apply Z.bits_inj'. intros n Hn.
  rewrite Z.ldiff_spec, Z.land_spec, Z.bits_0.
  destruct (Z.testbit b n), (Z.testbit a n); reflexivity.
Qed.
