(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_lmatch_model.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_lmatch_model () := KReplay.lz_vm "##N7I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!sKG1C!v978eq_ind_r!u>=add!sC=sub!w982eq!w8>4lan!s{=6moduloC45stdpp9bitvector;definitions8bv_swrap!w&>N02!u0=b2z!sC=ltb!x&@3!uk29Datatypes4bool!uq>8ltb_spec!sh<8BoolSpec00!wy86eq_symK!tPA!up=6ltb_ge!sf=list01I4!sf&9micromega:ZM!s1';!s{%Proof!}+4!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!uvG3!sj<6option!yF8!tW23!sIE4!ulI3!y$<8B!u%&!sH6!|U-CZ!sT$Checker_soundK!#6N:1!~QB1!t:A=!t:0!sR6!|G&4find!#4$;i!#7_=4ones!vXI!#<B<9mod_small!sI<>pow_pos_nonneg!#9w74True!#7-=:pow!sf&!#5`A!yh7!#5`:2!utD5Psatz06!sOK!|D=3nat!sEC1!u2N!~kF7!w|=land_ones!sIBcomm!#:9<eq_d!#;a36Specif7sum!#<K%!x_73no!#Bk<8!tJ$0!#@u=7div_mo!#@y=mu!zP=3div!sC<=mod!zm$bou!|L>!sM$neg!sM25!wO$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!xsN3!zVK4!yD>3Pol!#9/E!sp&5!sOK7!#8oE7!{'E5!#3675Fals!#37>6ltb_lt!#6659SatDivModCZ_!x3$onneg!s,&!zRDlC99OSSVerify6!wM$s4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1P>Z_lmatch_model=swrap32_mod64!zz=opp!vTE6".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma swrap32_mod64 : forall x c, - 2^31 <= x + c < 2^31 -> bv_swrap 32 (x mod 18446744073709551616 + c) = x + c.
Proof.
  intros x c H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 31) with 2147483648 in H. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Lemma limit_mask : forall ss ws, 0 <= ss < 2^31 -> 262 < ws < 2^31 ->
  Z.land (bv_swrap 32 (Z.b2z (ss <? bv_swrap 32 ((ss - ws) mod 18446744073709551616 + 262) mod 18446744073709551616) + -1) mod 18446744073709551616)
         (bv_swrap 32 ((ss - ws) mod 18446744073709551616 + 262) mod 18446744073709551616)
  = (if ws - 262 <? ss then ss - (ws - 262) else 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_lmatch_model ()) [] "#$<ip%1p%2p%3p'2g0000S10Q10g000NS11g000iS12g001ES13f1O2S14g001cS15f1g002?S16g002\S17g003:S18g003_S19O1O1S1:Q!s@$4DS1;Q!s%,!sD$!s$&2O2S1<O2Q11Q15Q17Q18!sN'8!s%1!s{&=!s`%S1>!sk'S1?!to%@Q1<O2g004iS1A!uF%5GS1Bg005dS1Cf3f!t?$DQ1?O2!sG%6AS1E!s1&[S1Fg0079S1Gg007YS1Hg008@S1IQ1>O1S1JQ!su$8^S1Kg009;S1Lf4Q1Gf0!u4'!s%~!s%v!uL$M!wY-!s$JS1N!sKE!s$ES1OO2S1PO2O1g009XS1Q!xZ%2O2Q1OO2Q1P!xC$:6S1RQ10Q1LQ1Cf3!x2$S1Sf4O2S1TQ1Cf4Q1SO2Q13n010!s#$20000O3i201zpB0120g00:VQ1Cf2!sg&Uf3!t-$;8S1V!zC$!s8$Q12f3Q1UO2!t?$!s:$O3Q1TQ1RQ!sO&!t@$!sk$Wf5!sY%5Q1WO2Q!yi$Q1FQ1GQ1HQ!yM$Q1KQ1Lf7!s:$BQ1Cf7f6O!tU'X!uc$S1YO2O1Q!u{5YO2!tH$0f1!sa$Q1Cf6!sb$!uh8f!|^%Cf5!t-&Z!t:%A!tf$X!s+$!tr=8f0!tU8f0O2Q1Cf8!tQ&!tL$O3!vx+;\S1[!tu$!u^$XO2S1\g00<8S1]!t<$0!~H$E!sJ&1f0O2S1^Q1]O3Q12f1!}W%_pB1000Q12f0f1!vn&!sX$2!~I%`!sX$!sL%S1aQ1_!sI,!~C&b!sI-g00<X!t<%f0n20!vK'1!vL$000i211y!u=$1i221x!s1$2!u$'apB1121!s+$2f0f8!x-&8f7!x-+c!uO$2Q13f8O2S1dQ15f8!~r$NO1S1eO2S1f!sH$!sb$9f8!sb+gf9O2f6!se&:O2S1hQ15f;Q!s]%ip-!tW%0g00=8S1jg00=XS1k!|C$>DS1lQ!s3'dS1m!sP%?BS1nQ10f2O2f1g00?`S1oQ10O1O4S1pg00@>S1q!s8$g00@\S1rg00A@S1s!s;'AkS1tg00BJS1uQ1ug00BjS1vg00CJS1wQ!sQ&Q1tQ!sG$Q!sB%nS1x!sB:DRS1y!tq%E=S1z!uQ$!v#${g00E`S1|g00FGS1}!sA$!#8K%2S1~O4g00FjS20O7S21g00GJS22!t77f4O6S23O7S24g00GnS25Q1uO1Q!tg9Q!tb'HPS26!s1%I3S27!tR$!tX%9O2S28Q1~O3Q1{O3S29g00IVS2:Q28O4Q20O7O8g00J=!t2,vO2S2;g00J_f0f2g00KQQ1Rg00KkS2<!{E'g00LKf!wt$Q2<O3dg00M!tL%3f1O3O4S2=i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!{6$6i274__x2!s4$7i284__p!sB%8!yy+!{-$@!tT$!zk+!}M$!wj%2>f1O2!|e%!{w$6!s+$7!s+$8f0Q15f<!zv$f<f=f:O4i297__arith!tc$9i2:2H!tE%:i2;2H0!s2$;!}W%n201!}U+!s/&O3!s`$;O4!~E']Q1\O3g00MVS2?!s9'R!#5':f0!#4|5S2@Q1g!#5$$9!#5,%?O2O2S2AO3i2<1b!tg$<!#65&FQ1cg00N2!~5$MO1S2BO1S2CO2S2D!#6R'f0Q2A!#5l&S2E!se'GQ1cQ16Q1:Q2BO2S2FO2S2GQ!sH,c!s2$1Q1dQ1f!uB'g!st$f6Q1hQ1i!wk'j!~O$Q!~W&Q1pQ!~#&!{E@Q!zo$NPS2HQ!{@%28!s/&1~!{9&IO3!{0&Q2;Q2=!z%%!yu%!yl%!yd%!y\%!t^'!tz%!yD$!#7Y%?!vx%0!yW$!yS&J!#8}$!yM,f0f<f=O2!y0%!y&%!x|CQ2Gg0!~_$K!vQ$Fg00OZ!vu'Q15Q13Q1:!{#&3!w3&L!s?&2F!z}-!#9[$!sV'S2Mg00PBS2Ng00P^!sy%f1!x:$000i2=2Ha!tm$=Q2MQ2N!t0'!sz/12=!x2$hQ15f:!#7i$2O!#8m'!vC&;f:!|a+P!u+%2P!so$O2f8!#8Y%<O2S2QQ15f=!sn&R!#8Y-QBS2SQ1kg00QbS2Tg00RNS2U!sD%S7S2V!s1&`S2WQ2Wg00T?S2XO1O1S2YO2S2ZQ!sV$Q!sQ$Q2WQ!sD$2S2[!s9'XO2S2\O3S2]!}$$T^S2^O2!zA'O3S2_!zF8r!zF9!z]@IQ1|!#6I+S2`Q!#7\'!su924!sHC!t?A8Q1|Q!#9z%!w$$a!tJ+b!t$,w!t$U!sz&3O2S2cQ2:Q29!t$+d!}[CQ1|g00UJ!so-!yE$IQ1MO1!}W+O7O8O8O8!}_G!#8535Q2Jf0O2S2e!#N=&?f2O2f!u%$fQ15f2!v2&g!z|33f4!z|+hO2S2i!sv$h!{#&!|n/!#8y@>!#8y$>f?f8f<f1O6!~hD1!~h,i2>6__sat0!s\$>i2?!s6%1!s6$?O3O6Q2Dg00UmQ1cQ2B!#6\+2L!#6Q+!#6K2!#A[$!#6PI!xK$!wk%2BO2!#6:AQ2Lf0!#5DN!u:$1FQ2CQ1cO2g00VP!s3'O6Q1Lf8!s2$f0!vZ&;Q1YQ2KQ1XQ1!#3}+!#F%$5f7!w7$!x>-c!#61%cQ1OO2O2f5!sW&9O2Q2O!yG,!~DP!}og!}7E!|WH!|O'OO2S2j!|Hf2eQ2fQ!{{%!{_+!v[%!{_Kif;f<f5f9!{XSO3O6i2@1H!sO$@!#@f$2f6Q1Z!y2$W3!xf$!#R1$WSS2k!#=1&!s<$3S2lg00X3S2mQ2lO1O2Q!sI,c!sI&nQ2mQ2nO1!#P2>9!s:$g!vv&o!#Qm82oO2!s{$f!#>a'g!t3&p!#A'&3!s+$!t7=;Q!#Uu$Q!#Up7!st$!v'$0!sw5f0!sE01Q1hQ2O!t;'3!tX&qf8Q2QQ2R!~geHQ2c!~_Dq!~_Q!v49:!xS$!v46S2r!xn'XLQ2rO1O6!#7\%:!~2$!#7\$sf0O6i2A1E!tN$A!y`$2mQ2pO1g00XnS2tQ2s!x5&m!vR'O!vR&uO1S2v!s<&2P!#^T$YOS2wQ1Og00YlS2x!s?$!{~$Q1G!s3'S2y!#D3%!#TG$ZIS2z!sC'!#CC&!sN${!#4T,!#Y%&<f;!u9+|!sN&}!s^%2}!};0g00[0S2~Q!sN&!t%$!u5$2S30!#;8&O!t%,=f<!t%'31!t%%3!#Lt%3!y}$!t%0WS33Q!sN&Q2u!v$'x!ss&>f=!ss+4!ss&5!zK&!si&\=S36Q!sD&!si,!t^+?f>!si+7!si&8Q37!si'Q2xQ!s?&!s^0@f?!s^+9!s^&:!sH$!#8Y&A!v+$fA!#8Y%E!#\D%B!sg&B!sG%!sg$;!vr%3f?!sb&C!sb%D!#>X$3<!#?7,!#5s$!#Eg%\cS3=!#E23!s%/YO1S3>O1S3?O1S3@O1S3AO1O2S3BQ!#FC&]O!s-%^8!t-$!{R'!sy&3@O2O3S3C!s6'!u&$DO3O3Q!tL23AO2S3EQ2[O3Q2TQ2]Q2^O2!z[$!u&$!sW,3CQ2\!sL&!tU&^Y!s-%_B!tU$!ww$!sI$!sW%!t~&Q3E!tB1>O2S3FQ2ZO3!s$%!tB&!#Gb+O3!#3s+m!t&$!s+%nQ10f4O2f2!#43&O4f1!s>&3O2O4!#H6C!#G4VcQ1|Q!#;k'!#F~_!#Fs%!#IA'3G!#HXF!#=7/!#IPC!s=8g00_kS3H!u%Vj!#7h/O6Q!#[yFQ26!s+$!#SL'!#[r$!#oP%2S3I!#[t&3J!t-$!#\K%`O!tB&!sW&=O2O3Q28!#IT+!uwD!u[W!tS&!u[7!yHV1~!xT$!ur$3I!u]$!yS4!s}:!#CY9!#`[86O6!uMB!#PH$!#N|&!tNF!#IKE~!uB4!{$B!xM'!w+$j!x8-!s$,!#EHFi2B4__x!#@G$Bi2C4__x4!s4$C!#Ed2!#6u%!#;s$4Q15f1!#;N/Q2ug00a2S3K!#X?&!#:I$hQ1BQ2wQ1Of5O2f2!#=++!sH-3O3Q!s_,2f4Q1ZO2Q11f8Q15f6!#8U%L!#;n$13!#m|$EQ10f6!#9H+7!#ic'!#9E%!#GN7!#G`BB!s+$C!#PM,Q1?fEO2f6fEfFf5f:f;f<f?fCf2O;!#BB$i2D2H!vu%Di2E2H!w/%E!#Pc>F1r!sc$Fi2G1q!s1$Gi2H2H!wq%Hi2I2H!x'%Ii2J2H!#]U$J!s+$:!s+$;!#=d+!#A{&1B!s1'O3!#F%&B!#AL'3M!s7$!#G,<<!#qJ?!#Fd,!#q7&;Q3MO2S3NQ2<!y?'!#q2'^Q2<O3Q15!#p`%3O!xR'5!v8%!sO'`!sO$!sC%S3PQ3O!s@'b!s@-g00aO!#po@K1m!tp$Ki2L1n!s1$L!te&3P!xB$K!s+$Lf0f<!v8$!#Cf%3Qg00ao!#CN+!#_Y$|!s1+!s<-1G!#B/&S3R!#`v12t!#C6+!#F8&34!{k+Q35O2Q3R!{m-2z!#B}+!#Ec,3!{3$5Q38!|w2~!#Bn'!#E7-3!#bh%3:!#Ds/Q33Q!#B~%!#Dn5Af@!|@&S3S!uX&!#Dk'Q36Q!s<'!#Df-!#C4%Q3;!#DR/!s<&1!#DR,CfB!}G/!y2'!}x$DO2Q3<Q15fE!}x,E!s=$!}x,2fB!sU&F!v'$fG!~h$!#4E,!#ho=!#8_P3!#9xC!#8G-S3T!#7VM1|!#=T&9!#7V0!#_8W1f2!#6~%eO2S3UO!s5'BQ2>!yB0!#^M9Q1?fHO2fHfIfFO4!#P4,D!#4dB!#4_$!#4Z$!#4T$!#4N$!#4H4!s+$>O!#pa22<Q3NO3Q!#p\$2<!#p\/2@Q1B!|M'O!#3v,<g00b`Q3QO1Q1Lf<Q3Q!#\y/2y!s3+Ai2M2N!#P}$Mf0O1i2N1si2O1en200112N01021112O1112L!s\$N!sV$@f0O1n200212<!up%2!uy$!s'$i2P2b!ux%P!s+$<!#6;,GQ1D!{K&?O2O2g00cB!s:$?!{Z,3!wq%3!#^[,g00dhQ1eO1S3V!{l&4!sO%!}L$W!sY$Q3W!sZ$O2f!sr'5O2Q3!#51&!#Jy$!#Jh&Q3D!#J?&ZQ2\!#J0'!sM4FQ2]!sB'!#JJ7!|\\1Q!|/1!#_aD!#EQ9G!#J<^g00e!#5G$aO2!#j;/!#`_F!#Cl,!#B2L!}[+Q1@Q!}R$3U!wx&2!xb'Q3VQ2h!xG%2h!xG&!#@$@f0f7f8f5f1f2O5!tE$!}h%;!zw&!#`YAQ2Hw!sP$Qi2R2Hs!s2$Ri2S2w!s2%Si2T2s!s2%To").
Qed.

Definition lm_next (P : arr) (wmask limit : Z) (s : deflate_state) (cur chain best se1 se : Z)
  : deflate_state * Z * Z * Z * Z * Z * bool :=
  let cur' := arr_get P (Z.land cur wmask) in
  if limit <? cur' then
    let ch' := wrap32 (chain - 1) in
    if negb (ch' =? 0) then (s, best, se1, se, cur', ch', true) else (s, best, se1, se, cur', ch', false)
  else (s, best, se1, se, cur', chain, false).

Definition lm_early (W : arr) (ss cur best se1 se : Z) : bool :=
  negb (arr_get W (cur + best) =? se) || negb (arr_get W (cur + best - 1) =? se1)
  || negb (arr_get W cur =? arr_get W ss) || negb (arr_get W (cur + 1) =? arr_get W (ss + 1)).

Definition lm_len (W : arr) (ss cur : Z) : Z := lm_cmp_loop 33%nat W (ss + 2) (cur + 2) (ss + 258) - ss.

Lemma lm_body_eq : forall s cur chain best nice limit se1 se,
  longest_match_body s cur chain best nice limit se1 se =
  (let W := ds_window s in let ss := ds_strstart s in
   if lm_early W ss cur best se1 se then lm_next (ds_prev s) (ds_w_mask s) limit s cur chain best se1 se
   else let len := lm_len W ss cur in
        if best <? len then
          if nice <=? len then (set_match_start s cur, len, se1, se, cur, chain, false)
          else lm_next (ds_prev s) (ds_w_mask s) limit (set_match_start s cur) cur chain len (arr_get W (ss + len - 1)) (arr_get W (ss + len))
        else lm_next (ds_prev s) (ds_w_mask s) limit s cur chain best se1 se).
Proof.
  intros. unfold longest_match_body, lm_early, lm_len, lm_next, MAX_MATCH. cbv zeta.
  destruct (_ || _); [reflexivity|].
  replace (258 - (ds_strstart s + 258 - lm_cmp_loop 33 (ds_window s) (ds_strstart s + 2) (cur + 2) (ds_strstart s + 258)))
    with (lm_cmp_loop 33 (ds_window s) (ds_strstart s + 2) (cur + 2) (ds_strstart s + 258) - ds_strstart s) by lia.
  destruct (_ <? _); [|reflexivity].
  destruct (_ <=? _); reflexivity.
Qed.

Definition lm_restG {A} (K : deflate_state -> Z -> Z -> Z -> Z -> Z -> A) (stop : deflate_state -> Z -> A)
    (P : arr) (wm limit : Z) (s : deflate_state) (cur chain b e1 e : Z) : A :=
  let cur' := arr_get P (Z.land cur wm) in
  if limit <? cur' then
    let ch' := wrap32 (chain - 1) in
    if negb (ch' =? 0) then K s cur' ch' b e1 e else stop s b
  else stop s b.

Definition lm_tripG {A} (K : deflate_state -> Z -> Z -> Z -> Z -> Z -> A) (stop : deflate_state -> Z -> A)
    (s : deflate_state) (cur chain best nice limit se1 se : Z) : A :=
  let W := ds_window s in let ss := ds_strstart s in
  if lm_early W ss cur best se1 se then lm_restG K stop (ds_prev s) (ds_w_mask s) limit s cur chain best se1 se
  else let len := lm_len W ss cur in
       if best <? len then
         if nice <=? len then stop (set_match_start s cur) len
         else lm_restG K stop (ds_prev s) (ds_w_mask s) limit (set_match_start s cur) cur chain len (arr_get W (ss + len - 1)) (arr_get W (ss + len))
       else lm_restG K stop (ds_prev s) (ds_w_mask s) limit s cur chain best se1 se.

Lemma lm_loop_S : forall f s cur chain best nice limit se1 se,
  longest_match_loop (S f) s cur chain best nice limit se1 se
  = lm_tripG (fun s' c ch b e1 e => longest_match_loop f s' c ch b nice limit e1 e) (fun s' b => (s', b)) s cur chain best nice limit se1 se.
Proof.
  intros. cbn [longest_match_loop]. rewrite lm_body_eq. unfold lm_tripG, lm_restG, lm_next. cbv zeta.
  destruct (lm_early _ _ _ _ _ _).
  - destruct (_ <? _); [destruct (negb _)|]; reflexivity.
  - destruct (best <? _); [destruct (nice <=? _); [reflexivity|]|]; (destruct (_ <? _); [destruct (negb _)|]; reflexivity).
Qed.

Lemma lm_curs_S : forall f s cur chain best nice limit se1 se,
  lm_curs (S f) s cur chain best nice limit se1 se
  = cur :: lm_tripG (fun s' c ch b e1 e => lm_curs f s' c ch b nice limit e1 e) (fun _ _ => []) s cur chain best nice limit se1 se.
Proof.
  intros. cbn [lm_curs]. rewrite lm_body_eq. unfold lm_tripG, lm_restG, lm_next. cbv zeta. f_equal.
  destruct (lm_early _ _ _ _ _ _).
  - destruct (_ <? _); [destruct (negb _)|]; reflexivity.
  - destruct (best <? _); [destruct (nice <=? _); [reflexivity|]|]; (destruct (_ <? _); [destruct (negb _)|]; reflexivity).
Qed.

Lemma lm_len_bound : forall W ss cur, 3 <= lm_len W ss cur + 1 /\ lm_len W ss cur <= 258.
Proof.
  intros W ss cur. unfold lm_len.
  pose proof (lm_cmp_loop_bound 33 W (ss + 2) (cur + 2) (ss + 258) ltac:(lia)) as B.
  replace (ss + 258 - (ss + 2)) with 256 in B by lia. specialize (B eq_refl). lia.
Qed.

Lemma cmpk_mis : forall k W sc mt j, (1 <= j <= k)%nat ->
  (forall t, 1 <= t < Z.of_nat j -> arr_get W (sc + t) = arr_get W (mt + t)) ->
  arr_get W (sc + Z.of_nat j) <> arr_get W (mt + Z.of_nat j) ->
  lm_cmpk k W sc mt = (sc + Z.of_nat j, mt + Z.of_nat j, false).
Proof.
  induction k as [|k IH]; intros W sc mt j Hj HE HN; [lia|]. cbn [lm_cmpk].
  destruct (Nat.eq_dec j 1) as [->|NJ].
  - change (Z.of_nat 1) with 1 in *. destruct (Z.eqb_spec (arr_get W (sc + 1)) (arr_get W (mt + 1))); [contradiction|reflexivity].
  - rewrite (proj2 (Z.eqb_eq _ _) (HE 1 ltac:(lia))).
    rewrite (IH W (sc + 1) (mt + 1) (j - 1)%nat ltac:(lia)).
    + f_equal; f_equal; lia.
    + intros t Ht. replace (sc + 1 + t) with (sc + (t + 1)) by lia. replace (mt + 1 + t) with (mt + (t + 1)) by lia. apply HE. lia.
    + replace (sc + 1 + Z.of_nat (j - 1)) with (sc + Z.of_nat j) by lia. replace (mt + 1 + Z.of_nat (j - 1)) with (mt + Z.of_nat j) by lia. exact HN.
Qed.

Lemma cmpk_all : forall k W sc mt,
  (forall t, 1 <= t <= Z.of_nat k -> arr_get W (sc + t) = arr_get W (mt + t)) ->
  lm_cmpk k W sc mt = (sc + Z.of_nat k, mt + Z.of_nat k, true).
Proof.
  induction k as [|k IH]; intros W sc mt HE; cbn [lm_cmpk]; [f_equal; f_equal; lia|].
  rewrite (proj2 (Z.eqb_eq _ _) (HE 1 ltac:(lia))). rewrite IH.
  - f_equal; f_equal; lia.
  - intros t Ht. replace (sc + 1 + t) with (sc + (t + 1)) by lia. replace (mt + 1 + t) with (mt + (t + 1)) by lia. apply HE. lia.
Qed.

Lemma cmp_round_mis : forall f W ss cur i j, (1 <= j <= 8)%nat ->
  (forall t, 1 <= t < Z.of_nat j -> arr_get W (ss + 2 + i + t) = arr_get W (cur + 2 + i + t)) ->
  arr_get W (ss + 2 + i + Z.of_nat j) <> arr_get W (cur + 2 + i + Z.of_nat j) ->
  lm_cmp_loop (S f) W (ss + 2 + i) (cur + 2 + i) (ss + 258) = ss + 2 + i + Z.of_nat j.
Proof. intros f W ss cur i j Hj HE HN. cbn [lm_cmp_loop]. rewrite (cmpk_mis 8 W _ _ j Hj HE HN). reflexivity. Qed.

Lemma cmp_round_all : forall f W ss cur i,
  (forall t, 1 <= t <= 8 -> arr_get W (ss + 2 + i + t) = arr_get W (cur + 2 + i + t)) ->
  lm_cmp_loop (S f) W (ss + 2 + i) (cur + 2 + i) (ss + 258)
  = if i + 10 <? 258 then lm_cmp_loop f W (ss + 2 + (i + 8)) (cur + 2 + (i + 8)) (ss + 258) else ss + 2 + i + 8.
Proof.
  intros f W ss cur i HE. cbn [lm_cmp_loop]. rewrite (cmpk_all 8 W _ _ HE). change (Z.of_nat 8) with 8. cbn [andb].
  replace (ss + 2 + i + 8 <? ss + 258) with (i + 10 <? 258) by (destruct (Z.ltb_spec (i + 10) 258); destruct (Z.ltb_spec (ss + 2 + i + 8) (ss + 258)); lia).
  destruct (i + 10 <? 258); [|reflexivity]. f_equal; lia.
Qed.
