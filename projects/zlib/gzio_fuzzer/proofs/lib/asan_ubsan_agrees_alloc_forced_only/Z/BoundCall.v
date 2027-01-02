(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/BoundCall.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeZ RefDeflSafeG RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflProgress.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BoundArith BoundDefs BoundFw BoundTfb BoundMc BoundSlow BoundCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_BoundCall () := KReplay.lz_vm "##G3I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface6wrap64C56Stdlib6ZArith6BinInt1Z3sub!ta83and00!s^<2leK!u^?1!s`>t!t\=pow!s}@2!sD=8positive!sKI3!tS=addC!v176eq_ind!s_<6modulo!x6x:!x6%_modC4!tN&9micromega9SatDivModCZ_mod_nonneg!s,&!u#<>pow_pos!sN&!xv84True!xw>:pow!t6C7div!u0%!z#7no!y#>mul!sC=div!sC<=mod!uR$bou!wz>!sM$neg!sM25!vu$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!uc19Datatypes4list01I!x55:ZM!s1';!tv%!yU$!#3;3!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula04!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vt8!sI24!sIE2!tbD3Op201K!uqA1!vX<8B!uJ&C!z,@CZ!sT$Checker_soundK!#:H:1!wO=bool00K!sFA1!tZA=!tZ0C!z?<4fin!#3Y,7Classes9MorphismsMtrans_co_eq_inv_impl_m!sE&!s`5?Relation!s6&=eq_Tran!#9$$!t8?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!ugE<eq_R!sUM8symmetry!t$IS!sT%ic!u6??eq!va&!ub3!zC-8!#<w$_r!#9h<add_mod!#4OE7!}\E!sIF1!#@E=N02!#<I75Fals!#<J>9mod_small!u>F8!#3QH5!}S<6option!#4BJ3!tbF5".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac fit3_l2_prune :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ?fit3A -> ?fit3B |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : exists _, _ |- _ => clear H
         end.
Local Ltac lia ::= first [ solve [ fit3_l2_prune; Zify.zify; xlia zchecker ] | Zify.zify; xlia zchecker ].

Definition AposI (IN : Z) (s : deflate_state) : Z := IN - ds_lookahead s - (ds_strstart s - ds_block_start s).

Record HI (ds : deflate_state) (z : zstrm) : Prop := {
  hi_dd : DD ds;
  hi_lvl : ds_level ds = 6;
  hi_strat : ds_strategy ds = 0;
  hi_lbs : ds_lit_bufsize ds = 16384;
  hi_ws : ds_w_size ds = 32768;
  hi_shape : SHAPE ds;
  hi_cov : ds_status ds <> FINISH_STATE -> COV ds;
  hi_apos : 0 <= AposI (zs_total_in z) ds;
  hi_budget : zs_total_out z + Mloc ds <= phi0 (AposI (zs_total_in z) ds) + paid ds;
  hi_gz : ds_gzhead ds = 0;
  hi_ins : ds_insert ds = 0 \/ ds_status ds = FINISH_STATE }.

Lemma wrap64_sub_inj : forall a b c, wrap64 (a - b) = wrap64 c -> 0 <= a < 2 ^ 64 -> 0 <= c + b < 2 ^ 64 -> a = c + b.
Proof.
  ltac2:(KReplay.run1z (kr_t_BoundCall ()) [] "#$'Vp%1p%2p%3p'2g0000S10Q!s%$g000NS11!s1&hS12g002DS13f2f1O2O1Q12f0O1O3g002aS14g003<S15g003XS16f3O2g0046S17f3g004Rg004oS18g005MS19g0062S1:O1O1S1;Q18Q19!s%4!sE$!s$'S1<O1S1=O2S1>O2O2Q14Q15Q16g006WS1?f2f3O2S1@O2Q17Q1@Q!sO%S1Ag0074S1B!u[$2Q13f5f4O2S1CO1!s:$1Q10f0Q12f4O1O3i201zpB0120f2g007PS1DQ1C!sx$S1Eg0080S1FQ1CO1O6!sf%Q1EQ12f3O1O3Q!t:'f4!t0-Q1DQ13f7f6O2S1G!st$f0O3!t8&0Q1Df4!t2&HQ1F!t[$6!sb06f5O2!sI$Q1H!wJ$9PS1If5!s:&5Q1!sI&5Q16!sr&J!s4'Df7!s9&KO2pB1000!s+%g00:AQ1;Q!w#%L!v_$6Q1;!sp,=!vu&!s{'M!sf/S1N!sN';O2S1Og00:iS1Pg00;E!t#%f1!u`$000i212Ha!ul$1S1QQ1OQ1PQ1J!sx+!s>$RQ1IQ13f:f9O2S1S!uX-Q1SO2Q!uN-Q13f<f!tI$T!tn&U!uX4;iS1VQ13f;f:O2S1W!sP$g00<J!w&'>Q16O3S1XO1S1Y!s<'TQ1?g00<cS1ZQ1>g00=@S1[Q!t:&O2Q1UO2O3!t8+=]S1\!sE'Q1M!zj+!ty&=f<O2S1]!ty&^O2S1_!v|$^!sx&!sq+>DS1`Q!sQ&!sI$!tr$2S1a!s|$!s7%!s|$>f!x'$b!s|&c!vL&c!sV$!sy/kS1dQ!sN&Q1X!u]'[Q13f?f!sc$e!sk&f!v/$!sa+?QS1gQ!sD&!sa-!tN$@f?O2S1h!sa&iQ1h!sa'!t'$!s?'j!sY,Af@O2S1k!s@&l!s@$Vf!}q%Q!wH'fAQ1?Q!wB$Q1[fA!w<+D!s2+!t7,\!s:&!w=2fB!t2&m!ve&m!w00Q1`!sH&Q!vw1f!~S'n!vm&n!vm0Q1d!sH&!vg/fD!s9&!vZ+Q1g!s;+!vT,fE!s9$fE!vF-!s:&S1o!sJ&F!s6&p!s6$!uH+?fGfHO2S1q!uG&q!t,&!t&%?Q13fJfIO2!s&$JO3fD!sa,IfJO2S1r!sa&?fJfKO2S1s!sj&!t4&fM!sG$fM!t%5NfMO2!s&$NO3fI!sV&O!sV%P!sV&!#9I%@7S1tg00@WS1uO1g00ACS1vQ!s3'c!sM%BAS1wQ10f2O2f1g00B_S1xQ10O1O4S1yg00C=S1z!s8$g00C[S1{g00D?S1|!s;'DjS1}g00EIS1~Q1~g00EiS20g00FIS2!#:x%G4S22!s1&W!s-%H:S23!u%$:O2S24Q!s4&!#:#%2S25O3Q25O3g00H]S26Q24O4g00IDS27O7g00IdQ!tX&Q20O2S28g00JFf!#9<$K8S29g00KRS2:g00L2S2;!vu%!s6%Rf!ur$Q2;O3dg00M>!tP$6f1O3O4S2<i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6!wc%!xA00f1O2!s&$0!zN$125!s+$6f0fQfRO2i277__arith!t/$7i283H1!sx%8i293H1!t;%9f1f0O2n20010!s#$12!s/&i2:3H10!sM$:i2;2H9!s2$;!sY?<2r0!tA$<i2=2q!s2%=i2>2H8!s2$>i2?2H7!s2$?i2@2H6!s2$@i2A2H5!s2$Ai2B2H4!s2$Bi2C1r!s1$Ci2D1q!s1$Di2E2H3!s2$Ei2F2H2!s2$Fi2G2H1!s2$Gi2H2H!tP%Hi2I1H!s1$Ii2J6__sat!sA%Ji2K!s6%!s]%Ki2L!s6%!sy%Li2M!s6%!t=%M!wQ-Gf6O2f7O3!we08f7O2S2=!s,%>f8!zH$M]!x5+!{f$NW!z>%1Df9!#3?$2?Q1D!sj&9f8O2f8O2S2!#6b$g00OG!xz'0i2N1b!xb$Ni2O1a!s1$OS2Ag00P4S2B!sP+!sK%!tF'Q!s@,!s7&!s-&O4S2CO4S2Dg00P[Q2AQ!s1$QQS2E!ss32CQ!s;,!uG+RH!sp&O4O3!uM%2@g00S7!sN1Sb!tY&@f9f0O6Q1>!#=B$TQS2F!sR$>O2O:!v'%f7!u|%!#Bc$S2HQ2HQ!sM%2HO2O9i2P5lemm!#@5$Pf0g00U=S2I!sp$!vn%DQ2=!sf&JQ1KO2!#5M+1!#E#$2H!#Cd&S2KQ!sc'f!#Az%2L!sR+!td&!sD$8!sD&M!sw'!sl,!#E-&!sS$6f7!sH&S2NQ2KQ29!u6$NO2!tp&2L!te,g00U[S2Of6f!#:y$I!tU+P!#7d%6O!#B3,2M!#Aw0S2QQ1LQ1NQ1QQ!#B{%!#Ax$!#9M&W!se&_!s]/Q1V!#A?+!#B0']!#=g-!#@l&O2Q1^!#=a/!#A-+!#=b-cO!#:T$c!s\&!#=X'!#@b+!#AR1!#@\%2R!t{%2R!#=Z2!#@a5j!#=T0!#@M&!sH-lQ1k!#@o/k!xn,DQ13fBfAO2S2S!s=,V!#@''!#@i&B!#@i/B!v#+m!#@b0B!u~6n!u~&n!u~3!#?x'!#@X0!#?f$S2T!u|&T!#@X3!#@03o!#@Q1E!sG3pfF!#@J-F!ux-fG!s3,!#@D,HfIO2S2U!u3%2U!v-'fE!sJ's!uN&?fKfLO!|c'!#?y&!{D$7fN!s^+!zo&fP!s?%Q!s?&tQ1uO1Q!#?M%Q!#?/%Q!#>}+V<!#=C'1}Q1~Q1~Q20Q1{!s=8!#>x&V`!s-%WCS2V!uR$;!|j$WfQ1<O1O3S2WQ26Q!sC&6O2S2XO4Q27O7O6Q28Q2<pB212!#8U$!#8K$4Q1Xg00XD!vh%f!#99$7!#<F$!#<?B!#<8$!#<2B!sx$!tH%=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#;9%!s+$J!s+$K!s+$L!s+$MS2YO4O6Q2Jf1O6Q1DQ2>!w\%2OQ2=!#4-$!sJ%O!u}%I!yf'K!#52%5!#4;$>O2!#SS'2MQ2Kf0f8g00XaS2Zf8!sn$PQ2QQ1I!#;5%!x{&9O!#P-/f;!|20!zo'IQ1?f8f9O2S2[!|+&\!#5V&[!si1Q1?f:f;!td'!#5r1]!#5r3!#OC%2^!sh']!sv/2R!sh3_Q1V!#4o&S2`!#6',e!#3%,fO2!sb$!}''S2aQ1\!#58+b!#3%0i!|Y&i!u'0S2cQ1`!#NO'2d!#300l!vd&l!~~0S2eQ1d!#5;&S2f!#PH/!#5;'!#35'S2gQ1g!s?'S2h!#P=2CfBO2S2!ti%Q2i!s_,j!sx$!s?%S2k!sY,DfC!wF&S2!#P:%Q1?fCfD!s=+m!vW-?fDfEO2S2n!#9e/2!#6/&!zX$!s3'!tM,oQ1\!s>'S2p!#Tn3?fEfFO2S2!#N0$S2!#M]%2r!w+2sQ1`Q!sL+t!#:53?fFfGO2S2u!sI&v!w@%2v!w@2wQ1dQ!sL+x!#Tb0q!w@5yQ1g!s?'S2z!w@0!#6p&2U!sV,{!v5$!s?%S2|!w7'!uF%S2}!w1%fL!t8&!#:Z&M!#:Z/M!vt,!s2&S2~!#:d0!#PV&!#TH0!#7q$S30!ve%30!ve0Q1`!#8;'!#:n0O!s^&1!vT%31!#:n3!sH%!#TH/P!vL3Q1g!s;+!#TH,!#9=$fQ!#:|-!#9Q&!sG$R!tL&!#=o&Q!v;2R!v;0R!v;'3!#WS1R!v18!|C&33!v1&3!v14S!v18!#^;%34!v1&4!v14T!v15U!v17U!v15V!v1%V!v1/V!v1/W!s3,!#>/,XfYO2S35!uA&!#c0&!#=f&[!s>$f!#6}$O2fU!s`,Zf[!yg%7Q1?f[f\O!#>K2^!sc%^!s=2_!s=%_!sz'Z!s>&`!s>%a!u?%Wf5O1!#79'fG!vE'fYf2!s?/A!v^,0!#?>4wQ10f!zA$!#?@'YDS36!#?CSQ24g00YhS37Q2W!#>q%S38g00ZOS39Q1~O1Q!t#XXg00[1S3:Q24!t#+;Q!sz&g00[XS3!#AE83;Q38O7O8O8!#@K:!#V]$!v;$7f!}s%!vX&1!w[/!x8%f!#<-6!#Vk$f0fef3f4O!s~%7i2Q!#S$$!#U,$Qi2R!s6%!#U1$Ri2S3H2!#V|$Si2T3H2!#V|$T!#VI>U3H2!#Aj$Ui2V3H1!#V}$V!sZ?W2r!uh%Wi2X2q!s2%Xi2Y3H1!#V~$Yi2Z3H1!tx%Zi2[3H1!tu%[i2\3H1!#W%$\i2]3H1!#W&$]i2^2r!#Uu$^i2_2q!s2%_i2`3H1!u|%`!s+$!t3%9!s+$:!s+$;!s+$!#CWvMi2a!w-%!tu%ai2b!s6%!u:%b!s+$R!s+$Qi2c!sB%!tp%cO3!#no&f8Q2N!#CC+H!y6$!s?$:!#oZ/2GQ2ZQ2G!#QJ%7!yV/7O!#Ai-?!#CE12\Q!#BV12^Q2_Q2`Q2aQ2bQ2cQ2dQ2eQ2fQ2gQ2hQ2jQ!#?6$!#>}$2mQ2oQ2pQ2sQ2tQ2wQ2xQ2yQ2zQ2{Q!#;O$!#;D'J!th&!#8/&K!#8//K!{=&Q1D!s2+!#86-!s:%!#862!#<@$S3!#pk%3=!|'0Q1`!#<b'!#86,2~!v?%2~!#8+3!#<O&!#8+,!#<&&!#8+/N!sN231fO!#7}-!#<#&0Q1D!#fL-!#7},QfRO2S3>!u0&!#IW%!sH/RfSO2S3?!sH&?!uR&f!#s1'?fSfT!#80,TfUO!#802W!sD$!#9Q'!t,-VfWO2S3!#x=%3!#x=&fS!s`&Y!s`%Z!s>$fP!#8;0@!#7z/!#7}5y!#7v&!#6pX!vM$24Q25O3S3AQ!#7z0BQ!#7u`Q3:Q3A!su+C!su,!#7k9CQ3B!#7kF!s+$!#gB'!w[$!#:{%!}K+Q1?f1f2!w}%A!#7l4!#gY'\f[f6f7O!#3L$7!#3<&012Z!s+$[!#R1A\!s+$]!#R1A^!s+$_!s+$!#6&~!#6&9!s+$a!s+$!#5n/!#5^,9Q2GO3f0i2d2E!w:%d!s+/i2e1!t4%e!s+%i2f2Hc!ut$f!s+$!#:t$ei2g1!s=%g!s+$N!s+$Oo").
Qed.

Lemma entry_fields : forall ds c,
  let s0 := set_strm ds c in
  ds_level s0 = ds_level ds /\ ds_strategy s0 = ds_strategy ds /\ ds_lit_bufsize s0 = ds_lit_bufsize ds /\ ds_w_size s0 = ds_w_size ds
  /\ ds_status s0 = ds_status ds /\ ds_wrap s0 = ds_wrap ds /\ ds_strstart s0 = ds_strstart ds
  /\ ds_lookahead s0 = ds_lookahead ds /\ ds_block_start s0 = ds_block_start ds
  /\ ds_pending s0 = ds_pending ds /\ ds_bi_valid s0 = ds_bi_valid ds /\ ds_strm s0 = c
  /\ ds_pending_buf s0 = ds_pending_buf ds /\ ds_sym_next s0 = ds_sym_next ds /\ ds_match_available s0 = ds_match_available ds
  /\ ds_match_length s0 = ds_match_length ds /\ ds_match_start s0 = ds_match_start ds.
Proof. intros ds c s0. subst s0. repeat split; reflexivity. Qed.

Lemma zlength_cs_output : forall c, zlength (cs_output c) = Z.of_nat (length (cs_out_rev c)).
Proof. intros c. unfold cs_output, zlength. rewrite rev_append_rev, app_nil_r, length_rev. reflexivity. Qed.

Theorem bcall : forall ds zc flush, HI ds (zc_strm zc) -> dcall_wf zc -> flush = Z_NO_FLUSH \/ flush = Z_FINISH ->
  (flush = Z_NO_FLUSH -> 0 < zlength (zc_input zc) /\ ds_status ds <> FINISH_STATE) ->
  (ds_status ds = FINISH_STATE -> zlength (zc_input zc) = 0) ->
  0 < zc_avail_out zc ->
  zs_total_in (zc_strm zc) + zlength (zc_input zc) < 2 ^ 64 -> zs_total_out (zc_strm zc) + zc_avail_out zc < 2 ^ 64 ->
  let r := deflate_m ds zc flush in
  HI (fst r) (zr_strm (snd r))
  /\ (zr_rc (snd r) = Z_OK \/ (flush = Z_FINISH /\ zr_rc (snd r) = Z_STREAM_END /\ ds_status (fst r) = FINISH_STATE))
  /\ (flush = Z_NO_FLUSH -> ds_status (fst r) <> FINISH_STATE)
  /\ (ds_status (fst r) = FINISH_STATE -> zr_consumed (snd r) = zlength (zc_input zc))
  /\ zs_total_in (zr_strm (snd r)) = zs_total_in (zc_strm zc) + zr_consumed (snd r)
  /\ zs_total_out (zr_strm (snd r)) = zs_total_out (zc_strm zc) + zlength (zr_output (snd r))
  /\ 0 <= zr_consumed (snd r) <= zlength (zc_input zc) /\ 0 <= zlength (zr_output (snd r)) <= zc_avail_out zc
  /\ zstrm_okP (zr_strm (snd r)) /\ bytes_okP (zr_output (snd r))
  /\ (zr_rc (snd r) = Z_OK -> 0 < zr_consumed (snd r) + zlength (zr_output (snd r))).
Proof.
  intros ds zc flush HI0 Hzc HFL HNF HFIN Hao Hti Hto. cbv zeta.
  set (c0 := cstrm_of_call zc). set (IN0 := zs_total_in (zc_strm zc)).
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  destruct (entry_fields ds c0) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17).
  assert (H0 : DC c0 (set_strm ds c0)) by (split; [apply DD_set_strm; exact (hi_dd _ _ HI0) | subst c0; apply SV_entry; exact Hzc]).
  unfold deflate_m. fold c0.
  set (s0 := set_strm ds c0) in *.
  pose proof H0 as [[D0 X0] V0].
  assert (Ec0 : cs_next_in c0 = 0 /\ cs_avail_in c0 = zlength (zc_input zc) /\ cs_out_rev c0 = [] /\ cs_avail_out c0 = zc_avail_out zc
                /\ cs_total_in c0 = IN0 /\ cs_total_out c0 = zs_total_out (zc_strm zc) /\ arr_len (cs_input c0) = zlength (zc_input zc)).
  { subst c0 IN0. unfold cstrm_of_call. cbn [cs_next_in cs_avail_in cs_out_rev cs_avail_out cs_total_in cs_total_out cs_input].
    rewrite arr_len_of_list. repeat split; reflexivity. }
  destruct Ec0 as (N0 & A0 & O0 & AO0 & TI0 & TO0 & IL0).
  assert (EA0 : Apos IN0 s0 = AposI IN0 ds) by (unfold Apos, AposI; rewrite F12, N0, F8, F7, F9; lia).
  assert (EM0 : Mc s0 = Mloc ds) by (unfold Mc, olen, Mloc; rewrite F12, O0, F10, F11; reflexivity).
  assert (EP0 : paid s0 = paid ds) by (unfold paid; rewrite F5, F6; reflexivity).
  assert (C0 : CI c0 s0 IN0 s0).
  { constructor.
    - split; [exact H0 | reflexivity].
    - rewrite F1. exact (hi_lvl _ _ HI0).
    - rewrite F2. exact (hi_strat _ _ HI0).
    - reflexivity.
    - unfold SHAPE. rewrite F5, F6, F7. exact (hi_shape _ _ HI0).
    - rewrite F5. intros N. apply (COV_same ds s0); try assumption.
      + rewrite F7, F9. reflexivity.
      + unfold nbP. rewrite F9, F4, F7. exact (cv_nb _ (hi_cov _ _ HI0 N)).
      + rewrite F7, F17. reflexivity.
      + exact (hi_cov _ _ HI0 N).
    - rewrite EA0. exact (hi_apos _ _ HI0).
    - rewrite F5. intros E. rewrite AIN_def, F12, A0. exact (HFIN E).
    - apply Z.le_refl.
    - exact (hi_gz _ _ HI0).
    - rewrite F5. exact (hi_ins _ _ HI0). }
  assert (HNF' : flush = Z_NO_FLUSH -> 0 < cs_avail_in c0 /\ ds_status s0 <> FINISH_STATE)
    by (intros F; rewrite A0, F5; exact (HNF F)).
  assert (PRGR : RES c0 s0 (deflate_core s0 flush)).
  { apply (core_prog c0 s0 HC0 F12 D0 flush (conj H0 eq_refl)); [rewrite F2; exact (hi_strat _ _ HI0) | |].
    - destruct HFL as [-> | ->]; unfold Z_NO_FLUSH, Z_FINISH; lia.
    - destruct HFL as [F|F]; [right; split; [exact F | exact (proj1 (HNF' F))] | left; exact F]. }
  pose proof (bcore c0 s0 IN0 HC0 F12 D0 FB_CALL_ok ltac:(rewrite F3; exact (hi_lbs _ _ HI0)) ltac:(rewrite F4; exact (hi_ws _ _ HI0))
                flush C0 HFL HNF' ltac:(rewrite AO0; exact Hao)) as (C1 & RC & NF1).
  destruct PRGR as [_ PRGR].
  destruct (deflate_core s0 flush) as [s1 rc]. cbn [fst snd] in C1, RC, NF1, PRGR |- *.
  unfold zret_of_cs. cbn [zr_strm zr_rc zr_consumed zr_output zstrm_of_cs zs_total_in zs_total_out].
  pose proof (ci_st _ _ _ _ C1) as [[[D1 X1] V1] K1].
  pose proof (sv_nin _ _ V1) as Ni. pose proof (sv_inlen _ _ V1) as Il. pose proof (sv_ain _ _ V1) as Ai.
  pose proof (sv_out _ _ V1) as Ou. pose proof (sv_aout _ _ V1) as Ao. pose proof (sv_tin _ _ V1) as Ti. pose proof (sv_tout _ _ V1) as To.
  rewrite O0 in Ou, To. unfold zlen in Ou, To. cbn [length Z.of_nat] in Ou, To. rewrite IL0 in Il. rewrite AO0 in Ou. rewrite TO0 in To.
  destruct Hzc as ((Hz1 & Hz2 & _) & _).

  assert (ETI : cs_total_in (ds_strm s1) = IN0 + cs_next_in (ds_strm s1)).
  { apply wrap64_sub_inj; [| exact Ti | subst IN0; lia].
    pose proof (ci_fwT _ _ _ _ C1) as E. unfold fwT in E. rewrite F12, TI0, N0, Z.sub_0_r in E. exact E. }

  assert (ETO : cs_total_out (ds_strm s1) = zs_total_out (zc_strm zc) + Z.of_nat (length (cs_out_rev (ds_strm s1)))).
  { rewrite To. rewrite Z.sub_0_r. apply wrap64_id. lia. }
  rewrite zlength_cs_output.
  split.
  { pose proof (KV_fields _ _ K1) as (Kw & _ & Kl & _).
    assert (EA1 : AposI (cs_total_in (ds_strm s1)) s1 = Apos IN0 s1) by (unfold AposI, Apos; rewrite ETI; reflexivity).
    constructor; unfold zstrm_of_cs; cbn [zs_total_in zs_total_out].
    - exact (conj D1 X1).
    - exact (ci_lvl _ _ _ _ C1).
    - exact (ci_strat _ _ _ _ C1).
    - rewrite Kl, F3. exact (hi_lbs _ _ HI0).
    - rewrite Kw, F4. exact (hi_ws _ _ HI0).
    - exact (ci_shape _ _ _ _ C1).
    - exact (ci_cov _ _ _ _ C1).
    - rewrite EA1. exact (ci_apos _ _ _ _ C1).
    - rewrite EA1, ETO. pose proof (ci_G _ _ _ _ C1) as G. unfold Gs in G. rewrite EA0, EM0, EP0 in G.
      pose proof (hi_budget _ _ HI0) as B. fold IN0 in B. unfold Mc, olen in G. lia.
    - exact (ci_gz _ _ _ _ C1).
    - exact (ci_ins _ _ _ _ C1). }
  split; [exact RC|]. split; [exact NF1|].
  split; [intros E; pose proof (ci_fin _ _ _ _ C1 E) as A; rewrite AIN_def in A; lia|].
  split; [exact ETI|]. split; [exact ETO|]. split; [lia|]. split; [lia|].
  split.
  { unfold zstrm_okP, zstrm_of_cs. cbn [zs_total_in zs_total_out zs_adler zs_data_type].
    split; [exact Ti|]. split; [rewrite ETO; lia|]. split; [exact (sv_adler _ _ V1) | exact (sv_dt _ _ V1)]. }
  split.
  { unfold bytes_okP, cs_output. rewrite rev_append_rev, app_nil_r. apply Forall_rev. exact (sv_outb _ _ V1). }
  intros Erc. destruct (PRGR Erc) as [_ PR]. rewrite A0, AO0 in PR. clear - PR Il Ou Ni Ai Ao Hao. lia.
Qed.

Lemma HI_total_out : forall ds z, HI ds z -> zs_total_out z <= phi0 (zs_total_in z) + 11.
Proof.
  intros ds z H. pose proof (hi_budget _ _ H) as B. pose proof (hi_apos _ _ H) as A. destruct (hi_dd _ _ H) as [D X].
  pose proof (df_pend _ D) as (_ & P & _). pose proof (df_bi _ D) as ((Bv & _) & _).
  pose proof (df_look _ D) as L.
  assert (SB : 0 <= ds_strstart ds - ds_block_start ds).
  { pose proof (dx_ext _ X) as E. rewrite (dmode4 ds (hi_lvl _ _ H) (hi_strat _ _ H)) in E. specialize (E ltac:(lia)). lia. }
  assert (Hm : 0 <= Mloc ds) by (unfold Mloc; pose proof (cdiv8_nonneg (ds_bi_valid ds) Bv); lia).
  assert (Hp : paid ds <= 11) by (unfold paid; destruct (_ =? INIT_STATE), (_ =? FINISH_STATE), (_ <=? 0); lia).
  pose proof (phi0_mono (AposI (zs_total_in z) ds) (zs_total_in z) ltac:(unfold AposI in *; lia)). lia.
Qed.
