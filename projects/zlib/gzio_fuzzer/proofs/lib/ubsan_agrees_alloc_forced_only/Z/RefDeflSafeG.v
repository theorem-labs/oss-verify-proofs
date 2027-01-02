(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeG.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSafeG () := KReplay.lz_vm "##^&I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00!t4l=Ref!t7&Rel3dwf00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C!usx7ds_wrap!t+y:cs_next_in!u5}strmI!vY+4Init5Logic3and00!tGy;cs_avail_in!xB>t!sB<3pow!x_@2!sD=8positive!sKI3!tS=add!v>l6ZIface7arr_lenI!uS?!w\z8cs_input!xc}total!{6|8cs_adler!w\xge!v7n!#53%SafeG9dwf_sizes!v5y9ds_w!t/$!t-y<ds_hash!t1~>ds_lit_bufsize!#4_72eq!|${Cds_pending_bu!ws%!~u=mul!tUy=!w/+hift!#=flFillWinModel5fw_wf00K!t+~01K!x/;!#=?l!#>~05df_wl!t'z6df_wsz!u1~p!u1{8df_wmask!{5<>pow_pos_nonneg!}184True!#B}=:pow!sf&!xh29Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%!uv$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A1!sF<6option02!wG<8B!uI&C!z8@CZ!sT$Checker_sou!w|?bool00K!sFA1!t@A=!t@0C!zl<4find!#4&}h!#4&~hmask!#7=}ins!t+z7df_look!w@~sl!t'~ms!t'~ih!zO~hw!xA~wrap!#Ph?3!#6FE3!#5PH5!#5PD7!tZ>N02!#Ad~b!#@^~!t'~_hb".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pow2_bounds : forall a b k, 0 <= a <= k /\ k <= b -> 2 ^ a <= 2 ^ k <= 2 ^ b.
Proof. intros a b k H. split; apply Z.pow_le_mono_r; lia. Qed.

Lemma dwf_sizes : forall s, dwf s ->
  512 <= ds_w_size s <= 32768 /\ 256 <= ds_hash_size s <= 65536 /\ 2048 <= ds_lit_bufsize s <= 32768
  /\ ds_pending_buf_size s = ds_lit_bufsize s * 4 /\ 0 <= ds_hash_shift s < 32.
Proof.
  intros s D. pose proof (df_wbits _ D) as Hwb. pose proof (df_hbits _ D) as Hhb.
  rewrite (df_wsize _ D), (df_hsize _ D), (df_lbs _ D), (df_pbs _ D), (df_hshift _ D), (df_lbs _ D). unfold MIN_MATCH.
  pose proof (pow2_bounds 9 15 (ds_w_bits s) ltac:(lia)) as A. change (2 ^ 9) with 512 in A. change (2 ^ 15) with 32768 in A.
  pose proof (pow2_bounds 8 16 (ds_hash_bits s) ltac:(lia)) as B. change (2 ^ 8) with 256 in B. change (2 ^ 16) with 65536 in B.
  pose proof (pow2_bounds 11 15 (ds_hash_bits s - 1) ltac:(lia)) as C. change (2 ^ 11) with 2048 in C. change (2 ^ 15) with 32768 in C.
  assert (0 <= (ds_hash_bits s + 3 - 1) / 3 < 32) by (Z.to_euclidean_division_equations; lia).
  repeat split; lia.
Qed.

Lemma dwf_set_strm : forall s c, dwf s -> dwf (set_strm s c).
Proof. intros s c D. destruct D; constructor; dsred; assumption. Qed.

Lemma dwf_DWF : forall s, dwf s -> 0 <= cs_avail_out (ds_strm s) < 2 ^ 32 -> RefDeflFast1.DWF s.
Proof.
  intros s D Hao. pose proof (dwf_sizes s D) as (A & B & C & _).
  constructor; [exact (df_wl _ D) | exact (df_pl _ D) | exact (df_hl _ D) | exact (df_bl _ D) | lia | lia | lia | exact Hao].
Qed.

Lemma dwf_fw_wf : forall s, dwf s ->
  0 <= ds_wrap s ->
  0 <= cs_next_in (ds_strm s) -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 32 ->
  cs_next_in (ds_strm s) + cs_avail_in (ds_strm s) <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 -> 0 <= cs_adler (ds_strm s) < 2 ^ 64 ->
  (forall i, 0 <= i < arr_len (cs_input (ds_strm s)) -> 0 <= arr_get (cs_input (ds_strm s)) i < 256) ->
  fw_wf (ds_w_size s) (ds_hash_size s) s.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeG ()) [] "##ltp%1p%2p'2g0000g001Vf0O1g0033S10g003OS1!s6$mS12f1O1O2Q10Q!s:$5KS13g006lS14f2O!sD$g008JS15!sL+8eS16Q14f3O1O1S17!sJ$:GS18Q17g00:cS19g00;@S1:g00;^S1;g00<CS1<!sZ%=Q1:Q1;!s%1!sB&>!tF$1S1?O1S1@O2S1AO2!tu$g00<hQ13Q14f4O1O1Q!tX%4!ty+=ES1Bg00>]S1Cg00?;S1D!sI-O2Q!uA-@ZS1EQ14f5!t@%FO2Q18Q1FQ19Q!ts,!tW$GO1S1HO2S1I!sm3B<S1JQ14f6!sm%K!sm&KQ!sR'C!sU+f0!sC$f0Q1B!s>$!tl$8!tl'!t#1C[!sI,9O1O1f1O3S1L!t-&L!vd-G!tI%MO1S1NO2O2pB1000i201ipB1120g00E3f8f7!t2&!t5%!sg%!s]$OO1S1Pg00FSS1Q!tb$!y2%!s2$!wx7;Q1O!tF%R!w{%O1S1SO1S1T!uA+!t5%Ng00H3S1U!s}-U!s}/S!sc%V!s^2:Q1RO1S1Wg00IVS1X!sf-!s2$Q!t9+g00K;S1YQ!xg$KUS1Zf8!{b$M?S1[!sV+:Q1>O1S1\O2O3!w4/M\S1]!t-'8Q!s2%Q1@!w^%!wd-!sY%PQ1Q!w\$!vC'9!t\/!uo+Q1U!sL-!s2$Q!u]4WQ1X!sL-X!sr3Y!xv$Z!s=%[!sG+!u91Q1]!sj'8!s2&!u40g00O@S1^Q1Qf:O1Q1Uf:O1f:O3f0!uK0;!uK-;!uK<<!uK-<!uK<!sL,!s2$!uK7<!uK+<!uK9<!uK-<!uK2!td3=!td-=!td<!sL,!s2$!td7=!td+=!td9=!td-=!td0Q!w&%>!w&%>O1f>!w&/!tv$?!tv-?!tv<@!tv-@!tv9@!tv+@!tv9@!tv-@!tv2!t<1A!t<-A!t<9A!t<+A!t<9A!t<-A!t<-!v2&B!v2%BO1fB!v2/!tN$C!tN-C!tN9D!tN+D!tN9D!tN-D!tN0!sl-E!sl+E!sl9E!sl-E!sl+!u:&F!u:%FO1fF!u:%!s~'G!s~+G!s~9H!s~-H!s~+g00P!t$$I!t$%IO1fIg00R<S1_!t%$!sA$O2f=g00RVfIfH!s\$T3!s1+UQ!s1+Vn!s1%Q!sc&!sw$!s@$XNS1`Q1=!tF$S1a!tX$1Q1=O2S1b!tu'@!tq&1Q1A!#9>&!s+%S1c!sK'!sY$dg00Y6S1eg00YRS1f!t&%f1O3pB0000i212HapB0121S1gQ1dQ1e!si'!t'/!sF$hQ!tl&HO2S1iQ!ta,H!ta,I!ta3j!s|'!tL%H!tL,!tF'k!tF1I!tF3l!wj0M!wj-M!wj&!sG':Q1<!wj%N!}v-NO!}v'f4!sn,O!sn-P!sn21Q!#>o$Q!#;<$m!sO&m!tk$!t;5R!t;-R!t;,J!sr0!#<0%nO2S1o!su$!s=$T!s=%p!t%01Q!#A-$U!sC%q!tN&q!tN:V!tN-V!tN,O!sr0W!#@R$!so$!s7$X!t'%r!tH36Q14fY!sC%s!sW&s!x}$!tH5Z!tH-Z!tH,U!sr0[!tH-!s7$\!t'%t!s{&Cg00Z6S1ug00ZVS1vO1g00[BS1wQ!s3'bQ1Cf1O2S1xg00\@S1yQ1C!sB$\^S1zg00]BS1{!s;']mS1|g00^LS1}Q1}g00^lS1~g00_LS20Q!sQ&Q1|Q!sG$Q!sB$`0S21!sB;TS2!t|&a?S23!}s$N!}o$abS24g00bI!s;$<O2S25O!s8$lS26O7Q!s|9Q!sw$Q25Q24Q!sx&VO2O4Q26O7S27O7g00cLS28Q1}O1Q!u/9!t+B!s~%!w{%O2!t9$5!t1&Q27O7O8g00cn!si,~O2S29g00dPf0f2Q1_g00eBS2:g00ebS2;O2Q1YQ!s6$fBf0f2O2Q2;O3dg00fn!t>$1f1O3O4S2<i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!~}$5!sr$!z5%N!#Hk$0f0!#<}-!zN+f!zI%f!zD'!#3K,5f!z`$^O1fNO2i267__arith!t@$6i272H6!t>$7i282H5!s2$8f1f0O2n20010!s#$12!s/&i292H4!sL$9i2:2H3!s2$:!sX?;2H2!sL$;i2<2H!uV%<!sX?=2H!#5{$=i2>1H!s1$>!sW??6__sat0!uM$?i2@!s6%1!s6$@i2A!s6%2!s6$Ai2B!s6%3!s6$Bg00gM!#:E'hj!s1%f0g00jJ!s>+kh!s1+mG!s1+nd!s1'10A!s1+1^!sj&FfEfDfCg013;!#;D&5Q10g014Z!#Pl,2=Q12!#;V$!xH$!s2$Q1=!x\%aQ1cQ1gQ1hQ1iQ1jQ1kQ!#8l1NO1O2S2>!#8#%N!#8#%S2?!sM-2!#8K&0!s2&!t0&f!so-P!so%@!so&Q!so+A!#8s2R!u0%BO2S2CQ18Q2BQ1IO2S2D!tB0S!tB-S!tB,K!sH'pO2S2E!#8h+UO1O!#;U$S2F!#8h2V!tC%GO2S2H!tC$G!sQ&I!tC0W!tC-W!tC,P!sH'rO2S2J!#8c+Y!tC-K!#8c2Z!tC%LO2S2M!tC$LQ1AO2S2N!tC0[!tC-[!tC,V!sH'tO2S2O!#8^+]!tC%!sp$Pp-0!~R$uQ1vO1Q!#8R%Q1xQ!#8A%Q1z!#5D8!#7{9158!s?7f3O6!#7=M=O2S2Q!#7@'RO7Q!#7;&!t^;!#7;E!#762S2SQ!#8:BSQ2RO7O8O8Q29Q2<!#6U$!#6I$!#6@$!#68$i2C4__p!#3n$C!vu'5f1!#6A%!|c&0!#7Q$2S2T!x3+f2O2S2UQ10f2!sO&!#C[-!#6R$!s+$Cf0Q10Q!}n%_!xf%!s/$fEf]O4!#6^&D2H7!tV$D!#6d$!#4s<!#6x$!#6X$!sLB:!#6L$!sLB<!#6@$!sL?212?!#5y$!#5o$!#5e$!s+$>!#J\&!#48%!#<4%3!#4;>2>Q!#3u/!~+$!#Z#$2V!#A>$2V!#\j%f5Q2@Q!#3[$2CQ!#39%!#DN$n!sJ'KQ2EQ!~b%2HQ!~@0J!#Ca'S2W!t&&W!s^'PQ2JQ!}}%2MQ!}[0J!#Bw'S2X!s^&X!s^'VQ2OQ2P!}=Z!|aAg015\g016C!s6$Qg016f!#^^$3!{k+Y!|jD!|5HY!|5G!u\$8f0!#G,$!{k%2UQ18f2!v-&!{a5f0!v`&_O1O1f9f:O!sz%6!{K~!{KxS2Z!#NK$!{N2=O3Q!sA'g017D!#=j'8a!s1+:>!#=u%AOOi2E1E!tT$Ei2F2_!#@<$F!u-B>i2G1C!s1$G!sQ'1!sQ<H1B!s1$H!sQ+1!sQ;I1A!s1$I!sQ?2!sQ$J3Hib!sS$Ji2K3Had!s3$Ki2L3Hti!s3$Li2M3Hil!s3$Mi2N3Ha!s@%Ni2O3Hn!s3%Oi2P3Hwr!s3$Pi2Q1!xy%Qi2R1s!s1$Ro").
Qed.
