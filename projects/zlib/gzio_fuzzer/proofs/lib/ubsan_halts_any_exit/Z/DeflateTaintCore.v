(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintCore.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 16 of its 625 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSlow6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeL0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeL3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeL4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintTally.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintSlow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintStored.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintHuff.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateTaintRle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintCore () := KReplay.lz_vm "#$RYI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=d!s3%_state!t&d?!t&&TaintRel3REL!s{uINV00C56Stdlib6ZArith6BinInt1Z2ltC!t?rWHIC!w[15Logic3notI!s?72eq00C!wnn8ds_levelK!yQ?1!v3>e!t]o;ds_strstar!w3pBlk4SYMB!x/sHWI!uuo>ds_pending_ou!xq93and!zd>3add!tao:!ta,!zP9or!zPd5Trees8bi_flush!zI@2!sD=8positive!sKI3!x{r5iv_bl!s{b6ZIface7arr_len!ys{buf!t%b@!|m0itsA!x&$!t0+rel!#5178eq_ind_r!tNs2Bx!syb9!sy&Lz=!uB0!#47rDREL!#<z<prod!|`d!tB33lzm!#7Nsym_next!s~pcs_avail_i!{bp7!#9N$m!z3sC!#4b&!{^+!#;Vc!t25!t/1shape!#4iq7iv_aout!s}vpend!#:K;>pow_pos_nonneg!#:s<pow!#9t74True!#;T=:pow!t'&K!}$<list02I4!sj&9micromega:ZM!s1';!t#%!v2$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!#=>?3!vBN1!wbB1I!sFA!wV76VarMap1t!tX8!sD,1!sD@!y+7!sD,!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF4K!uHL1!yZ>5PExpr!|-F3Op203!#CXF!y^>!v@$!uxG3!sj<6option!u$8!uK23!sIE!tZG6!v:I1!sMI5!tcE7!~1>N02!z^<8B!u%&!sH6!~S-CZ!sT$Checker_soundK!#7}62eq!x;?bool01!t:A=!t:0!sR6!}}&4fi!#:?=3m!#?np<!#@n'!#OE:2ex!#Z$p5cstrm!#V4p?set!#Q_-!#D1o!t&-!s~o8set!#D2$!x[<sub!t@b!#N}%3arr!u2pcs_inp!w/q:cs_next!#H9d!#Qk&zlength!tssout_rev!}z+5Lists4List:rev_append!u:i9arr_slic!#H1cFlushBlockModel:k_!#JJ&!t$b5ZProg3blkI!#:IB0!#KRr3lzv!szs9keeps_lzv!#8@A2!wYr>!tG%!#Q~i!#[U6po!s{oBlk:lzm_of!vK6!#aS,1!#<B9x01!t]r3PBC!uXwfields!#3Nn<ds_lookahea!#dNo=ds_high_wate!#8Co>ds_block_!#j,f!#=V0ds_match_!#7Xt>ds_prev!t%v9ds_inse!v'qB!v'+availab!#o9p>ds_lit_bufsize!#EA=ax!#41q4HWI4!#e\76!#e\$!#6o<pro!#3O;or!#ro=8min_spec!#K4D4!t,<2!#M3E7!#Ge75False!#SQ,!tn&:!s,%_dec;Z_lt_le_dec!sj26Specif7sum!#{Y$!u]<6eq_dec!#;RnCore:WRUN!~Nh!t%44WRUN!t~tDREL_clean!#<,r!s{g!#Dy0!#Iw$atusC!{^<negb!}Y=eq!#J?b!#mz+;putShortMSB!t@=lor!zB=shift!#sxi:Z_DEFLATED!#7Yrw_bit!w:=3or!w9>le!#NRi>Z_HUFFMAN_ONLY!u[o!$$D%ategy!u@>tb!tCpPRESET_DICT!y9=modulo!v`i6wrap32!zNB!#RWsadle!{k=4lan!$%#pcset!tC&!~Jk<!su$32_ini!#TrpBUSY_STATE!#=~;sym!#7Bq?clean_eq!#Hw$T!#9Lr@WRUN_!#5vF8eqb_sp!#=_3!#3d+7reflect!#RjpCore?!#=B$!#9K+!t-r=!t--rm!#cH59SatDivModCZ_mod!#u?%!#vK&!y}n!#`~/!$+jd!$-c-set!sti5wrap8!zIt!zD-!$#$sCoreD!t/2!#D&f;!x&'afe7zhdr_s!#3|o8put_byte!#5wk:crc!#5uu7OS_CODE!}Qy!u|j!t+4C!#9x+!$/3j!z55!t24!#l5d!|K5!#4k&!#l>i!#aq3@!wI'!t/wCoreB!#8,+!t1{A!vC+!#Dq'!t0r>!t0+level!u7t!wK+!u7|!t0+!u7g!#5t-8g!#5u%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma DREL_clean s1 s2 : DREL s1 s2 -> clean s1 = clean s2.
Proof. intros (W & C & B & bnd & ms & pm & R & _). exact (r_clean _ _ _ _ _ _ _ _ R). Qed.

Lemma DQ_set_strm s1 s2 c : DQ s1 s2 -> DQ (set_strm s1 c) (set_strm s2 c).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_strm; exact R|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DQ_set_last_flush s1 s2 v : DQ s1 s2 -> DQ (set_last_flush s1 v) (set_last_flush s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_last_flush; exact R|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DQ_err_return s1 s2 e : DQ s1 s2 -> snd (err_return s1 e) = snd (err_return s2 e) /\ DQ (fst (err_return s1 e)) (fst (err_return s2 e)).
Proof.
  intros D. pose proof (DQ_clean _ _ D) as EC. unfold err_return. cbn [fst snd]. split; [reflexivity|].
  rewrite <- (clean_eq_fieldT ds_strm _ _ EC ltac:(reflexivity)). apply DQ_set_strm. exact D.
Qed.
Lemma DREL_set_status s1 s2 v : DREL s1 s2 -> DREL (set_status s1 v) (set_status s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_status; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DREL_set_last_flush s1 s2 v : DREL s1 s2 -> DREL (set_last_flush s1 v) (set_last_flush s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_last_flush; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DREL_set_wrap s1 s2 v : DREL s1 s2 -> DREL (set_wrap s1 v) (set_wrap s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_wrap; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma INV_err_return s e : INV s -> INV (fst (err_return s e)).
Proof. intros I. unfold err_return. cbn [fst]. apply INV_set_strm; [dsr; exact (iv_ain s I)|dsr; exact (iv_aout s I)|exact I]. Qed.

Lemma bi_flush_noop s : ds_bi_valid s <= 7 -> ds_pending (bi_flush s) = ds_pending s.
Proof.
  intros H. rewrite bi_flush_pending. destruct (Z.eqb_spec (ds_bi_valid s) 16); [lia|]. destruct (Z.leb_spec 8 (ds_bi_valid s)); [lia|reflexivity].
Qed.

Lemma flush_pending_DREL W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  (forall i, i < WHI s1 -> W i) -> (ds_level s1 <> 0 -> bnd <= ds_strstart s1) -> SYMB B s1 -> HWI s1 ->
  0 <= ds_pending_out s1 -> (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> B i) ->
  (ds_pending_out s1 = 0 \/ ds_pending (bi_flush s1) = ds_pending s1) ->
  ds_pending_out s1 + ds_pending (bi_flush s1) <= 65536 ->
  DREL (flush_pending s1) (flush_pending s2) /\ INV (flush_pending s1) /\ INV (flush_pending s2)
  /\ lzm (flush_pending s1) = lzm s1 /\ ds_sym_next (flush_pending s1) = ds_sym_next s1
  /\ cs_avail_in (ds_strm (flush_pending s1)) = cs_avail_in (ds_strm s1).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#/'kp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10p-0pB1000Q!s2=g000NS11Q11g000nS12Q12g002JS13f7f6f5f4f3f2f1f0O8g003_S14f2O1Q!s,'0g0054S15f!s0$PS16f5O1O2f<f1O1!t;%i201ipB1120g006cS17g007<S18!sh%7VS19f5O1g008kS1:O3!s2$9IS1;f9g009eS1<f6O1O2!sz%g00;=S1=f:f6O2g00<QS1>f7O1Q1;Q1:g00=dS1?f8O1O2!t5%??S1@!sE$?f:O1f0O2Q!u0&?ZS1A!s>&g00@7S1Bf:O1O2O2O2f?!uC,!u>+ANS1CQ!u9$!s_&Q1:O3!s8'Bg00AhS1D!sm$1Q!sv&3O2!tP$!t;$;!s>$Q1Df;O1O1!u>$C6S1Eg00CTS1FQ!s%Og00D9S1GO1O1S1HO1S1IO1S1JO1S1K!t/$!s$6S1L!tF$D^f<f9O2Q!w['F3S1M!s1%GAS1Nf<!vh%LO3g00H\fCfBfAf@f?f>f=f<f;f:f9f4g00J>S1O!u|$L!s+$!uf'>!uf+>!tI%PO2f0O2i211zpB0121f1Q!tD$Q1Nf=!y_$0O6f3f2O?Q1@Q13fCfBg00J\S1QfAQ1Bf=!s|+=!uI$3!tb%g00KoS1R!sF%R!u5$8!sj$4Q!s<%O1S1S!s5&<!wG%O2!t4&DfCQ1QfBQ1B!u,%PO3!ud%Q1R!s8%!sj%!sy-!uK&TQ1S!sn$g00MFS1UQ1Rf?!sX%>!vb%!sX'?O!y1$@Q1T!s+$8g00NZS1VQ!s%00Q10O2S1W!s-&X!s-&Y!s-&ZQ1ZO2S1[g00O:S1\!t&-\!s/$3!t,%!x=%PMS1]!sI-]!sI'!sF&QeS1^g00S=S1_!sN+O1Q1^Q1_!s4&3!|%%!|,$0Q13fFfEQ1QfDQ1Bf@!wY+@!wY&!yC$Q1R!sA%!sy%!vY-A!vY%`!s5&!s\%!vG-B!sF%aQ1`!s;$!vr$C!sq%B!sQ1C!vr+a!uk'[Q!v1%!sA&\!s/$!v1,Q!v+%!sD&]!sD'!sA%^Q!uz%C!uz0C!uz7!tM$D!tx%bQ1bg00TQfF!t\&;Q1B!s3%!v7$F!sN%c!~n&c!|1$!sG&E!~/$!~#&d!t/%g00V5fGg00WYfGfD!s8$Y0!s1+ZGQ1d!sa$KO1S1eO2Q15Q1:Q1d!t1&:Q!s<,g00Zo!sW$eO2S1f!#6U&!#8l&;!s`'S1gg00[LS1hg00[h!sZ%f1O3pB0000i222Ha!}r$2Q1gQ1h!sc'!sz/122p-0!{/%!yz%\LS1ig00\lS1jg00]XS1kg00^DS1l!sI%^mS1m!s1%_VS1nQ!s%$g00`5S1o!v;%pO1S1qO2S1rQ!s^'`TS1s!s1%a=!s-&^!vm%2S1tQ!s{$Q1pO2S1uO3S1v!sa%!s?'nQ!t+$2S1w!s9'oO2S1xO3S1yO3O3g00b<S1zO2Q1iQ1jQ1k!si4qO1S1{O2S1|!sB'!tq&Q1vQ!ss%}O3O3Q1z!x/$bhS1~Q1j!yn$3g00cHS20!s7$g00chS21Q10Q2!#<d%dFS22Q10O1f3g00ddS23Q10f3O2S24O4S25f1!sT%Q!s@%2O2S26f3Q!s^&O4O4g00eBS27!s7$g00e`S28g00fDS29!s;'foS2:g00gNS2;Q2;g00gnS2<g00hNS2=Q!sQ&Q2:Q!sG$Q!sB$i2S2>!sB;VS2?!u?%jAS2@!v5$GO2S2Ag00jdS2BQ!s<&Fg00kKS2C!{x&O2S2D!u0$l0S2EO7g00lPS2F!t97f5O6S2G!sK$m4S2HQ2;O1Q28!sS7Q!t}9Q!tx'mVS2I!vn$!th$2C!}],O2S2JQ2DO3Q2Bg00n9S2K!u5$LO2O4Q2EO7Q!tLAg00n\S2L!thTQ2Jg00o@S2MQ!tC&:O2S2N!tF+!sc@DQ2MQ2A!sS&!tuD!stBNQ2BQ2J!ui4!s[@!vs%A!u4'dO2S2O!{j$ogS2Pg010N!sI$Og0111Q1K!|3$!u$&8!s$%g011O!t4,<O2S2Qg0121f0f2g012cS2RQ11g013=S2SO2S2TQ18!s9&]f!|1$Q2SO3dg014!td$1:f!t9$S2Ui234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__p!sP%9!#6#-!#9/$!tg%f!#Di'f!s2&LO2Q!#EY&f3!#ET,f4f2!#E@':f4O2S2VQ15Q1Af4!#8_%!#8A1!s+2126!s+$7!s+$8!s+$9f!#8g$BQ1DfJO1O1S2W!#:U%JO1!s~$O2Q2WQ1?!s7%!s>$f3f>f?fAO8i2:7__arith!vA$:i2;6__sat3!s6$;i2<!s6%4!s6$<O4Q1DfGO1Q12g014hS2Xg015ES2YQ1_fH!#=$$Bf0!#I['16^S2Z!v\&2Zg0178S2[Q2[!#>,&2Q1RfKO1g018LS2\g019hS2]g01;@S2^f3f0O2g01<US2_Q1Bf3O1!#6;$`O2f1O2!#>y&g01=2S2ag01><S2bf!z7$bQ1_f!#H=$!#BT-1?QS2c!sI%c!sI7Q1^!sD$!#?G$!sD42Y!sb%_Q!ur%!sG$S2df2!t_,!t7%@hS2e!s1%B6S2f!v<%S2gQ1AQ!s@$Q2f!si-hO2!sk-!#@8$:!{q$1;f2!uw&!#GA'C!ta-`!z2$S2i!z5&!#Lp$S2j!zW&@Q17Q2i!#A7%!sI$2Q2d!ze+1!#J6%K!w#%!#B-$!sR/!su%k!sU,!sR$!#BV&!t+$kO1Q18Q20!~V&ff1!xJ$CMS2!#>O$1ClS2!#=-$Nf4O!sl$LO1f3O4!v#&L!v#%nO3O3!{i%!#C_+!s$%i2=2st!}W$=O2i2>2po!s4$>O2i2?3len!zq$?i2@2s'!s2$@Q!zG-Q!zB5JO1Q2\Q2]Q2^!|a&f0O2!xQ$WQ2X!xW&!|x&oQ2WO2S2pO2S2q!zG1Q2aQ!z=0J!yT4!z8/J!z8@J!z8>oQ2p!z,0Q!yl5!sf%2!sP/!yj&!s9$Q1;Q2p!uC$!yh6q!xa&rQ!y[2r!y[-!sf$o!y\4!vn$p!y]4Q2p!s{&s!y^/J!y^2s!y^7Q!yY$Q!yT'Q1D!|C%!zG&!wk$d!#5h%!}h%2O4Q2h!y_=!yY'!yS%!ts$UQ1RfIO1Q1RfH!#L:0IO!#L:&4!sD'!u}+!#LC&!sJ&\!s/$!#LC3!sD&]!sD'!x^&!#LC%!sD$!xh+!s4%!#LC1!z{:L!z{2L!z{,!v,%!|b&t!{/,!s8&uQ2tO2S2vO2S2w!{/BL!{/@L!{/@L!{/>uQ2v!{/>nO2!sG/!z~+v!z~&v!u:$!z~6w!z%&x!z~3x!z~0vQ2u!z~4!vq$v!z~6v!s{&y!z~/L!z~2y!z~JM!z~'M!z~&!wb$!s<$S2z!x'&!s5&{O2S2|!#5}'!s<&}!{DE!yJ9M!yJ2M!#5G,{Q2|O2S2~!#:'/!y#5M!y#@M!y#@!u6%30!y&:z!tQ$!y&<}O2!sG/!y&+|!y&&|Q2{!y&8~!x,%31Q2k!y&/31!y&0|Q2z!y&+2!y&&!vQ$|!y&6|!s{&2!sW,!sT$!y&/32!y&JN!y&'N!y&/!s<&B!sH+!#53$f!sB+!xvC!t}$U!xh'!#3;$!#54-!zI&!s5'LO!#545!sJ&\!uR%!xG-]!sD-]!sD'!xb&!#54%!x|%1Q30!#5'1!zV2O!zV2O!#4z2O!yO%3!v:,!s8&4Q33O2S35O2S36O2f4!zy>O!zy@O!zy@!sb5!zv+34Q35!#='B!sf%2!sP/!{#'35!{#%35!uC$!{#536!z&&7!z&&4!s6&8!{407!{4/35Q34!{4+4!{4&OO1!tP&!{4135!sx&9!sW,!sT$!{409!{4JP!{4'P!{4/!s<$S3:!xA&!s5&;O2S3<!{=+!s<&=!{@=!yO0P!yO2PO1f1!yO%3;Q3<O2S3>O2f5!y+41!y++P!y+61!y++P!y+6!#=G+!sb5Y!sb%_Q3:!tN$!sC0!x~&f!xy%!y8+3=O2!sS/!y/+<!y/&<Q3;!y/8>!w}&?!w}&!x5%!y+0?!y+0<Q3!#Q[+5!y+&PO1!tM&!y+2<!t,&@!sW,!sT$!y+0@!y+42!y+8Q!y+'Q!y+/!s<&B!sH+!#5:,!s6%!xx:!tu$UQ1R!sv$!xz%!#52-!t#&!s5'PO!#525!sJ&\!s/$!#523!sD&]!sD'!xm&!#52%!tk%!xw'!ty'!#5;-!zd+R!zd2RO1f3!#55-R!{\%A!v5,!s8$Q3A!ss&7!z~44!z~+S!z~64!z~+S!z~64!u,+!sb5Y!sb%!#RC&!sG$S3BQ2XQ3B!t}&!s;&CO2S3D!{I:4!{I1!x?%!t=%2Q!s\-!{R+D!{R&DQ3C!{R72_Q3C!sM&!zS$E!zS&8!s6&F!{]0E!{]0DQ3B!{]+8!{]&SO1!tX&!{]2D!sx&G!sW,!sT$!{]0G!{]45!{]8T!y<%?fT!{]/!s<$S3H!vp&!s5&IO2S3J!{f+!s<&K!{i@!y#'5!y#+T!y#65!y#+T!y#65!y#+!sb5Y!sb%_Q3HQ3J!x\:5!#5#1KO2!sS/!xS+J!xS&JQ3I!xS;I!sM&!wI$L!wI&9!#5/4L!xP0JQ3H!xP+9!xP&TO1!tU&!xP2J!t,&M!sW,!sT$!xP0M!xP46!xP8U!xP'U!xP/!s<&B!sH+!#5/,!s6%!xD8!ts$UQ1R!st$1R!td$!#5,,!s}&!s5'TO!#5,5!sJ&\!s/$!#5,3!sD&]!sD'!xs&!#5,%!ti%!x}'!tw'!#5,1!z0%7!z0+V!z068!z0+W!z068!t1+W!z068!#41-!sG$S3NQ2XQ3N!vp&!s;&OO2S3P!zS:8!#416!t=%2Q!s\-!z\+P!z\&PQ3O!z\;O!sM&!yU$Q!yU&<!z\5Q!z\0PQ3N!z\+<!z\&WO1!tU&!z\2P!t,&R!sW,!sT$!z\0R!z\49!z\8X!x=%?fX!z\/!s<$S3S!vm&!s5&TO2S3U!ze+!s<&V!zh>!x\'9!x\+X!x\69!x\+X!x\69!#3f%SQ3U!x9:9!#3f1VO2!sS/!x0+U!x0&UQ3T!x0;T!sM&!w%$W!w%&=!x05W!x00UQ3S!x0+=!x0&XO1!tU&!x02U!t,&X!sW,!sT$!x00X!x04:!x08Y!x0'Y!x0/!s<&B!sH+!#3f,!s6%!w|6!tq$UQ1R!sr$1R!tb$!#3d,!s{&!s5'XO!#3d5!sJ&\!s/$!#3d3!sD&]!sD'!xq&!#3d%!tg%!x{'!tu'!#3d1!yh%;!yh+Z!yh6<!sk+[!yh6<!#3F-!sG$S3YQ2XQ3Y!vP&!s;&ZO2S3[!z3:<!#3F6!t=%2Q!s\-!z<+[!z<&[Q3Z!z<;Z!sM&!y5$\!y5&@!z<5\!z<0[Q3Y!z<+@!z<&[O1!tU&!z<2[!t,&]!sW,!sT$!z<0]!z<4=!z<8\!z<'\!z</!s<$S3^!vm&!s5&_O2S3`!zE+!s<&a!zH<!x<'=!x<+\!x<6=!~~&^Q3`!wq:=!~~2aO2!sS/!wh+`!wh&`Q3_!wh;_!sM&!va$b!va&A!wh5b!wh0`Q3^!wh+A!wh&\O1!tU&!wh2!#qn%3c!sW,!sT$!wh0c!wh4>!wh8]!wh']!wh/!s<&B!sH+!~~-!s6%!w\4!to$!~|$!y3$R!t`$!~|-!sy&!s5'\O!~|6!sJ&\!s/$!~|4!sD&]!sD'!xo&!~|&!te%!xy'!ts'!~|51^!$<|$!sM$^!yH6@!~^/_!zD%d!~^$!#mB&!s;&eO2S3f!yk:@!~^7!s_$O2Q!s\-!yt+f!yt&fQ3e!yt;e!sM&!xm$g!xm&D!yt5g!yt0fQ3!#w[+D!yt&_O1!tU&!yt2f!t,&h!sW,!sT$!yt0h!yt4A!yt8`!yt'`!yt/!s<$S3i!vm&!s5&jO2S3k!y}+!s<&l!z$:!wt'A!~>&iQ3k!wQ:A!~>2lO2!sS/!wH+k!wH&kQ3j!wH;j!sM&!vA$m!vA&E!wH5m!wH0kQ3i!wH+E!wH&`O1!tU&!wH2k!t,&n!sW,!sT$!wH0n!wH4B!wH8a!wH'a!wH/!s<&B!sH+!~>-!s6%!w<2!tm$!~<$a!~<%`!~<1!sw&!s5'`O!~<6!sJ&\!s/$!~<4!sD&]!sD'!sA%!~<'!tc%!}m'!tq'!~<52YfC!}v/b!y\%o!}v$o!uh&b!uh&!yE9D!}p7c!sY%!v`,!s7$S3p!sy&!s5&qO2S3r!yq5r!yq&rQ3q!yq;q!sM&!xj$!#{3&H!yq5s!yq0rQ3p!yq+H!yq&cO1!ss$!yq4r!t,&t!sW,!sT$!yq0t!yq4E!yq8d!yq'd!yq/!s<$S3u!v7&!s5&vO2S3w!yz+!s<&x!y}8!wU1E!}t2xO2Q3w!w%5w!w%&wQ3v!w%;v!sM&!uz$!#w6&I!w%5y!w%0wQ3!#x=+I!w%&dO1!tU&!w%2!#y:%3z!sW,!sT$!w%0z!w%4F!w%8e!w%'e!w%/!s<&B!sH+!}t-!s6%!vu0!tk$!}r$e!}r%d!}r1!su&!s5'dO!}r6!sJ&\!s/$!}r4!sD&]!sD'!sA%!}r'!ta%!}r'!to'!}r6!xa'G!}87fO!}82f!u|-!sC&!y+4!sS+g!z/%{!sV&!s5&|O2S3}!yO&}Q3|!yO;|Q!sM%!xH$~!xH&L!yO5~!yO0}Q3{!yO+L!yO&gO1!ss$!yO4}!t,%40!sW,!sT$!yO/40!yO4I!yO8h!yO'h!yO/!s<$S4!vT'!s5&2O2S4!$5e+h!yX:!vr'4!$?A%43Q42!vO:42!sM&!uH$4!uH&M!vO444!vO/43Q4!yV+fM!vO&hO1!ss$!vO34!$A&$S45!sW,!sT$!vO05!vO4J!vO8i!vO'i!vO/i!yz-iO!|x1i!vF3!ti$!|v$i!|v%h!|v1!ss&!s5'hO!|v6!sJ&\!s/$!|v4!sD&]!sD'!|v1!t_%!|v'!tm'!|v0!{~4j!uW-!s2$S46O2S47!xR&7Q46!xR:!s[%k!s[%8!sy,!s8&9Q48O2S4:!xu+;!wn&P!xu5;!xu0:Q49!xu+P!xu&kO1Q4:!xu6:!t,&<!sW,!sT$!xu0<!xu4M!xu8l!xu'l!xu/!s<$S4=!uj&!s5&>O2S4?!x~+l!x~8!{~2>Q4?!v/+!s?&fQ!v/5@!v/0?Q4=!v/+Q!v/&lO1!ss$!v/4?!t,&A!sW,!sT$!v/0A!v/4N!v/8m!v/'m!v//m!yM-!s2$!{~-m!u~1!{|,m!{|%l!{|1!sq&!s5'lO!{|6!sJ&\!s/$!{|4!sD&]!sD'!{|1!t]%!{|'!tk'!{|0!{>7n!xR%B!uj,!s8&CQ4BO2S4!#sR'4!#sR&S!x55!#sO/4DQ4C!x5+S!x5&nO1Q4!#sO54!#O>$!sT,!sQ$!x2/!u$&!tn'o!wZ-!s2$!to&!xW4Q!xW8p!xW'p!xW/p!s{-p!xW2p!xW1g01E<S4F!$i30ZQ10O2S4G!s-$!s3&HQ!$iZ2VQ1XQ2a!sH&!s0%!s5,1VQ!sZ%!s+&G!s`/g01FVS4Ig01G_S4JQ4I!ur$!s0@!s$,S4Kg01HAS4LQ2SQ2Sg01IUQ2TfpO!w&$4KQ4L!v@,4L!s/$3Q4F!zA&!sY$Jog01KOQ2TfqO7!z^-Dfq!z^'qO1O3g01LmQ1RfrO1f]O!$7h%!w%$!s:$O!$sO0?Q1Rfs!s=+!|b'OQ12!#~U/sO1fT!#~U-!sZ$S4M!x:,!sl%4M!{_&XO2Q12Q13fzfyQ1QfxQ1Bft!x]+t!xM%fwfvfuf0!tV'8Q14!$-C$!}f$u!ti%!u:&f3!u53!#~n$:!~l1f!sa$w!~g,f!#>F&!s?+!~b0!sE%\fx!~]3!s?%]!s?'!~X,f4O!~S,xO!~S2i2A3PO'pB112Ai2B2K2!s2$Bi2C2K1!s2$Ci2D2R!sJ%Di2E1dpB012E!vz&!$&|%!s0'3f{fzQ1QfyQ1Bfu!vc$f!v^%xfwfv!wr+f1fV!wm'!$1d$!we'!vh&!s]%!wi%ZO2f0!w8$!sf,2fW!sf+2!sf/v!sf'2!sf+[O!$}D-!y~'!sq+4fY!sq+4!sq/x!sq'4!sq+]!sq%!zX0!so+5fZ!so+5!so/y!so'5!so+^!so+!#3='NBfyf5f8!t&&!x`$5!x`%y!|A&O\S4NQ1U!tB,6f[!tB+6!tB/z!tB'6!tB+_O2S4Of5!#9n'4OO1S4P!z;&!t:$!#9h,4O!tK%z!#9d3!s@%]!s@'!z-,!s@$O!z/'z!z/,S4QO2S4RO2g01P7S4S!%&s;2Z!sA\Q1!s/%1Q11!s/,1@Q13!%'M-!v\,<fa!v\+<!v\-p+01A!v_'<!v_%S4TO2feO2S4Uf;!$w^%0Q15f0Q16!sz,=fb!sz+=!sz2B!sz'=!sz'VO2ffO2S4WO1O2f7!%&B2!#<1%!w&&9Q4U!yM&O1Q1;f3Q1<Q!sb%!#3`'g01PQS4Xf3Q4U!xZ&=!s3+>!si$O!~c-F2pm!~3$FO2i2G2ms!s4$GO2i2H3bn!~P%HO2i2I1B!s3$IO2i2J1C!s3$JO2i2K1W!s3$K!vY$Q!xN^!x3>p+01F!x67;f`!w:+;!w:2@!w:';!{o+dO2S4Yf:!x34!v9%p+01H!wODY!wO6U!wO0Q!wJ%Y!wJ/Y!wJ&Y!wJ/!wD'!w>'!w7'!w2'!w,%!uC$!vxD!v]BEp+01D!v`5:f_!v`+:!#3N-~!v]'!%2#%S4ZO2fcO2S4[f9!v`5Y!v`'G!v`D[!v`6Y!v`7[!v`/[!v`&[!v`MQ1Qf~Q1Bfz!#5i+3S4\!vk%!vPBDp+01CQ1Q!}w$Q1Bf}!sl%9!sl%]!vi39f^!vi+9!vi/}!vi'9!zH+bO2S4^f8!vf5[!vf'F!vfD^!vf6[!vf3Q4]Q4^!vg'!s4,>!sf$!vhCf}!vJ$!vA:C!v9&!vA$AQ1Bf|!u_%8!vA%!}>%!vD18f]!vD+8!vD/|!vD'8!z/'`O2faO2S4af7!vG5^!vG'E!vGDaO1S4b!vJ,!t}&<!sk$S4c!vP'S4d!vS'_Q4a!vS,!s4'>!sr$!vS;f|!vK,!vB+B!t;&!vB$@Q1Bf{!u]%7!vB%ef~f}!v?/7f\!v?+7!v?/{!v?'7!y]+`O2S4ff6!v<5a!v<'D!v<DfO1S4g!v<1@!v<$!vV$h!yf3eQ4f!v9,!s4'>!so$!v7'S4i!v<'f{Q4N!v'&A!t&%4\f}f|f{Q4Of5!u25f!u2'C!u2DO!{i0~!u+$!uF$j!u+3\Q4O!u+,!s4'>!#@H$!u+&f4g01Qdfzf6f0O3S4k!sV$!t<%<f6O1Q1<!#AN1g01S>S4l!sD$4l!sD5TWS4m!sD%m!#B239!s{%9!s]5V1S4n!s]%n!sD5WLS4o!sD%o!sD5XhS4p!sD%p!sD5ZCS4q!sD%q!sD5[YS4r!sD%r!#Co-g01]8S4s!sA%s!sA%!{p,!xg,t!vR07!vR%{!{S%u!sB,4l!sB$4l!sB%!s?-m!s?%m!s?319!st%9!sX4n!sX%n!s?4o!s?%o!s?4p!s?%p!s?4q!s?%q!s?4r!s?%r!s?'!s<%s!s<%s!s<%!v'5v!sO'`!#Wu-!#49$S4w!za,!{f&g01^SS4xQ4m!%G;$AQ1<!s0$4l!%Gy+!#8mF!$>7$!~2/B!sq&!|$/!#ZJ$4w!sZ$!#dM%f0O2S4y!}F%4!$6L%C!#3R'!sN'B!~&$!$[;%15f!#BJ0S4z!tk/O!#Zy,2Yf!#:X&!tE+fc!%Jo'Q1Afc!tF&O2Q!sn3!sp&!t}'4s!%KT/Q1A!s9&Q1]!vO,!sl2g01_0S4{!vE'4l!vL%<!s4%mf9O1O4!x4'!#S-$!$/h+<!sS'}!{;%|!y<-l!wr'~!{;4!s?$m!s?319!t{%9!sX4n!sX%n!s?4o!s?%o!s?4p!s?%p!s?4q!s?%q!s?4r!s?%r!s?'!{;'!s<$s!s<%O!{;4}Q!%Kg%<!xq&!s3$!sb%T!{N/!$/s%4~!{N4Q!{I%>!{I$f2Q4l!%IT$O!{D&J!{DC=!{D3Ff2!{?6~!y@&!{5'!#<E$>!#JI1!%F;%B!tR'S5!z#&!{\$H!{\4D!{\2?!{\+51!{\>b!{\4g!{\0gQ5!#~G&!sn3!{\5>!{\5!vl$]!vg,!sl2Q!{W%=!z_%=O1f!zO$=!{R5pB0121g01`DS52!xY%!%Sv$!xV%[g01``S53Q1ZQ1ZQ53Q1YQ10!s/$X!s/'W!s/'0Q10f!|'$<O1O4Q4m!s/&19!s8'n!s/&!spFQ4of<!{N%!sc&q!s/'r!s/'s!s/%!sw&!trK!{7&A!v?$!s0&!t}$!s2,19!s>-n!s2,!u-I!t++p!sl-q!s2-r!s2-s!s2+O4O3S54!w\%f5!}-,f1O6S5!#xO$[!uaW@!xz%;!w]';!w]'!s8&n!s/&!uUI!y9$4p!sc'q!s/'r!s/'s!s/%!w]Y@!w]+@!w]-@!w]-@!w]-@!w]R@!w]+@!w]-@!w]-@!w]-@!w],6!#6M,!{G$!yR-3S57!sE-!{]$!ye-!#8U0<O1!yu-!#8X0!s^$n!sB7!{r&o!sB7p!|6&!sB7!|B$!z;-!#8d0!sB$r!sB-!#8g&!s?$!zX+!#8j1S58!sP'V!#8U-!#Jz$S59!#8U:?O!#@x%p!#6[$Q4l!#6R+p+01K!#8]B>!#8]2G!st,!#8e459!s]$!#8e2?!#8e1D!#8e&!tZ&S5:O!#8e+I!#8e3E!#8e1@!#8e+;!#8e=c!#8e3h!#8e/hQ!tF%O2Q!sn3!#8e4?!#8e4!v|$]!vo,!sl2!#8e%>!w=%!vg$!vX$C!zj$f>O!#AA41!{W,>!{W+C!{W%<!y_-!xH%!{W%D!{W4?!{W+D!{W4?!{W+!sB3o!sB%o!sB7p!sB%p!sB7q!sB%q!sB7r!sB%r!sB-!{W'?!{W+D!{W7=!#AA%!uy%E!#;i+!yj'A!yj2F!yj'A!wU%!|6/!$F8%5>!|6;C!|6/H!%C~%!|1&O!|1CB!|13K!so,!|16>Q!|17C!uE2!%Jc'C!|1'?O!|1,M!|14I!|12D!|1,@!|1>g!|14l!|10lQ!tF%O2Q!sn3!|15C!|15!vw$]!u;'!sl4!|1&BO1f!|+'G!|+%BO!#As9Q!#An$4lf!#GF,!#=:WF!t}$4Q4m!yJ$4Q19!s/&4n!s/&!#;,H!zJ$4p!sc'q!s/'r!s/'s!s/%!#=5XF!~g+FO!#=5+!s2%!~D%!s>&n!s2,5!#=5KF!~6+!sl&q!s2-r!s2-s!s2+!#=5$!wU&f4!}Y,!#Al$B!wX]E!ua+EO1O4S5CQ4mf!#?p&!s/&4nf!#?jN!y=$4p!sc'q!s/'r!s/'s!s/%!wcKC!wG&E!wG-E!wG-E!wGRE!wG+E!wG-E!wG-E!wG-E!wG,D!#6f,!{$$!y0-3S5EQ!#8a-A!#8a'F!#8a3A!#8a'!sB3!{@&o!sB7pfA!yQ0!#8a0A!#8a'!sB3!{{$!yq-!#8a,A!#8a'F!#8a2S5F!#8L/B!#6,1G!#6,&B!#8L4l!#8L%G!#8L:D!#8L-I!zB+I!#A_-P!#8TBC!#8T2L!sw,!#8T5G!s]$!#8T2D!uM2!%M>%!#7u'S5HO!#8T+N!#8T3J!#8T1E!#8T+I!#8T=h!#8T3m!#8T/mQ!tF%O2Q!sn3!#8T4D!#8T4!w#$]!#:2+!sl2!#8T%C!w@+HO1!#<1+!#=6%!#Ab<!#=U$!{c%H!{c%J!{c0D!{c+I!{c4D!{c+!sB3o!sB%o!sB7p!sB%p!sB7q!sB%q!sB7r!sB%r!sB-!{c'D!{c+I!{c5K!#AD&m!xT&!uP$!{v-F!yO2!%Uf%!s?$O!{v2!%Vw%5L!{v7!%IZ%!wC$M!wW+M!{q/T!{qCG!{q3P!sw,!{q6!&&l$!{q3H!uH2!%G{%!s?$!v3%MO!{q,R!{q4N!{q2!~++S5N!{q>l!{q4q!{q0qQ!tF%O2Q!sn3!{q5H!{q5!{A$]!u;'!sl4!{q&G!w@+L!{q+L!uG$!#AJ?mf!#GO,!#<pWK!tG+K!#<p$Of0!#<k$!#?K&f!#?HN!zV$4p!sc'q!s/'r!s/'s!s/%!#<kJO!{h&K!#<k,K!#<k,K!#<kQK!}|+K!#<k,K!#<k,K!#<k,K!#<k+P!#A4+!}I'!#A4$Q!wB]J!wB+J!tC%!t$'O4S5RQ19f!#?N&f!#?KN!y&$4p!sc'q!s/'r!s/'s!s/%!wJBR!w5&J!w5-J!w5RJ!w5+J!w5-J!w5-J!w5-J!w5,S!#7v/F!#7v'K!#8=$T!#7y/F!#7y'K!#7y3F!#7y'!sB3pfF!x{0!#7y0F!#7y'!sB3!{1$!yC-!#7y,F!#7y'K!#7y0S5U!#7d/G!#5B1!%Vr%!s?$O!#7d1!%hZ%5V!#@\9p!#5R$!#7l+N!ym+N!#7l-U!#7lBH!#7l2Q!sw,!#7l5!&7w$!#7l2I!uP2!%Z\&!#75&S5!%k8%Cp+01S!#7l3O!#7l1J!#7l+X!#7l=m!#7l3r!#7l/rQ!tF%O2Q!sn3!#7l4I!#7l4I!#7l$!#9J'!sl2!#7l%H!#<--!#<B-m!s0&!#@b;!wE'9!sO'3S5Y!{K0I!{K+N!{K4I!{K+!sB3p!sB%p!sB7q!sB%q!sB7r!sB%r!sB-!{K'I!{K+N!{K3Z!#t}&9!x9&!s3$!{^-K!y42!%QF%!s?$O!{^2u!{^&[!{^>R!{^/R!wD+R!{^/Y!{^:2j!{O+U!sh,!{O6[!{O8M!uA2R!uA'!#Aq%S5\O!{O,W!{O4S!{O2!}b+S5]!{O>q!{O4v!{O0vQ!tF%O2Q!sn3!{O5M!{O5!zw$]!u;'!sl4Q4{f!w+'Q!{J+Q!{J+QO!#@@@19f!#FK,!#;|WP!xU+P!#;|,!s2$S5^!#[#$nf!#>WN!zU$4p!sZ&4q!s/'r!s/'s!s/%!#;wA^!{^&P!#;w,P!#;wQP!}d+P!#;w,P!#;w,P!#;w,P!#;w+_!#@-'!}3+!#@-$`!w0]O!w0+O!w0-!s2%!t4+O4S5aQ4nf!#>ZN!xs$4p!sZ&4q!s/'r!s/'s!s/%!w89a!v{&O!v{RO!v{+O!v{-O!v{-O!v{-O!v{,b!#70/K!#70'P!#7O$c!#73/K!#73'P!#733K!xM0!#730K!#73'!sB3!zF$!xm-!#73,K!#73'P!#73-S5d!#6v/L!#4[1!%bN&!%oq$!#6v0!%x5%5e!#6v=S!#6v-S!y=+S!#6v-Z!#?VAp!#7f&!#?Y-V!sz,!#705eQ!#706N!uS2S!uS'!#6Q%S5fO!#70+X!#703T!#701!$?m'S5g!#70=r!#703w!#70/wQ!tF%O2Q!sn3!#704N!#704N!#70$!#8f'!sl2!#?Y$p!#;>2!#;R-!#;i&!#Y@<nfM!{3+R!{3%h!{30N!{3+S!{34N!{3+!sB3q!sB%q!sB7r!sB%r!sB-!{3'N!{3+S!{31i!#RN&nfO!#94aU!vK+U!#5&,U!#5&,!s2$S5jf0!#4}L!#7]$f!#7Z&!s/'r!s/'s!s/%!#4}8j!wG&U!#4}QU!wF+U!#4},U!#4},U!#4},U!#4}+k!#R&+!tG$T!#8z&l!vv]T!vv+T!vv-T!vv-!s>&!t@'O4S5m!v~K!#7`$f!#7]&!s/'r!s/'s!s/%!v~0m!viNT!vi+T!vi-T!vi-T!vi-T!vi,n!|<0P!|<+U!|[%o!|?0P!ww0!|?1P!|?+!sB3!y[$!x?-!|?-P!|?+U!|?,S5p!#4S&_Q1B!%so/p+01V!#5u&Q!#8J4{!#8J%q!#8J=X!#8J-X!xe+X!#8J-_!#8JEW!#8J2[!sz,!#8J5qQ!#8J6S!uS2!%ZJ%!s?$!v'%rO!#8J+]!#8J3Y!#8J1T!#8J+s!#8J=w!#8J3|!#8J/|Q!tF%O2Q!sn3!#8J4S!#8J4S!#8J$!#<>'!sl2!#8J+W!wF+W!#8J'!s:$m!s0&!#8J<ofR!zm+W!zm%t!zm0S!zm+X!zm4S!zm+!sB3r!sB%r!sB-!zm'S!zm+!%a;,S5u!#8+&ofT!#8+aZ!v,+Z!#44,Z!#44,Z!#44,!s2$S5v!t/Gf!v1$!#6g&!s/'r!s/'s!s/%!#4//v!#4/MZ!w2+Z!#4/,Z!#4/,Z!#4/,Z!#4/+w!#7r+!so$Y!#7r&x!vd]Y!vd+Y!vd-Y!vd-Y!vd-!s2$S5y!udN!t/$pf!#6j&!s/'r!s/'s!s/%!vl0!t-U!tw-q!s2-r!s2-s!s2+!vl%z!{g0U!w[03S5{!{j0U!{j+Z!{j4U!{j+Z!{j1U!{j+Z!{j'S5|!#7W/V!#5&1[!#5&&V!#7W3p+01!%_{$S5}!#7Z=]!#7Z-]!xM+]!#7Z-d!#7ZE\!#7Z2`!sz,!#7Z5}Q!#7Z6X!uV2!%`2&!%kM$O2S5~O!#7Z+b!#7Z3^!#7Z1!$r#'S60!#7Z=|!#7Z2p+01B!#6x-!s7$Q!tL%O2Q!st3!#7`4X!#7`4X!#7`$!#;T'!sl2!#7`+\!wL+\!#7`'!s:$m!s0&!#7`<pfW!zX+\!zX$61!zX0X!zX+]!zX4X!zX+]!zX1X!zX+]!zX+62!#7B&p!%p:$!#7B]_!ug+_!#3\,_!#3\,_!#3\,!s2$S63!~TN_!$7E&qf!#67&!s/'s!s/%!#3W-!t%S!w6&_!#3W,_!#3W,_!#3W,_!#3W'64!#7E+!se$!zz%6S6!$P9]^!vg+^!vg-^!vg-^!vg-!s2$S66!udN^!ud+!sc&7Q4qf!#6=&!s/'s!s/%!vr0!t4@!sm$!tm-r!s2-s!s2+!vV%8!{60Z!{6+_!{U%9!{90Z!{9+_!{91Z!{9+!%fv%S6:!#6i/[!#491!%`}%!s?$!#6i5F!#6i$6;!#6i=b!#6i-b!wq+b!#6i-i!#6iEa!#6i2e!sz,!#6i46;Q!#6i6]!uV2b!uV'!#8H%S6<!#6i,g!#6i3c!#6i1!$zF'S6=!#6i<p!%06$!#6l4G!#6l2GQ!tO%O2Q!sw3!#6l4]!#6l4]!#6l$!#:f'!sl2!#6l+a!wO+a!#6l'a!#6l'aO!#6l=qf\!z=+a!z=%>!z=0]!z=+b!z=1]!z=+b!z='?!#6N&q!$k@$!#6N]d!uI+d!~e-d!~e-d!~e-!s2$S6@!~eNd!~e+!sc&A!#6]$rf!#5C&!s/%!~`0!t/@6A!vf&d!~`-d!~`-d!~`,B!#68+!sY$c!#68&C!vQ]c!vQ+c!vQ-c!vQ-c!vQ-!s2$S6D!vQNc!vQ+!so&q!so-EQ4rf!#5F&!s/%!vY0!t77!s[$!sv-s!s2+!vD%F!zH0_!zH+d!zg%G!zK,_!zK+!sB&H!#5`/`!#301!%eq&!%p-$!#5`3K!#5`%I!#5`=g!#5`-g!wA+g!#5`-n!#5`Ef!#5`2j!sz,!#5`5!&{6$!#5`2b!uV2g!uV'!#7?%S6J!#5`,l!#5`3h!#5`1c!#5`+K!#5`@G!#5`6L!#5`2LQ!tO%O2Q!sw3!#5`4b!#5`4b!#5`$!#9]'!sl2!#5`+f!wO+f!#5`'f!#5`'fO!#5`=rfa!yw+f!y[%L!yw,b!yw+g!sB%M!#5B&r!$_?$!#5B]i!u'+i!}o-i!}o-i!}o-!s2$S6N!}oNi!}o+i!}o-!so&!$:q$4sfd!}j4!t276O!vB&i!}j-!s2$O4S6PO3S6Q!#53+!sP$h!#53&R!vB]h!vB+h!vB-h!vB-h!vB-!s2$S6S!vBNh!vB+h!vB-!s2&r!s{-TQ4sfc!vJ4!t:-!sI$!sX+!#4y$U!$F1&!vN'Q1!$+k0e!}y2!%fq&fe!#4Q7!&D-%6!$5N%S6W!#4T7l!#4T-l!vb+l!#4T,23!#4T2S6X!#4W5k!#4W2o!s},!#4W&S6Y!#4Z,!$5Z8g!u_2!%e}$6Z!sB&O2S6[O2S6!$,7,21!#4`3m!#4`1h!#5?&]O2S6^!#4c@L!#4c6Q!#4c2QQ6!$,C&!sw3O2S6_!#4f-f2!#dP/2Q1]f!#8Y'!se2!#4\+k!wW+k!#4\'k!#4\'k!z-%`!#4_0!$Fa0!}l$Q!#4'^j!tR+j!|g-j!|g-j!|g-!s2$S6a!|gNj!|g+j!|g-j!|g-!s{&bf0!|b2!t5-6b!|I&!sS$O4S6cO3S6!%Ob$1f!|g-!#3q$e!v0&6PQ!#4C$fQ6WQ4NQ!{B%!zf%!x21!si&l!#9u$S6g!#9x,!s?&!xE@6`O2S6hO2S6i!#>>$f!t?$YQ6ip+01e!s4$_Q6h!~j&!&-}&!x['1S6jQ2XQ6jQ1Bff!{r%kO!$2y$!%it+p!$?c$!~]$lQ!|q7h!|q2m!t'%m!|7+S6nO2S6o!|q-2!|q4n!|q2i!#>S+p!{u1S6q!tl+f0!ti&rQ!|l/R!|l3RQ!tM%O2Q!su1S6s!{T%!{N$!un-!uS&fO1Q6!&7D'6tQ6VO!%l;,6tO!#[u,6kQ6j!#661AQ1?!w9&!so$!#[T$!sZ0!#6j3!sW'!sR'CQ!ui-Q2_Q6ZQ6!&I'&Q!u8%f!%Bt,6\!t}&uQ6l!t;0o!s?&v!t>,R!tN&!xa1S!#4a-!x^1j!x^2!'MN$6w!sB&O2S6xO2S6y!x^-4!x^320!x^2k!x^,!%;j<!{%-!%q0$6{!{%${!yH+S6|!v6'!y#/T!y#3TQ!tn%O2Q!t>3O2S6}f!#;v&6y!vQ&~!v;,!&SS%70g01a@S71!vY0!$~d$S72!v\8m!v\122!u>$73!sB&O2S74O2S75!tW$76!v_&7!v_43!v_2n!v_+77!{H078!vb:21!tJ%9Q2XQ79Q1B!%w-$S7:!vb7W!vb3WQ!tt%O2Q!tA1O2Q4NQ72Q78f0Q10Q76g01aZS7;!tK,3!tK%<!u2+!zA'5Q!s;0!u+%X!s;/S7=Q7<O3S7>!uQ&;!sB&Q7<!sZ+7=!sW'!|U%!w</4!tK%?Q1Bf!'TH$7@!%\+%!s%$Q1!s%/!'T?1s!s+$tQ1|O3S7A!'T:,uO3S7BO!'T/$S7C!'Tz<{O1S7DO2S7E!sB'|Q1wO!'Tl&Q!'Tg,Q2!'Tb$Q!'T],!'Sx&!'T?+!s6&4Q24O4O4f4!s?22!sO53Q10f!z+$FO!s[$Q!'Te%!'Ng;!'PY9=!'O=U!#;Q$FQ2CQ!'T7'S7!'YI$7HQ2P!'Rr,!s<&IO!'Q5G!s]'!ss'JQ2MQ7HO!'QE+!t~:!'UF86O6S7K!tBA!t2&!to'!'RSG=!'Rj[!vY'!v6'L!tE&S7M!tuBLQ2Pg01b<S7N!s7$IQ7JO3S7OO!'T[g7OQ2MQ!'U~'S7P!u}[!wR97O6S7Q!wREB!wR,S7R!uK/!s~98O6S7S!'UN&Q2QQ2U!'TC$!'T7$!'T-$pB0126!s+$7!s+$8i2L4__x!#nY$L!s+$9i2M4__p!#?:$Mi2N4__p!'TF$N!#3g9!#5O%f2f!#5I'f3!'Sw&@f!&;2&3f1!#>},;!'VH$2S7T!#8S$2_f!'35$2!#66+_f3!%u9$:O3Q1@f8Q1;f6!sL%f:!#7['!s+5!'T]6L!s+$9!s+$M!s+$Nf0!#:?%:!%}E'!#:?&6O1f4!#9$$4Q1Bfq!#:?&Q7T!#7X%qO1!#7:+6!~`%UO2f1Q7U!sF&f4f2f3f6fzO;!'U9&O3z10!s3$Oi2P3H!s3&P!'gf$!w0$0O4O3i2Q2A!wN%Qi2R2A!'X^$Rf1f0O2n200100001012!s/$00i2S1H!sK$S!'6%$!#Co'u!#Co/[Q6Z!#C;-Q!#Co+lO1Q6!&d356[!#Co1Q!sW,!#Co+!t<&v!t<0nQ6m!s`/R!t<,mO1Q6n!t<6n!t<2R!sW,!ym$!#@q$!#S~,!#@,$iO1Q!#Ay'!tS0|Q6{!sw/S!tS,n!s[&!tS-7Q6!&F6/6xQ6w!se/T!se,oO1Q6x!se%!uz&7!{~%!#As2lO1Q7:O2S7VO!#E3+6!#AR32!#AR1m!#AR+W!#E3E20!zI%XQ2XQ7XQ!#Eu+!#AL4V!#AL2VQ!tk%O2Q!t;3O2S7Yf0!w:,7V!w-474Q73!vG/W!vG+22O1Q74!vG'@Q7>!sM,X!sM,3O1Q7=!&K~$!#IL0Y!#Eq%Z!v|8!&7K-p+025!u|%[!sB&O2S7\O2S7]!wB-:!wB46!wB2!~U+S7!#Xw<_Q7?Q7@!w#7Zf0O2S7_!w&/ZQ!tS%O2Q!s{3!&Ob,7\Q7[!vi/[!vB,!&+L%!#3m'O2S7`O2O3g01b_S7a!vV0\!#L|<s!vS28!vS%b!sB&O2S7cO2S7d!vS-=!vS49!vS2t!vS,e!zoG7!tD%f!uJ$fQ1Bfr!tJ%g!vq&S7h!vt0]!zu3]Q!tq%O2S7iQ!tD1S7j!#II%hQ7jQ7;!t2/!#I,,!s;/!wH%gQ7f!zl'!#8A$rO1Q7f!sH/!sZ&!#3B$7c!#HU9!#Go07AQ1u!#GQ'!#Hn:rO3!'um$7k!#G{C6f1Q25!#G%sG!#BoD!'p9,S7l!#Eu<!#EZC!sr%@!s2$GO2S7m!#EeM7l!'sSC1c9S7n!#DCU!#EA$mQ7LO3!#DN/O6!#DMY!#D2CLQ2BQ!uw-!'s=H!tx%2A!tx6!#DIS!#D;$!#D3$!#D'<CQ1@f!#4Q%f1f0!#Cy21f!#<D'!s6$2f1O3S7o!~b+f4f!&Xc&g01c]S7!#]v%!#Ct'4f5O!#D@/4!#D@'S7q!#D1Q!#D'2!#CQ'uO!#CQ,:!#4=$rO2!~v$r!sG&O2!s/&f1Q7rf2f4f8f~O:!#C^$!#CW$!#CP$!wS$i!v=$!u+$!#7[$!%qs&!s;'!&E0&!sB&O3!#6^%>!&@&$!#6^,:!%O}$Q15f!tR'!#5C$p+01n!t30!+;|'!$p4%!s;$!%fe,0p+01aQ1Af0!#8G/<!uj%sQ1B!&E\$S7tO2O!#Io$1f4!%sJ$6!sj,`Q1A!&Y--!t6&O1S7uQ1Bfv!sk%!'aj$!t[/<!t[&;!tS%1Bfx!vz%L!#cO&p+02!'y_%6!sN%Q1:!tg+!'x5$!sx/=!sx&!#mv&!#hb$7w!#8o&f!w+'!%\n-2!&%{3!tK,3!'rN$6!sy&!#;y&!tV'!wk$!sq/!&$b4!tm/>!tm%4y!t/%S7xp+025Q1:f3!uW&:Q1:O2S7yg01d:S7zf7!u%/g01daS7{Q15!s?1!y9,?O1f7!#9z$!sM$8!s>&@!sM1@O1f!'WL$p+02E!%uL$!z$-AO1f9O2S7|Q15f9Q!&1u$!u`%f0!s:'!sP&O2Q7!vN$F!%uF$!sn-BO1f:!zp%!x$$}!sk%S7}f4f:Q!#_0-!+:$$7~!sM+S8!#Pb+Q!s>-!~a'X!s;/S81Q7~!#=;0}O!s:$!sW'81!sT'!$Ea$8!#_30!%s/'~!sv%3!#=Y$Q1!s%2!#^J97DO1S84O2S85!#=u,!sK%uQ1xO3O3S86!#>,%S87!sq&87!#^dK2!s<13Q10f5O2S88f5!+4'+!s2/O4S89!#_D35!s623Q!#^yK!#Zv?AQ2PQ!#Zf+8:!#\+w!#_Y,!%]:$O2S8;Q2B!#?h+Q7QO7S8<!tND8!#>F^JO3S8=!#[q08>!#=:H8;!s^2?O8!#]J_!sw&!+2P$N!tk$!t&+@!#AmC!#AF88>O6S8A!#a:|7!+4~+!#^JE!#A>+S8B!tc,!#b`\!#F/'8C!{@G!v{,L!+5{+7S8D!#B5&!#B9ULi2T4__x!sF%T!#BM%!#3}55f0f!{P$!%YL$;f5!s5%Ff6O2S8GQ7q!#B;%7!#AK$8H!#Ax&!s<'AQ1:f6!#SX$!#A|&6f7!#A|%Q!#BQ,!#:'$f8O2S8IQ1;f8!#9K%!sA+6!#7{$6!s|&7!#;K%!#Be<!#BqB!#_|$T!#B}$!#9Y$=!#O;%j!#Q[$p!%tH$f!#A&,j!#=i&1A!#Ay'EO1f=f3f<fJf9fCp+01JO<!#B{4O2O3i2U1l!w:$Uf0O1Q7|Q7a!#:h+7}Q80Q82Q!#8[&!#8^E!+Ek-xO3S8JO!#or2!#821!#7G53!#7W3!#7GkB!#7G-K!#L#}!|>'8;Q7O!|>-!tAC!#4\[7P!#NG\SQ!#j~0!sM98!#QrEP!#pN-S8L!~x]!~p0B012M!z@:;!~y'MQ1@f6!#J=%Af5!#jW$4!#@|$NO!#N>+!}m'5!~k15!~5%!~k/S8OQ1@f:Q1;f7!#3q$P!~f'!sV%S8Q!~h$!~b%!~Ze!#NY$!#NS&!~D%=!~M6f=!~O-3f<!~KA3!~D,i2V1sn200112V00021112U!s'$!sS$Vi2W3PO!#kT$Wi2X2PB!s2$Xi2Y2HL!s2$Yi2Z2A!x6%Zi2[2PZ!t0$[!#k7$!#O@&u!#4E':!~X$!#GN$?f3!#GN1;!'n9%15f3!#ML'!#Js$1f3Q7;Q!#Md,!#G<,!s;/!tB$7vQ7u!#G,0vO1Q7u!sH/!sZ&!#]B%t!yg4!#5/7!#Fg&84!#BP$R!#]?27EO3Q8J!#~;,!sh1!#G>+EQ!+UE$!#~bP!#F|66O2f6!#Fy,6!#Fy0S!#6XC4Q88!#6XI!#?NU!#Em$!#6o,T!#66O8=!#66M!#DLLA!#DL-!#75C!#D,C!#Bj-!#GvVm!$#[/!#7&h!u`,I!va-O8S8U!#75`i2\4__x!sF%\Q!|E6@Q8F!#ix$!#6q3f1!#6p%8O!#B$+7O2S8VQ!#6U$!#C1$f6O3!so$Q!#BB&f5!#BAK!#6_B\f0p+01c!#ki$y!#4O'>O1f6!#WQ+f5f7f<p+01Cf3!#zS&!#6Q/!#[\&[f0O1!#y}'00211000!s'$i2]2Hi!sL$]!s+$0O4!s\&!#6,$Q!#zc<!sF$S!s+$R!sLC!#6s$!#x3,!#y+0S!#x0+!#5q'!sP%x!sP2T!#ws+O3Q!#u=$!#64$:!sP2W!#t|+O3!%Vd&:!s+$!#xJ$!#tL;!#=B$!%\c$!#sSA!#oE$!#qk+!#sF28!%\1&!#sF4!v7$!$Kz&7=!sg$!t#'!$8=$!t'-!uK'Z!s6$!sq'0121f8!#_g'!sd-n!#b<$!#>j&Z!sX%!t;'!#TO$!&}/,pp+01VO2S8X!u}-0!#I<&ZO2O!$$b$1fl!#_Y'!sf-!%:_%2!u2,!tL$!%YD%O2O!u^+!}H%3p+02<p+02!$o'$C!s1$!y;+!#<c&7!$^3/!#rR%!vZ+0p+029p+028!sS$!t],q!xn$!t]+q!uB/[O2fpO!#39$1fn!#`k'!ta$;p+02:!ta,:!ta46!ta2q!ta5!t\%!sS$!ta&!vt/!v7-ZO2foO8!v9'`!zN-;!ug0!t{&zQ1:f4O6!z#$y!#bn&!tR+!sn'g!ya-!'Jc%!wM%1O!'Jx2p!#y@&O2!v@$!#gl%p!&gk$:f5!ym,!sp-X!sp:7O!'6x'!#gr+7c!t]-Y!um%1!#yK/9O1O1S8Y!tP3E!#Q}$6!sc0Y!sc%7b!t412XQ8YQ!#zp&!t@'2Q1Rp!#k2%!y3+u!xt&!wY&u!y3/_!tP1V!#8M$6!ss09!ss/t!x6&!ss&t!xN0^!#~#%eA!t7&!}I%7{!uH&!s;,3S8ZQ17Q8Z!u5$!sH/v!sH+[!sH$[O1!$&M2a!#40-!#4|0x!tC&S8!$\$-B!#~W3>!#~W1y!{='S8]!#5W>s!#3l,1!#~6,b!#~62bQ8!$[~&!sx3!'ho-B!%A^'S8^Q!$Kx1!&eP%8_!ua8y!ua+`!u/%a!ud&C!ud4?!ud2z!ud,b!tj/S8cO2S8d!uj0!zv+!,%~$8e!uy,S8f!u|0c!u|3cQ!tk%O2S8gQ!t;3hO2S8iQ4NQ8_Q8cf9Q7;Q8e!x6&O2S8j!#Jx+!s>-!tj'X!sS1kQ8e!#K/0xO1Q8e!sW+8k!sT'!#k6%l!#k6/>!#k6&!x{$S8m!#k6,!#J0$!#J++3Q1!#RA%n!#XOc!#eL,!#c_Z!$At83O6Q8C!#};S2N!#};1S8o!#EvI!#a_&6rQ1@f2Q7T!wt,_!+fd$!yP%!#DQ99f0Q7yQ!&yn$f3f9O4!#Cn5!#];$a!#qc/?!z[%p!{E+!yP-!s;/!yP+!s;,S8qQ8p!yP1zO1Q8p!yP,q!sT'!$Qj4@!tH%r!u+&O2!#`$6!#_z3!$QE'!#_l<n!#P&+!s+/4!+}n-!s2/S8sf2!#P}-!#POY!$KtG!#n4&I!yE$S8t!#O}h7I!z82u!su`!$Qa+!'J2$!t&1v!|}[G!#l;F!$LX+8w!v4-7K!$-ra!yq3!#8f-f!#<}&O2Q2kQ38!#_f$2VO2f8!#NaQ!#^6+!#9M$F!$Jh3B!$Jh1!#|:%O2Q7yf!#zz&f4f3f5f@f;O9!~&5!$J94^2Z!s6%!+Xc%7Q8^O1Q7aQ8dQ!#8|%fQ8hQ8jQ8lQ!#7L&!}$9!$[1'!$[:-86!$:>8|Q1}!#[I5!#[M;8sf3Q26O4f1!}+,!$:F~!$:F4!#yq%JO2S8xQ!,'d2!$:NX!so&D!#WK+7!#ivY!u1AD!$9iR!u'F!#<6a!#m\B!#wL%D!#5B4!#;h$O!$:$~!$9]$!$:$,7o!~F'!#v#'!~O%8!~O$!#<f+4!#<f;!~bJ!s+$N!#=2%;!#;/%Q8!$9>%!#;A,!~T%!sC%f2f3f>f9!$9>:8g!$9>2?O!$9>2!'@Y$!#=v&!$9>&D!$9>3@!$9>1{O!$4s,4!t30@O!$9>5A!#?:$!#HH'gf0!$8p'>Q!$8p2f!sg5B!sg&!$8J+~!#>I$!$8J/6Q!$8J5}!sO+!sx0C!sx&!#Y]$!$8A4E!uY/J!$8A<9Q!$8ACD!sq/I!$8A?DO1Q!$85$;!#VH&7yQ!$7},!te$Q!$7x0!s:%!ws+E!$7x9F!sM1F!$7x/K!$7x3G!$7x%8!uH$!$7d%1!&dD'!$7{0!'y]$!#oS$L!$7{3H!$7{0p!&qA&O2S8z!$7~3H!#Cw${!sP/S8|!#EG,!sA0!#EJ,!sY2}Q8{!#EM/!sB&Q8{!s]+8}!sZ-!#K}%~!#EV/!&Wv&p!&]a%2S90!#~[J85Q7k!#;:%S91!sE&91!#oi=!#~[-!s+-7F!$7X:S92f5!$od%!#;dB!$6_D!$5YD!$LyWm!#:'1S93!#9:C!#F]V!$6i&2NO3S94!#:S8!$69F8?!sHD!#F]Z7S!#F]G!$4k,95!u2,!$3B/!$#J|8EQ8GQ38!#~V+9!#g8+!+n]$!#ZE%3F!sG'7Q3FQ3FQ1@f<Q8IO2S98Q1@Q8V!#4\%A!$3&%O2!$2XK!#<&<!$#&9yQ!$2g+2!#Zj%p!%G&+!#7-'0!$#A'G!#;K'K!$2h'>fGf9fIfDO>!#<L4!#`c'!$2b$8y!$2b%!#5O$8zQ8|Q8~Q!#3,O!$2T'S99!#3,&9!#3,H92!,PX0!~cD!$1{~!$1{,8t!#zkM!$?7:u!#F7E!#FNVt!~y~!~y`!#R'/!$2l-!~L~Q!$2g8!|>&S9!'-h$96Q!~A+!~7%1;f7!#?&$5f8f9!~5~7y!#d1$20!$29%!}v1!$29'K!$29%!}vA!}t-!$25>!s+$W!s+$X!s+$Y!s+$!%MP$!$1n1{!#3K'@!$1n,E!$1n3A!$1n1!$S'%p+027!$1n$!#?_'AO1O1S9;!sM+!#A8+!s;0!#A5&!s;-S9<Q9;!#_Y0|O1Q9;!sW+9<!sT'!#_Y$81!$Qu90!$1M;1|!$1M0!sM2R!$R4,x!$1tF!$14-!#U^-8!$1h:!$Q>'!#_pY!$0lQ94!#5#M!#@oE!#4O?;!#Vm/!#3xd!#?&-U!#3Xg\!#3^%!yJ9!$/<+!#3E+!#Sk$7f2O3Q8H!$>e$8!#SQ'f8f7O!%xx$;!$K,&!#>u$f6!#>tQ!$/9C!#3e$f0Q7yp!%ot$!#3S%@!}~+D!$/E,D!$/E%AfBf=f3O=!#3[5!$/DE!sF$!$/>2^!$?I$_1ei2`1n!#4?'1!#4?$_1112`!#4?$i2a1E!s1$ai2b2Eo!s2$bi2c2El!s2$ci2d4H!,Rb&d!s+$D!s+$C!s+$AQ7=f1O!xG%!#4w$!$0:G!sD-!uF3!sF'1!sF5!%Tx+fwO6!$/Z&]p!%SR&!#u1$!$PN&!%O#$m!%b73p!%VH+!y_$!%KP0!%TW+!%Y0/!%YD-!%Y[&O4!$/L'4N!tF&!%PO9p!%Yv-S9=!%PU4Q10Q9=!#86%!%XI$6!s]$f!vn%!xL&!x\&p+01cO4Q1]ffO1fhO6!$?&$!sD$Ai2e2L!$DU$e!%V,%!wk%212ei2f3LZ!#]X$fi2g4LZM!}C%g!x$?212e!sZ'h4LZM!}}%h!sZKi4LZM!y>%i!sZKj4LZM!#3A$j!sZKk4LZM!u~%k!sZC!&_b%!{#+fi2l4LZM!w1%l!se+1!se:!&yc$!se/m4LZM!y'%m!seElf@!se1n4LZM!$48$n!seD!'XE$!se/o4LZM!|T%o!se=!#?K'Q4!%nF&!#_X'Q4!%};&S9!'Cp:!'x&%AQ4cQ4l!'wP,p!'uF:!'th$!#?T$9!'CB21B!'u@$9!'B{-!$%J0f~!$%G1!'dj'S9!'Bx=Q1_!'sr$!u['!~x'1?!tA&A!~y09AQ9!'C0&9!'C0B!sh&!&6+/Q9BQ1]!v0-!sm2Q4{Q4b!vS$aO1Q4h!vl$!%}A5S9CeQ!s&&!x\$f!w{-O!w{5!x6'!wx&4!-6R$Aef1!#O%$!s$,Q4NQ4PQ4Rf3Q4N!+5x&4Qf2Q4kQ!'p-$4uQ4v!vg'!%b>Sf8O1Q4lf8O!%b8$!s/&19!s8'n!s/&!%b+H!su%p!sc'q!s/'r!s/'s!s/%!&VG8!tw@|!tw%|!tw'|!tw'!s8&n!s/&!twJ!su$p!sc'q!s/'r!s/'s!s/%O4O!&9u,1]!,4a$]!#Ga$!s<'^!&+6$^!+#b'!#G|$f0Q4|Q!'iZ9@Q54!t#0<!#9q'A!t&1a!t&'!sB'!t,&pB0121Q55Q!'\$$57Q58!xw\p!&/Z%!'fN$!w%%=!w%'!s8&n!s/&!w%J=!w%%!sc&q!s/'r!s/'s!'gW%4!tz]!s0&O!%j3&!s2%!#>P$!s>&n!s2,5!%j0KB!%j0'!sl&q!s2-r!s2-s!s2+!y@4=!x?+B!x?1b!x?/B!yF-1Q5<Q!'U_9@Q5A!t,0A!t,+F!t,1f!t,/F!yF5BQ!'Gp$5EQ5F!yF`!'7[+GO1O4S9D!'R#'Q!'RC$!yL%!wDOf!wA%!sc'q!s/'r!s/'s!'S0%!yLI!ta$!tp+!y0&G!y0-G!y0RG!y0+G!y0-G!y0-G!y0-G!y08B!x%+G!x%1g!x%/G!y01JQ!'AK9@Q5P!t,0F!t,+K!t,1k!t,/K!y05QQ!'3~$5TQ5U!y0`L!y0+L!v+%m!s2+S9E!'>/%!y3%!wGO!'>e$p!sc'q!s/'r!s/'s!s/%!y3A!tO$!tj-n!s2,!xvML!xv+L!xv-L!xv-L!xv-L!xv8G!wo+L!wo1l!wo/L!xv1YQ!',}9@Q5_!t,0K!t,+P!t,1p!t,/P!xv5`Q!&y$$5cQ5d!xv`Q!xv+Q!xv-!s2%!u4%!s2$S9FQ4nf!wJOf!wG%!sZ&4q!s/'r!s/'s!s/%!xy8!t=$!tX,!xdMQ!xd+Q!xd-Q!xd-Q!xd-Q!xd8L!w]+!,\@0!'/A$!w]'Q!xd1hQ5i!~\'!&n@&Q!xd&!+8i-]fP!t,+U!t,1u!t,/U!xd5lQ!&l|$5oQ5p!xd`V!xd+V!xd-V!xd-!s>&n!s2+S9G!xgK!wJ%f!wG'!s/'r!s/'s!s/%!xg/!t'L!u4+p!tt-q!s2-r!s2-s!s2+!xR4Q!wK+V!wK1v!wK/V!xR1tQ5u!xR'!&a='!xR&w!t,0U!t,+Z!t,1z!t,/Z!xR5xQ!&aY$5{Q5|!xR`[!xR+[!xR-[!xR-[!xR-!s2$S9H!wMN!t/$pf!wJ'!s/'r!s/'s!s/%!xU0!t-U!tw-q!s2-r!s2-s!s2+!xU4V!wN+[!wN1{!wN/[!xU061Q62!xU'!&WK&!s]$@Q6!#J10Z!t,+!&Un-1^p!#Jf&!t0'_!xX465Q!&W&$69Q6:!xX``!xX+`!xX-`!xX-`!xX-!s2$S9I!wPN`!wP+!sc&JQ4qf!wP'!s/'s!s/%!x^0!t4@!sm$!tm-r!s2-s!s2+!xB4[!w;+`!w;4A!w;/`!xE1>Q6?!xE'!&ML&Q!xE&B!t00_!t0+d!t04E!t0/d!xE5CQ!&MI$6GQ6H!xE`e!xE+e!xE-e!xE-e!xE-!s2$S9K!xENe!xE+!so&q!so-LQ4rf!wS'!s/%!xH0!t77!s[$!sv-s!s2+!x34`!w%+e!w%4F!w%/e!x31LQ6M!x3'!&D@&Q!x3&Q!t00d!t0+i!t04J!t0/i!x35RQ!&D[9@Q6d!t40e!t4+jO1O3S9M!t70K!t7/jO1O1S9NO3S9OO2S9P!t@,eQ6fQ4N!yD&6cQ6cO3Q9PQ2R!s7%!%c1$9MQ9Ofg!tj&9!#jE$8Q!&8A$!t6'k!uG%!t%&2R!sQ%O2!tb,fz!#iX$!#iJ9!&Mg%!#d:+!s+$!#iFC!&\b%!s]2!#iIC!&li%!s]2!#iLC!&}d%!s]2!#iOC!'7I%!s]2!#iRT!s+$!#iJT!s+$!#iBT!s+$!#i:T!s+$!#i2?!#4NW4jQ4l!+Yr$4Q4m!s0+gO4Q4n!s5'!#47H!#eD$4p!sk+q!s0+r!s0+s!s0&!#\xTf{O1Q!+V7%4Q!+V#%4Q!+Uo%4Q!+U_%!#LCK!su$p!sc'q!s/'r!s/'!+U4$!#5F47O1Q1]f{!#?l0\!~}'!s?$1O3O2S9QO2S9ReQ9Re!wf,1\!#he%\!sj&9QO2!#iC&4QeQ4QeO4!~2,!xh$!&Ko$!&cn$!+q>$Di2p2t2!sJ$pi2q2s!$\D$q!+}8%fPfbf^f]f0!$Q-%Ai2r3SN!$#c$ri2s2L!s2%si2t2_!&#<$ti2u3H!-Ng%u!z,'1!%+1>d!{2?!sL+c!sLHb!sLCi2v2E!-jZ$v!sREw2En!s2$w!sREx2E!%/5$x!txHa!sLH=!sL%i2y1x!sQ112y!sQ1>!sw7!sL%i2z2SH!wr$zi2{3BF!#za${!s_$!y'&!#5M>!t3+D!#5sASi2|3BL1!s3$|!sY$Y!s+$[!s+$X!s+$Wi2}2H!yF%}i2~2H!t'%~i302HbpB0130i312HW!s2$1i322I2!s2$2i332I1!s2$3i341R!s1$4i352s!sI%5i362s!sI%!#5S$F!s+$G!s+$!tE%I!s+$J!s+$Ko").
Qed.

Lemma CFG_lzv s t : lzv t = lzv s -> CFG s -> CFG t.
Proof.
  intros E (C1 & C2 & C3). pose proof (lzv_fields _ _ E) as F. repeat match type of F with _ /\ _ => destruct F as [? F] end.
  unfold CFG. repeat match goal with H : ?f t = ?f s |- context [?f t] => rewrite H end. split; [assumption|]. split; assumption.
Qed.

Definition WRUN (s1 t1 t2 : deflate_state) : Prop :=
  exists W C B bnd ms pm,
    REL W C (Bx B 0 (ds_pending t1)) bnd ms pm t1 t2
    /\ (forall i, i < WHI s1 -> W i) /\ (ds_level s1 <> 0 -> bnd <= ds_strstart s1) /\ SYMB B s1 /\ HWI s1
    /\ lzm t1 = lzm s1 /\ ds_sym_next t1 = ds_sym_next s1 /\ ds_pending_out t1 = 0 /\ 0 <= ds_pending t1
    /\ cs_avail_in (ds_strm t1) = cs_avail_in (ds_strm s1) /\ cs_avail_out (ds_strm t1) = cs_avail_out (ds_strm s1).

Lemma WRUN_start s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 -> WRUN s1 s1 s2.
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) I1 Hp. pose proof (iv_po s1 I1 Hp) as Hpo.
  exists W, C, B, bnd, ms, pm. split; [rewrite Hp; apply rel_Bx_same; exact R|].
  split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hpo|]. split; [lia|]. split; reflexivity.
Qed.

Lemma WRUN_put_byte s1 t1 t2 c : WRUN s1 t1 t2 -> WRUN s1 (put_byte t1 c) (put_byte t2 c).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao). exists W, C, B, bnd, ms, pm.
  split.
  { pose proof (put_byte_rel _ _ _ _ _ _ _ _ c R) as R1. rewrite put_byte_pending in *.
    apply (rel_weaken _ _ _ _ _ _ _ _ _ _ _ R1); [auto| |apply Z.le_refl]. unfold Bx. intros i [X|X]; [left; left; exact X|]. destruct (Z_lt_le_dec i (ds_pending t1)); [left; right; lia|right; lia]. }
  split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [rewrite <- L; reflexivity|]. unfold put_byte. dsr. split; [exact Esn|]. split; [exact Hpo|]. split; [lia|]. split; [exact Eai|exact Eao].
Qed.
Lemma WRUN_putShortMSB s1 t1 t2 b : WRUN s1 t1 t2 -> WRUN s1 (putShortMSB t1 b) (putShortMSB t2 b).
Proof. intros H. unfold putShortMSB. apply WRUN_put_byte, WRUN_put_byte, H. Qed.
Lemma WRUN_set_strm s1 t1 t2 st1 st2 :
  WRUN s1 t1 t2 -> st1 = st2 -> cs_avail_in st1 = cs_avail_in (ds_strm t1) -> cs_avail_out st1 = cs_avail_out (ds_strm t1) ->
  WRUN s1 (set_strm t1 st1) (set_strm t2 st2).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao) <- E1 E2. exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_strm; exact R|]. split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [rewrite <- L; reflexivity|]. dsr. split; [exact Esn|]. split; [exact Hpo|]. split; [lia|]. rewrite E1, E2. split; [exact Eai|exact Eao].
Qed.
Lemma WRUN_set_status s1 t1 t2 v : WRUN s1 t1 t2 -> WRUN s1 (set_status t1 v) (set_status t2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_status; exact R|]. split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [rewrite <- L; reflexivity|]. dsr. split; [exact Esn|]. split; [exact Hpo|]. split; [lia|]. split; [exact Eai|exact Eao].
Qed.

Lemma WRUN_flush s1 t1 t2 : WRUN s1 t1 t2 -> INV t1 -> INV t2 -> ds_bi_valid t1 <= 7 -> ds_pending t1 <= 65536 ->
  DREL (flush_pending t1) (flush_pending t2) /\ INV (flush_pending t1) /\ INV (flush_pending t2)
  /\ lzm (flush_pending t1) = lzm s1 /\ ds_sym_next (flush_pending t1) = ds_sym_next s1
  /\ cs_avail_in (ds_strm (flush_pending t1)) = cs_avail_in (ds_strm s1).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao) K1 K2 Hbv Hpl.
  pose proof (bi_flush_noop t1 Hbv) as NB.
  assert (Lf : lzm t1 = lzm s1) by exact L.
  pose proof (lzm_fields _ _ L) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10).
  pose proof (flush_pending_DREL W C (Bx B 0 (ds_pending t1)) bnd ms pm t1 t2 R K1 K2) as X.
  unfold WHI, SYMB, HWI in X, HW, HS, HH. rewrite E1, E2, E3, E4, E10, Esn, Hpo, NB in X.
  specialize (X HW Hb ltac:(intros i Hi; left; apply HS; exact Hi) HH ltac:(lia) ltac:(intros i Hi; right; lia) ltac:(left; reflexivity) ltac:(lia)).
  destruct X as (D & J1 & J2 & L' & Esn' & Eai'). split; [exact D|]. split; [exact J1|]. split; [exact J2|].
  rewrite L', Esn', Eai'. split; [exact Lf|]. split; [reflexivity|exact Eai].
Qed.

Lemma putShortMSB_strstart s b : ds_strstart (putShortMSB s b) = ds_strstart s. Proof. reflexivity. Qed.
Lemma putShortMSB_strm s b : ds_strm (putShortMSB s b) = ds_strm s. Proof. reflexivity. Qed.

Lemma zhdr_WRUN s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
  WRUN s1 (zhdr_st s1) (zhdr_st s2) /\ ds_pending (zhdr_st s1) <= 6.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#$`#p%1p%2p%3p%4p%5p'2g000nS10Q10g00MFf1f0O2g003_f2O1g007<S11g0000S12g00@7S13f3!sB$8kS14O3g01eaf4f3f2!sf$5g01g<S15f4f4f3!sG$hQf5!s3%Q11!t<$1ilS16f5O1Q16f4O1O3g00J>S17Q!t8$9eS18f6O1!s5%??S19Q15f7g01kAS1:g01;@S1;g000NS1<!s}%lXS1=g01m6S1>f0Q14O2O1S1?g01mSS1@Q!s%$f7g00?ZS1AQ1<Q12Q1=Q1>Q18f7O1!s[+Bg01nhS1CQ1Cg01oES1DQ1Ag01oeS1EQ1Dg01<US1Fg0216S1Gf7!v9$C6S1Hg00CTS1IQ!s%$g00D9S1JO1O1S1KO1S1LO1S1MO2Q1HQ!s8%NO2O2Q!s:%D!th%g022LS1Og022iS1Pg023FS1Qg024[S1Rf7O1O2g0263S1Sg007VS1T!u=%H!tI$!tA&U!t&%4!ug'SQ!sM/g00kKS1V!sU&O1S1W!th&JO1!sZ'>!sZ+!sC$U!sF$!sZ'S1Xn010!s#$20000!s4?!sh$O2S1Yg026PS1ZO2S1[Q1Y!sN-101S1\Q1F!t6'!s%+!ts&O1S1]O1S1^g027hS1_Q1\Q1^O2!s$%S1`g028HS1ag029US1bg02:5S1cg00S=S1dQ1`!sn%e!vN'L!s6%fO2!vx&;JS1gQ!sG&V!s%C]!tg'h!tr'!s$,S1i!te%jQ1`!u_3kg02;hS1lQ1dQ1kO1g02=?S1mO2!tU$>US1nO2S1oQ1:Q1;!w[$0!zx+Q1@f6Q!{756!{7-pQ!{2$!ys$AQ!{$$!v|$G!sL%!z6$!zB6Q1OQ1PQ1QQ1Rf6O1O!yU'!s\$!yo86!y;+!yX66!yX/!yKWqQ1ZO2Q1q!vb3r!uE$^Q1_Q1r!xw+S1sO2S1tO1S1u!v'&!~f%Q1tQ1aQ1bQ1c!w=$!sJ$vO1S1wQ!xq'Q1gQ1wQ!x&'xQ1t!tF3yQ!w}&yO1Q!wx%Q!ws%zO3g009IS1{Q13Q1o!ur&O2i201zpB0120Q17!v<$8!#5g$2Q!#5B%!xW1BQ!yN8|!tJ'|!tJ3}!sf1?Q!u28~!sf'~!sf1O3Q!u&&}!u&+!t}+g0178S20Q1d!x=$20!u&<!w-%`!w-+f0O1!vz&S2!v}'!s<&iO2S2!tO$!u]323!tu&23!u]224!tA1p!u]825!sf'5!u]:24!wa-11c!ub$1Q17!uS$d!wa$!u]NQ1df7!~S$26!ue+7!ue%26!ua&8!ua89!ty'9!ua3:!ua4!{+'!vh$!vY%!uq4;!sv';!uq;:!xP11g02?lS2!}j%!#3J%!z[$g02@HS2=!s?'f5f!#>}$12cS2>!s=&0O1O2i221s!su$2O6O4Q11!{J/!s{$O3!{`,7!{`/8!#597f8O!#4z'2?!ur'@f8!#5M+2?!#59;!sc$!#59G8!#59,!s\$!#5978O!#59=!sC,!#59US2@O2S2A!#5<$2A!x>3B!#5<+2B!#;5-2C!z=08!z=%D!z=+E!z=&D!z=&FO2Q2C!t,3G!yE'G!z=3H!#3W3!#B-'!#9p,?Q!#=_62I!u+-I!u+0JQ!|#$!{t$2J!s^3K!t]'K!z|;H!z|10Q!zw&G!yk%!#:|$!zr&Gf7f6f1Q10Q!zm&G!zm%!zh5!#;\%!sl$!zh,!y_&!zh'9!zh99!zh-L!vE,9!zh-L!zh<9!zhL9!zh-9!zh&S2M!zk59!zk?9!zkLS2N!zn6O2S2O!zk&O!x,3P!xe-P!xe0Q!zk09!zk%R!zk+S!zk&R!zk&TO2Q2Q!t,3U!y4'U!zk3V!w`0!wL/8!wLDf0!wG5!}K%W!u^&W!tW3X!u^-X!u^0YQ!}/$!||%!{}4Z!u7'Z!{E;V!{E:R!zH%R!{L$!{E&Rf8f7f2!{E-R!{E;!s^%!#5E%!{E+!yj$!{E,:!{E9:!{E-[!vw,:!vw-[!{E<:!{E6S2\!{H9:!{H-:O!#72::!{E?:O!#EE`2]!xb&]!x&3^!xb-^!xb0_!{B0:!{B%`!{B+a!{B&`!{B&bO2Q2_!t,3c!y1'c!{B3d!{B1[!#3h8!wI'!vz7f0O2Q!#30&!~4<e!up&e!ti3f!up-f!up0gQ!}p$!}e%g!s^3h!uI'h!{T;d!{T:!#4U%!#<I$!{T&Tf9f8f3!{T-T!{T;!#=%%!sl$!{T,!y3&!{T';!{T9;!{T-i!w1,;!w1-i!{T<;!{T8j!{T9;O1O2S2k!{=&;!{W<;!{W?;!{Wcl!xe&l!x,3m!xe-m!#Mv+2!zS$o!{Z0;!{Z%p!#M]/2p!#M]%Q2o!t&3q!y1'q!{T3r!{T1i!#3w8!wI'!vz2!vk$f0!vf6f0!va9!s>+!v\Zs!v\&s!uX3t!v\-t!|C0uQ!~q$!~f%u!s^3v!v8'v!|C;r!|C6!#K|$!{F$d!|J$2=!s:'f9f4!|C&!s8%!|C-S2w!|F'!sB%!},$!#4r$3!#L|+;!#L|-<!|F9<!|F-x!w{,<!w{-x!|F<<O!#A;J<!#8q,<!|@<<!|@?<!|@cy!xb&y!x&3z!xb-z!|@-{O2S2|!|@0<!|@%}!|@1}!|@+|!t&3!#Th&2!#Th1S30!|@1!wC-;Q!tI$31!#P@,31!t$232!t$&32!z0:30!z011Q2n!#c4$AgS33f<f<f;f0f7O5!y7&@f<f0O2!tR$f0O2O3g02CHQ18f=!y>&g02CjS3!#P9,!s@&3!yg&!sO'O!w~%8f>!s7&Q1<Q!s^/?!s^+!#^N+f1O1!z+<A!z+LA!z+-A!z+<A!z+?A!z+b35!z+$S36Q35!x%37!z/,37!z/+!tK$5fBQ1@fB!wN'A!wN%S38!}~&C!}~2f3O!#^g'@fCf1O2S39!zs0C!zs$3:!#@i&3;O2S3<Q1gQ3:!#@l$3=O2S3>Q39!tz00S3?!y}'?!{#3@!tX@B!tX%AQ!t<%BQ!t1%CQ3A!t13D!t1'D!{0;@!{0+i232W1pB1123i243hdrpB2124f1!yq,@!yq&S3E!yt/g013=S3FO1Q!w]8G!w]-G!w]038!#6T+C!#6T-D!uz'@fDf!xf$HQ1lf0!u=$S3I!vK+J!sO,C!sO%!#S:&3!#S::3JO!}v2!tR+B!tR7!tI$Q1df!ve'S3LO2S3M!tQ&N!sN'KQ!tg+!t;,N!t;&S3O!#36+<!uj-!tE'!#:@&CfBf=Q!#:$$S3P!#:'+B!sS%CO1O3S3Q!u+,D!u+/E!v/,Ef3O2S3R!u5&E!u5+S!v]+T!w-/!sT$U!u;7T!vP2g01O\S3V!vE%!ux0!v9$W!sf'3Og02DMS3XfDQ3MQ!s@$g02EmS3YfDQ3H!s[%Q3Lf1!#=&%3LO2!#FR$g00QeS3Z!x=$HO1S3[O1S3\O2!zR&3ZQ3LO1Q3\O3S3]eQ3]e!sa'15ES3^Q!sY%_!sY,^!sY&_O3S3`eQ3`eO9O5!#Gl&!#m[,!{8$!#64:!x{$!#64GD!#64,!s\$!#647DO!#64=!sC,!#64Ya!#=:$3a!}R3b!}R-b!#=:+3c!vO'f2Q3cO3S3deQ3dg02GKS3e!vCJE!vCLE!vC-E!vC<E!vC?E!vCcf!vC&f!vC3g!v7$!{s$4Q3g!s1+1^O2S3h!s4'_!v4JG!v4LG!v4-G!v4<G!v4?G!v4ci!#<_%jQ3i!v71!yE&pB1000!s+%!}k%bhS3kg00\lS3lO1g00cHS3mQ!s3&ddQ12!#:e$ng00eBS3oQ1!$&T$e`S3pg00fDS3q!s;'foS3rg00gNS3sQ3sg00gnS3tg00i2S3uQ!sQ&Q3rQ!sG$Q!sB%VS3v!t`%jA!v0$JO2S3wg00o@g00n9S3x!s>$4O2O4g00l0S3yO7S3zg00m4S3{Q3sO1Q!t19Q!t+'mVS3|Q12Q!s+&wQ!s~&!wV%O2S3}O3Q3}O3S3~g00jdS40!sK'WO2S41O4Q3yO7O8g011O!t=,tO2S42g0121f0f!#5o$<Q3FO!}V%<g013]f0f2O2Q3FO3dg014I!uL%f1O3O4S43i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128!sr$!~i$0!#><$44!{X$AQ1Af1!u[,!ue-45!uM$!y0+128f0Q13fGO1fCO2i297__arith!t@$9i2:6__sat3!s6$:i2;7heq_!#?m&;!#w6&:Q1;g019hS46g02H<S47Q46Q47fDg02IXS48!w[%GAS49!#68$3fDO1g02JfS4:Q1bf!}&%O1O4O2S4!#Ws$3Q4;O!uE-O2S4<Q!st$Q49Q4<!sp$!s-%4:Q1gf!uh%hO1S4=!st,>!st'>!st1!#:v$1nO2!}H&S4?eQ4?eQ3OeO4!#=q%f0O6i2<1H!um$<Q1dQ3AO1S4@g02L2S4A!#D0%4BO6!sD$9O1S4CQ4A!#E{%4DO6!#FR9!#4E$!#Ee64E!#Al%4!#>d&!tz&S4F!sk9!#EG54!#pL&4!#pL1!#?/'4F!ur&O2e!ys$!x]%4i2=1!s7%=f0!~Q$6cQ3!tY$!#E=/JoS4H!#E=94!#ps,4I!#E=:Q3<O1S4J!#EA6Q1@Q3H!#IY/DO1O1S4K!#IY&4!x2$gQ4K!#IV$4MO2S4N!#Aj+S4O!sv1KQ!sZ$!sO%P!v?'P!v?;OO!#BH0S4!#Co&4CQ4Q!#GU0!s6-Q3BO1S4R!uN54N!z8,S4S!s<'P!#Cn54S!tL4T!tL'@Q!s2+!#Eb%4TQ3PQ!#E_E!u~$R!vv0E!vv%U!vv+V!vv&U!vv&WO2Q!#E~+4X!ss1UQ!sW$!sL%!u=5X!u=2!wu$2Q33fE!tZ/f0!tM+YO2S4Z!t&'!s4$[Q1gf0!t]&\!sc%3R!sF%f2O5!#U4$!sw$4ZQ4\O2!s1$[!s1$O3Q!#GD$F!u/01@fFf4O2!tN&!$+:'4]!uu$f!$+5%4^O2S4_!#I-%F!yB&S4`O2S4a!v1&b!t$3E!t$$!sq$!sg%cQ!sX%d!v=2b!#4/'eQ3XfFQ4aQ!sK$Q3YfFQ4_Q!sa$Q4`f!#^f&4`!#Hb&Q!#H]$4_O1S4fO1S4gO!#H],4`O1Q4gO3S4heQ4h!#H]%Q3^Q!sT%i!sT,^!sT&iO3S4jeQ4j!#HX/c!us&O1S4k!s\'f1Q4kO3S4leQ4l!#I'5!~~%!#@;4S4!#f?,4!#f?,4n!t&+5Q4nO3S4oeQ4oQ!#Fd-!s|$!#CV:!sB$!#CVGH!#CV,!s\$!#CV7!#}j&!#CV7!sC,!#CVX4p!#Fd$4p!v>3q!#Fd-4qO2Q!#FY7!v%@J!v%LJ!v%-J!v%<J!v%?J!v%cr!v%&r!#FVFQ3kQ3lO1Q!#FG%Q3nQ!#F6%Q3p!#DN8zQ!#DpFQ!#Dk/!s+/~Q!#Dg'!s'-40Q!#D^,Q42Q4!#<6$5!#CT$!#CK$!#CC+!#C6,!s%&45!#C=6!s09!#CN7JO1fFO2!#CC&>!#CC$4!s6$>!#C8$i2?5heq_a!s5$?!#CG-!#C7$!s+AfF!#BZ'!#5X$3!s,$!#CF$4!#CF/s!#BP&sO!#CF1t!#CF,t!sk$!s-%!#CF$4Q!#C>-u!sl'u!sl3v!sl-v!sl&v!tZ'Q4]!t[0w!sm'w!sm3x!sm-x!sm&x!t['Q4]!t\0y!sm'y!sm3z!sm-z!sm&z!t\,^!t\0{!sm'{!sm3|!sm-|!sm&|!t\,^!t\0}!sm'}!sm1!#8f$!#FR/~eQ!s&$eeO4i2@2W!zY%@i2A1!xy%A!#Fi,!#Fd%4@Q4BO6Q4RQ4AQ!#cc%!#F^%CO1!s;$!#cp$O6Q4CQ4DO6Q4J!s>$9!sS/>!sS&<!sS'!#G/9!#8t$!#G/550!#C%%50O!#G/051!sk9!#G/55!#mZ&5!#mZ:51O!#G/9B1n!s7$Bf0O1i2C1bi2D1rn10212C12D01021112=1112Bf2O1!sa$C!s+$D!s+$!ss&Q!#ti$!w--!#~B$!s7/Rf8!s71Gf7!s718f6!s71dQ1@f5!#<c/!#nP$5O!#uJ&!#8n;!sI$!#8nG5!#8n,!s\$!#8n75O!#8n=!sC,!#8nX53!#8n$53!#;q154!#?1+54!#?1+55O2S56O1S57Q4Af5Q55!zD%vQ4Af6Q1s!s5%8Q!sL%8g02MSS59!sQ-uQ59!sQ-!z~$6Q1z!z<31>Q58!$NP056!#H3+57O1S5:!#vO/5:!#vO&56!uI3!$Fg&5!$Fg:1z!zq,!te'g02O8S5<f6O1Q5<!w{$!{I+!s<$!sZ,i2E2E!zd%Ei2F2W0!s2$Fi2G2Hp!{Z$Gi2H2I!#Vu$Hi2I1D!s1$Ii2J2s!#IB$Ji2K2s!sI%Ko").
Qed.

Lemma put_byte_level s c : ds_level (put_byte s c) = ds_level s. Proof. reflexivity. Qed.
Lemma put_byte_strategy s c : ds_strategy (put_byte s c) = ds_strategy s. Proof. reflexivity. Qed.

Lemma set_strm_level s v : ds_level (set_strm s v) = ds_level s. Proof. reflexivity. Qed.
Lemma set_strm_strategy s v : ds_strategy (set_strm s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma set_strm_pending s v : ds_pending (set_strm s v) = ds_pending s. Proof. reflexivity. Qed.
Lemma set_status_pending s v : ds_pending (set_status s v) = ds_pending s. Proof. reflexivity. Qed.

Lemma cset_adler_avail_in c v : cs_avail_in (cset_adler c v) = cs_avail_in c. Proof. reflexivity. Qed.
Lemma cset_adler_avail_out c v : cs_avail_out (cset_adler c v) = cs_avail_out c. Proof. reflexivity. Qed.

Lemma gzhdr_WRUN s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
  WRUN s1 (gzhdr_st s1) (gzhdr_st s2) /\ ds_pending (gzhdr_st s1) <= 10.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#$%kp%1p%2p%3p'2g000nS10Q10g00MFf1f0O2g003_f2O1g007<S11g0000S12g00@7S13f3!sB$8kS14O3g01eaf4f3f2!sf$5g01g<S15f4f4f3!sG$hQf5!s3%Q11!t<$1ilS16f5O1Q16f4O1O3g00J>S17Q!t8$7VS18g02PKS19Q!s%4g01;@S1:f6g02;hS1;g00S=S1<f6O1g02Q`S1=O2S1>O2S1?g00C6S1@g00kKS1AQ!s%'g00D9S1BO1!s$'S1CO2S1DQ1@!sI+CTS1E!s4$E!s%'!sX$S1FO1S1G!sd/HO2S1I!sd$GO1S1JO2S1KQ14O2S1L!s-&M!s-&N!s-&OO1S1P!uq%??S1QQ15f7g01kAS1RQ!uy7!s%-:f7Q1;Q1<f7O1Q1=O2O2S1SQ1CO2Q1HO2Q1JO2!t9$!s'7S1Tg000NS1U!tP$1m6S1Vf0!ux'F!uO%WO2S1X!s;$!uv,YQ!s[&22LS1Zg022iS1[g023FS1\g024[S1]Q1TO1O2S1^g0263S1_f0Q1YO2S1`O2!sz$!vh$aQ14n010!s#$20000!s401O2g02S4S1b!s0$>US1cO2S1dQ!vD0O!uN&e!tl%Q1VQ18Q1eO1S1fQ1WO2Q!u0'Q1ZQ1[Q1\Q1]!sH&gO2S1hQ1_Q1f!ts$O2Q!thFQ1bO2Q!t^%i!{6$9IS1jQ13Q1dO1!vW'A!v],!va%kO2O2i201zpB0120S1lQ!{m$!u&$NO1S1mQ!s:0MO1S1n!s:1LO1S1o!s:1KO1S1p!s:1IO1S1q!s:1DO1S1r!s:1?O1S1s!s:1!z;:5!z;&5!z;&S1tO2S1u!z>$S1v!zA$S1w!zD$S1x!wc&y!s-&z!s-&{!s-&|O1S1}!tB$!{m%!xJ-T!x?1SO1S1~!x?$S20!xB1^!x/$~!y|%21!x2T22!tF-!y_+X!t31hQ!z~%!t$OO3Q!y+%22O1Q!xm%!xh&23!w4-{O1S24Q!s:0zO1S25!s:1yO1S26!s:1xO1S27!s:1wO1S28!s:1vO1S29!s:1uO1S2:!s:-]Q1OO1S2;!wZA!wG3[Q1\f0O2S2<Q!wFH0!wF1=!wF7VQ1s!x^&>!wQ4_!sC$!x^$?!w\]=!w\4@!v$-NO1S2AQ!s:0MO1S2B!s:1LO1S2C!s:1KO1S2D!s:1IO1S2E!s:1DO1S2F!s:1?O1S2G!s:1|O1S2H!w\U!sc$SO1O2S2I!wbXJ!wb6!wW22<Q!wLH0!wL9J!wL4K!up-!|&$LQ!s:0!|&$M!s:1!|&$N!s:1!|&$O!s:1!|&$P!s:1!|&$Q!s:1!|&$R!s:-8f6O1!wHA!#3:12I!#3:H!w82S!w8E!xJ%2GO2S2T!wC`S!wC2!ud,5!udDVQ18!#?n$!}\$U!us4_!sG+!}`$V!v&UW!#7@D2T!w+V!uw,W!uw:]!x]E!uh3<Q!uYWX!#5S9!z-&!vy$Y!uh4_!sG+!vy$Z!uw]X!uw<5!uwR!#3x&f7O1O2!v'JS2[!v-1\!{e7Y!w04!uh^\!uh2g02?lS2]g0178S2^Q!#Jz$!#@w%g02@HS2_Q!s?&f5f!#M^$12cS2`!s=&0O1O2i211s!sz$1O6O4Q11!sD&!vh$!s{$O3Q17!s<&7O!sF%!v~$8Q!#ItF8!#B_%8O!#It&!#IqJ!yp08!yp&!x,98!#8~$a!y|&8!y|&!w7SS2b!uJH7Q1;f0!uES!yM1!xK,b!xK+i221c!wT$2Q2]!u[$!#4<%!|H%2_!s:'f6f1Q10Q2`!s8&!x<$!x711!#8Q+!sl$O!#B#+!v@%!|7'9!ukH9!x7&9!x7&S2!vP$d!#Gp$2e!#Gp$2f!#Gp$2g!#GX$2h!s-&i!s-&j!s-&k!s-&l!xU09!xU@9!}\$!xR%9!xRNS2mO2S2n!wD$S2o!x[&p!{#J!u_%q!u_&r!u_&s!u_&t!u?&u!s-&v!s-&w!s-&!#Jq%2y!#8[9a!#8[_pO1S2z!yV$S2{!#5h'!yT&!|$$!#56%!yT']f8f7f2!yT-]!yT;!s^%!|n&!#HA+!wB%!yT':!vdH:!yT&:!yT+|O!~hY:!y9&S2}!y<9:!y<-:!y<&S2~!w&SS30!{~J!uAV!u222<Q!toU!xs+30O!#8m21O\!~8%!{K/2yQ!{o$31!{o%3!sn+2{g02DMf9Q2oQ!s=$g02THS33f9Q2nQ!sX$Q!s4%l!sn%!s4&kQ!{G$!s4&jQ!{]$!s4&iQ!{s$!s4&hQ!|1$!s4&gQ!|G$!s4&fQ!|]$!s4&eQ!|s$!s4&dQ!}1$g02Emf9f9!}G$Q2cf4Q!#:j$2cO2!zZ%g00QeS34!#4U%O1S35!w$$1Q12f0Q!s@%:O1O1O3!|8'!{j$35O2Q34Q2cO1g02Uf!#5@-O6!t,'15ES36!t,-7!t,06!t,<7O2Q36!t,'WJ!t,1O9O5!s$7!}$'3Q2oO1S38!s4$jf0!x\$!#KB%39!us+?ZS3:!sU$nO1S3;Q1@!#Zl$2Q!sL'Q!sG&lO1S3<!sG-!t$$Q3:!#_A%!s;$S3=!t8-!sg1kO1S3>!sg6Q3=!sh/?!sh<jO1S3@!sh8?!sh/A!sh<iO1S3B!sh8A!sh/C!sh<hO1S3D!sh8C!sh/E!sh<gO1S3F!sh8E!sh/G!sh<fO1S3H!sh8G!sh/I!sh<eO1S3J!sh8I!sh/K!sh<dO1S3L!sh8K!sh/M!sh513!#8^'!sW%M!sm/!sT-2g00bhg00\lS3NO1g00cHQ!s0&ddQ12f1O2g00eBQ1!#lR$e`g00fDS3O!s8'foS3Pg00gNS3QQ3Qg00gnS3Rg00i2S3SQ!sQ&Q3PQ!sG$Q!sB%VS3T!tQ%jA!tz$BO2S3Ug00o@g00n9S3V!s>$4O2O4g00l0S3WO7g00m4Q3QO1Q!t'9Q!s~'mVS3X!vq$!s+YUQ!tP&!w4,YO3Q!s'Og00jd!sm'kO2O4Q3WO7O8g011O!u4,RO2g0121f0f2Q2`Q1Ug013=S3ZO!#4|$!s6$]f0f2O2Q3ZO3dg014I!v?%f1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!x{$6!so$!#64%14!#:g$3:!s%>f1!yk/!s0}!zm$1000pB1126f0Q13f:O1f6O2i277__arith!uJ$7Q3Lg02Xof9Q2cO2O6Q3Jg02ZPS3[Q!#G?%O6Q3HQ3[Q!#GG%O6Q3F!s6$!#GO$O6Q3D!s6$!#GW$O6Q3B!s6$h!s6+@!s6$i!s6+>!s6$j!s6+<!s6$k!s6+;!s6$lQ2m!s6%8!s6$!#F|$O6Q2zg02\1Q!#G-%!#Cw$]f8O1f0O6i281H!uV$8!#JV%f0O6!s7'<f6!s702Rg02]TS3\f5Q1t!t-%GQ3\f6Q1>!s5%:g02_6S3]!sI,1sQ3]!sI-Qg02`US3^Q!#k`%O6Q2PQ3^Q!#kh%O6Q2O!s6$w!vU'2N!s6$x!um'2M!s6$y!s6+L!s6$z!s6+H!s6${!s6'1]Q19Q1|!s6$S3_O1S3`!sI$|!sY+F!s6$?!ta+E!s6$D!ta+D!s6$I!ta+C!s6$K!sf+B!s6$L!s6+A!s6$M!s6+;!s6$N!ta+g!s6$O!sF+9g02b7S3a!v6/8Q3a!v6/7!s6$!v6,6!s6$!v6,5!s6$!v6,4!s6$!v6+1}!s6$!v6,8Q!v'%b!s>$!v'+1r!s6$!v'+1q!s6$!v'+1p!s6$!v'+1o!s6$!v'+1n!s6$!v'+1m!s6$!v'+1P!s6$!v',f!s6$!v'+!#K4$6Q1i!#FP+3_!#J9+3b!#PH:3`O2Q1_!sH$!#v0U!#H6'1i!#H6'e!t]'g02cVS3cf6O1Q3cf5!#M@$!#Hf$!s<$!sZ,i292EC!|H$9i2:2W0!s2$:i2;2HppB012;i2<2I!#5|$<i2=1D!s1$=i2>2s!#<8$>i2?2s!sI%?o").
Qed.

Lemma trailer_WRUN s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
  WRUN s1 (trailer_st s1) (trailer_st s2) /\ ds_pending (trailer_st s1) <= 8.
Proof.
  intros D I1 Hp. pose proof (WRUN_start s1 s2 D I1 Hp) as W0. pose proof (DREL_clean _ _ D) as EC.
  unfold trailer_st. cbv zeta. eqc_fields EC.
  destruct (ds_wrap s1 =? 2).
  - split; [|rewrite !put_byte_pending; lia]. repeat apply WRUN_put_byte. exact W0.
  - split; [|rewrite !putShortMSB_pending; lia]. apply WRUN_putShortMSB, WRUN_putShortMSB. exact W0.
Qed.

Lemma INV_zhdr s : INV s -> INV (zhdr_st s).
Proof.
  intros I. unfold zhdr_st. cbv zeta. rewrite !putShortMSB_strstart, !putShortMSB_strm. apply INV_set_status.
  destruct (negb _); rewrite ?putShortMSB_strm;
    (apply INV_set_strm; [rewrite cset_adler_avail_in; exact (iv_ain s I) | rewrite cset_adler_avail_out; exact (iv_aout s I) |]);
    repeat apply INV_putShortMSB; exact I.
Qed.
Lemma INV_gzhdr s : INV s -> INV (gzhdr_st s).
Proof.
  intros I. unfold gzhdr_st. cbv zeta. apply INV_set_status. repeat apply INV_put_byte.
  apply INV_set_strm; [rewrite cset_adler_avail_in; exact (iv_ain s I)|rewrite cset_adler_avail_out; exact (iv_aout s I)|exact I].
Qed.
Lemma INV_trailer s : INV s -> INV (trailer_st s).
Proof. intros I. unfold trailer_st. cbv zeta. destruct (_ =? 2); [repeat apply INV_put_byte | repeat apply INV_putShortMSB]; exact I. Qed.

Local Notation Hst := stored_bf_spec.
Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
Local Notation Hsl := (slow_bf_spec FB_CALL_ok).

Ltac eqc_goal EC :=
  lazymatch type of EC with clean ?s1 = clean ?s2 =>
  repeat match goal with
  | |- context [?f s2] =>
        lazymatch f with
        | ds_status => idtac | ds_pending_buf_size => idtac | ds_pending_out => idtac | ds_pending => idtac
        | ds_wrap => idtac | ds_gzhead => idtac | ds_method => idtac | ds_last_flush => idtac
        | ds_w_size => idtac | ds_w_bits => idtac | ds_w_mask => idtac | ds_window_size => idtac
        | ds_ins_h => idtac | ds_hash_size => idtac | ds_hash_bits => idtac | ds_hash_mask => idtac | ds_hash_shift => idtac
        | ds_block_start => idtac | ds_match_length => idtac | ds_match_available => idtac | ds_strstart => idtac
        | ds_lookahead => idtac | ds_prev_length => idtac | ds_max_chain_length => idtac | ds_max_lazy_match => idtac
        | ds_level => idtac | ds_strategy => idtac | ds_good_match => idtac | ds_nice_match => idtac
        | ds_lit_bufsize => idtac | ds_sym_next => idtac | ds_sym_end => idtac | ds_opt_len => idtac | ds_static_len => idtac
        | ds_matches => idtac | ds_insert => idtac | ds_bi_buf => idtac | ds_bi_valid => idtac | ds_high_water => idtac
        | ds_self_blk => idtac | ds_window_blk => idtac | ds_prev_blk => idtac | ds_head_blk => idtac | ds_pending_buf_blk => idtac
        | ds_strm => idtac
        end;
        let H := fresh in
        assert (H : f s2 = f s1) by (symmetry; apply (clean_eq_fieldT f s1 s2 EC); intros; reflexivity);
        rewrite H; clear H
  end end.

Lemma dmode_clean s1 s2 : clean s1 = clean s2 -> dmode s2 = dmode s1.
Proof. intros EC. unfold dmode. eqc_fields EC. reflexivity. Qed.

Section Core.
  Variable c0 : cstrm.
Variable s01 : deflate_state.
Variable s02 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs01 : ds_strm s01 = c0.
  Hypothesis Hs02 : ds_strm s02 = c0.
  Hypothesis D01 : dwf s01.
  Hypothesis D02 : dwf s02.

  Local Notation ST1 := (ST c0 s01).
  Local Notation ST2 := (ST c0 s02).

  (* gzio: INV allows every strategy, so dmode 1 (deflate_huff, Z.DeflateTaintHuff) and dmode 2 (deflate_rle,
     Z.DeflateTaintRle) are cases here too *)
  Lemma rcf_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_status s1 <> FINISH_STATE -> 0 <= flush <= 5 ->
    snd (run_compress_func s1 flush) = snd (run_compress_func s2 flush)
    /\ DREL (fst (run_compress_func s1 flush)) (fst (run_compress_func s2 flush))
    /\ INV (fst (run_compress_func s1 flush)) /\ INV (fst (run_compress_func s2 flush)).
  Proof.
    intros [H1 K1] [H2 K2] D I1 I2 Hp Hst0 Hfl. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hst2 : ds_status s2 <> FINISH_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact Hst0).
    assert (PRE1 : BFPRE c0 s1 flush) by (split; [exact HC0|]; split; [exact H1|]; split; [exact Hp|]; split; [exact Hst0|exact Hfl]).
    assert (PRE2 : BFPRE c0 s2 flush) by (split; [exact HC0|]; split; [exact H2|]; split; [exact Hp2|]; split; [exact Hst2|exact Hfl]).
    pose proof (dmode_clean _ _ EC) as Em.
    rewrite !run_compress_func_dmode, Em.
    pose proof (dmode_range s1) as Hm.
    destruct (Z.eq_dec (dmode s1) 0) as [E0|E0].
    { rewrite E0. pose proof (SI_intro c0 s1 flush PRE1 E0) as G1. pose proof (SI_intro c0 s2 flush PRE2 ltac:(rewrite Em; exact E0)) as G2.
      pose proof (deflate_stored_rel c0 s1 s2 flush HC0 G1 G2 (DREL_FREL0 _ _ D (dmode0_level _ E0)) I1 I2) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL0_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    destruct (Z.eq_dec (dmode s1) 1) as [E1|E1].
    { rewrite E1.
      assert (G1 : HTI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E1|]; split; [exact Hst0|apply OUTLE_refl]).
      assert (G2 : HTI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E1|]; split; [exact Hst2|apply OUTLE_refl]).
      pose proof (deflate_huff_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode1_level _ E1)) I1 I2 Hfl) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    destruct (Z.eq_dec (dmode s1) 2) as [E2|E2].
    { rewrite E2.
      assert (G1 : RTI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E2|]; split; [exact Hst0|apply OUTLE_refl]).
      assert (G2 : RTI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E2|]; split; [exact Hst2|apply OUTLE_refl]).
      pose proof (deflate_rle_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode2_level _ E2)) I1 I2 Hfl) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    destruct (Z.eq_dec (dmode s1) 3) as [E3|E3].
    { rewrite E3.
      assert (G1 : FTI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E3|]; split; [exact Hst0|apply OUTLE_refl]).
      assert (G2 : FTI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E3|]; split; [exact Hst2|apply OUTLE_refl]).
      pose proof (deflate_fast_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode3_level _ E3)) I1 I2 Hfl) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    assert (E4 : dmode s1 = 4) by lia. rewrite E4.
    assert (G1 : STI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E4|]; split; [exact Hst0|apply OUTLE_refl]).
    assert (G2 : STI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E4|]; split; [exact Hst2|apply OUTLE_refl]).
    pose proof (deflate_slow_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode4_level _ E4)) I1 I2 Hfl) as (E & R & J1 & J2).
    split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2].
  Qed.

  Lemma bdone_st_0 s : bdone_st s 0 = tr_stored_block s None 0 0.
  Proof. reflexivity. Qed.

  Lemma tsb0_pending_range s : 0 <= ds_pending s -> ds_pending s <= ds_pending (tr_stored_block s None 0 0) <= ds_pending s + 8.
  Proof.
    intros Hp. rewrite tr_stored_block_pending. pose proof (bi_windup_pending_mono (send_bits s (Z.shiftl STORED_BLOCK 1 + 0) 3)) as A.
    pose proof (send_bits_pending_mono s (Z.shiftl STORED_BLOCK 1 + 0) 3) as B0. lia.
  Qed.

  Lemma WRUN_tsb0 s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
    WRUN s1 (tr_stored_block s1 None 0 0) (tr_stored_block s2 None 0 0).
  Proof.
    intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) I1 Hp. pose proof (iv_po s1 I1 Hp) as Hpo.
    pose proof (tr_stored_block_rel0 W C bnd ms pm B s1 s2 None 0 0 R ltac:(lia) ltac:(intros _; reflexivity) ltac:(intros off HH0; discriminate HH0)) as R1.
    rewrite Hp in R1.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s1 None 0 0) as L.
    pose proof (k_tr_stored_block ds_sym_next true false keeps_sym_next eq_refl s1 None 0 0) as Esn.
    pose proof (k_tr_stored_block ds_strm true true keeps_strm eq_refl s1 None 0 0) as Est.
    pose proof (tsb0_pending_range s1 (iv_pend s1 I1)) as PR.
    pose proof (lzv_fields _ _ L) as F. destruct F as (_ & _ & Epo & _).
    exists W, C, B, bnd, ms, pm. split; [exact R1|].
    split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
    split; [exact (lzm_of_lzv _ _ L)|]. split; [exact Esn|]. split; [rewrite Epo; exact Hpo|]. split; [lia|]. rewrite Est. split; reflexivity.
  Qed.

  Lemma bdone0_rel s1 s2 :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    let t1 := flush_pending (tr_stored_block s1 None 0 0) in let t2 := flush_pending (tr_stored_block s2 None 0 0) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] [H2 K2] D I1 I2 Hp Hma. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hma2 : ds_match_available s2 = 0) by (rewrite <- (clean_eq_fieldT ds_match_available _ _ EC ltac:(reflexivity)); exact Hma).
    pose proof (bdone_facts c0 s1 0 H1 Hp Hma) as X1. pose proof (bdone_facts c0 s2 0 H2 Hp2 Hma2) as X2.
    cbv zeta in X1, X2. rewrite !bdone_st_0 in X1, X2.
    destruct X1 as (G1 & _ & _ & P1 & _). destruct X2 as (G2 & _).
    pose proof (WRUN_tsb0 s1 s2 D I1 Hp) as WR.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s1 None 0 0) as L1.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s2 None 0 0) as L2.
    assert (J1 : INV (tr_stored_block s1 None 0 0)) by (apply (INV_of_DC c0); [exact G1|apply (CFG_lzv s1); [exact L1|exact (CFG_of_INV _ I1)]]).
    assert (J2 : INV (tr_stored_block s2 None 0 0)) by (apply (INV_of_DC c0); [exact G2|apply (CFG_lzv s2); [exact L2|exact (CFG_of_INV _ I2)]]).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR J1 J2 BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.

  Lemma blocks_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> (flush = 0 \/ flush = 4) ->
    (ds_status s1 = FINISH_STATE -> cs_avail_in (ds_strm s1) = 0) ->
    snd (deflate_blocks s1 flush) = snd (deflate_blocks s2 flush)
    /\ DQ (fst (deflate_blocks s1 flush)) (fst (deflate_blocks s2 flush))
    /\ INV (fst (deflate_blocks s1 flush)) /\ INV (fst (deflate_blocks s2 flush)).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl Hfin. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2]. pose proof H1 as [[DW1 X1] V1].
    pose proof (DREL_clean _ _ D) as EC.
    unfold deflate_blocks. eqc_fields EC.
    match goal with |- context [if ?c then _ else (s1, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact (DREL_DQ _ _ D)|]. split; [exact I1|exact I2]. }
    assert (Hst0 : ds_status s1 <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X1 Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hst2 : ds_status s2 <> FINISH_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact Hst0).
    pose proof (rcf_rel s1 s2 flush HS1 HS2 D I1 I2 Hp Hst0 ltac:(lia)) as (Eb & Dr & J1 & J2).
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s01 HC0 s1 flush HS1 Hp Hst0 ltac:(lia)) as [_ P1].
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s02 HC0 s2 flush HS2 Hp2 Hst2 ltac:(lia)) as [_ P2].
    destruct (run_compress_func s1 flush) as [t1 b1]. destruct (run_compress_func s2 flush) as [t2 b2]. cbn [fst snd] in Eb, Dr, J1, J2, P1, P2. subst b2.
    unfold BFPOST in P1, P2. cbn [fst snd] in P1, P2. destruct P1 as (Ht1 & Kt1 & _ & Pbd1 & Pfin1 & Pfd1). destruct P2 as (Ht2 & Kt2 & _ & Pbd2 & Pfin2 & Pfd2).
    cbv zeta.
    set (u1 := if block_state_eqb b1 finish_started || block_state_eqb b1 finish_done then set_status t1 FINISH_STATE else t1).
    set (u2 := if block_state_eqb b1 finish_started || block_state_eqb b1 finish_done then set_status t2 FINISH_STATE else t2).
    assert (HU : DREL u1 u2 /\ INV u1 /\ INV u2 /\ (block_state_eqb b1 finish_started || block_state_eqb b1 finish_done = false -> u1 = t1 /\ u2 = t2)).
    { subst u1 u2. destruct (block_state_eqb b1 finish_started || block_state_eqb b1 finish_done).
      - split; [apply DREL_set_status; exact Dr|]. split; [apply INV_set_status; exact J1|]. split; [apply INV_set_status; exact J2|]. intros X; discriminate X.
      - split; [exact Dr|]. split; [exact J1|]. split; [exact J2|]. intros _; split; reflexivity. }
    clearbody u1 u2. destruct HU as (Du & Ku1 & Ku2 & Eu). pose proof (DREL_clean _ _ Du) as ECu.
    rewrite <- (clean_eq_fieldT ds_strm _ _ ECu ltac:(reflexivity)).
    destruct (block_state_eqb b1 need_more || block_state_eqb b1 finish_started) eqn:Enm.
    { cbn [fst snd]. split; [reflexivity|]. destruct (cs_avail_out (ds_strm u1) =? 0).
      - split; [apply DREL_DQ, DREL_set_last_flush; exact Du|]. split; apply INV_set_last_flush; assumption.
      - split; [apply DREL_DQ; exact Du|]. split; assumption. }
    destruct (block_state_eqb b1 block_done) eqn:Ebd.
    - assert (E1 : b1 = block_done) by (destruct b1; cbn in Ebd; try discriminate Ebd; reflexivity). subst b1.
      destruct (Pbd1 eq_refl) as (Hpt1 & Hnf & Hma1). cbn in Eu. destruct (Eu eq_refl) as [-> ->].
      assert (F0 : flush = 0) by (unfold Z_FINISH in Hnf; lia). subst flush.
      change (0 =? Z_PARTIAL_FLUSH) with false. change (negb (0 =? Z_BLOCK)) with true. change (0 =? Z_FULL_FLUSH) with false. cbv iota.
      assert (St1 : ST1 t1) by (split; [exact Ht1|rewrite Kt1; exact K1]). assert (St2 : ST2 t2) by (split; [exact Ht2|rewrite Kt2; exact K2]).
      pose proof (bdone0_rel t1 t2 St1 St2 Du Ku1 Ku2 Hpt1 Hma1) as (Df & Kf1 & Kf2). cbv zeta in Df, Kf1, Kf2.
      set (f1 := flush_pending (tr_stored_block t1 None 0 0)) in *. set (f2 := flush_pending (tr_stored_block t2 None 0 0)) in *. clearbody f1 f2.
      rewrite <- (clean_eq_fieldT ds_strm _ _ (DREL_clean _ _ Df) ltac:(reflexivity)).
      destruct (cs_avail_out (ds_strm f1) =? 0); cbn [fst snd].
      + split; [reflexivity|]. split; [apply DREL_DQ, DREL_set_last_flush; exact Df|]. split; apply INV_set_last_flush; assumption.
      + split; [reflexivity|]. split; [apply DREL_DQ; exact Df|]. split; assumption.
    - cbn [fst snd]. split; [reflexivity|]. split; [apply DREL_DQ; exact Du|]. split; assumption.
  Qed.

  Lemma zhdr_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_status s1 = INIT_STATE ->
    let t1 := flush_pending (zhdr_st s1) in let t2 := flush_pending (zhdr_st s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp Hst. pose proof (zhdr_WRUN s1 s2 D I1 Hp) as [WR PL].
    pose proof (zhdr_facts c0 s1 H1 Hp Hst) as X1. cbv zeta in X1. destruct X1 as ((G1 & _ & _) & _).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR (INV_zhdr _ I1) (INV_zhdr _ I2) BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.
  Lemma gzhdr_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_status s1 = GZIP_STATE ->
    let t1 := flush_pending (gzhdr_st s1) in let t2 := flush_pending (gzhdr_st s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp Hst. pose proof (gzhdr_WRUN s1 s2 D I1 Hp) as [WR PL].
    pose proof (gzhdr_facts c0 s1 H1 Hp Hst) as X1. cbv zeta in X1. destruct X1 as ((G1 & _ & _) & _).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR (INV_gzhdr _ I1) (INV_gzhdr _ I2) BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.
  Lemma trailer_rel0 s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 ->
    let t1 := flush_pending (trailer_st s1) in let t2 := flush_pending (trailer_st s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp. pose proof (trailer_WRUN s1 s2 D I1 Hp) as [WR PL].
    pose proof (trailer_facts c0 s1 H1 Hp) as X1. cbv zeta in X1. destruct X1 as ((G1 & _ & _) & _).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR (INV_trailer _ I1) (INV_trailer _ I2) BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.

  Definition RQ {A} (r1 r2 : deflate_state * A) : Prop := snd r1 = snd r2 /\ DQ (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2).
  Lemma RQ_I {A} a1 a2 (x : A) : DQ a1 a2 -> INV a1 -> INV a2 -> RQ (a1, x) (a2, x).
  Proof. intros D I1 I2. split; [reflexivity|]. split; [exact D|]. split; [exact I1|exact I2]. Qed.
  Lemma RQ_err a1 a2 e : DQ a1 a2 -> INV a1 -> INV a2 -> RQ (err_return a1 e) (err_return a2 e).
  Proof.
    intros D I1 I2. destruct (DQ_err_return a1 a2 e D) as [E D']. split; [exact E|]. split; [exact D'|]. split; apply INV_err_return; assumption.
  Qed.

  Lemma trailer_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 ->
    RQ (deflate_trailer s1) (deflate_trailer s2).
  Proof.
    intros HS1 D I1 I2 Hp. rewrite !deflate_trailer_eq. cbv zeta.
    pose proof (trailer_rel0 s1 s2 HS1 D I1 I2 Hp) as (Df & J1 & J2). cbv zeta in Df, J1, J2.
    set (f1 := flush_pending (trailer_st s1)) in *. set (f2 := flush_pending (trailer_st s2)) in *. clearbody f1 f2.
    pose proof (DREL_clean _ _ Df) as EC. eqc_fields EC.
    destruct (0 <? ds_wrap f1).
    - pose proof (DREL_set_wrap _ _ (- ds_wrap f1) Df) as Dw. pose proof (DREL_clean _ _ Dw) as ECw.
      split; [cbn [snd]; dsr; eqc_fields EC; reflexivity|]. cbn [fst]. split; [apply DREL_DQ; exact Dw|]. split; apply INV_set_wrap; assumption.
    - split; [cbn [snd]; eqc_fields EC; reflexivity|]. cbn [fst]. split; [apply DREL_DQ; exact Df|]. split; assumption.
  Qed.

  Definition core_fin (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end.

  Lemma fin_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> (flush = 0 \/ flush = 4) ->
    (ds_status s1 = FINISH_STATE -> cs_avail_in (ds_strm s1) = 0) ->
    RQ (core_fin s1 flush) (core_fin s2 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl Hfin. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hfin2 : ds_status s2 = FINISH_STATE -> cs_avail_in (ds_strm s2) = 0).
    { rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)), <- (clean_eq_fieldT ds_strm _ _ EC ltac:(reflexivity)). exact Hfin. }
    pose proof (blocks_rel s1 s2 flush HS1 HS2 D I1 I2 Hp Hfl Hfin) as (Eb & Db & Jb1 & Jb2).
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s01 HC0 Hs01 D01 s1 flush HS1 Hp ltac:(lia) Hfin) as (_ & HSr1 & Hr1).
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s02 HC0 Hs02 D02 s2 flush HS2 Hp2 ltac:(lia) Hfin2) as (_ & HSr2 & Hr2).
    unfold core_fin.
    destruct (deflate_blocks s1 flush) as [b1 r1]. destruct (deflate_blocks s2 flush) as [b2 r2]. cbn [fst snd] in Eb, Db, Jb1, Jb2, HSr1, Hr1, HSr2, Hr2. subst r2.
    destruct r1 as [rc|]; [apply RQ_I; assumption|].
    destruct (Hr1 eq_refl) as [Hpb1 _].
    pose proof (DQ_clean _ _ Db) as ECb. eqc_fields ECb.
    destruct (negb (flush =? Z_FINISH)); [apply RQ_I; assumption|].
    destruct (ds_wrap b1 <=? 0); [apply RQ_I; assumption|].
    pose proof HSr1 as [[[_ Xb1] _] _].
    apply trailer_rel; [exact HSr1|apply DQ_DREL; [exact Db|exact Hpb1|exact (dx_pout0 _ Xb1 Hpb1)]|exact Jb1|exact Jb2|exact Hpb1].
  Qed.

  Definition core_tail (s : deflate_state) (flush : Z) : deflate_state * Z :=
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    core_fin s flush
    end end.

  Lemma core_tail_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> (flush = 0 \/ flush = 4) ->
    RQ (core_tail s1 flush) (core_tail s2 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2]. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    unfold core_tail. eqc_fields EC.
    destruct ((ds_status s1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Efa; [apply RQ_err; [apply DREL_DQ; exact D|exact I1|exact I2]|].
    assert (Hnf : ~ (ds_status s1 = FINISH_STATE /\ cs_avail_in (ds_strm s1) <> 0)).
    { intros [A1 A2]. rewrite A1 in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0); [exact (A2 ltac:(assumption))|discriminate Efa]. }
    cbv zeta.
    set (v1 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s1 BUSY_STATE else s1).
    set (v2 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s2 BUSY_STATE else s2).
    assert (HV : ST1 v1 /\ ST2 v2 /\ DREL v1 v2 /\ INV v1 /\ INV v2 /\ ds_pending v1 = 0
                 /\ cs_avail_in (ds_strm v1) = cs_avail_in (ds_strm s1) /\ (ds_status v1 = FINISH_STATE -> ds_status s1 = FINISH_STATE)).
    { subst v1 v2. destruct ((ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0)) eqn:E.
      - apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
        assert (E1' : ds_status s2 = INIT_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact E1).
        assert (E2' : ds_wrap s2 = 0) by (rewrite <- (clean_eq_fieldT ds_wrap _ _ EC ltac:(reflexivity)); exact E2).
        destruct (DC_set_status c0 s1 BUSY_STATE H1 ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G1 & KG1 & _).
        destruct (DC_set_status c0 s2 BUSY_STATE H2 ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G2 & KG2 & _).
        split; [split; [exact G1|rewrite KG1; exact K1]|]. split; [split; [exact G2|rewrite KG2; exact K2]|].
        split; [apply DREL_set_status; exact D|]. split; [apply INV_set_status; exact I1|]. split; [apply INV_set_status; exact I2|].
        dsr. split; [exact Hp|]. split; [reflexivity|]. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      - split; [exact HS1|]. split; [exact HS2|]. split; [exact D|]. split; [exact I1|]. split; [exact I2|]. split; [exact Hp|]. split; [reflexivity|]. intros X; exact X. }
    clearbody v1 v2. destruct HV as (HSv1 & HSv2 & Dv & Iv1 & Iv2 & Hpv & Aiv & Finv).
    pose proof (DREL_clean _ _ Dv) as ECv. eqc_fields ECv.
    assert (Hpv2 : ds_pending v2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ ECv ltac:(reflexivity)); exact Hpv).

    destruct (Z.eqb_spec (ds_status v1) INIT_STATE) as [Ei|Ei].
    - assert (Ei2 : ds_status v2 = INIT_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ ECv ltac:(reflexivity)); exact Ei).
      rewrite !deflate_zlib_header_eq. cbv zeta.
      pose proof (zhdr_rel v1 v2 HSv1 Dv Iv1 Iv2 Hpv Ei) as (Dz & Kz1 & Kz2). cbv zeta in Dz, Kz1, Kz2.
      destruct (hdr_zlib c0 s01 HC0 Hs01 D01 v1 HSv1 Hpv Ei) as (_ & HSz1 & Stz1 & Horz1 & Aiz1 & _).
      destruct (hdr_zlib c0 s02 HC0 Hs02 D02 v2 HSv2 Hpv2 Ei2) as (_ & HSz2 & _).
      set (z1 := flush_pending (zhdr_st v1)) in *. set (z2 := flush_pending (zhdr_st v2)) in *. clearbody z1 z2.
      pose proof (DREL_clean _ _ Dz) as ECz. eqc_fields ECz.
      destruct (Z.eqb_spec (ds_pending z1) 0) as [Pz|Pz]; cbn [negb]; eqc_fields ECz.
      + rewrite Stz1. change (BUSY_STATE =? GZIP_STATE) with false. cbn [negb].
        apply fin_rel; [exact HSz1|exact HSz2|exact Dz|exact Kz1|exact Kz2|exact Pz|exact Hfl|].
        rewrite Stz1. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      + apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Dz|apply INV_set_last_flush; exact Kz1|apply INV_set_last_flush; exact Kz2].
    - cbn [negb]. eqc_fields ECv.

      destruct (Z.eqb_spec (ds_status v1) GZIP_STATE) as [Eg|Eg].
      + assert (Eg2 : ds_status v2 = GZIP_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ ECv ltac:(reflexivity)); exact Eg).
        rewrite !deflate_gzip_header_eq. cbv zeta.
        pose proof (gzhdr_rel v1 v2 HSv1 Dv Iv1 Iv2 Hpv Eg) as (Dz & Kz1 & Kz2). cbv zeta in Dz, Kz1, Kz2.
        destruct (hdr_gzip c0 s01 HC0 Hs01 D01 v1 HSv1 Hpv Eg) as (_ & HSz1 & Stz1 & Horz1 & Aiz1 & _).
        destruct (hdr_gzip c0 s02 HC0 Hs02 D02 v2 HSv2 Hpv2 Eg2) as (_ & HSz2 & _).
        set (z1 := flush_pending (gzhdr_st v1)) in *. set (z2 := flush_pending (gzhdr_st v2)) in *. clearbody z1 z2.
        pose proof (DREL_clean _ _ Dz) as ECz. eqc_fields ECz.
        destruct (Z.eqb_spec (ds_pending z1) 0) as [Pz|Pz]; cbn [negb]; eqc_fields ECz.
        * apply fin_rel; [exact HSz1|exact HSz2|exact Dz|exact Kz1|exact Kz2|exact Pz|exact Hfl|].
          rewrite Stz1. unfold BUSY_STATE, FINISH_STATE. intros; lia.
        * apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Dz|apply INV_set_last_flush; exact Kz1|apply INV_set_last_flush; exact Kz2].
      + cbn [negb]. apply fin_rel; [exact HSv1|exact HSv2|exact Dv|exact Iv1|exact Iv2|exact Hpv|exact Hfl|].
        intros Ef. rewrite Aiv. destruct (Z.eq_dec (cs_avail_in (ds_strm s1)) 0) as [A|A]; [exact A|]. exfalso. apply Hnf. split; [exact (Finv Ef)|exact A].
  Qed.

  Lemma core_rel flush :
    ST1 s01 -> ST2 s02 -> DQ s01 s02 -> INV s01 -> INV s02 -> (flush = 0 \/ flush = 4) ->
    RQ (deflate_core s01 flush) (deflate_core s02 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hfl. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2].
    pose proof (DQ_clean _ _ D) as EC.
    unfold deflate_core. rewrite <- (clean_eq_fieldT deflateStateCheck _ _ EC ltac:(intros; reflexivity)). eqc_goal EC.
    destruct (deflateStateCheck s01 || (Z_BLOCK <? flush) || (flush <? 0)) eqn:Echk; [apply RQ_I; assumption|].
    destruct ((ds_status s01 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply RQ_err; assumption|].
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s01)) 0) as [Hao|Hao]; [apply RQ_err; assumption|].
    cbv zeta.
    pose proof (ST_set_last_flush c0 s01 s01 flush HS1 ltac:(lia)) as HSu1.
    pose proof (ST_set_last_flush c0 s02 s02 flush HS2 ltac:(lia)) as HSu2.
    pose proof (DQ_set_last_flush _ _ flush D) as Du. pose proof (INV_set_last_flush s01 flush I1) as Iu1. pose proof (INV_set_last_flush s02 flush I2) as Iu2.
    set (u1 := set_last_flush s01 flush) in *. set (u2 := set_last_flush s02 flush) in *. clearbody u1 u2.
    pose proof HSu1 as [Hu1 Ku1]. pose proof Hu1 as [[DWu1 Xu1] Vu1].
    pose proof (DQ_clean _ _ Du) as ECu. eqc_fields ECu.
    destruct (Z.eqb_spec (ds_pending u1) 0) as [Ep|Ep]; cbn [negb].
    -
      destruct ((cs_avail_in (ds_strm u1) =? 0) && (RANK flush <=? RANK (ds_last_flush s01)) && negb (flush =? Z_FINISH)).
      + unfold err_return. cbn [negb]. apply RQ_err; assumption.
      + apply core_tail_rel; [exact HSu1|exact HSu2|apply DQ_DREL; [exact Du|exact Ep|exact (dx_pout0 _ Xu1 Ep)]|exact Iu1|exact Iu2|exact Ep|exact Hfl].
    -
      destruct Du as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
      pose proof (df_pend _ DWu1) as (PO0 & _ & PLE). rewrite (iv_lbs _ Iu1) in PLE.
      pose proof (bi_flush_noop u1 (dx_biv _ Xu1)) as NB.
      pose proof (flush_pending_DREL W C B bnd ms pm u1 u2 R Iu1 Iu2 HW Hb HS HH PO0 HP (or_intror NB) ltac:(rewrite NB; lia)) as (Df & Jf1 & Jf2 & _).
      destruct (ST_flush_pending c0 s01 HC0 u1 HSu1) as (HSf1 & _ & Hor1 & _).
      destruct (ST_flush_pending c0 s02 HC0 u2 HSu2) as (HSf2 & _).
      set (f1 := flush_pending u1) in *. set (f2 := flush_pending u2) in *. clearbody f1 f2.
      pose proof (DREL_clean _ _ Df) as ECf. eqc_fields ECf.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm f1)) 0) as [Ea|Ea]; cbn [negb].
      + apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Df|apply INV_set_last_flush; exact Jf1|apply INV_set_last_flush; exact Jf2].
      + assert (Hpf : ds_pending f1 = 0) by (destruct Hor1 as [X|X]; [exact X|exfalso; exact (Ea X)]).
        apply core_tail_rel; [exact HSf1|exact HSf2|exact Df|exact Jf1|exact Jf2|exact Hpf|exact Hfl].
  Qed.
End Core.

Lemma cstrm_of_call_avail_in zc : cs_avail_in (cstrm_of_call zc) = zlength (zc_input zc).
Proof. reflexivity. Qed.
Lemma cstrm_of_call_avail_out zc : cs_avail_out (cstrm_of_call zc) = zc_avail_out zc.
Proof. reflexivity. Qed.

Theorem deflate_m_rel : DEFLATE_M_REL.
Proof.
  intros s1 s2 zc flush (D & I1 & I2 & R1 & R2) Hzc Hfl.
  assert (Hfl' : flush = 0 \/ flush = 4) by (unfold Z_NO_FLUSH, Z_FINISH in Hfl; exact Hfl).
  pose proof (DR_deflate s1 zc flush (fst (deflate_m s1 zc flush)) (snd (deflate_m s1 zc flush)) R1 Hzc ltac:(lia) (surjective_pairing _)) as R1'.
  pose proof (DR_deflate s2 zc flush (fst (deflate_m s2 zc flush)) (snd (deflate_m s2 zc flush)) R2 Hzc ltac:(lia) (surjective_pairing _)) as R2'.
  revert R1' R2'. unfold deflate_m.
  set (c0 := cstrm_of_call zc).
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  pose proof (dreach_DD _ R1) as DD1. pose proof (dreach_DD _ R2) as DD2.
  assert (G1 : DC c0 (set_strm s1 c0)) by (split; [apply DD_set_strm; exact DD1 | subst c0; apply SV_entry; exact Hzc]).
  assert (G2 : DC c0 (set_strm s2 c0)) by (split; [apply DD_set_strm; exact DD2 | subst c0; apply SV_entry; exact Hzc]).
  assert (HS1 : ST c0 (set_strm s1 c0) (set_strm s1 c0)) by (split; [exact G1|reflexivity]).
  assert (HS2 : ST c0 (set_strm s2 c0) (set_strm s2 c0)) by (split; [exact G2|reflexivity]).
  pose proof (DQ_set_strm s1 s2 c0 D) as Du.
  assert (Ain : 0 <= cs_avail_in c0) by (subst c0; rewrite cstrm_of_call_avail_in; unfold zlength; lia).
  assert (Aout : 0 <= cs_avail_out c0) by (subst c0; rewrite cstrm_of_call_avail_out; destruct Hzc as (_ & Hao & _); lia).
  pose proof (INV_set_strm s1 c0 Ain Aout I1) as Iu1. pose proof (INV_set_strm s2 c0 Ain Aout I2) as Iu2.
  pose proof (core_rel c0 (set_strm s1 c0) (set_strm s2 c0) HC0 eq_refl eq_refl (proj1 (proj1 G1)) (proj1 (proj1 G2)) flush HS1 HS2 Du Iu1 Iu2 Hfl') as (E & Dq & J1 & J2).
  destruct (deflate_core (set_strm s1 c0) flush) as [t1 rc1]. destruct (deflate_core (set_strm s2 c0) flush) as [t2 rc2].
  cbn [fst snd] in E, Dq, J1, J2 |- *. subst rc2. intros R1' R2'.
  split; [rewrite (clean_eq_fieldT ds_strm _ _ (DQ_clean _ _ Dq) ltac:(reflexivity)); reflexivity|].
  split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact R1'|exact R2'].
Qed.
