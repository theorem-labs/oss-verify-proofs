(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintCore.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 16 of its 625 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 5 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSlow6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintTally.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintSlow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintStored.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintHuff.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DeflateTaintCore () := KReplay.lz_vm "#%GFI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state!t4n?!t4&TaintRel3REL!t,~3INV00C56Stdlib6ZArith6BinInt1Z2ltC!tI|WHIC!x'15Logic3notI!s?72eq00C!x>x8ds_levelK!z'?1!vG>e!tgy;ds_strstar!wQzBlk4SYMB!xW}HWI!v;y>ds_pending_ou!yK93and!{H>3add!tky:!tk,!{49or!{4n5Trees8bi_flush!{,@2!sD=8positive!sKI3!yK|5iv_bl!t,l6ZIface7arr_len!zM~!zM&buf!t3l@!}e0itsA!xR$!t:+rel!#6G78eq_ind_r!tX}2Bx!t'l9!t'&Lz=!uV0!#5M|DREL!#>~<prod!}Xn!tL33lzm!#9&}ym_next!t0zcs_avail_i!|Zz7!#;>$m!zy}C!#6&&!|V+!#=Zm!t<5!t91shape!#6;{7iv_aout!t/~v!uA$!#<E;>pow_pos_nonneg!#<m<pow!#;d74True!#=N=:pow!t'&K!}x<list02I4!sj&9micromega:ZM!s1';!t#%!v<$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!#>|?3!vBN1!wbB1I!sFA!wV76VarMap1t!tX8!sD,1!sD@!y+7!sD,!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF4K!uHL1!yZ>5PExpr!|-F3Op203!#E>F!y^>!v@$!uxG3!sj<6option!u$8!uK23!sIE!tZG6!v:I1!sMI5!tcE7!~1>N02!z^<8B!u%&!sH6!~S-CZ!sT$Checker_soundK!#7}62eq!x;?bool01!t:A=!t:0!sR6!}}&4fi!#:?=3m!#@Hz<!#AR'!#QI:2ex!#]-z5cstrm!#Xtz?set!#Sw-!#E3y!t4-!t0y8set!#E4$!y5<sub!tJl!#Q3%3arr!uFzcs_inp!wW{:cs_next!#Icn!#T?&zlength!u/}out_rev!#3-'5Lists4List:rev_append!uNs9arr_slic!#I[mFlushBlockModel:k_!#L0&!t2l5ZProg3blkI!#;sB0!#MB|3lzv!t+}9keeps_lzv!#9~A2!x%|>!tQ%!#TRs!#_'6po!t,yBlk:lzm_of!vi6!#eQ,1!#>F9x01!tg|3PBC!ul~zm_fields!#4dx<ds_lookahea!#hjy=ds_high_wate!#:3y>ds_block_!#n{p!#?x0ds_match_!#9>~>ds_prev!t3~te9ds_inse!vI{B!vI+availab!#taz>ds_lit_bufsize!#HQ=ax!#5Q{4HWI4!#j476!#j4$!#8K<pro!#4e;or!#xS=8min_spec!#NND4!t,<2!#PME7!#Ju75False!#Vk,!tn&:!s,%_dec;Z_lt_le_dec!sj26Specif7sum!$%o$!u]<6eq_dec!#=8xCore:WRUN!#3<q!t344WRUN!u:~DREL_clean!#=u|!t,q!#Ga0!#M9$atusC!|8<negb!~==eq!#MYl!#rz+;putShortMSB!tJ=lor!z~=shift!#yRs:Z_DEFLATED!#8o|w_bit!wX=3or!wW>le!#R2s>Z_HUFFMAN_ONLY!uoy!$/&%ategy!uT>tb!tMzPRESET_DICT!yk=modulo!v~s6wrap32!{2B!#VU}adle!|Y=4lan!$/ezcset!tM&!#3Lt<!t#$32_ini!#Y+zBUSY_STATE!#?n;sym!#8l{?clean_eq!#Ks$T!#;2|@WRUN_!#7>F8eqb_sp!#?c3!#4p+7reflect!#V^zCore?!#?F$!#;#+!t8|=!t8-rm!#hz59SatDivModCZ_mod!#zq%!#{}&!zWx!#fD/!$3nn!$5{-set!s~s5wrap8!{,~!{$-!$,R}CoreD!t92!#Fjp;!x\'afe7zhdr_s!#5:y8put_byte!#7Iu:crc!#7G~e7OS_CODE!~]~!~]$!vBt!t64C!#;r+!$6Ut!z{5!t<4!#rin!}M5!#6=&!#rrs!#gA3@!wq'!t9~!uL&B!#9u+!t;~!t;&A!va+!#Gm'!t:|>!t:+level!uK~!ws+!uK~!uK'!t:+!uKq!#7P-8g!#7Qr!#D@2>INV!#A,v!t63<!t6,r!#F^|6iv_a!#5>zBits?INV!#FT/!t8k=RefDeflSafeI42S!#Hil!#V-3!xXr!t-0<FINISH!#LQ%!v;x12DC!t$y22KV!#Y=<s!#R4m7!vR&>!$fq&block!#K;zall2DQ!uP=f!#3fm!wq3DI!t$zSV!$5Fm!t&'ateRel3dwf!t'v!v1'X00!#dm<and!#_ws:Z_NO_FLUSH!uKl!#eS,!#ww'te!#TPm!|1'Arun_compress_fun!#m{l!u:,?!u:-_eqbK!vE~ate01!t/~!t/$3!t/~!t/$4!#96x>set_last!$hA2!|62!$38&1!|:s4Z_OK!v[~!v[$2!u+s?Z_PARTIAL!~E%!t-l!$lq%tr_alig!$=AtZ_BLOCK!s~s<Z_FUL!v's!#W--lear_ha!$;nn!w1$?tr_stored!#>R$!|uy:set!$,/~!#b-$!$1`~!#ED$!#Jo%!t1q!#=F06dx_fin!#e~'4Bool!s'$<andb_false_r!$'B7!$bO$1!#lY79F!s_$indC:!u/j!#QY34Core7rcf_r!#QWm!#Kq07bf_cal!t,m>!t,'!{l$7;!{t&saf!$3bm!t2&Fast69fast!t-ySlow69slow!t-q=Ref!$D-%k137fb!t,u!xP'L0>!#4>&f_sp!$1Zm!t403<huff!t2~feI6:FB_CALL_ok!u<y4;rle!vG~feL2<!zm$!t2~eL5<!zq$!t2s!#nB/!x]$!wNn!#ro&Z_RLE!u%x6rle!yP{I46BFPO!#[=m!#X$05OUT!v5n!w3&8Z_!#[6$!t#l!#:a3?DREL!#}-~!#}-$all7!t8$DQ!uB}C!uB+!#LP+!t<l!#d92B!#eG&!t:-!#?O~re:bdone0_rel".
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
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#/'kp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10p-0pB1000Q!s2=g000NS11Q11g000nS12Q12g002TS13f7f6f5f4f3f2f1f0O8g0043S14f2O1Q!s,'0g005RS15f!s0$nS16f5O1O2f<f1O1!t;%i201ipB1120g007KS17g007dS18!sh%8>S19f5O1g009]S1:O3!s2$:;S1;f9g00:WS1<f6O1O2!sz%g00<9S1=f:f6O2g00=WS1>f7O1Q1;Q1:g00?4S1?f8O1O2!t5%@YS1@!sE$?f:O1f0O2Q!u0&A4S1A!s>&g00AQS1Bf:O1O2O2O2f?!uC,!u>+C2S1CQ!u9$!s_&Q1:O3!s8'Bg00CLS1D!sm$1Q!sv&3O2!tP$!t;$;!s>$Q1Df;O1O1!u>$DdS1Eg00EBS1FQ!s%Og00EgS1GO1O1S1HO1S1IO1S1JO1S1K!t/$!s$6S1L!tF$FLf<f9O2Q!w['GkS1M!s1%ICS1Nf<!vh%LO3g00JhfCfBfAf@f?f>f=f<f;f:f9f4g00LTS1O!u|$L!s+$!uf'>!uf+>!tI%PO2f0O2i211zpB0121f1Q!tD$Q1Nf=!y_$0O6f3f2O?Q1@Q13fCfBg00M2S1QfAQ1Bf=!s|+=!uI$3!tb%g00NOS1R!sF%R!u5$8!sj$4Q!s<%O1S1S!s5&<!wG%O2!t4&DfCQ1QfBQ1B!u,%PO3!ud%Q1R!s8%!sj%!sy-!uK&TQ1S!sn$g00P0S1UQ1Rf?!sX%>!vb%!sX'?O!y1$@Q1T!s+$8g00QNS1VQ!s%00Q10O2S1W!s-&X!s-&Y!s-&ZQ1ZO2S1[g00QnS1\!t&-\!s/$3!t,%!x=%SKS1]!sI-]!sI'!sF&TmS1^g00VOS1_!sN+O1Q1^Q1_!s4&3!|%%!|,$0Q13fFfEQ1QfDQ1Bf@!wY+@!wY&!yC$Q1R!sA%!sy%!vY-A!vY%`!s5&!s\%!vG-B!sF%aQ1`!s;$!vr$C!sq%B!sQ1C!vr+a!uk'[Q!v1%!sA&\!s/$!v1,Q!v+%!sD&]!sD'!sA%^Q!uz%C!uz0C!uz7!tM$D!tx%bQ1bg00WmfF!t\&;Q1B!s3%!v7$F!sN%c!~n&c!|1$!sG&E!~/$!~#&d!t/%g00Y[fGg00[IfGfD!s8$\j!s1+^KQ1d!sa$KO1S1eO2Q15Q1:Q1d!t1&:Q!s<,g00_3!sW$eO2S1f!#6U&!#8l&;!s`'S1gg00_PS1hg00_l!sZ%f1O3pB0000i222Ha!}r$2Q1gQ1h!sc'!sz/122p-0!{/%!yz%`PS1ig00a0S1jg00a\S1kg00bHS1l!sI%c1S1m!s1&ZS1nQ!s%$g00d9S1o!v;%pO1S1qO2S1rQ!s^'dXS1s!s1%eA!s-&b!vm%2S1tQ!s{$Q1pO2S1uO3S1v!sa%!s?'nQ!t+$2S1w!s9'oO2S1xO3S1yO3O3g00f@S1zO2Q1iQ1jQ1k!si4qO1S1{O2S1|!sB'!tq&Q1vQ!ss%}O3O3Q1z!x/$flS1~Q1j!yn$3g00gLS20!s7$g00glS21Q10Q2!#<d%hJS22Q10O1f3g00hhS23Q10f3O2S24O4S25f1!sT%Q!s@%2O2S26f3Q!s^&O4O4g00iFS27!s7$g00idS28g00jHS29!s;'k3S2:g00kRS2;Q2;g00l2S2<g00lRS2=Q!sQ&Q2:Q!sG$Q!sB$m6S2>!sB;ZS2?!u?%nES2@!v5$GO2S2Ag00nhS2BQ!s<&Fg00oOS2C!{x&O2S2DO4g0104S2EO7g010TS2F!t97f5O6S2G!sK$18S2HQ2;O1Q28!sS7Q!t}9Q!tx&11ZS2I!vn$!th$2C!}],O2S2JQ2DO3Q2Bg012=S2K!u5$LO2O4Q2EO7Q!tLAg012`S2L!thTQ2Jg013DS2MQ!tC&:O2S2N!tF+!sc@DQ2MQ2A!sS&!tuD!stBNQ2BQ2J!ui4!s[@!vs%A!u4'dO2S2OO3g013kS2Pg014R!sI$Og0155Q1K!|3$!u$&8!s$%g015S!t4,<O2S2Qg0165f0f2g016gS2RQ11g017AS2SO2S2TQ18!s9&af!|1$Q2SO3dg018!#?m$:f!t9$S2Ui234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8i294__p!sP%9!#6#-!#9/$!tg%f!#Di'f!s2&LO2Q!#EY&f3!#ET,f4f2!#E@':f4O2S2VQ15Q1Af4!#8_%!#8A1!s+2126!s+$7!s+$8!s+$9f!#8g$BQ1DfJO1O1S2W!#:U%JO1!s~$O2Q2WQ1?!s7%!s>$f3f>f?fAO8i2:7__arith!vA$:i2;6__sat3!s6$;i2<!s6%4!s6$<O4Q1DfGO1Q12g018lS2Xg019IS2YQ1_fH!#=$$Bf0!#I['1:lS2Z!v\&2Zg01;FS2[Q2[!#>,&2Q1RfKO1g01<dS2\g01>JS2]g01?lS2^f3f0O2g01AKS2_Q1Bf3O1!#6;$`O2f1O2!#>y&g01AhS2ag01C<S2bf!z7$bQ1_f!#H=$!#BT-1D[S2c!sI%c!sI7Q1^!sD$!#?G$!sD42Y!sb%_Q!ur%!sG$S2df2!t_,!t7%F<S2e!s1%GTS2f!v<%S2gQ1AQ!s@$Q2f!si-hO2!sk-!#@8$:!{q$1;f2!uw&!#GA'C!ta-`!z2$S2i!z5&!#Lp$S2j!zW&@Q17Q2i!#A7%!sI$2Q2d!ze+1!#J6%K!w#%!#B-$!sR/!su%k!sU,!sR$!#BV&!t+$kO1Q18Q20!~V&ff1!xJ$I5S2!#>O$1ITS2!#=-$Nf4O!sl$LO1f3O4!v#&L!v#%nO3O3!{i%!#C_+!s$%i2=2st!}W$=O2i2>2po!s4$>O2i2?3len!zq$?i2@2s'!s2$@Q!zG-Q!zB5JO1Q2\Q2]Q2^!|a&f0O2!xQ$WQ2X!xW&!|x&oQ2WO2S2pO2S2q!zG1Q2aQ!z=0J!yT4!z8/J!z8@J!z8>oQ2p!z,0Q!yl5!sf%2!sP/!yj&!s9$Q1;Q2p!uC$!yh6q!xa&rQ!y[2r!y[-!sf$o!y\4!vn$p!y]4Q2p!s{&s!y^/J!y^2s!y^7Q!yY$Q!yT'Q1D!|C%!zG&!wk$d!#5h%!}h%2O4Q2h!y_=!yY'!yS%!ts$UQ1RfIO1Q1RfH!#L:0IO!#L:&4!sD'!u}+!#LC&!sJ&\!s/$!#LC3!sD&]!sD'!x^&!#LC%!sD$!xh+!s4%!#LC1!z{:L!z{2L!z{,!v,%!|b&t!{/,!s8&uQ2tO2S2vO2S2w!{/BL!{/@L!{/@L!{/>uQ2v!{/>nO2!sG/!z~+v!z~&v!u:$!z~6w!z%&x!z~3x!z~0vQ2u!z~4!vq$v!z~6v!s{&y!z~/L!z~2y!z~JM!z~'M!z~&!wb$!s<$S2z!x'&!s5&{O2S2|!#5}'!s<&}!{DE!yJ9M!yJ2M!#5G,{Q2|O2S2~!#:'/!y#5M!y#@M!y#@!u6%30!y&:z!tQ$!y&<}O2!sG/!y&+|!y&&|Q2{!y&8~!x,%31Q2k!y&/31!y&0|Q2z!y&+2!y&&!vQ$|!y&6|!s{&2!sW,!sT$!y&/32!y&JN!y&'N!y&/!s<&B!sH+!#53$f!sB+!xvC!t}$U!xh'!#3;$!#54-!zI&!s5'LO!#545!sJ&\!uR%!xG-]!sD-]!sD'!xb&!#54%!x|%1Q30!#5'1!zV2O!zV2O!#4z2O!yO%3!v:,!s8&4Q33O2S35O2S36O2f4!zy>O!zy@O!zy@!sb5!zv+34Q35!#='B!sf%2!sP/!{#'35!{#%35!uC$!{#536!z&&7!z&&4!s6&8!{407!{4/35Q34!{4+4!{4&OO1!tP&!{4135!sx&9!sW,!sT$!{409!{4JP!{4'P!{4/!s<$S3:!xA&!s5&;O2S3<!{=+!s<&=!{@=!yO0P!yO2PO1f1!yO%3;Q3<O2S3>O2f5!y+41!y++P!y+61!y++P!y+6!#=G+!sb5Y!sb%_Q3:!tN$!sC0!x~&f!xy%!y8+3=O2!sS/!y/+<!y/&<Q3;!y/8>!w}&?!w}&!x5%!y+0?!y+0<Q3!#Q[+5!y+&PO1!tM&!y+2<!t,&@!sW,!sT$!y+0@!y+42!y+8Q!y+'Q!y+/!s<&B!sH+!#5:,!s6%!xx:!tu$UQ1R!sv$!xz%!#52-!t#&!s5'PO!#525!sJ&\!s/$!#523!sD&]!sD'!xm&!#52%!tk%!xw'!ty'!#5;-!zd+R!zd2RO1f3!#55-R!{\%A!v5,!s8$Q3A!ss&7!z~44!z~+S!z~64!z~+S!z~64!u,+!sb5Y!sb%!#RC&!sG$S3BQ2XQ3B!t}&!s;&CO2S3D!{I:4!{I1!x?%!t=%2Q!s\-!{R+D!{R&DQ3C!{R72_Q3C!sM&!zS$E!zS&8!s6&F!{]0E!{]0DQ3B!{]+8!{]&SO1!tX&!{]2D!sx&G!sW,!sT$!{]0G!{]45!{]8T!y<%?fT!{]/!s<$S3H!vp&!s5&IO2S3J!{f+!s<&K!{i@!y#'5!y#+T!y#65!y#+T!y#65!y#+!sb5Y!sb%_Q3HQ3J!x\:5!#5#1KO2!sS/!xS+J!xS&JQ3I!xS;I!sM&!wI$L!wI&9!#5/4L!xP0JQ3H!xP+9!xP&TO1!tU&!xP2J!t,&M!sW,!sT$!xP0M!xP46!xP8U!xP'U!xP/!s<&B!sH+!#5/,!s6%!xD8!ts$UQ1R!st$1R!td$!#5,,!s}&!s5'TO!#5,5!sJ&\!s/$!#5,3!sD&]!sD'!xs&!#5,%!ti%!x}'!tw'!#5,1!z0%7!z0+V!z068!z0+W!z068!t1+W!z068!#41-!sG$S3NQ2XQ3N!vp&!s;&OO2S3P!zS:8!#416!t=%2Q!s\-!z\+P!z\&PQ3O!z\;O!sM&!yU$Q!yU&<!z\5Q!z\0PQ3N!z\+<!z\&WO1!tU&!z\2P!t,&R!sW,!sT$!z\0R!z\49!z\8X!x=%?fX!z\/!s<$S3S!vm&!s5&TO2S3U!ze+!s<&V!zh>!x\'9!x\+X!x\69!x\+X!x\69!#3f%SQ3U!x9:9!#3f1VO2!sS/!x0+U!x0&UQ3T!x0;T!sM&!w%$W!w%&=!x05W!x00UQ3S!x0+=!x0&XO1!tU&!x02U!t,&X!sW,!sT$!x00X!x04:!x08Y!x0'Y!x0/!s<&B!sH+!#3f,!s6%!w|6!tq$UQ1R!sr$1R!tb$!#3d,!s{&!s5'XO!#3d5!sJ&\!s/$!#3d3!sD&]!sD'!xq&!#3d%!tg%!x{'!tu'!#3d1!yh%;!yh+Z!yh6<!sk+[!yh6<!#3F-!sG$S3YQ2XQ3Y!vP&!s;&ZO2S3[!z3:<!#3F6!t=%2Q!s\-!z<+[!z<&[Q3Z!z<;Z!sM&!y5$\!y5&@!z<5\!z<0[Q3Y!z<+@!z<&[O1!tU&!z<2[!t,&]!sW,!sT$!z<0]!z<4=!z<8\!z<'\!z</!s<$S3^!vm&!s5&_O2S3`!zE+!s<&a!zH<!x<'=!x<+\!x<6=!~~&^Q3`!wq:=!~~2aO2!sS/!wh+`!wh&`Q3_!wh;_!sM&!va$b!va&A!wh5b!wh0`Q3^!wh+A!wh&\O1!tU&!wh2!#qn%3c!sW,!sT$!wh0c!wh4>!wh8]!wh']!wh/!s<&B!sH+!~~-!s6%!w\4!to$!~|$!y3$R!t`$!~|-!sy&!s5'\O!~|6!sJ&\!s/$!~|4!sD&]!sD'!xo&!~|&!te%!xy'!ts'!~|51^!$<|$!sM$^!yH6@!~^/_!zD%d!~^$!#mB&!s;&eO2S3f!yk:@!~^7!s_$O2Q!s\-!yt+f!yt&fQ3e!yt;e!sM&!xm$g!xm&D!yt5g!yt0fQ3!#w[+D!yt&_O1!tU&!yt2f!t,&h!sW,!sT$!yt0h!yt4A!yt8`!yt'`!yt/!s<$S3i!vm&!s5&jO2S3k!y}+!s<&l!z$:!wt'A!~>&iQ3k!wQ:A!~>2lO2!sS/!wH+k!wH&kQ3j!wH;j!sM&!vA$m!vA&E!wH5m!wH0kQ3i!wH+E!wH&`O1!tU&!wH2k!t,&n!sW,!sT$!wH0n!wH4B!wH8a!wH'a!wH/!s<&B!sH+!~>-!s6%!w<2!tm$!~<$a!~<%`!~<1!sw&!s5'`O!~<6!sJ&\!s/$!~<4!sD&]!sD'!sA%!~<'!tc%!}m'!tq'!~<52YfC!}v/b!y\%o!}v$o!uh&b!uh&!yE9D!}p7c!sY%!v`,!s7$S3p!sy&!s5&qO2S3r!yq5r!yq&rQ3q!yq;q!sM&!xj$!#{3&H!yq5s!yq0rQ3p!yq+H!yq&cO1!ss$!yq4r!t,&t!sW,!sT$!yq0t!yq4E!yq8d!yq'd!yq/!s<$S3u!v7&!s5&vO2S3w!yz+!s<&x!y}8!wU1E!}t2xO2Q3w!w%5w!w%&wQ3v!w%;v!sM&!uz$!#w6&I!w%5y!w%0wQ3!#x=+I!w%&dO1!tU&!w%2!#y:%3z!sW,!sT$!w%0z!w%4F!w%8e!w%'e!w%/!s<&B!sH+!}t-!s6%!vu0!tk$!}r$e!}r%d!}r1!su&!s5'dO!}r6!sJ&\!s/$!}r4!sD&]!sD'!sA%!}r'!ta%!}r'!to'!}r6!xa'G!}87fO!}82f!u|-!sC&!y+4!sS+g!z/%{!sV&!s5&|O2S3}!yO&}Q3|!yO;|Q!sM%!xH$~!xH&L!yO5~!yO0}Q3{!yO+L!yO&gO1!ss$!yO4}!t,%40!sW,!sT$!yO/40!yO4I!yO8h!yO'h!yO/!s<$S4!vT'!s5&2O2S4!$5e+h!yX:!vr'4!$?A%43Q42!vO:42!sM&!uH$4!uH&M!vO444!vO/43Q4!yV+fM!vO&hO1!ss$!vO34!$A&$S45!sW,!sT$!vO05!vO4J!vO8i!vO'i!vO/i!yz-iO!|x1i!vF3!ti$!|v$i!|v%h!|v1!ss&!s5'hO!|v6!sJ&\!s/$!|v4!sD&]!sD'!|v1!t_%!|v'!tm'!|v0!{~4j!uW-!s2$S46O2S47!xR&7Q46!xR:!s[%k!s[%8!sy,!s8&9Q48O2S4:!xu+;!wn&P!xu5;!xu0:Q49!xu+P!xu&kO1Q4:!xu6:!t,&<!sW,!sT$!xu0<!xu4M!xu8l!xu'l!xu/!s<$S4=!uj&!s5&>O2S4?!x~+l!x~8!{~2>Q4?!v/+!s?&fQ!v/5@!v/0?Q4=!v/+Q!v/&lO1!ss$!v/4?!t,&A!sW,!sT$!v/0A!v/4N!v/8m!v/'m!v//m!yM-!s2$!{~-m!u~1!{|,m!{|%l!{|1!sq&!s5'lO!{|6!sJ&\!s/$!{|4!sD&]!sD'!{|1!t]%!{|'!tk'!{|0!{>7n!xR%B!uj,!s8&CQ4BO2S4!#sR'4!#sR&S!x55!#sO/4DQ4C!x5+S!x5&nO1Q4!#sO54!#O>$!sT,!sQ$!x2/!u$&!tn'o!wZ-!s2$!to&!xW4Q!xW8p!xW'p!xW/p!s{-p!xW2p!xW1g01JnS4F!$i30ZQ10O2S4G!s-$!s3&HQ!$iZ2VQ1XQ2a!sH&!s0%!s5,1VQ!sZ%!s+&G!s`/g01LRS4Ig01MeS4JQ4I!ur$!s0@!s$,S4Kg01NGS4LQ2SQ2Sg01OeQ2TfpO!w&$4KQ4L!v@,4L!s/$3Q4F!zA&!sY$QIg01QiQ2TfqO7!z^-Dfq!z^'qO1O3g01SQQ1RfrO1f]O!$7h%!w%$!s:$O!$sO0?Q1Rfs!s=+!|b'OQ12!#~U/sO1fT!#~U-!sZ$S4M!x:,!sl%4M!{_&XO2Q12Q13fzfyQ1QfxQ1Bft!x]+t!xM%fwfvfuf0!tV'8Q14!$-C$!}f$u!ti%!u:&f3!u53!#~n$:!~l1f!sa$w!~g,f!#>F&!s?+!~b0!sE%\fx!~]3!s?%]!s?'!~X,f4O!~S,xO!~S2i2A3PO'pB112Ai2B2K2!s2$Bi2C2K1!s2$Ci2D2R!sJ%Di2E1dpB012E!vz&!$&|%!s0'3f{fzQ1QfyQ1Bfu!vc$f!v^%xfwfv!wr+f1fV!wm'!$1d$!we'!vh&!s]%!wi%ZO2f0!w8$!sf,2fW!sf+2!sf/v!sf'2!sf+[O!$}D-!y~'!sq+4fY!sq+4!sq/x!sq'4!sq+]!sq%!zX0!so+5fZ!so+5!so/y!so'5!so+^!so+!#3='U0fyf5f8!t&&!x`$5!x`%y!|A&VTS4NQ1U!tB,6f[!tB+6!tB/z!tB'6!tB+_O2S4Of5!#9n'4OO1S4P!z;&!t:$!#9h,4O!tK%z!#9d3!s@%]!s@'!z-,!s@$O!z/'z!z/,S4QO2S4RO2g01VoS4S!%&s;2Z!sA\Q1!s/%1Q11!s/,1@Q13!%'M-!v\,<fa!v\+<!v\-p+01A!v_'<!v_%S4TO2feO2S4Uf;!$w^%0Q15f0Q16!sz,=fb!sz+=!sz2B!sz'=!sz'VO2ffO2S4WO1O2f7!%&B2!#<1%!w&&9Q4U!yM&O1Q1;f3Q1<Q!sb%!#3`'g01WIS4Xf3Q4U!xZ&=!s3+>!si$O!~c-F2pm!~3$FO2i2G2ms!s4$GO2i2H3bn!~P%HO2i2I1B!s3$IO2i2J1C!s3$JO2i2K1W!s3$K!vY$Q!xN^!x3>p+01F!x67;f`!w:+;!w:2@!w:';!{o+dO2S4Yf:!x34!v9%p+01H!wODY!wO6U!wO0Q!wJ%Y!wJ/Y!wJ&Y!wJ/!wD'!w>'!w7'!w2'!w,%!uC$!vxD!v]BEp+01D!v`5:f_!v`+:!#3N-~!v]'!%2#%S4ZO2fcO2S4[f9!v`5Y!v`'G!v`D[!v`6Y!v`7[!v`/[!v`&[!v`MQ1Qf~Q1Bfz!#5i+3S4\!vk%!vPBDp+01CQ1Q!}w$Q1Bf}!sl%9!sl%]!vi39f^!vi+9!vi/}!vi'9!zH+bO2S4^f8!vf5[!vf'F!vfD^!vf6[!vf3Q4]Q4^!vg'!s4,>!sf$!vhCf}!vJ$!vA:C!v9&!vA$AQ1Bf|!u_%8!vA%!}>%!vD18f]!vD+8!vD/|!vD'8!z/'`O2faO2S4af7!vG5^!vG'E!vGDaO1S4b!vJ,!t}&<!sk$S4c!vP'S4d!vS'_Q4a!vS,!s4'>!sr$!vS;f|!vK,!vB+B!t;&!vB$@Q1Bf{!u]%7!vB%ef~f}!v?/7f\!v?+7!v?/{!v?'7!y]+`O2S4ff6!v<5a!v<'D!v<DfO1S4g!v<1@!v<$!vV$h!yf3eQ4f!v9,!s4'>!so$!v7'S4i!v<'f{Q4N!v'&A!t&%4\f}f|f{Q4Of5!u25f!u2'C!u2DO!{i0~!u+$!uF$j!u+3\Q4O!u+,!s4'>!#@H$!u+&f4g01Xffzf6f0O3S4k!sV$!t<%<f6O1Q1<!#AN1g01ZJS4l!sD$4l!sD5[mS4m!sD%m!#B239!s{%9!s]5]QS4n!s]%n!sD5_6S4o!sD%o!sD5`\S4p!sD%p!sD5bAS4q!sD%q!sD5caS4r!sD%r!#Co-g01eJS4s!sA%s!sA%!{p,!xg,t!vR07!vR%{!{S%u!sB,4l!sB$4l!sB%!s?-m!s?%m!s?319!st%9!sX4n!sX%n!s?4o!s?%o!s?4p!s?%p!s?4q!s?%q!s?4r!s?%r!s?'!s<%s!s<%s!s<%!v'5v!sO'`!#Wu-!#49$S4w!za,!{f&g01foS4xQ4m!%G;$AQ1<!s0$4l!%Gy+!#8mF!$>7$!~2/B!sq&!|$/!#ZJ$4w!sZ$!#dM%f0O2S4y!}F%4!$6L%C!#3R'!sN'B!~&$!$[;%15f!#BJ0S4z!tk/O!#Zy,2Yf!#:X&!tE+fc!%Jo'Q1Afc!tF&O2Q!sn3!sp&!t}'4s!%KT/Q1A!s9&Q1]!vO,!sl2g01gLS4{!vE'4l!vL%<!s4%mf9O1O4!x4'!#S-$!$/h+<!sS'}!{;%|!y<-l!wr'~!{;4!s?$m!s?319!t{%9!sX4n!sX%n!s?4o!s?%o!s?4p!s?%p!s?4q!s?%q!s?4r!s?%r!s?'!{;'!s<$s!s<%O!{;4}Q!%Kg%<!xq&!s3$!sb%T!{N/!$/s%4~!{N4Q!{I%>!{I$f2Q4l!%IT$O!{D&J!{DC=!{D3Ff2!{?6~!y@&!{5'!#<E$>!#JI1!%F;%B!tR'S5!z#&!{\$H!{\4D!{\2?!{\+51!{\>b!{\4g!{\0gQ5!#~G&!sn3!{\5>!{\5!vl$]!vg,!sl2Q!{W%=!z_%=O1f!zO$=!{R5pB0121g01hjS52!xY%!%Sv$!xV%[g01iFS53Q1ZQ1ZQ53Q1YQ10!s/$X!s/'W!s/'0Q10f!|'$<O1O4Q4m!s/&19!s8'n!s/&!spFQ4of<!{N%!sc&q!s/'r!s/'s!s/%!sw&!trK!{7&A!v?$!s0&!t}$!s2,19!s>-n!s2,!u-I!t++p!sl-q!s2-r!s2-s!s2+O4O3S54!w\%f5!}-,f1O6S5!#xO$[!uaW@!xz%;!w]';!w]'!s8&n!s/&!uUI!y9$4p!sc'q!s/'r!s/'s!s/%!w]Y@!w]+@!w]-@!w]-@!w]-@!w]R@!w]+@!w]-@!w]-@!w]-@!w],6!#6M,!{G$!yR-3S57!sE-!{]$!ye-!#8U0<O1!yu-!#8X0!s^$n!sB7!{r&o!sB7p!|6&!sB7!|B$!z;-!#8d0!sB$r!sB-!#8g&!s?$!zX+!#8j1S58!sP'V!#8U-!#Jz$S59!#8U:?O!#@x%p!#6[$Q4l!#6R+p+01K!#8]B>!#8]2G!st,!#8e459!s]$!#8e2?!#8e1D!#8e&!tZ&S5:O!#8e+I!#8e3E!#8e1@!#8e+;!#8e=c!#8e3h!#8e/hQ!tF%O2Q!sn3!#8e4?!#8e4!v|$]!vo,!sl2!#8e%>!w=%!vg$!vX$C!zj$f>O!#AA41!{W,>!{W+C!{W%<!y_-!xH%!{W%D!{W4?!{W+D!{W4?!{W+!sB3o!sB%o!sB7p!sB%p!sB7q!sB%q!sB7r!sB%r!sB-!{W'?!{W+D!{W7=!#AA%!uy%E!#;i+!yj'A!yj2F!yj'A!wU%!|6/!$F8%5>!|6;C!|6/H!%C~%!|1&O!|1CB!|13K!so,!|16>Q!|17C!uE2!%Jc'C!|1'?O!|1,M!|14I!|12D!|1,@!|1>g!|14l!|10lQ!tF%O2Q!sn3!|15C!|15!vw$]!u;'!sl4!|1&BO1f!|+'G!|+%BO!#As9Q!#An$4lf!#GF,!#=:WF!t}$4Q4m!yJ$4Q19!s/&4n!s/&!#;,H!zJ$4p!sc'q!s/'r!s/'s!s/%!#=5XF!~g+FO!#=5+!s2%!~D%!s>&n!s2,5!#=5KF!~6+!sl&q!s2-r!s2-s!s2+!#=5$!wU&f4!}Y,!#Al$B!wX]E!ua+EO1O4S5CQ4mf!#?p&!s/&4nf!#?jN!y=$4p!sc'q!s/'r!s/'s!s/%!wcKC!wG&E!wG-E!wG-E!wGRE!wG+E!wG-E!wG-E!wG-E!wG,D!#6f,!{$$!y0-3S5EQ!#8a-A!#8a'F!#8a3A!#8a'!sB3!{@&o!sB7pfA!yQ0!#8a0A!#8a'!sB3!{{$!yq-!#8a,A!#8a'F!#8a2S5F!#8L/B!#6,1G!#6,&B!#8L4l!#8L%G!#8L:D!#8L-I!zB+I!#A_-P!#8TBC!#8T2L!sw,!#8T5G!s]$!#8T2D!uM2!%M>%!#7u'S5HO!#8T+N!#8T3J!#8T1E!#8T+I!#8T=h!#8T3m!#8T/mQ!tF%O2Q!sn3!#8T4D!#8T4!w#$]!#:2+!sl2!#8T%C!w@+HO1!#<1+!#=6%!#Ab<!#=U$!{c%H!{c%J!{c0D!{c+I!{c4D!{c+!sB3o!sB%o!sB7p!sB%p!sB7q!sB%q!sB7r!sB%r!sB-!{c'D!{c+I!{c5K!#AD&m!xT&!uP$!{v-F!yO2!%Uf%!s?$O!{v2!%Vw%5L!{v7!%IZ%!wC$M!wW+M!{q/T!{qCG!{q3P!sw,!{q6!&&l$!{q3H!uH2!%G{%!s?$!v3%MO!{q,R!{q4N!{q2!~++S5N!{q>l!{q4q!{q0qQ!tF%O2Q!sn3!{q5H!{q5!{A$]!u;'!sl4!{q&G!w@+L!{q+L!uG$!#AJ?mf!#GO,!#<pWK!tG+K!#<p$Of0!#<k$!#?K&f!#?HN!zV$4p!sc'q!s/'r!s/'s!s/%!#<kJO!{h&K!#<k,K!#<k,K!#<kQK!}|+K!#<k,K!#<k,K!#<k,K!#<k+P!#A4+!}I'!#A4$Q!wB]J!wB+J!tC%!t$'O4S5RQ19f!#?N&f!#?KN!y&$4p!sc'q!s/'r!s/'s!s/%!wJBR!w5&J!w5-J!w5RJ!w5+J!w5-J!w5-J!w5-J!w5,S!#7v/F!#7v'K!#8=$T!#7y/F!#7y'K!#7y3F!#7y'!sB3pfF!x{0!#7y0F!#7y'!sB3!{1$!yC-!#7y,F!#7y'K!#7y0S5U!#7d/G!#5B1!%Vr%!s?$O!#7d1!%hZ%5V!#@\9p!#5R$!#7l+N!ym+N!#7l-U!#7lBH!#7l2Q!sw,!#7l5!&7w$!#7l2I!uP2!%Z\&!#75&S5!%k8%Cp+01S!#7l3O!#7l1J!#7l+X!#7l=m!#7l3r!#7l/rQ!tF%O2Q!sn3!#7l4I!#7l4I!#7l$!#9J'!sl2!#7l%H!#<--!#<B-m!s0&!#@b;!wE'9!sO'3S5Y!{K0I!{K+N!{K4I!{K+!sB3p!sB%p!sB7q!sB%q!sB7r!sB%r!sB-!{K'I!{K+N!{K3Z!#t}&9!x9&!s3$!{^-K!y42!%QF%!s?$O!{^2u!{^&[!{^>R!{^/R!wD+R!{^/Y!{^:2j!{O+U!sh,!{O6[!{O8M!uA2R!uA'!#Aq%S5\O!{O,W!{O4S!{O2!}b+S5]!{O>q!{O4v!{O0vQ!tF%O2Q!sn3!{O5M!{O5!zw$]!u;'!sl4Q4{f!w+'Q!{J+Q!{J+QO!#@@@19f!#FK,!#;|WP!xU+P!#;|,!s2$S5^!#[#$nf!#>WN!zU$4p!sZ&4q!s/'r!s/'s!s/%!#;wA^!{^&P!#;w,P!#;wQP!}d+P!#;w,P!#;w,P!#;w,P!#;w+_!#@-'!}3+!#@-$`!w0]O!w0+O!w0-!s2%!t4+O4S5aQ4nf!#>ZN!xs$4p!sZ&4q!s/'r!s/'s!s/%!w89a!v{&O!v{RO!v{+O!v{-O!v{-O!v{-O!v{,b!#70/K!#70'P!#7O$c!#73/K!#73'P!#733K!xM0!#730K!#73'!sB3!zF$!xm-!#73,K!#73'P!#73-S5d!#6v/L!#4[1!%bN&!%oq$!#6v0!%x5%5e!#6v=S!#6v-S!y=+S!#6v-Z!#?VAp!#7f&!#?Y-V!sz,!#705eQ!#706N!uS2S!uS'!#6Q%S5fO!#70+X!#703T!#701!$?m'S5g!#70=r!#703w!#70/wQ!tF%O2Q!sn3!#704N!#704N!#70$!#8f'!sl2!#?Y$p!#;>2!#;R-!#;i&!#Y@<nfM!{3+R!{3%h!{30N!{3+S!{34N!{3+!sB3q!sB%q!sB7r!sB%r!sB-!{3'N!{3+S!{31i!#RN&nfO!#94aU!vK+U!#5&,U!#5&,!s2$S5jf0!#4}L!#7]$f!#7Z&!s/'r!s/'s!s/%!#4}8j!wG&U!#4}QU!wF+U!#4},U!#4},U!#4},U!#4}+k!#R&+!tG$T!#8z&l!vv]T!vv+T!vv-T!vv-!s>&!t@'O4S5m!v~K!#7`$f!#7]&!s/'r!s/'s!s/%!v~0m!viNT!vi+T!vi-T!vi-T!vi-T!vi,n!|<0P!|<+U!|[%o!|?0P!ww0!|?1P!|?+!sB3!y[$!x?-!|?-P!|?+U!|?,S5p!#4S&_Q1B!%so/p+01V!#5u&Q!#8J4{!#8J%q!#8J=X!#8J-X!xe+X!#8J-_!#8JEW!#8J2[!sz,!#8J5qQ!#8J6S!uS2!%ZJ%!s?$!v'%rO!#8J+]!#8J3Y!#8J1T!#8J+s!#8J=w!#8J3|!#8J/|Q!tF%O2Q!sn3!#8J4S!#8J4S!#8J$!#<>'!sl2!#8J+W!wF+W!#8J'!s:$m!s0&!#8J<ofR!zm+W!zm%t!zm0S!zm+X!zm4S!zm+!sB3r!sB%r!sB-!zm'S!zm+!%a;,S5u!#8+&ofT!#8+aZ!v,+Z!#44,Z!#44,Z!#44,!s2$S5v!t/Gf!v1$!#6g&!s/'r!s/'s!s/%!#4//v!#4/MZ!w2+Z!#4/,Z!#4/,Z!#4/,Z!#4/+w!#7r+!so$Y!#7r&x!vd]Y!vd+Y!vd-Y!vd-Y!vd-!s2$S5y!udN!t/$pf!#6j&!s/'r!s/'s!s/%!vl0!t-U!tw-q!s2-r!s2-s!s2+!vl%z!{g0U!w[03S5{!{j0U!{j+Z!{j4U!{j+Z!{j1U!{j+Z!{j'S5|!#7W/V!#5&1[!#5&&V!#7W3p+01!%_{$S5}!#7Z=]!#7Z-]!xM+]!#7Z-d!#7ZE\!#7Z2`!sz,!#7Z5}Q!#7Z6X!uV2!%`2&!%kM$O2S5~O!#7Z+b!#7Z3^!#7Z1!$r#'S60!#7Z=|!#7Z2p+01B!#6x-!s7$Q!tL%O2Q!st3!#7`4X!#7`4X!#7`$!#;T'!sl2!#7`+\!wL+\!#7`'!s:$m!s0&!#7`<pfW!zX+\!zX$61!zX0X!zX+]!zX4X!zX+]!zX1X!zX+]!zX+62!#7B&p!%p:$!#7B]_!ug+_!#3\,_!#3\,_!#3\,!s2$S63!~TN_!$7E&qf!#67&!s/'s!s/%!#3W-!t%S!w6&_!#3W,_!#3W,_!#3W,_!#3W'64!#7E+!se$!zz%6S6!$P9]^!vg+^!vg-^!vg-^!vg-!s2$S66!udN^!ud+!sc&7Q4qf!#6=&!s/'s!s/%!vr0!t4@!sm$!tm-r!s2-s!s2+!vV%8!{60Z!{6+_!{U%9!{90Z!{9+_!{91Z!{9+!%fv%S6:!#6i/[!#491!%`}%!s?$!#6i5F!#6i$6;!#6i=b!#6i-b!wq+b!#6i-i!#6iEa!#6i2e!sz,!#6i46;Q!#6i6]!uV2b!uV'!#8H%S6<!#6i,g!#6i3c!#6i1!$zF'S6=!#6i<p!%06$!#6l4G!#6l2GQ!tO%O2Q!sw3!#6l4]!#6l4]!#6l$!#:f'!sl2!#6l+a!wO+a!#6l'a!#6l'aO!#6l=qf\!z=+a!z=%>!z=0]!z=+b!z=1]!z=+b!z='?!#6N&q!$k@$!#6N]d!uI+d!~e-d!~e-d!~e-!s2$S6@!~eNd!~e+!sc&A!#6]$rf!#5C&!s/%!~`0!t/@6A!vf&d!~`-d!~`-d!~`,B!#68+!sY$c!#68&C!vQ]c!vQ+c!vQ-c!vQ-c!vQ-!s2$S6D!vQNc!vQ+!so&q!so-EQ4rf!#5F&!s/%!vY0!t77!s[$!sv-s!s2+!vD%F!zH0_!zH+d!zg%G!zK,_!zK+!sB&H!#5`/`!#301!%eq&!%p-$!#5`3K!#5`%I!#5`=g!#5`-g!wA+g!#5`-n!#5`Ef!#5`2j!sz,!#5`5IQ!#5`6b!uV2g!uV'!#7?%S6J!#5`,l!#5`3h!#5`1c!#5`+K!#5`@G!#5`6L!#5`2LQ!tO%O2Q!sw3!#5`4b!#5`4b!#5`$!#9]'!sl2!#5`+f!wO+f!#5`'f!#5`'fO!#5`=rfa!yw+f!y[%L!yw,b!yw+g!sB%M!#5B&r!$_?$!#5B]i!u'+i!}o-i!}o-i!}o-!s2$S6N!}oNi!}o+i!}o-!so&!$:q$4sfd!}j4!t276O!vB&i!}j-!s2$O4S6PO3S6Q!#53+!sP$h!#53&R!vB]h!vB+h!vB-h!vB-h!vB-!s2$S6S!vBNh!vB+h!vB-!s2&r!s{-TQ4sfc!vJ4!t:-!sI$!sX+!#4y$U!$F1&!vN'Q1!$+k0e!}y2!%fq&fe!#4Q7!&D-%6!$5N%S6W!#4T7l!#4T-l!vb+l!#4T,23!#4T2S6X!#4W5k!#4W2o!s},!#4W&S6Y!#4Z,!$5Z8g!u_2!%e}$6Z!sB&O2S6[O2S6!$,7,21!#4`3m!#4`1h!#5?&]O2S6^!#4c@L!#4c6Q!#4c2QQ6!$,C&!sw3O2S6_!#4f-f2!#dP/2Q1]f!#8Y'!se2!#4\+k!wW+k!#4\'k!#4\'k!z-%`!#4_0!$Fa0!}l$Q!#4'^j!tR+j!|g-j!|g-j!|g-!s2$S6a!|gNj!|g+j!|g-j!|g-!s{&bf0!|b2!t5-6b!|I&!sS$O4S6cO3S6!%Ob$1f!|g-!#3q$e!v0&6PQ!#4C$fQ6WQ4NQ!{B%!zf%!x21!si&l!#9u$S6g!#9x,!s?&!xE@6`O2S6hO2S6i!#>>$f!t?$YQ6ip+01e!s4$_Q6h!~j&!&-}&!x['1S6jQ2XQ6jQ1Bff!{r%kO!$2y$!%it+p!$?c$!~]$lQ!|q7h!|q2m!t'%m!|7+S6nO2S6o!|q-2!|q4n!|q2i!#>S+p!{u1S6q!tl+f0!ti&rQ!|l/R!|l3RQ!tM%O2Q!su1S6s!{T%!{N$!un-!uS&fO1Q6!&7D'6tQ6VO!%l;,6tO!#[u,6kQ6j!#661AQ1?!w9&!so$!#[T$!sZ0!#6j3!sW'!sR'CQ!ui-Q2_Q6ZQ6!&I'&Q!u8%f!%Bt,6\!t}&uQ6l!t;0o!s?&v!t>,R!tN&!xa1S!#4a-!x^1j!x^2!'MN$6w!sB&O2S6xO2S6y!x^-4!x^320!x^2k!x^,!%;j<!{%-!%q0$6{!{%${!yH+S6|!v6'!y#/T!y#3TQ!tn%O2Q!t>3O2S6}f!#;v&6y!vQ&~!v;,!&SS%70g01ifS71!vY0!$~d$S72!v\8m!v\122!u>$73!sB&O2S74O2S75!tW$76!v_&7!v_43!v_2n!v_+77!{H078!vb:21!tJ%9Q2XQ79Q1B!%w-$S7:!vb7W!vb3WQ!tt%O2Q!tA1O2Q4NQ72Q78f0Q10Q76g01j@S7;!tK,3!tK%<!u2+!zA'5Q!s;0!u+%X!s;/S7=Q7<O3S7>!uQ&;!sB&Q7<!sZ+7=!sW'!|U%!w</4!tK%?Q1Bf!'TH$7@!%\+%!s%$Q1!s%/!'T?1s!s+$tQ1|O3S7A!'T:,uO3S7BO!'T/$S7C!'Tz<{O1S7DO2S7E!sB'|Q1wO!'Tl&Q!'Tg,Q2!'Tb$Q!'T],!'Sx&!'T?+!s6&4Q24O4O4f4!s?22!sO53Q10f!z+$FO!s[$Q!'Te%!'Ng;!'PY9=!'O=U!#;Q$FQ2CQ!'T7'S7!'YI$7HQ2P!'Rr,!s<&IO!'Q5G!s]'!ss'JQ2MQ7HO!'QE+!t~:!'UF86O6S7K!tBA!t2&!to'!'RSG=!'Rj[!vY'!v6'L!tE&S7M!tuBLQ2Pg01jbS7N!s7$IQ7JO3S7OO!'T[g7OQ2MQ!'U~'S7P!u}[!wR97O6S7Q!wREB!wR,S7R!uK/!s~98O6S7S!'UN&Q2QQ2U!'TC$!'T7$!'T-$pB0126!s+$7!s+$8i2L4__x!#nY$L!s+$9i2M4__p!#?:$Mi2N4__p!'TF$N!#3g9!#5O%f2f!#5I'f3!'Sw&@f!&;2&3f1!#>},;!'VH$2S7T!#8S$2_f!'35$2!#66+_f3!%u9$:O3Q1@f8Q1;f6!sL%f:!#7['!s+5!'T]6L!s+$9!s+$M!s+$Nf0!#:?%:!%}E'!#:?&6O1f4!#9$$4Q1Bfq!#:?&Q7T!#7X%qO1!#7:+6!~`%UO2f1Q7U!sF&f4f2f3f6fzO;!'U9&O3z10!s3$Oi2P3H!s3&P!'gf$!w0$0O4O3i2Q2A!wN%Qi2R2A!'X^$Rf1f0O2n200100001012!s/$00i2S1H!sK$S!'6%$!#Co'u!#Co/[Q6Z!#C;-Q!#Co+lO1Q6!&d356[!#Co1Q!sW,!#Co+!t<&v!t<0nQ6m!s`/R!t<,mO1Q6n!t<6n!t<2R!sW,!ym$!#@q$!#S~,!#@,$iO1Q!#Ay'!tS0|Q6{!sw/S!tS,n!s[&!tS-7Q6!&F6/6xQ6w!se/T!se,oO1Q6x!se%!uz&7!{~%!#As2lO1Q7:O2S7VO!#E3+6!#AR32!#AR1m!#AR+W!#E3E20!zI%XQ2XQ7XQ!#Eu+!#AL4V!#AL2VQ!tk%O2Q!t;3O2S7Yf0!w:,7V!w-474Q73!vG/W!vG+22O1Q74!vG'@Q7>!sM,X!sM,3O1Q7=!&K~$!#IL0Y!#Eq%Z!v|8!&7K-p+025!u|%[!sB&O2S7\O2S7]!wB-:!wB46!wB2!~U+S7!#Xw<_Q7?Q7@!w#7Zf0O2S7_!w&/ZQ!tS%O2Q!s{3!&Ob,7\Q7[!vi/[!vB,!&+L%!#3m'O2S7`O2O3g01kES7a!vV0\!#L|<s!vS28!vS%b!sB&O2S7cO2S7d!vS-=!vS49!vS2t!vS,e!zoG7!tD%f!uJ$fQ1Bfr!tJ%g!vq&S7h!vt0]!zu3]Q!tq%O2S7iQ!tD1S7j!#II%hQ7jQ7;!t2/!#I,,!s;/!wH%gQ7f!zl'!#8A$rO1Q7f!sH/!sZ&!#3B$7c!#HU9!#Go07AQ1u!#GQ'!#Hn:rO3!'um$7k!#G{C6f1Q25!#G%sG!#BoD!'p9,S7l!#Eu<!#EZC!sr%@!s2$GO2S7m!#EeM7l!'sSDk_S7n!#DCU!#EA$mQ7LO3!#DN/O6!#DMY!#D2CLQ2BQ!uw-!'s=H!tx%2A!tx6!#DIS!#D;$!#D3$!#D'<CQ1@f!#4Q%f1f0!#Cy21f!#<D'!s6$2f1O3S7o!~b+f4f!&Xc&g01lCS7!#]v%!#Ct'4f5O!#D@/4!#D@'S7q!#D1Q!#D'2!#CQ'uO!#CQ,:!#4=$rO2!~v$r!sG&O2!s/&f1Q7rf2f4f8f~O:!#C^$!#CW$!#CP$!wS$i!v=$!u+$!#7[$!%qs&!s;'!&E0&!sB&O3!#6^%>!&@&$!#6^,:!%O}$Q15f!tR'!#5C$p+01n!t30!+;|'!$p4%!s;$!%fe,0p+01aQ1Af0!#8G/<!uj%sQ1B!&E\$S7tO2O!#Io$1f4!%sJ$6!sj,`Q1A!&Y--!t6&O1S7uQ1Bfv!sk%!'aj$!t[/<!t[&;!tS%1Bfx!vz%L!#cO&p+02!'y_%6!sN%Q1:!tg+!'x5$!sx/=!sx&!#mv&!#hb$7w!#8o&f!w+'!%\n-2!&%{3!tK,3!'rN$6!sy&!#;y&!tV'!wk$!sq/!&$b4!tm/>!tm%4y!t/%S7xp+025Q1:f3!uW&:Q1:O2S7yg01l`S7zf7!u%/g01mGS7{Q15!s?1!y9,?O1f7!#9z$!sM$8!s>&@!sM1@O1f!'WL$p+02E!%uL$!z$-AO1f9O2S7|Q15f9Q!&1u$!u`%f0!s:'!sP&O2Q7!vN$F!%uF$!sn-BO1f:!zp%!x$$}!sk%S7}f4f:Q!#_0-!+:$$7~!sM+S8!#Pb+Q!s>-!~a'X!s;/S81Q7~!#=;0}O!s:$!sW'81!sT'!$Ea$8!#_30!%s/'~!sv%3!#=Y$Q1!s%2!#^J97DO1S84O2S85!#=u,!sK%uQ1xO3O3S86!#>,%S87!sq&87!#^dK2!s<13Q10f5O2S88f5!+4'+!s2/O4S89!#_D35!s623Q!#^yK!#Zv?AQ2PQ!#Zf+8:!#\+w!#_Y,!%]:$O2S8;Q2B!#?h+Q7QO7S8<!tND8!#>F^JO3S8=!#[q08>!#=:H8;!s^2?O8!#]J_!sw&!+2P$N!tk$!t&+@!#AmC!#AF88>O6S8A!#a:|7!+4~+!#^JE!#A>+S8B!tc,!#b`\!#F/'8C!{@G!v{,L!+5{+7S8D!#B5&!#B9ULi2T4__x!sF%T!#BM%!#3}55f0f!{P$!%YL$;f5!s5%Ff6O2S8GQ7q!#B;%7!#AK$8H!#Ax&!s<'AQ1:f6!#SX$!#A|&6f7!#A|%Q!#BQ,!#:'$f8O2S8IQ1;f8!#9K%!sA+6!#7{$6!s|&7!#;K%!#Be<!#BqB!#_|$T!#B}$!#9Y$=!#O;%j!#Q[$p!%tH$f!#A&,j!#=i&1A!#Ay'EO1f=f3f<fJf9fCp+01JO<!#B{4O2O3i2U1l!w:$Uf0O1Q7|Q7a!#:h+7}Q80Q82Q!#8[&!#8^E!+Ek-xO3S8JO!#or2!#821!#7G53!#7W3!#7GkB!#7G-K!#L#}!|>'8;Q7O!|>-!tAC!#4\[7P!#NG\SQ!#j~0!sM98!#QrEP!#pN-S8L!~x]!~p0B012M!z@:;!~y'MQ1@f6!#J=%Af5!#jW$4!#@|$NO!#N>+!}m'5!~k15!~5%!~k/S8OQ1@f:Q1;f7!#3q$P!~f'!sV%S8Q!~h$!~b%!~Ze!#NY$!#NS&!~D%=!~M6f=!~O-3f<!~KA3!~D,i2V1sn200112V00021112U!s'$!sS$Vi2W3PO!#kT$Wi2X2PB!s2$Xi2Y2HL!s2$Yi2Z2A!x6%Zi2[2PZ!t0$[!#k7$!#O@&u!#4E':!~X$!#GN$?f3!#GN1;!'n9%15f3!#ML'!#Js$1f3Q7;Q!#Md,!#G<,!s;/!tB$7vQ7u!#G,0vO1Q7u!sH/!sZ&!#]B%t!yg4!#5/7!#Fg&84!#BP$R!#]?27EO3Q8J!#~;,!sh1!#G>+EQ!+UE$!#~bP!#F|66O2f6!#Fy,6!#Fy0S!#6XC4Q88!#6XI!#?NU!#Em$!#6o,T!#66O8=!#66M!#DLLA!#DL-!#75C!#D,C!#Bj-!#GvVm!$#[/!#7&h!u`,I!va-O8S8U!#75`i2\4__x!sF%\Q!|E6@Q8F!#ix$!#6q3f1!#6p%8O!#B$+7O2S8VQ!#6U$!#C1$f6O3!so$Q!#BB&f5!#BAK!#6_B\f0p+01c!#ki$y!#4O'>O1f6!#WQ+f5f7f<p+01Cf3!#zS&!#6Q/!#[\&[f0O1!#y}'00211000!s'$i2]2Hi!sL$]!s+$0O4!s\&!#6,$Q!#zc<!sF$S!s+$R!sLC!#6s$!#x3,!#y+0S!#x0+!#5q'!sP%x!sP2T!#ws+O3Q!#u=$!#64$:!sP2W!#t|+O3!%Vd&:!s+$!#xJ$!#tL;!#=B$!%\c$!#sSA!#oE$!#qk+!#sF28!%\1&!#sF4!v7$!$Kz&7=!sg$!t#'!$8=$!t'-!uK'Z!s6$!sq'0121f8!#_g'!sd-n!#b<$!#>j&Z!sX%!t;'!#TO$!&}/,pp+01VO2S8X!u}-0!#I<&ZO2O!$$b$1fl!#_Y'!sf-!%:_%2!u2,!tL$!%YD%O2O!u^+!}H%3p+02<p+02!$o'$C!s1$!y;+!#<c&7!$^3/!#rR%!vZ+0p+029p+028!sS$!t],q!xn$!t]+q!uB/[O2fpO!#39$1fn!#`k'!ta$;p+02:!ta,:!ta46!ta2q!ta5!t\%!sS$!ta&!vt/!v7-ZO2foO8!v9'`!zN-;!ug0!t{&zQ1:f4O6!z#$y!#bn&!tR+!sn'g!ya-!'Jc%!wM%1O!'Jx2p!#y@&O2!v@$!#gl%p!&gk$:f5!ym,!sp-X!sp:7O!'6x'!#gr+7c!t]-Y!um%1!#yK/9O1O1S8Y!tP3E!#Q}$6!sc0Y!sc%7b!t412XQ8YQ!#zp&!t@'2Q1Rp!#k2%!y3+u!xt&!wY&u!y3/_!tP1V!#8M$6!ss09!ss/t!x6&!ss&t!xN0^!#~#%mg!t7&!}I%7{!uH&!s;,3S8ZQ17Q8Z!u5$!sH/v!sH+[!sH$[O1!$&M2a!#40-!#4|0x!tC&S8!$\$-B!#~W3>!#~W1y!{='S8]!#5W>s!#3l,1!#~6,b!#~62bQ8!$[~&!sx3!'ho-B!%A^'S8^Q!$Kx1!&eP%8_!ua8y!ua+`!u/%a!ud&C!ud4?!ud2z!ud,b!tj/S8cO2S8d!uj0!zv+!,%~$8e!uy,S8f!u|0c!u|3cQ!tk%O2S8gQ!t;3hO2S8iQ4NQ8_Q8cf9Q7;Q8e!x6&O2S8j!#Jx+!s>-!tj'X!sS1kQ8e!#K/0xO1Q8e!sW+8k!sT'!#k6%l!#k6/>!#k6&!x{$S8m!#k6,!#J0$!#J++3Q1!#RA%n!#XOc!#eL,!#c_Z!$At83O6Q8C!#};S2N!#};1S8o!#EvI!#a_&6rQ1@f2Q7T!wt,_!+fd$!yP%!#DQ99f0Q7yQ!&yn$f3f9O4!#Cn5!#];$a!#qc/?!z[%p!{E+!yP-!s;/!yP+!s;,S8qQ8p!yP1zO1Q8p!yP,q!sT'!$Qj4@!tH%r!u+&O2!#`$6!#_z3!$QE'!#_l<n!#P&+!s+/4!+}n-!s2/S8sf2!#P}-!#POY!$KtG!#n4&I!yE$S8t!#O}h7I!z82u!su`!$Qa+!'J2$!t&1v!|}[G!#l;F!$LX+8w!v4-7K!$-ra!yq3!#8f-f!#<}&O2Q2kQ38!#_f$2VO2f8!#NaQ!#^6+!#9M$F!$Jh3B!$Jh1!#|:%O2Q7yf!#zz&f4f3f5f@f;O9!~&5!$J94^2Z!s6%!+Xc%7Q8^O1Q7aQ8dQ!#8|%fQ8hQ8jQ8lQ!#7L&!}$9!$[1'!$[:-86!$:>8|Q1}!#[I5!#[M;8sf3Q26O4f1!}+,!$:F~!$:F4!#yq%JO2S8xQ!,'d2!$:NX!so&D!#WK+7!#ivY!u1AD!$9iR!u'F!#<6a!#m\B!#wL%D!#5B4!#;h$O!$:$~!$9]$!$:$,7o!~F'!#v#'!~O%8!~O$!#<f+4!#<f;!~bJ!s+$N!#=2%;!#;/%Q8!$9>%!#;A,!~T%!sC%f2f3f>f9!$9>:8g!$9>2?O!$9>2!'@Y$!#=v&!$9>&D!$9>3@!$9>1{O!$4s,4!t30@O!$9>5A!#?:$!#HH'gf0!$8p'>Q!$8p2f!sg5B!sg&!$8J+~!#>I$!$8J/6Q!$8J5}!sO+!sx0C!sx&!#Y]$!$8A4E!uY/J!$8A<9Q!$8ACD!sq/I!$8A?DO1Q!$85$;!#VH&7yQ!$7},!te$Q!$7x0!s:%!ws+E!$7x9F!sM1F!$7x/K!$7x3G!$7x%8!uH$!$7d%1!&dD'!$7{0!'y]$!#oS$L!$7{3H!$7{0p!&qA&O2S8z!$7~3H!#Cw${!sP/S8|!#EG,!sA0!#EJ,!sY2}Q8{!#EM/!sB&Q8{!s]+8}!sZ-!#K}%~!#EV/!&Wv&p!&]a%2S90!#~[J85Q7k!#;:%S91!sE&91!#oi=!#~[-!s+-7F!$7X:S92f5!$od%!#;dB!$6_D!$5YD!$LyWm!#:'1S93!#9:C!#F]V!$6i&2NO3S94!#:S8!$69F8?!sHD!#F]Z7S!#F]G!$4k,95!u2,!$3B/!$#J|8EQ8GQ38!#~V+9!#g8+!+n]$!#ZE%3F!sG'7Q3FQ3FQ1@f<Q8IO2S98Q1@Q8V!#4\%A!$3&%O2!$2XK!#<&<!$#&9yQ!$2g+2!#Zj%p!%G&+!#7-'0!$#A'G!#;K'K!$2h'>fGf9fIfDO>!#<L4!#`c'!$2b$8y!$2b%!#5O$8zQ8|Q8~Q!#3,O!$2T'S99!#3,&9!#3,H92!,PX0!~cD!$1{~!$1{,8t!#zkM!$?7:u!#F7E!#FNVt!~y~!~y`!#R'/!$2l-!~L~Q!$2g8!|>&S9!'-h$96Q!~A+!~7%1;f7!#?&$5f8f9!~5~7y!#d1$20!$29%!}v1!$29'K!$29%!}vA!}t-!$25>!s+$W!s+$X!s+$Y!s+$!%MP$!$1n1{!#3K'@!$1n,E!$1n3A!$1n1!$S'%p+027!$1n$!#?_'AO1O1S9;!sM+!#A8+!s;0!#A5&!s;-S9<Q9;!#_Y0|O1Q9;!sW+9<!sT'!#_Y$81!$Qu90!$1M;1|!$1M0!sM2R!$R4,x!$1tF!$14-!#U^-8!$1h:!$Q>'!#_pY!$0lQ94!#5#M!#@oE!#4O?;!#Vm/!#3xd!#?&-U!#3Xg\!#3^%!yJ9!$/<+!#3E+!#Sk$7f2O3Q8H!$>e$8!#SQ'f8f7O!%xx$;!$K,&!#>u$f6!#>tQ!$/9C!#3e$f0Q7yp!%ot$!#3S%@!}~+D!$/E,D!$/E%AfBf=f3O=!#3[5!$/DE!sF$!$/>2^!$?I$_1ei2`1n!#4?'1!#4?$_1112`!#4?$i2a1E!s1$ai2b2Eo!s2$bi2c2El!s2$ci2d4H!,Rb&d!s+$D!s+$C!s+$AQ7=f1O!xG%!#4w$!$0:G!sD-!uF3!sF'1!sF5!%Tx+fwO6!$/Z&]p!%SR&!#u1$!$PN&!%O#$m!%b73p!%VH+!y_$!%KP0!%TW+!%Y0/!%YD-!%Y[&O4!$/L'4N!tF&!%PO9p!%Yv-S9=!%PU4Q10Q9=!#86%!%XI$6!s]$f!vn%!xL&!x\&p+01cO4Q1]ffO1fhO6!$?&$!sD$Ai2e2L!$DU$e!%V,%!wk%212ei2f3LZ!#]X$fi2g4LZM!}C%g!x$?212e!sZ'h4LZM!}}%h!sZKi4LZM!y>%i!sZKj4LZM!#3A$j!sZKk4LZM!u~%k!sZC!&_b%!{#+fi2l4LZM!w1%l!se+1!se:!&yc$!se/m4LZM!y'%m!seElf@!se1n4LZM!$48$n!seD!'XE$!se/o4LZM!|T%o!se=!#?K'Q4!%nF&!#_X'Q4!%};&S9!'Cp:!'x&%AQ4cQ4l!'wP,p!'uF:!'th$!#?T$9!'CB21B!'u@$9!'B{-!$%J0f~!$%G1!'dj'S9!'Bx=Q1_!'sr$!u['!~x'1?!tA&A!~y09AQ9!'C0&9!'C0B!sh&!&6+/Q9BQ1]!v0-!sm2Q4{Q4b!vS$aO1Q4h!vl$!%}A5S9CeQ!s&&!x\$f!w{-O!w{5!x6'!wx&4!-6R$Aef1!#O%$!s$,Q4NQ4PQ4Rf3Q4N!+5x&4Qf2Q4kQ!'p-$4uQ4v!vg'!%b>Sf8O1Q4lf8O!%b8$!s/&19!s8'n!s/&!%b+H!su%p!sc'q!s/'r!s/'s!s/%!&VG8!tw@|!tw%|!tw'|!tw'!s8&n!s/&!twJ!su$p!sc'q!s/'r!s/'s!s/%O4O!&9u,1]!,4a$]!#Ga$!s<'^!&+6$^!+#b'!#G|$f0Q4|Q!'iZ9@Q54!t#0<!#9q'A!t&1a!t&'!sB'!t,&pB0121Q55Q!'\$$57Q58!xw\p!&/Z%!'fN$!w%%=!w%'!s8&n!s/&!w%J=!w%%!sc&q!s/'r!s/'s!'gW%4!tz]!s0&O!%j3&!s2%!#>P$!s>&n!s2,5!%j0KB!%j0'!sl&q!s2-r!s2-s!s2+!y@4=!x?+B!x?1b!x?/B!yF-1Q5<Q!'U_9@Q5A!t,0A!t,+F!t,1f!t,/F!yF5BQ!'Gp$5EQ5F!yF`!'7[+GO1O4S9D!'R#'Q!'RC$!yL%!wDOf!wA%!sc'q!s/'r!s/'s!'S0%!yLI!ta$!tp+!y0&G!y0-G!y0RG!y0+G!y0-G!y0-G!y0-G!y08B!x%+G!x%1g!x%/G!y01JQ!'AK9@Q5P!t,0F!t,+K!t,1k!t,/K!y05QQ!'3~$5TQ5U!y0`L!y0+L!v+%m!s2+S9E!'>/%!y3%!wGO!'>e$p!sc'q!s/'r!s/'s!s/%!y3A!tO$!tj-n!s2,!xvML!xv+L!xv-L!xv-L!xv-L!xv8G!wo+L!wo1l!wo/L!xv1YQ!',}9@Q5_!t,0K!t,+P!t,1p!t,/P!xv5`Q!&y$$5cQ5d!xv`Q!xv+Q!xv-!s2%!u4%!s2$S9FQ4nf!wJOf!wG%!sZ&4q!s/'r!s/'s!s/%!xy8!t=$!tX,!xdMQ!xd+Q!xd-Q!xd-Q!xd-Q!xd8L!w]+!,\@0!'/A$!w]'Q!xd1hQ5i!~\'!&n@&Q!xd&!+8i-]fP!t,+U!t,1u!t,/U!xd5lQ!&l|$5oQ5p!xd`V!xd+V!xd-V!xd-!s>&n!s2+S9G!xgK!wJ%f!wG'!s/'r!s/'s!s/%!xg/!t'L!u4+p!tt-q!s2-r!s2-s!s2+!xR4Q!wK+V!wK1v!wK/V!xR1tQ5u!xR'!&a='!xR&w!t,0U!t,+Z!t,1z!t,/Z!xR5xQ!&aY$5{Q5|!xR`[!xR+[!xR-[!xR-[!xR-!s2$S9H!wMN!t/$pf!wJ'!s/'r!s/'s!s/%!xU0!t-U!tw-q!s2-r!s2-s!s2+!xU4V!wN+[!wN1{!wN/[!xU061Q62!xU'!&WK&!s]$@Q6!#J10Z!t,+!&Un-1^p!#Jf&!t0'_!xX465Q!&W&$69Q6:!xX``!xX+`!xX-`!xX-`!xX-!s2$S9I!wPN`!wP+!sc&JQ4qf!wP'!s/'s!s/%!x^0!t4@!sm$!tm-r!s2-s!s2+!xB4[!w;+`!w;4A!w;/`!xE1>Q6?!xE'!&ML&Q!xE&B!t00_!t0+d!t04E!t0/d!xE5CQ!&MI$6GQ6H!xE`e!xE+e!xE-e!xE-e!xE-!s2$S9K!xENe!xE+!so&q!so-LQ4rf!wS'!s/%!xH0!t77!s[$!sv-s!s2+!x34`!w%+e!w%4F!w%/e!x31LQ6M!x3'!&D@&Q!x3&Q!t00d!t0+i!t04J!t0/i!x35RQ!&D[9@Q6d!t40e!t4+jO1O3S9M!t70K!t7/jO1O1S9NO3S9OO2S9P!t@,eQ6fQ4N!yD&6cQ6cO3Q9PQ2R!s7%!%c1$9MQ9Ofg!tj&9!#jE$8Q!&8A$!t6'k!uG%!t%&2R!sQ%O2!tb,fz!#iX$!#iJ9!&Mg%!#d:+!s+$!#iFC!&\b%!s]2!#iIC!&li%!s]2!#iLC!&}d%!s]2!#iOC!'7I%!s]2!#iRT!s+$!#iJT!s+$!#iBT!s+$!#i:T!s+$!#i2?!#4NW4jQ4l!+Yr$4Q4m!s0+gO4Q4n!s5'!#47H!#eD$4p!sk+q!s0+r!s0+s!s0&!#\xTf{O1Q!+V7%4Q!+V#%4Q!+Uo%4Q!+U_%!#LCK!su$p!sc'q!s/'r!s/'!+U4$!#5F47O1Q1]f{!#?l0\!~}'!s?$1O3O2S9QO2S9ReQ9Re!wf,1\!#he%\!sj&9QO2!#iC&4QeQ4QeO4!~2,!xh$!&Ko$!&cn$!+q>$Di2p2t2!sJ$pi2q2s!$\D$q!+}8%fPfbf^f]f0!$Q-%Ai2r3SN!$#c$ri2s2L!s2%si2t2_!&#<$ti2u3H!-Ng%u!z,'1!%+1>d!{2?!sL+c!sLHb!sLCi2v2E!-jZ$v!sREw2En!s2$w!sREx2E!%/5$x!txHa!sLH=!sL%i2y1x!sQ112y!sQ1>!sw7!sL%i2z2SH!wr$zi2{3BF!#za${!s_$!y'&!#5M>!t3+D!#5sASi2|3BL1!s3$|!sY$Y!s+$[!s+$X!s+$Wi2}2H!yF%}i2~2H!t'%~i302HbpB0130i312HW!s2$1i322I2!s2$2i332I1!s2$3i341R!s1$4i352s!sI%5i362s!sI%!#5S$F!s+$G!s+$!tE%I!s+$J!s+$Ko").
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
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#$`#p%1p%2p%3p%4p%5p'2g000nS10Q10g00P0f1f0O2g0043f2O1g007dS11g0000S12g00AQS13f3!sB$9]S14O3g01nGf4f3f2!sf$5g01olS15f4f4f3O3g021Kf5!s3%Q11!t<$230S16f5O1Q16f4O1O3g00LTS17Q!t8$:WS18f6O1!s5%@YS19Q15f7g024OS1:g01?lS1;g000NS1<!s}%60S1=g026NS1>f0Q14O2O1S1?g026kS1@Q!s%$f7g00A4S1AQ1<Q12Q1=Q1>Q18f7O1!s[+Bg028JS1CQ1Cg028gS1DQ1Ag029GS1EQ1Dg01AKS1Fg02:bS1Gf7!v9$DdS1Hg00EBS1IQ!s%$g00EgS1JO1O1S1KO1S1LO1S1MO2Q1HQ!s8%NO2O2Q!s:%D!th%g02<BS1Og02<_S1Pg02=<S1Qg02>[S1Rf7O1O2g02@=S1Sg008>S1T!u=%H!tI$!tA&U!t&%4!ug'SQ!sM/g00oOS1V!sU&O1S1W!th&JO1!sZ'>!sZ+!sC$U!sF$!sZ'S1Xn010!s#$20000!s4?!sh$O2S1Yg02@ZS1ZO2S1[Q1Y!sN-101S1\Q1F!t6'!s%+!ts&O1S1]O1S1^g02B<S1_Q1\Q1^O2!s$%S1`g02B\S1ag02D3S1bg02DSS1cg00VOS1dQ1`!sn%e!vN'L!s6%fO2!vx&F2S1gQ!sG&V!s%C]!tg'h!tr'!s$,S1i!te%jQ1`!u_3kg02FPS1lQ1dQ1kO1g02H1S1mO2!tU$IQS1nO2S1oQ1:Q1;!w[$0!zx+Q1@f6Q!{756!{7-pQ!{2$!ys$AQ!{$$!v|$G!sL%!z6$!zB6Q1OQ1PQ1QQ1Rf6O1O!yU'!s\$!yo86!y;+!yX66!yX/!yKWqQ1ZO2Q1q!vb3r!uE$^Q1_Q1r!xw+S1sO2S1tO1S1u!v'&!~f%Q1tQ1aQ1bQ1c!w=$!sJ$vO1S1wQ!xq'Q1gQ1wQ!x&'xQ1t!tF3yQ!w}&yO1Q!wx%Q!ws%zO3g00:;S1{Q13Q1o!ur&O2i201zpB0120Q17!v<$8!#5g$2Q!#5B%!xW1BQ!yN8|!tJ'|!tJ3}!sf1?Q!u28~!sf'~!sf1O3Q!u&&}!u&+!t}+g01;FS20Q1d!x=$20!u&<!w-%`!w-+f0O1!vz&S2!v}'!s<&iO2S2!tO$!u]323!tu&23!u]224!tA1p!u]825!sf'5!u]:24!wa-11c!ub$1Q17!uS$d!wa$!u]NQ1df7!~S$26!ue+7!ue%26!ua&8!ua89!ty'9!ua3:!ua4!{+'!vh$!vY%!uq4;!sv';!uq;:!xP11g02K2S2!}j%!#3J%!z[$g02KNS2=!s?'f5f!#>}$16gS2>!s=&0O1O2i221s!su$2O6O4Q11!{J/!s{$O3!{`,7!{`/8!#597f8O!#4z'2?!ur'@f8!#5M+2?!#59;!sc$!#59G8!#59,!s\$!#5978O!#59=!sC,!#59US2@O2S2A!#5<$2A!x>3B!#5<+2B!#;5-2C!z=08!z=%D!z=+E!z=&D!z=&FO2Q2C!t,3G!yE'G!z=3H!#3W3!#B-'!#9p,?Q!#=_62I!u+-I!u+0JQ!|#$!{t$2J!s^3K!t]'K!z|;H!z|10Q!zw&G!yk%!#:|$!zr&Gf7f6f1Q10Q!zm&G!zm%!zh5!#;\%!sl$!zh,!y_&!zh'9!zh99!zh-L!vE,9!zh-L!zh<9!zhL9!zh-9!zh&S2M!zk59!zk?9!zkLS2N!zn6O2S2O!zk&O!x,3P!xe-P!xe0Q!zk09!zk%R!zk+S!zk&R!zk&TO2Q2Q!t,3U!y4'U!zk3V!w`0!wL/8!wLDf0!wG5!}K%W!u^&W!tW3X!u^-X!u^0YQ!}/$!||%!{}4Z!u7'Z!{E;V!{E:R!zH%R!{L$!{E&Rf8f7f2!{E-R!{E;!s^%!#5E%!{E+!yj$!{E,:!{E9:!{E-[!vw,:!vw-[!{E<:!{E6S2\!{H9:!{H-:O!#72::!{E?:O!#EE`2]!xb&]!x&3^!xb-^!xb0_!{B0:!{B%`!{B+a!{B&`!{B&bO2Q2_!t,3c!y1'c!{B3d!{B1[!#3h8!wI'!vz7f0O2Q!#30&!~4<e!up&e!ti3f!up-f!up0gQ!}p$!}e%g!s^3h!uI'h!{T;d!{T:!#4U%!#<I$!{T&Tf9f8f3!{T-T!{T;!#=%%!sl$!{T,!y3&!{T';!{T9;!{T-i!w1,;!w1-i!{T<;!{T8j!{T9;O1O2S2k!{=&;!{W<;!{W?;!{Wcl!xe&l!x,3m!xe-m!#Mv+2!zS$o!{Z0;!{Z%p!#M]/2p!#M]%Q2o!t&3q!y1'q!{T3r!{T1i!#3w8!wI'!vz2!vk$f0!vf6f0!va9!s>+!v\Zs!v\&s!uX3t!v\-t!|C0uQ!~q$!~f%u!s^3v!v8'v!|C;r!|C6!#K|$!{F$d!|J$2=!s:'f9f4!|C&!s8%!|C-S2w!|F'!sB%!},$!#4r$3!#L|+;!#L|-<!|F9<!|F-x!w{,<!w{-x!|F<<O!#A;J<!#8q,<!|@<<!|@?<!|@cy!xb&y!x&3z!xb-z!|@-{O2S2|!|@0<!|@%}!|@1}!|@+|!t&3!#Th&2!#Th1S30!|@1!wC-;Q!tI$31!#P@,31!t$232!t$&32!z0:30!z011Q2n!#c4$M7S33f<f<f;f0f7O5!y7&@f<f0O2!tR$f0O2O3g02NbQ18f=!y>&g02ODS3!#P9,!s@&3!yg&!sO'O!w~%8f>!s7&Q1<Q!s^/?!s^+!#^N+f1O1!z+<A!z+LA!z+-A!z+<A!z+?A!z+b35!z+$S36Q35!x%37!z/,37!z/+!tK$5fBQ1@fB!wN'A!wN%S38!}~&C!}~2f3O!#^g'@fCf1O2S39!zs0C!zs$3:!#@i&3;O2S3<Q1gQ3:!#@l$3=O2S3>Q39!tz00S3?!y}'?!{#3@!tX@B!tX%AQ!t<%BQ!t1%CQ3A!t13D!t1'D!{0;@!{0+i232W1pB1123i243hdrpB2124f1!yq,@!yq&S3E!yt/g017AS3FO1Q!w]8G!w]-G!w]038!#6T+C!#6T-D!uz'@fDf!xf$HQ1lf0!u=$S3I!vK+J!sO,C!sO%!#S:&3!#S::3JO!}v2!tR+B!tR7!tI$Q1df!ve'S3LO2S3M!tQ&N!sN'KQ!tg+!t;,N!t;&S3O!#36+<!uj-!tE'!#:@&CfBf=Q!#:$$S3P!#:'+B!sS%CO1O3S3Q!u+,D!u+/E!v/,Ef3O2S3R!u5&E!u5+S!v]+T!w-/!sT$U!u;7T!vP2g01VTS3V!vE%!ux0!v9$W!sf'3Og02OgS3XfDQ3MQ!s@$g02QQS3YfDQ3H!s[%Q3Lf1!#=&%3LO2!#FR$g00TmS3Z!x=$HO1S3[O1S3\O2!zR&3ZQ3LO1Q3\O3S3]eQ3]e!sa'19IS3^Q!sY%_!sY,^!sY&_O3S3`eQ3`eO9O5!#Gl&!#m[,!{8$!#64:!x{$!#64GD!#64,!s\$!#647DO!#64=!sC,!#64Ya!#=:$3a!}R3b!}R-b!#=:+3c!vO'f2Q3cO3S3deQ3dg02S9S3e!vCJE!vCLE!vC-E!vC<E!vC?E!vCcf!vC&f!vC3g!v7$!{s$4Q3g!s1+1^O2S3h!s4'_!v4JG!v4LG!v4-G!v4<G!v4?G!v4ci!#<_%jQ3i!v71!yE&pB1000!s+%!}k%flS3kg00a0S3lO1g00gLS3mQ!s3&hhQ12!#:e$ng00iFS3oQ1!$&T$idS3pg00jHS3q!s;'k3S3rg00kRS3sQ3sg00l2S3tg00m6S3uQ!sQ&Q3rQ!sG$Q!sB%ZS3v!t`%nE!v0$JO2S3wg013Dg012=S3x!s>$4O2O4g0104S3yO7S3zg0118S3{Q3sO1Q!t19Q!t+&11ZS3|Q12Q!s+&wQ!s~&!wV%O2S3}O3Q3}O3S3~g00nhS40!sK'WO2S41O4Q3yO7O8g015S!t=,tO2S42g0165f0f!#5o$<Q3FO!}V%<g017af0f2O2Q3FO3dg018M!uL%f1O3O4S43i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128!sr$!~i$0!#><$44!{X$AQ1Af1!u[,!ue-45!uM$!y0+128f0Q13fGO1fCO2i297__arith!t@$9i2:6__sat3!s6$:i2;7heq_!#?m&;!#w6&:Q1;g01>JS46g02SjS47Q46Q47fDg02UPS48!xa%ICS49!#68$3fDO1g02VhS4:Q1bf!}&%O1O4O2S4!#Ws$3Q4;O!uE-O2S4<Q!st$Q49Q4<!sp$!s-%4:Q1gf!uh%hO1S4=!st,>!st'>!st1!#:v$1nO2!}H&S4?eQ4?eQ3OeO4!#=q%f0O6i2<1H!um$<Q1dQ3AO1S4@g02X>S4A!#D0%4BO6!sD$9O1S4CQ4A!#E{%4DO6!#FR9!#4E$!#Ee64E!#Al%4!#>d&!tz&S4F!sk9!#EG54!#pL&4!#pL1!#?/'4F!ur&O2e!ys$!x]%4i2=1!s7%=f0!$6<$KQ3!tY$!#E=/QIS4H!#E=94!#ps,4I!#E=:Q3<O1S4J!#EA6Q1@Q3H!#IY/DO1O1S4K!#IY&4!x2$gQ4K!#IV$4MO2S4N!#Aj+S4O!sv1KQ!sZ$!sO%P!v?'P!v?;OO!#BH0S4!#Co&4CQ4Q!#GU0!s6-Q3BO1S4R!uN54N!z8,S4S!s<'P!#Cn54S!tL4T!tL'@Q!s2+!#Eb%4TQ3PQ!#E_E!u~$R!vv0E!vv%U!vv+V!vv&U!vv&WO2Q!#E~+4X!ss1UQ!sW$!sL%!u=5X!u=2!wu$2Q33fE!tZ/f0!tM+YO2S4Z!t&'!s4$[Q1gf0!t]&\!sc%3R!sF%f2O5!#U4$!sw$4ZQ4\O2!s1$[!s1$O3Q!#GD$F!u/01@fFf4O2!tN&!$+:'4]!uu$f!$+5%4^O2S4_!#I-%F!yB&S4`O2S4a!v1&b!t$3E!t$$!sq$!sg%cQ!sX%d!v=2b!#4/'eQ3XfFQ4aQ!sK$Q3YfFQ4_Q!sa$Q4`f!#^f&4`!#Hb&Q!#H]$4_O1S4fO1S4gO!#H],4`O1Q4gO3S4heQ4h!#H]%Q3^Q!sT%i!sT,^!sT&iO3S4jeQ4j!#HX/c!us&O1S4k!s\'f1Q4kO3S4leQ4l!#I'5!~~%!#@;4S4!#f?,4!#f?,4n!t&+5Q4nO3S4oeQ4oQ!#Fd-!s|$!#CV:!sB$!#CVGH!#CV,!s\$!#CV7!#}j&!#CV7!sC,!#CVX4p!#Fd$4p!v>3q!#Fd-4qO2Q!#FY7!v%@J!v%LJ!v%-J!v%<J!v%?J!v%cr!v%&r!#FVFQ3kQ3lO1Q!#FG%Q3nQ!#F6%Q3p!#DN8zQ!#DpFQ!#Dk/!s+/~Q!#Dg'!s'-40Q!#D^,Q42Q4!#<6$5!#CT$!#CK$!#CC+!#C6,!s%&45!#C=6!s09!#CN7JO1fFO2!#CC&>!#CC$4!s6$>!#C8$i2?5heq_a!s5$?!#CG-!#C7$!s+AfF!#BZ'!#5X$3!s,$!#CF$4!#CF/s!#BP&sO!#CF1t!#CF,t!sk$!s-%!#CF$4Q!#C>-u!sl'u!sl3v!sl-v!sl&v!tZ'Q4]!t[0w!sm'w!sm3x!sm-x!sm&x!t['Q4]!t\0y!sm'y!sm3z!sm-z!sm&z!t\,^!t\0{!sm'{!sm3|!sm-|!sm&|!t\,^!t\0}!sm'}!sm1!#8f$!#FR/~eQ!s&$eeO4i2@2W!zY%@i2A1!xy%A!#Fi,!#Fd%4@Q4BO6Q4RQ4AQ!#cc%!#F^%CO1!s;$!#cp$O6Q4CQ4DO6Q4J!s>$9!sS/>!sS&<!sS'!#G/9!#8t$!#G/550!#C%%50O!#G/051!sk9!#G/55!#mZ&5!#mZ:51O!#G/9B1n!s7$Bf0O1i2C1bi2D1rn10212C12D01021112=1112Bf2O1!sa$C!s+$D!s+$!ss&Q!#ti$!w--!#~B$!s7/Rf8!s71Gf7!s718f6!s71dQ1@f5!#<c/!#nP$5O!#uJ&!#8n;!sI$!#8nG5!#8n,!s\$!#8n75O!#8n=!sC,!#8nX53!#8n$53!#;q154!#?1+54!#?1+55O2S56O1S57Q4Af5Q55!zD%vQ4Af6Q1s!s5%8Q!sL%8g02YiS59!sQ-uQ59!sQ-!z~$6Q1z!z<31>Q58!$NP056!#H3+57O1S5:!#vO/5:!#vO&56!uI3!$Fg&5!$Fg:1z!zq,!te'g02[XS5<f6O1Q5<!w{$!{I+!s<$!sZ,i2E2E!zd%Ei2F2W0!s2$Fi2G2Hp!{Z$Gi2H2I!#Vu$Hi2I1D!s1$Ii2J2s!#IB$Ji2K2s!sI%Ko").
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
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#$%kp%1p%2p%3p'2g000nS10Q10g00P0f1f0O2g0043f2O1g007dS11g0000S12g00AQS13f3!sB$9]S14O3g01nGf4f3f2!sf$5g01olS15f4f4f3O3g021Kf5!s3%Q11!t<$230S16f5O1Q16f4O1O3g00LTS17Q!t8$8>S18g02]5S19Q!s%4g01?lS1:f6g02FPS1;g00VOS1<f6O1g02^TS1=O2S1>O2S1?g00DdS1@g00oOS1AQ!s%'g00EgS1BO1!s$'S1CO2S1DQ1@!sI,BS1E!s4$E!s%'!sX$S1FO1S1G!sd/HO2S1I!sd$GO1S1JO2S1KQ14O2S1L!s-&M!s-&N!s-&OO1S1P!uq%@YS1QQ15f7g024OS1RQ!uy7!s%-:f7Q1;Q1<f7O1Q1=O2O2S1SQ1CO2Q1HO2Q1JO2!t9$!s'7S1Tg000NS1U!tP$26NS1Vf0!ux'F!uO%WO2S1X!s;$!uv,YQ!s['<BS1Zg02<_S1[g02=<S1\g02>[S1]Q1TO1O2S1^g02@=S1_f0Q1YO2S1`O2!sz$!vh$aQ14n010!s#$20000!s401O2g02`2S1b!s0$IQS1cO2S1dQ!vD0O!uN&e!tl%Q1VQ18Q1eO1S1fQ1WO2Q!u0'Q1ZQ1[Q1\Q1]!sH&gO2S1hQ1_Q1f!ts$O2Q!thFQ1bO2Q!t^%i!{6$:;S1jQ13Q1dO1!vW'A!v],!va%kO2O2i201zpB0120S1lQ!{m$!u&$NO1S1mQ!s:0MO1S1n!s:1LO1S1o!s:1KO1S1p!s:1IO1S1q!s:1DO1S1r!s:1?O1S1s!s:1!z;:5!z;&5!z;&S1tO2S1u!z>$S1v!zA$S1w!zD$S1x!wc&y!s-&z!s-&{!s-&|O1S1}!tB$!{m%!xJ-T!x?1SO1S1~!x?$S20!xB1^!x/$~!y|%21!x2T22!tF-!y_+X!t31hQ!z~%!t$OO3Q!y+%22O1Q!xm%!xh&23!w4-{O1S24Q!s:0zO1S25!s:1yO1S26!s:1xO1S27!s:1wO1S28!s:1vO1S29!s:1uO1S2:!s:-]Q1OO1S2;!wZA!wG3[Q1\f0O2S2<Q!wFH0!wF1=!wF7VQ1s!x^&>!wQ4_!sC$!x^$?!w\]=!w\4@!v$-NO1S2AQ!s:0MO1S2B!s:1LO1S2C!s:1KO1S2D!s:1IO1S2E!s:1DO1S2F!s:1?O1S2G!s:1|O1S2H!w\U!sc$SO1O2S2I!wbXJ!wb6!wW22<Q!wLH0!wL9J!wL4K!up-!|&$LQ!s:0!|&$M!s:1!|&$N!s:1!|&$O!s:1!|&$P!s:1!|&$Q!s:1!|&$R!s:-8f6O1!wHA!#3:12I!#3:H!w82S!w8E!xJ%2GO2S2T!wC`S!wC2!ud,5!udDVQ18!#?n$!}\$U!us4_!sG+!}`$V!v&UW!#7@D2T!w+V!uw,W!uw:]!x]E!uh3<Q!uYWX!#5S9!z-&!vy$Y!uh4_!sG+!vy$Z!uw]X!uw<5!uwR!#3x&f7O1O2!v'JS2[!v-1\!{e7Y!w04!uh^\!uh2g02K2S2]g01;FS2^Q!#Jz$!#@w%g02KNS2_Q!s?&f5f!#M^$16gS2`!s=&0O1O2i211s!sz$1O6O4Q11!sD&!vh$!s{$O3Q17!s<&7O!sF%!v~$8Q!#ItF8!#B_%8O!#It&!#IqJ!yp08!yp&!x,98!#8~$a!y|&8!y|&!w7SS2b!uJH7Q1;f0!uES!yM1!xK,b!xK+i221c!wT$2Q2]!u[$!#4<%!|H%2_!s:'f6f1Q10Q2`!s8&!x<$!x711!#8Q+!sl$O!#B#+!v@%!|7'9!ukH9!x7&9!x7&S2!vP$d!#Gp$2e!#Gp$2f!#Gp$2g!#GX$2h!s-&i!s-&j!s-&k!s-&l!xU09!xU@9!}\$!xR%9!xRNS2mO2S2n!wD$S2o!x[&p!{#J!u_%q!u_&r!u_&s!u_&t!u?&u!s-&v!s-&w!s-&!#Jq%2y!#8[9a!#8[_pO1S2z!yV$S2{!#5h'!yT&!|$$!#56%!yT']f8f7f2!yT-]!yT;!s^%!|n&!#HA+!wB%!yT':!vdH:!yT&:!yT+|O!~hY:!y9&S2}!y<9:!y<-:!y<&S2~!w&SS30!{~J!uAV!u222<Q!toU!xs+30O!#8m21VT!~8%!{K/2yQ!{o$31!{o%3!sn+2{g02Ogf9Q2oQ!s=$g02aPS33f9Q2nQ!sX$Q!s4%l!sn%!s4&kQ!{G$!s4&jQ!{]$!s4&iQ!{s$!s4&hQ!|1$!s4&gQ!|G$!s4&fQ!|]$!s4&eQ!|s$!s4&dQ!}1$g02QQf9f9!}G$Q2cf4Q!#:j$2cO2!zZ%g00TmS34!#4U%O1S35!w$$1Q12f0Q!s@%:O1O1O3!|8'!{j$35O2Q34Q2cO1g02c8!#5@-O6!t,'19IS36!t,-7!t,06!t,<7O2Q36!t,'df!t,1O9O5!s$7!}$'3Q2oO1S38!s4$jf0!x\$!#KB%39!us+A4S3:!sU$nO1S3;Q1@!#Zl$2Q!sL'Q!sG&lO1S3<!sG-!t$$Q3:!#_A%!s;$S3=!t8-!sg1kO1S3>!sg6Q3=!sh/?!sh<jO1S3@!sh8?!sh/A!sh<iO1S3B!sh8A!sh/C!sh<hO1S3D!sh8C!sh/E!sh<gO1S3F!sh8E!sh/G!sh<fO1S3H!sh8G!sh/I!sh<eO1S3J!sh8I!sh/K!sh<dO1S3L!sh8K!sh/M!sh513!#8^'!sW%M!sm/!sT-2g00flg00a0S3NO1g00gLQ!s0&hhQ12f1O2g00iFQ1!#lR$idg00jHS3O!s8'k3S3Pg00kRS3QQ3Qg00l2S3Rg00m6S3SQ!sQ&Q3PQ!sG$Q!sB%ZS3T!tQ%nE!tz$BO2S3Ug013Dg012=S3V!s>$4O2O4g0104S3WO7g0118Q3QO1Q!t'9Q!s~&11ZS3X!vq$!s+YUQ!tP&!w4,YO3Q!s'Og00nh!sm'kO2O4Q3WO7O8g015!u4-RO2g0165f0f2Q2`Q1Ug017AS3ZO!#4|$!s6$af0f2O2Q3ZO3dg018M!v?%f1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!x{$6!so$!#64%14!#:g$3:!s%>f1!yk/!s0}!zm$1000pB1126f0Q13f:O1f6O2i277__arith!uJ$7Q3Lg02fUf9Q2cO2O6Q3Jg02h@S3[Q!#G?%O6Q3HQ3[Q!#GG%O6Q3F!s6$!#GO$O6Q3D!s6$!#GW$O6Q3B!s6$h!s6+@!s6$i!s6+>!s6$j!s6+<!s6$k!s6+;!s6$lQ2m!s6%8!s6$!#F|$O6Q2zg02ikQ!#G-%!#Cw$]f8O1f0O6i281H!uV$8!#JV%f0O6!s7'<f6!s702Rg02kXS3\f5Q1t!t-%GQ3\f6Q1>!s5%:g02mDS3]!sI,1sQ3]!sI-Qg02nmS3^Q!#k`%O6Q2PQ3^Q!#kh%O6Q2O!s6$w!vU'2N!s6$x!um'2M!s6$y!s6+L!s6$z!s6+H!s6${!s6'1]Q19Q1|!s6$S3_O1S3`!sI$|!sY+F!s6$?!ta+E!s6$D!ta+D!s6$I!ta+C!s6$K!sf+B!s6$L!s6+A!s6$M!s6+;!s6$N!ta+g!s6$O!sF+9g030YS3a!v6/8Q3a!v6/7!s6$!v6,6!s6$!v6,5!s6$!v6,4!s6$!v6+1}!s6$!v6,8Q!v'%b!s>$!v'+1r!s6$!v'+1q!s6$!v'+1p!s6$!v'+1o!s6$!v'+1n!s6$!v'+1m!s6$!v'+1P!s6$!v',f!s6$!v'+!#K4$6Q1i!#FP+3_!#J9+3b!#PH:3`O2Q1_!sH$!#v0U!#H6'1i!#H6'e!t]'g032BS3cf6O1Q3cf5!#M@$!#Hf$!s<$!sZ,i292EC!|H$9i2:2W0!s2$:i2;2HppB012;i2<2I!#5|$<i2=1D!s1$=i2>2s!#<8$>i2?2s!sI%?o").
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
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "##EQp%1p%2p'2g000nS10g0043S11f0O1g00LTS1!sB$0S13g00:WS14f1O1Q13Q11g024OS15g01?lS16g000NS17Q10g0260S18g026NS19f0g009]S1:O2O1g026kS1;Q!s%$f2g00A4S1<Q17!t$$8Q19Q14f2O1Q!sX%S1=g028JS1>Q1>g028gS1?Q1<g029GS1@Q1?g01AKS1Ag02:bS1Bf!t8$0DdS1Cg00EBS1DQ!s%$g00EgS1EO1O1S1FO1S1GO1S1HO2Q1CQ!s8%IO2O2Q!s:%?!th%g02<BS1Jg02<_S1Kg02=<S1Lg02>[S1Mf2O1O2g02@=S1Ng008>S1O!u=%C!tI$!tA&P!t&%:!ug'NQ!sM/g00oOS1Q!sU&O1S1R!th&EO1!sZ'9!sZ+!sC$P!sF$!sZ'S1Sn010!s#$20000!s4?!sh$O2S1Tg02@ZS1UO2S1VQ1T!sN-101S1WQ1A!t6'!s%+!ts&O1S1XO1S1Yg02B<S1ZQ1WQ1YO2!s$%S1[g02B\S1\g02D3S1]g02DSS1^g00VOS1_Q1[!sn%`!vN'G!s6%aO!vx'F2S1bQ!sG&Q!s%CX!ti'!s$3S1c!wI%[!uY3dg02FPS1eQ1_Q1d!zk$H1S1fO2!tO$IQS1gO2O1i201zpB0120Q12g01;FS1hQ1_!|/%hQ11Q15Q16!ww$0Q1=!{U%Q1[Q1\Q1]Q1^f0O1Q!uT'Q1b!s9+!tl;iQ!tg&iO1Q!tb%Q!t]'11c!t]$1g033`!tG-!|]'1!|]-j!t[';f1Q!}0,jQ!|o$!{X$<Q!|e$!xa$B!sc%!{s$!|#6Q1JQ1KQ1LQ1Mf1!uC%!{:$!s\$!{T81!zx+!{=61!{=/!{0WkQ1UO2Q1k!v_3l!uE$YQ1ZQ1l!z\+S1mO2S1n!w_+!x5&O1S1o!wg1o!wc+n!t&3p!wc'p!wc/!vs$7!s%$1!w[+f0!wF,3!wF+f0!wE<3!wEL3!wE-3!wE<3!wE?3!wEcq!wE$S1rQ1q!vD3s!wH-s!~~0t!wE03!wE%u!wE&S1v!wH&u!wH$S1wO2Q1t!t,3x!wK'x!wK+O1f0Q12!}J$_!#9j&!w#$V!tZ-V!x|-yO2S1z!t]02!t]%{!t]+|O2S1}O1S1~!~L'6!xC3r!t--r!ub-Q!uC%!u8$ef0!tv$S20O2O1!}y%S21!u$-zO1S22Q!s:-f2O1Q!~H$5HS23!tC$}!v<${!v<%24O2S25!v'%!#8u$!t2$6!si$3g00TmS27!uP+!s:%:;Q1:f0O2!#5-$S28g036nf2f1O2Q27Q26O1g02c8!s|/O6S29!s~'19IS2:!s~,28g00[I!si':!si'df!si3;g038NS2<Q1}Q24Q2<Q1zQ1|Q2<f2Q1yf1O3!s$$5Q22g02X>S2=!s@$O2O6Q1~Q2=!sX%!s6%_Q25O1!s;$}Q24!s;%!v^/!w|-!wv&q!wv-q!wv/!wb/Q!w6$!yX&T!sX-T!yX,2>O2S2?Q26Q29Q2;!u:%2>!u:$5!tj$?!tj$!s<$O2O6i221bn0112201!{3%pB2122O3!xr$nO1S2@Q2=f1Q1m!uC%4!s=&Ag02Yi!s?-!#9p18Q19Q2A!#8K%!zc'!#5D,2@O1S2B!#5@/2B!#5@;2C!|s&2CO!#9}1e!#DF$[X!#6=$ei231I!vV$3i241s!s1$4o").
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
    ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#-@zp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g000nS10Q10g0000S11g03:8S12p,2c0p,3s01f2O3Q!s8/2f2O3g00P0S13f4f3O2S14g0043S15f5O1Q!s,%g007dS16Q11g00AQS17f7!s=$9]S18!sk$C2S19Q!sJ$f6Q18O3S1:!s6'g00DdS1;g00EBS1<Q1<g00EgS1=O1O1S1>O1S1?O3O2!sY%g03;RS1@f9O1g03=2S1AO3!sB'0TmS1Bg00VOS1Cf:O1O1!tA$pB1000f7!u]01f:!tp$@YS1Dg03>US1E!sE$f;!t>$g00QNS1FQ!s%&1Q11O2!s'&!s<+Fg01LRS1Gg01MeS1HQ1GO!sI$!s0?O2S1Ig03?oS1Jf;O1Q1J!td%O1O3Q1D!uJ$HQ11!u_$AIS1KQ10!s9/fS1Lf<f:O2S1MO3Q!sG0Q1Lf;!sB%NO3!sx$g03CFS1Og03DcS1P!sT0MO3S1QQ!s<2NO3S1RO2!t^$5Q1Q!xi$Q1R!u9%O2f0Q!vR'=!wj&IQ1Jf>!uG2f;!yx2>!u[&!sc&?O2S1S!sf,?!sf,2!v/5!ua5A!sh%T!u}7@!sB%U!u}&Q1O!u]3TO3S1V!s<3UO3S1W!us,V!us&W!us6AO2S1X!u6,B!u62f6!sQ+D!sx$g03E@S1YfE!x;$FZS1Z!sF%E!t@&!ud>FfDO2S1[!ud7E!sB%\!ud=[O3S1]!s<3\O3S1^!ud,]!ud&^!ud/YfGO1!u4%H6S1_fH!u4$ISS1`fHO1Q!u;'I!u;EJfHO2S1a!u;7I!sB%b!u;=aO3S1c!s<3bO3S1d!u;,c!u;&d!u;'!~g&0Q1_fJO1Q1`fK!u,-LO2g021KS1efMfLfH!#3b%0g0230S1ffMO1Q1ffLO1O3g02K2S1gg01;FS1hQ1CfNO1Q1CfMO1g02KNS1iQ!s?&fMf!#7/$16gS1j!s=&0O1O2i201spB0120S1kO6O4!tD$h!sp&!s~&O3g00LTS1l!sA&OO1!s0$!w-=g000NS1mQ1F!s<-O2S1ng02<BS1oQ1og0260S1pg026NS1qQ1BQ1CfP!#6=&2O1Q1pQ1qg01ZJS1rfP!s?+O2g03JoS1s!sI%fNg03KMS1tO2O1S1u!s=%Q1@!s[%A!s=%vO2!#6C%0g03LhS1wQ1ng03NIS1xfPfNO2Q1mQ1n!tn$3OlS1yf0g03QOS1zO2Q!s5&S0S1{O2S1|O2S1}g01iFS1~!y+0m!s4$qg019IS20Q1C!s:'oQ1|!sp'TQS2!y<$g024OS22f!t}%f1n010!s#$20000S23!v7+g03V2S24Q23g00ebS25Q1=O1O2Q23!s]1g03WW!#:`$X9O2S26O4S27!u['!tR%YNS28O2S29!s>'qQ!u#$g00NOS2:!uC+fPg03ZoS2;!tT$\OS2<Q23O1S2=!sK'p!sN']gS2>!x5%!se/_?S2?!w-&0!wk$rg03`\S2@g03b:S2A!uO$118S2B!vk&8Q18O4S2CO1S2D!u~,cYS2Eg03e:S2Fg03f`S2GQ2D!sF$!s'-2D!vm3HQ2C!s:-100!v[1100!sY01O1S2I!wJ+Q!x\124Q2IQ!wN-!|\$!sI1IQ!uE&O4!t601!sO33!sO,S2J!tb<101S2Ki211xi226bstaten200112100012112012!tz2fP!t,/L!t,1S2!#=j5!{w&!s%$!|e%Bf0!}[2Q1r!~x%!}V&Q1sQ!}=/O!}=+!}:,Q!}5$Q1xfO!}0$2K!u4FO!vd:0S2N!#7_;2MO3S2!s<4NO3S2P!#7_'2!ts$5Q2P!#7_&i231cpB0123Q1gQ11!u]+r!#6r$i!s:'fNf1!t&$j!s8&0O1O2!#6\$!#6Y'!s^,!sl$O3Q1l!s<&PO1!s0$!#:\>!wN6Q1CfQ!#60,S2Q!wV,Q!wV3!}Q$OQ!#5|%2R!we,Q!we0S2S!wh3QfO!#5r+}Q!#3I'!#3:3Q!#35-QQ2;O2Q!~{2QQ!~v3QQ!~q$!}KYT!}K?T!}KBT!}K<!}0CU!zkFQ!|y/V!zn3W!|y@!x8'f0!xJ+X!x6%2RQ!#:i-!wk,P!wk$!th:!~I5Y!|>=WO3S2Z!s<3YO3S2[!|>,Z!|>&[!|>,41z!{[$4!|>'!#<p%!~`&i!s:'fOf2!|>-@!|>/S2\!|A/!sa&!so$!|A,!zr&!|AYR!#?K3Q1rfR!|>-S2]!|A,P!|A+^!|A,R!|A2_!wT3RfP!|AVR!|A8R!|A4R!|A_`!|A?`!|AB`!|A\a!|AFR!#8-<b!|>=!wt%!we'f0!#Cy&2c!|67Q!w`$!t]:!}^5d!|6=bO3S2e!s<3dO3S2f!|6,e!|6&f!|6'!|1&2S!u8$jQ1mf0O2S2g!{1$mQ2_f0O3!sC$!s6$!{$5T!{$8TO!#8@6R!z}&!zz,T!zz0!t:%!|UCf1!ve3UfS!{GVU!{G8U!{G4U!{G_h!{G?h!{GBh!{G\i!{GFU!{G=j!{G9!w@5T!w@$!t=H!#;#,S2k!t@3l!{A=jO3S2m!s<3lO3S2n!{A,m!{A&n!#8Q+55HcondpB1125f1!{%<S!{%8S!{%8Q!{%4S!{%0S2og017AS2p!#SC%1!{N-3S2qg01hjS2r!s@$!tN$U!tN%!to12X!tY,V!tY8T!tY4V!tY-S2sO2Q2pO3!~B%f1Q18fKf0O1O6!v%78!#=t't!tH,U!tH8S!tH4U!u{0!tE$Q!uY&!u5&!uT2tQ!#?'&!},'!#:x&!#Hz,W!s|5!uC&0Q18g03hCfVf:f1O3!uJ22tQ2tO2S2vQ!u~+!t_'!s~&!t_-2v!tW,V!tW+wQ!#7[%!tF1Af2!t;/!sb%!u+,A!u~8m!sK$wg01QIS2x!#4\%6Q1mf0!sL$i261b!t3$6f0Q2xg03iaQ2w!wt-2x!sv/2x!si$mp-0f0g01lCS2yg00_PS2zn01126!#46%0i271e!t&$7g03jAS2{Q2pf0O6S2|Q2yg03j]S2}Q2yf0O2i281HpB2128!s+$5!s+5i292Ef!sy$9g007KS2~Q2qO1S30eQ30!w1'7!y/%!w1%1!#Do$3S31!vl&MQ17!|%%i!sU'fTf7!~F$!#Bm$7!#L,16!|a'!s^&8!xE/!y~&2~!t=,AO3O1!{g,!zg&!#D'&VfUf8Q2\!t#$!s]'!{5-3O1g03k<fW!sQ$TfSfRfQ!#Db&1!s%+g00`PS32g00a0S33g00a\S34g00bHS35!sI%dX!s-%eA!tt$!#8H&g00c1S3!#l1%cZS37g00d9S38!y\$3S39Q!sE$Q38O!#nY$f@S3:O2S3;Q32Q33Q!s/[g00flQ33O1O3S3<O3!s$/g00gLS3=!sF$g00glS3>!tV$>!t{%hhS3?Q11f3O2f4g00hJS3@!#83%f!sN&Q!sI%4O2f2Q!sD+O4S3Ag00iFS3!#8e$g00idS3Cg00jHS3D!s;'k3S3Eg00kRS3FQ3Fg00l2S3Gg01k_S3HQ!sQ&Q3EQ!sG$Q3Gg00m6S3I!sB;ZS3J!u9%nES3K!s1%oOS3L!w[+13DS3MQ!sC$Q1>O2O4g0104S3NO7S3OO6S3PQ2BQ3FO1Q3C!t97!s=<O!s_,!tr8Q!tm$!tK&3LQ1<!tf%1S3QO2Q3Mg012=S3R!tk$8O2S3SO4Q3NO7O8S3T!tfBg012`!tF9!t]E1=O2S3UQ3MQ!tC+S3V!saB!sV%!t~%?O2!s^+WO7S3X!t~'g00lR!tgVSg00nhS3YQ3U!t%&!t^EY!t^';Q3QO1S3Z!tf+O7O8O8O8g015S!sm,GO2S3[g0165f0f2!#GW$Q2pO!#rY$mg017af0f!#8I&dg018M!wj%f1O3O4S3\i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x!#4s$=i2>4__x!#5g$>i2?4__x!#:;$?i2@4__x4!s4$@S3]Q!#4Q,!#5i%!#{4$2y!#lw$!s;&2f3O3S3^!s5&5Q!#y&+Q!#z['2!#6k$!s3+!#z4%Dg00:;S3_Q18f3O2Q3_f3Q!vi$!#n+%!s+212=!s+$>!s+$?!s+$@S3`f0!#AD%X!#AD$AQ1@fXO1fVf3fNfOO7i2A7__arith!v9$AO;!#JK&w!#F+&wQ1xfWfUO2S3!#pi,!s=$V!s=%!#pd+3!#E&&wQ3aO3S3c!s7-bO3S3!#pZ+3!#pZ%3!#pZ'!tJ9XfVO2S3e!tJ2W!s=%f!tJ8eO3S3g!s7-fO3S3h!tJ,g!tJ&h!#?=%!#M9?!#Ho0YfW!#M1UY!#M17Y!#M13Y!#M1]3i!#M1=3i!#M1@3i!#M1Z3j!#Kr6S3k!#La4!vh1X!vh$!se;!#L-<3kO3S3!#L-23lO3S3!#L-+3!#L-%3!#L-'f0!yu6ZfXO2!yr2Y!s:%!yo51xf[fY!#?%$o!s=0Z!s='p!tO,o!tO&p!y{-!ss1\fZ!s\%q!t22!s=&r!ss,q!ss&r!#JW$!znM]f[!znV]!zn8]!zn4]!zn_s!zn?s!znBs!zn\t!z/9u!znC\!vh$!se;v!zn=uO3S3w!s<3vO3S3x!xP,w!xP&x!zn/!yF1^f\!zk%!s:-]!s:%!sn+!sB/_f]!sB$1!s?3^!s?'!s]8`f^!s]9_!s?,!z?Maf_!z?Va!z?8a!z?4a!z?_y!z??y!z?By!z?\z!yX9{!z?C`!vh$!se;|!z?={O3S3}!s<3|O3S3~!z?,}!z?&~!z?/!xo1bf`!y09bfa!s?%g03lcS40g03nBS41g03ofS42g041FS43g042fS44g044ES45g045kS46g047OS47O1g0491S48Q!s3&:TS49!s3'<8S4:!s3$!$;~,p,3HC0fdfbfaf\f?Q3]Q!#A6,e!#A6,eO1fcf@f[f\O7!#A'%B!uw$mp-!$'[$08>S4;fd!y0'41fdfb!{%$!sI'2>[S4<fdO1g02=<S4=O2g04=\S4>Q44!sV$3!sV+Q!sQ'4?9S4?!sQ$@OS4@!sQ2g02<_S4AQ!tL';Q!#MU&1S4BO2Q42!tY&43!s/%!{900!s4Mg04AkS4C!$3l$dfbQ1x!sx%O4!y#&!u3+;fe!v%-efc!v%-Q4<!sD$4=O2Q!ur%efc!ur2!sG$?O2Q!uh%!sG/!uc%!sG$!uV&!t-%43!s/%!uV[Q!uQ'efcQ1x!ss%O4!#4eNffd!#4eUf!#4e7f!#4e3f!#4e]4D!#4e=4D!#4e@4D!#4eZ4E!#3~74F!#4eBe!vh$!se;G!#4e;4FO3S4H!s<3GO3S4!$=f&5Q4H!#4<$4I!#4e-!z|-g!z|-gfe!z|2g!z|1gfe!z|2g!z|1!sG/!z|%g!z|-!t-%43!s/%!z|dhffQ1xfhff!z|$40Q41Q42Q43Q44Q45Q46Q47O1Q!#6+%Q!#6#%Q!#5z32!#5z%hfgfefCfB!#5z1j!#5z,jO1fhfEf`fa!#5z8Q4;fh!vt-hfg!vt2h!vt1hfg!vt2h!vt1!sG/!vt%h!vt-!t-%43!s/%!vtfg!vt%g!#5E8i!uQ-ifh!uQ2i!uQ1ifh!uQ2i!uQ1!sG/!uQ%i!uQ-!t-%43!s/%!uQdifhQ1x!ss%!#5EPkfi!#5EUk!#5E7k!#5E3k!#5E^J!#5E>J!#5EAJ!#5E[!$9i7S4L!#5EBj!vh$!se;M!#5E<LO3S4N!s<3MO3S4O!#5E+N!#5E%O!#5E9k!z|-kfj!z|2k!z|1kfj!z|2k!z|1!sG/!z|%k!z|-!t-%43!s/%!z|dlfkQ1xflfk!z|%xfnflO!$'j+O2S4P!w5-!#T{/f0O3S4Q!#Tw/ofn!#Tw&!#MK+f1O3S4R!#F=/pfo!#M[&!#FV+f2O3O1S4S!to+sfqf3!|fMf4!|_Tt!|_8t!|_4t!|__!$;]>4!$;]A4!$;][4!$9s7S4V!|_CsfrO2S4WQ!sh;X!|b=VO3S4Y!s<3XO3S4Z!|b,Y!|b&Z!|b'i2B2P1pB112Bi2C2J!s2%Ci2D2Dr!s2$Di2E2Eb!s2$Ef0!u$'!#\O1~!z2'f0O4O3S4[!z_0rfq!z_5!s\,2f1!s\%\!sC,4W!zf3!sV,3f2O4!zs%]!zs+vft!sH,4f3O4S4^!|m%vfuO2Q!|b=!s^,7f6O4O3Q4Q!tz;8f7!sH%RO2Q!|B-{fz!|BE!{w%oQ1yf:Q!$SU&:Q1{O2S4_!zf4!{m'Q!$SC14_!s^%!$S>$Q22f;Q1AO2S4`f;!#3{0S4a!{l,24Q4a!{^-4a!#4P1!{o%!tt%!t/$8!#;s+!}}7{!}}&<Q4a!t~,p!sA&!~&2{Q!$RT2Q2@Q2A!tb$!|z%!$RE'4bO1S4c!u/+EQ2FQ2GQ4c!~-&!s'+4c!#6d2b!#3/1!u\0!#3/7d!#3/>d!#3/Ad!#3/;!sO2a!$5M:!#3G2e!#30>!#6kU}!#6k7}!wg4}!#6k^f!vb?f!vbBf!#6kY!#5~8g!#5~<eO3S4h!s<3gO3S4i!#5~+h!#5~%i!#5~+F2P2pB112Fi2G2J!s2%G!#5x$!#5rI:f9!#3@$[!#3b:;f:!sH%\O2Q!#51,~f}Q4^O4Q2rQ1wf=Q1w!sB'p+01Ap+01@!sm,6f0O4!#49M?!#49'?!#49%jO2S4k!#4<Jj!sa%!#4<$S4lQ22f@!$`R$@!#4<2m!#4<0m!#4<-m!#4<??Q28O2S4n!{Q>!v+$!{T$S4oQ2<Q4m!#4E0!sG&!{_$S4p!s_3?O2S4q!#4Q6m!#4Q4rO1S4s!#4Q4s!#4Q3s!#4Q2r!#4Q2m!|mCt!|m?t!|mBt!#4QJm!#4QJuO3S4v!yj>1!yj+1!yj&w!#:}Lw!s^%!#:}+7!#:}%xf7!yg3y!yg1!#iD-4y!yg@1!#:}@!yW&y!tw+!yE+!y89y!y85zO1S4{!y85{!y84{!y83z!y83y!y8C|!y8?|!y8B|!y8Ky!y8K}!#7'<!yS$~!s<3}O3S50!#7'+~O1S51Q15Q50!#7-&!#7$&H2b!$-H$H!#5^-@f~!#5[+5f=!#5['S!#5a&!${&-+01B!${%%g04CIS52!s:$f?O!#yo'wf>Q28O!$P&'1Q17f@!w,%3S5!s>$!$=U&p+01Ag04DfS54!#mR$!$<I$1caS55!s]+O!$-_'!s|$9!t7+1{O3!tD,1O3S56O!%&^%Q1r!sg+!sc&56Q5!s2&!v;%O!#{v2!}W:!#8#H4lQ!|}657!|}057!yn-57!|}=!#7\=!|v%57!|vJ57!|v458O1S59!|v459!|v359!tq258!|v2!u;0!|v75:!|v>5:!|vA5:!|vJ!u\,!|vB5;!|v-!|c45;O3S5<!y0%!|[&<!#YG':Q1X!|$0B!|$+E!%+'&!{{%EfB!{{/A!{{5C!{{+=!{{3DQ!{v/Q55!sS+!{q:A!{q/A!{q&>!{q/C!{q2>Q5=!{q9!uN$C!uN+F!uN1FfC!uN/B!uN5D!uN+?!uN3E!uN4D!uNAB!uN/B!uN&@!uN/D!uN2@Q5?!uN/!~?2!#<m<C!#<m'C!#<m$5AO2S5B!#<pI5A!sa%!#CY%5CQ22fD!#CY$!$y>25D!~q1!#qO-5D!~q=!t/%8O2S5E!~{<!#Bx$E!#CY$5FQ2<Q5DO!#CY3E!#CY&5G!s_3?O2S5H!#3O6D!#3O4IO1S5JO!#3O3J!#3O3J!#3O2I!#3O2D!#3OBK!#3O>K!#3OAK!#3OJD!#3OJ!#fo5!w[$!yKI5CQ!#V{55M!y21M!y2/M!y2=!y$>!xs&M!tW+!xa+!xT9M!xT5NO1S5O!xT5O!xT4O!xT3N!xT3M!xTCP!xT?P!xTBP!xTKM!xTKQ!#Bu;5LO3S5R!s<3QO3S5S!#4%%5Q5RO!#9=$SO!$>m0IQ1JfEO!#6g&H!#6g0IfF!#6g-E!#6g4GO!#6g&T!#6g2H!#6g3!sS'!#6g9E!#6g-E!#6g%U!#6g-!sg'!#6g&UQ5T!#6g2!u0%JfG!u0/F!u05H!u0+V!u03I!u04H!u0AF!u0/F!u0&W!u0/H!u02WQ5V!u0,!#8oKG!#8o'G!#8o%XO2S5Y!#8oJX!sa%!#8o&ZQ22fH!#8o$H!~c3[!~c1[!~c/[!~c=!t/%8O2S5\!~m<!#86$I!#8o%]!~z$[O!#8o3I!#8o'^!s_3?O2S5_!#3A6[!#3A4`O1S5aO!#3A3a!#3A3!#e125`!#3A2[!#3ABb!#3A>b!#3AAb!#3AJ[!#3AJc!#8o:!yKH!y9%?!y9%?!y93d!y91!#eJ-5d!y9=!y/>!xz&d!t^+!xh+!x[9d!x[5eO1S5f!x[5f!x[4f!x[3e!x[3d!x[Cg!x[?g!x[Bg!x[Kd!x[Kh!#8v<cO3S5i!s<3hO3S5j!#8v+iO!#8v$j!#8v,!#6P$L!%K+-wfI!#6P4KO!#6P&k!#6P2L!#6P3!sS,l!#6S9I!#6S-I!#6S%m!#6S-!sj,n!#6V&mQ5k!#6V4wfJ!t}5L!sd+o!t}3M!t}4!sS'!tz:J!tz/J!tz&p!tz/!sg'!tw'pQ5o!tw'!#8MKK!#8M'K!#8M%qO2S5r!#8MJq!sa%!#8M&sQ22fL!~:%L!~:3t!~:1!#c3-5t!~:=!t/%8O2S5u!~D<!#7l$M!#8M%v!~Q$tO!#8M3M!#8M'w!s_3?O2S5x!~p7t!~p5yO1S5zO!~p4z!~p4z!~p3!#`N1!uq1!~p8{!~p?{!~pB{!~pKt!~pK|!#8M:!yKH!y9%C!y9%C!y93}!y91}!y9/}!y9=!y/>!xz&}!t^+!xh+!x[9}!x[5~O1S60!x[460!x[360!x[3~!x[3}!x[B61!x[>61!x[A61!x[K}!x[J62!#8M<|O3S63!s<262O3S6!$>c&5Q6!$RZ%64!#JE1wfL!#6?4N!uq%3S65!#6?2O!#6?3!sS,6!#6B9M!#6B-M!#6B$67!#6B-O!sj+8!sf&67!t],!sD,9!#6W/!t-'N!t-/N!t-&:!t-/!%Y^%!#7J&6:!t',!sA2!#7WJO!#7W'O!#7W$6;O2S6<!#7WI6;!sa%!#7W%6=Q22fP!}D%P!}D26>!}D06>!z<-6>!}D=!t/%8O2S6?!}N<!#6v$!%LD$S6@Q2<Q6>O!#7W3!%LO&S6A!s_3?O2S6B!}z66>!}z46CO1S6D!}z5!%X,36!#]@26!$%92!uq0!}z8E!}z?E!}zBE!}zJ!u\,!}zCF!#7W9!yKI!y9%G!y9%G!y93G!y91G!y9/G!y9=!y/>!xz&G!t^+!xh+!x[9G!x[5HO1S6I!x[5I!x[4I!x[3H!x[3G!x[C!$H<>6!$H<A6J!x[KG!x[KK!#7W;6FO3S6L!s<3KO3S6M!#7W+LO!#7W$M!#7W-!#5H&P!#5H-PQ21!%x$+!%O],3S6N!#5,&!sP$Q!sP$!#5R+S!sN+O!#5U,!%pn%JO!#k{0JO!#\:&U!#\:0U!sQ/wfR!#9F'!#JL4U!#94&!#J:;R!uP/R!#7r%PO2Q!#J$'6P!#J$/O!#Y\NS!#7\'S!#7\%QO2S6R!#7\JQ!sa%!#7\&SQ22fT!}I%T!}I3T!}I1!$Ev-6T!}I=!t/%8O2S6U!}S<!#6{$!%K>$S6V!}`$TO!#7\3!%KI&S6W!s_3?O2S6X!~#7T!~#5YO1S6Z!~#5Z!~#4Z!~#3Y!~#3T!~#C[!~#?[!~#B[!~#KT!~#K\!#7\:!yKH!y9%K!y9%K!y93]!y91]!y9/]!y9=!y/>!xz&]!t^+!xh+!x[9]!x[5^O1S6_!x[5_!x[4_!x[3^!x[3]!x[C!%ZU>6!%ZUA6`!x[K]!x[Ka!#7\<\O3S6b!s<3aO3S6c!#7\+bO!#7\$c!#7\'!#6O+L!#6O1MO!#6O&X!#6O0XfM!#6O-U!#6O'!#H]4X!#6O&!#HK;U!#6O-U!#6O%d!#8|-!#I7&!#6^&dQ65!#6^8!u,$N!u,+Y!u,1Y!%yc$!u,'V!u,,9!u,3Y!#Jd3!#IZ&!u<:V!u</V!u<&eO2Q!#JO+eQ!#J=+!#8cOW!#8c'W!#8c%fO2S6g!#8cJf!sa%!#8c&hQ22fX!~P%X!~P3i!~P1!%4K-6i!~P=!t/%8O2S6j!~Z<!#8&$!%6p$S6k!~g$iO!#8c3!%6{&S6l!s_3?O2S6m!#3-6i!#3-4nO1S6o!#3-4o!#3-3o!#3-2n!#3-2i!#3-Bp!#3->p!#3-Ap!#3-Ji!#3-Jq!#8c:!yKH!y9%O!y9%!#zq1S6r!y91r!y9/r!y9=!y/>!xz&r!t^+!xh+!x[9r!x[5sO1S6t!x[5t!x[4!#ax26s!x[3r!x[Cu!x[?u!x[Bu!x[Kr!x[K!%58<6qO3S6!%5826vO3S6!%58+6!%58%6xO!#}95PO!#6M&[!#6M0\fQ!#6M-Y!#ZE4!#I]+y!#6_2\!#6_3!sS'!#6_9Y!#6_-Y!#6_%zO2Q!#Ja'6zQ6y!#6_2!ty%]fR!ty/Z!#8H+O!tg3]!tg4S!tgAZ!tg/Z!tg&{!#:^-!sg'!tv'{Q!#L=&!#8UO[!#8U'[!#8U%|O2S6}!#8UJ|!sa%!#8U&~Q22f\!~B%\!~B270!~B070!{:-70!~B=!t/%8O2S71!~L<!#7t$!%@W$S72Q2<Q70O!#8U3!%@b&S73!s_3?O2S74!~x670!~x475O1S76!~x476!~x376!uO275!~x2!uq0!~x777!~x>77!~xA77!~xJ!u\,!~xB78!#8U:!yKH!y9%S!y9%S!y939!y919!y9/9!y9=!y/>!xz&9!t^+!xh+!x[99!x[5:O1S7;!x[5;!x[4!$901Q7:!x[39!x[C<!x[?<!x[B<!x[K9!x[K=!#8U;78O3S7>!s<3=O3S7!$Q3&5Q7>O1!s-$?O!#|p2_fT!#6>-]!#894!%qo%3S7@!#6P2`!#6P3!sS'!#6P9]!#6P-]!#6P$7A!#6P-!sg'!sc&7AQ7@!#6P4wf^!tw5W!tw+B!tw3a!tw4W!twA^!tw/^!tw&C!tw/W!tw2CQ7B!tw'!#8GK_!#8G'_!#8G$7DO2S7E!#8GI7D!sa%!#8G%7FQ22f`!~4%`!~43!#e~07!#e~-7!#e~=!t/%8O2S7H!~><!#7f$!%J_$S7I!~K$!#f=+!#8G'!%Jj&S7J!s_3?O2S7K!~j7!#f\47LO1S7MO!~j4M!~j4!$DG27!&6v1!uq1!~j8N!~j?N!~jBN!~jK!#f\J7O!#8G9!yKI!y9%W!y9%W!y93P!y91!$E%-7P!y9=!y/>!xz&P!t^+!xh+!x[9P!x[5QO1S7R!x[5R!x[4R!x[3Q!x[3P!x[CS!x[?S!x[BS!x[KP!x[KT!#8G<OO3S7U!s<3TO3S7V!#8G+UO!#8G$V!#Iv1wf`!#6?4Y!uq%3!#6<2c!#6<3!sP'!#6<9a!#6<-a!#6<%!$EQ/!#fP%!#6<'W!tT,!sA1!uA&!t$'b!t$/b!t$&X!t$/[!t$2X!t$,!sA2!#7KJc!#7K'c!#7K%YO2S7Z!#7KJY!sa%!#7K&[Q22fd!}8%!$?v1S7\!}81\!}8/\!}8=!t/%8O2S7]!}B<!#6j$e!#7K%^!}O$\O!#7K3e!#7K'_!s_3?O2S7`!}n7\!}n5aO1S7b!}n5b!}n4b!}n3!%&D1!uq1!}n8c!}n?c!}nBc!}nK\!}nKd!#7K:!yKH!y9%[!y9%!$LD1S7e!y91e!y9/e!y9=!y/>!xz&e!t^+!xh+!x[9e!x[5fO1S7g!x[5g!x[4g!x[3f!x[3e!x[C!&?6>7!&?6A7h!x[Ke!x[Ki!#7K<dO3S7j!s<3iO3S7k!#7K+jO!#7K$kO!#|^5d!#5H-d!#|^3]O!#5&0!sM$e!#|[1^!sK2!#4I&1yff!#5%%l!s3%!#4S&mQ22fg!z@%!wx2S7n!se$!sk-g!sk$!s0%!$|X+_!se%!#qa2!s\+h!s\+h!tF+o!s~$m!v8$!#P1%f0Q22fk!ss$S7pfk!t]3q!sN/b!sN&rf!#3\1S7s!w8,qO1!s1'sO!#:v$mf0Q2x!#;X+!uX&f1Q22fl!s|&tfl!s|1fl!w-&!sU0c!sU&uf!%8`1fcO3!#;x&!xY'g01VTS7vQ13Q22fj!sb&wQ22fa!s3&!#``+7wO1S7y!s4'xO1S7z!u7%Q2p!u8$S7{!u;,7pfk!tq+7rfb!tO,S7|O2S7}O2g04F?fj!t=$f^O4Q7vQ7yQ7}g033`S7~!td$ffO3!s@$zQ7|Q7~!sU%]O3Q7{!&=#&!$vn$mp-!wU$zQ2y!&<u0!&<p$Q2{Q2xf0O6Q2yQ2}!t}-t!vp-7u!vN%f0O2!&<z$i2I1X!sj$IO4O4!tx%13fjfa!v@'fj!xJ'fa!xI'Q2x!v8%8!#>4'0fkfkO3S8!sI%0fbfbO3S8!#@_'S83O2S84O2f^!t4$!t$%84ff!s5&aO1Q83f]Q80Q7vQ81Q8!&/u$0f!~;$!s0$bO2O4i2J2_H!u-$J!u-%!v4&1!#3J$!uS$6!{[%f1f0O2S85!u;&1!uE+0!uE+7o!zi1f2!%PB$!s2$1fa!y{3!t$&2f1!vD+2!s}+1!s}+!}M%i!}M+i!~'+!t;03!yh,f2!yg/O!#czNj!#B4'j!t?$O2S86!#;d?f3!#;@-f3!#87+S87f3!#;A<!t2$28O2S88!s9'!#AT9l!#AT$89Q2<f3O!#AS3l!#AS&8!s^4?O2S8;!u&,!#;v&f3!#;u38<O1S8=O!#;u28=!#;u28=!uM28<!#3X1!un2!#;t38>!#;t=8>!#;t@8>!#;tHf!&p4-8?!#;v;001S8@!#AS9!xmC2!u?+S8AQ24f2!xp/Bf2!xp=!xf>!xY%!%ES+!xG+!x:82!x:5CO1S8!$DF48!$DF38!$DF28!$Qs1f2!x:C!$DE>8!$DEA8!$DEI!uZ,O4S8F!x:A!%ma<8@O3S8!%ma28GO3S8!%ma+8!%ma%8!%ma/!%6%$!'8u%!s0$4O!#4S0l!#4S'l!#4S86fn!#4S'5fe!#4S55f6!t,+5!t,2m!t,+m!t,97fo!t,+6ff!t,/!#5XKn!#5X'n!#5X'J!{iA!%5I/f!#n4,f7!#5U?n!#5U%K!{m<1qp+020!#5U%LQ2<f!%5]+!#5U&20!#5U'M!s^3?O2S8N!|A6!%5{48OO1S8P!|A5P!|A4!#\d28!$$B1!un3!|A5Q!|A?Q!|ABQ!|AJ!%5yF!|>$R!#5R:!xgB6!xg06!xg-6!#5L=!x]=!xP%6!t7+!x>+!x186!x15SO1S8T!x15T!x14!$D_28!#sv1!u83!x15U!x1?U!x1BU!x1J6!x1KV!#5I<RO3S8W!s<3VO3S8X!#5I+WO!#5I$X!#5I-5f8O!#4<&!s0$!#4<,p!#4<'p!#4<8:fr!#4<'9fi!#4<35f9!sy2q!sy+q!sy9;fs!sy+:fj!sy,!#55Kr!#55'r!#55'!$x,@f;!{L0;!{L-;!#55?r!#55%Z!{V<!#4U$4!#55%[Q2<!'GW$!#5504!#55'\!s^3?O2S8]!|&6;!|&5^O1S8!$E]48!$E]38!#Rz28^!|&2;!|&C!$E\>8!$E\A8!$E\I!uZ,!|&Ca!#55:!xgB:!xg0!%F8,f:!#55=!x]=!xP%:!t7+!x>+!x18:!x15bO1S8!%fr48!%fr38!%fr28!#Vv1!u83!x15!%fq>8!%fqA8!%fqIf:!x1Ke!#55<aO3S8f!s<3eO3S8g!#55+fO!#55$g!#550!|}$!#40,t!#40't!#408>fv!#40'=fm!#40-ef>f=f9!sE'Q1f!'P<$ff=O1!&j+%hQ1C!%Sf$h!#4aKw!#4a'w!#4a'h!zxA@!zx0@!zx-@!#4a?w!#4a%i!{&<!#4%$9!#4a%jQ2<!%S}$!#4a09!#4a'k!s^3?O2S8l!{V6@!{V5mO1S8n!{V5n!{V4n!{V3!%dY1!un3!{V5o!{V?o!{VBo!{VJ@!{VKp!#4a:!xg>!'Ag'S8qQ24f?!xe-?!#4_=!x[=!xN%?!t5+!x<+!x/8?!x/5rO1S8!%g$48!%g$38!%g$28!$Hh1!u83!x/5!%g#>8!%g#A8!%g#I!uZ,!x/Cu!#4_<pO3S8v!s<3uO3S8w!#4_+vO!#4_$w!#4_&pB!'DR$!~r$v!~r+v!~r&Q1mQ!'2;'8h!'2;4yfy!s[+y!s[&!'1ML!#3t>C!#XQ,xQ24fC!#XQ-y!%%D2!#3z1z!#3z%z!zE<!#3B$<!#3z%{Q2<!%WW$!#3z0<!#3z'|!s^3?O2S8}!zq6C!zq5~O1S9!%%K49!%%K390!zq3~!zq2C!zqB91!zq>9!%%JA9!%%JI!uZ,!zqB92!#3z8!xl:!xX%B!xX-93fB!#3m=!xN=!xA%B!t%,!x/'!wz8B!wz494O1S95!wz55!wz45!to294!wz2B!wzC6!wz?6!wzB6!wzJB!wzK7!#3m;92O3S98!s<37O3S99!#3m'98!#3m$99!#3m&i2K3EnmpB112K!'6Y/yfx!#3G'x!#?p&9:!'-y$7v!#3K-26Q26O3S9;!tj'!#380B!#38+9<Q!yO5S9!&&i&9<Q24fA!#:i,A!sQ3>!uD,=!uD&>!uD%Q1j!ta-O2S9?Q9<!t$$m!tg/f0Q24f!%_~,!%`R39@!sP+!#5#4S9A!tQ,@!tQ&A!tQ%f0!v9$OQ8yQ9!&e3+8yO1S9B!sP$3O1S9CO2g04GiS9D!sQ%g04IKS9EfC!|s,f>O4!w2%9BQ9Cg04K9S9F!#6n+f:O3Q9F!sX-6O3!#t@'OfC!%hu'!%h2%5!wQ$2Q9DfCfBf>!x8&!sD/f:f6!#r{,!zG&!#r{$O!&%zA!{d1=!{z$S9G!#3o4!sO1>!sO&H!{D=GO3S9I!s<3HO3S9J!wS,I!wS&J!{D'!'6'$K!{<&9:!#IT%yfyQ!%{2&!#<3+z!#<31yf|!sL$!#;|L!#:o??!#:o$9KQ2<fFO!#:o3?!#:o&9L!s^3?O2S9!#cs+!#5s+F!#5s4NO1S9!%`[49!%`[39!%`[29N!#5s1F!#5sB!%`Z>9!%`ZA9!%`ZI!uZ,!#5s2S9Q!#:a<!wQ:!wD%E!wD+!w2+!v}8E!v}5RO1S9S!v}5S!v}4!#b@1Q9!$C`1fE!v}C!&H>>9!&H>A9T!v}J!#qG,S9U!w$3!#bF<9QO3S9!#bF29VO3S9!#bF+9!#bF%9!#bF'i2L3Eb!'IB$L!#9g+yf{!#DG$9Y!#9X$!&8G&f0Q28O3S9Z!}:'1Q17p+01!%~>&Q!$Cp02@!$Cp2!sS/!#:d$[!#Ts&!$4O&1Q!$4O,1!$4O%S9\!t?'rp+01A!sj&S9]!$4X/2!$CI$9^!tm0B!sT+_!sT03!uF&`!uF/fy!uC:C!$F53y!u@0a!u@34!u@/4!u@+b!u@+fz!tg+c!tg05!u=&d!td,{!sQ+e!sQ-!#>^&6!#Y4'6!#Y4-S9f!uQ'0fMp+01F!t_&0fLf|!t^%g!sv67!#?V'7!#LT&!sv%h!sM'yf8!#7_$2pO3S9i!u0&9!vq$!yi%!#@X$i2M2Eu!s2$Mi2N4Pfd2!s4$Ni2O5Pfin!s5%Oi2P4Pb!sC&Pi2Q4Pfd!&Nt$Qi2R!sQ$!s5%Ri2S4Pb!sC&Sf|!tK%Q1z!x?&j!x?0~!x?:?!x?4~!x?0k!x?2Q1z!x@-!t<$!wl$lO2S9m!xD+!{J/S9!%7R&9l!t_+!{#1!%Xp%Q!u'2x!u':B!u'4x!u'0p!su'!t_,!zf+S9q!t\5!zC-r!xx5!uj&2S9s!s4&!#`'7Lp+01E!yr+Kf{!yr%t!sx:zO2Q9s!sm+!yi&!x/&!'OJ&|!$7t%9j!$7X+pB0!yp$012K!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!+1|$wQ28!y6&uQ!xK528!xK/28!xK&vO2S9wQ!x6,vQ!wy,uQ!w6,wQ!v|,vQ!vj8!t1%2S9x!s4&!}a0yQ!vM828!vM&x!sP+z!vP,2!}<0{Q1j!u4%O2S9|!vK`1{!vK&}!vK61{!{p0{!vK&~O2S:0!vK-~!vK-}!vK,:0!vK-~!vK9!t1%2S:1!s4&!z7/!yo9{!vH%:1!yo5{!yo8}!yok1!vJ%:2!yo7!#:p-!sQ$1O3S:3O2S:4!vJ,:3!vJ,:2!vJ-4!vJ,:3!yo:!&E`%:5!s4&!vJD2!&FD%:5!vJ4!uC%!vJ3:2!vJc!$@2'401!s$%f_f[fZfKfGfFf7f3f0O!#<&&|!vo$Q1l!}Q'wQ!#?]$9!%i?22A!#?K6A!#5k,!z#'!#?%0!#>S&!sD'!#>q0!&7,1!#>a$9r!tJ3!&8O4z!tG6!#>0,{!s~2!#=x,|!sA2!#=Q,Np+01G!#6]'Mf}!#oe,9hQ9iQ!#M+C!#L|;!%z@%:6Q2<f!$e0+!#L|'!%z?':7!s^3?O2S:8!s<+!#H}+!$eN4:9O1S::!uZ%!#H},::Q!#H}1:!#ux1S:;Q:!$xv1!%[`2!#I$3:!$vq>:!$vqA:!$vq;S:=O3!v|J!vo%O!vo+!v]+!vP8O!vP5>O1S:?!vP5?!vP4!#m{2:!%^J1!%6Y2!vM5@!vM?@!vMB@!vM=A!#K|;:=O3S:B!s<3AO3S:!&@I&5Q:!}]$5Q:C!#K|&!#E2-!#E+$!#D|$!#Ds$!#Dk$!#Dc$!#DZ$!#DR$i2T2b!'UG$TQ9uQ!#K>'9wQ!#Jb'9vQ!#J@'9uQ!#IH'9wQ!#Ho'9vQ!#HP'9yQ!#Gd'9zQ9{f8Q9!}}$!#M50!&/?&!#3D2H!#4h6!&0U-!so3I!so:I!so7!sS'O2!~{^J!~{&DQ2<!+&s$!~{1J!~{+E!s^3!~{$F!{Q6Q!{Q5GO1S:H!{Q5H!{Q4!&191Q:!$yb1fQ!{QC!+=>>:!+=>A:!+=>;S:J!~xMD!#6i0!vZ+:FQ!#5CW!&BN>:!&BNA:!&BN;S:L!}t=JO3S:M!s<3LO3S:N!}t,MO!}t%NO!$+',!{7-K!{7:L!{77L!{70!sU/M!sU7M!t&-!{dZN!{d&OQ2<!'o#$!{d1N!{d+P!s^3!{d$Q!{d6U!{d5RO1S:!#]`4:!#]`3:!#]`2:!#]`2U!yAC!#]`>:!#]`A:!#]`;S:U!{dM!vl$!%`2+!vZ+!vM8!%_j4:VO1S:W!vM5W!vM4!%#x1Q:V!vM2T!vMCX!vM?X!vMBX!vM=!+<M<:UO3S:!+<M2:YO3S:!+<M+:!+<M%:[!|h-!{y/O!{y7!%x0&f;!'k-&xO!$`H&6Q10fXp+01Q!#E?'W!#:/$!#99,0fYp+01R!sI+!sX$I!|t`S!|t&\Q2<!$}E$!|t1S!|t+]!s^3!|t$^!yM6Z!yM5_O1S:`!yM5`!yM4!%4Z1Q:!$B61fZ!yMCa!yM?a!yMBa!yM=b!|tM!vl$Y!|t,!vZ'!vM8Y!vM5cO1S:d!vM5d!vM4!&@T2:!$nd2Y!vMCe!vM?e!vMBe!vM=f!|t=bO3S:g!s<3fO3S:!'m<+:!'m<%:h!#:^10f[p+0!+f[$lQ10p+01U!sp$3f0f\O2!$j$&!$m8-3p+01Y!|H+_!}H%3S:i!$?q+!$?f&!}p$ff_O!$vw&0f`!}R+!|x\[!|x&jQ2<!$];$!|x1[!|x+k!s^3!|x$!$9365!yQ5mO1S:!$><4:!$><3:!$><2:!$><25!yQC!$><>:!$><A:!$><;S:p!|xM!vl$!'2C+!vZ+!vM8!'2/4:qO1S:r!vM5r!vM4!%^32:q!vM2a!vMC!'k7>:!'k7A:!'k7;S:t!|x=pO3S:u!s<3tO3S:v!|x,u!|x&v!#ON,000i2U3EC!#mU$U!#OU$i2V3Ku!#lj$Vi2W2D!sE%Wi2X2u!#OJ$XQ1!||$U!'oa$5p+01V!}E1p+01X!s'$!|p+^p+01O!$J8-!}E&!sM%!}H$^!}H$:i!~V,Q!sJ$!t=$[f0!~Y,!sc/]!sc%2!sc$!tS2!~f$_!tS+4!tz%!$XoO!~M:_!~M&wQ2<!t3%!~P4_!~P+x!sa3!~P$y!{%5!sp$!{+5zO1S:!&~P4:!&~P3:!&~P2:!&E$1!t/$!{/C!&~R>:!&~RA:!&~R;S:}!~VMwQ2<!$m`$!s6%!v`'!vS7f4!vP5~O1S;!$@?4;!$@?3;0!vP3!$@?24!vMB;1!vM>;!$@?A;!$@?;S;!&B+<:}O3S;!&B+2;2O3S;!&B++;3!~V%;4!#Z~/!#Zr$Ui2Y3Ku!s9%Y!~C'Z2u!$Gy$Z!}+&Z!}<$!~F+R!}22\!}2$p+01S!}57!~S$^!}5'p+01U!s'$!}8/!+1j,!+=<%4Q35!s5$6!s+$7!s%-8O1!s$&2Q39O3Q3:O2S;5!sa&!s/+!+>:4!sJ5!s\>!sA0!+>d1!s$'Q!+>g%Q3AQ!+=i%!+;F;!+=K7Q3WO6Q!+<@B!+<bD!+;DBQ!+9f+Q3V!+87$O8Q3[Q3\!+7;$!+7/$!+6~$!xl$=!s+$>!s+$?!s+$@!wo016!+EF%?O3S;6!+6_+3^!+6k23f4O3Q1:!s;'9!s>'Q!#V>$!s3'!,1l,f4Q!#kr+!s+8!+6S7!'eD&p+02!#JB%AQ1@!s5&p+02_f?p+02<p+02Wp+02XO!+Ii$A!tG%p+02^!tf&!+cs$8!s+$9Q31Q;!'/|&!#rE$!+SY/p+02!%Em+O!+S\+!s?&!s=&O!+Og,1!+Pb2!sQ+!+Me19u!|a'!#Zw&!sw&!#Zw/f3!#QJ6!sP'!#p?-!su4[!su74!su&S;7!sx0[!sx5;7!#<5Yf5!#<2$;8!#<2%!%El+!vB%5!#</&;9!s[0?O2S;:!#<+8!%F/4;;O1S;<O!#8Z3<!#8Z3!%1#1Q;;!#<+4e!#8]B=!#8]>=!#8]A=!#8]<>!#<+K!vo+!%OY+!v`+!vV;!%O<4;?O1S;@!vV5@!vV4!$dn2;?!vV5\!vVCA!vV?A!vVBA!vV=B!#<5;;>O3S;C!s<3BO3S;D!#<5+!$Il$Q;D!#<5&i2[3HnfpB112[!s+$!#o|$S!s+$5i2\3Hfl!s3$\i2]5flushpB012]!#5W'!w,&3!s4-!#5Y+!#3i9b!#3i:!%T%&!#3i/!sz$!#3j4!sR$!#3jC!sx&!~s0Q18!~t+E!~t0!sT'!#3n?Z!sy-!sf2Z!sf5;EQ7v!&:3&p+01!&8[&I!&$V%dO!,>r0p+01RQ1l!sH+2fO1!s3$6Q1If0!sS0i2^1p!wX$^p+02W!sz,p+01N!+u\$!,D'-!sD%3!tb2\!tb2\O!,=^1~!t_F!sP$!tZ,S!sr,fz!tW4!&':$O3g04Lep+0!#Lq%f1f0f;f?f:fJfEO9Q2:!~6&f!~63O1Q10!sF,^!sF5S;!'[>$DQ!%Ep05!+]3$O2i2_2t!$--$_i2`2t!%FT$!$C1$3!t&,g!t&7GQ;F!|j,G!t#$Q;F!zy%!#9>O!t3%h!t37H!#3R>H!#3RAH!#3R7000S;I!#7&E:zO1S;!&U?>;!&U?A;J!tP=!&T`<;IO3S;!&T`2;KO3S;!&T`+;!&T`%;!&T`/!w{-i!yG6!sC+`!sC5!t$+!sK+j!sK61!sH0a!sH7!so5k!soDb!sH9!y]Vl!y]7!%rn>;!%rnA;N!x3=O!y]F!te%c!te7!$VO>;!$VOA;P!te=!'7L<;OO3S;!'7L2;QO3S;!'7L+;!'7L%;!'7L/!wu-m!x?>;!%2p$!sR+o!zF610Q;GQ10!$~t+!sF$!$~tF8A!v#28B!v=$S;TQ8!$Za1S;!#vp:8q!w84f!#U8,S;V!s{&W!sN1f!#U=,S;!&H>2;!#t`<;UO3S;!#t`2;YO3S;!#t`+;!#t`%;!#t`'pB!$un$!yg&f!#WJ-!$fg'!$`8@0!vO37!yf%8!'0U2;!&V{9f0Q!v{8]!ud=\O3S;^!s<3]O3S;_!ud,^!ud&_!y}-7vQ!$jv'8BQ;VO2S;!#:0$5Q8BO1S;a!s[$VO1S;bO2S;cO2Q9?Q7vQ;`Q;cQ9D!s`%Q9Ef2!xE,f8!$h-&;aQ;bQ9F!%QD+f4!$h%$!sS,3!$h%$O!$g&@;!,Vy4;W!v5=TO3S;d!s<3WO3S;e!v5,d!v5&e!v5'e!$n?2B!s-0O3S;!$@W$O!%[v$S;g!sr%!%S&$5!yL$2S;hO!$mK0!se&2S;i!v5$gQ;hQ9Df2f1f8!$jK'!sj,!'{^$!v3D8!&n94;!+#c<8FO3S;!%k72;XO3S;!%k7+;!%k7%;!%k7'e!%_v8C!%+W$!,T-&1f0Q1ef1f0f7O3Q1kO6O6i2a2f!#A-$ai2b2f!sd%bi2c3Kf!}&%ci2d3Kf!#jI$d!%`p$n20!{i%10!'s<$!%dL&8i2e2D!+yO$e!sR?!%d?$f3S!#BU%fi2g3S!#BV%g!#5UE!#P342x!#P3%!':J+!%fQ%0!+|[&!#P33!':L4;lO1S;m!#3b&!#P3+mQ!#P32!'pv2;l!#P34d!#P3Bn!#;A>n!#;AAn!#;A7101S;oO3!vVS[!vVM!'CY4;pO1S;q!vV5q!vV4!#t61Q;p!vV5[!vVCr!vV?r!vVBr!vV=s!#4c<oO3S;t!s<3sO3S;u!}V,t!}V&u!}V+!{t$[!s+$!$Q`$S!s+$5!s+$\!#`V$0p+02Xp+02=fOfLf?O;i2h2F!|9%!#Sr$!$RW$U!s+$Y!s+$Wf`f0f4fTf1f2O:!}9%!sL-!sX%V!sR&\f0fWfSf?fM!sR'!}Y=i2i1a!tK$ii2j4Hma!~`%j!uD%!~fEk4Hpt!sZ%k!~hBi!sL$!$U:Sf}f0f`f\f[fLfHfGf8f4f1O?i2l2E!#3P$l!t$%Q16Q1mQ9Y!$V|$7vQ!#8v'!,gV$;v!#8v%E!#82$D!#8\$wO2Q!#8a%vQ;wQ9DfEfDf@!#8a'!sU,f<f8!#8aE9!#Bg5!#B6/!'\V,S;x!zK<9UO3S;y!zK3xO3S;z!zK,y!zK&z!zK1L!#9%0f0O!vM%L!#93$!wO%!sJ:K!#9W+>O!#9W,?f>f0!#9N%!sI$!zA/Y!yFC!s+$V!sLHW!zs?m2HU!tL$m!s+$Z!s+$X!#9FFoQ!&#8$zO2Q7lO2S;{!#3=1!#5`'!#6?$7!#7a,24Q7!#7S-7!$-&2!#44$!t8%yff!$dc$;|!#7;;1qp!#Ua$;O2S;}Q2<!t>$!sD'p!sG,!#gw%~!s_3?O2S<0!#7e4!tw$!#7c1<1O1S<2!#7c3<2!#7c2<!%ng2<!,gE-100!uq1!&/%6<3!#7a=<3!#7a@<3!#7a:!sO27!#;b:0!#8@1<4!#;p9!xnC!s5%!&,D$^!&+]$!%XP1S<5!y90<5!uS-<5!y9=!y/>!xz%<!$6N+!xh+!x[8<!$604<6O1S<7!x[57!x[4!%k_2<6!x[2<5!x[C8!x[?8!x[B8!x[J!u\,!x[C9!#6P;<4O3S<:!s<39O3S<;!#6P'<:O1!s-$;!#6P0!#:I%!#4oGP!sLHJ!sL+1!sL9i2n3Kt!#Hs$n!sSEo3H!sS&o!sSB!#<S%!ttHS!uBkp3K!#>l%p!sSEq3H!sS&q!sSBFf4f3f0O7!s4%!s+$G!s+$D!s+$E!s+$!&-]$_!sr%i2r1d!+@`%^!sw%12r126!sq$Df:O4pB212^!s[$B!s+$C!sy4T!s+$`!v=-!st3Df@f<f6!st0!to%J!#AfGB!sRN!ui%C!wsHD!sLHE!tFB8i2s4Hs!#OE%si2t3Hp!s3%ti2u4Hst!sO%u!su$5!#C%%2o!#C%4TfSO2S<<!#C%%T!}8$fSO1O2S<=!#C%'<<Q<=Q9DfTfSfO!#C%'!sU,fNfM!#C%E2k!#C%A!&RI,S<>!#3W;2kO3S<?!#3W2>O3S<@!#3W+?!#3W%@!#3W05!#B]95!#B]&@fPO1f0!#BK%8!'NM%!s7/CfN!s71!#A;>LfNfLO2S<A!ut5LfM!sB%!#yp<<AO3S<!#yp2<BO3S<!#yp+<!#yp%<!#yp'ei2v2EC!tp$vi2w2V!~6%wi2x2X!s2%xi2y3DW!s3%y!z\C!zVEz2K!#5_$zi2{2H!s2%{!s^E|2K!tR%|i2}2H!s2%}!s^E~4Hfin!sT$~!s+$\i302HppB0130i312I!tR$31i322I!s~$32i331D!s1$3i343HS!sJ%4i353HS!sK%!#PQ$]i362s!sE%6i372s!sD%7o").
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
