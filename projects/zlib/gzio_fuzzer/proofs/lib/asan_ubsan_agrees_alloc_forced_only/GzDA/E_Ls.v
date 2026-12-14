(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Ls: the output-budget arm for deflate_slow (mode 4)

    [slow_E]: deflate_slow does not raise [E_Pot.EG], except by 5 when it ends the stream, and at Z_NO_FLUSH it
    returns need_more.  On the kit's [RefDeflSafeL5.STI], each body step's decision ([st_decide]):
    - a match ([st_sdist], [prev_length - 1 >= 2] bytes): +6 for the symbol, 6 per byte into the block, 12 per byte
      out of the lookahead, and the pending literal's 6 released;
    - a pending literal ([st_slit]): +6 for the symbol, a full buffer's flush ([E_Fb.EG_fboW]), then one byte from
      the lookahead into the block (-6);
    - a new pending literal ([st_avail]): +6 for match_available, +6 into the block, -12 out of the lookahead.
    The tail tallies a pending literal (+6) and clears match_available (-6), then [deflate_tail]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe DeflateOverlay FillWinModel FlushBlockModel RefDeflateRel RefDeflSafeG RefDeflSafeF RefDeflSafeI1
  RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI6 RefDeflSafeFB RefDeflSafeL2 RefDeflSafeLF RefDeflFastM RefDeflFast6
  RefDeflSlow2 RefDeflSlow6 RefDeflSafeL5 BoundArith BoundTfb BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import E_Pot E_Fb E_Lf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_E_Ls () := KReplay.lz_vm "##r5I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState5cstrm00!t1~=d!s3%_state00I47Corelib7Numbers7BinNums1Z!tWs=RefDeflSafeI14C0OK!t1{ateRel3dwf!u;~eI12SV!t/~eLF3DXX00C!t0~3BND!xt,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!yS?1!sD@2!sD=8positive03!vx}FB8fb_entry!{k/!uu-2eq!w?s!}@0;ds_sym_next!za~12DX00C!xO8not!uW~9ds_status!t3~<FINISH_STATE!|5}I15dmode!x~~!x~$trstar!w\s!u?-G9dwf_sizes!}8G2!y6~9ds_w!tY$!y6~<ds_hash!t6~!t6$>ds_lit_buf!t8~tateCds_pending_bu!x:%!#7K;3mul!tZ~=!v|+hift!#8y=!{8p4GzDA5E_Pot2EG!#5119Datatypes3fs!#6Wq9!ur&Lz;block!#A{&!w$q:!t4&Blk<!#C4&tail!~syFast67tail_s!x0=3addI!w/;4bool!u|q!xQ$4E_Fb4efin!xR=snd!#4vF1!uP<8ltb_spec!ur=sub!#5]~MIN_MATCH!w#<8BoolSpec!#Bm=3ltbK!wh<list02I4!sc&9micromega:ZM!s1';!sx%!uT$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKin!~Z>uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op205!spE4!sIE!y[>!v=$!sF=6option!t}8!v?35!uII3!sqF3!x]<8B!sJ&!sH6!|R-CZ!sT$Checker_sou!#7--!#M\1!v=>bool01!t:A=!t:0!sR6!{|&4find!#Iy|L5Atail_insert_facts!#Mm75proj1!sA=!#Gz~:set!tp&!#L{~7SV_strm!u@~7!#L}$m!#?<x7EG_fboWC!#DNy@flush_!#DT$only!#=N<eq!#?Dq>!tT&Overlay4nsym!#A5<eq!#A5%!tRp6ZIface8Z_!#TN$!#96;7reflect!#Y{3!#3',prod!sF>!#6B&!#HU|;!x<-K!tuA1K!#K8~!#K8&4!#G7;4negb!tR~!tR,2!#5878eq_ind_r!~y~<cs_avail_out!#<IC!wX~!wX-3!t4~!t4,!#A/E3!#>dH1!#;o}F?!#5T-eq'!#>>A2!#4L;7eqb_neq!t{}FB5fe_sn".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma EG_tallyf : forall a b, TALLYF a b -> EG b = EG a + 6.
Proof.
  intros a b (T & Estr & Elook & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & N & _).
  pose proof (TF_fields _ _ T) as (_ & (_ & _ & _ & Ema & _) & (Ebs & Ewr & Est & _) & _ & (Estrm & Epd & _ & Ebv & _) & _).
  unfold EG, ebud, Rres, Mloc, olen. rewrite Estrm, Epd, Ebv, Ema, Ebs, Ewr, Est, Estr, Elook. lia.
Qed.

Lemma EG_adv1 : forall x, EG (set_lookahead (set_strstart x (ds_strstart x + 1)) (ds_lookahead x - 1)) = EG x - 6.
Proof. intros x. unfold EG, ebud, Rres, Mloc, olen, nsym. dsred. lia. Qed.

Lemma EG_avail : forall x, ds_match_available x = 0 -> EG (fst (st_avail x)) = EG x.
Proof. intros x H. unfold st_avail. cbn [fst]. unfold EG, ebud, Rres, Mloc, olen, nsym. dsred. lia. Qed.

Lemma EG_clear_ma : forall x, EG (set_match_available x 0) = EG x - 6 * ds_match_available x.
Proof. intros x. unfold EG, ebud, Rres, Mloc, olen, nsym. dsred. lia. Qed.

Lemma decide_nobreak : forall x, snd (st_decide x) <> LBreak.
Proof.
  intros x. unfold st_decide. destruct (dist_cond x); [apply bflush_nobreak|].
  destruct (negb _).
  - unfold st_slit. destruct (tr_tally_lit _ _) as [s1 b]. cbn [snd]. destruct (_ =? 0); discriminate.
  - unfold st_avail. cbn [snd]. discriminate.
Qed.

(** the tail after [tail_st], from the kit's [TAILOK] facts *)
Lemma EG_tail_slow : forall c0 u fl, C0OK c0 -> dwf u -> SV c0 u -> DXX u -> BND u ->
  (forall last, 0 <= last <= 1 -> fb_entry u last) -> (ds_sym_next u = 0 -> DX u) ->
  ds_status u <> FINISH_STATE -> dmode u <> 0 -> 0 <= ds_strstart u ->
  EG (fst (deflate_tail (tail_st u) fl)) <= EG u + (if efin (snd (deflate_tail (tail_st u) fl)) then 5 else 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_E_Ls ()) [] "#$`qp%1p%2p%3p'2g0000S10g001SS11g003>S12g003\f2O1g005?S13!s2&6aS14f4f3O2g008BS15f4!s@$9dS16f5O1Q!sd$;DS17g00;_S18g00<;S19f0O2Q18f0g00<YS1:g00=7S1;O1O2O2S1<g00=\S1=f8f1O2pB1000i204lastpB1120g00?CS1>!t5%?]S1?f7O1Q19O3S1@g00ADS1Af8O1!se%g00BeS1BQ!sZ'C>f8!u%$DcO3O1Q!sA-FKf9!sr&O1Q18Q19g00GmS1Cf:O1!uk$ITf;f8O2Q17!s%$8Q!u>$K9S1DQ!s%<;O1O1S1EO1!s/%F!s/'GO1S1HO1S1Ig00K^S1Jf!v-$!t$$!s2$Q1:!sy7H!sg%K!sp%O1S1LO1S1MO2!tk1Q!t2%Ng00MCS1O!t,-O!t,/L!sk%P!sf5KO1S1Qg00NkS1R!sf-!s2$Q!tA-!vf&PUS1Sf;!w+$RDS1T!sQ+:Q1EO1S1UO2O3!t1'9g00RaS1V!t%%g00TJS1WQ!s7%!s[$FO1S1XO2!s$,!tq-IQ1Jf<!vS-<!td1!sL%NQ1O!sL-!s2$Q!ue4QQ1R!sL-R!sr3>Q12Q1S!s=%T!sG+!uF1Q1V!sj'W!s2&Q!u4/Q!{z$TfS1Yg00V@S1ZQ!}3$V]S1[g00XCS1\g00YiS1]f=O1f<O2S1^O3!vr$[LS1_Q1Yf=!s5%iS1`!w@%\IS1ag00]dS1bQ11Q1[Q!s]%!ze%^AS1c!zP/dO1S1eQ19n010!s#$20000O2O2f0!w#0>!w#->!w#<?!w#-?!w#<!sL,!s2$!w#7?!w#+?!w#9?!w#-?!w#2g00^fQ1Cf@!v?$_HS1fg00_e!yc$!y|$S1g!sN$aJS1h!sm$!sT$Q1g!th&g!s8&!sL%nS1i!sI/S1jO3Q!s:%A!s:+kQ1`Q!su+B!su4B!u&%7!u?-`Q12f1Q1CfD!sU$!wN1S1l!sf&l!sI&!yV&!s7$J!s7'f1!tA&C!tA&p-0!vf$2g00bKS1mg00bkS1ng00cWS1og00dCS1p!sI%dlS1q!s1%eUS1rQ!s%$g00f4S1s!y@%t!vT%uQ!s[$Q!sV$Q1tO2S1v!s4'sO2S1wO3O3g00fSS1x!v\$g?S1yQ1nO1!s?$g_S1z!s5$g00h?S1{!tI%h]S1|Q12f2O2S1}f1g00i;S1~Q12O1O4S20g00iYS21!s8$g00j7S22g00j[S23!s;'kFS24g00keS25Q25g00lES26g00leS27Q!sQ&Q24Q!sG$Q!sB$mIS28!tX%n4S29!uH$;O2S2:g00nWg00o!#57%oaS2;!sF$:Q1c!|['2<O2Q!s>,!y}%2=O3S2>O4g010DS2?O7g010dS2@Q25O1Q22!t^911FS2A!sB7Q!u99Q!u4$!tO'IO2g011jS2BQ!uB&D!tb+CO4Q!tX&2Q!sr7f4O6O7S2DQ!tuA!tYH9O2S2EQ2BQ2:!tG&S2F!t$,!u[:!s=:F!tBB:!t70O7!sUH!v/'O7O8O8O8g0135!s],6O2S2Gg013Wf0f2g014IS2HQ1`g014cS2IO2Q1>!s6%5Cf0f2O2Q2IO3dg015o!u}%f1O3O4S2Ji214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__p!sB%6!~U+Q1Wf0Q1fQ2<!zJ/K!#4+%8Q1If2O2f3O2S2L!#4:$f!#7O09f3O2Q18f3f3!#3{%f3f4O2!#Bw&!s+2124!s+$5!s+$6f0!#8z%E!#8-%S2M!s5+CfEO1f1f6f:O6i277__arith!uf$7!#5w0!#5L%!s5$!#5{%!#5_0!s;&!#5c'ei281H!v/$8f0O1!#6}+CO1!#5q,Q!#4B%Q!#4;%Q20Q!#3`%!{TY>!{I2N!|KDD!{k[!tV@!|y%>!tV&Q2N!{kD>!{k6Q2GQ2J!za%!zU%!zL%!zD%!z<%!z448Q2Kf0O2Q2L!x40!z8%!sD$!#A8&Q2K!yo%!y^D!yO7O5!yB7!#<[/!y:/g!y6/!y1,i291bn2002129!#<e%11000!s'$i2:2b0!t6$:!s+$9!#=Q4Q1j!#>U+!#=R12O!u_&O!sI&!up+OQ1J!s7'g016NfA!su'k!#?8+!su3Pg018<!vs-P!su&P!sZ&O2O2S2Q!s:'J!s:%S2Rf0O3g018WQ2QQ!s5%f>f<f;f:f9O!uM%3g0192S2SfA!t$$S2TO1!s@$5Q!s1+6!s1,2Q1<Q1=Q2SfC!u3'i!#?j-!s2,!#E22S2U!#OF+!#O>$!#D#&?!t/&9O3Q1AQ2SfB!t'0!#B2+!s2'!t'5V!#Ob&O!#JJ-3Q2V!uG,V!uG,V!uG5D!tB0D!tB-D!tB:W!uG>V!uG/U!tk1!x9$YQ1Z!#H{&\Q1]fCO1fBO2S2X!#I1$_Q1Y!vj%!te%aQ!#IT'!sI'!#I:<3Q2W!uo,SfE!uS0E!uS-E!uS:Y!vK,Y!vK5G!sv0G!sv-G!sv:Z!vK>Y!vK/SfF!t'0F!t'-F!t':[!w#3!un%[!u:,[!u:5H!t50H!t5-H!t5:\!u:>[!u:/Z!t^/!x]9GO1fFO2S2]!x]-!v[$!x]5]!x]C5Q2\!ub,SfI!uQ0I!uQ-I!uQ:^!v>5K!sk0K!sk-K!sk:_!v>>^!v>/SfJ!t'0J!t'-J!t':`!vr1!ua%`!u,5L!t$0L!t$-L!t$:a!u,>`!u,/_!tQ,!xC9KO1fJO2S2b!xC-K!xC9b!xCC6Q2a!uU5O!uU0O!uU-O!uU:c!uU>SfM!sv0M!sv-M!sv8!x51N!sd0N!sd-N!t\:d!vb/!uQ1P!ss0P!ss-P!ss8!uN>d!tu/c!tA'!w{9OO1fNO2S2e!w{-O!w{9e!w{C!uE-R!uE0R!uE-R!v::f!wp@Q!sv0Q!sv-Q!wpDf!uy,]!tM%1g01:XfTfSf0Q2HQ10g01<<S2gf0O1O2fOO5Q14fT!#Ca$H!tH$YfT!#Hf$!te%Yf1O1!s<'3!us%g01=_fXf4f1fUfBf3f>f6f1f0O2fNfMO:i2;2HlpB012;!s+$!vT+8Q1Yg01?=S2hf4f1!u9%!wU$4!wU'g01@fS2ig01ACS2j!s@%9O2!w[;!vm/g01BeS2kfUg01CGS2lO2g01DeS2m!uJ%fUQ2lO3Q2i!s0%2O2Q2ifV!s2$Q1`Q!sO+W!sO%!yh3`g01EHS2n!s7%O2S2of1Q!s6$g01EhS2pQ1[O1Q2og01FJS2qf7!#Nn-rQ!sH$Q2of0g01GoS2s!ss%f2f0O4S2tQ!s8+1g01HOS2uO4i2<1ri2=2bsn10112<00021012=00S2vi2>1xi2?1sn200112>00012012?12<!tp%Q!tk,!uc$!s:/O2S2wg01J5S2xQ2iQ!#kL+2S2yO1Q!u@%9O2!tn&!s_&f7Q2@!si%4!wf1!u`-Q!uL3JSS2zO4!uA7{!u77!t$1S2|!~'-Z!~'9|!~'@1!xW&X!xW$S2}g01L9S2~Q2w!uW1Q2h!x1030!v[$!sC'ig01LWS31Q2gQ30O1!vS&g01N?S32!yN%!t`$!vv%!so%!sJ$O1g01NaS33g01PGS3!v`2S35O2S36!w$'!u>24Q2w!za3!xW3f0Q2v!vp7S37!vb-[!vb8!sI'!vb9i2@1p!~B$@f4!uN,!#T11!#`z%!#T6+!#R^\=!#T6&38!sVB=!sV0O7!#RX:Q1!#Oa'!xN,9!s9$!uE'!s>'O2f!#PG$7!#>]'30!v^+7!v^+2iQ2j!|I+!vZ;!sM&8!|p'3:!se$`!t$&2hf:!tI-!t4':!t4'f0!t#7S3;!#Eh'`!#hS%!sL5Q1eO2i2A3FBOpB112A!#Zw%!tE$!v$0<O1S3=!tK&9!xx$!t/%!xRC!#ayEeO2S3>Q2BQ3!#W~+!wl;8!u?$e!wJ,!z5$AQ18Q!tn19!tnfE!tcM9!tc6n01!#Vy$20101f1O1!#Vh&!w]&Q3:!w^<!}/$8Q1Yf0!xd5!yK&:!yrF31Q2gf1!#4<'S3?!yw0!#36+!#7J%!#5&,f0Q!#3y:!#7k+4f0O4S3@!s8,3Q2u!#7x73A!#3o,`O!#3o7A!#BXE!s%+mQ1nQ1o!#nu&!#n~'v!#o/0rQ1s!#@^$wO3O3S3BO3Q1x!y6,O3!y8,{!sY$!s+%!yD%f!s6+|Q1!#e-$3Cf4!sE'O4O4f!s_94!sY&4O2O4!sX1!#bm`:Q2Bg01QmS3D!s7$!#lt'd!}g%E!s9'!#x`$!#o-&!sC%FO3!{:+!#lq]3F!|-2!sr_Eg01RPS3G!#c2+!sw,!#lTD!u}&CQ3>!uS+!#l]$!#crFi2B4__x!s:%Bi2C4__x!sB%CQ!z008f0Q1_f2!#jV+4!}e&>!xW$f3O3Q18f3Q1_!sA&!#jrGB!s+$Cf0!~?0=!}k+H!#858IQ!#~h$!|_+Yf3O1f2f4f;O7!#4;$S3J!~J4!#E@'Q35O4S3K!}O-_!}O9K!}O?eQ!t3@2uO4S3L!t3EL!t3@!#6O%1!#6O$!#6K$!#6i$i2D2sf!s2$DQ3<f1O2i2E1K!sJ$E!s+$AQ2rg01S7S3M!#CM-O6i2F1F!sb$F!#6k$BQ2}O1Q2k!#Fz-Q2mQ1@Q2y!#6V$1?!#=J'Q!#JN,Q1?!$3-'!#BpB!s^$wQ2xf1O1Q2qf;!x[&N!#H#1;!#H#+S3O!#7/2!#GM7S3P!w4-^!w49P!#G?FQ1?!#9_&3S3QfV!vB%A!s{%!#p{w:Q!~ed2E!~e+S3R!~dI!uD'!~$$0f1!~$%1!~N$!w`&S!#Pw/!}w&f0!}5-=O1f;O3!}1%i2G2XD!s2$G!|,<;Q2zO4S3T!wwET!}:A!z-KQ2IO1Q3NQ!ycLU!tjEU!tj@i2H2N0!w-$H!|s'3QO1Q!#M~9!{q'VQ!#My/!#@]$Q3V!#@^'Q!#Mo59!#Mj%Q33Q!#M`4WO2S3X!#M`a!vF:Y!#59DY!vF?!#M[%!#E#$!#MV|E!|i'38!#M%G!w-$9!#F^+S3Z!#Lj+V!uh+;O!#Ev0!#R<&!#Ev;!}#&!$8%$`Q2i!#\/$g01TcS3[O3!$B`'f2f1O3O1S3\!#]w&!s@'1f0!vq%!sj'2f1O2Q3[O3!sQ%S3]Q3\!sF,3f2!sF0g01UC!#]Q%0!xF$!tv%1!tw$000i2I1y!wa$I!s+$!#5m$2Q3]!~_$I!s+$>f0!#=I+g01Udf=Q19f?Q19Q3Z!$:B$!#6O&!sL$TQ2<!sY&!sD-2j!$<1$9O3S3^f4Q2~!s[$!sT'!$:z%!#4V'!sP$i2J1z!tj$J!sV'9!sJ+!sb%!$H0$9O3!sM'!#`y$!|t$_!t#&f0O6Q1?!s1$1O6O1i2K1N!sW$K!}h$^O1ei2L3Esn!xx$L!#5@%8!v|+Q2j!$@b$9!w&&!t^$`Q3!}Z%!t^%9Q3;!tW&9Q3_Q3H!tH%!sD+I!s^&2!yf0>!yf>!sR$!#Qr&?!uN&`!zY+!uS%!|p'Jf2Q19!tB%!sZ'>!#3;&!sW%!t:'!#NH8@!sD,!#MfQ!#4#9Q!#MW1!#^Q83a!#3f,fO!#3f7a!#MWK!#MT&3B!#L{A}!#LM13Cf3!#L:+!s2/!#LFfQ!#LA/cQ1E!#K|$b!#=k-!#K3`b!#?G83R!$/COB!vj-8f0Q3S!#I~'3f!~/$8f2Q1_f3!yB&!#Ix@!#?,$CO1!xK+!#IC&A!$/8&S3c!#IA>WO4S3d!y9-e!y99d!#IAA!t3?!#@:$e!t3Ee!#IAY!s+$DQ3`f0O!w@%A!#3i$i2M2N!#3}$M!s>%Q3NQ3M!#>j%!~&+!#A6E3[!#A6Qf!#A6Df!uf@!#A0+i2N1ei2O1nn10212912<01021112N1112O!v+'212<!s^$Ff0O1!sTG!ux31\f3fUO2S3g!u7-V!u79g!u7B212Ai2P4EGs!$?c$Pi2Q3V!s3&Qi2R2!s2&Ri2S2_!$<U$Si2T4FEst!s4$T!#<U$!#<S/!s/&!sF$8i2U3B!sS&U!sS+1!sS;V4XX!sT&V!sTEW3D!sS&W!sS=i2X1a!u=$Xi2Y2Hv!s2$Y!uC'Z2Sw!s2$Z!si'1!t>6!zn%[3Hss!sS$[i2\2Hm!s2$\i2]3H!tW&]!s+$Gi2^2FE!s2$^i2_1B!s1$_i2`2XX!s2$`i2a1V!s1$ai2b1D!s1$bi2c2HC!s2$ci2d2f!#vp$di2e1u!s1$ei2f2c!uz%fo").
Qed.

Section ELs.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Lemma es_body_break : forall s, snd (st_sbody s flush) = LBreak -> flush <> Z_NO_FLUSH.
  Proof.
    intros s. unfold st_sbody. destruct (snd (st_fill s flush)) as [o|] eqn:Eo.
    - cbn [snd]. intros ->. exact (ef_fill_break s flush Eo).
    - unfold st_srest. intros H. exfalso. exact (decide_nobreak _ H).
  Qed.

  (** the decision, from the state after st_fill ([s1]), its hash ([s2]) and its lazy match ([s4]) *)
  Lemma es_decide : forall s1 s2 s4, STI c0 s0 s1 -> 1 <= ds_lookahead s1 -> SHREL s1 s2 -> SMREL s1 s2 s4 ->
    EG (fst (st_decide s4)) <= EG s1.
  Proof.
    intros s1 s2 s4 HF1 Hl1 HR MR.
    pose proof (STI_facts c0 s0 s1 HF1) as (_ & _ & _ & _ & _ & _ & Hma1 & _ & _ & Hn1 & _).
    pose proof MR as (T4 & Estr4 & Elook4 & Esn4 & _ & _ & _ & _ & _ & _ & _ & _ & Ema4 & _).
    pose proof (TS_fields _ _ T4) as (_ & _ & (Ebs4 & Ewr4 & Est4 & _) & _ & (Estrm4 & Epd4 & _ & Ebv4 & _) & _).
    assert (E4 : EG s4 = EG s1).
    { unfold EG, ebud, Rres, Mloc, olen, nsym. rewrite Estrm4, Epd4, Ebv4, Ema4, Ebs4, Ewr4, Est4, Estr4, Elook4, Esn4. lia. }
    unfold st_decide. destruct (dist_cond s4) eqn:Hdc.
    - pose proof (sdist_stage c0 s0 s1 s2 s4 HF1 Hl1 HR MR Hdc) as SD. cbv zeta in SD.
      destruct SD as (R & _ & Hml3 & Hmll & _).
      pose proof (sdist_send c0 s0 s1 _ HF1 R Hml3 Hmll) as SE.
      pose proof (send_facts c0 s0 HC0 s1 _ _ 1 HF1 SE) as SF.
      destruct SF as (D7 & V7 & _ & _ & Hm7 & Hst7 & _ & _ & _ & _ & N7 & _ & _ & _ & FE7 & XX7 & _).
      destruct R as (T7 & Estr7 & Elook7 & _ & Ema7 & _).
      pose proof (TS_fields _ _ T7) as (_ & _ & (Ebs7 & Ewr7 & Est7 & _) & _ & (Estrm7 & Epd7 & _ & Ebv7 & _) & _).
      rewrite fst_bflush. generalize (snd (st_sdist s4)). intros bf.
      set (s7 := fst (st_sdist s4)) in *. clearbody s7.
      assert (E7 : EG s7 <= EG s1).
      { unfold EG, ebud, Rres, Mloc, olen. rewrite Estrm7, Epd7, Ebv7, Ema7, Ebs7, Ewr7, Est7, Estr7, Elook7. lia. }
      destruct bf; [| exact E7].
      pose proof (EG_fboW c0 s7 0 HC0w D7 V7 XX7 FE7 Hst7 ltac:(rewrite Hm7; lia)) as B.
      replace (if nsym s7 =? 0 then 5 else 0) with 0 in B by (rewrite (proj2 (Z.eqb_neq (nsym s7) 0)) by lia; reflexivity).
      lia.
    - destruct (Z.eqb_spec (ds_match_available s4) 0) as [Hma0|Hma0]; cbn [negb].
      + rewrite (EG_avail s4 Hma0). lia.
      + assert (Hma4 : ds_match_available s4 = 1) by (rewrite Ema4 in Hma0 |- *; lia).
        pose proof (smid_facts c0 s0 HC0 s1 s2 s4 HF1 Hl1 HR MR Hdc Hma4) as SM. cbv zeta in SM.
        unfold st_slit.
        destruct (tr_tally_lit s4 (arr_get (ds_window s4) (ds_strstart s4 - 1))) as [s5 b]. cbn [fst snd] in SM |- *.
        destruct SM as (_ & D5 & V5 & XX5 & FE5 & _ & _ & Hst5 & Hm5 & Estrm5 & Estr5 & Elook5 & _ & SE & Hma5 & _ & _ & _ & N5 & _).
        destruct SE as (TS5 & _).
        pose proof (TS_fields _ _ TS5) as (_ & _ & (Ebs5' & Ewr5' & Est5' & _) & _ & (_ & Epd5' & _ & Ebv5' & _) & _).
        assert (Ebs5 : ds_block_start s5 = ds_block_start s1) by (rewrite <- Ebs5'; reflexivity).
        assert (Ewr5 : ds_wrap s5 = ds_wrap s1) by (rewrite <- Ewr5'; reflexivity).
        assert (Est5 : ds_status s5 = ds_status s1) by (rewrite <- Est5'; reflexivity).
        assert (Epd5 : ds_pending s5 = ds_pending s1) by (rewrite <- Epd5'; reflexivity).
        assert (Ebv5 : ds_bi_valid s5 = ds_bi_valid s1) by (rewrite <- Ebv5'; reflexivity).
        assert (E5 : EG s5 = EG s1 + 6).
        { unfold EG, ebud, Rres, Mloc, olen. rewrite Estrm5, Epd5, Ebv5, Hma5, Ebs5, Ewr5, Est5, Estr5, Elook5.
          rewrite Ema4 in Hma4. lia. }
        rewrite EG_adv1. destruct b; [| lia].
        pose proof (EG_fboW c0 s5 0 HC0w D5 V5 XX5 FE5 Hst5 ltac:(rewrite Hm5; lia)) as B.
        replace (if nsym s5 =? 0 then 5 else 0) with 0 in B by (rewrite (proj2 (Z.eqb_neq (nsym s5) 0)) by lia; reflexivity).
        lia.
  Qed.

  Lemma es_step : forall s, STI c0 s0 s -> EG (fst (st_sbody s flush)) <= EG s.
  Proof.
    intros s HF. pose proof (sfill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS.
    destruct FS as (HF1 & _ & _ & _ & _ & Ews1 & Hnone & _ & _ & Hss1 & _).
    pose proof (ef_fill s flush) as F1.
    unfold st_sbody. destruct (snd (st_fill s flush)) as [o|] eqn:Eo; cbn [fst].
    - lia.
    - pose proof (Hnone eq_refl) as Hl1.
      pose proof (shash_stage c0 s0 _ HF1 Hl1) as HS. cbv zeta in HS. destruct HS as [HR Hlm].
      rewrite <- Ews1 in Hss1.
      pose proof (slm_stage c0 s0 _ (fst (st_hash (fst (st_fill s flush)))) (snd (st_hash (fst (st_fill s flush))))
                    HF1 Hl1 Hss1 HR Hlm) as LM. cbv zeta in LM. destruct LM as [MR _].
      unfold st_srest. pose proof (es_decide _ _ _ HF1 Hl1 HR MR). lia.
  Qed.

  Lemma es_loop : forall fuel s, STI c0 s0 s -> lz_meas s < Z.of_nat fuel ->
    EG (fst (deflate_slow_loop fuel s flush)) <= EG s
    /\ (snd (deflate_slow_loop fuel s flush) = None -> flush <> Z_NO_FLUSH).
  Proof.
    induction fuel as [|f IH]; intros s HF Hmz.
    { exfalso. pose proof (STI_facts c0 s0 s HF) as (D & _ & V & _). pose proof (sv_ain _ _ V).
      pose proof (df_look _ D). unfold lz_meas in Hmz. cbn [Z.of_nat] in Hmz. lia. }
    rewrite sloop_step'. pose proof (sstep c0 s0 flush HC0 FB_CALL_ok s HF) as [_ HC].
    pose proof (es_step s HF) as ES.
    destruct (snd (st_sbody s flush)) eqn:Eb; cbn [fst snd].
    - destruct HC as [HI' Hm']. destruct (IH _ HI' ltac:(lia)) as [A B]. split; [lia | exact B].
    - split; [exact ES | intros _; exact (es_body_break s Eb)].
    - split; [exact ES | intros H; discriminate H].
  Qed.
End ELs.

(** E's arm for slow *)
Theorem slow_E : forall c0 s fl, BFPRE c0 s fl -> dmode s = 4 ->
  EG (fst (deflate_slow s fl)) <= EG s + (if efin (snd (deflate_slow s fl)) then 5 else 0)
  /\ (fl = Z_NO_FLUSH -> snd (deflate_slow s fl) = need_more).
Proof.
  intros c0 s fl (HC0 & HDC & Hp & Hst & _) Hm.
  assert (HF : STI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl]. }
  pose proof HDC as [[D0 X0] V0].
  assert (Hmz : 0 <= lz_meas s) by (unfold lz_meas; pose proof (df_look _ D0); pose proof (sv_ain _ _ V0); lia).
  pose proof (es_loop c0 s fl HC0 (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as LP.
  pose proof (sloop c0 s fl HC0 FB_CALL_ok (lz_fuel s) s HF (lz_fuel_meas s Hmz)) as [_ KL].
  rewrite deflate_slow_eq.
  destruct (deflate_slow_loop (lz_fuel s) s fl) as [L [bs|]]; cbn [fst snd] in LP, KL |- *.
  - destruct KL as (_ & _ & _ & ->). destruct LP as [LE _]. cbn [efin block_state_eqb orb]. split; [lia | intros _; reflexivity].
  - destruct LP as [LE LN]. destruct KL as [HFL HlL].
    pose proof (STI_facts c0 s L HFL) as (D & X & V & _ & _ & Sl & Hma & _ & _ & Hn & _).
    destruct (Z.eqb_spec (ds_match_available L) 0) as [M0|M0]; cbn [negb].
    + destruct (TAILOK_STI c0 s HC0 L HFL HlL M0) as (D' & V' & XX' & B' & _ & _ & Hst' & Hm' & _ & _ & _ & _ & Hstr' & FE' & XD' & _).
      pose proof (EG_tail_slow c0 L fl (c0'_ok _ HC0) D' V' XX' B' FE' XD' Hst' ltac:(rewrite Hm'; lia) Hstr') as T.
      split; [lia | intros F; exfalso; exact (LN eq_refl F)].
    + assert (M1 : ds_match_available L = 1) by (destruct Hma as [H|H]; [contradiction | exact H]).
      pose proof (TAILOK_lit c0 s HC0 L HFL HlL M1) as TL.
      destruct (slit_tally_eq L) as [Es _]. rewrite Es in TL. fold (break1_st L) in TL.
      destruct TL as (D' & V' & XX' & B' & _ & _ & Hst' & Hm' & _ & _ & _ & _ & Hstr' & FE' & XD' & _).
      assert (EB : EG (break1_st L) = EG L).
      { destruct (tally_lit_gen L (arr_get (ds_window L) (ds_strstart L - 1)) (df_bl _ D) (df_tl _ D) (DX_BQ L X) Hn
                    ltac:(lia) (df_bb _ D) (dx_tfc _ X DeflateState.TL) (dx_tfc _ X DeflateState.TD)) as [TY _].
        cbv zeta in TY. rewrite Es in TY.
        pose proof (EG_tallyf _ _ TY) as E1.
        destruct TY as (T1 & _).
        pose proof (TF_fields _ _ T1) as (_ & (_ & _ & _ & Ema1 & _) & _).
        unfold break1_st. rewrite EG_clear_ma, Ema1, M1. lia. }
      pose proof (EG_tail_slow c0 (break1_st L) fl (c0'_ok _ HC0) D' V' XX' B' FE' XD' Hst' ltac:(rewrite Hm'; lia) Hstr') as T.
      split; [lia | intros F; exfalso; exact (LN eq_refl F)].
Qed.
