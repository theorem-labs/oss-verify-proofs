(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Br_pat Br_qzd Br_qz Br_dpq E_Inst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DJReset () := KReplay.lz_vm "#$_[I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00!t4l?!t4&TaintRel3INV00I47Corelib4Init5Logic2eq!s@49Datatypes4bool00C!tgk7!tg&Ad!u}-CheckK!tQA2C!u378eq_ind_rC!sd;3fst!uT,7Numbers7BinNums1Z!ur?prod00K!sFA1!v:l6ZIface>Z_STREAM_ERROR!t,l5Trees7tr_initC!{7x>set_last_flush!t3y8set_strm!t,y:!t,%atusC56Stdlib6ZArith6BinInt1Z3ltb!tLy7ds_wrap!t+y?set_pending_ou!xtz;!t4-!y~zcset_data_type!y~z!t3$ms!u:~t_total!wQ}=!t3-in!zq}strmK!#6e>!#5}s8MSG_NULL!t#s9Z_UNKNOWN!#4m}!~A$!#3d;op!sC>eqb!w0@2!sD=8positive!sKI3!#6_yGZIP_STATE!t/zINIT!t/~e:!|d$adler!t/l9!t/&Lz:crc32!#=<p!t+,<!u,$!t-&!y_@3!|hs4Z_OK!uIv7lm!uD2!#F^11!#E3A1!#E376!#E3$!u#vCconfiguration_tabl!#:bzds_level!#4z}head!t,y?set_window_siz!vBz;set_matches!t0y<set_sym_nex!#HH~static_len!vH~opt!t0~set_tree_fc!vG~bl!t3~ate@set_dyn_d!t5~!t5-l!t5~!z}&bi_vali!~Hz:!t1&buf!#9lr8arr_fil!#5Yy?ds!wI~!wI'7L_CODES!u:~!zl~!zl%7D!u:~e=ds!~5~!~5%8B!wM&K!v?y!u3$i!#\Bu7arr_se!#9ry7!w;~te9END_BLOCK!v4s6wrap16!#N%<mu!#3;y9ds_!#@a~7ds!#Bu$!uQ<su!#]Wy<ds_hash!uT~3NIL!w^zset_ins_!#cAyC!#EA'_avail!#Io|@!t8,lengt!uGz!#b/$rev!t4~!#>\%inser!#^ezset_looka!#L;~et_block_sta!u@{!#K1$tr!t1~D!yq%x_chain!xg~!#H{%nice!{1%!t3~good!t3~eB!vS'lazy!t7~e9MIN_MATCH!t-zds_w_mask!#ayF1!tS~_bit!#T_y>ds!#Vv~!#Vv$!#;p'mask!t1~ash!vI~=!#>-'hift!wU}lit_buf!wU}Cds!#uq'buf!xg~:ds_sym_e!#b;m!#I_-!#Z<{9!{}+!t-y7ds_prev!y\}!xO-!$/473and!$-mm!tN0!#V$0d!#W6~!#Tz'!t4{!#St-!t2{;!t2%count!z-}he!$&Kz8ds_depth!#ND;2!#Itz;!#}%$!#E>~ds!#GW~!#3t&!#Ik%!#Q};add!{G}high_wat!#x4m!wl1cs!#Om$!$&y{:ds!#kv'!zC=!v~>p!#89z=!z`$!#nm~!#5a$!#Ra~!#Ra$>!#:S%!t3~!~/+ategy!t0l!#>r&Z_FIXED!zA}!$7r~!#=m/!$5^{<!}a+out!#f|k!$H571!}D<>pow_pos_nonneg!#@O74True00!sj<:pow!sf&!$%K<list02I4!sj&9micromega:ZM!s1';!t#%!uu$00K!sRM3!sR6=Ring!sU+5Psatz!$3j-!$Hc2nat01!tBN2!tBK6!sOK4!sO67EnvRing3Pol!$,J=!u4$2!u4N1!wpB1I!sFA!wd76VarMap1t!wV8!sD,1!sD@!y:7!sD,!tF75Tauto8GFormula08I!w7C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L1!y7>5PExpr!sI8!st13Op2!wg8!sp2!|9=!ur%!yX=6option!|0F!tZ$!uLF5!wm<8B!v;&!sH6!{b-CZ!sT$Checker_sound!sXA=!sX0C!zR<4fi!#Syt;!#Sy%!#v^o!t&&<!t&'fill!z^F5!weE3!xWI!spF7!$><=N!yg8!sg24!vMl!$[]&<!$[]%Reset".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* deflateReset                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma aeq_fill (P : Z -> Prop) a b ofs n v : aeq P a b -> aeq P (arr_fill a ofs n v) (arr_fill b ofs n v).
Proof.
  intros [L H]. split; [rewrite !arr_len_fill; exact L|].
  intros i Hi Pi. rewrite arr_len_fill in Hi. rewrite !arr_get_fill. unfold arr_inb. rewrite <- L.
  destruct ((ofs <=? i) && (i <? ofs + Z.max 0 n) && ((0 <=? i) && (i <? arr_len a))); [reflexivity|]. apply H; assumption.
Qed.

Lemma aeq_fill_set (P : Z -> Prop) a b ofs n v k w : aeq P a b -> P k ->
  aeq P (arr_set (arr_fill a ofs n v) k w) (arr_set (arr_fill b ofs n v) k w).
Proof.
  intros A Pk. eapply aeq_mono; [apply aeq_set, aeq_fill, A|]. intros j Hj. left. exact Hj.
Qed.

Lemma aeq_set_fill (P : Z -> Prop) a b ofs n v k w : aeq P a b -> P k ->
  aeq P (arr_fill (arr_set a k w) ofs n v) (arr_fill (arr_set b k w) ofs n v).
Proof.
  intros A Pk. apply aeq_fill. eapply aeq_mono; [apply aeq_set, A|]. intros j Hj. left. exact Hj.
Qed.

(** deflateReset's state, from a state that passes deflateStateCheck *)
Local Ltac reset_open Hc :=
  unfold deflateReset, deflateResetKeep; rewrite Hc; cbv beta iota zeta;
  replace (Z.eqb Z_OK Z_OK) with true by reflexivity; cbv beta iota; cbn [fst];
  unfold lm_init, tr_init, init_block, set_Freq, clear_hash; cbv zeta.

(** lm_init reads the level through its setters; name it so both states' tuples are the same term *)
Local Ltac lvl_norm x :=
  repeat match goal with |- context [configuration_table (ds_level ?t)] =>
    lazymatch t with x => fail | _ => replace (ds_level t) with (ds_level x) by reflexivity end end.

Local Ltac cfg_destruct :=
  match goal with |- context [match ?e with pair _ _ => _ end] => destruct e as [[[g l] n] c] end.

Lemma INV_reset x : INV x -> deflateStateCheck x = false -> INV (fst (deflateReset x)).
Proof.
  ltac2:(KReplay.run1z (kr_t_DJReset ()) [] "#&:Yp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g001VS11f0O1g0035S12g003OS13g003oS14f1!sB$5RS15O3g0062S16Q13Q15!s+$1g006PS17Q!sw$6mS18g007KS19Q10Q18Q!s/'O2S1:!s[$:f0g007kS1;!sA%f3g008KO4Q!s8'g009jS1<g00;AS1=g00<fS1>g00>ES1?!sn$0g00?fS1@g00@CS1Ag00AaS1Bg00CGS1CQ1>!t%$DiS1Dg00FNS1Eg00GmS1Fg00IRS1Gg00K6S1Hf3!ub$LTS1IO2Q1IO2g00M2S1J!s0$NKS1KO2!sA&!s'$S1LO1S1M!sS'OeS1NQ1Lg00QDS1OQ1MO1O2Q1Ln010!s#$2!wD%P!u7$8g00QaS1QQ1AQ1P!tN$R>S1Rg00R\S1Sg00SAS1TO1O1S1U!t3$SfS1Vg00UGS1W!s~1O2S1Xg00VhS1YQ1HQ1XO1!t8%Q!t3&!s7$!so%XIS1Zg00YgS1[!so3!sH$[GS1\Q1SQ!tP']O2S1^O1S1_g00[eS1`O4!sa0!t=%:Q1Qf0Q1`O2!xA/]:S1af1O1f0!xZ-f!s5$!tO1i201xi211si223retn20011!sB$120121122O3O1i231bpB0123g00^US1b!tP$QQ1`!tN$S1cO2Q12Q!{<$^oS1dQ1c!{3$_O!sQ$d!{0%Q!{'$!vI$!zb%!to+Q1aQ1<Q1=Q1>Q!z:'Q1@!vo$BQ!y~%4Q1DQ1EQ1FQ1GQ1Hf4O1!y@,Q1JO2Q!yV5eO1S1f!s8&NQ1eQ1OQ1f!yL%e!yL3g!x:1g!x:&Q1VQ!xy7hQ!xt&h!xt3h!s`+ZQ!xj7Q1]O2O1S1iO1Q1`!ws-Q1iQ!xc2101O3O1!wK+_kg00aRg00c1S1jQ1jg00dPS1kg00f6S1lg00gXS1mg00i;S1ng00j`S1og00lBS1pg00mdS1qg00oIS1rg0110S1sg012WS1tg014:S1uQ1^!vk/vg015[S1w!z+$174S1xQ1v!wN$g018ZS1yQ1IO5O2S1zQ!sN':8S1{Q1z!sN';^S1|!sN+}!sN+=<S1~Q1}!sN'>`S20!sN'21g01@?S22g01A_S2!~=%1C7S24Q21Q2!|a$1DUS25g01F5Q1R!|f'26O4O3!yD/!uK+27g01GLS28Q1Ug01GiS29Q27O1O2O2S2:Q!t8'IIS2;Q2:O1g01JgS2<g01KDS2=!s;$!t=+2g01LgS2>O4O2S2?!uV%Q2;Q2?!uQ$Q2<Q2=!s4&!s['!u^&!t}%@Q19!s%'8!#8%$2A!s-&B!s-$Q19Q!s1$!|g$!s2+0f0!s4$A!s4&1!si+!s4$g01NAS2Cg01OaS2Dg01QKS2Eg01S2S2Fg01TXS2Gg01V9S2Hg01W]S2Ig01YCS2Jg01ZfS2Kg01\QS2Lg01^6S2Mg01_[S2NQ!zL$Q1kQ1lQ1mQ1nQ1oQ1pQ1qQ1rQ1sQ1tQ1u!~HB;!~H3;!~HF2OO1S2P!~H+2OQ1OQ2P!vz$2O!~H22Q!}f02Q!~HA2R!~H&2R!~H2!s7%!~HC!tv/S!x~&1xQ2S!x~%!|D,2T!sD'{Q2T!sD&!|:+2U!sD'~Q2U!yb&!|0,VQ22!zl%Q24Q!s5$O2Q25Q!{e?WQ!{`$Q29Q2W!{['X!sm';Q2XO1!zo'X!zo0!{G'Y!{G-Y!{G0Y!{G6f0O2f1O2f2O2f4!t_4!s'%!|i$aD!sc,S2ZO2Q!s'$!sL+i242p0i254goodi264lazy!#:f%400!#:c$5126i271pi284nice!sG&7!sG'4128i295chain!#;L/1127129O1f0!|n$!|f+!}'+!|u:Q2CQ2DQ2EQ2FQ2GQ2HQ2IQ2JQ2KQ2LQ2MQ!|9k=!|93=!|9G[O1S2\!s8&NQ2[!|9$\!xD%!{&2S2]!{W1]!|9B^!|9'^!|93^!|9S_!|9-_!|94`!|9-`!|94a!|9-a!|94b!|91b!|9Hc!|9-c!|9'd!|9-d!|9,d!|98e!|9-e!|90e!|9\!|#5!{i7!{\7O1i2:1zpB112:f0!{5$!{,+!{M-!{?+2!{?~!{?2?!{?3?!{?GfO1S2g!s8&NQ2f!{?$g!wJ%f!{?3h!z]1h!{?Bi!{?'i!{?3i!{?Sj!{?-j!{?4k!{?-k!{?4l!{?-l!{?4m!{?1m!{?Hn!{?-n!{?'o!{?-o!{?,o!{?8p!{?-p!{?0p!{??3!{C%!td7!{?KO1!z~%!{++!z~0@Q1Af@!yQ+3!#KP%!{,]s!{,Af0Q1N!{+,B!{+3B!{+9S2q!wX1rQ1OQ1AfBO1!#;E$sQ2r!z~3t!zD1t!zD&S2u!{%9!z~'t!z~+2u!zqJ!zn-t!zn0S2v!sD,{!sD,!zn'!zk-t!zk2!yv'v!z]+!xw:!zZ+t!zZ%!zW-t!zW,t!z#/S2w!zZ$S2x!tR+2x!tM$w!tM&f4O2f5!zCUO1f0!w9$!wg$A!#I#$y!~^&!yw~!yo0C!yo3C!yo;z!u2/S2{!u-&C!yo'|!xy%f0!yJ7S2}O!yM$2z!sM,!yG7S2~O!yJ<!tk&!yI+30!sC,{!sC+!yH%S31!sC,~!sC'!yJ&S3!xl,30!yM'S33O!yPA!ud$2S34!yR-!t%$!yQ$!t3%!yP+35!yP%36!tW+36Q1IQ35!tS&7!yO&6!y[&!tM<!yS;1fB!y;{2|Q1VO!wz+ZO2S38O!wa4!wI$!w1$!vq$!v`<!vQ$!v$$!ulbAQ12!w?$9f`!w5&S!s%O!#Tv$39O1S3:O1S3;!s7%<!{-$!s$-S3=O1S3>O1S3?O3S3@!tH%g01bdS3Afa!tM$g01dDS3BQ!s%J!tO%O1S3C!t@3!tH,DO3S3E!t>+diS3Ffb!ue%3CO1S3GO3S3H!sH+fIS3Ifc!v/+3>!so%JO3S3K!vQ'=fdO1Q!uD%L!sb+gnS3MfeO1Q!tF%N!s@+iQS3OffO1Q!t>%P!s@+k4S3Qfg!t`&B!vx/RO1S3SO3S3T!sU+lXS3Ufh!sU&!vv$VO3S3W!sH+n=S3XfiO1Q!u&%Y!s@+ogS3Zfj!t9/!w-ER!vz;!tr%[O3S3\!t1'21HS3]!s1%2`S3^fkO!{8$!tX$_!v\&!sH'4@S3`fl!sH%!vi$a!sH/Q2;fm!sC-b!se25^S3cfn!t/-dg027CS3e!sm01xfo!#@x$!ul8:!uI3fO3Q!si1g027^S3g!sn&!sH6Q1{!t34!zT&S3h!sw79DS3i!sw'!sH5Q1~!sw0!s%&!|{$j!t#'k!t#7:jS3l!t#'!sH8<NS3m!t+-;O1S3n!sP7>0S3o!ul/!sE1?NS3p!sE-O2!s$1S3qg02@mS3rQ1Ig02AIS3sfp!#7{$tQ!s='BkS3ufq!s=%vQ3e!s@+DNS3wfr!t0%rQ!s2%Q3s!s9%O2S3xQ3rg02EnS3yQ3sfsO1Q3ufs!y,'2S3z!sx/FKS3{ft!sx+!s2$!sO$O2S3|!sN+GoS3}Q1Hfu!w4$2S3~!sm/IQS40fvO1O2g02K2S41Q!s7%g02KNQ1U!vy$<O1S42O2S4!v;$S44!sk/KkS45fw!tZ$41Q!s2%Q!sQ'6!sQ/MOS47fx!u,'!s2%!#4Q&BQ!#6s&S48!sc%9!sc/O5S4:fy!sc+!s2$Q!sQ';!sQ/PZS4<fz!sQ+!s2$g02R<S4=!sV%>!sS+STS4?f{!v=$4!#7{%Q4?f|!#A0$3!~u+U5S4Af!#gl$O3pB1000S4B!so+VZS4CQ1Hf}!w3&4Dg02X=S4E!#C>~CQ1>f~!#C>2~!#C>94F!#</-S4G!#C>%~!u&'H!#=~'4F!#=~$4!sT$!#Ba9~!#Ba04J!sC,{!sC+!#Ba%4K!sC,~!sC'!#Ba&4L!#A{'4J!#Ba'4MO!#>L9!#Ba&~!u,%N!#Ba-~!#Ba'~!#Ba/4O!#Ba$4P!tW+4PQ1IQ4O!tS&QO2fpO2fqO2foO2fnO!#?sKS4RfM!yU&29Q4R!#<J&4SeQ4Sef!#<Q%Q3A!sC&DO3S4TeQ4Tef!#='&3F!sC&GO3S4UeQ4Ueg02Y\Q1UQ!};%VQ4!vu%U!{E%1I!s?$!s<&43O2S4W!z]%!zc'X!sN&1UO2S4Yg02ZDS4Zg02Z`!t#%f1O3pB0000i2;2HapB012;S4[Q4YQ4Z!t6'3O2!t$+!sF$\!x<$8g02[DS4]g02[dS4^g02\PS4_g02]<S4`!sI%]eS4aO2S4bg02^DS4cg02_0S4d!wQ$bg02_Y!sQ%`!#n6$\!#U7&!si'`cS4eQ4eQ4a!zp'fO3O3g02aBS4gO!v$$]Q4^Q4_Q4bQ4cQ!t,'Q4fO3Q!sJ%g02anS4hQ4^O1!sg&bNS4i!s7$g02bnS4j!s^$!s+,g02cLS4kQ18O1f2!sA3jQ18f2O2f2Q!sJ&O4!s2/!s41f1!s2,g02dHS4l!s5$g02dfS4mg02eJS4n!s;'f5S4og02fTS4pQ4pg02g4S4qg02gTS4rQ!sQ&Q4oQ!sG$Q!sB$h8S4s!tp%hcS4t!vv$!zn$ug02iFS4vg02imS4!}P%SQ1SQ!#=5%2!ti$jPS4xO7g02k0S4yQ4pO1Q4m!t>7Q!tU9Q!tP$Q!t0&TO2S4zg02kRS4{Q!ta%3?O2O4Q4xO7Q!t2+!ss>g02l9!s{$!uH%!{@$|Q4zO3Q!s{,JO2S4}!s~&O8O!s]$\!s|,qO2S4~g02m>f0f2Q!$#k%dO!$#`'2n0f0!#Tv$dO3dg02n!{Z%If1O3O4S50i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x!#|f$?i2@4__x2!s4$@!|\%!||%f1!tT&8f!#3P$!#3c&8Q1U!t`$3J!#9~&!}K-?!s+$@f0Q4?p+01BO1Q29!s0&f5fPO4i2A7__arith!ta$Ai2B6__sat0!s6$Bi2C!s6%1!s6$C!#;\&N!tA$eS51!#4]&I!#4]%JO3S52eQ52efI!tw'=!#5\,53eQ53ef!#Kk%Q3M!#5\,54eQ54efG!sC'O!#5\,55eQ55efF!sC'Q!sC&SO3S56eQ56ef!#M4%Q3U!sC&VO3S57eQ57efD!sC'X!t|/8eQ58ef!uS'3Z!sC&[O3S59eQ59efB!sC']!s+$^!sI$!#Hy&5:eQ5:e!#Q:'!sK&`!sK+!un$;eQ5;eQ16!sI,4PO2S5<Q18!xN&0!sR$!xq$:S5=!sS0!#:n$O2Q5=f@Q5<g02o;S5>!sB,Q!#:v%O6!t-'QO2g030WS5?Q!#;'2O6S5@!u$02;!u$1AeQ5Aef?!uM1c!ur1BeQ5B!uM1!#>0$O!s[%!#J#0!#=1$!#>t&p+01@!#>w05C!#>2'5D!#HX%S5E!sn33g!sb&!sI+F!sI+f0!#KJ73i!sY-hO3S5G!#Km3!#?z%!tf-!#?}&5HO!#KH7Q3l!s}-!sF7m!sF-!#K^4Q3o!u@1!sC1p!sC1!#KP%5I!#K]+!yC%!wF1~!wF0!v\%!v?-!wm+!v/3J!sO$G!vh0kO3Q!t>B4JO2S5K!t=&!s`+!#Pg%!tG%!t&4!tz+!v]2!t:5S5L!uU1x!{o'Lf>Q5KQ!{C%!#E[3!{m,MO2Q!|7%!#E%+!sD,LO2!si'!#Ed2!sK,K!sK,!#FN2O6S5M!uN4x!|5+!#Sg53g!sD?1{!sD+!{-8!sD?1~!sD+!zk8!sD@m!sD+!zg8!u&0!ze1!sA/O!#S?25NeQ5NeQ!#BD%Q!#B;%!#A,&Q!#@~%!#>rAuQ4vQ4u!#=Z%S5OQ4~Q5!#:G$<!#<O$!#<F$!#Fb&IO2S5Pf!sH%AQ5PeS5Q!sC&3s!u$$S5RO2S5SeQ!s&$!sD+u!sD&TO2S5UeQ5U!u4Dg0324S5V!u985OQ5OO7!u$=eQ5PQ5PO2S5W!u$,WeS5XQ!#R/&Q3w!te&YO2Q3rQ5YQ5R!w$%ZeQ5Z!w$ag032X!w0'uO3!w5$!#Ai&!w2?3y!w5'!#BF$5[!u8,[eS5\!sK&5RQ5T!sK+]eQ5]ef!#U1+Q3!{]%S5^!uU&^!#Wp&5_eQ5_ef!#AG%Q3}Q1H!sS&`O1O2S5aeQ5aeQ4VQ4XQ4[Q4\!v'D!wr=!zGBg033;g033b!s6$|g034E!#W\$3!#E9&!xZC4WO2S5b!vH'!s+$B!s+$CQ5beS5c!v7,40!ub&d!#OD$5d!#YM&5eeQ!s&$!sT/5!sT&f!sT&f!sT+geQ5ge!v7[!}UEg034cQ!#HZ+!#at$!#g#$5hO2!s>,!#O4$O3S5i!yx+!t,?5i!zM$!se$48!#J@'!w,A!v-%2<Q5h!#US,5j!yu&j!#[{%!zl+!sY,Z!sI%2Z!sI&eS5k!w$-7!w$&l!sp&l!#\m&5meQ!s&$!sT/:!sT&n!sT&n!sT+oeQ5oef3!sS-<!sS&p!sS&pQ!#]@%5qeQ!s&$!#4S&4?!sQ&rO2S5seQ5s!#7W&!}E%3S5t!#6rd{!#6r+!w2<5t!{-,0000Q5tQ5t!#KR$eS5u!te&5rQ!#_/+Q4A!#^L~CQ1>p+01@!#^O1!#Ca+O!#^R35v!#Zf/5w!#^R$!#@/&!yS$x!#^U'5v!#^U$5yO!#^U35CO!#^=+!#Fd-!#^@%5zO2Q5HO2Q5DO!#]o@!#AU'S5{!#]r,!s{'2<Q2=!t0+!{K,|!#]x$5}!tW+5}Q1IQ5!tP'~!#]t%r!#^$%oO!#]xK!#d$060eQ60ef0!zV'CQ!#7;%61eQ61eOOi2D7iv_aoutpB012Di2E5iv_po!s5$Ei2F7iv_pend!s7$Fi2G8iv_stra!sX%Gi2H6iv_pvl!s6$Hi2I5iv_m!s5%Ii2J6!sW$!s6%Ji2K5iv_o!s5%Ki2L6iv_ain!s6$Li2M5iv_hw!s5$Mi2N5iv_s!sT%Ni2O6iv_ins!s6$Oi2P7iv_look!s7$Pi2Q!sV$!sF%Qi2R5iv_!tJ&Ri2S5iv_b!s5%Si2T!t:$!s5%Ti2U!uq$!s5%Ui2V5iv_w!s5%Vi2W9iv_sym!v&'Wi2X!up$b!t<%Xi2Y6iv_l!s6&Yi2Z9iv_hshif!vK%Zi2[8iv_hbit!sK%[i2\!s8$mas!u:%\i2]!s8$size!s8$]i2^6iv_wsz!s6$^i2_8iv_w!sl+_i2`!s8$!sl+`i2a!s8$!sl+afMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0ONn1!$+#$101N112a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D!$%T{s!$%T+q!~}%6!$4[=!$6m%!#R['63!sC,{!sC+!}h&64!sC,~!sC'!#QU&6!$4^+63!#SH'66O!#3c@fB!}_%7!#jT-B!#jT'B!#3Z/68!#3Z$69!tW+69Q1IQ68!tS&:!$4d^S6;eQ6;e!$-=~Q2|Q1WO!$-='[O2S6<O!$-=~!$-=J3@Q3EQ3HQ3KQ3LQ3NQ3PQ3TQ3WQ3YQ3\Q3_Q3aQ3bQ3dQ3qQ3tQ3vQ3xQ3zQ3|Q3~Q44Q46Q49Q4;Q4>Q4@Q4BQ4DQ!#s}y4H!vi+4F!vi&=!vi54JO2!#SE$4LO2Q!#r#;4NO2Q4PO2Q!#q3_6>!#q3-6>!#bU&6?eQ6?!#q3/!sC%DO3S6@eQ6@!#q3/!sC%GO3S6AeQ6AeQ!#cr-!sD%JO3S6BeQ6B!#cr/!tC-CeQ6C!#cr/!tC-DeQ6D!#cr/!tC-EeQ6E!#cr/!sC%SO3S6FeQ6F!#cr/!sC%VO3S6GeQ6G!#cr/!t|-HeQ6H!#cr/!sC%[O3S6IeQ6I!#cr56>!#U2$!sh$JeQ6J!#cr5!sK'!un$KeQ6KeQ!#b>4!sL0LeQ6L!#b>5!t>0MeQ6MeQ!#YX7!sO'!#YX8!sD>1{!sD+!#YX8!sD>1~!sD+!#YX8!sD?m!sD+!#YX8!u&/!sA0p!sA/!#YX36NeQ6N!#Wh-s!sV$S6OO2S6PeQ6P!#X-0!sD%QO2S6ReQ6ReQ!#Vh1!sG%SO2Q3rQ6SQ6O!t8%TeQ6TeQ!#U+'6OQ6Q!wt%2S6UeQ6U!#U+2!sq%V!sq&V!#U+&6WeQ6W!#U+2!sS%X!#9h$YeQ6Y!#R=10!sI&Z!#R=$6Z!#R=&6[eQ6[!#Rk3!sT%\!sT&\!sT+]eQ6]!#Ni17!sT&!#W$%6^!#Ni&6_eQ6_!#O?3!sT%`!sT&`!sT+aeQ6a!#O?2!sS%b!sS&b!#O?&6ceQ6c!#O?0!sQ%dO2S6eeQ6eeQ!#M['6dQ!#M[~!#M[$5x!#8&'5v!#8&%fO!#LU8!#L:E5{O2Q5}O2Q!#K=mgeQ6g!#K=/!yL'heQ6heOOpB012D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!sn%P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!#Ge~!#Ge~!#Gel!#B|&q!z5&i!z5563O2Q64O2Q65O2Q!#Fd;67O2Q69O2Q!#EpbjeQ6jen0112301!${9$pB212!$SS~!$SS'A!$7;2A!#Wg8!u+/S6kQ2yO2S6l!$Y|/6lO!$Y|%6m!$Y|?!sO%!#Jp$m!$Y|S!sd%!#LH,n!sD,{!sD,!$Y|46!$ai2!#LD&n!$Y|J6lO!$Y|1!sz$!$Y|$!t,%!#LA+o!#LA%p!tR+6pQ1IQ6o!tM&!yD$4!$iZ%1O!yLPqeQ6qe!w?%!wz%!$Yz~!|P%{Q2}O2Q!$X=6!#LC~!#LC7!$VH~!ua$1VO2Q!$V=~!$V=M!#N~~!#N~xG!v^%!$Bu6!#Ns~!#Ns6r!#Ns/r!#MV'seQ6s!#Ns0r!#MV'teQ6t!#Ns0r!#MV'ueQ6u!#Ns1r!#Lu'veQ6v!#Ns0!tC,weQ6w!#Ns0!tC,xeQ6x!#Ns0!tC,yeQ6y!#Ns0r!#Ns'zeQ6z!#Ns0r!#Ns'{eQ6{!#Ns0!t|,|eQ6|!#Ns0r!#Ns'}eQ6}!#Ns6r!#M[,~eQ6~!#Ns6r!#NM+70eQ70!#Ns7!sL/1eQ71!#Ns6!t>-72eQ72!#Ns:rO!#Ns>!sD=1{!sD+!#Ns9!sD=1~!sD+!#Ns9!sD>m!sD+!#Ns9!u&-!sA0p!sA/O!#Ns273eQ73!#Ns1rO1S74O2S75eQ75!#Ns1!sD$6O2S77eQ77!#Ns4!sG$8O2Q3rQ78Q74!t8%9eQ79!#Ns,74Q76!wt%2S7:eQ7:!#Ns3!sq$;!sq&;!#Ns&7<eQ7<!#Ns3!sS$=O1O2S7>eQ7>!#Ns4!sI$?!#NE$7?!#NE&7@eQ7@!#Ns4!sT$A!sT&A!sT+BeQ7B!#Ns4!sT$C!tz&C!#NE&7DeQ7D!#Ns4!sT$E!sT&E!sT+FeQ7F!#Ns3!sS$G!sS&G!#Ns&7HeQ7H!#Ns1!sQ$IO2S7JeQ7J!#Ns,7!#w7$!s4&!#Nszw!#7w$!#t?;!#Nh~!#Nh=7KeQ7K!#Nh/!yA'LeQ7L!#Nh~!#Nh~!#Nh~!#Nh~!#Nhgr!z&%!#oD6!#N]~!#N]77MeQ7Me!#ED~Q2{!#QQ$!#mD~!#mD~!#mD~!#mDGG!v^&!#m9~!#m9H7N!#ED-7N!#D#&7OeQ7O!#ED/!sC%DO3S7PeQ7P!#ED/!sC%GO3S7QeQ7Q!#ED0!sD%JO3S7ReQ7R!#ED/!tC-SeQ7S!#ED/!tC-TeQ7T!#ED/!tC-UeQ7U!#ED/!sC%SO3S7VeQ7V!#ED/!sC%VO3S7WeQ7W!#ED/!t|-XeQ7X!#ED/!sC%[O3S7YeQ7Y!#ED57N!#D+,ZeQ7Z!#ED5!sK'!un$[eQ7[!#ED6!sL0\eQ7\!#ED5!t>0]eQ7]!#ED9!sO'!#ED8!sD>1{!sD+!#ED8!sD>1~!sD+!#ED8!sD?m!sD+!#ED8!u&/!sA0p!sA/!#ED4^eQ7^!#ED07NO1S7_O2S7`eQ7`!#ED0!sD%aO2S7beQ7b!#ED3!sG%cO!#AR$cQ7_!t8%deQ7d!#ED-_Q7aO!#ED&eeQ7e!#ED2!sq%f!sq&f!#ED'geQ7g!#ED2!sS%h!#?%$ieQ7i!#ED3!sI%j!#Dn%j!#Dn'keQ7k!#ED3!sT%l!sT&l!sT+meQ7!$<|27!sT&!$<|%7!$<|'7oeQ7o!#ED3!sT%!$<}%7p!sT+qeQ7q!#ED2!sS%r!sS&r!#ED'seQ7s!#ED0!sQ%tO2S7ueQ7u!#ED-tQ!#ED~!#ED+WO2Q!#m-~!#m-V7veQ7v!#ED0!yA&weQ7w!#ED~!#ED~!#ED~!#ED~!#EDj!z&$!#l{~!#l{J7xeQ7x!#l{~!#l{36k!#l20k!#l2&7y!#l2@k!#l2'7y!#l2Tk!#l207zO!#l2-k!#l2<k!#l287z!#l2KkO!#l22k!#l2+k!#l2/7{!#l2$7|!tR+7|Q1IQ7{Q!#l2c7}eQ7}!x[v!%V,Q!$KM2f@!#raE7~O1S80!s8&NQ7~Q1OQ80O1O2Q7~!%G118!%UK081O!%V,?8!y{'82O!s`22O!%V,P83!z3,83!z30O2S84!z3,84!z32S85!z6,85!z62S86!%V,/!s5$O!%V,B87!zG,8!%p6&88!zJ,88!zJ+!s1$!%V,389!tc&2;Q89!tc&!sV%9!sV0!z^&2!zb&1!%V9$!td7!z^:8:eQ8:ei2b1cpB012bi2c1!$Kl$ci2d1!$J6$di2e1g!s1$ef1f0!%Vi'701!%Vi$:12:!sF$7!sF97!sFH2127Q!%qg0Q!%rK$!%gq~!%gqH9!|Q39!|QF8;O1S8<!s8&NQ8;!|Q$<!x+$8;!|Q3=!{o1=!|QB>!|Q'>!|Q3>!|QS?!|Q-?!|Q4@!|Q-@!|Q4A!|Q-A!|Q4B!|Q1B!|QHC!|Q-C!|Q'D!|Q-D!|Q,D!|Q8E!|Q-E!|Q0E!|Q7!%gq~128!%pF8e!{R$aQ1_O1S8F!s7'!&+5'!&%%&8FQ1`O4O3O1S8GeQ8GeQ1cf0O6i2f1H!|F$fQ!&+p3Q1c!&+qP2!{I32!{IGHO1S8!$kG%1NQ8H!{I$I!{I%H!{I3J!zg1J!{IBK!{I'K!{I3KO!&+qH8LO!&+q28L!&+q9eQ14f2O1f0O6!vn/g035Ff2O!sK%i2g2H!#6,$gi2h1!#Ic$h!s+$0o").
Qed.

Lemma reset_REL W C B bnd ms pm x1 x2 :
  REL W C B bnd ms pm x1 x2 -> INV x1 -> deflateStateCheck x1 = false ->
  REL W (fun _ => False) B 0 ms pm (fst (deflateReset x1)) (fst (deflateReset x2)).
Proof.
  intros R I1 Hc. pose proof (r_clean _ _ _ _ _ _ _ _ R) as EC.
  assert (Hc2 : deflateStateCheck x2 = false)
    by (rewrite <- (clean_eq_fieldT deflateStateCheck _ _ EC ltac:(intros; reflexivity)); exact Hc).
  pose proof (iv_hsize x1 I1) as HS. pose proof (iv_hl x1 I1) as HL.
  destruct R as [RC RW RH RP RCH RB RL RD RBL RMS RPM RG1 RG2 RG3].
  pose proof RP as [LP _].
  unfold deflateReset, deflateResetKeep. rewrite Hc, Hc2. cbv beta iota zeta.
  replace (Z.eqb Z_OK Z_OK) with true by reflexivity. cbv beta iota. cbn [fst].
  unfold lm_init, tr_init, init_block, set_Freq, clear_hash. cbv zeta.
  (* the wrap tests first: with them gone, both level reads reduce to the level field *)
  dsr. eqc_goal EC.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; dsr; eqc_goal EC).
  all: match goal with |- context [match ?e with pair _ _ => _ end] => destruct e as [[[g l] n] c] eqn:E1 end.
  all: cbv beta iota.
  all: try match goal with |- context [match ?e with pair _ _ => _ end] => destruct e as [[[g' l'] n'] c'] eqn:E2 end.
  all: cbv beta iota.
  all: try (assert (Eq : (g, l, n, c) = (g', l', n', c'))
              by (rewrite <- E1, <- E2; first [reflexivity | f_equal; apply (clean_eq_fieldT ds_level _ _ EC); intros; reflexivity
                                             | f_equal; apply (clean_eq_fieldT ds_level _ _ (eq_sym EC)); intros; reflexivity]);
            injection Eq as <- <- <- <-).
  all: dsr; eqc_goal EC.
  all: constructor; dsr;
    [ unfold clean; dsr; eqc_goal EC; reflexivity
    | exact RW
    | apply aeq_set_fill; [exact RH|exact I]
    | split; [exact LP | intros i _ []]
    | unfold chain; split; [|intros p []]; intros h Hh; dsr;
      rewrite (cleared_get (ds_head x1) (ds_hash_size x1) h) by lia; unfold cv; split; [lia|left; reflexivity]
    | exact RB
    | apply aeq_fill_set; [exact RL|unfold END_BLOCK, L_CODES; lia]
    | apply aeq_fill; exact RD
    | apply aeq_fill; exact RBL
    | exact RMS
    | exact RPM
    | unfold MIN_MATCH; intros; lia
    | unfold MIN_MATCH; intros; lia
    | exact RG3 ].
Qed.
