(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/U/F_fmt_fp_pre4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 5 of its 405 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 6 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFPU.P Require Import F_memset F_memcpy F_fwritex F_pad F_divtf3_main F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_pre4 () := KReplay.lz_vm "##csI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>tC!v878eq_ind_r!s`<6modulo!vv82eq!w849Datatypes4bool!w=>3ltb!sC<4lxo!tc=4land!t#=ad!sC=9ltb_spec!u/=7reflect00K!uRA!w6=6ltb_lt!sF<7div_mod!w[83not!ym@!tF=3mul!sC=div!sC<=mod_pos_bou!vz>!sM$neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!yx;1!wo<:comparison!y~>7!sL%!~B=>pow!uq$nonneg!{Q84True!t3>:pow!sf&!yK=list02I4!sj&9micr!v1$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!zd@!t_L2!vP<3nat!sEC1!vBN2!taK5!sOK7!tLN1!y0B!{O=!sF%!x|76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|37!sJF4K!uHL1!|7>5PExpr!t@8!sI2!|\?N!zyF3Op2!yz?!v\$!sF=6option!t78!tx2!sIF3!sIE5!wKF5!ulI3!sqF3!sqI5!u/E6!{#<8B!t<&!sH6!~t-CZ!sT$Checker_sound!sXA=!sX0!sR6!}d&4f!|O5!#:_$5False!#@aC2!#@a@geK!tv@!#5F/!#96C2!sGC3C:9OSSVerify6!s|$s4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP3Lib7ZBridge<zb_lxor_sign!t3tSFModel8land_W64!#Cl76!#HI$!tKj5GzFPU1P=F_fmt_fp_pre47gadj_!#L0>b2zC!y$<and!#Hp<3leb!u3~e4:!u3&_eq!tS=eq!tp=9le!#Ia%!tv~e4?!y_+_lt_m4!t;~e4<!t;/!yR~!yR'c1!t3~!t3+2!}9o1P<FmtFp_splitH9!t1%ondC45stdpp9bitvector;definitions8bv_swra!|;>sub!#8lD4!uBo2SF;SFW1_lemmas:!to$32_eq!w]~e48!xj&!#8\<3max!sC<8max!}/$!#V48or!#E%G6!~7>and_comm!tQ=!sI$0_l!#Sh8iff!#<359SatDivModCZ_mod!#O7%!s,&!sWCdiv!sW1!uZF9!#Ql<mod_ad!#8n~e45rot1!#5t~e48!t1$!#7j>6shift!#[3<3abs!sC<;lt_ge_case!sK=8abs!zN$!#?5~lxor_on!tU?!sI$0!#_S=?!v%%!ya$pow2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Lemma lxor_sign_lt : forall x y, (-2^63 <= x < 2^63)%Z -> (-2^63 <= y < 2^63)%Z ->
  (Z.lxor (Z.land x 18446744073709551615) 9223372036854775808 <? Z.lxor (Z.land y 18446744073709551615) 9223372036854775808) = (x <? y)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#$W8p%1p%2p%3p%4p'2g0000S10Q10g000NS11g000iS12g001Eg001bS13g002?S14g002]S15g003BS16O1O1S17Q!s@$3gS18Q!s%0!sG&9O1!s/%:O1S1;O2S1<O1S1=f1O2g004LS1>f1Q1<O2O2S1?Q1?g004hS1@!ti%5FS1Af3Q13Q!t=$Q15!s%4!t;&BO1S1C!t@'DO1S1EO2S1FO2S1G!su&fS1Hg006@S1Ig006`S1Jg007=S1Kf0!t/:!s%~!s%aD!ud%!s$~!s$4S1LO1S1MO2S1NQ1Kg007[S1Of3!v[$8!s%~!s%u:!ufE!s$sS1P!s,%QO2S1RQ1MO2O2Q1Jf4f3O2S1SO3i201zpB0120Q!{o$Q1Af2Q!{0%T!s6$HQ1IQ1JQ1KQ1Af4!sB&U!su$Q1NO2Q1SO3!sj2g0089S1VQ1G!}%$!s\$!su/f0!sw$!sD%S1W!sm9Q1VQ1T!sh9!sE'U!sE,f0!sm0g008Vf3f2!~`$99S1XQ1>!s7%Q1J!s/%S1Y!s[$!s{$!sF$5f4O2!t54Af7!tQ&!u#$Z!u~&[!sF,6!sF,!s0$O2f1O3f1Q1>f6f5O2S1\!u7$0Q11!v#,1f0O2S1]g009\S1^O3Q1>f2f1O2S1_pB1000Q1>!sN%!s],!sG&`Q1^O3!sL%S1aQ1_!sI'Y!s@-g00:<!sh%f0n20010!s#$12!s-%0i211m!vT$1i221n!s1$2!t|'apB1121!s+$2f!w_+Af8!v1/b!v1&cQ1[g00:\S1dQ!s<&g00;=S1e!tk$0Q1Fg00;VS1fO3S1gO1S1h!sA'!t#$9!t#/iQ1Vg00<4S1j!sa%<QS1kQ1i!w-&!t_$!s3%S1lO2!um-<nS1m!sC'Q1>Q1f!sN&n!wL$2!s7$!uF':!tE/o!sO&p!s_&p!t<&!t&+=US1qQ!sN&!sI$FQ1fO2S1r!t&$!s7%!t&';!t&/s!t&&tO2!tR$t!s_$!t&-><S1uQ!sN&Q1g!v<'k!st&<!st/v!st&wQ1f!ur->bS1xQ!sD&!sj-!t`'=!sj/y!sj&zQ1y!sj'!t=$!s?%!s_0>!s_/{!sF,dQ!s4+!x=1?!sW/|!s;$j!v;$kQ1|!vu&!t,$!s3'!tP,m!s;'Q!wx8@!t$/}!u:&~!wU&~!st&!sr'qQ!sI&Q!wh8A!sr-20!sr%21!wh%21!wh0Q1uQ!sI&!wc6B!so/!#4h&!w`+Q1xQ!s<+!w[4C!sb/3!s3%23!wX/!s<&S24!s_0D!s_/5!sI&6!w^%fE!sC&!w]&fF!wJ/fF!vF&Q1A!s2+!wH-!s:&!wG2fG!t2&7!w4%2!#5v$!w4-!sH&!w32fH!s^&8!vx&8!vx3!sH&!vw/fI!vd6!s;+!vc,fJ!s9$fJ!vO-!s:&S29!sJ&K!s6&:!v;&M!v;2N!v;0N!v;-!s2%S2;!v>1N!v>8O!sS&<!v>&<!v>4O!v>8P!s^&=!v>&=!v>4P!v>5Q!s[&>!vA2Q!vA5R!sQ&?fR!vD/!s=%!sJ&S!s3'f5g00?HS2@g00?bS2Ag00@HS2B!#6H&!uo$eS2CO1S2D!ux+!#:L$>f!|3%O2S2Ef=Q!sL%F!sL,!xs$>!#9?%O2S2GfE!sL&H!sL,@!sL%@!sL+IfM!sL&J!sL,H!sL%H!sL+Kg00@iS2LQ17Q1;O2S2M!#8R&7O2S2N!wt';O!#8k'<!w0'S2O!s/'P!sN'!s\$Qg00AQS2Rg00AmS2S!t,%f1O3pB!#<<$32HapB0123S2TQ2QQ2R!si'!t-+pB1!sF$UQ!to&EO2S2VQ!td,E!vz$!tS'W!s/'X!sw&!tG&E!tG,!tA'Y!tA1F!tA3Zf1Q2@Q2AQ!x6&7!x6$2NeS2[O1S2\Q2Wf4Q!s3%]Q2Op-0!s%+!y:$!s%<g00BQS2^g00C1S2_g00C]S2`g00DIS2a!sI%E2S2b!s1&[S2c!s1%F<S2d!#M}$2S2eg00FZS2f!sC%GCS2gQ!s%:g00GbS2hO1O1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO2S2qO3S2rQ!tc$Q!t6$Q2oO2S2s!s:1mO2S2t!s:'b!s+$e!sC'kO2S2uO3!sY1jO2S2v!s4'hO2S2wO3!s$'Q2`Q2w!s+$!sz8gQ2pO1S2xO2S2yO3S2z!sP'q!sY4sO3Q2u!t#/g00HAS2{Q!w5'HmS2|!s1%IVS2}Q1!#Q8'L!vQ%~O2S30Q2wO3S31!t2'|Q10Q3!uK+iO2S32O3S3!ud2!wO+xO1S34O1S35O1S36O2S37!u14s!s^'lO2S38!v6,g00J?S39O2!s$'g00JkS3:Q2_O1!sG$KKS3;!s5$g00KkS3<!ts$!s+,g00LIS3=Q10f8O2f4g00LgS3>Q10O1O4f2!sT'!sI$:O2f6Q!sD+O4f1!st/!sL&9O2f5!sL,f3!s>&7O2O4O4S3?g00MES3@!sH$g00McS3Ag00NGS3B!s;'O2S3Cg00OQS3DQ3Dg00P1S3EQ3AQ!sL&Q3CQ!sB$Q3Eg00PQS3F!sB:Q5S3G!sB;YS3H!v+%RDS3I!s1&gS3J!xl$7O2S3Kg00SJS3L!#U8$3S3Mg00ShS3NQ!sN&fO2S3OO4g00TOS3PO7O6S3Qg00ToS3RQ3DO1Q!tT9Q!tO'UQS3S!st$!#ZP%2S3TQ3Ng00V4S3U!sL%VWS3V!w8$MQ!sU&5!sX$!#Yp'3WO1O2O3!sE&3WO2S3XO3S3YO4Q!tj$8Q!tb+!vp8!s=<QQ!uCG!tg'BO2S3ZQ3NQ!u4$Q!u/38Q1BO1S3[!t}-19O2S3\O3S3]!t}Kg00W:S3^!t`9!tw@Og00W^S3_!vk-!wB&`!tM&g00XES3a!sm7f<O6O7S3b!vo~!vo$!v^%\Q!za$Q3KQ3L!#X~$3S3cO3!w&=C!vz%`O3!vl+S3d!t}D!vj:!u{9=O6!x~H6O2S3eg00XiS3fQ3M!ta'7S3g!v`~!v`-XQ!vMA5!}4+!|R&e!vW0h!ttD!tR@TQ3fQ3Z!sw&S3i!wNq>O6S3j!tRBZ!tR$c!wA+!tQ[!#4{@YP!t;$cO2S3kQ3_Q3T!t@&!u3;?O6S3l!t^/!u=@e!u=$!}Z'O8!s$3g00Z3!sg,EO2S3mg00ZUf0f2Q2@Q1IQ1^O!#[t%g00[Gf0!#^4$^O3dg00\3!y%$ff1O3O4S3ni244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x!#_k$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x1!#Fn$@i2A4__p!t[%Ai2B4__p!t[%Bi2C4__p!t[%Ci2D4__p!t[%D!#FRLQ1gg00\RS3o!#HS%3p!#P;%3!#P;'f:O2S3qf5!#P',!sM+5Q1VQ3qf8!#PH-!#L#&3O2f<O2!sT+Q1Vf:!#Tx$3r!t-,;O2S3s!t-011f?Q1>!#em&3t!sl/!sb%3sf6O2S3u!s[,>f8f9O2Q11fCQ1>!t:&!s7$!t`$=f:O2fE!#Me$9f:!#J],!s+S127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df!u6$_!u$$!t{&^!s0&ffPO2S3vQ1>!#Uq%S3wf<fCfJfBfQf;f^f_fIfPfAfHf8fOf7fVfXf\f]OGi2E7__arith!{I$Ei2F7__sat22!s7$Fi2G!s7&0!s7$Gi2H!s7%19!s7$H!s='I!sN&1!s7$I!se'J2H!s`%Ji2K2H5!s2$Ki2L3H1!s?%Li2M3H1!s@%Mi2N2r!tK%Ni2O2q!s2%Oi2P3H18!s3$Pi2Q3H17!s3$Qi2R3H16!s3$R!sk'S3H14!s3$Si2T2r!td%Ti2U2q!s2%Ui2V3H13!s3$Vi2W3H1!t:%Wi2X3H1!sM%X!tr'Y2H!uh%Yi2Z2r!u2%Zi2[2q!s2%[i2\2H!tp%\i2]2H!to%]i2^2H!tn%^!s+$Ki2_2H!tm%_i2`1r!s1$`i2a1q!s1$ai2b2H!tj%bi2c2H!ti%ci2d2H!th%d!s+$Ji2e1!wK%eO!sW%ei2f1l!~M$ff0O1Q1eQ1\O1!~5'!#kN']g00\oS3xO3Q12f1f2O2S3y!|@'2f0f1!#6O&Q1`Q3x!|]'S3zQ3y!s@'Y!s@-g00]O!#k<@g1y!tk$gi2h1x!s1$h!tj&3z!{W$g!s+$hf0Q1cQ1[Q1dQ!#n;%!#e;,b!#e%0b!#Z7'c!#dy1!s@%!#]@0l!#XJ%l!s\&!sU'q!#jU+!#]7-p!||&p!#d?3!#j$'!#d?-!#i8&!#d,/!#iN4A!#hv+v!sP,w!sB$z!s+$d!#g/+!un+}!un1}!un+~!un2}!un5!#fX$>Q21!un4!#fX'!#gL0!#f3%S3{!uy%3{!#g:4!#fV224!#fx23!sH36Q25!#_o,Q!#f;%!v5'VQ1A!#f>'!#u_/d!#eo'!#c@&G!#c@/G!v,'27!#c60G!v+6!#_o$Q28!v+3!#ed'!#c+0!#6_&|!v&&|!#c+3!#et229!#bz1J!sG3:fK!v#-!#e~%!u~%fL!un/L!un2M!un0M!un'1A!s2+!uu/M!uu6!#a7%2;!uu4N!uu5!#fQ$2Q2<!uk4O!uJ21k!#f+'!ur0!#fA3A!#f%%fQ!sM+2>!v4$?!s+$DQ2EQ2FQ2GQ2HQ2IQ2JQ2KQ2MQ2PQ2TQ2UQ2VQ2XQ2YQ2ZQ2\Q2WQ!#`IQQ2^Q2_!#]+,|!s+$!#[t$QO2S3}Q2y!#^$2nO2S3~!#\~,t!#\y1]oS40g00^[S4!#6x$9g00_<S4!x>$2c!t-'Q16!s4&2d!#]/$2O4!so&!t@-35O2S4!tT+yQ2r!#_:7!#]1036O1S44O1S45O1S46O2S47!sk-!#]:&3~!u6%S48!sy&40Q!u/&CQ!u&/2~!u&/14Q1P!u&%S49O3Q!#_f&Q!#_6438!vd,!vV'47!vx24!u^$:!sN3!sC&4O2S4;O3Q2q!#b6,39O2!tG?!v3,h!#Om$S4<!sJ4vO3S4=!tF9!vn+4!vn$>!#P]'!sT%!vp+4;!uV43!uV23!u9$?Q2s!u7,!u=-O3!#a8$O2!wG,3[Q!vy%!xS14>O2S4@!x2,!sy%!sM,!vd53!w4$!zi$!vN,!v&+!vW+!#co'!v-54@!ul,!uc'!zT,!#f--t!uV3!uX'!uR1W!ys017!ys&e!{j%!xB;}Q3!wE,2v!tW'!v''4?!sA'rQ!#e@-!yB=4<Q48!wL/3!wP%Q!#e['Q!#eV%Q3?Q!#cv%!#SimQ3OQ3_Q3X!#S\'!sS@XQ!#Yf0!#Yc~1!#Vc$NQ!#bNN!ux]\!uxI\!ux~!ux7T!ux$!#cIKQ!#ayE!#`DD!#_'D!#]WD!#je7Q3iO6!x3x!#[c$!#^Q&Q3j!#]$\l!#_dG!#^86!#\XB_!#\X>O8O8Q3mQ3npB212!#Ne$!#QT$!#ZS$!#ZK$!#ZC$!#Z;$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#Z0O!#Y3&4O2Q!#XF/f5Q!#X;,2G!s?,6!#YB+<O2f:!#Z&65O2f>!#Z&1<!#Z&$4A!sf,=O2S4Bf!#H#/1fAQ1>!$=^%!si/!s_%4B!#[D0>f:f;O2Q!#\B&!#Yt+<!#Yt&1fGQ1>!tN&O2Q12f;f<!#Z,]!#Z9~Df0!u6&_O2Q1>f^!#Kv$3vQ!#Y}9:fAf9!#Z%3!#X~$E!s+$F!s+$G!s+$H!s2-I!sD-J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!sJ-S!s+$T!s+$U!s+$V!s+$W!s+$X!sz-Y!s+$Z!s+$[!s+$\!s+$]!s+$!#Ws%!s+$_!s+$`!s+$a!s+$b!s+$c!s+$!#WQ%!s+$!#WL'!{d$2f0O1i2i1bn10212i12`01021112f111!#\v%i!t,%Q1K!$FY&g00_]S4C!s6$mf2Q1F!#J6F!#=f&!#=d+!#z{$!#=i+!#:AB!#9l,!#3+:Q1nf!#[Z$Ei2j6__sat!uk%ji2k!s6%!#Zb$ki2l!s6%!sV%l!s<'m!s<%!ut%m!sb%S4DO3O2O6Q1WQ4CQ1GQ1mf3Q1FQ!s@,Of2Q1Q!v>$aBS4Ef2O1O6Q1RQ4Ef3O1O6i2n2H!#Yx$ni2o2H!#Yy$o!s+$g!s+$ho").
Qed.
Lemma lxor_sign_lt_m4 : forall x, (-2^63 <= x < 2^63)%Z ->
  (Z.lxor (Z.land x 18446744073709551615) 9223372036854775808 <? 9223372036854775804) = (x <? -4)%Z.
Proof. intros x Hx. rewrite <- (lxor_sign_lt x (-4)) by lia. reflexivity. Qed.
Lemma ltb1_eqb0 : forall p, (0 <= p)%Z -> (p <? 1) = (p =? 0)%Z.
Proof. intros p Hp. destruct (Z.ltb_spec0 p 1), (Z.eqb_spec p 0); try reflexivity; lia. Qed.
Lemma lnot_W64 : forall e, Z.lxor (Z.land e 18446744073709551615) 18446744073709551615 = Z.land (- e - 1) 18446744073709551615.
Proof.
  intros e. pose proof (Z.mod_pos_bound e (2^64) ltac:(lia)).
  rewrite zb_lxor_ones by (rewrite land_W64; lia). rewrite !land_W64. mlia.
Qed.

Definition gadj_pp (p : Z) : Z := (p + Z.b2z (p <? 1))%Z.
Definition gadj_c1 (p e : Z) : Z :=
  Z.b2z (Z.lxor (Z.land e 18446744073709551615) 9223372036854775808 <? Z.lxor (Z.land (gadj_pp p) 18446744073709551615) 9223372036854775808)%Z.
Definition gadj_c2 (e : Z) : Z := Z.lxor (Z.b2z (Z.lxor (Z.land e 18446744073709551615) 9223372036854775808 <? 9223372036854775804)%Z) 1.

Lemma gadj_pp_eq : forall p, (0 <= p)%Z -> gadj_pp p = (if p =? 0 then p + 1 else p)%Z.
Proof. intros p Hp. unfold gadj_pp. rewrite ltb1_eqb0 by lia. destruct (p =? 0)%Z; cbn; lia. Qed.
Lemma gadj_c12 : forall p e, (0 <= p < 2^62)%Z -> (-2^62 <= e < 2^62)%Z ->
  Z.land (gadj_c1 p e) (gadj_c2 e) = Z.b2z (gadj_cond p e).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "##zHp%1p%2p%3p'2g0000S10Q10g000NS11g000iS12g00;VS13f1O2S14g004LS15f1g001bS16g002?S17g002]S18g003BS19O1O1S1:Q17Q!s;%gS1;Q!s%,!sG$!sK%<O1S1=O1S1>O2S1?O2S1@O2Q11Q!tO$1ES1AQ1?O1S1Bf1O2Q1@O2g00bc!u$%c?S1Cf3O1!s5%5fS1D!s1%7[S1Eg00ddS1Fg006`S1Gg007=S1HQ1Ef3!to$;!s%~!s%x!vQ$I!va'!s$~!s$-S1J!s1,KO2!xI%!s%~!s%~!s%%!zc&LO1!s$~!s$BS1MO2S1NQ!zN$Q1Cf4O1Q!v~%MO2O2O1!sA$FQ1GQ1N!w;-!wT&S1O!sK%7!uG%2O2Q!{R$eAS1PQ1Gf3f0!|=$e_S1Qg00F<Q1LO1S1Rf3!t0%O3i201zpB0120g00f<f3g00@iS1SQ1:Q!}O%TQ15Q13Q1:O2S1UQ12!s4$>O2!s?'?O2pB1000S1V!s/'W!sN'!s\$Xg00AQS1Yg00AmS1Z!t,%f1O3pB0000i212Ha!tX$1S1[Q1XQ1Y!si'!t-+pB1!sF$\f1g00?HS1]g00?bg00@H!t<'O2Q1UeS1^O1S1_Q1Vp-!#59%JkS1`g00C1S1aO1g00KKS1bQ!s3&LIS1cQ10!#5K$dg00MES1eQ10!sE$McS1fg00NGS1g!s;'O2S1hg00OQS1iQ1ig00P1S1jg00W:S1kQ!sQ&Q1hQ!sG$Q!sB$Q5S1l!sB;YS1m!u#%RgS1nQ10Q13O2S1og00W^S1pg00UQS1q!sA$9O2S1rO4g00TOS1sO7S1tg00XES1u!t27f3O6S1vO7g00ToS1wQ1iO1Q1tO8g00Z3!sZ,jO2S1xg00ZUf0f2Q!w5$6@S1yg009\S1zO2Q1DQ!s6$[Gf0f!wD$zO3dg00\3!u1%f1O3O4S1{i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!y+$5i264__p!s4%6!xB%!#8z$Q1!{Q$S1|!#8t$4!yC-5!s+$6f0Q15f7!ya$f7f5O3i277__arith!t<$7i286__sat1!s6$8i29!s6%0!s6$9!s<%O2S1}!ui$0Q!#9s&y!ws%gdS1~f3!wr$g0089S20!#9_%!}W$f3n010!s#$20000S21O3g004hS22!sv$y!s+$~f4!x^%23Q20f4!sh-4!sh1!ux'|Q15f0Q20Q1?!sT,S24O2O2S25!~?%Q23!t1$y!u5,6!u5'!sd$f6!t9-6!t91O3!w2+!sX&1Q20f7!sX-7!uU36!#3$$26Q!tX%i2:1E!wV$:f0!tS,5O!sq$5!#4y,3Q1TQ1WQ1[Q1\Q!}{$!sS$`!}a$Q!}i&Q1dQ!}U&Q1f!{P7Q!}79Q1tQ!}59Q!}0$Q1rg00XiS27g00RDS28!s<$!}A%:O2S29g00SJS2:Q1=O1O3S2;O4Q!}3$2<O7S2=Q!|f+!tR:!tO@oQ!~D$V4S2>!t`%!tM'!xM,?O3S2@!tE&!svA2@Q27Q!sq%2;Q!sa%A!sa&O7O8Q1xQ1{!}O%!}C%!}:%!}2%!z#21?O2S2BO2S2C!y,,20f!#:,,S2D!xm&D!xm&!}L/f0f:f8O2S2E!}4%!|l%!|x/!tH$:!y=0f5!y0m!wgF!y;D!vr$!vd,S2F!vgG!vR&4Q15f1!v:6Q!v2Ci2;1bn0112;01020101f1O!#4e$;!#?1%f0O6!}h-!s:$!#=G%!#?Q$!tF%Q22!~,$Gf4!w&&O2S2G!#3',EQ1Ff!uw$!#?t'HQ1Ef5!#@;+Q!#?q7Q!#?l$5!#3n%O2S2HQ1QQ1Rf5!#?e$S2IO3!uI$;!tV0RO2!tO2Q2H!tP'!tZ%!t8-!sk,g008VS2J!uB-g0099S2KQ15!s<-Q2GO2Q2HQ1yQ!sB%6Q1Cf7!vA%!un-1!un-f8!th$S2L!ua7f1!uR&8!#B9&f1!#9i%Cf8!uu%MQ2J!sl+N!tH&!s6%Q2LO2S2OQ1Gf9!sH&P!tm,:!s9&Q!v301z!v3+1!tb/S2R!wH,z!tf&<O2S2S!ti/;!s{&Tg00hA!sJ+U!tB$2!s6&Q2SO2S2V!sl&=O2S2W!tg'!sK$>O2S2X!tg:!s1&!th,YO2S2Z!tk+f1!xw%[!tc%!sw$?O2S2\!~F5!#>1&!~I1g00KkS2]!|h$!s+$1df1g00LgS2^!}r$O4f1Q!s2+S2_!#9+C!~U@!#7,$!vY$`Q1pQ!#Be%!x/$a!#8S'b!#3e+!t3V2aQ27Q2`!su+c!su,vO8!#3mB!#AZ$S2d!vR'!vw$0O2S2e!#3}$!u6%ff3!#4$'!#Ah1S2g!#=;'!ww-Q1z!wx%hO3fDf4f8O4!#4\$i2<!#Af$!tX%<i2=!s6%!tn%=!s<'>2l!#CJ$>f!#Gi$;=S2iQ2\O1S2jQ1!x2%!t=&g00\oS2k!tB%lO2i2?1n!se$?f0O1i2@1ri2A1ln10212;12@00021112A1012?!#5l$!s+$@i2B2l0!sd$Bf0O1Q2iQ2TO1S2mQ2UQ2VQ!{B+!{8=2k!{81nO2S2oQ!{%&2\!u8&2hO2!t8/j!{7KQ!z^Dg00PQS2p!#:v8bO6S2q!z<C!sd;cO6!z$Xr!uC&2eg00\RS2s!#Oo%2tQ2fQ!s5'!z-?u!z-,oQ2l!yv3!y\-!#;Z$=i2C2n!x=%Cf0O1!xq2012A11!xq2!yQ,!yG7!sT8A!yA+MO1Q2NQ2OQ!#7C'!#791!y3$!#6},2kQ!#6s,2T!y}B!se%YO2S2v!sh+!#5z&w!yw+!#A832dQ!}e/!sb,!}e+x!vmE!zlE!zo'0g00BQQ1ag00HAg00DIS2!#Lt%FZS2z!s1%GCS2{Q2{g00GbS2|O1!#<k$y!ts$z!s+${Q!s>$2!s6'|O2O3O3g00J?O2!|&'O3!|+,!#8802!#8#+f2!s='cQ10f2O2!sD/O4!#D@C!|C[!#7pE!#8r%;!#\n+O2S2}!#Di&6!#8{C!#JbZQ!t3+Q!#Uc94O6O7!tN,!sK95O6O8!~lEi2D4__x!#5O$D!~z%i2E4__p!s:%E!y\/Q2tQ15f1f2O2!#3$'!#U%+3O2f4O2f6!#391!#3?0D!#3E$!s+$E!{i8!#94&~O3!#F~%E!#F~%!s2&!|#$<f@O7!|%@C!#3<Vm!~PHnO2S30Q!~A-!{L%x!#9:%A!}L<Q2rQ!#68,30Q2~!~I8<!uL-<i2F2n!#<t$F!#68O!uzQ!#6fK!#Ju+4!#Ju+S31Q1OO2g00hdf4Q!#br%7Q1IO1S32O2S33Q!#bo'32O!#bo'6Q1:!s7$S34!#bz'35!s/'6!#b=&Z!sN%!#be+!u,$1S37!#b_/!sk,!#b_%38!wP5f4Q1^O1S39Q3!#S7$!#WTk!~D>g00YPS3:!yE$;O2Q1pQ1r!~Q'2<!~9/!#3JU!t#&8!s+$9Q2:!wC$O3S3!t:4!#S2E3;!#S2+3<!#VsJ2Q1Bf0O2Q2BO!#r|%Q1AQ34O1!#`~$5f1!wi$O2S3=!#Vd1;f9O2!{m4!#S[1!|#,S3>O2O6Q1GQ31!#kb+5O!#kb/g00jQ!#P^'Q3>Q33Q36Q37Q!y07Q!y%^2F!x-+!vPI25Q!u{3Q1Cf<O1f7!v$OO4O6i2G3Rp!#es$G!s+$:Q21Q1}O6!#4s'g00l;f3f!v5%m`f2!#SL$Fg00oE!s?%O1O3ei2H2He!tw$Hi2I2Hp!s2$Ii2J1!s=%Ji2K1!s<%Ko").
Qed.
Lemma gadj_t4 : forall t p e, (2 <= t < 2^31)%Z -> (0 <= p < 2^62)%Z -> (-2^62 <= e < 2^62)%Z ->
  bv_swrap 32 (Z.land (t + Z.land (gadj_c1 p e) (gadj_c2 e)) 18446744073709551615 + -2)
  = (if gadj_cond p e then t - 1 else t - 2)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#$&ep%1p%2p%3p'2g0000S10Q!s%$g000NS11g000iS12g002?S13g002]S14g003BS15O1O1S16f2O2g004LS17f2g001bS18Q16Q!sY$3gS19Q!s%,!s]&:!s,%;O1S1<O2S1=O2O2Q11Q!t?$;VS1>f!s8$7f2Q!sv'Q14Q!sZ%?O1S1@O2S1AO2S1B!sb-1EQ1AO1S1C!sg%B!tn%hS1D!uT%ddS1Eg00oES1Ff4f3O2S1GO1S1H!sG%5fS1I!s1$10jS1Jg00SJS1K!tM$!s%/!uC$!s$%S1LO1S1Mg0089S1Ng007[S1OQ1Nf6f0O2!u5$9!s%~!s%x;!uX,!s$~!s$6S1P!w~$F<S1Q!w3,S1RO!z/%6@S1S!zp$Ff5f4O2g011QS1Tf!y@%5O1O2S1UQ!s8%6O2S1Vn010!s#$2!{Y%WO3i201zpB0120Q!y8'5FS1XQ1Nf5Q1HO2S1Y!zA1!xY$ZO1S1[O2S1\O2S1]!tZ$I!s+$JQ1MQ1Nf0Q!t}%Q1WO3!t2/Q1TQ!t0$!s%$]!sM$S1^!t-'!s%kZO1!s$SS1_O1S1`!zo&4Q1_!s=%aO2Q!s=%!u]&f0!uM0GQ1S!s%$I!uV4!vi$7Q1Ef0O1O2Q1\O2!ui$!sw&!t%,S!s~&Tf7!x3,!s5&6O2!x,1O3f0g00:\S1b!t90!xo-!t:7g00;=S1c!ty'aQ1>O3S1dO1S1e!s<'!u11!sv:S1fQ!~J$<4S1gQ1ag00<QS1hQ1f!t:$O2!sj$!s3'O3pB1000g00<nS1i!s@'Q17Q1>!s1$S1j!#4y$!s7$!vb18!tW>k!sd&l!st&l!tA&!t?+=US1mQ!sN&!sI$!uo$2S1n!t?$!s7%!t?19!t?>o!t?&pO2!t|$p!st$!t?-><S1qQ!sN&Q1d!vx'h!t10:!t1>r!sa&>!vV->bS1sQ!sA+!s|+!u/1;!s|>t!sa&t!s|'!ta$!s<'!sq4<!ydA!sX$bQ1Nf=!sO4!yy+\!yy&uO1S1v!yy+f>!#4Y-w!tB$g!sT$hQ1w!sk$O!yW%!s3'!u%,i!s;'!yR'\O2S1x!yR2f?!t0/y!sL&z!s\&z!s|&!sz'mQ!sI&!sD$\!y5&{!y5'\!sz&@!sz/|!sz&}O!xu%}!xu0Q1qQ!sI&Q1u!xp/fA!sl/~!sI&!xX+Q1sQ!s<+u!xS/fB!s_-20!sI%20!x;/!s<'!sY+C!wa40f5g00?HS21g00?bS22g00@HS23!vl'O2Q1xeO1S24!vt+f0O2S25Q17f!t2%O2S26f=Q21Q22Q!sc&!~W&j!sc$7!sc,8!vx$f8!sH&S28g00@iS29Q16Q1@O2S2:!x>'6O2S2;!x;'@!xW,A!v{'S2<!s/'=!sN'!s\$>g00AQS2?g00AmS2@!t,%f1O3pB0000i212HapB0121S2AQ2>Q2?!si'!t-+pB1!sF$BQ!to&[O2S2CQ!td,[!vB$!tS'D!s/'E!sw&!tG&[!tG,!tA'F!tA1\!tA3G!tA'<O2S2H!tA-<!v#,=!v#,I!s/'J!tI1<!tI5K!tI1=!tI3Lf1!x<16!x<$2;eS2MO1S2NQ2If4Q!s3%OQ2Df7!s3&PQ2<!z3$!s%,g00BQS2Qg00C1S2Rg00C]S2Sg00DIS2T!sI%FZS2U!s1%GCS2VQ!s%1g00GbS2WO1O1S2XO1S2YO1S2ZO1S2[O1S2\O2S2]Q!sv$Q!sq$Q2YO2S2^!s4'WO2S2_O3O3g00HAS2`Q!tL'Hm!s-%IV!u&$aO2Q2_O3S2a!sI+E2S2b!s1&[!sL$Q!}9+c!t1'VQ2\!s9%dO3!tZ'!tc+b!s+$!sS+ZO2S2eO3!s6'XO2O3!s$%g00J?S2f!w>%QQ2RQ2S!sm4]!t2,!s:+^O3!u1$O3Q!uV'Q!u<'Q2d!v>1[O2!s7'e!sa$!s$%Q!tG%g00JkS2gQ2RO1O3O3S2hg00KKS2i!s:$g00KkS2j!sg$j!v:%LgQ10O1f2g00LIS2kQ10f4O2O4f1!sK%Q!s:%3O2f5!s2&5O2O4O4S2lg00MES2m!sk$g00McS2ng00NGS2o!s;'O2S2pg00OQS2qQ2qg00P1S2rQ2nQ!sL&Q2pQ!sB$Q2rg00PQS2s!sB:Q5S2t!sB;YS2u!uO%RDS2v!s1&gS2wQ10!#3r%xQ1K!#E@$3S2yg00ShS2zQ!sI&>O2S2{O4g00TOS2|O7O6S2}g00ToS2~Q2qO1Q!tO9Q!tJ'V4S3!|Y&UQS31!t#$!#J/%2S32!t:'!#8c'3!x4$zQ!s\'VWS34!wB$yQ!se&:O2O3!s3'9!su+!sd$5O3S36O4Q!t}$8Q!tu+!v~;W:S37!u99!uP>Q2{g00W^S38!tW'5O2S39!tH&S3:!sfA39g00XiS3;!ux'aO2S3<!u0'7S3=!u3B!s=<s!uEU3<Q2zQ2{!tM'6Q!xNG!wk%!s+'5!u@'R!wf$!s3&`O2S3>!xB-Q!x=%3<Q!x|,!#VZ&!xG%9O3!x/+S3?!u}C!x,XxQ38Q32!t6&!u\B2Q3;Q!|Q$Q!|A&;O1!ts,7S3@!vNHg011nS3A!xo%Q3>O3S3B!v8$A!t7'3!us-!s$%g00Z3!s{,rO2S3Cg00ZUf0f2Q21Q1Sg009\S3DO2Q1I!s6%[Gf0f2O2Q3DO3dg00\3!w5$>f!u1$S3Ei224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#P_$7i284__x4!s4$8i294__x5!s4$9Q1!#<Q/Q1ug00\RS3F!#>D%3G!#H1+2!#D%-!#H-%f5O2f3O2S3H!#De+!#C'&!~b$IQ17f1!#C-&3JQ1dQ!t,'!#P0-f5!#J,-!t,%af6!t,%!t&'S3K!t,'6f4!#D2$4Q!#^1$S3L!#S9'f4!{R&MQ1Tf5!u/,!so'!s+8125!s+$6!s+$7!s+$8!s+$9f0f=fDf<fPfCfBf:fIfMO9S3Ni2:7__arith!w_$:i2;7__sat14!s7$;i2<!s7&2!s7$<i2=!s7&0!s7$=i2>6!s7$9!s6$>!s<'?!sM&1!s7$?!sd'@!s=&3!s7$@!t4'A2H!sv%Ai2B2H5!s2$Bi2C2r!s>%Ci2D2q!s2%Di2E2H8!s2$Ei2F2H7!s2$Fi2G2H6!s2$G!sh'H2H!uB%Hi2I1r!s1$Ii2J1q!s1$Ji2K2H!t\%Ki2L2H!u_%Li2M2H!u3%M!th'N1H!s1$N!#X,;6Q1EQ3DO!#X-@UO3eQ!#WT4>!s[;!#W49!sV5S3O!z=+Q1hQ3O!#KL'X!s3,!#PL-!s;&Q!#Vm@!t87P!#9_%QO2Q17Q3Q!t+&!t&'mQ!sI&Q!#VX@!t&7R!t&&SO2Q12Q3S!#P\3!sI&!#VN>!t#7T!s\&!#Po/!s<+!#VD<!sr7U!s\%3U!#Q&-!s<'1!#V?6!xO<!#V:,!sJ,!#Uw0>O2S3V!xL'\!t:$V!#QW'X!s3,!xL0!s;%Q!#Ug7!sx$W!sG$S3XO!x4%X!sl&!x4-!sI%Q!#UW7!sj$Y!sj&ZO!wt%Z!wt5!sI%!#UR5!sg$[!sD&!w\1[!sZ3!tC$B!sZ&\!sD%3\!wD0!s<&1!#UH,!vo,0Q24Q26Q27Q28Q2:Q2=Q2AQ2BQ2CQ2EQ2FQ2GQ2HQ2JQ2KQ2LQ2NQ2IQ2OQ2DQ!#O=6Q2hQ!#I~%Q2lQ!#I%%!#BDR}!#AYO2Q2{!#A;%!#EtKQ!#D1D!#ATE!#@%HQ!#?n12x!#?n3Q3CQ3EpB212!#6l$!#6~$!#=|$!#=t$6!#>>$!#>6$!#>-8!#=u1>O2Q!#=_,3JQ3KQ!#<E'!#<;'6!#<6\Q3N!tv$:!s+$;!s+$<!s+$=!s+$>!s2-?!sD-@!sV-A!s+$B!s+$C!s+$D!s+$!v+%F!s+$G!sJ-!#9g$I!s+$J!s+$K!s+$L!s+$M!sz-!#:3@g00\o!#:5AVO3ei2O1bn0112O0102010!#;J$O!#o5&^O2g012QQ1^O1O6Q1OQ1YQ!#q]%aBQ1Y!s=&g00l;!#vV$g00m`f3O1!sb$47f4f3!}61!}&8!||$!#T%%!|u,kQ10!#B|$]!}#C!#IF9!#MhD!#Ht3?O1O3S3^!#NS'_O7S3`!{w+3`!{<C!wa$1Q!#ak'AO2S3!wB$1Q!#E>'!s;$b!#\y/5f0f;f8O!sy%:i2P!#BM$!t'%Pi2Q!s6%!wm%Qi2R!s6%!#Aa$R!s<'S!s<%!sl%S!sb%!wI[!w?\!#U8AYP!wD$^O2Q38Q!#R`'Q!w3%c!w3,c!w3J12Q1Cf0O2Q!w0'!s8%1O2Q!w,6:f7!w,'!v?%!v[%!vg/!v]/O4O6i2T2He!tC$Ti2U2Hp!s2$Ui2V2Ht!s2$Vi2W1!sI%Wi2X1!sH%Xi2Y1!sG%Yo").
Qed.
Lemma gadj_s2 : forall p e, (0 <= p < 2^30)%Z -> (-2^30 <= e < 2^30)%Z ->
  bv_swrap 32 (Z.lor (Z.land (Z.land (gadj_c1 p e) (gadj_c2 e) + -1) 18446744073709551615)
                     (Z.lxor (Z.land e 18446744073709551615) 18446744073709551615)
               + Z.land (gadj_pp p) 18446744073709551615)
  = (let p' := (if p =? 0 then p + 1 else p)%Z in if gadj_cond p e then p' - (e + 1) else p' - 1)%Z.
Proof.
  intros p e Hp He. rewrite gadj_c12 by lia. rewrite <- gadj_pp_eq by lia. cbv zeta.
  pose proof (gadj_pp_eq p ltac:(lia)) as E. assert (Rpp : (0 <= gadj_pp p < 2^30 + 1)%Z) by (rewrite E; destruct (p =? 0)%Z; lia).
  rewrite (land_W64_small (gadj_pp p)) by lia. rewrite lnot_W64.
  destruct (gadj_cond p e); cbn [Z.b2z Z.add].
  - change (Z.land 0 18446744073709551615) with 0%Z. rewrite Z.lor_0_l. rewrite land_W64, swrap32_eq. mlia.
  - replace (Z.land (0 + -1) 18446744073709551615) with 18446744073709551615%Z by reflexivity.
    replace (Z.lor 18446744073709551615 (Z.land (- e - 1) 18446744073709551615)) with 18446744073709551615%Z.
    2:{ pose proof (Z.mod_pos_bound (-e-1) (2^64) ltac:(lia)) as Hy. rewrite land_W64.
        set (y := ((- e - 1) mod 2 ^ 64)%Z) in *. clearbody y.
        change 18446744073709551615%Z with (Z.ones 64).
        destruct (Z.eq_dec y 0) as [->|Hne]; [reflexivity|].
        symmetry. rewrite Z.lor_comm. apply Z.lor_ones_low; [lia|]. apply Z.log2_lt_pow2; lia. }
    rewrite swrap32_eq. mlia.
Qed.

Lemma lor32_eq : forall t c, Z.lor t 32 = c -> (t = c \/ t = c - 32)%Z.
Proof.
  intros t c H. pose proof (Z.add_lor_land t 32) as E. rewrite H in E.
  assert (L : Z.land t 32 = (32 * ((t / 32) mod 2))%Z) by (change 32%Z with (2^5)%Z at 1 2; rewrite zb_land_pow2 by lia; reflexivity).
  rewrite L in E. pose proof (Z.mod_pos_bound (t / 32) 2 ltac:(lia)). lia.
Qed.
Lemma andn32_70 : forall t, (0 <= t)%Z -> (Z.land t (-33) = 70 <-> Z.lor t 32 = 102)%Z.
Proof.
  intros t Ht.
  assert (L : Z.land t 32 = (32 * ((t / 32) mod 2))%Z) by (change 32%Z with (2^5)%Z at 1 2; rewrite zb_land_pow2 by lia; reflexivity).
  pose proof (Z.add_lor_land t 32) as E1.
  assert (E2 : Z.land t (-33) = (t - Z.land t 32)%Z).
  { change (-33)%Z with (Z.lnot 32). rewrite <- Z.ldiff_land.
    pose proof (Z.add_lor_land (Z.ldiff t 32) (Z.land t 32)) as E. rewrite Z.lor_ldiff_and in E.
    replace (Z.land (Z.ldiff t 32) (Z.land t 32)) with 0%Z in E; [lia|].
    apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.ldiff_spec, Z.land_spec, Z.bits_0.
    destruct (Z.testbit t n), (Z.testbit 32 n); reflexivity. }
  pose proof (Z.mod_pos_bound (t / 32) 2 ltac:(lia)). rewrite E2. split; intros; lia.
Qed.

Lemma landW_shl1_9 : forall k, Z.land (Z.shiftl (Z.land (4 * k) 18446744073709551615) 1 + k) 18446744073709551615 = Z.land (9 * k) 18446744073709551615.
Proof. intros k. rewrite !land_W64, Z.shiftl_mul_pow2 by lia. change (2^1)%Z with 2%Z. mlia. Qed.
Lemma landW_inner : forall x y, Z.land (Z.land x 18446744073709551615 + y) 18446744073709551615 = Z.land (x + y) 18446744073709551615.
Proof. intros. rewrite !land_W64. mlia. Qed.
Lemma landW_inner_sub : forall x j y, Z.land (Z.land x 18446744073709551615 - j + y) 18446744073709551615 = Z.land (x - j + y) 18446744073709551615.
Proof. intros. rewrite !land_W64. mlia. Qed.
Lemma sgtz_max : forall X, (-2^62 <= X < 2^62)%Z ->
  Z.land (Z.land (0 - Z.b2z (9223372036854775808 <? Z.lxor (Z.land X 18446744073709551615) 9223372036854775808)) 18446744073709551615)
         (Z.land X 18446744073709551615) = Z.max 0 X.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#$G}p%1p%2p%3p'2g0000S10g000NS11g000iS12g001Eg001bS13g002?S14g002]S15g003BS16O1O1S17Q14Q!s;%gS18Q!s%,!sG&9!s,%:O1S1;O1S1<O2S1=O1S1>f0O2g004LS1?f0Q1=O2!s7%hS1@Q!tf$5FS1Af1Q13Q!t:'!s%4!t8&BO1S1CO1!s4%DO1S1EO2S1FO2S1G!su&fS1H!s1%7[S1IQ1Ig011QS1Jg00;VS1Kg00ddS1Lg006`S1M!tI-8Q!u>%NO1S1OO2S1Pg007=S1Qf0Q1PO2O2O1O2!sS'!s%~!s%sN!vV%!s$~!s$4S1R!s,%SO2!xx%15]S1TQ1Kf2O2S1UO3i201zpB0120Q!y%$Q1Ag0089S1VQ1G!w:$Q!xP%W!sD$H!s+$I!s%$JQ1KQ1LQ1MQ1Pf0!wb'SO2Q1Af!s^'XO2Q1UO3!t4%g008VQ1PQ1W!zI$99S1YQ1?!s9'!ss%!s1$!s3,AQ1VQ1X!t\,!sa$6@S1ZQ!sd,!sL%Af3!sI$!sS/!u,8f1!t}05!t}&[O2Q!vB%5O2S1\O3f1!t034!t04S1]!v^'IQ1[!s|$S1^!vQ+f0!s{&6O2!v%'S1_!w:+!sZ$!sz$_g00:\S1`!s9'g00;=S1a!u;'FQ1KO3S1bO1S1c!s<'Af6!u7&dQ1Vg00<4S1eQ1Fg00<QS1fQ1d!v++A!s3,O3pB1000g00<nS1g!s@'!ui$K!sy&hQ11Q12!s7$AQ1Af7!s?&i!s-&j!sW&j!s|&!sz+=US1kQ!sN&!sI$!u5$2S1l!sz$!s7%!sz$8!sr&m!s-&nO2!tB$n!sW$!sz-><S1oQ!sN&Q1b!uy'fQ1Af9!sd&p!sD&K!uW->bS1qQ!sA+!s_+!tM$:!s_&r!sD&r!s_'!t#$!s<'!sT';!sT&s!s>,`f<!s;&tQ!w^'f=!yH$e!u\$ff=!v=&Q1A!s2+!t5'S1uQ1g!s=&S1vQ!w<1f>!s?&w!vf&w!sf&!sd'xQ1k!sK+yQ!v~1f?!s?&z!vs&z!vs0S1{Q1o!sK+|!vs/f@!vh3S1}Q1q!s>&S1~!vh/fA!s<$fA!sS+2!sk$!s=%S21!sM&B!s6&!vY&Q1V!#8/%!t;&!{>+Vf1!s>$S23!vi/Q23!vj,!s3,!wz,g!s;'!vf2Q1Vf!}p%S2!}}%S25!vq%25!vq0Q1kQ!sI&!vl2Q1Vf3!sj&!}+&27!vw%27!vw0Q1oQ!sI&!zg1Vf4!sg&8!v}3Q1qQ!s<+!zb/Vf5!sZ&!{K%Q29!zb/!s<'!sT+6!vo/0f5g00?HS2:g00?bS2;g00@HS2<!~F'!vJ$eS2=O1S2>!vS+f0!v=$f0!sK&S2?f=Q!sL%@!sL,8!sL%8!sL+AfE!sL$!sI,@!sI%!yO%O2g016:S2BQ1KfM!s5%\S2C!w0'!s;$!uu'T!s6&S2DfMO3O2!s|%fM!w5$!sL&2D!ve$!u@%!sX$N!uq$g00@iS2EQ17Q1OO2S2F!#55&7O2S2G!y4'OO!#5N'P!|&+2H!s/'I!sN'!s\$Jg00AQS2Kg00AmS2L!t,%f1O3pB0000i212HapB0121S2MQ2JQ2K!si'!t-+pB1!sF$NQ!to&<O2S2OQ!td,<!td,=!td,P!s/'Q!t#&!tO&<!tO,!tI'R!tI1=!tI3S!tI'EO2S2T!tI-E!y&$!t8'U!s/'V!tA1E!tA5W!tA1F!tA3Xf1Q2:Q2;Q!z>&7!w|$2GeS2YO1S2ZQ2Uf4Q!s3%[Q2Pf7!s3&\Q2Hp-0!y,$!s%6g00BQS2]g00C1S2^g00HAS2_g00DIS2`!sI%FZS2a!s1%GCS2bQ!s%Cg00GbS2cO1O1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO2S2oQ!tN$Q!tI$Q2hO2S2p!s4'cO2S2qO3O3g00J?S2rO2Q2]Q!u9$]oS2sg00^[S2t!u_$9g00_<S2u!u<%E[S2v!s?$!#I97!s%~!s%aDO1!s$~!s$8S2w!#D$$6Q!vQ$g00F<S2xQ1RO1O2O4O3Q2_Q!yA'HmS2y!s1%IV!w$,!sk$1O2S2zQ2qO3S2{!sY+E2S2|!xC$!wY$2x!#MZ$2S2}!x\'mO2S2~O3!y$1kO2S3!s4+fO2S31O3S32O3O3Q!y$%sQ!xp&5Q1!#Om'33Q!xx$Q!xs,B!u[0!s9$6!uV'g00C]S34!tL1bQ2nO1S35O2S36!sB'oQ2~!tM%!v2&Q!u`'Q!v6$Q2z!sg-c!t1$3S37!t&4!s%$35O1S38!vZ%!sI'!vJ%}Q36!v/,!s:'!sf&lO2S39O3Q2pO3!s$'!v0$O2!th6!tM+!u>/!ve%!s_,!s/$]Q2^Q!v$,!tE+o!tY<iO2S3:O3S3;!u741O3!x|$!vO;!sh$38!uq,!sy%jO2S3<!s:'!~q+gO2S3=!ud4!u%2!#3\&3:!s/'1!tR@!t{+<O3S3>!sd3!sF,=O3S3?!t['dO2S3@!t[2g00JkS3AQ2^O1!sB'g00KKS3B!s;$g00KkS3C!t2$!s+,g00LIS3DQ10f8O2f4g00LgS3EQ10O1O4f2Q!sC%6O2S3FO4f1!se'!s=$!zb$Gf3!s5&7!{>$4g00MES3H!sk$g00McS3Ig00NGS3J!s;'O2S3Kg00OQS3LQ3Lg00P1S3Mg0176S3NQ!sQ&Q3KQ!sG$Q3Mg00W:S3O!sB:Q5S3P!sB;YS3Q!uh%RgS3RQ10!#Lq$3Sg00XiS3Tg00UQS3U!sA$!~2&2S3V!uG$TOS3WO7Q!t/9Q!t&$Q!sb&5!sb+Xg00ShS3YQ3VO4Q3WO7O7Q!u79!t%BVg00W^S3ZQ3S!sq&!sXBXQ3Y!sS,O7O7g00ToS3[Q3LO1Q3I!sd9!v};XES3\!sB7f:O6S3]!v:HBO2S3^Q!w4$RDS3_!sB$!wU%7O2S3`g00SJS3a!#:4$3S3b!u8&S3cO7Q!u4CI!u4:PQS3d!w>Vb!vd16S3e!tR,!s`>g00V4S3f!ur-8!y1+!y3$gQ!ut&`Q3a!#]2$3S3hO3!t@$f!sj&WS3i!tW'!sm%CO2O3Q3^O3!tc'8Q!xBX!upBSQ3ZQ3g!z'IgQ3TQ!wq+!wn[Q!v{JQ3V!vC+Q!v>39!v>%g!v>~!v>-!tB%6O2S3j!vIIj!vI~!vI7g!vI<33!#>d$kQ3j!vLO!t=@h!uU$^!v&+!w@tg00YP!t9$!|M/;!|M%lO2!w]$V!wRIV!t{$l!wR6!x1CYQ3X!#4G'mO8!s$3g00Z3!sj,MO2S3ng00ZUf0f2Q2:Q1Zg009\S3o!#SB%Zg00[Gf0f2O2Q3oO3dg00\3!yw$Kf1O3O4S3pi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#d8$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__p!t>%=!#P1=Q!#Vc-!#gE'f1f2!#VX,2!#VX,f1!#VW,1f9Q1?!#g&%S3qO2Q1bg00\RS3r!#S$%3s!#]V+7!#Y}%!#]S%f:O2!#g+&!#ZY$!#Xm&7O2Q1?!#e2%O2Q!sk'f7!sc,;O2f9!sc75O2S3tQ1?!#i?%!sf/;!sf,<O2f7!sf/?Q1Pf:!ul'Q1>!s3%?f:!#s5%!sj&9f:!s['!s+V125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=f0!uP&?O2f@fGfNfFf?fYf:fMf;f>fEf=fLf<fSfTfXOBi2>7__arith!z=$>i2?7__sat21!s7$?i2@!s7%19!s7$@i2A!s7&7!s7$Ai2B!s7&6!s7$B!s='C!s=&8!s7$C!se'D!t/&0!s7$D!t5'E3z15!s3$Ei2F3H!s3&Fi2G2H!t[%Gi2H2H!t4%Hi2I3H1!s?%Ii2J2r!s2%Ji2K2q!s2%Ki2L3H14!s3$Li2M3H13!s3$Mi2N3H12!s3$N!sk'O3H1!te%Oi2P2r!s2%Pi2Q2q!s2%Qi2R2H!v%%Ri2S2H!uT%Si2T2H!v0%T!to'U2H!u;%Ui2V1r!s1$Vi2W1q!s1$Wi2X2H!tk%Xi2Y2H!tj%Yi2Z2H!ti%Z!s+$Gi2[2H!tP%[Q1^g00aBS3uQ1[O1O6Q1IQ1SQ1[O2g017Z!s3'O6!|_'!#t%03o!#q{,[O2Q1\O3ei2\1H!~e$\f0O1Q1aQ1]O1!#p|&KQ1_!#hC$Q1[!#hD8Q1d!#eB$3v!#hE/3v!#dY'A!s3,!#hE-!s;&!#hE4Q1i!sy&!#l%$S3x!|x$Q3x!sm&!sk'kQ!sI&!#hF4Q1m!sk&y!sk&!#l@%3z!#hG3!sI&!#hG1Q1p!sh&{!sE&!#hH/!s<+!#hH/Q1r!s[&|!sE%3|!#hI-!s<'!sU,s!#hJ/Q1tQ1uQ1vQ1xQ1yQ1{Q1|Q1}Q1~Q20Q!#m+$!#lz$2>Q2?Q2@Q2AQ!#gA$EO2!#7W/EO!#g<0EO2S3}fE!#7b,E!#g<-3}!#g<2!tc&2FQ2IQ2MQ2NQ2OQ2QQ2RQ2SQ2TQ2VQ2WQ2XQ2ZQ2UQ2[Q2PQ!#bX&!s%%Q!#9M5]Q2^!#Sx+3>Q2q!#ZU'!#Tc0!#S}43?!#Tc>39!sV-p!#Uf?30!s/'=!sl'!#To$eO2S3~Q!#Tr&!sX$q!t:7!#W}'p!tj,3~!#UP1O2Q!#UM/Q!#UF%!#U;-!#TK%4O2f2Q!#Ts0Gf3Q!#UC'O4Q!#Tb%!#C3;N!#GdoT!#Ay+Q3m!#Rw=!#Q+88O6!#C,G!#R`-!#J#}!#Fp+c!#IJ~!#IJ$X!#IJ,k!#Or~!#Or/!#G{+!wX99O6!uq~!uq&!uk%^Q!#S0/!#LH,gO3Q3V!v/O!#UmV!#LT$!#Zs'6!w<[]!xWE!#KgVS!v8$!#QG&!#K`0Q3nQ3!#JK$!#>R$!#>d$!#In$!#If$!#I^$!#IV$!#IN$9!#Ip$!#IL$i2]4__p!#Jd$]i2^4__p!#Jd$^!#7A?!#97,1!#8i&f0f1!#9+%f!#?F%f0!#I`-!#EX%4O2Q3q!#Gx-4!#Gx+8!#IE43tf:!sT-Q1Vf8!#I{19!#HV77O2Q!#Jb&Q11f>!#J-%!#HW,!#JG$3!#HLu=!s+$]!s+$^!#HL%>fQO2Q1?fE!#=a%2fQQ1KO2f?fFf>fEfQf:f;f=fDf<fKfLfPO@!xB$>!s+$Bi2_!#Ga%!#DK$_i2`!s7&!xp%`i2a!s7&!#Fg$a!s='b!s=&!y:%b!se'c!s=&!#Ee$c!t5'd3z!#Fn%d!s+$O!s+$G!s+$H!s+$P!s+$Q!s+$R!s+$S!s+$T!sJ-U!s+$V!s+$W!s+$X!s+$Y!s+$Z!sz-[Q1IQ1K!#F$&8=!#F?'!#E}5g00\!#F#7!#Ez+i2e1bi2f1li2g1nn11212e12V01021112f1112g!tJ$e!tt%Q1Q!$<Q&g00_]!s3$gf1Q1F!#@^G!#=U%!#=O+!#<}$!#<y+!#<4E!#\:&!~8;Q1hf!w]%>i2h6!x%$!sA%hi2i!s6%!xf%ii2j!s6%!sV%j!s<'k!s<%!s}%k!sb%!}X$6Q1If1!vq%3uf1O1O6i2l2HX!vu$li2m1!s1%mo").
Qed.
Lemma land_t_m33 : forall t, (0 <= t < 2^64)%Z -> Z.land t 18446744073709551583 = Z.land t (-33).
Proof.
  intros t Ht. change 18446744073709551583%Z with (Z.land (Z.ones 64) (-33)). rewrite Z.land_assoc.
  rewrite Z.land_ones_low; [reflexivity| lia |]. destruct (Z.eq_dec t 0) as [->|]; [cbn; lia|]. apply Z.log2_lt_pow2; lia.
Qed.

Ltac weq := apply Z_to_bv_eqm; rewrite ?land_W64; rewrite ?Z.shiftl_mul_pow2 by lia; rewrite ?Z.shiftr_div_pow2 by lia;
            change (2^1)%Z with 2%Z; change (2^2)%Z with 4%Z; change (2^3)%Z with 8%Z; mlia.

Definition rot10 (v : Z) : Z :=
  Z.lor (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land (v * 18446744072850558157) 18446744073709551615)) 1)) 18446744073709551615)
        (Z.land (bv_swrap 32 (Z.shiftl (Z.land (v * 18446744072850558157) 18446744073709551615) 31)) 18446744073709551615).

Lemma land_small_mul_2p31 : forall a k, (0 <= a < 2^31)%Z -> Z.land a (k * 2^31) = 0%Z.
Proof.
  intros a k Ha. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.lt_ge_cases n 31).
  - rewrite Z.mul_pow2_bits_low by lia. apply Bool.andb_false_r.
  - rewrite (Z.bits_above_log2 a n); [reflexivity|lia|].
    destruct (Z.eq_dec a 0) as [->|]; [cbn; lia|]. apply (Z.lt_le_trans _ 31); [apply Z.log2_lt_pow2; lia|lia].
Qed.

Lemma rot10_eq : forall v, (0 <= v)%Z ->
  let x32 := ((v * 3435973837) mod 2^32)%Z in
  rot10 v = (x32 / 2 + (x32 mod 2) * (8589934591 * 2^31))%Z.
Proof.
  intros v Hv. cbv zeta. unfold rot10.
  rewrite (land_W64 (v * _)).
  assert (EM : ((v * 18446744072850558157) mod 2 ^ 64) mod 2^32 = ((v * 3435973837) mod 2^32)%Z).
  { rewrite Z.mod_mod_divide by (exists (2^32)%Z; reflexivity).
    rewrite (Z.mul_mod v 18446744072850558157), (Z.mul_mod v 3435973837) by lia.
    replace (18446744072850558157 mod 2 ^ 32)%Z with (3435973837 mod 2 ^ 32)%Z by reflexivity. reflexivity. }
  set (x := ((v * 18446744072850558157) mod 2 ^ 64)%Z) in *.
  assert (Rx : (0 <= x < 2^64)%Z) by (subst x; apply Z.mod_pos_bound; lia).
  set (x32 := ((v * 3435973837) mod 2 ^ 32)%Z) in *.
  assert (Rx32 : (0 <= x32 < 2^32)%Z) by (subst x32; apply Z.mod_pos_bound; lia).
  assert (Ex2 : (x mod 2 = x32 mod 2)%Z).
  { rewrite <- EM. rewrite Z.mod_mod_divide by (exists (2^31)%Z; reflexivity). reflexivity. }
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with (2^32)%Z. rewrite EM.
  rewrite (Z.shiftr_div_pow2 x32 1) by lia. change (2^1)%Z with 2%Z.
  replace (bv_swrap 32 (x32 / 2)) with (x32 / 2)%Z by (rewrite swrap32_eq; mlia).
  rewrite (land_W64_small (x32 / 2)) by mlia.
  rewrite Z.shiftl_mul_pow2 by lia.
  replace (Z.land (bv_swrap 32 (x * 2 ^ 31)) 18446744073709551615) with ((x32 mod 2) * (8589934591 * 2^31))%Z.
  2:{ rewrite land_W64, swrap32_eq, <- Ex2. change (2^64)%Z with 18446744073709551616%Z. change (2^31)%Z with 2147483648%Z. mlia. }
  pose proof (Z.add_lor_land (x32 / 2) (x32 mod 2 * (8589934591 * 2 ^ 31))) as E.
  rewrite Z.mul_assoc, land_small_mul_2p31 in E by mlia. rewrite Z.mul_assoc. lia.
Qed.

Lemma rot10_spec : forall v, (0 <= v < 2^32)%Z -> (rot10 v <= 429496729 <-> v mod 10 = 0)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#',zp%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11g000iS12g00;VS13f0O2S14g004LS15f0g001bS16g002?S17g002]S18g003BS19O1O1S1:Q17Q18!s%1!sB&;O1S1<!s2%=O1S1>O2S1?O2O2S1@g004hS1AQ!tb$89S1Bg00<QS1Cg005FS1Dg00<4S1Ef1Q!tN$3gS1F!t0$FQ!s/&!s2q!u/&GO1S1HO1!s$SS1IO1S1J!s4'KO2S1LQ1?O2S1MQ1:O2Q1EQ1DQ!s4/7!tU'!s%}!uN&N!s,%OO1!s$QS1PO1S1QO1S1RO1S1SO1S1TO1S1UQ16Q!xt&OO1!xJ%V!s,%W!xI$18_S1XQ12f0!sL$!vA$YO2g005fS1ZQ10Q1Df2!y_'!wV%!u$&[!s,%\O2S1]Q13O3O2i201zpB0120g00:\S1^f1Q1\g00@i!tZ$!y~$_Q15Q13!w-$S1`Q12!s4$>O2!s?'?O2pB1!{}$a!s/'b!sN'!s\$cg00AQS1dg00Am!t&%f1O3pB0000i212Ha!tX$1S1eQ1cQ1d!sf'!t'+pB1!sF$ff1g00?HS1gg00?bS1hg00@HS1i!t?'O2Q1`eS1jO1S1kQ1ag00JkS1lg00C1S1mO1g00KKS1nQ!s3&LgS1oQ10!s3$MES1p!s3'PQS1qg00NGS1r!s;'O2S1sg00OQS1tQ1tg00P1S1ug00Q5S1vQ!sQ&Q1sQ!sG$Q!sB%YS1w!}_%RgS1x!wz$!w[$yg00ShS1zQ!s<&3O2S1{O4g00TOS1|O7O6g00Z3!t%,uO2S1}g00ZUf0f2Q!v/$6@S1~g009\S20O2Q1ZQ!s6$[Gf0f2O2Q20O3dg00\3!t6%f1O3O4S21i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q!z1&\!ye$g00\RS2!wr&f0i257__arith!sU$5i266__sat1!s6$6i27!s6%0!s6$7!s<%O3!s}%f1Q1B!~4$\Q1C!zU$!xE%D!s2&S23O2!tE$<nS24f2!zw$198!s0$O2!yU%!ug$!y_&!s[$5!s4'Df4!s9&6!yw-000g019if3!sk/3O2S27Q!sc,Cf5!t_&!s`/Q1_Q1bQ1eQ1fQ!z5$Q1l!yv$Q!y~&Q!yy&Q!yt&Q!y?9Q!y:$Q1{g00XiS28Q1yO4Q1|O7Q1}Q2!v`%2!w\%!wS'5!u[,9f!vr%5!vr%!v~/i28!w<%!sd%8i29!s6%!sn%9O3Q11!u]']!~A&]!wD+C!v7+0Q26!ts$A!s+$!wr&f1O2f0O2S2:!s=$@Q1X!st$WQ1YO2S2;!xM&2!yK$S2<O2i2:2Hv!~<$:i2;1v!~g$;!tV,2:!tV%2:!~l$O2!w/70!s%$!w51g00KkS2=!}#%LIS2>!tJ$O2f!wQ+O4!wSHg00V4S2?!uo$?!s7&WS2@!tE$!}h%:O2S2Ag00UQS2B!s9$9O2S2CO3S2DQ!sR%!s?&!#7@%2S2E!se'KO2S2FO3O3!sQ'!t'/7Q1<O1S2GO2S2HQ2C!{b$RD!sO$Ag00SJQ1=O1O3S2I!sk$1z!sn'?!st-y!sa$Q2EO3Q!t<$!ynAi2<4__x1!wZ$<i2=4__x2!s4$=!w;'!~e%B!xs':f0O2Q1L!#=+%EQ2G!s8%!x&&E!yD,0O2f1O2!ur$O3!xq$<!s+$=f0f5f!}P$!{-9!tD62!tD42!tD92!tD0g00bc!sr33!sY$f!sJ%S2JO2S2K!t#,!~o$!#?v$O2S2M!se$!{O%BQ1CQ1Df0!#@<$2N!#@<-!s4+V!tc%YO!#7F$0f3!{v&OO!v{%!|g+DQ2K!sq$!t22f0!t#-!s3+!s~-!sq/!|=8!#4I1!|&%!zQ$PQ!#;D+McS2Q!#:l9W:S2R!|B9!#5-CW^S2SQ2C!z>&S2T!s[A2CQ!#5^-O7g00ToS2UQ1tO1g0176S2V!t[U2CQ1zQ1{!{n'!sj^!}_+!~8&W!sze2A!tfo!#F?'2XO2S2Y!t&o;O1S2ZO2S2[!s}o[O1S2\O2S2]!s}oGO1S2^O2S2_!s}oNO1S2`O2S2a!xjfH!#7B'!xSR;!xS%bO2S2c!|?+!s$48!#8C:!#8;$!sw$1Q14Q15f!#E}$O2g016\S2d!#C++3O3Q!s6/!{f&!s;1:!s612X!s62Z!s62\!s62^!s62`!s62G!#Df,2bO3O2!s$3!#Jb,<f0f6f8!#9S=2dQ2<!t/,2!uL72!uL22!uL22!uL22!uL22!uL22!uL22!uL/2!uL:!tx$O!s[,3!tx73!tx23!tx23!tx23!tx23!tx23!tx23!tx/3!tx8!#;d1!#<W+5!#<W$4!#<{$2!#XS6!s%e=O1!s$QS2eO1S2fO1S2g!s7%hO2S2i!#=c/!s4-UQ17Q2gO1S2jO2S2kO!#=v14!#=v%lO2f0Q2l!#=u&3!|t'!#H@$!#@1&7!#Gm&mO!#Fy$m!#@W'!sR&!#=@$nQ15!#M3'S2o!w-<9O2S2pQ2JO2Q!uB%q!uB0!s4&!u//!#Hj$>2Rs!|D$>!#Hp&?1spB012?!u-66O2S2r!#Qs$2s!u2&s!#A_'t!sY-3O2Q29O2Q1^!tx08!tc&3!#BZ%u!u$&!to$g00;=S2v!vt%Q1:!vu&wO1S2x!s<'!st$2pQ!sb+S2y!t/+Q1CQ2y!#U}'D!s3,O3!#O-%24!s;'Q1`!u%-D!tw0:O2S2z!t3/{!#Iz%|!uo&|!t#&!#Pg&0=US2}Q!sN&Q15!u7&2S2~!t5$!s7%!t51;O2S30!t5-31!t5%3!#R:%32!sj$!t5-><S33Q!sN&Q2w!v6'!y%1<O2S34!t#/5!tf&3!v$'g00>bS36Q!sA'!sr,!ts1=O2S37!sr/8!sW%38!vt+1CQ!s<'!sg5>O2S39Q!x\1!sN$^!sK,?O2S3:!sK-!xw+2h!xw%3;O1S3<!ts'!s_'@O2S3=!s_$S3>!s>&2h!ta$>!sq$!xy%!s3+!xy/!s;&!#Sh%!uT%?!y+1!t6'AO2S3@!t6&A!sR&B!sb%3B!t&&!t$'}Q!sI&!yB$!u7$2S3C!xw&2h!t$0BO2S3D!t$&E!t$&F!xo&F!xo0Q33Q!sI&Q3;!xj-!sr'CO2S3G!sr&H!tQ&!xb+Q36Q!s<'!se,!tY-DO2S3I!se&J!sO&J!xU0!s<&!s_2EO2S3K!xR/0f5Q1gQ1hQ!#`J$!wP&3?eO1S3L!#?e-!sA%S3Mf=Q1jO1S3N!#5b+8!vc$f!yt%O2S3O!#Lb4p-0p-!#Qg$!s%,g00BQS3PQ1mg00C]S3Qg00DIS3R!sD%FZS3S!s1%GCS3TQ!s%4g00GbS3UO1O1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O2S3\Q!ss$Q3ZO2S3]O3S3^Q3QQ!t<'HmS3_!s1%IVS3`!ts$\O2!s]'UO2S3aO3!s6'XO2S3bO3!sj+!s?'TQ3[O1S3cO2S3dQ3^!sJ&!sD%YO2S3eg00HAS3f!s`'_!s+$!tB$2j!tB,VO2S3gO3!sM6!#k8~!#k8&8Q1SO1!s$_S3h!s1&2S3i!v@-U!s9%jO3S3k!uU'a!wS+E2S3l!s1&[S3m!y#&<S3n!#?fQ!s%ST!uGA!s$CS3o!uP%p!uc-TQ3cO1S3qO1S3rO2S3s!xB,l!s+$pQ3dO3Q3bO3!s$'g00J?S3tO!#CP,!#V6$O3!#V8+=!yJ$!s+%>Q10f4O2f2!#_H+f1!sD05O2f3!sD,O4S3u!#_k'!#Vk8Q!#Vf8g00XES3!#M57f7O6S3w!#MSA!#_t$;O2S3xQ28!#M^%!#6]$!#Vj+Q!#Ve%!tl<!s=91q!#ObT3y!#W6/O6S3z!tM+!uBA!#`u,2A!uQ'!#UJ%2S3{O3S3|!#a>&{!#a4$!#a]$!s`-3y!s`'[O2O3Q3xO3S3}!t]'8!v%D!#[W8!wj:8O6S3~!uNBEQ28!#XX+!wT~!wT52A!wT0S40O6!wTI3x!vx-DQ2E!#eA'O8S41!veZ!tA@1{Q2S!#fl2!xe$42Q1!s-$3!#VQG43!w8$I!w84g01:ZS44!vgV!td%C!z^'E!#iT0UO2!}1'jO2!#4&$Q2S!sE'YO2!wH+5!u{D!|N07O8!s$'!#X=@!#iJ$i2@4__x3!s4$@i2A4__x!sH%Ai2B4__x5!s4$Bi2C4__p!#j8$Ci2D4__p!#eH$D!#?R7Q11f5Q15f!#@v+;Q!#v/&S46!#F324O2S4!#Gz%!#F0&f6O2f5O2S4!#G~,1f8!s}%!#LB%2w!s}+!#Q4%7Q1BQ47f5!#FX+S49Q2t!#P>'f5Q1Ef6!#Og-S4:!ta'!#hl$!#uD0!s+8!#l-'!s+$@!s+$A!s+$B!s+$C!s+$Df0!#C?%=O!#vb&6O2f7f6fLf=f>f5f<f4fCfEO<!#ZC$i2E7!#y4$!#u1$Ei2F!#tg$9!s6$F!s<'G2H!sH%Gi2H2H!#Z|$Hi2I2r!s>%Ii2J2q!xu%Ji2K2H8!s2$Ki2L2H!#[H$Li2M2H!#[Z$M!sh'N2H4!s2$Ni2O1r!s1$Oi2P2q!t#%Pi2Q2H!yj%Qi2R2H!y|%Ri2S2H!t?%S!ti'T1H!s1$T!yG$>!s+$:f5f0f4f7O8!s6$Tf0O1!#Y]+4!#Zz64Q!#Zz04!#Zz14!#Zz14!#Zz14!#Zz14!#Zz14!#Zz-4!#Zz8!sS+5!tp75!tp25!tp25!tp25!tp25!tp25!tp25!tp/5!tp6!#Xb;7O2!{[%!#\j%2hO2S4;!#Q1%EQ1DQ!s4'!#Zo46!{y&f0!s7,!us+!#Z{%!s6%!~Y%!#Xx29!#[$%4<!#Og$4<!#[$&!#Zd730!#ZZ,4=!tr0=!tr52<!}c$!#ZT'!#ZO;8O!#cc+2S4!$1K%4>!#\]2!sK,Q1!xU+!#~U'!#Z`&2z!s}$!sD'KO2S4?!#U$/!#ZC130Q!sG+S4@!wb+Q1CQ4@!#5#&1D!s3,!#TH-!s;&!#ZC834!t%/A!sP$S4!#T;%4B!su&!#T;+!sI&Q!#Z%737!ss/C!ss&DO2Q12Q4D!#T-3!sI&!#Yr539!sp/E!u7&!#T+/!s<'!#Yc43:!sc/F!sM%4F!#T&-!s<'!s]0=Q!wM21!#YO&3@!sA-!#Y/-3D!s?$S4GQ!#X}-4G!#:[&1D!s3,!w[0!s;%Q!#Xr43G!sy&!#V\$S4I!wS&I!sm&!wS-!#W#&!#X]33I!sk&!#Vb$S4K!wK&K!wK5!#WC&!#XS03K!sh&L!v/&!wC1L!s[3!#38,FO2S4M!se&N!sO%4N!wE0!s<&!s_2GO2S4O!wL/0Q3LQ3MQ3NQ!#WTKQ3PQ1m!#UC,!#Nv$m!s+$n!}{+P!#O]&WO2S4Q!#OM+g!sX&4PQ3j!#BC%!ss,e!sD-b!sB%!#Ur'!#R}2!#U]2!#Q$%4RQ3e!#V%14RQ!tR%g!#Pc&Q!#P^&!#PZ+S4S!#P]'!#OsZ!#GCF3x!#G#&3wO7S4T!#JjY!#NRP!#N4'2W!#N4,!#Mkd!#J+FE!ug+~O7S4U!t9C!#Ka,!#I^9!#HPB2W!#HP9!#HNF!#HF$!#H>$!#H6$!#H-$!#G~@Q27!#G<$VQ!#Gn-4!#7\%!#GS/Q27f8O2S4WQ49!#F~+4Q1Ef5!#F~0X!sq'!#:o&!#G'B!#F}M5f!#=M$S4YQ15f6!#4|%Zf7f6fN!#G'-O;!vE$!#FH$E!s+$F!s2-G!s+$!#D|$I!s+$J!s+$K!s+$L!s+$M!sJ-N!s+$O!s+$P!s+$Q!s+$R!s+$S!sz-!#Er07f0f6f9!#Er86Q!#Ck06!#Ck16!#Ck16!#Ck16!#Ck16!#Ck16!#Ck-6!#Ck6!sQ+7!tY27!tY27!tY27!tY27!tY27!tY27!tY/7!tY4!#CB52pQ1Ef8!#E=0[!#<w%!#CI$!s4&!#E=48!#E=28!uU%!#E8%!$A\$!#C\3;!#E3&\!#<P%\!#E3@7!#E3-]!th0]!th5!#E3K!sm$!{J$^!tV&^!#E--c!#BD&!#Dt134!#D3&KO2S4_O!#Do>7Q!sG+S4`Q!#Do/`!sY$O!#@:$!s3'!#@:/!s;%!#Do99!t%/a!u@&b!u@&b!su&!#@B,!sI%!#Do9:!ss/c!ss&dO!#@J$d!#@J4!sI%!#Do6=!sp/e!u7&!#@R0e!sc3!tU+@!sc/f!sM%4f!#@P/!s<&!s]0DQ!wM21!#Do'G!sA-!#Do/I!s?$S4gQ!#Do/g!sQ$!w[&!s3'!w[0!s;%!#Do6K!sy&h!u7&i!wS&i!sm&!wS-!sI%!#Do54M!sk&j!sk&k!wK&k!wK5!sI%!#Do24O!sh&l!v/&!wC1l!s[3!#D6,HO2S4m!se&n!sO%4n!wE0!s<&!s_2IO2S4o!wL/!#Do\g00]oS4pg00^[S4q!sB$;g00_<S4rQ!#E%'17Q2fO1S4sO2Q19!#E?,FQ!$_B%2O4!#Dr%gQ!#sP7!{N%tQ3aO3S4u!#sr6!vK$jO3S4v!sE'd!#Ea,\!#De1Q3QQ4Q!t<,!s{+!se,\!t51iQ3]!#Ek+e!#En&t!#Ei,!#Em-3!#oI5!#EjD!#Dy~!#Dy7A!#DyX!#D0O!#hky42Q2AO3S4w!#h]Hw!#h]9!#Ex=40!#fxR!#EPV!#EF5_!#EF0!#E<%!#;a,2r!{{&x!#4k%x!#;Z'XQ4:Q2w!#e>o4YQ!#E'%P!#e08!s+$!#E,~!#E,@9f0f8f;!#E,88!#CB18!#CB18!#CB18!#CB18!#CB18!#CB-8!#CB4!sO+9!tG29!tG29!tG29!tG29!tG29!tG/9!tG2!#`}81Ef:!#Da0!$9I&!#Bw$!s4&!#Da4:!#Da2:!uC%!#Da$2X!zk$!#C23=!#Da&z!zU&z!#Da@:!#Da-{!th0{!th5!#DaK<O2Q2XO2S4!$;K%4|!#bi32X!sA%2X!#Di49Q1E!s?$KO2S4}O!#Di>:Q!sG+S4~Q!#Di/~!#Ce%!uG$!s3'!#@4/!s;%!#Di9=!t%-5!#;L%5!#dk%5!$<F$!#@<-!sI&!#Di9@!ss/!#Gx%53O2Q12Q53!#@D3!sI&!#Di6D!sp/4!u7&!#@L/!s<'!#Di5G!sc/!$=f%55!#@J-!s<'!s]0IQ!wM21!#Di'K!sA-!#Di-4M!s?$S56Q!#Di-5!#S'$!w[%!s3+!w[/!s;&!#Di54O!sy&7!u7&!$8A$Q58!sm&!wS-!sI%!#Di6m!sk&9!sk&:!wK&:!wK5!sI%!#Di3o!sh&;!v/&!wC1;!s[3!#D0,JO2S5<!se&=!sO%5=!wE0!s<&!s_2KO2S5>!wL/!#DiW!#`0O!#AD~!#AD7Y!#AD~!#AD%!#^NZY!#^N~!#^N5!#?|5}!#?|7XQ!#]y'2X!#]tn!#?[+R!#]`~!#]`Y;f0f:f=!#?Y8:!#>$1:!#>$1:!#>$1:!#>$1:!#>$-:!#>$2!sM+;!t52;!t52;!t52;!t52;!t5/;!t50!#[#81Ef<!#?5/5?!#=K-!s4'!#?54<!#?52<!u1%!#?5%!y|%!#=^3?!#?5%5@!#6f%@!#?5@@!#?5,5A!th0A!th5!#?5K>O2Q2ZO2S5!#xG%5B!#?54Z!sA%2Z!#?54=Q1E!s?$KO2S5CO!#?5>@Q!sG+S5!#6~+Q1CQ5D!#>1%!uG$!s3'!#:X/!s;%!#?59D!t%/!#xl$S5F!uH&!#x?$!#:`/!#y7&!#?57G!ss/G!ss&HO!#:h$H!#:h4G!#>P2!w{+I!sp/I!u7&!#:p0I!sc3!tU+K!sc/J!sM%5!$Om/!s<'!s]/4MQ!wM21!#?5&4O!sA-!#?5/m!s?$S5KQ!#?5/K!sQ$!w[&!s3'!w[0!s;%!#?56o!sy&!#x|$S5M!wS&M!sm&!wS-!#yG&!#?535<!sk&!#y&$S5O!wK&O!wK5!#yM%!#?515>!sh&P!v/&!wC1P!s[3!#>T,LO2S5Q!se&R!sO%5R!wE0!s<&!s_2MO2S5S!wL/!#ziag!#yz+!#[g7!$P4%8Q!$NF,5T!#Zr/!#\=-XO2!#y{45TQ!$RF$!#[A'j!#[?-QQ3a!s+$b!#{V,!tQ28Q1QO1S5!$O\$5V!#]i$5W!sU:RO1S5XO2S5YQ!$MA$!#}C1R!sn%Z!#}C&qO2S5[!t`04pQ!#`+&Q!#`#2e!$0Z$!#_|18!s%p!%ApU!s$&!#aN+d!#aN,a!vy=R!s]%!w^$!#_~%!#`~'!#b664sO2!wH$!sB04t!xU&!s:%!w81!yU$2S5\!$R40rO1S5]!u&$!$WJ9!s_%!s\&5]O2S5^!x?+5\!xM$!#a{0!#rp1!#b,~!#b,j[!#b,~!#b,~!#b,$[O3S5_!#b,G5_!#b,T!viA[!$JQ_!#IYh5C!#bWE!#AA$`!#:J%`!#bW0!st%2ZQ!$Hzs!#J,+T!#bb~!#bb[=f0f<f?!#J/8<!#Hh1<!#Hh1<!#Hh1<!#Hh-<!#Hh0!sK+=!s{2=!s{2=!s{2=!s{/=!s{-!#`%81Ef>!#Ic0a!#Gy/a!#Gy4!t%%>!#Ic2>!tw%!#Ic%\!z-$!#H43A!#Ic&!#{c%5b!#Ic@G!#Ic-c!th0c!th5!#IcK@O2Q2\O2S5d!tV&d!#Ic4!$%H%2\!#Ic4DQ1E!s?$KO2S5eO!#Ic>GQ!sG+S5fQ!#Ic/!#|/$O!#E-$!s3'!#E-/!#|Q&!#Ic7I!t%/g!#Hn%h!uH&h!su&!#E6,!sI%!#Ic9K!ss/!%#W$S5jO!#E>$j!#E>4i!#H~2!w{'4M!sp/k!u7&!#EF0k!sc3!#I+'O!sc/l!sM%5l!#ED/!s<&!s]0mQ!wM21!#Ic'o!sA-!#Ic-5<!s?$S5mQ!#Ic/m!sQ$!w[&!s3'!w[0!s;%!#Ic55>!sy&!#}1$S5o!wS&o!sm&!wS-!#}T%!#Ic5Q!sk&p!sk&q!wK&q!wK5!sI%!#Ic3S!sh&r!v/&!wC1r!s[3!#I&,NO2S5s!se&t!sO%5t!wE0!s<&!s_2OO2S5u!wL/!#ar~!#ar~!#ar=]!#ar~!#ara]!#ar~!#arG!xj$!#ar@\!#arxV!#ar~!#arY?f0f>fA!#>i8>!#=\1>!#=\1>!#=\->!#=\-!sI+?!si2?!si2?!si/?!si+!#_981Ef@!#>E0v!#<[/v!#<[4!t#%@!#>E2@!te%!#>E%^!y4$!#<n3C!#>E&w!#5v%w!#>E@K!#>E-x!th0x!th5!#>EKBO2Q2^O2S5y!tV&y!#>E4!$?7%2^!#>E4IQ1E!s?$KO2S5zO!#>E>KQ!sG+S5{Q!#>E/!#{M$O!#9h$!s3'!#9h/!#{}&!#>E64M!t%/!%7p$S5}!uH&}!su&!#9p,!sI%!#>E84O!ss/!#zX$S60O2Q12Q60!#9x4~!#=`2!#>E'm!sp-6!%80%!#:$06!%8F3!tU+o!sc/!vq&62!#9~-6!#>#,!s]'5<Q!wM21!#>E&5>!sA-!#>E/Q!s?$S6!y/'!#>E$6!$pJ'1D!s3,!w[/!s;&!#>E6S!sy&4!u7&5!wS%65!sm&!wS,!sI&!#>E6s!sk&!$No%67!wK&7!wK4!sI&!#>E3u!sh&!#zX$!wC38!s[3!#=d,PO2S69!se&:!sO%6:!wE0!s<&!s_2QO2S6;!wL/!#a&l!#_$;F!s%~1!#^js!s%/!t1/P!#^jC!s$JS6<!sKE!s$@2S6=!$@Y2!w@-6=!#dR-5V!#dRE!#f-+s!$BP+!#cK1!$C]87Q18Q5U!tf%!#`W7!$bW-!#`W0!v#$2S6>Q!#_n$!t+7!sJ%!#eP-6>!th+!#b<,O!#`5~!#`5u_!#`5~!#`5~!#`5$_O3S6?!#`5G6?!#`5r_!#`5~!#`5Jz!#`5F^O2S6!#|$%6@!#`57^!#`5~X!#`5~!#`5[Af0f@fC!#HJ8@!#GO1@!#GO-@!#GO+!sG+A!sW2A!sW/A!sW&!#]T81EfB!#G~/6!$$@/6!$$@5!s}%B!#G~2B!tS%!#G~%!#4k$!#FO3E!#G~%6!$$R%6B!#G~?4O!#G~,6C!th0C!th5!#G~KDO2Q2`O2S6D!tV&D!#G~4!#h&%2`!#G~34MQ1E!s?$KO2S6EO!#G~=4OQ!sG+S6FQ!#G~-6!$$~&!uG$!s3'!#CI/!$za&!#G~7m!t%/!$%5%6H!uH&H!su&!#CQ,!$%5&!#G~7o!ss/!$$z$S6JO!#CY$J!#CY4!$%E3!w{'5<!sp/K!u7&!#Ca0K!sc3!#GG'>!sc/L!sM%6L!#C_/!s<&!s]0QQ!wM21!#G~'S!sA-!#G~/s!s?$S6MQ!#G~/!$%-&!w[$!s3'!w[0!s;%!#G~6u!sy&!$%=%6O!wS&O!sm&!wS-!$%=&!#G~369!sk&!$%&$S6Q!wK&Q!wK5!$%M3C!sh$;!sh&!$%,&!wC1R!s[3!#GE,RO2S6!vP%S6T!sO%6T!wE0!s<&!s_2SO2S6U!wL/!#_E~!#_E~!#_E=a!#_E~!#_Eaa!#_E~!#_EG!xj$!#_E@`!#_ExZ!#_E~!#_EYCf0fBfE!#=y8B!#=8-B!#=8&!sE+C!sE/C!sE$!#\d81EfD!#=U0V!#;k/V!#;k4!s{%D!#=U2D!tA&!#=U$G!xD$!#;~3G!#=U&W!#5-%W!#=U@o!#=U-X!th0X!th5!#=U8S6Y!tX6FO2S6ZQ2GO2S6[!t\&[!#=[4G!sA%2G!#=[4mQ1E!s?$KO2S6\O!#=[>oQ!sG+S6]Q!#=[/!$xe$O!#8~$!s3'!#8~/!$y=&!#=[65<!t%/^!#<f%_!uH&_!su&!#9-,!sI%!#=[85>!ss/!$wx$S6aO!#96$a!#964`!#<v2!#=['Q!sp/!$x0$!#9>2b!sc3!tU+S!sc/!#{N%6c!#9</!#{r&!s]/sQ!wM21!#=['u!sA-!#=[-69!s?$S6dQ!#=[/d!sQ$!w[&!s3'!w[0!s;%!#=[56;!sy&e!u7&f!wS&f!sm&!wS-!sI%!#=[6!uy%S6!$wh$S6h!wK&h!wK5!$x3&!#=[1U!sh&!$wx$!wC3i!s[3!#<z,TO2S6j!se&k!sO%6k!wE0!s<&!s_2UO2S6l!wL/!$@_{5YQ3\!$91+ZQ3]!#Yb/!$>/:5XO!$>&7!#]<'I!#[o0!$<l'e!$<l;5Y!$<Z7QQ3]!$vZ?s!#ZN0iQ5[!#Zb+d!$<v,e!#ZJ+!#ZL+!$-t'!#ZJ~!#ZJjH!#ZJ~!#ZJ~!#ZJ$HO3S6m!#ZJHm!#ZJrH!#ZJ~!#ZJI!~0$!#ZJCGO2S6n!#5D%n!#ZJ7G!#ZJ~\!#ZJ~!#ZJ[Ef0fDfG!#CO/!#Aj'b!#Aj+bQ!#@816ZQ2bO2S6!$03%6o!#@-4!$8u%2b!#@-:b!#@-%p!#@-B!sG'S6qQ!#@-/q!#@--q!#@-6q!#@-A!t%,!$}G%6!&3V%6s!#@-4r!#@-A!ss,t!ss&u!#;a%u!#;a4t!#@->!sp,v!#@-7v!#@->!sc,w!#@-%w!#;g/w!#@-8p!#@-<p!#@-:pO2S6xQ!#@-/x!sQ$!w[&!s3'!w[0!s;%!#@-9!sy$y!u7&!$zE%6z!sm&!wS-!sI%!#@-9!sk${!sk&|!wK&|!wK5!sI%!#@-6!sh$}!v/&!wC1}!s[3!tE%j!s[&~!sE%6~!w;0!s<&!sU,l!w8/!#VO~!#VO~!#VO=c!#VO~!#VOac!#VO~!#VOHp!#VOCb!#VOx\!#VO~!#VOY!#9~5n2001000010211000!s'$!sF~!sF51!sF~!sFZi2U2Hs!v`$UQ1DQ2MQ1?O2g01;>Q2KQ2LQ1?!&m8V!&%+VI!|T16!&mL<!{_%?!{7$!%yl'!&mU<O4O6Q1!&dz,3O2!&e=$KO2f0O6!yY-:f5f3f4O!sa%?i2V1q!s1$V!s+$>i2W2Ev!s2$WQ1XQ!&m2&Q2!%zM&eg01;_f1O1g01=Bf1!#6~7!u8$!&cS2P!%bbY2T!&-i:3O6!&-9-T!#4BGC!tn'1Q14f1O2Q2n!#3&3C!%\>$5!yG$f5f4O3!wF<2O6!v{%!s+$;o").
Qed.

Lemma remuw_small : forall v i, (0 <= v < 2^31)%Z -> (0 < i < 2^31)%Z ->
  v_remuw (Z_to_bv 64 v) (Z_to_bv 64 i) = Z_to_bv 64 (v mod i)%Z.
Proof.
  intros v i Hv Hi. unfold v_remuw. rewrite !unsigned_lit by lia.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32)%Z with 4294967296%Z.
  rewrite (Z.mod_small i 4294967296), (Z.mod_small v 4294967296) by lia. destruct (Z.eqb_spec i 0); [lia|].
  f_equal. rewrite swrap32_eq. pose proof (Z.mod_pos_bound v i ltac:(lia)).
  rewrite (Z.mod_small (v mod i + 2147483648) 4294967296) by lia. lia.
Qed.
Lemma pow10_le_v : forall n v, (0 <= n)%Z -> (10 ^ n <= v)%Z -> (v < 1000000000)%Z -> (n <= 8)%Z.
Proof.
  intros n v Hn Hle Hv. destruct (Z.le_gt_cases n 8); [assumption|].
  assert (10 ^ 9 <= 10 ^ n)%Z by (apply Z.pow_le_mono_r; lia). change (10^9)%Z with 1000000000%Z in H0. lia.
Qed.
Lemma rot10_range : forall v, (0 <= v)%Z -> (0 <= rot10 v < 2^64)%Z.
Proof.
  intros v Hv. rewrite rot10_eq by lia. cbv zeta.
  pose proof (Z.mod_pos_bound (v * 3435973837) (2^32) ltac:(lia)). mlia.
Qed.

Lemma div10_magic : forall x, (0 <= x < 2^64)%Z ->
  Z.shiftr (Z.shiftr (x * 14757395258967641293) 64) 3 = (x / 10)%Z.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia. rewrite Z.div_div by lia. change (2^64 * 2^3)%Z with (2^67)%Z.
  pose proof (Z.div_mod x 10 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 10 ltac:(lia)) as R.
  pose proof (Z.div_pos x 10 ltac:(lia) ltac:(lia)) as Q0. pose proof (Z.div_lt_upper_bound x 10 (2^64) ltac:(lia) ltac:(lia)) as Q1.
  set (q := (x / 10)%Z) in *. set (s := (x mod 10)%Z) in *. clearbody q s. subst x.
  symmetry. apply (Z.div_unique_pos _ _ _ (2 * q + s * 14757395258967641293)%Z).
  - change (2^67)%Z with 147573952589676412928%Z. change (2^64)%Z with 18446744073709551616%Z in Q1. lia.
  - change (2^67)%Z with 147573952589676412928%Z. lia.
Qed.

Lemma palt_eq : forall p2 a8 fl, (0 <= p2)%Z -> (0 <= a8)%Z -> (a8 = 0%Z <-> Z.land fl 8 = 0%Z) ->
  (if negb (p2 =? 0)%Z || negb (Z.land fl 8 =? 0)%Z then 1%Z else 0%Z) = Z.b2z (0 <? Z.lor p2 a8)%Z.
Proof.
  intros p2 a8 fl Hp Ha [H1 H2].
  pose proof (Z.lor_nonneg p2 a8) as N. pose proof (Z.lor_eq_0_iff p2 a8) as [E1 E2].
  destruct (Z.eqb_spec p2 0) as [Hp0|Hp0]; destruct (Z.eqb_spec (Z.land fl 8) 0) as [Hf|Hf]; destruct (Z.ltb_spec0 0 (Z.lor p2 a8)) as [L|L]; cbn; try reflexivity; exfalso.
  - pose proof (H2 Hf). rewrite E2 in L by lia. lia.
  - assert (Z.lor p2 a8 = 0%Z) by lia. destruct (E1 H). pose proof (H1 H3). congruence.
  - assert (Z.lor p2 a8 = 0%Z) by lia. destruct (E1 H). lia.
  - assert (Z.lor p2 a8 = 0%Z) by lia. destruct (E1 H). lia.
Qed.

Lemma abs32_trick : forall e, (-2^31 < e < 2^31)%Z ->
  bv_swrap 32 (Z.lxor (Z.land e 18446744073709551615)
                      (Z.land (bv_swrap 32 (Z.shiftr (bv_swrap 32 (Z.land e 18446744073709551615)) 31)) 18446744073709551615)
               - Z.land (bv_swrap 32 (Z.shiftr (bv_swrap 32 (Z.land e 18446744073709551615)) 31)) 18446744073709551615)
  = Z.abs e.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#$uop%1p%2p%3p%4p'2g0000S10g000NS11g004LS12g001ES13g001bS14g002?S15g002]S16g003BS17O1O1S18Q!s@$3gS19Q!s%,!sD&:!s,%;O1S1<O2S1=O1S1>f0O2Q12f0Q1=O2O2g004hS1?Q!t\$5FS1@f1Q14Q!t,$Q16!s%4!t-&AO1!s/%BO1S1CO1S1DO2S1EO2S1F!su&fS1G!s1$10jS1Hg00SJS1IQ!s[%Jg011QS1Kg007=S1Lf0g007[S1MQ1HQ!sF$>hS1N!s4%f0O2S1OQ1<O2O2!tl$9!s%~!s%x;!vT%!s$~!s$:S1PO2S1QO2Q1Q!xg%1?HS1Rf2O1O3i201zpB0120Q!x{$Q1KQ1@g0089S1SQ1F!x|:!s%\C!u&E!s$3S1TO1S1U!xk&6Q!s6%VO1S1WO2Q!s@%0Q!z2$f0f2O3!uI%g00:\S1XQ1SQ!{F%!uBq!s%8V!uGE!s$CS1Y!uM+W!}b$;=S1Z!uW%Q1Wg00;VS1[O3S1\O1S1]!sA'!u^$2Q!sf+S1^Q1Sg00<4S1_!sa%<QS1`Q1^!t&$O2Q1@!s3,O3pB1000g00<nS1a!s@'Q12Q1[!s1$S1bQ11g000iS1c!s<$@!tG&3!tG/d!sT&e!sd&e!t1&!t/+=US1fQ!sN&!sI$WQ1[O2S1gQ11!s7'!t&'4!t&/h!t&&iO2Q1cQ1i!s_$!t&-><S1jQ!sN&Q1\!v>'`!st&5!st/k!sL&[!ut->bS1lQ!sA+!sg+!t]'6!sg/m!sL&m!sg'!t7$!s<'!s\-7Q!xH1!sC$Xf8!s=&!xP+Y!t[$S1nO1!{<&9!sh$_!sA$`f9!sW$O2Q1@!s2+!tJ,a!s:&!w{'YO2S1o!vr$!wv&f:!s<&p!sL&p!sk&!si'f!sH&!sC$!t\$2!wZ'YQ1@f;!sf&qO!wG%q!wG0Q1j!sH&Q1n!wA+f<!s9&!w-+Q1l!s;+!sN+@f=!s9$f=!vl-!s:&!sG&>!s3'f5g00?HS1rg00?bS1sg00@HS1t!uo'O2Q1oeO1!ut+!#9D$u!#;R%!sH$f=Q1rQ1sQ!s]&!{}&beO1S1v!s`,8O2S1wQ12f8!sK&S1xg00@iS1yQ18Q!#<_$z!w>'!sV${!w;'!sB$|!sB'=!vJ'S1}!s/'~!sQ'8O2S20g00AQS21g00AmS22!t0%f1O3pB0000i212HapB0121S23Q20Q2!xQ+!t-+pB1!sF$4f1!u\18!u\%{eS25O1S26Q1}!v~$!s%,g00BQS27g00C1S28g00C]S29g00DIS2:!sI%FZS2;!s1%GCS2<Q!s%1g00GbS2=O1O1S2>O1S2?O1S2@O1S2AO1S2BO2S2CQ!sv$Q!sq$Q2?O2S2D!s4'=O2S2EO3S2FO3S2Gg00HAS2HQ!tR'HmS2I!s1%IVS2J!u6$WO2Q!s\%K!sO+E2S2L!s1&[!u6&<S2M!#@n$2S2N!tB'<Q2BO1S2OO2S2PO3S2Q!tq'!tz+L!s+$!sY+@O2S2RO3S2S!s9'>O2S2TO3O3S2UO3O3g00J?S2VO2S2!to$7Q28Q29!sy4CO3S2X!s=4DO3S2Y!uN&ZO3S2[Q!v#'Q!u_'Q2P!vm1AO2S2\!s:'R!sm$!s$%Q2V!#D>%JkS2]Q28O1!tv&KKS2^!s7$g00KkS2_!sd$_!vU%LIS2`Q10f4O2S2af2g00LgS2bQ10O1O4f1!sQ%Q!sL%5O2S2cf3Q!sG+O4g00MES2d!s7$g00McS2eg00NGS2f!s;'O2S2gg00OQS2hQ2hg00P1S2iQ2eQ!sL&Q2gQ!sB$Q2ig00PQS2j!sB:Q5S2k!sB;YS2l!uS%RgS2mQ1!#3$$S2ng00ShS2oQ!s<&[O2S2p!u8$TOS2qO7O6g00ToS2rQ2hO1Q!t49Q!t/'UQS2s!sq$6!z9+tQ2og00V4S2u!sL%VWS2v!vb$nQ!sU&9!sX+!sZ$wO3!s@-!so&xO3O4Q!td$8Q!t_+!vM;W:S2y!t{9!u:>Q2pg00W^S2z!tO'7O2S2{!tH&S2|!sfB{g00XiS2}!vs'WO2S2~!u0'7S30!u3B!s=<j!uEV~Q2oQ2p!tM'6S31Q!x;GQ!ws$Q2x!u='UO2S32O3!sv$!sB%v!t0'!vG%AO2S3!}2${!wpMQ!wkVg00YPS34!{;&DS35!tX$!tw%8O2S36Q1I!#Kf$3S37O2S38Q2}Q2t!x6'39!uuBtQ2}Q37!sV+:O7!vWHg011nS3!#4O${Q!vQ+!tH,<O8!s$%g00Z3!sp,iO2S3=g00ZUf0f2Q1rg006@S3>g009\S3?O2Q1GQ!s6$[Gf0f2O2Q3?O3dg00\3!ut$[f1O3O4S3@i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#KF$7i284__x4!s4$8i294__x5!s4$9Q!#<Y0Q1ng00\RS3A!#A'&GQ1!uS$!#C~%f5O2f3!#Cn-!#?~&1O2S3BQ12f1!#@K'\Q!so'S3C!#J<'f5!#ER%!sz%Wf6!sz62Q1>f4O2Q12f4Q1=O2S3D!vo%10Q1Kf4!sk$f5!s\'!s+8125!s+$6!s+$7!s+$8!s+$9f0f7f>f6fEf=f<f4fCfDO9i2:7__arith!w-$:i2;7__sat10!s7$;i2<6!s7$9!s6$<!s<'=2H!sH%=i2>2H5!s2$>i2?2r!s>%?i2@2q!s2%@i2A2H8!s2$Ai2B2H7!s2$Bi2C2H6!s2$C!sh'D2H4!s2$Di2E1r!s1$Ei2F1q!s1$Fi2G2H3!s2$Gi2H2H2!s2$Hi2I2H1!s2$I!th'J1H!s1$J!#W|$Q1FO2S3Eg012QS3FQ1FO1O6!w+&3Ef1O3!#TA$f!#R;+!sa'KQ1L!#N/%EO2S3GQ!#Y1&Q1Nf0!#Xy'PO2S3HO2Q3H!s7%Rf3O1!#R}&!#UH&`f2!xU$!t59!t'&O!st&IO2Q3I!st6g01?ef2Q1[O2g016\S3JQ12!s8&S3K!zl&2O2S3LO2Q!sE%3!#J{%!sB$3O2S3M!ub94!ub&N!ub-`!zJ&!ub+OO2Q3O!tl'4O1O3f0!{/&!t5$X!{i&S3P!#N-,U!#N-$3Q!#N-'6!|2'UQ1`f6!sZ&RO2!#Oc%U!#N1-S3SQ1a!sL+T!#I[&!s4$U!#N7/7!s<&V!|n$Q3V!sq&!so'WQ1f!sK+X!so$U!#N=/UQ1@f8!sG&Y!vX%3Y!#N=/S3ZQ1j!sK+[Q3Q!#NC+9!~`&!#NC'S3\Q1l!s>&S3]!sT-@f:!~I%:!sS,^Q1`!s=&S3_!sM&;!s6&`!s6$Xf<!wr&a!w&-E!w&&bO1S3c!w,&=!w,'E!#OK%E!x&%@!s2+!tH,dQ1a!s=&S3e!w&'!s4$f!w&0>!s<&g!w&&g!sq&!so'hQ1f!sK+i!so$E!zc&j!w,'EQ1@f?!sJ&k!w,&k!w,2lQ1j!sK+mQ3b!w,,@!s<$!w,0nQ1l!s>&S3o!sT-@fA!s<$fA!sS,pQ1`!s=&S3q!sM&B!s6&rQ10f5!#O50!vW%3feO1S3s!u=$!#RC&!sA$S3t!#RF2!|G%3U!sY$u!sY$!#R<&!sA$S3vQ!#R7%DO2S3wQ!#R++D!t;$!t|'x!s/'y!#Q<%!#Qd%D!#Qd+!#Q^%3z!#Q^0!uF${!#9+,1S3|Q1zQ1~Q23Q24Q26Q1}f4Q25O1S3}Q3xp-!#<%10!#M\3!#O%'OO1O2S3~!s?'XQ!#NL$!#MJ,I!s+$!#PA$Y!#PA%!sB&!s^,P!#Ob3S!s`1UO2S4!tH/=!tH$41!#N#&!#N',!t}'H!#NO,!s/%D!s/&41!t+&40!t^$O3S42!sh+Q!#Nf,Q!#Na%Q!#N\,!#N1%3O2S43f2Q2c!#NM-af5!#NC-Q!#N>%!#EMmQ2pQ!#J5+6!#Ka'!v/$4!#Ce%!shA44Q2}Q!#F,$!#Ez%CO1O3S45!#J?'!#J<~!#J<145!#J<246!#J<It!#I~245Q2wO3Q44!#Is~!wL+33!w7H33!w7$2!#N=+4!w#~!w#432!w#2!v|[32Q2{O3Q33!v|-S4!w#E!#LRD!tl+!wsZ39g00XES49!sE7f7O6!#MPI!#O#%!#]L'!uz$!#T#&!#MJ&O8O8Q3=Q3@pB212!#Ep$!#F&$!#KW$!#KO$6!#Kq$!#Ki$!#Ka$i2K4__p!#LO$K!#6l5!#K@'4O2S4:!#B>%!#9x%b!#K@+4;!#=}%3!#=}'f5O2f6!#K80!sh+!#:/%Q!sh-<!sh&5!#Bn'f4!sh32f5!#AY/>f6O2f:O!#Ky&!vF&f6!#Kw?!#L'I!s+$K!#E'$LQ1=O2f9f:f@fLfAf8f?f7fFfGfKO!#Ke$:i2L!#L4%!wH%L!s+$;!s+$!#L0'M!sI&!#JQ$M!sO-=!s+$>!s+$?!s+$!x=%A!s+$B!s+$C!sJ-D!s+$E!s+$F!s+$G!s+$!#KB$I!sz-J!v<1Q1`!#GA&4=O3g00bcS4>!sH0!#KL97!#=]$4?Q!#J<17!#J<+S4@!#yW,P!#Gl%!s]$AO2S4B!t+5f0Q1P!sq6!#zG-!y+$KQ4B!#Iv$4C!u8&D!#pm%!#xh0!tb4EQ1XQ!sS+!#vD-K!tv&4?O!#Jz$!t#&F!#SB'Q1`Q4F!#Sw'@!s3,!zX,a!s;'Q1b!#Ey-!t10!#IF$!v%$G!t;1H!#^R$4I!#FG$4I!t/&!t,'fQ!sI&Q!#v15!t,-9!t,&J!t,1K!t,&LO2Q1cQ4L!#q{2Q!sI&!#v?3!t&-:!t&&M!t&1N!s_&!#rJ-Q!s<+!#vM1!su-;!su&O!su1P!s_%4P!su,`Q!s<'!so8!#KI%4Q!so/!sV,X!#Jh&4RQ!#KT'>!#KT/>!#5%'g!#KM,4SQ1a!#J\&4TQ!#KB-!#JG$2Q3k!sa&!sZ'UQ1f!#JG&4VQ!#K,1!#J2%4W!wN&W!#K,04XQ1j!sK+Y!#JW+3q!#J~-4ZQ1l!#JQ&4[!sM-rfB!sL,\Q1`!#Jg&4]!vZ%fC!s6&^!sV$sQ3tQ1vQ1xg01@JS4_fFO1Q3J!#8G+FO!#[V'RfFO1fFO3O!#7#%fF!#74%!sF-Q13fFO1O3O2O2S4`Q1RfG!#3Y$3wQ3yQ3zQ!#In6Q!#Ig&!#9|6!#Im4!#qX-Z!#I]1K!#H22!sT,\Q2RO3S4a!#Ht79!#Iz3XQ2F!t+;PQ!#rF$!sk+!#HyB!#HX$!#Ht53!#I=%6O2O4O4S4b!#HyAg0176S4c!#Doq2x!#eg&4dQ!#@J98O6S4eO7!t5Yx!#B</S4f!#C{F34!sb%O!#F1+!#J1[!#ICKx!#IC6!#LU$:O2O3Q2w!#EM/g!t_C!#oJ[!#n\P!#k+$!#k2%!#ll$PO2S4h!#KQ%hO3Q!#nr944!#ng%S4i!#KuK4f!#L?v!#nY%!zN'!zK;9O6S4j!x{-!#m_+!#G;^N4__x!s@%N!#GA$i2O4__p!#lj$O!#4T;!#67$3Lf6!#5y$3K!#9f%1Q13!$<6$O2O2Q!#GU'4!#GU+7O2f5!#9u-k!sr%!#e0%!$,\$4lQ!#lS,!#;M'f7!#;B0!#lc&8O2!#I0$!$3v,2f6!#Gj17O2f<!#7m+K!#ce%f7O3S4n!#Gc=!#GoNN!#Gu$!s+$O!#G{$O!#hZ%!v$$7fOO3f<fCf;fOf7fBf8fAf9fHfJfNO!#Fq$:i2P!#Gf%!x8%P!s+$!#Gl$;!s2-!#Gx$Pi2Q2z!#mY$Qi2R2H!s2%R!#GB,!#H>yHQ1JQ4CO2Q3FQ4C!#l^$LQ4A!wl$g01@l!s3$X!#GB%!#@$+7!#@$/7!#@$&4?!$7^0!s?%!#?z/!#E&$2Q4G!#?z/Q1f!#EL%!#?t/!#DQ$cQ4J!#D:2!#Ds%!#ck/!#D&$!#Ck0!s;'!sN+4Of;!#C<,!#Ch%!s@$QQ!#?U'!#>DEQ10!#<<&!#<8+`!|V$O2!#]\Z!$$3CQ2}Q!#\b,S4o!#3]'4o!#3SB!uV$t!}h$!#wF&!wJ-!|-%f0f8f7O!sd%:i2S!#u:$!#tt$Si2T!s6%!s~%Ti2U!s6%!sV%U!s<'V!s<%!#t\$V!sb%!z;-!z_HO2O6Q3Rf0O!#u]$Ji2W2Hn!uA$Wf0O1Q4:Q3PQ3SQ3TQ3WQ3XQ3ZQ3[Q3\Q3]Q3^Q!#m$$!#lv$3aQ3dQ3eQ3hQ3iQ3lQ3mQ3nQ3oQ3pQ!#iK$3r!xq-uQ3v!#D=IQ!#D12H!#CR,!s/%YQ!#d`/!#CR1!#eH-!#g72EQ41!#CGL!#e8$!$4d-!s2'!zRC!#_GD!#]Mb!#CF$t!#]M`!#<T95O6Q!$'rK!tY$!#];5!#<zQ!#\{1!#;O,!#\%$!#[u'!#\_'Uf2!#;4$!#41'3MQ11f6Q!$$b-[f4!#[b?!#:e6!#[J$Q1>fLO2!#[F%!#[B&!$#E$:!s+$!#[75!s+$!#[+~!#[+41[Q4=O3Q!#Zp$1[Q!#Z-'4A!s8$!sL%!#Yq,[O!#YqHA!#v9$4p!#TY%q!#Yq,!#YW%q!#YW74?!#?X%!s]$r!#YO0r!#YO-r!#YO6r!#YO=4G!t%/s!#X6%t!#;P%t!#Y=4s!#Y==!#;R%!ss&u!ss&v!#;o%v!#Y'4u!#Y':4M!sp/w!#Xq7w!#Xq:4O!sc/x!#X_%x!#X_/x!#X_44Q!s],!sD+4RQ4SQ4TQ4UQ4VQ4XQ4YQ4ZQ4[Q4\Q!#Um$!#Uc3Q!#U^%!#Tl{PQ2GO3Q!$FU7QQ2[!#T}APQ!#To3!#7a5!#SLCQ!#SGP4d!#n`G!#Kz&!#S%<4fQ4e!#QzF!#Pc~!#PcU2wQ2p!#PM,!#P4Nd!#:1Zj!#VPF!$?:'!#Oqq!#Oi-!#OaI!#OW&f2!#^f&3Kf6!#:R$kQ!#N~3f7!}k-!#Ne-cQ1[!#PU%f<Q12f7!$kV%Q!#NQ}Q1>fOO!#NQ'Q13fOO1!#NVD!s+$!#NKA!s+$Q!s+$!#N?~!#N?/p!#N?%p!#N?-!$9l$BQQ4A!s=$!#G-0X2Hp!xY$Xf0O1n2001000010211000!s'$i2Y1o!sW$YQ1Nf2Q1<!sz$C3!s2$g0198f2!#M4%LQ3!$/r&3N!#J/,00!#6RG!#Lw4!#EK$!#52+!#DFE!#[N$<!#_#'!{t;Q1|f!$A3$!xA%!#Jw$T!s+$U!s2-!#K=%i2Z!#KS$!v\%ZO3O6!#?@&@!uw&O2f0O6i2[2E!#uJ$[Q1Mf1!#Rf%0aBf1O1O6i2\2He!w?$\i2]1!s1%]o").
Qed.

Definition K_set12 (K : midK) (eb : list byte) : midK :=
  MidK (K_pad K) (K_jk40 K) (K_jk8 K) (K_jk3 K) eb (K_jk37 K) (K_p1 K) (K_prefix K) (K_pl K) (K_plz K) (K_pfx K) (K_Ft K).
Lemma lor48_digit : forall d, (0 <= d < 10)%Z -> Z.lor d 48 = (48 + d)%Z.
Proof.
  intros d Hd.
  assert (H : (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9)%Z) by lia.
  destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]; reflexivity.
Qed.
Lemma le1_small : forall v, (0 <= v < 256)%Z -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof.
  intros v Hv. unfold le1. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. reflexivity.
Qed.
Inductive lboxed : list Z -> list Z -> Prop := LBoxed : forall a, lboxed a a.
Lemma lboxed_intro : forall b : list Z, exists a, lboxed a b.
Proof. intros b. exists b. constructor. Qed.
Lemma rw_cells_CB_length : forall m A n (bs : list byte) rest, rw_cells usegs m A (CB n bs :: rest) -> length bs = n.
Proof. intros m A n bs rest [[Hwf _] _]. cbn in Hwf. destruct Hwf as [H _]. exact H. Qed.
Lemma sign_trick : forall e, (-2^62 <= e < 2^62)%Z ->
  (Z.land (Z.shiftr (Z.land e 18446744073709551615) 62) 2 + 43)%Z = (if e <? 0 then 45 else 43)%Z.
Proof.
  intros e He. rewrite land_W64, Z.shiftr_div_pow2 by lia.
  destruct (Z.ltb_spec0 e 0).
  - replace (e mod 2 ^ 64 / 2 ^ 62)%Z with 3%Z by mlia. reflexivity.
  - replace (e mod 2 ^ 64 / 2 ^ 62)%Z with 0%Z by mlia. reflexivity.
Qed.
Lemma u8_small : forall t, (0 <= t < 256)%Z -> u8 t = t.
Proof. intros t Ht. unfold u8. apply Z.mod_small. lia. Qed.

Lemma bytes_at_slice : forall m a (bs : list byte) i n, bytes_at usegs m a bs -> (i + n <= length bs)%nat ->
  bytes_at usegs m (a + Z.of_nat i) (firstn n (skipn i bs)).
Proof.
  intros m a bs i n H Hin.
  rewrite <- (firstn_skipn i bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite firstn_length_le in H by lia.
  rewrite <- (firstn_skipn n (skipn i bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.
Lemma zb_zsub : forall l i n, (0 <= i)%Z -> (0 <= n)%Z -> zb (zsub l i n) = firstn (Z.to_nat n) (skipn (Z.to_nat i) (zb l)).
Proof. intros. unfold zb, zsub. rewrite <- firstn_map, <- skipn_map. reflexivity. Qed.
Lemma zb_length : forall l, length (zb l) = length l.
Proof. intros. unfold zb. apply map_length. Qed.
Lemma zb_app : forall l1 l2, zb (l1 ++ l2) = zb l1 ++ zb l2.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma zsub_length : forall l i n, (0 <= i)%Z -> (0 <= n)%Z -> (Z.to_nat i + Z.to_nat n <= length l)%nat -> length (zsub l i n) = Z.to_nat n.
Proof. intros. unfold zsub. rewrite firstn_length_le; [reflexivity|]. rewrite skipn_length. lia. Qed.
Lemma pad_id : forall o c w l fl, (w <= l)%Z -> pad o c w l fl = Some o.
Proof.
  intros. unfold pad. rewrite (proj2 (Z.leb_le w l)) by lia. rewrite Bool.orb_true_r. reflexivity.
Qed.
Lemma land_le_r : forall a b, (0 <= a)%Z -> (0 <= b)%Z -> (Z.land a b <= b)%Z.
Proof.
  intros a b Ha Hb.
  assert (E : Z.ldiff (Z.land a b) b = 0%Z).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.ldiff_spec, Z.land_spec, Z.bits_0. destruct (Z.testbit b n), (Z.testbit a n); reflexivity. }
  pose proof (Z.ldiff_le _ _ Hb E). lia.
Qed.

Lemma fwritex_callR : forall ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q S L Fp : Z)
    (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk bs : list byte),
  rw_cells usegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk)) (B + Z.of_nat (length content)) j2 lbfw) ->
  rw_cells usegs m B [CB (length content) content; CB (length junk) junk] ->
  Z.land (bv_unsigned fl0) 32 = 0%Z -> (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z ->
  (0 < B)%Z -> (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z ->
  (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z ->
  bytes_at usegs m S bs ->
  Z.of_nat (length bs) = L ->
  (length bs <= length junk)%nat ->
  stk usegs m (q - 64) q ->
  mem_inv usegs m ->
  (64 <= q < 2^64)%Z -> (0 <= S)%Z -> (S + L < 2^64)%Z -> (0 <= Fp)%Z ->
  (Fp + 148 <= q - 64 \/ q <= Fp)%Z ->
  (B + Z.of_nat (length content) + Z.of_nat (length junk) <= q - 64 \/ q <= B)%Z ->
  (S + L <= q - 64 \/ q <= S)%Z ->
  (S + L <= B + Z.of_nat (length content) \/ B + Z.of_nat (length content) + L <= S)%Z ->
  (S + L <= Fp \/ Fp + 148 <= S)%Z ->
  evt usegs (fwritex_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp fl0 j1 j2 lbfw B content junk S bs m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) (Z_to_bv 64 Fp) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x29d14) fc None m (seg_rom usegs)).
Proof.
  intros. apply fwritex_call; try assumption. unfold wfile. idtac. idtac.
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; assumption.
Qed.
Definition K_set37 (K : midK) (bf : list byte) : midK :=
  MidK (K_pad K) (K_jk40 K) (K_jk8 K) (K_jk3 K) (K_jk12 K) bf (K_p1 K) (K_prefix K) (K_pl K) (K_plz K) (K_pfx K) (K_Ft K).
Lemma pow10_succ : forall s, (1 <= s)%Z -> (10 ^ s = 10 * 10 ^ (s - 1))%Z.
Proof. intros s Hs. replace s with (Z.succ (s - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. Qed.

Lemma rel_slice9 : forall (bf : list byte) (b : list Z) s,
  (forall i, (s <= i < 9)%Z -> nth_error bf (Z.to_nat i) = Some (Z_to_bv 8 (znth b i))) ->
  (9 <= length bf)%nat -> (9 <= length b)%nat -> (0 <= s <= 9)%Z ->
  firstn (Z.to_nat (9 - s)) (skipn (Z.to_nat s) bf) = zb (zsub b s (9 - s)).
Proof.
  intros bf b s REL Lbf Lb Hs. rewrite zb_zsub by lia. unfold zb.
  apply nth_error_ext. intros n.
  rewrite !nth_error_firstn.
  destruct (PeanoNat.Nat.ltb_spec0 n (Z.to_nat (9 - s))); [|reflexivity].
  rewrite !nth_error_skipn, nth_error_map.
  replace (Z.to_nat s + n)%nat with (Z.to_nat (s + Z.of_nat n)) by lia.
  rewrite (REL (s + Z.of_nat n)%Z) by lia.
  destruct (nth_error b (Z.to_nat (s + Z.of_nat n))) as [v|] eqn:E.
  - cbn [option_map]. f_equal. f_equal. unfold znth. destruct (Z.ltb_spec0 (s + Z.of_nat n) 0); [lia|].
    erewrite nth_error_nth; [reflexivity | exact E].
  - apply nth_error_None in E. lia.
Qed.
Lemma zx32_wval : forall ws i, zx32 (wnth ws i) = Z_to_bv 64 (wval ws i).
Proof. intros. unfold zx32, wval. f_equal. Qed.
Lemma dot_bytes : forall m, mem_inv usegs m -> bytes_at usegs m 66482 [Z_to_bv 8 46].
Proof.
  intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma rel_slice : forall (bf : list byte) (b : list Z) s n,
  (forall i, (s <= i < 9)%Z -> nth_error bf (Z.to_nat i) = Some (Z_to_bv 8 (znth b i))) ->
  (9 <= length bf)%nat -> (9 <= length b)%nat -> (0 <= s)%Z -> (0 <= n)%Z -> (s + n <= 9)%Z ->
  firstn (Z.to_nat n) (skipn (Z.to_nat s) bf) = zb (zsub b s n).
Proof.
  intros bf b s n REL Lbf Lb Hs Hn Hsn. rewrite zb_zsub by lia. unfold zb.
  apply nth_error_ext. intros k.
  rewrite !nth_error_firstn.
  destruct (PeanoNat.Nat.ltb_spec0 k (Z.to_nat n)); [|reflexivity].
  rewrite !nth_error_skipn, nth_error_map.
  replace (Z.to_nat s + k)%nat with (Z.to_nat (s + Z.of_nat k)) by lia.
  rewrite (REL (s + Z.of_nat k)%Z) by lia.
  destruct (nth_error b (Z.to_nat (s + Z.of_nat k))) as [v|] eqn:E.
  - cbn [option_map]. f_equal. f_equal. unfold znth. destruct (Z.ltb_spec0 (s + Z.of_nat k) 0); [lia|].
    erewrite nth_error_nth; [reflexivity | exact E].
  - apply nth_error_None in E. lia.
Qed.

Lemma pad_callR : forall ra gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q Fp C W L FL : Z)
    (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk : list byte) (canary : word),
  rw_cells usegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk)) (B + Z.of_nat (length content)) j2 lbfw) ->
  rw_cells usegs m B [CB (length content) content; CB (length junk) junk] ->
  Z.land (bv_unsigned fl0) 32 = 0%Z -> (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z ->
  (0 < B)%Z -> (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z ->
  (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z ->
  rw_cells usegs m 200184 [C8 (Z_to_bv 64 402392)] -> rw_cells usegs m 402392 [C8 canary] ->
  stk usegs m (q - 368) q ->
  mem_inv usegs m ->
  (0 <= C < 256)%Z -> (-2^31 <= W < 2^31)%Z -> (0 <= L < 2^31)%Z -> (0 <= FL < 2^32)%Z ->
  (W - L < 256)%Z ->
  (pad_n W L FL <= Z.of_nat (length junk))%Z ->
  (402392 + 8 <= q - 368)%Z -> (q < 2^64)%Z ->
  (q <= Fp < 2^64)%Z -> (q <= B)%Z ->
  evt usegs (pad_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp fl0 j1 j2 lbfw B content junk canary C (pad_n W L FL) m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 C) (Z_to_bv 64 W) (Z_to_bv 64 L) (Z_to_bv 64 FL) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2b564) fc None m (seg_rom usegs)).
Proof.
  intros. apply pad_call; try assumption.
  - unfold wfile. idtac. idtac.
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; assumption.
  - unfold ssp_cells, got_ssp, ssp_guard. idtac. idtac. split; assumption.
Qed.

Lemma fint_d : forall k big a r d o d' o', fmt_fp_fint k big a r (d, o) = Some (d', o') -> (d <= r + 1)%Z -> d' = (r + 1)%Z.
Proof.
  induction k as [|k IH]; intros big a r d o d' o' H Hd; [discriminate H|].
  rewrite fmt_fp_fint_step in H. destruct (Z.leb_spec0 d r).
  - unfold fmt_fp_fint_body in H. destruct (fmt_u (znth big d) (zrepeat 0 37) 9) as [[s b]|]; [|discriminate H].
    destruct (if negb (d =? a) then _ else _) as [[s1 b1]|]; [|discriminate H].
    apply IH in H; lia.
  - injection H as <- <-. lia.
Qed.
Lemma F2_extends : forall o big z p fl d o2, ffp_F2 o big z p fl d = Some o2 -> extends o o2.
Proof.
  intros o big z p fl d o2 H. unfold ffp_F2 in H.
  destruct (fmt_fp_ffrac BIG_FUEL big z _) as [[[d3 p3] o3]|] eqn:E; [|discriminate H].
  apply ffrac_extends in E. apply pad_extends in H.
  eapply extends_trans; [|eapply extends_trans; [exact E | exact H]].
  destruct (negb (p =? 0) || negb (Z.land fl ALT_FORM =? 0))%Z; [apply extends_out | apply extends_refl].
Qed.

Lemma landW_sign : forall x, (-2^63 <= x < 2^63)%Z -> (Z.land x 18446744073709551615 < 9223372036854775808 <-> 0 <= x)%Z.
Proof. intros x Hx. rewrite land_W64. change 9223372036854775808%Z with (2^63)%Z. Z.div_mod_to_equations. lia. Qed.

Lemma rel_sliceN : forall (bf : list byte) (b : list Z) N s n,
  (forall i, (s <= i < N)%Z -> nth_error bf (Z.to_nat i) = Some (Z_to_bv 8 (znth b i))) ->
  (Z.to_nat N <= length bf)%nat -> (Z.to_nat N <= length b)%nat -> (0 <= s)%Z -> (0 <= n)%Z -> (s + n <= N)%Z ->
  firstn (Z.to_nat n) (skipn (Z.to_nat s) bf) = zb (zsub b s n).
Proof.
  intros bf b N s n REL Lbf Lb Hs Hn Hsn. rewrite zb_zsub by lia. unfold zb.
  apply nth_error_ext. intros k.
  rewrite !nth_error_firstn.
  destruct (PeanoNat.Nat.ltb_spec0 k (Z.to_nat n)); [|reflexivity].
  rewrite !nth_error_skipn, nth_error_map.
  replace (Z.to_nat s + k)%nat with (Z.to_nat (s + Z.of_nat k)) by lia.
  rewrite (REL (s + Z.of_nat k)%Z) by lia.
  destruct (nth_error b (Z.to_nat (s + Z.of_nat k))) as [v|] eqn:E.
  - cbn [option_map]. f_equal. f_equal. unfold znth. destruct (Z.ltb_spec0 (s + Z.of_nat k) 0); [lia|].
    erewrite nth_error_nth; [reflexivity | exact E].
  - apply nth_error_None in E. lia.
Qed.
