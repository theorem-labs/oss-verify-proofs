(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/U/F_fmt_fp_pre4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 33 of its 413 lines of code are new or changed and 27 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import SFModel Arr Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.P Require Import FmtFp_split FmtFp_splitR FmtFp_splitH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import F_memset F_memcpy F_fwritex F_pad F_divtf3_main F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import R_m2s I_consts I_qck F_achk F_fpA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_fmt_fp_pre4 () := KReplay.lz_vm "##ZTI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>tC!v878eq_ind_r!s`<6modulo!vv82eq!w849Datatypes4bool!w=>3ltb!sC<4lxo!tc=4land!t#=ad!sC=9ltb_spec!u/=7reflect00K!uRA!w6=6ltb_lt!sF<7div_mod!w[83not!ym@!tF=3mul!sC=div!sC<=mod_pos_bou!vz>!sM$neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!yx;1!wo<:comparison!y~>7!sL%!~B=>pow!uq$nonneg!{Q84True!t3>:pow!sf&!yK=list02I4!sj&9micr!v1$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!zd@!t_L2!vP<3nat!sEC1!vBN2!taK5!sOK7!tLN1!y0B!{O=!sF%!x|76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|37!sJF4K!uHL1!|7>5PExpr!t@8!sI2!|\?N!zyF3Op2!yz?!v\$!sF=6option!t78!tx2!sIF3!sIE5!wKF5!ulI3!sqF3!sqI5!u/E6!{#<8B!t<&!sH6!~t-CZ!sT$Checker_sound!sXA=!sX0!sR6!}d&4f!|O5!#:_$5False!#@aC2!#@a@geK!tv@!#5F/!#96C2!sGC3C:9OSSVerify6!s|$s4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit4GzFP3Lib7ZBridge<zb_lxor_sign!t-oSFModel8land_W64!#Bf<b2z!tGj1P<FmtFp_splitH9gadj_condC45stdpp9bitvector;definitions8bv_swra!#LI=sub!{pE4!u=j2SF;SFW1_lemmas:!tj$32_eq!t/e5GzFPB1A=F_fmt_fp_pre47!vH%1!t-~dj_c2!t-{8!u6&2!#J`8iff!s?86!#OV$!#6,E6!#OX8or!#>MG9!#H\<mod_add!v7{5rot10!w=|!t+$_eq!#5}<shift!#Qq<3abs!sC<;lt_ge_case!sK=8abs_spec!#5s~on!tP?!sI$0!#V4=?!u|%_div_pow2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Lemma lxor_sign_lt : forall x y, (-2^63 <= x < 2^63)%Z -> (-2^63 <= y < 2^63)%Z ->
  (Z.lxor (Z.land x 18446744073709551615) 9223372036854775808 <? Z.lxor (Z.land y 18446744073709551615) 9223372036854775808) = (x <? y)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#$VXp%1p%2p%3p%4p'2g0000S10Q10g000NS11g000iS12g001Eg001bS13g002?S14g002]S15g003BS16O1O1S17Q!s@$3gS18Q!s%0!sG&9O1!s/%:O1S1;O2S1<O1S1=f1O2g004LS1>f1Q1<O2O2S1?Q1?g004hS1@!ti%5FS1Af3Q13Q!t=$Q15!s%4!t;&BO1S1C!t@'DO1S1EO2S1FO2S1G!su&fS1Hg006@S1Ig006`S1Jg007=S1Kf0!t/:!s%~!s%aD!ud%!s$~!s$4S1LO1S1MO2S1NQ1Kg007[S1Of3!v[$8!s%~!s%u:!ufE!s$sS1P!s,%QO2S1RQ1MO2O2Q1Jf4f3O2S1SO3i201zpB0120Q!{o$Q1Af2Q!{0%T!s6$HQ1IQ1JQ1KQ1Af4!sB&U!su$Q1NO2Q1SO3!sj2g0089S1VQ1G!}%$!s\$!su/f0!sw$!sD%S1W!sm9Q1VQ1T!sh9!sE'U!sE,f0!sm0g008Vf3f2!~`$99S1XQ1>!s7%Q1J!s/%S1Y!s[$!s{$!sF$5f4O2!t54Af7!tQ&!u#$Z!u~&[!sF,6!sF,!s0$O2f1O3f1Q1>f6f5O2S1\!u7$0Q11!v#,1f0O2S1]g009\S1^O3Q1>f2f1O2S1_pB1000Q1>!sN%!s],!sG&`Q1^O3!sL%S1aQ1_!sI'Y!s@-g00:<!sh%f0n20010!s#$12!s-%0i211m!vT$1i221n!s1$2!t|'apB1121!s+$2f!w_+Af8!v1/b!v1&cQ1[g00:\S1dQ!s<&g00;=S1e!tk$0Q1Fg00;VS1fO3S1gO1S1h!sA'!t#$9!t#/iQ1Vg00<4S1j!sa%<QS1kQ1i!w-&!t_$!s3%S1lO2!um-<nS1m!sC'Q1>Q1f!sN&n!wL$2!s7$!uF':!tE/o!sO&p!s_&p!t<&!t&+=US1qQ!sN&!sI$FQ1fO2S1r!t&$!s7%!t&';!t&/s!t&&tO2!tR$t!s_$!t&-><S1uQ!sN&Q1g!v<'k!st&<!st/v!st&wQ1f!ur->bS1xQ!sD&!sj-!t`'=!sj/y!sj&zQ1y!sj'!t=$!s?%!s_0>!s_/{!sF,dQ!s4+!x=1?!sW/|!s;$j!v;$kQ1|!vu&!t,$!s3'!tP,m!s;'Q!wx8@!t$/}!u:&~!wU&~!st&!sr'qQ!sI&Q!wh8A!sr-20!sr%21!wh%21!wh0Q1uQ!sI&!wc6B!so/!#4h&!w`+Q1xQ!s<+!w[4C!sb/3!s3%23!wX/!s<&S24!s_0D!s_/5!sI&6!w^%fE!sC&!w]&fF!wJ/fF!vF&Q1A!s2+!wH-!s:&!wG2fG!t2&7!w4%2!#5v$!w4-!sH&!w32fH!s^&8!vx&8!vx3!sH&!vw/fI!vd6!s;+!vc,fJ!s9$fJ!vO-!s:&S29!sJ&K!s6&:!v;&M!v;2N!v;0N!v;-!s2%S2;!v>1N!v>8O!sS&<!v>&<!v>4O!v>8P!s^&=!v>&=!v>4P!v>5Q!s[&>!vA2Q!vA5R!sQ&?fR!vD/!s=%!sJ&S!s3'f5g00?HS2@g00?bS2Ag00@HS2B!#6H&!uo$eS2CO1S2D!ux+!#:L$>f!|3%O2S2Ef=Q!sL%F!sL,!xs$>!#9?%O2S2GfE!sL&H!sL,@!sL%@!sL+IfM!sL&J!sL,H!sL%H!sL+Kg00@iS2LQ17Q1;O2S2M!#8R&7O2S2N!wt';O!#8k'<!w0'S2O!s/'P!sN'!s\$Qg00AQS2Rg00AmS2S!t,%f1O3pB!#<<$32HapB0123S2TQ2QQ2R!si'!t-+pB1!sF$UQ!to&EO2S2VQ!td,E!vz$!tS'W!s/'X!sw&!tG&E!tG,!tA'Y!tA1F!tA3Zf1Q2@Q2AQ!x6&7!x6$2NeS2[O1S2\Q2Wf4Q!s3%]Q2Op-0!s%+!y:$!s%<g00BQS2^g00C1S2_g00C]S2`g00DIS2a!sI%E2S2b!s1&[S2c!s1%F<S2d!#M}$2S2eg00FZS2f!sC%GCS2gQ!s%:g00GbS2hO1O1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO2S2qO3S2rQ!tc$Q!t6$Q2oO2S2s!s:1mO2S2t!s:'b!s+$e!sC'kO2S2uO3!sY1jO2S2v!s4'hO2S2wO3!s$'Q2`Q2w!s+$!sz8gQ2pO1S2xO2S2yO3S2z!sP'q!sY4sO3Q2u!t#/g00HAS2{Q!w5'HmS2|!s1%IVS2}Q1!#Q8'L!vQ%~O2S30Q2wO3S31!t2'|Q10Q3!uK+iO2S32O3S3!ud2!wO+xO1S34O1S35O1S36O2S37!u14s!s^'lO2S38!v6,g00J?S39O2!s$'g00JkS3:Q2_O1!sG$KKS3;!s5$g00KkS3<!ts$!s+,g00LIS3=Q10f8O2f4g00LgS3>Q10O1O4f2!sT'!sI$:O2f6Q!sD+O4f1!st/!sL&9O2f5!sL,f3!s>&7O2O4O4S3?g00MES3@!sH$g00McS3Ag00NGS3B!s;'O2S3Cg00OQS3DQ3Dg00P1S3EQ3AQ!sL&Q3CQ!sB$Q3Eg00PQS3F!sB:Q5S3G!sB;YS3H!v+%RDS3I!s1&gS3J!xl$7O2S3Kg00SJS3L!#U8$3S3Mg00ShS3NQ!sN&fO2S3OO4g00TOS3PO7O6S3Qg00ToS3RQ3DO1Q!tT9Q!tO'UQS3S!st$!#ZP%2S3TQ3Ng00V4S3U!sL%VWS3V!w8$MQ!sU&5!sX$!#Yp'3WO1O2O3!sE&3WO2S3XO3S3YO4Q!tj$8Q!tb+!vp8!s=<QQ!uCG!tg'BO2S3ZQ3NQ!u4$Q!u/38Q1BO1S3[!t}-19O2S3\O3S3]!t}Kg00W:S3^!t`9!tw@Og00W^S3_!vk-!wB&`!tM&g00XES3a!sm7f<O6O7S3b!vo~!vo$!v^%\Q!za$Q3KQ3L!#X~$3S3cO3!w&=C!vz%`O3!vl+S3d!t}D!vj:!u{9=O6!x~H6O2S3eg00XiS3fQ3M!ta'7S3g!v`~!v`-XQ!vMA5!}4+!|R&e!vW0h!ttD!tR@TQ3fQ3Z!sw&S3i!wNq>O6S3j!tRBZ!tR$c!wA+!tQ[!#4{@YP!t;$cO2S3kQ3_Q3T!t@&!u3;?O6S3l!t^/!u=@e!u=$!}Z'O8!s$3g00Z3!sg,EO2S3mg00ZUf0f2Q2@Q1IQ1^O!#[t%g00[Gf0!#^4$^O3dg00\3!y%$ff1O3O4S3ni244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x!#_k$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x1!#Fn$@i2A4__p!t[%Ai2B4__p!t[%Bi2C4__p!t[%Ci2D4__p!t[%D!#FRLQ1gg00\RS3o!#HS%3p!#P;%3!#P;'f:O2S3qf5!#P',!sM+5Q1VQ3qf8!#PH-!#L#&3O2f<O2!sT+Q1Vf:!#Tx$3r!t-,;O2S3s!t-011f?Q1>!#em&3t!sl/!sb%3sf6O2S3u!s[,>f8f9O2Q11fCQ1>!t:&!s7$!t`$=f:O2fE!#Me$9f:!#J],!s+S127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df!u6$_!u$$!t{&^!s0&ffPO2S3vQ1>!#Uq%S3wf<fCfJfBfQf;f^f_fIfPfAfHf8fOf7fVfXf\f]OGi2E7__arith!{I$Ei2F7__sat22!s7$Fi2G!s7&0!s7$Gi2H!s7%19!s7$H!s='I!sN&1!s7$I!se'J2H!s`%Ji2K2H5!s2$Ki2L3H1!s?%Li2M3H1!s@%Mi2N2r!tK%Ni2O2q!s2%Oi2P3H18!s3$Pi2Q3H17!s3$Qi2R3H16!s3$R!sk'S3H14!s3$Si2T2r!td%Ti2U2q!s2%Ui2V3H13!s3$Vi2W3H1!t:%Wi2X3H1!sM%X!tr'Y2H!uh%Yi2Z2r!u2%Zi2[2q!s2%[i2\2H!tp%\i2]2H!to%]i2^2H!tn%^!s+$Ki2_2H!tm%_i2`1r!s1$`i2a1q!s1$ai2b2H!tj%bi2c2H!ti%ci2d2H!th%d!s+$Ji2e1!wK%eO!sW%ei2f1l!~M$ff0O1Q1eQ1\O1!~5'!#kN']g00\oS3xO3Q12f1f2O2S3y!|@'2f0f1!#6O&Q1`Q3x!|]'S3zQ3y!s@'Y!s@-g00]O!#k<@g1y!tk$gi2h1x!s1$h!tj&3z!{W$g!s+$hf0Q1cQ1[Q1dQ!#n;%!#e;,b!#e%0b!#Z7'c!#dy1!s@%!#]@0l!#XJ%l!s\&!sU'q!#jU+!#]7-p!||&p!#d?3!#j$'!#d?-!#i8&!#d,/!#iN4A!#hv+v!sP,w!sB$z!s+$d!#g/+!un+}!un1}!un+~!un2}!un5!#fX$>Q21!un4!#fX'!#gL0!#f3%S3{!uy%3{!#g:4!#fV224!#fx23!sH36Q25!#_o,Q!#f;%!v5'VQ1A!#f>'!#u_/d!#eo'!#c@&G!#c@/G!v,'27!#c60G!v+6!#_o$Q28!v+3!#ed'!#c+0!#6_&|!v&&|!#c+3!#et229!#bz1J!sG3:fK!v#-!#e~%!u~%fL!un/L!un2M!un0M!un'1A!s2+!uu/M!uu6!#a7%2;!uu4N!uu5!#fQ$2Q2<!uk4O!uJ21k!#f+'!ur0!#fA3A!#f%%fQ!sM+2>!v4$?!s+$DQ2EQ2FQ2GQ2HQ2IQ2JQ2KQ2MQ2PQ2TQ2UQ2VQ2XQ2YQ2ZQ2\Q2WQ!#`IQQ2^Q2_!#]+,|!s+$!#[t$QO2S3}Q2y!#^$2nO2S3~!#\~,t!#\y1]oS40g00^[S4!#6x$9g00_<S4!x>$2c!t-'Q16!s4&2d!#]/$2O4!so&!t@-35O2S4!tT+yQ2r!#_:7!#]1036O1S44O1S45O1S46O2S47!sk-!#]:&3~!u6%S48!sy&40Q!u/&CQ!u&/2~!u&/14Q1P!u&%S49O3Q!#_f&Q!#_6438!vd,!vV'47!vx24!u^$:!sN3!sC&4O2S4;O3Q2q!#b6,39O2!tG?!v3,h!#Om$S4<!sJ4vO3S4=!tF9!vn+4!vn$>!#P]'!sT%!vp+4;!uV43!uV23!u9$?Q2s!u7,!u=-O3!#a8$O2!wG,3[Q!vy%!xS14>O2S4@!x2,!sy%!sM,!vd53!w4$!zi$!vN,!v&+!vW+!#co'!v-54@!ul,!uc'!zT,!#f--t!uV3!uX'!uR1W!ys017!ys&e!{j%!xB;}Q3!wE,2v!tW'!v''4?!sA'rQ!#e@-!yB=4<Q48!wL/3!wP%Q!#e['Q!#eV%Q3?Q!#cv%!#SimQ3OQ3_Q3X!#S\'!sS@XQ!#Yf0!#Yc~1!#Vc$NQ!#bNN!ux]\!uxI\!ux~!ux7T!ux$!#cIKQ!#ayE!#`DD!#_'D!#]WD!#je7Q3iO6!x3x!#[c$!#^Q&Q3j!#]$\l!#_dG!#^86!#\XB_!#\X>O8O8Q3mQ3npB212!#Ne$!#QT$!#ZS$!#ZK$!#ZC$!#Z;$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#Z0O!#Y3&4O2Q!#XF/f5Q!#X;,2G!s?,6!#YB+<O2f:!#Z&65O2f>!#Z&1<!#Z&$4A!sf,=O2S4Bf!#H#/1fAQ1>!$=^%!si/!s_%4B!#[D0>f:f;O2Q!#\B&!#Yt+<!#Yt&1fGQ1>!tN&O2Q12f;f<!#Z,]!#Z9~Df0!u6&_O2Q1>f^!#Kv$3vQ!#Y}9:fAf9!#Z%3!#X~$E!s+$F!s+$G!s+$H!s2-I!sD-J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!sJ-S!s+$T!s+$U!s+$V!s+$W!s+$X!sz-Y!s+$Z!s+$[!s+$\!s+$]!s+$!#Ws%!s+$_!s+$`!s+$a!s+$b!s+$c!s+$!#WQ%!s+$!#WL'!{d$2f0O1i2i1bn10212i12`01021112f111!#\v%i!t,%Q1K!$FY&g00_]S4C!s6$mf2Q1F!#J&5!#=T%!#=R+!#zi$!#=W+!#:/B!#9Z,!~r;Q1nf!#[H$Ei2j6!#^[$!s6$ji2k!s6%!sF%k!s<%S4DO3O2O6Q1WQ4CQ1GQ1mf3Q1FQ!s@,Of2Q1Q!u^$a=S4Ef2O1O6Q1RQ4Ef3O1O6i2l2H!#Y@$li2m2H!#YA$!$Eh$g!s+$ho").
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
  intros p e Hp He. unfold gadj_c1, gadj_c2, gadj_cond. rewrite <- gadj_pp_eq by lia.
  pose proof (gadj_pp_eq p ltac:(lia)) as E. assert (Rpp : (0 <= gadj_pp p < 2^62 + 1)%Z) by (rewrite E; destruct (p =? 0)%Z; lia).
  rewrite lxor_sign_lt, lxor_sign_lt_m4 by lia.
  destruct (Z.ltb_spec0 e (gadj_pp p)), (Z.ltb_spec0 e (-4)), (Z.leb_spec0 (-4) e); try lia; reflexivity.
Qed.
Lemma gadj_t4 : forall t p e, (2 <= t < 2^31)%Z -> (0 <= p < 2^62)%Z -> (-2^62 <= e < 2^62)%Z ->
  bv_swrap 32 (Z.land (t + Z.land (gadj_c1 p e) (gadj_c2 e)) 18446744073709551615 + -2)
  = (if gadj_cond p e then t - 1 else t - 2)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#$&ep%1p%2p%3p'2g0000S10Q!s%$g000NS11g000iS12g002?S13g002]S14g003BS15O1O1S16f2O2g004LS17f2g001bS18Q16Q!sY$3gS19Q!s%,!s]&:!s,%;O1S1<O2S1=O2O2Q11Q!t?$;VS1>f!s8$7f2Q!sv'Q14Q!sZ%?O1S1@O2S1AO2S1B!sb-1EQ1AO1S1C!sg%B!tn%hS1D!uT%bYS1Eg00c6S1Ff4f3O2S1GO1S1H!sG%5fS1I!s1%dVS1Jg00SJS1K!tM$!s%/!uC$!s$%S1LO1S1Mg0089S1Ng007[S1OQ1Nf6f0O2!u5$9!s%~!s%x;!uX,!s$~!s$6S1P!w~$F<S1Q!w3,S1RO!z/%6@S1S!zp$Ff5f4!s:$e=S1Tf!y@%5O1O2S1UQ!s8%6O2S1Vn010!s#$2!{Y%WO3i201zpB0120Q!y8'5FS1XQ1Nf5Q1HO2S1Y!zA1!xY$ZO1S1[O2S1\O2S1]!tZ$I!s+$JQ1MQ1Nf0Q!t}%Q1WO3!t2/Q1TQ!t0$!s%$]!sM$S1^!t-'!s%kZO1!s$SS1_O1S1`!zo&4Q1_!s=%aO2Q!s=%!u]&f0!uM0GQ1S!s%$I!uV4!vi$7Q1Ef0O1O2Q1\O2!ui$!sw&!t%,S!s~&Tf7!x3,!s5&6O2!x,1O3f0g00:\S1b!t90!xo-!t:7g00;=S1c!ty'aQ1>O3S1dO1S1e!s<'!u11!sv:S1fQ!~J$<4S1gQ1ag00<QS1hQ1f!t:$O2!sj$!s3'O3pB1000g00<nS1i!s@'Q17Q1>!s1$S1j!#4y$!s7$!vb18!tW>k!sd&l!st&l!tA&!t?+=US1mQ!sN&!sI$!uo$2S1n!t?$!s7%!t?19!t?>o!t?&pO2!t|$p!st$!t?-><S1qQ!sN&Q1d!vx'h!t10:!t1>r!sa&>!vV->bS1sQ!sA+!s|+!u/1;!s|>t!sa&t!s|'!ta$!s<'!sq4<!ydA!sX$bQ1Nf=!sO4!yy+\!yy&uO1S1v!yy+f>!#4Y-w!tB$g!sT$hQ1w!sk$O!yW%!s3'!u%,i!s;'!yR'\O2S1x!yR2f?!t0/y!sL&z!s\&z!s|&!sz'mQ!sI&!sD$\!y5&{!y5'\!sz&@!sz/|!sz&}O!xu%}!xu0Q1qQ!sI&Q1u!xp/fA!sl/~!sI&!xX+Q1sQ!s<+u!xS/fB!s_-20!sI%20!x;/!s<'!sY+C!wa40f5g00?HS21g00?bS22g00@HS23!vl'O2Q1xeO1S24!vt+f0O2S25Q17f!t2%O2S26f=Q21Q22Q!sc&!~W&j!sc$7!sc,8!vx$f8!sH&S28g00@iS29Q16Q1@O2S2:!x>'6O2S2;!x;'@!xW,A!v{'S2<!s/'=!sN'!s\$>g00AQS2?g00AmS2@!t,%f1O3pB0000i212HapB0121S2AQ2>Q2?!si'!t-+pB1!sF$BQ!to&[O2S2CQ!td,[!vB$!tS'D!s/'E!sw&!tG&[!tG,!tA'F!tA1\!tA3G!tA'<O2S2H!tA-<!v#,=!v#,I!s/'J!tI1<!tI5K!tI1=!tI3Lf1!x<16!x<$2;eS2MO1S2NQ2If4Q!s3%OQ2Df7!s3&PQ2<!z3$!s%,g00BQS2Qg00C1S2Rg00C]S2Sg00DIS2T!sI%FZS2U!s1%GCS2VQ!s%1g00GbS2WO1O1S2XO1S2YO1S2ZO1S2[O1S2\O2S2]Q!sv$Q!sq$Q2YO2S2^!s4'WO2S2_O3O3g00HAS2`Q!tL'Hm!s-%IV!u&$aO2Q2_O3S2a!sI+E2S2b!s1&[!sL$Q!}9+c!t1'VQ2\!s9%dO3!tZ'!tc+b!s+$!sS+ZO2S2eO3!s6'XO2O3!s$%g00J?S2f!w>%QQ2RQ2S!sm4]!t2,!s:+^O3!u1$O3Q!uV'Q!u<'Q2d!v>1[O2!s7'e!sa$!s$%Q!tG%g00JkS2gQ2RO1O3O3S2hg00KKS2i!s:$g00KkS2j!sg$j!v:%LgQ10O1f2g00LIS2kQ10f4O2O4f1!sK%Q!s:%3O2f5!s2&5O2O4O4S2lg00MES2m!sk$g00McS2ng00NGS2o!s;'O2S2pg00OQS2qQ2qg00P1S2rQ2nQ!sL&Q2pQ!sB$Q2rg00PQS2s!sB:Q5S2t!sB;YS2u!uO%RDS2v!s1&gS2wQ10!#3r%xQ1K!#E@$3S2yg00ShS2zQ!sI&>O2S2{O4g00TOS2|O7O6S2}g00ToS2~Q2qO1Q!tO9Q!tJ'V4S3!|Y&UQS31!t#$!#J/%2S32!t:'!#8c'3!x4$zQ!s\'VWS34!wB$yQ!se&:O2O3!s3'9!su+!sd$5O3S36O4Q!t}$8Q!tu+!v~;W:S37!u99!uP>Q2{g00W^S38!tW'5O2S39!tH&S3:!sfA39g00XiS3;!ux'aO2S3<!u0'7S3=!u3B!s=<s!uEU3<Q2zQ2{!tM'6Q!xNG!wk%!s+'5!u@'R!wf$!s3&`O2S3>!xB-Q!x=%3<Q!x|,!#VZ&!xG%9O3!x/+S3?!u}C!x,XxQ38Q32!t6&!u\B2Q3;Q!|Q$Q!|A&;O1!ts,7S3@Q!{vJeZS3A!xo%Q3>O3S3B!v8$A!t7'3!us-!s$%g00Z3!s{,rO2S3Cg00ZUf0f2Q21Q1Sg009\S3DO2Q1I!s6%[Gf0f2O2Q3DO3dg00\3!w5$>f!u1$S3Ei224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#P_$7i284__x4!s4$8i294__x5!s4$9Q1!#<Q/Q1ug00\RS3F!#>D%3G!#H1+2!#D%-!#H-%f5O2f3O2S3H!#De+!#C'&!~b$IQ17f1!#C-&3JQ1dQ!t,'!#P0-f5!#J,-!t,%af6!t,%!t&'S3K!t,'6f4!#D2$4Q!#^1$S3L!#S9'f4!{R&MQ1Tf5!u/,!so'!s+8125!s+$6!s+$7!s+$8!s+$9f0f=fDf<fPfCfBf:fIfMO9S3Ni2:7__arith!w_$:i2;7__sat14!s7$;i2<!s7&2!s7$<i2=!s7&0!s7$=i2>6!s7$9!s6$>!s<'?!sM&1!s7$?!sd'@!s=&3!s7$@!t4'A2H!sv%Ai2B2H5!s2$Bi2C2r!s>%Ci2D2q!s2%Di2E2H8!s2$Ei2F2H7!s2$Fi2G2H6!s2$G!sh'H2H!uB%Hi2I1r!s1$Ii2J1q!s1$Ji2K2H!t\%Ki2L2H!u_%Li2M2H!u3%M!th'N1H!s1$N!#X,;6Q1EQ3DO!#X-@UO3eQ!#WT4>!s[;!#W49!sV5S3O!z=+Q1hQ3O!#KL'X!s3,!#PL-!s;&Q!#Vm@!t87P!#9_%QO2Q17Q3Q!t+&!t&'mQ!sI&Q!#VX@!t&7R!t&&SO2Q12Q3S!#P\3!sI&!#VN>!t#7T!s\&!#Po/!s<+!#VD<!sr7U!s\%3U!#Q&-!s<'1!#V?6!xO<!#V:,!sJ,!#Uw0>O2S3V!xL'\!t:$V!#QW'X!s3,!xL0!s;%Q!#Ug7!sx$W!sG$S3XO!x4%X!sl&!x4-!sI%Q!#UW7!sj$Y!sj&ZO!wt%Z!wt5!sI%!#UR5!sg$[!sD&!w\1[!sZ3!tC$B!sZ&\!sD%3\!wD0!s<&1!#UH,!vo,0Q24Q26Q27Q28Q2:Q2=Q2AQ2BQ2CQ2EQ2FQ2GQ2HQ2JQ2KQ2LQ2NQ2IQ2OQ2DQ!#O=6Q2hQ!#I~%Q2lQ!#I%%!#BDR}!#AYO2Q2{!#A;%!#EtKQ!#D1D!#ATE!#@%HQ!#?n12x!#?n3Q3CQ3EpB212!#6l$!#6~$!#=|$!#=t$6!#>>$!#>6$!#>-8!#=u1>O2Q!#=_,3JQ3KQ!#<E'!#<;'6!#<6\Q3N!tv$:!s+$;!s+$<!s+$=!s+$>!s2-?!sD-@!sV-A!s+$B!s+$C!s+$D!s+$!v+%F!s+$G!sJ-!#9g$I!s+$J!s+$K!s+$L!s+$M!sz-!#:3@g00\o!#:5AVO3ei2O1bn0112O0102010!#;J$O!#o5&^O2g00f=Q1^O1O6Q1OQ1YQ!#q]%a=Q1Y!s=&g00g^!#vV$g00i>f3O1!s1$j!s<$!}61!}&8!||$!#T%%!|u,kQ10!#B|$]!}#C!#IF9!#MhD!#Ht3?O1O3S3^!#NS'_O7S3`!{w+3`!{<C!wa$1Q!#ak'AO2S3!wB$1Q!#E>'!s;$b!#\y/5f0f;f8O!sy%:i2P!#BM$!t'%Pi2Q!s6%!wm%Qi2R!s6%!#Aa$R!s<'S!s<%!sl%S!sb%!wI[!w?\!#L@AYP!wD$^O2Q38Q!#R`'Q!w3%c!w3,c!w3J12Q1Cf0O2Q!w0'!s8%1O2Q!w,6:f7!w,'!v?%!v[%!vg/!v]/O4O6i2T2He!tC$Ti2U2Hp!s2$Ui2V2Ht!s2$Vi2W1!sI%Wi2X1!sH%Xi2Y1!sG%Yo").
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
  intros X HX. change 9223372036854775808%Z with (2^63)%Z. rewrite (land_W64 X).
  rewrite zb_lxor_sign by (apply Z.mod_pos_bound; lia).
  destruct (Z.ltb_spec0 (2^63) ((X mod 2^64 + 2^63) mod 2^64)) as [H|H]; cbn [Z.b2z Z.sub].
  - change (Z.land (0 - 1) 18446744073709551615) with 18446744073709551615%Z.
    rewrite Z.land_comm, land_W64. mlia.
  - change (Z.land (0 - 0) 18446744073709551615) with 0%Z. rewrite Z.land_0_l. mlia.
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#''Tp%1p%2p%3p%4p%5p%6p'2g0000S10g000NS11g000iS12g00;VS13f0O2S14g004LS15f0g001bS16g002?S17g002]S18g003BS19O1O1S1:Q17Q18!s%1!sB&;O1S1<!s2%=O1S1>O2S1?O2O2S1@g004hS1AQ!tb$89S1Bg00<QS1Cg005FS1Dg00<4S1Ef1Q!tN$3gS1F!t0$FQ!s/&!s2q!u/&GO1S1HO1!s$SS1IO1S1J!s4'KO2S1LQ1?O2S1MQ1:O2Q1EQ1DQ!s4/7!tU'!s%}!uN&N!s,%OO1!s$QS1PO1S1QO1S1RO1S1SO1S1TO1S1UQ16Q!xt&OO1!xJ%V!s,%W!xI%l?S1XQ12f0!sL$!vA$YO2g005fS1ZQ10Q1Df2!y_'!wV%!u$&[!s,%\O2S1]Q13O3O2i201zpB0120g00:\S1^f1Q1\g00JkS1_g00C1S1`O1g00KKS1aQ!s3&LgS1bQ10!s3$MES1c!s3'PQS1dg00NGS1e!s;'O2S1fg00OQS1gQ1gg00P1S1hg00Q5S1iQ!sQ&Q1fQ!sG$Q!sB%YS1j!uq%RgS1k!uW$!u8$lg00ShS1mQ!s<&3O2S1nO4g00TOS1oO7O6g00Z3!t%,hO2S1pg00ZUf0f2g00?HS1qg006@S1rg009\S1sO2Q1ZQ!s6$[Gf0f2O2Q1sO3dg00\3!t;%f1O3O4S1ti214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q!wk&\!wG$g00\RS1upB1000f0i247__arith!sU$4O!sW&f1Q1B!{H$\Q1C!wi$O!te$D!s2&S1vO2!sw$<nS1wf2!sP$_!wt$Q!w|&Q!ww&Q!wr&Q!w=9Q!w8$Q1ng00XiS1xQ1lO4Q1oO7Q1pQ1!u@%1!uU%!uL'5Q13!tW&yf0!u3,1Q12!sA$]O2!sL$]!u1+Cf!sX%!zs&4!s3,A!s+$!uf&f1O2!#6O$z!s=$@Q!{h$Q1WQ1YO2S1{!vA&2!vq$S1|O2i252HvpB1125i261v!{I$6!t]-z!t]&zQ!#6C$g00@i!}3$>O2S1}!uH':O2S1~!s\'>!s\&3!s\$!w|%S20!s/'!t++:O2S22g00AQS23g00Am!t&%f1O3pB0000i272Ha!tf$7S24Q22Q23!sf'!t'+!u9$7S25f1Q!zg$?bS26g00@HS27!t:'O2Q1~eS28O1S29Q20!vG$0!xn3g00KkS2:!|^%LIS2;!vV$O2f!y2+O4!y4Hg00V4S2<Q10Q!s+$g00VWS2=!tE$!}G%!u{$>g00UQS2?!s9$9O2S2@O3S2AQ!sR%!s?&!#4T%2S2B!se'KO2S2CO3O3!sQ'!t'/7Q1<O1S2DO2S2EQ2@!{b$RD!sO$>g00SJQ1=O1O3S2F!sk$1m!sn'<!st-l!sa$Q2BO3Q!t<$!{OAi284__x1!w~$8i294__x2!s4$9!w;'!~?%B!{#':f0O2Q1L!#:@%EQ2D!s8%!z6$!s:$!{P'0O2f1O2!ur$O3!xj$8!s+$9f0f5f6O!tT%4i2:6__sat!tj%:i2;!s6%!}/%;!s<%!tX62!tX42!tX92!tX0g00lX!sr33!sY$f!sJ%S2GO2S2H!t#,3O2S2I!t&&S2J!se$!}o%BQ1CQ1Df0!#=d$2K!#=d-!s4+V!tc%YO!#74$0f3!~>%2LO!w7%!#3/'DQ2H!sq$!t22f0!t#-!s3+!s~-!sq/}Q21Q24Q25Q!|Q,!#6>1!|>%!ze$MQ!#;7+McS2N!#:_9W:S2O!|V9!#6{CW^S2PQ2@!zR&S2Q!s[A2@Q!#7S-O7g00ToS2RQ1g!tw$m4S2S!t[U2@Q1mQ1n!|&'!sj^!}s+!~L&T!sze2>!tfo!#Cg'2UO2S2V!t&o;O1S2WO2S2X!s}o[O1S2YO2S2Z!s}oGO1S2[O2S2\!s}oNO1S2]O2S2^!xjfE!#7V'!xSR;!xS%_O2S2`!|?+!s$48!#8W:!#8O$!sw$1Q14Q15f!#Ep$O2g00mXS2a!#C@+3O3Q!s6/!{f&!s;1:!s612U!s62W!s62Y!s62[!s62]!s62D!#Dz,2_O3O2!s$3!#?Y,8f0f6f8!#9g&!#9G$!#9S/2aQ1|!t/,2!uL72!uL22!uL22!uL22!uL22!uL22!uL22!uL/2!uL:Q2aQ2L!s[,3!tx73!tx23!tx23!tx23!tx23!tx23!tx23!tx/3!tx8!#;d1!#<W+5!#<W$4!#<{$2!#U{6!s%e=O1!s$QS2bO1S2cO1S2d!s7%eO2S2f!#=c/!s4-UQ17Q2dO1S2gO2S2hO!#=v14!#=v%iO2f0Q2i!#=u&3!|t'!#GB$!#@1&7!#J5%2jO2Q15Q2j!#@W'!sR&!#=@$kQ15!#MG'S2l!w-<9O2S2mQ2GO2Q!uB%n!uB0!s4&!u/0|O2i2<2Rs!|D$<!#K8&=1spB012=!u-66O2S2o!#Qf$2p!u2&p!#A_'q!sY-3O2Q1yO2Q1^!tx08!tc&3!#BZ%r!u$&!to$g00;=S2s!vt%Q1:!vu&tO1S2u!s<'!st$2mQ!sb+S2v!t/+Q1CQ2v!#Jy'D!s3,O3!#3'$Q1w!s;'Q1~!u%-D!tw0:O2S2w!t3/x!#J6%y!uo&y!t#&!s}%g00=US2zQ!sN&Q15!u7&2S2{!t5$!s7%!t51;O2S2|!t5/}!t5&~O2Q12Q2~!sj$!t5-><S30Q!sN&Q2t!v6'!y%1<O2S31!t#-3!w&%!vq$!sr,bS33Q!sA'!sr,!ts1=O2S34!sr/5!sW%35!vt,CQ!s<'!sg5>O2S36Q!x\1!sN$^!sK,?O2S37!sK-!xw+2e!xw%38O1S39!ts'!s_'@O2S3:!s_$S3;!s>&2e!ta$;!sq$!xy%!s3+!xy/!s;&!#Rz%!uT%<!y+1!t6'AO2S3=!t6&>!sR&?!sb%3?!t&&!t$&2zQ!sI&!yB$!u7$2S3@!xw&2e!t$0BO2S3A!t$&B!t$&C!xo%3C!xo0Q30Q!sI&Q38!xj-!sr'CO2S3D!sr&E!tQ&!xb+Q33Q!s<'!se,!tY-DO2S3F!se&G!sO&G!xU0!s<&!s_2EO2S3H!xR/0f5Q1qQ26Q!#UF$!wP&3<eO1S3I!#?e-!sA%S3Jf=Q2!xT$K!#5b+8!vc$f8!|~&S3L!#Lb4p-0p-!#V;'!s%&g00BQS3MQ1`g00C]S3Ng00DIS3O!sD%FZS3P!s1%GCS3QQ!s%4g00GbS3RO1O1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO2S3YQ!ss$Q3WO2S3ZO3S3[Q3NQ!t<'HmS3\!s1%IVS3]!ts$\O2!s]'RO2S3^O3!s6'UO2S3_O3!sj+!s?'QQ3XO1S3`O2S3aQ3[!sJ&!sD%VO2S3bg00HAS3c!s`'\!s+$!tB$2g!tB,SO2S3dO3!sM6!#h`~!#h`&8Q1SO1!s$_S3e!s1&2S3f!v@-R!s9%gO3S3h!uU'^!wS+E2S3i!s1&[S3!#[`%F<S3k!#?fQ!s%ST!uGA!s$CS3l!uP%m!uc-QQ3`O1S3nO1S3oO2S3p!xB,i!s+$mQ3aO3Q3_O3!s$'g00J?S3qO!#CP,!#V6$O3!#V8+:!yJ$!s+%;Q10f4O2f2!#_\+f1!sD05O2f3!sD,O4S3r!#`#'!#Vk8Q!#Vf8g00XES3s!sB7f7O6S3t!#MSA!#`0$;O2S3uQ1x!#M^%!#6]$v!#MQ'Q!#Ve%!tl<!s=91d!#ObT3v!#W6/O6S3w!tM+!uBA!#a1,2>!uQ'!#UJ%2S3xO3S3y!#aR&n!#aH$!#aq$!s`-3v!s`'[O2O3Q3uO3S3z!t]'8!v%D!#[W8!wj:8O6S3{!uNBBQ1x!#XX+!wT~!wT52>!wT0S3|O6!wTI3u!vx-AQ2B!#eU'O8S3}!veZ!tA@1nQ2P!#g$2!xe%~Q1nO3S40!#VQG40!w8$F!w84g00n2S41!vgV!td%@!z^'B!#ih0UO2!}1'gO2!#4&$Q2P!sE'YO2!wH'42!u{D!|N07O8!s$'!#X=@!#i^$i2>4__x!s:%>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__p!#jL$Ai2B4__p!#eH$B!#?R7Q11f5Q15f!#@v+8Q!#uu&S43!#F324O2S4!#Gz%!#F0&f6O2f5O2S4!#G~,1f8!s}%!#LB%2t!s}+!#Q4%7Q1BQ44f5!#FX+S46Q2q!#P>'f5Q1Ef6!#Og-S47!ta'!#hl$!#Y;,!s+;!#lB'!s+$>!s+$?!s+$@!s+$A!s+$Bf0!#C?%=!#F@$13!uO$7f6fLf=f>f5f<f4fCfEO<!#m+&C7!#m+$!#lu$Ci2D!#m,$9!s6$D!s<'E2H!sH%Ei2F2H5!s2$Fi2G2r!s>%Gi2H2q!xo%Hi2I2H8!s2$Ii2J2H7!s2$Ji2K2H6!s2$K!sh'L2H!#[r$Li2M1r!s1$Mi2N2q!t#%Ni2O2H3!s2$Oi2P2H!yv%Pi2Q2H!t?%Q!ti'R1H!s1$R!yG$<!s+$5f5f0f4f7O!zK%Rf0O1!#Y]+4!#Zz64Q!#Zz04!#Zz14!#Zz14!#Zz14!#Zz14!#Zz14!#Zz-4!#Zz8!sS+5!tp75!tp25!tp25!tp25!tp25!tp25!tp25!tp/5!tp6!#Xb;7O2!{[%!#\j%2eO2S4!#Jc$!sI$DQ!s4'!#Zo46!{y&f0!s7,!us+!#Z{%!s6%!~Y%!#Xx29!#[$%49!#Og$49!#[$&!#Zd72|!#ZZ,4:!tr0:!tr6|!}c$!#ZT'!#ZO;8O!#cc+2S4;!t[&;!#\]2!sK,Q1!xU+!$$|'!#Z`&2w!s}$!sD'KO2S4<!#U$/!#ZC2|Q!sG+S4=!wb+Q1CQ4=!#5#&1D!s3,!#TH-!s;&!#ZC831!t%/>!sP$S4!#T;%4?!su&!#T;+!sI&Q!#Z%734!ss/@!ss&AO2Q12Q4A!#T-3!sI&!#Yr536!sp/B!u7&!#T+/!s<'!#Yc437!sc/C!sM%4C!#T&-!s<'!s]0:Q!wM21!#YO&3=!sA-!#Y/-3A!s?$S4!|?'!#X}$4D!#:[&1D!s3,!w[0!s;%Q!#Xr43D!sy&!#V\$S4F!wS&F!sm&!wS-!#W#&!#X]33F!sk&!#Vb$S4H!wK&H!wK5!#WC&!#XS03H!sh&I!v/&!wC1I!s[3!#38,FO2S4J!se&K!sO%4K!wE0!s<&!s_2GO2S4L!wL/0Q3IQ3JQ3KQ!#WTKQ3MQ1`!#UC,!#Nv$!#EF$k!}{+M!#O]&TO2S4N!#OM+d!sX&4MQ3g!#BC%!ss,b!sD-_!sB%!#Ur'!#R}2!#U]2!#Q$%4OQ3b!#V%14OQ!tR%d!#Pc&Q!#P^&!#PZ+S4P!#P]'!#OsZ!#GCF3u!#G#&3tO7S4Q!#JjY!#NRP!#N4'2T!#N4,!#Mkd!#J+FB!ug+{O7S4R!t9C!#Ka,!#I^9!#HPB2T!#HP9!#HNF!#HF$!#H>$!#H6$!#H-$!#G~@!#Dr%3O2S4S!#GF$TQ!#Gx-4!#7f%!#G]/Q4Sf8O2S4UQ46!#G0+4Q1Ef5!#G00V!sq'!#:y&!#G5B!#G/M5f!#:e$S4WQ15f6!#5-%Xf7f6fN!#G5-O!#z>$!#E\$C!s+$D!s2-E!s+$F!s+$G!s+$!#E:$I!s+$J!s+$K!sJ-L!s+$M!s+$N!s+$O!s+$P!s+$Q!sz-!#E|07f0f6f9!#E|86Q!#Cu06!#Cu16!#Cu16!#Cu16!#Cu16!#Cu16!#Cu-6!#Cu6!sQ+7!tY27!tY27!tY27!tY27!tY27!tY27!tY/7!tY4!#CL6mQ1Ef8!#EG0Y!#=%%!#CS$!s4&!#EG48!#EG28!uU%!#EB%:!{p/!#9o&\f;!#E=&Z!#<Z%Z!#E=?34!#E=-[!th0[!th6!#E=J!sm$!{J$\!tV&\!#E8,2!#ub'!#D~131!#D=&KO2S4]O!#Dy=34Q!sG+S4!#s<+Q1CQ4^!sY$O!#@D$!s3'!#@D/!s;%!#Dy96!t%/_!u@&`!u@&`!su&!#@L,!sI%!#Dy97!ss/a!ss&bO!#@T$b!#@T4!sI%!#Dy6:!sp/c!u7&!#@\0c!sc3!tU+=!sc/d!sM%4d!#@Z/!s<&!s]0AQ!wM21!#Dy'D!sA-!#Dy/F!s?$S4eQ!#Dy/e!sQ$!w[&!s3'!w[0!s;%!#Dy6H!sy&f!u7&g!wS&g!sm&!wS-!sI%!#Dy54J!sk&h!sk&i!wK&i!wK5!sI%!#Dy24L!sh&j!v/&!wC1j!s[3!#D@,HO2S4k!se&l!sO%4l!wE0!s<&!s_2IO2S4m!wL/!#Dy\g00]oS4ng00^[S4o!sB$;g00_<S4pQ!#E3'17Q2cO1S4qO2Q19!#EI,FQ!$\t%2O4!#D|%dQ!#sZ7!{N%rQ3^O3S4s!#s|6!vK$gO3S4t!sE'a!#Ek,Y!#Do1Q3NQ4N!t<,!s{+!se,Y!t51fQ3Z!#Eu+b!#Ex&r!#Es,!#Ew-3!#oS5!#EtD!#E'~!#E'7>!#E'X!#D:O!#huy3~Q2>O3S4u!#hgHu!#hg9!#F&=3|!#g&R!#EZV!#EF5]!#EF0!#E<%!#;a,2o!{{&v!#4k%v!#;Z'XQ47Q2t!#eHo4WQ!#E'%P!#e:8!s+$!#E,~!#E,@9f0f8f;!#E,88!#CB18!#CB18!#CB18!#CB18!#CB18!#CB-8!#CB4!sO+9!tG29!tG29!tG29!tG29!tG29!tG/9!tG2!#a/81Ef:!#Da0w!#<i%!#Bw$!s4&!#Da4:!#Da2:!uC%!#Da$2U!zk$!#C23=!#Da&x!zU&x!#Da@7!#Da-y!th0y!th6!#DaJ<O2Q2UO2S4!$bm%4z!#bs32U!sA%2U!#Di46Q1E!s?$KO2S4{O!#Di>7Q!sG+S4|Q!#Di/|!#Ce%!uG$!s3'!#@4/!s;%!#Di9:!t%/!$<h%4~!uH&~!su&!#@<,!$<c&!#Di7=!ss-5!#<A%51O2Q12Q51!#@D3!sI&!#Di6A!sp/!$=N3Q33Q5!$=I;3D!sc/!#s}$Q53!#@J-!s<'!s]0FQ!wM21!#Di'H!sA-!#Di-4J!s?$S54Q!#Di-54!sQ$!w[%!s3+!w[/!s;&!#Di54L!sy&5!u7&6!wS%5!#T#$!wS/!sI&!#Di6k!sk&7!sk&8!wK&8!wK5!sI%!#Di3m!sh&9!v/&!wC19!s[3!#D0,JO2S5!yn%S5!$?C%5;!wE0!$?Y&!s_1KO2S5<!wL/!#DiW!#`:O!#AD~!#AD7V!#AD~!#AD%!#^XZV!#^X~!#^X5!#?|5{!#?|7XQ!#]y'2U!#]tn!#?[+R!#]`~!#]`Y;f0f:f=!#?Y8:!#>$1:!#>$1:!#>$1:!#>$1:!#>$-:!#>$2!sM+;!t52;!t52;!t52;!t52;!t5/;!t50!#[#81Ef<!#?5/5=!#=K-!s4'!#?54<!#?52<!u1%!#?5%W!y|$!#=^3?!#?5%5!$xn%5>!#?5@=!#?5,5?!th0?!th6!#?5J>O2Q2WO2S5@!tV&@!#?54W!sA%2W!#?54:Q1E!s?$KO2S5AO!#?5>=Q!sG+S5!$rt+Q1CQ5!#x&$O!#:X$!s3'!#:X/!#xb&!#?57A!t%/!#x9$S5D!uH&D!su&!#:`,!#x\%!#?58D!ss/E!ss&FO!#:h$F!#:h4E!#>P2!w{+F!sp/G!u7&!#:p0G!sc3!tU+H!sc/H!sM%5H!#:n/!s<&!s]/4JQ!wM21!#?5&4L!sA-!#?5/k!s?$S5IQ!#?5/!#xB$!w[&!s3'!w[0!#xd&!#?54m!sy&J!u7&K!wS&!#xW$!wS0!sI%!#?555:!sk&L!sk&M!wK&M!wK5!sI%!#?525<!sh&N!v/&!wC1N!s[3!#>T,LO2S5O!se&P!sO%5P!wE0!s<&!s_2MO2S5Q!wL/!#zsad!#z++!#[g7!$P>%8Q!$NP,5R!#Zr/!#\=-UO2!#z,45RQ!$RP$!#[A'g!#[?-NQ3^!s+$_!#{`,!tQ28Q1QO1S5S!tO%T!#]i$5U!sU:RO1S5VO2S5WQ!$MK$!#}M1!$PV$5X!#}M&nO2S5Y!t`04nQ!#`+&Q!#`#2b!$0d$!#_|18!s%p!%?JU!s$&!#aN+a!#aN,^!vy=R!s]%!w^$!#_~%!#`~'!#b664qO2!wH$!sB04r!xU&!s:%!w81!yU$2S5Z!$R>0oO1S5[!u&$!$WT9!s_%!s\&5[O2S5\!x?+5Z!xM$!#a{0!#rp1!#b,~!#b,jX!#b,~!#b,~!#b,$XO3S5]!#b,G5]!#b,T!viAX!$J[_!#IYh5A!#bWE!#AA$^!#:J%^!#bW0!st%2WQ!$I+s!#J,+T!#bb~!#bb[=f0f<f?!#J/8<!#Hh1<!#Hh1<!#Hh1<!#Hh-<!#Hh0!sK+=!s{2=!s{2=!s{2=!s{/=!s{-!#`%81Ef>!#Ic0_!#Gy/_!#Gy5!t%$>!#Ic2>!tw%!#Ic%Y!z-$!#H43A!#Ic&!#{c%5`!#Ic@D!#Ic-a!th0a!th6!#IcJ@O2Q2YO2S5b!tV&b!#Ic4!sx$5!uA$!#Ic2AQ1E!s?$KO2S5cO!#Ic>DQ!sG+S5dQ!#Ic/!#|/$O!#E-$!s3'!#E-/!#|Q&!#Ic7F!t%/e!#Hn%f!uH&!$~|$!#E6/!sI%!#Ic9H!ss/g!ss&hO!#E>$h!#E>4g!#H~2!w{'4J!sp/i!u7&!#EF0i!sc3!#I+'L!sc/j!sM%5j!#ED/!s<&!s]0kQ!wM21!#Ic'm!sA-!#Ic-5:!s?$S5kQ!#Ic/k!sQ$!w[&!s3'!w[0!s;%!#Ic55<!sy&!#}1$S5m!wS&m!sm&!wS-!#}T%!#Ic5O!sk&n!sk&o!wK&o!wK5!sI%!#Ic3Q!sh&p!v/&!wC1p!s[3!#I&,NO2S5q!se&r!sO%5r!wE0!s<&!s_2OO2S5s!wL/!#ar~!#ar~!#ar=Z!#ar~!#araZ!#ar~!#arG!xj$!#ar@Y!#arxV!#ar~!#arY?f0f>fA!#>i8>!#=\1>!#=\1>!#=\->!#=\-!sI+?!si2?!si2?!si/?!si+!#_981Ef@!#>E0t!#<[/t!#<[5!t#$@!#>E2@!te%!#>E%[!y4$!#<n3C!#>E&u!#5v%u!#>E@H!#>E-v!th0v!th6!#>EJBO2Q2[O2S5w!tV&w!#>E4[!sA%2[!#>E4FQ1E!s?$KO2S5xO!#>E>HQ!sG+S5yQ!#>E/!%7-&!uG$!s3'!#9h/!#{}&!#>E64J!t%/z!#=P%{!uH&{!su&!#9p,!sI%!#>E84L!ss/!#zX$S5}O!#9x$}!#9x4|!#=`2!#>E'k!sp/!#zh$!#:$2~!sc3!tU+m!sc-6!#zE%60!#9~-!s<'!s]/5:Q!wM21!#>E&5<!sA-!#>E/O!s?$S6!%fd&!#>E$61!sQ$!w[%!s3+!w[/!s;&!#>E6Q!sy&!u7'3!wS%6!$qP&!wS,!sI&!#>E6q!sk&!#zH$S65!wK%65!wK4!sI&!#>E3s!sh&!#zX$!wC2!s<'!#>E7PO2S67!se&8!sO%68!wE0!s<&!s_2QO2S69!wL/!#a&l!#_$;F!s%~1!#^js!s%/!t1/P!#^jC!s$JS6:!sKE!s$@2S6;!$@Y2!w@-6;!#dR-5T!#dRE!#f-+p!$BP+!#cK1!$C]87Q18Q5!%6b$!#`W8!$ba-!#`W0!v#$2S6<Q!#_n$!t+7!sJ%!#eP-6<!th+!#b<,O!#`5~!#`5u\!#`5~!#`5~!#`5$\O3S6=!#`5G6=!#`5r\!#`5~!#`5Jx!#`5F[O2S6!#|$%6>!#`57[!#`5~X!#`5~!#`5[Af0f@fC!#HJ8@!#GO1@!#GO-@!#GO+!sG+A!sW2A!sW/A!sW&!#]T81EfB!#G~/6!$$@/6!$$@6!s}$B!#G~2B!tS%!#G~%!#4k$!#FO3E!#G~%6!$$R%6@!#G~?4L!#G~,6A!th0A!th6!#G~JDO2Q2]O2S6B!tV&B!#G~4!&#z%2]!#G~34JQ1E!s?$KO2S6CO!#G~=4LQ!sG+S6!#?o+Q1CQ6!$$~&!uG$!s3'!#CI/!s;%!#G~9k!t%/!$%5%6!$yJ%6F!su&!#CQ,!$%5&!#G~7m!ss/!$$z$S6!$yR%6!$yR46!$%E3!w{'5:!sp/I!u7&!#Ca0I!sc3!#GG'<!sc/J!sM%6J!#C_/!s<&!s]0OQ!wM21!#G~'Q!sA-!#G~/q!s?$S6KQ!#G~/!$%-&!w[$!s3'!w[0!${%%!#G~5s!sy&!$%=%6M!wS&M!sm&!wS-!$%=&!#G~367!sk&!$%&$S6O!wK&O!wK5!$%M3C!sh$9!sh&!$%,&!wC1P!s[3!#GE,RO2S6!vP%S6R!sO%6R!wE0!s<&!s_2SO2S6S!wL/!#_E~!#_E~!#_E=^!#_E~!#_Ea^!#_E~!#_EG!xj$!#_E@]!#_ExZ!#_E~!#_EYCf0fBfE!#=y8B!#=8-B!#=8&!sE+C!sE/C!sE$!#\d81EfD!#=U0T!#;k/T!#;k5!s{$D!#=U2D!tA&!#=U$D!xD$!#;~3G!#=U&!$Vu%6U!#=U@!%p>-6V!th0V!th6!#=U7S6W!tX6FO2S6XQ2DO2S6!#u_%6Y!#=[4!$>X%2D!#=[4kQ1E!s?$KO2S6ZO!#=[>mQ!sG+S6[Q!#=[/!$xe$O!#8~$!s3'!#8~/!$y=&!#=[65:!t%/\!#<f%!#?b%6]!su&!#9-,!sI%!#=[85<!ss/!$wx$S6_O!#96$_!#964^!#<v2!#=['O!sp/!$x0$!#9>2`!sc3!tU+Q!sc/!#{N%6a!#9</!#{r&!s]/qQ!wM21!#=['s!sA-!#=[-67!s?$S6bQ!#=[/b!sQ$!w[&!s3'!w[0!s;%!#=[569!sy&c!u7&d!wS&d!sm&!wS-!sI%!#=[6!uy%S6!$wh$S6f!wK&f!wK5!$x3&!#=[1S!sh&!$wx$!wC3g!s[3!#<z,TO2S6h!se&i!sO%6i!wE0!s<&!s_2UO2S6j!wL/!$@_{5WQ3Y!$91+XQ3Z!#Yb/!$>/:5VO!$>&7!#]<'I!#[o0!$<l'b!$<l;5W!$<Z7NQ3Z!$vZ?p!#ZN0fQ5Y!#Zb+a!$<v,b!#ZJ+!#ZL+!$-t'!#ZJ~!#ZJjE!#ZJ~!#ZJ~!#ZJ$EO3S6k!#ZJHk!#ZJrE!#ZJ~!#ZJI!~0$!#ZJCDO2S6l!#5D%l!#ZJ7D!#ZJ~\!#ZJ~!#ZJ[Ef0fDfG!#CO/!#Aj'_!#Aj+_Q!#@816XQ2_O2S6!$03%6m!#@-4_!sA%2_!#@-:_!#@-%n!#@-B!sG'S6oQ!#@-/o!#@--o!#@-6o!#@-A!t%,p!#?9%q!uH&q!#@-4p!#@-A!ss,r!ss&s!#;a%s!#;a4r!#@->!sp,t!#@-7t!#@->!sc,u!#@-%u!#;g/u!#@-8n!#@-<n!#@-:nO2S6!&5V&!#@-%v!sQ$!w[&!s3'!w[0!s;%!#@-9!sy$w!u7&!$zE%6x!sm&!wS-!sI%!#@-9!sk$y!sk&z!wK&z!wK5!sI%!#@-6!sh${!v/&!wC1{!s[3!tE%h!s[&|!sE%6|!w;0!s<&!sU,j!w8/!#VO~!#VO~!#VO=`!#VO~!#VOa`!#VO~!#VOHn!#VOC_!#VOx\!#VO~!#VOY!#9~5n2001000010211000!s'$!sF~!sF51!sF~!sFZi2S2Hs!v`$SQ1DQ2JQ1?O2g00nVQ2HQ2IQ1?!&_z6!&o7B!&%6VF!|T16!&oK<!{_%?!{7$!%yv'!&oT&!s+$!&S&/O4O6Q1!&e+,3O2!&eG$KO2f0O6!yY-5f5f3f4O!%wC$=i2T1q!s1$T!s+$<i2U2Ev!s2$UQ1XQ!&o\&Q1v!|n&eg00o7f1O1g010Uf1!#6~7!sY$!&c]2M!%blY2Q!&-s:3O6!&-C-Q!#4BGA!tn'1Q14f1O2Q2k!#3&3A!%\>$5!yG$f5f4O3!wF<2O6!v{%!s+$6o").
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
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#$t@p%1p%2p%3p%4p'2g0000S10g000NS11g004LS12g001ES13g001bS14g002?S15g002]S16g003BS17O1O1S18Q!s@$3gS19Q!s%,!sD&:!s,%;O1S1<O2S1=O1S1>f0O2Q12f0Q1=O2O2g004hS1?Q!t\$5FS1@f1Q14Q!t,$Q16!s%4!t-&AO1!s/%BO1S1CO1S1DO2S1EO2S1F!su&fS1G!s1%dVS1Hg00SJS1IQ!s[%Jg00e=S1Kg007=S1Lf0g007[S1MQ1HQ1Jg0126S1N!s4%f0O2S1OQ1<O2O2!tl$9!s%~!s%x;!vT%!s$~!s$:S1PO2S1QO2Q1Q!xg%12VS1Rf2O1O3i201zpB0120Q!x{$Q1KQ1@g0089S1SQ1F!x|:!s%\C!u&E!s$3S1TO1S1U!xk&6Q!s6%VO1S1WO2Q!s@%0Q!z2$f0f2O3!uI%g00:\S1XQ1SQ!{F%!uBq!s%8V!uGE!s$CS1Y!uM+W!}b$;=S1Z!uW%Q1Wg00;VS1[O3S1\O1S1]!sA'!u^$2Q!sf+S1^Q1Sg00<4S1_!sa%<QS1`Q1^!t&$O2Q1@!s3,O3pB1000g00<nS1a!s@'Q12Q1[!s1$S1bQ11g000iS1c!s<$@!tG&3!tG/d!sT&e!sd&e!t1&!t/+=US1fQ!sN&!sI$WQ1[O2S1gQ11!s7'!t&'4!t&/h!t&&iO2Q1cQ1i!s_$!t&-><S1jQ!sN&Q1\!v>'`!st&5!st/k!sL&[!ut->bS1lQ!sA+!sg+!t]'6!sg/m!sL&m!sg'!t7$!s<'!s\-7Q!xH1!sC$Xf8!s=&!xP+Y!t[$S1nO1!{<&9!sh$_!sA$`f9!sW$O2Q1@!s2+!tJ,a!s:&!w{'YO2S1o!vr$!wv&f:!s<&p!sL&p!sk&!si'f!sH&!sC$!t\$2!wZ'YQ1@f;!sf&qO!wG%q!wG0Q1j!sH&Q1n!wA+f<!s9&!w-+Q1l!s;+!sN+@f=!s9$f=!vl-!s:&!sG&>!s3'f5g00?HS1rg00?bS1sg00@HS1t!uo'O2Q1oeO1!ut+!#9D$u!#;R%!sH$f=Q1rQ1sQ!s]&!{}&beO1S1v!s`,8O2S1wQ12f8!sK&S1xg00@iS1yQ18Q!#<_$z!w>'!sV${!w;'!sB$|!sB'=!vJ'S1}!s/'~!sQ'8O2S20g00AQS21g00AmS22!t0%f1O3pB0000i212HapB0121S23Q20Q2!xQ+!t-+pB1!sF$4f1!u\18!u\%{eS25O1S26Q1}!v~$!s%,g00BQS27g00C1S28g00C]S29g00DIS2:!sI%FZS2;!s1%GCS2<Q!s%1g00GbS2=O1O1S2>O1S2?O1S2@O1S2AO1S2BO2S2CQ!sv$Q!sq$Q2?O2S2D!s4'=O2S2EO3S2FO3S2Gg00HAS2HQ!tR'HmS2I!s1%IVS2J!u6$WO2Q!s\%K!sO+E2S2L!s1&[!u6&<S2M!#@n$2S2N!tB'<Q2BO1S2OO2S2PO3S2Q!tq'!tz+L!s+$!sY+@O2S2RO3S2S!s9'>O2S2TO3O3S2UO3O3g00J?S2VO2S2!to$7Q28Q29!sy4CO3S2X!s=4DO3S2Y!uN&ZO3S2[Q!v#'Q!u_'Q2P!vm1AO2S2\!s:'R!sm$!s$%Q2V!#D>%JkS2]Q28O1!tv&KKS2^!s7$g00KkS2_!sd$_!vU%LIS2`Q10f4O2S2af2g00LgS2bQ10O1O4f1!sQ%Q!sL%5O2S2cf3Q!sG+O4g00MES2d!s7$g00McS2eg00NGS2f!s;'O2S2gg00OQS2hQ2hg00P1S2iQ2eQ!sL&Q2gQ!sB$Q2ig00PQS2j!sB:Q5S2k!sB;YS2l!uS%RgS2mQ1!#3$$S2ng00ShS2oQ!s<&[O2S2p!u8$TOS2qO7O6g00ToS2rQ2hO1Q!t49Q!t/'UQS2s!sq$6!z9+tQ2og00V4S2u!sL%VWS2v!vb$nQ!sU&9!sX+!sZ$wO3!s@-!so&xO3O4Q!td$8Q!t_+!vM;W:S2y!t{9!u:>Q2pg00W^S2z!tO'7O2S2{!tH&S2|!sfB{g00XiS2}!vs'WO2S2~!u0'7S30!u3B!s=<j!uEV~Q2oQ2p!tM'6S31Q!x;GQ!ws$Q2x!u='UO2S32O3!sv$!sB%v!t0'!vG%AO2S3!}2${!wpMQ!wkVg00YPS34!{;&DS35!tX$!tw%8O2S36Q1I!#Kf$3S37O2S38Q2}Q2t!x6'39!uuBtQ2}Q37!sV+:O7Q!{lJeZS3!#4O${Q!vQ+!tH,<O8!s$%g00Z3!sp,iO2S3=g00ZUf0f2Q1rg006@S3>g009\S3?O2Q1GQ!s6$[Gf0f2O2Q3?O3dg00\3!ut$[f1O3O4S3@i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!#KF$7i284__x4!s4$8i294__x5!s4$9Q!#<Y0Q1ng00\RS3A!#A'&GQ1!uS$!#C~%f5O2f3!#Cn-!#?~&1O2S3BQ12f1!#@K'\Q!so'S3C!#J<'f5!#ER%!sz%Wf6!sz62Q1>f4O2Q12f4Q1=O2S3D!vo%10Q1Kf4!sk$f5!s\'!s+8125!s+$6!s+$7!s+$8!s+$9f0f7f>f6fEf=f<f4fCfDO9i2:7__arith!w-$:i2;7__sat10!s7$;i2<6!s7$9!s6$<!s<'=2H!sH%=i2>2H5!s2$>i2?2r!s>%?i2@2q!s2%@i2A2H8!s2$Ai2B2H7!s2$Bi2C2H6!s2$C!sh'D2H4!s2$Di2E1r!s1$Ei2F1q!s1$Fi2G2H3!s2$Gi2H2H2!s2$Hi2I2H1!s2$I!th'J1H!s1$J!#W|$Q1FO2S3Eg00f=S3FQ1FO1O6!w+&3Ef1O3!#TA$f!#R;+!sa'KQ1L!#N/%EO2S3GQ!#Y1&Q1Nf0!#Xy'PO2S3HO2Q3H!s7%Rf3O1!#R}&!#UH&`f2!xU$!t59!t'&O!st&IO2Q3I!st6g0133f2Q1[O2g00mXS3JQ12!s8&S3K!zl&2O2S3LO2Q!sE%3!#J{%!sB$3O2S3M!ub94!ub$!u_-`!zG&!u_+NO2Q3N!ti'4O1O3f0!{+&!t2$X!{f&S3O!#N',U!#N'$3P!#N''6!|/'UQ1`f6!sZ&QO2!#O`%U!#N--S3RQ1a!sL+S!#IX&!s4$T!#N4/7!s<&!}9$2Q3U!sq&!so'VQ1f!sK+W!so$U!#N:/UQ1@f8!sG&X!vU%3X!#N:/S3YQ1j!sK+ZQ3P!#N@+9!~]&!#N@'S3[Q1l!s>&S3\!sT-@f:!~F%:!sS,]Q1`!s=&S3^!sM&;!s6&_!s6$Xf<!zS&`!w&-E!w&&aO1S3b!w,&=!w,'E!#OH%E!x&%@!s2+!tH,cQ1a!s=&S3d!w&'!s4$e!w&0>!s<&f!w&&f!sq&!so'gQ1f!sK+h!so$E!z`&i!w,'EQ1@f?!sJ&j!w,&j!w,2kQ1j!sK+lQ3a!w,,@!zi&!w,-mQ1l!s>&S3n!sT-@fA!s<$fA!sS,oQ1`!s=&S3p!sM&B!s6&qQ10f5!#O20!vW%3eeO1S3r!u=$!#R@&!sA$S3s!#RC2!|G%3T!sY$t!sY$!#R9&!sA$S3uQ!#R4%DO2S3vQ!#R%+D!t;$!t|'w!s/'x!#Q9%!#Qa%D!#Qa+!#Q[%3y!#Q[0E!#Q[13zQ1zQ1~Q23Q24Q26Q1}f4Q25O1S3{Q3wp-!#;{10!#MV3!#N{'OO1O2S3|!s?'XQ!#NF$!#MD,I!s+$!#P;$Y!#P;%!sB&!s^,P!#O\3S!s`1!{c$}!tH-=!tH%~!#My&!#M},!t}'H!#NI,!s/%D!tG'~!t+&3}!t^$O3S40!sh+Q!#N`,Q!#N[%Q!#NV,!#N'%3O2S41f2Q2c!#NG-af5!#N=-Q!#N8%!#EGmQ2pQ!#J/+6!#K['1O2S42!#C_%!shA42Q2}Q!#F#$!#Et%CO1O3S4!#GQ'7!#J6~!#J6143!#J6244!#J6It!#Ix243Q2wO3Q42!#Im~!wL+33!w7H33!w7$2!#N7+45!w#~!w#332!w#2!v|[32Q2{O3Q33!v|-S46!uBD!#LLD!tl+!wsZ39g00XES47!sE7f7O6!#MJI!#Ny%!#]F'!uz$!#Sy&!#MD&O8O8Q3=Q3@pB212!#Ej$!#E|$!#KQ$!#KI$6!#Kk$!#Kc$!#K[$i2K4__p!#LI$K!#6l5!#K:'4O2S48!#B;%!#9u%a!#K:+49!#=z%3!#=z'f5O2f6!#K20!sh+!#:+%P!sh-:!sh&5!#Bk'f4!sh32f5!#AV/>f6O2f:O!#Ks&!vF&f6!#Kq?!#K}I!s+$K!#E$$LQ1=O2f9f:f@fLfAf8f?f7fFfGfKO!#K_$:i2L!#L-%!wH%L!s+$;!s+$!#L&'M!sI&!#JK$M!sO-=!s+$>!s+$?!s+$!x=%A!s+$B!s+$C!sJ-D!s+$E!s+$F!s+$G!s+$!#K<$I!sz-J!v<1Q1`!#G>&4;O3g00lXS4<!sH0!#KF97!#?z$4=Q!#J617!#J6+S4>!#yQ,P!#Gi%!s]$?O2S4@!t+5f0Q1P!sq6!#zA-!y+$KQ4@!#Is$4A!u8&B!#pg%!#xb0!tb4CQ1XQ!sS+!#v>-K!tv&4=O!#Jw$!t#&D!#S<'Q1`Q4D!#Sq'@!s3,!zX,a!s;'Q1b!#Ev-!t10!#IC$!v%$E!t;1F!#^L$4G!#FD$4G!t/&!t,'fQ!sI&Q!#v'5!t,-9!t,&H!t,1I!t,&JO2Q1cQ4J!#qu2Q!sI&!#v93!t&-:!t&&K!t&1L!s_&!#rD-Q!s<+!#vG1!su-;!su&M!su1N!s_%4N!su,`Q!s<'!so8!#KF%4O!so/!sV,X!#Je&4PQ!#KQ'>!#KQ/>!#5%'f!#KJ,4QQ1a!#JY&4RQ!#K?-!#JD$2Q3j!sa&!sZ'SQ1f!#JD&4TQ!#K&1!#J/%4U!wN&U!#K&04VQ1j!sK+W!#JT+3p!#J{-4XQ1l!#JN&4Y!sM-qfB!sL,ZQ1`!#Jd&4[!vZ%fC!s6&\!sV$rQ3sQ1vQ1xg013XS4]fFO1Q3J!#8G+FO!#[P'RfFO1fFO3O!#7#%fF!#74%!sF-Q13fFO1O3O2O2S4^Q1RfG!#3Y$3vQ3xQ3yQ!#In6Q!#Ig&!#9|6!#Im4!#qR-Z!#I]1K!#H22!sT,\Q2RO3S4_!#Ht79!#Iz3XQ2F!t+;PQ!#r@$!sk+!#HyB!#HX$!#Ht53!#I=%6O2O4O4S4`!#HyAg00m4S4a!#Doq2x!#ea&4bQ!#@J98O6S4cO7!t5Yx!#B</S4d!#C{F34!sb%O!#F1+!#J1[!#ICKx!#IC6!#LU$:O2O!#IP$!#EM,e!t_C!#oD[!#nVP!#j~$!#k+%!#lf$PO2S4f!#KQ%fO3Q!#nl942!#na%S4g!#KuK4d!#L?v!#nS%!zN'!zK;9O6S4h!x{-!#mY+!#G;^N4__x!s@%N!#GA$i2O4__p!#ld$O!#4T;!#67$3Lf6!#5y$3K!#9f%1Q13!$<0$O2O2Q!#GU'4!#GU+7O2f5!#9u-i!sr%!#e&%!$,V$4jQ!#lM,!#;M'f7!#;B0!#l]&8O2!#I0$k!#Gj-6!#Gj17O2f<!#7m+K!#cb%f7O3S4l!#Gc=!#GoNN!#Gu$!s+$O!#G{$O!#hT%!v$$7fOO3f<fCf;fOf7fBf8fAf9fHfJfNO!#Fq$:i2P!#Gf%!x8%P!s+$!#Gl$;!s2-!#Gx$Pi2Q2z!#mS$Qi2R2H!s2%R!#GB,!#H>yHQ1JQ4AO2Q3FQ4A!#lX$LQ4?!wl$g014:!s3$X!#GB%!#@$+7!#@$/7!#@$&4=!$7X0!s?%!#?z/!#E&$2Q4E!#?z/Q1f!#EL%!#?t/!#DQ$cQ4H!#D:2!#Ds%!#ch/!#D&$!#Ck0!s;'!sN+4Mf;!#C<,!#Ch%!s@$OQ!#?U'!#>DEQ10!#<<&!#<8+`!|V$O2!#]\Z!$$,CQ2}Q!#\b,S4m!#3]'4m!#3SB!uV$s!}h$!#w@&!wJ-!|-%f0f8f7O!sd%:i2S!#u4$!#t>$Si2T!s6%!#t~$Ti2U!s6%!#t@$U!s<'V!s<%!#th$V!sb%!z;-!z_HO2O6Q3Qf0O!sm%Ji2W2Hn!uA$Wf0O1Q48Q3OQ3RQ3SQ3VQ3WQ3YQ3ZQ3[Q3\Q3]Q!#l}$!#ls$3`Q3cQ3dQ3gQ3hQ3kQ3lQ3mQ3nQ3oQ!#iH$3q!xq-tQ3u!#D=IQ!#D12H!#CR,!s/%YQ!#d`/!#CR1!#eH-!#g72EQ3~!#CGL!#e8$!$4^-!s2'!zRC!#_GD!#]Mb!#CF$t!#]M`!#<T95O6Q!$'lK!tY$!#];5!#<zQ!#\{1!#;O,!#\%$!#[u'!#\_'Uf2!#;4$!#41'3MQ11f6Q!$$\-[f4!#[b?!#:e6!#[J$Q1>fLO2!#[F%!#[B&!$#?$:!s+$!#[75!s+$!#[+~!#[+41[Q4;O3Q!#Zp$1[Q!#Z-'4!#YD$!sL%!#Yq,[O!#YqH?!#v6$4n!#TY%o!#Yq,!#YW%o!#YW74=!#?X%!s]$p!#YO0p!#YO-p!#YO6p!#YO=4E!t%/q!#X6%r!#;P%r!#Y=4q!#Y==!#;R%!ss&s!ss&t!#;o%t!#Y'4s!#Y':4K!sp/u!#Xq7u!#Xq:4M!sc/v!#X_%v!#X_/v!#X_44O!s],!sD+4PQ4QQ4RQ4SQ4TQ4VQ4WQ4XQ4YQ4ZQ!#Um$!#Uc3Q!#U^%!#Tl{PQ2GO3Q!$FO7QQ2[!#T}APQ!#To3!#7a5!#SLCQ!#SGP4b!#n`G!#Kz&!#S%<4dQ4c!#QzF!#Pc~!#PcU2wQ2p!#PM,!#P4Nb!#:1Zh!#VPF!$?4'!#Oqq!#Oi-!#OaI!#OW&f2!#^f&3Kf6!#:R$iQ!#N~3f7!}k-!#Ne-cQ1[!#PU%f<Q12f7!$kP%Q!#NQ}Q1>fOO!#NQ'Q13fOO1!#NVD!s+$!#NKA!s+$Q!s+$!#N?~!#N?/n!#N?%n!#N?-[O2g015ZQ4?!s=$!#G-0X2Hp!xY$Xf0O1n2001000010211000!s'$i2Y1o!sW$YQ1Nf2Q1<!sz$6<!s2$!#L&4!#DV$!#4=+!#CQE!#ZY$<!#^2'!{#;Q1|f!$@8$:O3O6!#=o&@f2!#KH%f0O6i2Z2E!#sy$ZQ1Mf1!#Q=%0a=f1O1O6i2[2He!un$[i2\1!s1%\o").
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
Lemma rw_cells_CB_length : forall m A n (bs : list byte) rest, rw_cells bsegs m A (CB n bs :: rest) -> length bs = n.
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

Lemma bytes_at_slice : forall m a (bs : list byte) i n, bytes_at bsegs m a bs -> (i + n <= length bs)%nat ->
  bytes_at bsegs m (a + Z.of_nat i) (firstn n (skipn i bs)).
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

Section Pre4A.
Hypothesis RIP : rip_stmt.
Lemma fwritex_callR : forall ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (q S L Fp : Z)
    (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk bs : list byte),
  rw_cells bsegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk)) (B + Z.of_nat (length content)) j2 lbfw) ->
  rw_cells bsegs m B [CB (length content) content; CB (length junk) junk] ->
  Z.land (bv_unsigned fl0) 32 = 0%Z -> (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z ->
  (0 < B)%Z -> (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z ->
  (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z ->
  bytes_at bsegs m S bs ->
  Z.of_nat (length bs) = L ->
  (length bs <= length junk)%nat ->
  stk bsegs m (q - 2304) q ->
  mem_inv bsegs m ->
  (2304 <= q < 2^63)%Z -> (0 <= S)%Z -> (S + L < 2^64)%Z -> (0 <= Fp)%Z ->
  (Fp + 148 <= q - 2304 \/ q <= Fp)%Z ->
  (B + Z.of_nat (length content) + Z.of_nat (length junk) <= q - 2304 \/ q <= B)%Z ->
  (S + L <= q - 2304 \/ q <= S)%Z ->
  (S + L <= B + Z.of_nat (length content) \/ B + Z.of_nat (length content) + L <= S)%Z ->
  (S + L <= Fp \/ Fp + 148 <= S)%Z ->
  (kHighShadowEnd + 8 <= q - 2304)%Z -> chkr m S L -> chkr m B (Z.of_nat (length content) + Z.of_nat (length junk)) -> ictx m ->
  evt bsegs (fwritex_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp fl0 j1 j2 lbfw B content junk S bs m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) (Z_to_bv 64 Fp) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xbdf08) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros. apply (fwritex_call RIP); try assumption. unfold wfile.
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; assumption.
Qed.
End Pre4A.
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
Lemma dot_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m 82472 [Z_to_bv 8 46].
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
    (F : bvmap 5 word) (fc : fcsr0) (m : word -> option byte) (q Fp C W L FL : Z)
    (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk : list byte) (canary : word),
  rw_cells bsegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk)) (B + Z.of_nat (length content)) j2 lbfw) ->
  rw_cells bsegs m B [CB (length content) content; CB (length junk) junk] ->
  Z.land (bv_unsigned fl0) 32 = 0%Z -> (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z ->
  (0 < B)%Z -> (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z ->
  (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z ->
  ro_cells bsegs m 825088 [C8 (Z_to_bv 64 6442328)] -> ro_cells bsegs m 6442328 [C8 canary] ->
  stk bsegs m (q - 2608) q ->
  mem_inv bsegs m ->
  (0 <= C < 256)%Z -> (-2^31 <= W < 2^31)%Z -> (0 <= L < 2^31)%Z -> (0 <= FL < 2^32)%Z ->
  (W - L < 256)%Z ->
  (pad_n W L FL <= Z.of_nat (length junk))%Z ->
  (6442328 + 8 <= q - 2608)%Z -> (q < 2^64)%Z ->
  (q <= Fp < 2^64)%Z -> (q <= B)%Z ->
  (q < 2^63)%Z -> rip_stmt -> fpA_ctx m (q - 2608) q -> chkr m B (Z.of_nat (length content) + Z.of_nat (length junk)) ->
  evt bsegs (pad_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp fl0 j1 j2 lbfw B content junk canary C (pad_n W L FL) m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 C) (Z_to_bv 64 W) (Z_to_bv 64 L) (Z_to_bv 64 FL) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0xbf42c) fc None m (seg_rom bsegs)).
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
