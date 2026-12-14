(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_pre4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 4 of its 404 lines of code are new or changed and 7 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFP/P/F_fmt_fp_pre4.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModel Arr Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.P Require Import F_memset F_memcpy F_fwritex F_pad F_divtf3_main FmtFp_split FmtFp_splitR FmtFp_splitH F_fmt_fp_lib F_fmt_fp_calls F_fmt_fp_pre F_fmt_fp_pre2 F_fmt_fp_pre3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_pre4 () := KReplay.lz_vm "##KxI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!t]?2!sD=8positive!sKI3!sKG1!uY>tC!v878eq_ind_r!s`<6modulo!vv82eq!w849Datatypes4bool!w=>3ltb!sC<4lxo!tc=4land!t#=ad!sC=9ltb_spec!u/=7reflect00K!uRA!w6=6ltb_lt!sF<7div_mod!w[83not!ym@!tF=3mul!sC=div!sC<=mod_pos_bou!vz>!sM$neg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!yx;1!wo<:comparison!y~>7!sL%!~B=>pow!uq$nonneg!{Q84True!t3>:pow!sf&!yK=list02I4!sj&9micr!v1$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!zd@!t_L2!vP<3nat!sEC1!vBN2!taK5!sOK7!tLN1!y0B!{O=!sF%!x|76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|37!sJF4K!uHL1!|7>5PExpr!t@8!sI2!|\?N!zyF3Op2!yz?!v\$!sF=6option!t78!tx2!sIF3!sIE5!wKF5!ulI3!sqF3!sqI5!u/E6!{#<8B!t<&!sH6!~t-CZ!sT$Checker_sound!sXA=!sX0!sR6!}d&4f!|O5!#:_$5False!#@aC2!#@a@geK!tv@!#5F/!#96C2!sGC3C:9OSSVerify6!s|$s4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzFP3Lib7ZBridge<zb_lxor_sign!t2sSFModel8land_W64".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Lemma lxor_sign_lt : forall x y, (-2^63 <= x < 2^63)%Z -> (-2^63 <= y < 2^63)%Z ->
  (Z.lxor (Z.land x 18446744073709551615) 9223372036854775808 <? Z.lxor (Z.land y 18446744073709551615) 9223372036854775808) = (x <? y)%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_fmt_fp_pre4 ()) [] "#$W8p%1p%2p%3p%4p'2g0000S10Q10g000NS11g000iS12g001Eg001bS13g002?S14g002]S15g003BS16O1O1S17Q!s@$3gS18Q!s%0!sG&9O1!s/%:O1S1;O2S1<O1S1=f1O2g004LS1>f1Q1<O2O2S1?Q1?g004hS1@!ti%5FS1Af3Q13Q!t=$Q15!s%4!t;&BO1S1C!t@'DO1S1EO2S1FO2S1G!su&fS1Hg006@S1Ig006`S1Jg007=S1Kf0!t/:!s%~!s%aD!ud%!s$~!s$4S1LO1S1MO2S1NQ1Kg007[S1Of3!v[$8!s%~!s%u:!ufE!s$sS1P!s,%QO2S1RQ1MO2O2Q1Jf4f3O2S1SO3i201zpB0120Q!{o$Q1Af2Q!{0%T!s6$HQ1IQ1JQ1KQ1Af4!sB&U!su$Q1NO2Q1SO3!sj2g0089S1VQ1G!}%$!s\$!su/f0!sw$!sD%S1W!sm9Q1VQ1T!sh9!sE'U!sE,f0!sm0g008Vf3f2!~`$99S1XQ1>!s7%Q1J!s/%S1Y!s[$!s{$!sF$5f4O2!t54Af7!tQ&!u#$Z!u~&[!sF,6!sF,!s0$O2f1O3f1Q1>f6f5O2S1\!u7$0Q11!v#,1f0O2S1]g009\S1^O3Q1>f2f1O2S1_pB1000Q1>!sN%!s],!sG&`Q1^O3!sL%S1aQ1_!sI'Y!s@-g00:<!sh%f0n20010!s#$12!s-%0i211m!vT$1i221n!s1$2!t|'apB1121!s+$2f!w_+Af8!v1/b!v1&cQ1[g00:\S1dQ!s<&g00;=S1e!tk$0Q1Fg00;VS1fO3S1gO1S1h!sA'!t#$9!t#/iQ1Vg00<4S1j!sa%<QS1kQ1i!w-&!t_$!s3%S1lO2!um-<nS1m!sC'Q1>Q1f!sN&n!wL$2!s7$!uF':!tE/o!sO&p!s_&p!t<&!t&+=US1qQ!sN&!sI$FQ1fO2S1r!t&$!s7%!t&';!t&/s!t&&tO2!tR$t!s_$!t&-><S1uQ!sN&Q1g!v<'k!st&<!st/v!st&wQ1f!ur->bS1xQ!sD&!sj-!t`'=!sj/y!sj&zQ1y!sj'!t=$!s?%!s_0>!s_/{!sF,dQ!s4+!x=1?!sW/|!s;$j!v;$kQ1|!vu&!t,$!s3'!tP,m!s;'Q!wx8@!t$/}!u:&~!wU&~!st&!sr'qQ!sI&Q!wh8A!sr-20!sr%21!wh%21!wh0Q1uQ!sI&!wc6B!so/!#4h&!w`+Q1xQ!s<+!w[4C!sb/3!s3%23!wX/!s<&S24!s_0D!s_/5!sI&6!w^%fE!sC&!w]&fF!wJ/fF!vF&Q1A!s2+!wH-!s:&!wG2fG!t2&7!w4%2!#5v$!w4-!sH&!w32fH!s^&8!vx&8!vx3!sH&!vw/fI!vd6!s;+!vc,fJ!s9$fJ!vO-!s:&S29!sJ&K!s6&:!v;&M!v;2N!v;0N!v;-!s2%S2;!v>1N!v>8O!sS&<!v>&<!v>4O!v>8P!s^&=!v>&=!v>4P!v>5Q!s[&>!vA2Q!vA5R!sQ&?fR!vD/!s=%!sJ&S!s3'f5g00?HS2@g00?bS2Ag00@HS2B!#6H&!uo$eS2CO1S2D!ux+!#:L$>f!|3%O2S2Ef=Q!sL%F!sL,!xs$>!#9?%O2S2GfE!sL&H!sL,@!sL%@!sL+IfM!sL&J!sL,H!sL%H!sL+Kg00@iS2LQ17Q1;O2S2M!#8R&7O2S2N!wt';O!#8k'<!w0'S2O!s/'P!sN'!s\$Qg00AQS2Rg00AmS2S!t,%f1O3pB!#<<$32HapB0123S2TQ2QQ2R!si'!t-+pB1!sF$UQ!to&EO2S2VQ!td,E!vz$!tS'W!s/'X!sw&!tG&E!tG,!tA'Y!tA1F!tA3Zf1Q2@Q2AQ!x6&7!x6$2NeS2[O1S2\Q2Wf4Q!s3%]Q2Op-0!s%+!y:$!s%<g00BQS2^g00C1S2_g00C]S2`g00DIS2a!sI%E2S2b!s1&[S2c!s1%F<S2d!#M}$2S2eg00FZS2f!sC%GCS2gQ!s%:g00GbS2hO1O1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO2S2qO3S2rQ!tc$Q!t6$Q2oO2S2s!s:1mO2S2t!s:'b!s+$e!sC'kO2S2uO3!sY1jO2S2v!s4'hO2S2wO3!s$'Q2`Q2w!s+$!sz8gQ2pO1S2xO2S2yO3S2z!sP'q!sY4sO3Q2u!t#/g00HAS2{Q!w5'HmS2|!s1%IVS2}Q1!#Q8'L!vQ%~O2S30Q2wO3S31!t2'|Q10Q3!uK+iO2S32O3S3!ud2!wO+xO1S34O1S35O1S36O2S37!u14s!s^'lO2S38!v6,g00J?S39O2!s$'g00JkS3:Q2_O1!sG$KKS3;!s5$g00KkS3<!ts$!s+,g00LIS3=Q10f8O2f4g00LgS3>Q10O1O4f2!sT'!sI$:O2f6Q!sD+O4f1!st/!sL&9O2f5!sL,f3!s>&7O2O4O4S3?g00MES3@!sH$g00McS3Ag00NGS3B!s;'O2S3Cg00OQS3DQ3Dg00P1S3EQ3AQ!sL&Q3CQ!sB$Q3Eg00PQS3F!sB:Q5S3G!sB;YS3H!v+%RDS3I!s1&gS3J!xl$7O2S3Kg00SJS3L!#U8$3S3Mg00ShS3NQ!sN&fO2S3OO4g00TOS3PO7O6S3Qg00ToS3RQ3DO1Q!tT9Q!tO'UQS3S!st$!#ZP%2S3TQ3Ng00V4S3U!sL%VWS3V!w8$MQ!sU&5!sX$!#Yp'3WO1O2O3!sE&3WO2S3XO3S3YO4Q!tj$8Q!tb+!vp8!s=<QQ!uCG!tg'BO2S3ZQ3NQ!u4$Q!u/38Q1BO1S3[!t}-19O2S3\O3S3]!t}Kg00W:S3^!t`9!tw@Og00W^S3_!vk-!wB&`!tM&g00XES3a!sm7f<O6O7S3b!vo~!vo$!v^%\Q!za$Q3KQ3L!#X~$3S3cO3!w&=C!vz%`O3!vl+S3d!t}D!vj:!u{9=O6!x~H6O2S3eg00XiS3fQ3M!ta'7S3g!v`~!v`-XQ!vMA5!}4+!|R&e!vW0h!ttD!tR@TQ3fQ3Z!sw&S3i!wNq>O6S3j!tRBZ!tR$c!wA+!tQ[!#4{@YP!t;$cO2S3kQ3_Q3T!t@&!u3;?O6S3l!t^/!u=@e!u=$!}Z'O8!s$3g00Z3!sg,EO2S3mg00ZUf0f2Q2@Q1IQ1^O!#[t%g00[Gf0!#^4$^O3dg00\3!y%$ff1O3O4S3ni244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x!#_k$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@5__x1!#Fn$@i2A4__p!t[%Ai2B4__p!t[%Bi2C4__p!t[%Ci2D4__p!t[%D!#FRLQ1gg00\RS3o!#HS%3p!#P;%3!#P;'f:O2S3qf5!#P',!sM+5Q1VQ3qf8!#PH-!#L#&3O2f<O2!sT+Q1Vf:!#Tx$3r!t-,;O2S3s!t-011f?Q1>!#em&3t!sl/!sb%3sf6O2S3u!s[,>f8f9O2Q11fCQ1>!t:&!s7$!t`$=f:O2fE!#Me$9f:!#J],!s+S127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$Df!u6$_!u$$!t{&^!s0&ffPO2S3vQ1>!#Uq%S3wf<fCfJfBfQf;f^f_fIfPfAfHf8fOf7fVfXf\f]OGi2E7__arith!{I$Ei2F7__sat22!s7$Fi2G!s7&0!s7$Gi2H!s7%19!s7$H!s='I!sN&1!s7$I!se'J2H!s`%Ji2K2H5!s2$Ki2L3H1!s?%Li2M3H1!s@%Mi2N2r!tK%Ni2O2q!s2%Oi2P3H18!s3$Pi2Q3H17!s3$Qi2R3H16!s3$R!sk'S3H14!s3$Si2T2r!td%Ti2U2q!s2%Ui2V3H13!s3$Vi2W3H1!t:%Wi2X3H1!sM%X!tr'Y2H!uh%Yi2Z2r!u2%Zi2[2q!s2%[i2\2H!tp%\i2]2H!to%]i2^2H!tn%^!s+$Ki2_2H!tm%_i2`1r!s1$`i2a1q!s1$ai2b2H!tj%bi2c2H!ti%ci2d2H!th%d!s+$Ji2e1!wK%eO!sW%ei2f1l!~M$ff0O1Q1eQ1\O1!~5'!#kN']g00\oS3xO3Q12f1f2O2S3y!|@'2f0f1!#6O&Q1`Q3x!|]'S3zQ3y!s@'Y!s@-g00]O!#k<@g1y!tk$gi2h1x!s1$h!tj&3z!{W$g!s+$hf0Q1cQ1[Q1dQ!#n;%!#e;,b!#e%0b!#Z7'c!#dy1!s@%!#]@0l!#XJ%l!s\&!sU'q!#jU+!#]7-p!||&p!#d?3!#j$'!#d?-!#i8&!#d,/!#iN4A!#hv+v!sP,w!sB$z!s+$d!#g/+!un+}!un1}!un+~!un2}!un5!#fX$>Q21!un4!#fX'!#gL0!#f3%S3{!uy%3{!#g:4!#fV224!#fx23!sH36Q25!#_o,Q!#f;%!v5'VQ1A!#f>'!#u_/d!#eo'!#c@&G!#c@/G!v,'27!#c60G!v+6!#_o$Q28!v+3!#ed'!#c+0!#6_&|!v&&|!#c+3!#et229!#bz1J!sG3:fK!v#-!#e~%!u~%fL!un/L!un2M!un0M!un'1A!s2+!uu/M!uu6!#a7%2;!uu4N!uu5!#fQ$2Q2<!uk4O!uJ21k!#f+'!ur0!#fA3A!#f%%fQ!sM+2>!v4$?!s+$DQ2EQ2FQ2GQ2HQ2IQ2JQ2KQ2MQ2PQ2TQ2UQ2VQ2XQ2YQ2ZQ2\Q2WQ!#`IQQ2^Q2_!#]+,|!s+$!#[t$QO2S3}Q2y!#^$2nO2S3~!#\~,t!#\y1]oS40g00^[S4!#6x$9g00_<S4!x>$2c!t-'Q16!s4&2d!#]/$2O4!so&!t@-35O2S4!tT+yQ2r!#_:7!#]1036O1S44O1S45O1S46O2S47!sk-!#]:&3~!u6%S48!sy&40Q!u/&CQ!u&/2~!u&/14Q1P!u&%S49O3Q!#_f&Q!#_6438!vd,!vV'47!vx24!u^$:!sN3!sC&4O2S4;O3Q2q!#b6,39O2!tG?!v3,h!#Om$S4<!sJ4vO3S4=!tF9!vn+4!vn$>!#P]'!sT%!vp+4;!uV43!uV23!u9$?Q2s!u7,!u=-O3!#a8$O2!wG,3[Q!vy%!xS14>O2S4@!x2,!sy%!sM,!vd53!w4$!zi$!vN,!v&+!vW+!#co'!v-54@!ul,!uc'!zT,!#f--t!uV3!uX'!uR1W!ys017!ys&e!{j%!xB;}Q3!wE,2v!tW'!v''4?!sA'rQ!#e@-!yB=4<Q48!wL/3!wP%Q!#e['Q!#eV%Q3?Q!#cv%!#SimQ3OQ3_Q3X!#S\'!sS@XQ!#Yf0!#Yc~1!#Vc$NQ!#bNN!ux]\!uxI\!ux~!ux7T!ux$!#cIKQ!#ayE!#`DD!#_'D!#]WD!#je7Q3iO6!x3x!#[c$!#^Q&Q3j!#]$\l!#_dG!#^86!#\XB_!#\X>O8O8Q3mQ3npB212!#Ne$!#QT$!#ZS$!#ZK$!#ZC$!#Z;$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$!#Z0O!#Y3&4O2Q!#XF/f5Q!#X;,2G!s?,6!#YB+<O2f:!#Z&65O2f>!#Z&1<!#Z&$4A!sf,=O2S4Bf!#H#/1fAQ1>!$=^%!si/!s_%4B!#[D0>f:f;O2Q!#\B&!#Yt+<!#Yt&1fGQ1>!tN&O2Q12f;f<!#Z,]!#Z9~Df0!u6&_O2Q1>f^!#Kv$3vQ!#Y}9:fAf9!#Z%3!#X~$E!s+$F!s+$G!s+$H!s2-I!sD-J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!sJ-S!s+$T!s+$U!s+$V!s+$W!s+$X!sz-Y!s+$Z!s+$[!s+$\!s+$]!s+$!#Ws%!s+$_!s+$`!s+$a!s+$b!s+$c!s+$!#WQ%!s+$!#WL'!{d$2f0O1i2i1bn10212i12`01021112f111!#\v%i!t,%Q1K!$FY&g00_]S4C!s6$mf2Q1F!#J6F!#=f&!#=d+!#z{$!#=i+!#:AB!#9l,!#3+:Q1nf!#[Z$Ei2j6__sat!uk%ji2k!s6%!#Zb$ki2l!s6%!sV%l!s<'m!s<%!ut%m!sb%S4DO3O2O6Q1WQ4CQ1GQ1mf3Q1FQ!s@,Of2Q1Q!v>$aAS4Ef2O1O6Q1RQ4Ef3O1O6i2n2H!#Yx$ni2o2H!#Yy$o!s+$g!s+$ho").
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
  intros t p e Ht Hp He. rewrite gadj_c12 by lia. rewrite land_W64, swrap32_eq. destruct (gadj_cond p e); cbn [Z.b2z]; mlia.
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
  intros v Hv. rewrite rot10_eq by lia. cbv zeta.
  pose proof (Z.div_mod v 10 ltac:(lia)) as Ev. pose proof (Z.mod_pos_bound v 10 ltac:(lia)) as Rs.
  set (q := (v / 10)%Z) in *. set (s := (v mod 10)%Z) in *. clearbody q s. subst v.
  replace ((10 * q + s) * 3435973837)%Z with ((2 * q + s * 3435973837) + (8 * q) * 2^32)%Z by lia.
  rewrite Z.mod_add by lia.
  assert (Hs : (s = 0 \/ s = 1 \/ s = 2 \/ s = 3 \/ s = 4 \/ s = 5 \/ s = 6 \/ s = 7 \/ s = 8 \/ s = 9)%Z) by lia.
  change (2^32)%Z with 4294967296%Z. change (2^31)%Z with 2147483648%Z.
  destruct Hs as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]; mlia.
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
  intros e He. rewrite (land_W64 e).
  assert (E1 : bv_swrap 32 (e mod 2 ^ 64) = e).
  { rewrite swrap32_eq. change (2^64)%Z with 18446744073709551616%Z. mlia. }
  rewrite E1. rewrite Z.shiftr_div_pow2 by lia. change (2^31)%Z with 2147483648%Z.
  destruct (Z.lt_ge_cases e 0) as [Hn|Hp].
  - replace (e / 2147483648)%Z with (-1)%Z by mlia. change (bv_swrap 32 (-1)) with (-1)%Z.
    change (Z.land (-1) 18446744073709551615) with 18446744073709551615%Z.
    rewrite zb_lxor_ones by mlia. rewrite swrap32_eq. mlia.
  - replace (e / 2147483648)%Z with 0%Z by mlia. change (bv_swrap 32 0) with 0%Z.
    change (Z.land 0 18446744073709551615) with 0%Z. rewrite Z.lxor_0_r. rewrite swrap32_eq. mlia.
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
Lemma rw_cells_CB_length : forall m A n (bs : list byte) rest, rw_cells psegs m A (CB n bs :: rest) -> length bs = n.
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

Lemma bytes_at_slice : forall m a (bs : list byte) i n, bytes_at psegs m a bs -> (i + n <= length bs)%nat ->
  bytes_at psegs m (a + Z.of_nat i) (firstn n (skipn i bs)).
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
  rw_cells psegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk)) (B + Z.of_nat (length content)) j2 lbfw) ->
  rw_cells psegs m B [CB (length content) content; CB (length junk) junk] ->
  Z.land (bv_unsigned fl0) 32 = 0%Z -> (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z ->
  (0 < B)%Z -> (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z ->
  (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z ->
  bytes_at psegs m S bs ->
  Z.of_nat (length bs) = L ->
  (length bs <= length junk)%nat ->
  stk psegs m (q - 64) q ->
  mem_inv psegs m ->
  (64 <= q < 2^64)%Z -> (0 <= S)%Z -> (S + L < 2^64)%Z -> (0 <= Fp)%Z ->
  (Fp + 148 <= q - 64 \/ q <= Fp)%Z ->
  (B + Z.of_nat (length content) + Z.of_nat (length junk) <= q - 64 \/ q <= B)%Z ->
  (S + L <= q - 64 \/ q <= S)%Z ->
  (S + L <= B + Z.of_nat (length content) \/ B + Z.of_nat (length content) + L <= S)%Z ->
  (S + L <= Fp \/ Fp + 148 <= S)%Z ->
  evt psegs (fwritex_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp fl0 j1 j2 lbfw B content junk S bs m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) (Z_to_bv 64 Fp) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x26674) fc None m (seg_rom psegs)).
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
Lemma dot_bytes : forall m, mem_inv psegs m -> bytes_at psegs m 66482 [Z_to_bv 8 46].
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
  rw_cells psegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk)) (B + Z.of_nat (length content)) j2 lbfw) ->
  rw_cells psegs m B [CB (length content) content; CB (length junk) junk] ->
  Z.land (bv_unsigned fl0) 32 = 0%Z -> (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z ->
  (0 < B)%Z -> (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z ->
  (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z ->
  rw_cells psegs m 186200 [C8 (Z_to_bv 64 388408)] -> rw_cells psegs m 388408 [C8 canary] ->
  stk psegs m (q - 368) q ->
  mem_inv psegs m ->
  (0 <= C < 256)%Z -> (-2^31 <= W < 2^31)%Z -> (0 <= L < 2^31)%Z -> (0 <= FL < 2^32)%Z ->
  (W - L < 256)%Z ->
  (pad_n W L FL <= Z.of_nat (length junk))%Z ->
  (388408 + 8 <= q - 368)%Z -> (q < 2^64)%Z ->
  (q <= Fp < 2^64)%Z -> (q <= B)%Z ->
  evt psegs (pad_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp fl0 j1 j2 lbfw B content junk canary C (pad_n W L FL) m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 C) (Z_to_bv 64 W) (Z_to_bv 64 L) (Z_to_bv 64 FL) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x27ec4) fc None m (seg_rom psegs)).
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
