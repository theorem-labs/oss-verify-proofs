(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_slow_kit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 104 of its 132 lines of code are new or changed and 161 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_slowA_kit2.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_iface Z_trees_iface Z_slowA_defs Z_slowA_kit Z_slowA_fillw Z_slowA_hash Z_slowA_lm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Z_slowA_kit2 () := KReplay.lz_vm "##K7I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!sKG!u<=3oppC!vV78eq_ind_r!sa<6modulo!t%=add!wY82eq!wX>3b2z!sC=ltb!sC<4lxo!t}=3su!sa=8ltb_spec!u#29Datatypes8BoolSpec!y~4!sJ,4bool00K!sFA1K!v3;1!wP89False_ind!t#B2!uU<7div_mod!t-83no!{0>mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!wm<:comparison!zF>7!sL%e!sG<>pow!uW$nonneg!{Q84True!t3>:pow!sf&!xK=list02I4!sj&9micr!uo$:ZM!s1';!t#%Proof00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3P!{g1!#5q5!t_L2!vP<3nat!sEC1!t5K5!sOK7!w<N2!sRN1!y0B1I!sFA!x|76VarMap1t!w58!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!v{C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x~8!t|35!sJF3!sJF4K!ulL1!|[>5PExpr!wj8!st13Op2!u38!sp2!z$>!vb$!sF=6option!tZ8!ut37!t~I!upF3!sIE!ulF4!t^I!t;F7!#5/=N02!{#<8B!v:&!sH6!~t-CZ!sT$Checker_sound!sXA=!sX0!sR6!}d&4f!|O5!#:_$5False!#9HO!#8NC2!sGC!w1F6C99OSSVerify6!tG$s4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib7ZBridge<zb_lxor_sign".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition bufvA (L : dlay) (Y : deflate_state) : Z := match fb_buf Y with Some off => dl_Aw L + off | None => 0 end.

Lemma sub_guard : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (bs mod 18446744073709551616) 9223372036854775808)
  = Z.b2z (Z.lxor ((ss - bs mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_slowA_kit2 ()) [] "#%Asp%1p%2p%3p%4p%5p'2g0000S10Q10g000NS11g000iS12g001ES13f1O2S14g001cS15f1g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q!s;$4DS1;Q!s%,!sG&<!s,%=O1S1>O1S1?O2S1@O2O2Q11Q!tO$4iQ1@O1S1Af1O2Q12f1f2O2O2g005FS1B!u-%5dS1Cg006DS1DQ1Cf2!tK%!s%~!s%~!s%+!vG&EO1S1FO1!s4%G!s/%!s$~!s$2S1HO1S1I!s2%JO2S1KQ16Q!xP&;Q!x1%LO!y>$MO2!sC-GO1S1NO2S1OO2!wr%6aS1P!s1%7;S1Qg007XS1R!sV$IO1S1Sf0O2O1Q1QQ1Rg0085S1TQ!xO$8SS1Uf4Q1Cf3Q!tZ%VO2S1W!s3&XQ!tO%Tf4!s0$S1YO2O1O3i201zpB0120Q!yL$Q1CQ!yB$Q1Uf3Q1KO2S1Z!sm&[!sm&!u'%Q!t~$!t]%Q1S!s`'V!sK,O2O1S1\!sI%f0Q!tD'!t?5f3!t%8!sa&!t%'X!sK,!v&%!sq'g0090S1]!tU-KQ1SO2!u/&^!|$$9RS1_Q15!sL$^!|F$Q1^!sN&R!s<'O3!uF4!so'!sl$:6S1`Q!so,!vN&f4!t:&a!tG/b!t4&b!s;&!vP&f1!x6'!w607Q1Cf6!t9&S1c!s0$!su/d!vL&7!s;$S1e!s>&fO2S1gO1O3f1!tf35!sJ&h!so/iO2Q1]Q1dQ!sb%j!uG'!s7%!u&$fQ1dO2Q1gO3S1k!tz38Q1Cf7!su&lO2S1m!s3&n!t7,!t}&8!t}&o!sH&pO2S1qQ!ve,!s~-9Q1Cf8!sO&r!u#+s!u4/t!s~&9!s~&u!s>&vO2S1w!u3$vQ1tO2S1x!w:+g00:VS1y!w@$f1!vK-!tL-:Q1Cf9!wH&!wE4z!tF&:!tF&{!s>&|O2S1}g00;6S1~!{{'yO1O2i212H0!zd$1f0O1!tk$|Q1zO2S!zv$;PS21!|Y-!tn%g00;oS2!{I$g00<OS23Q1Df;!tH%2!z'%g00=!|:+JQ13O3S25O1S26!s<'Df<!sY&7Q1Dg00=IS28Q1Jg00=fS29Q2!x3&2:!wv%!s6+;O2O3pB1000g00>CS2<!sC'!vU$!#3p%2=!#:5$!s7$!v=$=!t@&>!sG&?!sW%2?!vv&!sz,jS2@Q!sN&!sz$!u;$2S2A!sz$!s7%!sz$>!sz&B!sz&C!zc%2C!sW$!sz-?QS2DQ!sN&Q25!v#&29Q1Df?!sl&E!t@&3!uW-@7S2FQ!sA'!s_+!tM%@!s_&G!sD&G!s_'Q29Q!s<'!sT+A!{h/0Q!x%$!yw&BQ1CfA!v#&S2H!sK&!sU+!x$-!sX&CQ1CfB!sX+I!uw&J!t`&KQ1DQ!x@$!tY$K!sO&!x8$!s3'!t{,<!s;'Q!w}4!t=&DQ1CfC!t=+L!t=&M!t=&N!s6&O!xB&O!sP&!t/'@Q!sI&Q!x24!t/&EQ1CfD!t/+P!sw&Q!t/&R!s6&S!xO&S!xO0Q2DQ!sI&!xJ2!t+&FQ1CfE!t++T!sQ%!t%%U!s3&!xd+Q2FQ!s<'!x_1!st&GQ1CfF!st+V!tj&W!sw&X!sa&X!x|0!s<&!sq2HQ1Cf!y?%!xZ&S2Y!y>5UfIQ1CfH!sO/!y'-UfJQ1Cf!xs'ZO2S2[!xp1[!sa+C!s3,!xp0!s;%!xp4UfKQ1CfJ!t&&\O2S2]!s3&^!x]&^!sv&!x]-!sI%!x]4UfLQ1Cf!z+%S2_O2S2`!s3&a!xJ&a!xJ5!sI%!xJ1UfMQ1Cf!zI%O2S2b!vQ&!x71b!sa2!tT%NQ1CfM!tG&cO2S2d!sN&d!w|0!s<&!s^+OQ1Cf!{T'e!wl0f!{[%!w]+fP!wH/f!{8%!wG$!s2+!wF-!s:&!wE2fQ!t9&f!w0&f!s`&!w0+!sH&!w/2f!|>'g!vr&g!vr3f!|=5fS!v_6!s;'!v^-f!|M%fT!vH-!s:&!sG&U!v5-Q1Df0!#4y8f1!|@&h!zj1h!vI,!s3,!zj0h!vK7Q1Df!~3'i!uv&j!vV&j!vV3Q!sI&!#4?4f3!sj&k!sj&l!vb&l!zV5k!vc4Q1Df4!sg&m!vn6Q!s<'!#9A15!sZ&n!sD&n!zE0n!v|-Q1Df6!#3%/f5Q1~g00@]S2og00ACS2p!#<x&!vE$eS2qO1S2r!vN+f0O2S2sQ15f0!sN&S2tf=Q!sO%u!sO,8!va$!#B[%O2S2vfE!sL&w!sL,@O2S2xQ15f@!sO+yfM!sO&z!sO,H!su%!#4y&S2{fU!sL&|!sL,P!sL%!|7'S2}g00AdS2~Q1:Q1?O2S30!#?V&:O2S3!xv+!#?>%13Q1@!ws'S3!s/+3!sN'!s\$4g00BLS35g00BhS3!#NJ$?f!#Jb$000i222HapB0122S37Q34Q35!si'!t-+pB1!sF$8f1Q1~Q2oQ!wG&:!wG$31eS39O1S3:Q32p-0!s%+!xA$!s%<g00CLS3;g00ClS3<g00DXS3=g00EDS3>!sI%EmS3?!s1%FVS3@!s1%G7S3A!#Rt$2S3Bg00GUS3C!sC%H>S3DQ!s%:g00H]S3EO1O1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO2S3NO3Q!t`$Q!t[$Q3BQ!t<$Q3LO2S3O!sE<JO2S3PO3S3Q!sH'!s?%HO2S3R!s:1GO2S3S!s4'FO2S3TO3!s$'Q3=!sA'EO2S3U!s7$!vE&I<S3V!s1&eS3W!w%$!tK$X!s['DQ3MO1S3YO2S3Z!u$,!sD%KO2S3[!s:'QQ!st$Q!so&7Q!#ZT/!s%~!s%jLO1!s$~!s$6S3\O1S3]!s4$2Q3S!w|0!wq,!s2$!s/%T!wG1!zd/YO1S3^O1S3_O1S3`O1S3aO2S3b!sZ1`O2S3c!s:1^O2S3dQ3Z!yP2Ug00JNS3e!sU'!xO%XQ3UO3S3f!s=4RO3S3g!s='d!{G4!yY$P!t2'g00K:S3hO2!s$/g00KfS3iQ3<!#O=%LFS3j!s5$g00LfS3k!sv$!s+,g00MDS3lQ10f7O2f3Q!s2%:O2S3mO4f:!sT'!s=$9O2f5g00MbS3nQ10O1O4S3oO4f1!s|/!sT&8O2S3pf4Q!sR+f2!sA&6O2O4O4g00N@S3q!sE$g00N^S3rg00OBS3s!s;'OmS3tg00PLS3uQ3ug00PlS3vg00QLS3wQ!sQ&Q3tQ!sG$Q!sB$R0S3x!sB7f<O6g00RTS3y!sb:S8S3z!v=%ScS3{Q10!{P$!#5Y%|g00TFS3}g00TmS3!#T@$JO2S40!uK$UPS41O7O7g00V0S42Q3uO1Q3r!t>7!s=:g00VR!sV9!u,8Q!u$$Q40g00W6S43Q!tf&3O2S44O4Q!ta$6S45Q!t_+!sp>g00W]S46!x>$!ux+EO1S47O2S48!t-'SO2S49O3Q43Q!sU$g00X@S4:!t]%!sc'!#e1$!#hU'4;O1O2O3Q3|O3S4<!tn'8Q!vLXQ!uLMXcS4=!uL-9O2S4>Q48!u9-Q!u46;!#gB,4?!u4%S4@!sH'<O2S4AO3!u?M!zx8Q!zs:=O6!xgA!tU%4?O2S4BQ3}Q40!tY&S4CO7!vu~!tF$!vT%AQ!xx0!ve4FO2S4DO3Q4B!vHf!t_@4g00YFS4E!tJ'EO2S4F!v2+G!w0;>O6S4H!vP~!vP0>!vP$S4I!vS<4;O2S4JO3Q4F!vSO!tK@FQ4EQ4B!st&!sra9Q3}Q3|!srK!x;X!t}$>!x'+K!sVB>Q3}g00YmS4LQ10!#4Y&:O2S4Mg00ZPS4NQ1>O1O3S4O!vs'7S4P!u6,!y59?O6S4QO8!s$5g00Zn!sZ,vO2S4Rg00[Pf0f2Q1~Q1`Q1yO!#km$`g00\Bf0f2O2Q1yO3dg00\n!tv$3f1O3O4S4Si234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#o8$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__x9!s4$>i2?5__x1!#h]$?i2@4__p!t[%@i2A4__p!t[%Ai2B4__p!t[%Bi2C4__p!t[%C!#LDLQ11f:Q15f1!#QW'5g00]MS4T!#Nd%4U!#R{&u!#Uq'f!|`$Vf3!#Ub,!sN,Uf3f:O2Q1DQ4Vf8O2S4W!sM+11f>Q15!#pS%S4XO2!sa-{Q!sQ0!#Q8%7O2fA!sN0e!t'&9!tO-12f9!tF%5Q1Sf9O2!sh,9O2S4YQ15f9Q!#}@$fG!#P='!s+Y126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf0Q4TQ15!#ZQ%S4Z!u3&NO2Q4Yf:fHf@fOfGfVfNfUf9fgf8f?fMf5fTf4f[f\f`feOHi2D7__arith!{;$Di2E7__sat27!s7$Ei2F!s7&6!s7$F!s='G2H2!s2$Gi2H2H!sU%Hi2I3H1!s?%Ii2J3H1!s@%Ji2K3H2!s@%Ki2L2r3!s2$Li2M2q!s2%Mi2N3H25!s3$Ni2O3H24!s3$Oi2P3H2!sM%P!sk'Q3H21!s3$Qi2R2r!t+%Ri2S2q!s2%Si2T3H20!s3$Ti2U3H19!s3$Ui2V3H18!s3$V!tr'W3H1!u_%Wi2X2r!t+%Xi2Y2q!s2%Yi2Z3H1!tr%Zi2[3H1!tr%[i2\3H1!tr%\!s+$Ii2]3H1!s`%]i2^2r!tY%^i2_2q!s2%_i2`3H1!s3%`i2a2H!tq%ai2b2H!tp%b!s+$Hi2c2H!to%ci2d1r!s1$di2e1q!s1$ei2f2H!tl%fi2g2H!tk%gi2h2H!tj%!xZ%Gi2i2H!ti%iO2!#u,+i2j1bn211212j0!s#$211000!s'$i2k2b!tz%k!s+$ji2l1H!se$l!#ul'i!#^%%jQ1kQ!#xm+wQ!#wk,Q22!#wf1}Q!#v=-!sE&!#v{$3!#q0/;Q1Cf:!{c&[O!#x+2!#q05<Q1Cf;!sX&\!sX/S4]!#cO/4]!#57&1C!s3,!#cO-!s;&!#q,;=Q1Cf<!t:&^!t:1_!s=&`!#4+$4!#jB$!#ci-!sI&!#q&;>Q1Cf=!tr+!t%,a!t%&!$$6%4b!#d$3!sI&!#p|8?Q1Cf!#x5%4c!t%1!#jo&!#dB/!s<'!#p|7@Q1Cf!#xs$S4e!st1!#j,$Q4f!#d\-!s<'!sn2AQ1C!#b{'!sk,!sR+23Q!#vw&!xc+2I!#hh0I!se'2J!#h`1!s@%!x702M!w`%2!#m~$!#hK/!#nt$!w`02Q!w4%2Q!#h64P!v>229Q!#ts'!#h+0T!sP3WQ2V!#gr/V!uh,Y!un%f!um2f!ul0f!uk,Z!#nq0!uj7\!uj&\!uj3!#sH%!ui1_!ui&_!#n]3K!uh4!#rH%!#n]1L!sN3cfM!ue-!#rB%!s@$eQ!#nO'P!#nO9!#ye%4g!}~1g!ux'1C!s3,!}~0g!v%5!#kp$R!sx&!#np$S4i!v>%4i!v>3Q!sI&!#nO5S!sj&!#o'$S4k!vT%4k!}M5j!vU4Q1DfT!sg&l!v`6Q!s<'!#nO1U!sZ&!#nm%4m!|q0!#oA&!sT'V!|Z4!$3L%!v}-o!vs0!$1m%O2Q1p!vk1!s@&!vk1v!vV%1v!vV4!$1^%!vV1|!vA%1|!vA4!$0m%!|Z14!v77!s<'!sP,;Q27!sH,:!s:$?!s+$rQ2tQ2uQ2vQ2wQ2yQ2zQ2{Q2|Q2}Q30Q33Q37Q38Q!#lpQ!s%&3;Q3<!#dP,!#cN$_O2S4n!s:'N!s/'O!#d^,EO1O2S4o!#cl1]jS4pg00^VS4q!t2$;Q4?O1S4rg00_7S4s!sh$@!sB$!z3$tQ19!s7&3AQ3\O1O2O4!sz&!#e|:!s%%aO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO2S4{!#dj3!ss$4yO2S4|O3!s6'uO2!#gY7!tI'4zO1S4}O2S4~!sB04wO2S50Q3N!sf+!#fK-!#l3&3]!#hk$U!#lk14vO2S51!tt4bO3S52!#fc'!tf&4pQ!vu%4;Q!vh%!v]21;Q1H!#j#$!vb$!sW,7Q!wA0:O2!s_,17!#cS%!w>%!#hu'!#hg4[!#nz2!w[44}O1S53O1O1S54O1S55O1S56O1S57O2S58!wX956!#a6$!sB14~!s:+4n!#jw/O3Q3hO2S59!u#?4oO3S5:!u>4!#s<+!x=,!y82x!t^-50!sK351!t{,c!tg2!tk+!wG?!$LG~!$LG~!$LG%!#p}%!s$~!s$D!{#2;!s%~!s%~!vo%;!s%~!s%w4r!wgF!s$~!s$~!s$A!#5y$59!#873!#~&&55O2S5;!~|,!sE24O2S5<O3!s?-d!#82,!sZ/!#92$:O2S5=!#90/!sE$5=Q3T!s:,S!#4P3!tR,4|!#4v+51!#4U0!#;61!t|13DQ57!#qP&!sG158!u:0b!sv'!#72:!uC%SO2S5>Q4o!sw,g!tI:I!tD45>Q!$+<,5;!s/'<!uq3!w1&3!#7h1b!#7K2!#7M&!s$'3O3!s4,!v3,!v]+!vz,0!ti,!#}4'!#A^-[!w%F4{!vt5!#?y$!v$+P!vt<!#:r5S!x^62!sL'c!u934nO!$#&-!v,5!v%$Q!#~~'Q!#~y%Q!#~t3Q!#}l$lQ10f<O2!#}n$!s?%mf6!#~,+!#~V-of3!#~[/;O2f7!sQ/O4Q!#~G%!#mPt!#n[,!#r7~!#r7/D!#ua+<!#u@b4QQ!#wj~!#wj&!#t2=r!#@j$!#w\~!#w\$Q4EQ4D!wu'!sSAD!#{,/!v>~!v>%!#~I+!$+6$5?!vN-@Q4D!v;~!v;-J!v;IJ!v;~!v;6!$&1$4>!u}$!y^6!$&=$J!vAe!#}O<@O6!~;~!~;0J!$$v:4A!#}>r3}!#}>i3|!yU$9!#}>|g00_X!u,$OO2Q4EQ5?!zjH5?!#}u/!tjE!#}<DAO6!#}96!s$'Q4RQ4SpB21!#qu%!#nO$!#{F$!#{>$!#{6$!#{-$!#z~$:!#{V$!#{N$!#{F$!#{>$!#{5&m5__x1!#{6$mi2n!s5$!#o'$n!s+$@!s+$A!s+$B!s+$C!#Z_S!#xc'2O2f<!#yM/!#{$,=O2f4!#yT-1f?Q!#zL02m!sU,>O2f8!sU0!t3&;O2S5@Q15!#nf%O2S5A!sj+f7!si,?O2f=!si-!sM-Q1Uf8f?O2!sT,@!sT%S5B!tB/5@fF!tq0EQ!sG/5f=f>O2Q12!$fA%!tv'Af=!s=&f<!#a?$!u6'!s>$5f=!#{}&M!sr%!s+t!#|=`m!s+$n!#|I@4ZQ!$R5$!$lm$f:fAfH!#|?'@fUf9ff!#|C%7fFf6!#|I1dfeON!{M$D!s+$E!s+$F!s2-G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!sn%O!s+$P!sJ-Q!s+$R!s+$!|m%T!s+$U!s+$V!sz-W!s+$X!s+$Y!s+$Z!s+$[!s+$!#zH%!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#yz%!s+$c!s+$d!s+$e!s+$!$/^$g!s+$!#yX%!s+$!#yR/Q20Q!$o|'22O1!sC/!#yj;!sn$!#yd%!sU$l!sU31!sU;Q1T!$yF%g00`;S5Cf3!#fY/!$VZ%NO2S5DQ!$VO+NO!$VO'O!$VO'5E!s/'F!$Uj%!$V:%N!$V:+!to$2S5G!$V40O!$V415HQ3:Q5Ef4Q39O1S5IQ32Q10!#J3&!#J1+lQ10f1O2S5J!#I,B!#7S-!#=i9!$75FQ!$70$4MQ4NQ1GO1!#<R+7S5K!#7zB!#69%!$\V'!%--+4!$2_%O!#54$L!~2/f0f:f8O!$'>$Di2o6__sat!t-%oi2p!s6%!$$?$pi2q!s6%!x\%q!s<'r!s<%!sl%!$%T$oO2O6Q1TQ!%$B&5CQ1[Q23Q!%$[%!#oT,W!#oT0W!#oT'X!#oT1W!#oT5CQ1Uf5Q1aO2S5!$h5%5!y^&5N!#oi3!sI&!$jL56Q1hO2S5!$h&$S5P!#o~$5P!#o~3!sI&!#sA0c!#o~6!s<'!#s7+nQ1!#r}/1!#r},s!sr$3!#5V%!#yZ+:!#yZ/:!v='4[!v=0!s?&!v<0!$&S$5Q4!#yZ4;!u~5!$%m$2Q4^!#yZ3<!uh4!$%D%!#yZ1=!sN24cf>!ue-!$$y%!s@$!#yZ$!#rl,!#3#-5DQ5FQ5GQ!}h'Q!}a<!}WE!}La!#K$5!}DES5Q!uU$tQ!|~1S5Rf0f@f7!}%,s!|K%!$3D$si2t!s6%!$7$$ti2u!s6%!$3F$u!s<'v!s<%!$3n$v!sb%!s+$!}a%!#8f$!#9J-!#9>4!#92-!#9J-!#9>/!sz-l!~1+K!~1,KQ23f!#~]1f3!zo0!$j;'1V!zo13!zo51a!#8P%a!zo44!zo51h!zo%1h!zo45!zo56!zo76!sN21lf!#zV,9!%0/%!s@$r!zo,!ziG5QQ!x[$8!x[/w!w}%!yB%w!s+$!#6-$p!s2-o!sD-1!weQi2x3Hbs!zC$xi2y3Hs!s3%yi2z2!s?&zi2{2!s>&{o").
Qed.

Lemma sub_guard_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  ltac2:(KReplay.run1z (kr_t_Z_slowA_kit2 ()) [] "#$O<p%1p%2p%3p%4p'2g0000S10Q10g000NS11g000iS12g001ES13f1O2S14g001cS15f1g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q!s;$4DS1;Q!s%,!sG&<!s,%=O1S1>O1S1?O2S1@O2S1AO2Q11Q14Q12f1f2O2O2g005FS1B!tx%5dS1Cg006DS1Df2Q16Q!t@&;Q1=O1O!u'$EO!s@/8!s%4!tX&FO1S1G!s[$1S1HO1S1IO2S1JO2!t<%6aS1K!s1%7;S1Lg007XS1M!s}:!s%~!s%aH!uZ%!s$~!s$4S1NO1S1Of0O2O1Q1LQ1Mg0085S1Pg008SS1Qf4f3O2S1RQ!wx%Pf4!s0$S1SO2O1O3i201zpB0120Q!xp$Q1CQ1DQ1Qf3f2O2S1T!sa&!wy%Q!wt$!t;%Q1O!sT%f3!sJ,S1UO2O1S1V!sK%f0Q!t:'!t51U!st-!sR&!tJ'R!su,!uS%!sb'g0090S1W!tH,2Q1OO2!yD'N!v6%XO2S1Y!{?$9RS1ZQ15!sX$YO2Q12Q1Y!s[&M!s<'O3!uE3OO2S1[Q1X!|/&:6S1\Q!sq,!sN$4!sN&]!sN$S1^!t-&^!t-&!vI&f1!we'!v{,7f6O!u2'!sb$_!sz&7!s;/`O2S1aO1O3f1!tH05!sL/bO2Q1WQ1_Q!sW%c!tv'!s7%!ta$`Q1_O2Q1aO3S1d!tY08f7!tY/!t0&8!s8,O2S1eQ!uu,!s_'9f8!u:1f!sb&9!s;/gO2S1h!tS$gQ1fO2S1i!v9+g00:VS1j!v?$f1!u`-!t3':f9!t31k!t3&:!s;/lO2S1mg00;6S1n!z`'jO1O2i212H0!yV$1f0O1!tX$lQ1kO2S1og00;PS1p!{>-!t[%g00;oS1qO1O3g00<OS1rQ1Df;!tE,g00=!{%+XQ13O3S1sO1S1t!s<'Df<!y:&uQ1Dg00=IS1vQ1Xg00=fS1wQ1u!w&&!uM$!s3'O3pB1000g00>CS1x!s@'!v9$3!uk&yQ1!uD%3!v1&=!t:&z!sG&{!sW&{!s|&!sz,jS1|Q!sN&!sI$!u5$2S1}!sz$!s7%!sz$>!sz&~!sz%20O!yg$20!sW$!sz-?QS21Q!sN&Q1s!uy'wQ1Df?!sl%2!yy'3!uW-@7S23Q!sA+!s_+!tM$@!s_&4!sD%24!s_'Q1wQ!s<'!sT+A!{,/0Q!wx$Q1QfBfA!y[/Q!wg-Q1QfCfB!sE&S25!s:$v!uw$wQ25!wd-!s3+!tR,x!s;'Q!wT4Q1QfDfC!t#+6!v_&!|{$5Q27!w[0Q1|Q!sI&Q!wK4Q1QfEfD!sq+8!sq&!|$$2Q29!wR0Q21Q!sI&!wM2Q1QfFfE!sn+:!wT3Q23Q!s<+!wO0Q1QfGfF!sa+;!wV&;!wV0;!wV1Q1QfHfGO2!w]6fH!sp&<!uC&=!w\/fI!sD&>!wU1>!wU/>!wU2S2?!wX$!s>%S2@!w[5fJ!s~&A!sJ&B!wT&B!wT0S2C!wW$!sL'D!wZ5fK!sp&E!sJ&F!wS&F!wS0S2G!wV$!sL'H!|$3L!sm&I!wR3S2J!wU$!s?%S2K!|%3M!s`&L!wQ&L!s`,M!vK$!s?%S2N!sZ,N!wP,S2OQ10f5Q1ng00@]S2Pg00ACS2Q!#3i&O2Q1yeS2RO1S2S!vi+f0O2S2TQ15f0!sN&S2Uf=Q!sO%V!sO,8!v|$f8!sL+WfE!sL&X!sL,@!sL%@!sL+Yg00AdS2ZQ1:Q1?O2S2[!#5P&:O2S2\!xB'?O!#5i'@!w9,]!s/'^!sN'!s\$_g00BLS2`g00BhS2a!t,%f!#?E$000i222HapB0122S2bQ2_Q2`!si'!t-+pB1!sF$cf1Q1nQ2PQ!vP&:!vP$2\eS2dO1S2eQ2]p-0!s%/!wP$!s%6g00CLS2fg00ClS2gg00DXS2hg00EDS2i!sI%EmS2j!s1%FV!s-%G7!#H:$2S2kg00GUS2l!s@%H>S2mQ!s%:g00H]S2nO1O1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO2S2wO3Q!tZ$Q!tU$Q2kQ!t<$Q2tO2S2x!sE,!s<%rO2S2y!s:1qO2!s1'pO2S2zO3S2{O3O3O3Q2h!sS'x!t7:sO2O3!s3'mQ!u8$2S2|O3O3g00JNS2}Q!vN'I<S2~!s1&e!w/$XO2S30Q2|O3S31!t2'~Q10Q3!tq+nO2S32O3S3!uF2!v^+vO1S34O1S35O1S36O2S37!sR035O2!s714O2S38!s:'wQ!uk'!s$%g00K:S39O!#NP&KfS3:Q2g!#?f%LFS3;!s5$g00LfS3<!s{$!s+,g00MDS3=Q10f8O2f4g00MbS3>Q10O1O4f2Q!sC%6O2O4f1!sb'!s:$5O2f3!s2&7O2O4O4S3?g00N@S3@!sh$g00N^S3Ag00OBS3B!s;'OmS3Cg00PLS3DQ3Dg00PlS3Eg00QLS3FQ!sQ&Q3CQ!sG$Q!sB$R0S3G!sB7f:O6S3Hg00RTS3I!se:S8S3J!ul%ScS3!#5l$!#R_%2S3Lg00TFS3Mg00TmS3N!xk,OO4g00UPS3PO7O7g00V0S3QQ3DO1Q3A!t>7!s=:g00VR!sV9!u,8Q!u$$Q3Og00W6S3RQ!tf&3O2S3SO4Q!ta$6S3TQ!t_+!sp>g00W]S3U!s{$!ux%8!ux+V!t''OO2S3WO3Q3RQ!sR$g00X@S3X!tZ%!s`'G!|f$3LO3!tV'8S3YQ!v7C!xM8Q!xH:;O6!v9B!x6+!#V@&O2S3ZQ3MQ3O!tf'7S3[Q!wwXQ!vwJ!vF,c!td-9O2S3\Q3VO3S3]Q3WO3S3^!vu+Q!vp3<!vp%ZO3S3_!vs+!vp[!t}@Sg00YFS3`!tJ'FO2S3a!tC&!wU;<O6O7S3b!vk~!vk+Q3\!vP&c!vP=8!#]Z+!vZ%aO3S3d!vZM!tU@aQ3`Q3Z!v3+!sr_W!zQ$L!srK!xBX!t}$V!t1+!sS@V!sS$\!|1-e!}qq=O6S3f!tTB\Q3Mg00YmS3g!s7$!#40$:O2S3hg00ZPS3iQ1>O1O3S3j!t|&S3k!va/!tN9>O6O8!s$5g00Zn!sW,EO2S3lg00[Pf0f2Q1nQ1\Q1jO!#Z&$\g00\Bf0f2O2Q1jO3dg00\!#V+$3f1O3O4S3mi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x!#]S$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__p!t>%>i2?4__p!t>%?i2@4__p!t>%@i2A4__p!t>%Ai2B4__p!t>%B!#EmIQ11f8Q15f!#[O&Q1sg00]MS3n!#H2%3o!#K[&[!#Ni'f9O2f4!#NW,3pQ11f;Q15f6!#I\&3qQ!sb,DQ1Qf4f5!#P9'!sp':O2f8O2S3r!#Pw+!#JV&7O2S3sf>O2S3t!ss/f6!sl2;O2f9O2S3u!sl,2f9f:!#J]%O!#\S$!t#'!sQ$v!sI%8!t{%wQ11fDQ15f9Q1@O2S3xO2fF!#J0'!s+Y126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf0Q3n!u6&W!#Mg$!#Q&%3y!s=&!vG$zQ3sf8f?fFf>fEf7fVfWf6f=f5fDf4fKfLfPfTfUOGi2C7__arith!{Q$Ci2D7__sat17!s7$Di2E!s7&6!s7$E!s='F2H2!s2$Fi2G2H!sU%Gi2H3H1!s?%Hi2I2r1!s2$Ii2J2q!s2%Ji2K3H15!s3$Ki2L3H14!s3$Li2M3H13!s3$M!sk'N3H1!s`%Ni2O2r0!s2$Oi2P2q!s2%Pi2Q3H1!s3%Qi2R2H9!s2$Ri2S2H8!s2$S!tp'T2H!uB%Ti2U1r!s1$Ui2V1q!s1$Vi2W2H!tl%Wi2X2H!tk%Xi2Y2H!tj%Y!s+$Fi2Z2H!ti%ZO2!#b^+i2[1bn211212[0!s#$211000!s'$i2\2b!tz%\!s+$[i2]1H!se$]!#cE'b!{F&cQ1dQ!#er+hQ!#e1,Q1q!#e+1mQ!#cn/!sE%!#dT$3!#^j+;!{|%!#^j:<f;!sE&S3{!#Z;/3!#bE&Q1C!s3,!#^j-!s;&!#^j8=f<!t#+|!zx&}!}V%3}!ss&!sq'|Q!sI&!#^j8>f=!sq+!#c>%4!#c>%40!#^j33!#c97Q1Qf?f>!sn'41!sK&!#^j/!s<+!#^j3@f?!sa+!vg&4!v&-wQ4!#^N,!s['A!#XY$!#^j4B!wV9fC!t0&3!wO04!#Z\+C!s3,!wO/!s;&!#^^5D!sx&!#e0$S45O!wH$45!wH4!sI&!#^X5E!sj&!#cx%47!wA&7!wA4!sI&!#^R2F!sg&8!w:88!w:7fG!sZ&9!w3&9!w309!w3/!#bQ%Q10Q2=Q2?Q2@Q2CQ2DQ2GQ2HQ2JQ2KQ2MQ!#^x$2O!s+$SQ2UQ2VQ2WQ2XQ2YQ2[Q2^Q2bQ2cQ!#[23Q1!s%:2fQ2g!#X7,w!#Va0uO2S4:Q!#Ww$Q2hQ32!sS7!#Xd&4:!#Yj+y!sj'oO2S4;!#YI+!si0!#Wp,36O1O1S4<!#WQ+!s~'37!s~+!#WZ-4:!#WV&Q!#Y]&Q!#Xs'!#YF5zO!#Y864<O1S4=O1!tF5!sM%4=!#[+$!sB%xQ2y!#Xy-Q!#Xt&!s$%Q!#Xu'Q!#Xp%Q3?Q!#W\%!#Hau!#Il+H!#IqE!#SID!#R'~!u,$!#N0$!#Q9M!#Ox~!t`$!#S<$!#O?mM!#O?jL!xQ$W!srKe!#Oa}!#O4&S4>Q3kO7S4?!t<,f!#L|6Q3lQ3mpB212!#?p$!#@&$!#Ii$!#Jy$!#Jq$!#Ji$9!#KA$!#K9$!#K1$!#K%$!#Jy$!#Jq$!#Ji$!#Ja$!#JPI!#ED%2O2S4@f8O2Q3pQ!#Id/]Q!#IE,!#I10Q1Qf6!$#w+!#I#-5!#I#&2!$#G&3wQ11Q3vQ3xO2fE!#H7=!#H[~!#H[/!#HU$3yQ3zQ15f!#x3$!#H>GF!ws$C!s+$D!s+$E!s2-!sD%G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!sJ-N!s+$O!s+$P!s+$Q!s+$R!s+$S!sz-T!s+$U!s+$V!s+$W!s+$X!s+$!#FQ%!s+$!#FK/Q1oQ!$&N+qO1!sC/!#Fc;!sn$!#F]%!#FX+!sU/1!sU;Q1P!$34%g00`;S4Af3!#<x0!#s;$IO2S4BQ!#s0+IO!#s0'J!#s0'4C!s/'D!#rK%!#rs%I!#rs+!to$2S4E!#rm0J!#rm14FQ2eQ4Cf4Q2dO1S4GQ2]!~,$!#:=$!#:;+=Q10f1O2!#:BB!~N/!#3M84>!#Z0EQ!#Z'%hQ3i!$9^$3S4H!#[q+4I!#3@B!~5&!#x@'@!#E2$!$>D$5f1!v'$!v,06f0f:f8O!#OR$Ci2^6__sat!t'%^i2_!s6%!#M5$_i2`!s6%!xY%`!s<'a!s<%!sl%a!sb%O2O6Q1PQ!$9N&4AQ1T!xp04BQ4DQ4EQ!wY'Q!wR$!#4c+!#Ba%!#@O&2z!s/'|Q32O3S4J!#?K%!#?A6!#pD,2O2f1Q!#pp'S4K!#?]C!#_}q4O6S4LQ!#_$0!#9i\]!#bLH]Q3MQ!yY-!#9rO>!#93,!$Dv+0!yi&f3Q!$E9'!|v%Qf2f3O2S4M!#KP%M!z,3!#7d6>f0!#9}%:O2S4Nf9f:f7f8O!#Ti$!#6d$^!y~%!z2/!z$6f2!z#'f2!y~`4;Q!yp?!yTF!~d]!#gq,!#h~[4L!#hTDMQ!#fV'!t6-4I!y9^2TQ12f0f1!y9-5f2!#45,4@!s8&!y-I4Nf:f9!x|Wi2b3Hbs!ts$bi2c3Hs!s3%ci2d2!s?&di2e2!s>&eo").
Qed.

Lemma sub_guardB : forall ss bs, 0 <= ss < 2 ^ 62 -> - 2 ^ 62 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor (Z.land bs 18446744073709551615) 9223372036854775808)
  = Z.b2z (Z.lxor (Z.land (ss + - Z.land bs 18446744073709551615) 18446744073709551615) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. change (2^64) with 18446744073709551616.
  replace (ss + - (bs mod 18446744073709551616)) with (ss - bs mod 18446744073709551616) by lia. apply sub_guard; lia.
Qed.
Lemma sub_guardB_pos : forall ss bs, 0 <= ss < 2 ^ 62 -> 0 <= bs <= ss ->
  Z.b2z (9223372036854775808 <? Z.lxor bs 9223372036854775808)
  = Z.b2z (Z.lxor (ss + - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808).
Proof.
  intros ss bs Hss Hbs. replace (ss + - bs) with (ss - bs) by lia. apply sub_guard_pos; lia.
Qed.

Section KIT2.
Variable RT : rt_sig.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let SI := SINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me.
Local Notation s := (dl_As L).
Local Notation shr n := (wz (Z.shiftr (dl_As L + n) 3)).
Local Notation shad n := (wz (Z.shiftr (dl_As L + n) 3 + SHB)).
Local Notation SH96 := (Z_slowA_hash.SH96 L).
Local Notation SHML := (Z_slowA_hash.SHML L).

Definition KHQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (shr 144) (shr 120) (shr 96) (shr 112) (shr 88) (shr 128) (shr 172) x27)
                            F (wz SL_HASHQ) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KD2 (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_DEC2) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KLQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x19 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 x14 (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_LITQ) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KDI (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x16 x17 x19 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 x12 x13 (wz (ds_prev_length X)) (wz (s + 160)) x16 x17 x19 (shr 172)
                                    (shad 164) (shr 112) (shr 88) (shad 184) (shr 96) (shad 176))
                            F (wz SL_DIST) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KTL (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (fillRA L sp_ gp (wz TP_A) x5 x6 x7 (wz 0) (wz flush) x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 (wz (s + 168)))
                            F (wz SL_TAIL) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KLT (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (s + 5888)) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (s + 172))
                                 x10 x11 x12 x13 x14 x15 x16 x17 (wz (s + 184)) (shad 172) (wz (Z.shiftr s 3)) x21 x22 x23 x24 (wz (s + 128)) x26 x27
                                 (wz s) (wz (s + 96)) (wz (s + 5900)) (wz (s + 168)))
                            F (wz SL_LTAIL) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KSB (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (s + 5888)) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz SHB) (wz (s + 172))
                                 x10 (shad 96) x12 x13 x14 x15 x16 x17 (wz (s + 184)) (shad 172) (wz (Z.shiftr s 3)) (shad 164) (shr 112) (shr 88) (shad 184)
                                 (wz (s + 128)) (shr 96) (shad 176) (wz s) (wz (s + 96)) (wz (s + 5900)) (wz (s + 168)))
                            F (wz SL_FBB) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KSA (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k X m (shr 120) (shr 128) (shr 144) SHML (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x5 x6 x7 x10 x11 (wz (ds_strstart X)) x13 x14 x15 x16 x17 (shr 144) (shr 120) SH96 (shr 112) (shr 88)
                                    (shad 184) (shr 128) (shad 172))
                            F (wz SL_FBA) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

Definition KSC (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state) : Prop :=
  forall (x14 x15 x16 x17 x27 x29 x30 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j144 j152 j160 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SI Σc k Y m j144 j152 j160 j192 (shr 140) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz SL_FBC_RA) (wz (sp_ + -368)) gp (wz TP_A)
                                 (wz s) (wz (s + 96)) (wz (s + 5900)) (wz SHB) (wz (s + 172))
                                 (wz s) (wz (bufvA L Y)) (wz (fb_len Y)) (wz 1) x14 x15 x16 x17
                                 (shad 172) (shad 152) (shr 120) (shr 96) (shr 112) (shr 88) (shr 128) (wz (s + 128)) (shr 172) x27
                                 (wz (s + 5888)) x29 x30 (wz (s + 168)))
                            F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.
End KIT2.
