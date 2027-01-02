(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_malloc_free () := KReplay.lz_vm "##U+I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-C56Stdlib6ZArith6BinInt1Z2leK!v4?1C!sD+4Init5Logic8eq_ind_r!s~<6moduloC45stdpp9bitvector;definitions8bv_swrap!tQ>N02!sD=8positive!sKI3!t}=shiftl!v%@2!sd<3powI!vF72eq00I!uz@2bv00!vEA7Z_to_bv!tN=add!u1@3!z%z9!s,%Rep2wz!t2z=F_m!sB&ree3sx!u~>sub!sC=mul!sC<>pow_pos_nonneg!|=>t!xW84True00!s^<:pow!t&'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&K!yp;1!tY29Datatypes:comparison!tc>7!sL%eK!sm;4list01I!u$5:ZM!s1';!s|%!x_$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr05!sIE2!sIE7!sIE!u,E3Op201K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4find!|b<9pow_add_r!#3-73and!}H>=mod_pos_bound!|:@!woJ5!sMI3!#=}76!#=}$C3!#:<$7tactics<f_equal_help!#<fF1!#41<div_mod!tM83not!#7u<div!vfAneg!vf%!sM+5!ug$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#6qF2K!#8r<1!#;mr3Lib9LiaTuning9zify_don!#7|B!#356!#7|:3!y[D5Psatz06!sOK4!#48=3Pol!{EF!sp&2!u^<3nat!sEC1!u|N2!taK5!sOK7!tLN!txO!v|D2!sGC3!#4&?!sD7!#<x28!w?<6opti!|4%!slD5!sJF!#:tE3!sIE4!#7V75False!#P&{!#FZ0;swrap32_eq'!#3+v7ZBridge=!#Jn%_mod64!#6C;?!#M&$_mul_pow2!#Kk@;bv_unsigned!u3w6MStateA!t2'_lit_wrap".
Open Scope bv_scope.
Open Scope Z_scope.   (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* [comment removed for export] *)
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Section WithCeiling0. Context {CE__ : Ceiling}.
Definition sxv (v : Z) : Z := (bv_swrap 32 v) mod 2^64.

Lemma sxv_range v : 0 <= sxv v < 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold sxv. apply Z.mod_pos_bound. lia. Qed.

Lemma swrap32_eq' z : bv_swrap 32 z = (z + 2^31) mod 2^32 - 2^31.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). reflexivity. Qed.

End WithCeiling0.
Ltac pow_lits :=
  change (2^64)%Z with 18446744073709551616%Z in *;
  change (2^63)%Z with 9223372036854775808%Z in *;
  change (2^33)%Z with 8589934592%Z in *;
  change (2^32)%Z with 4294967296%Z in *;
  change (2^31)%Z with 2147483648%Z in *.
Ltac mlia := pow_lits; Z.div_mod_to_equations; lia.

Section WithCeiling1. Context {CE__ : Ceiling}.
Lemma sxv_small v : 0 <= v < 2^31 -> sxv v = v.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold sxv. rewrite swrap32_eq'. rewrite (Z.mod_small (v + 2^31)) by lia. rewrite Z.mod_small by lia. lia. Qed.

Lemma mod64_mod32 z : (z mod 2^64) mod 2^32 = z mod 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). apply mod_mod_pow2. lia. Qed.

Lemma sxv_mod32 v : (sxv v) mod 2^32 = v mod 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold sxv. rewrite mod64_mod32, swrap32_eq'. mlia. Qed.

Lemma sx32_wz_sxv v : 0 <= v < 2^64 -> sx32 (wz v) = wz (sxv v).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. unfold sx32, sxv. rewrite wz_unsigned by lia. unfold wz. rewrite Z_to_bv_mod64. reflexivity. Qed.

(* [comment removed for export] *)
Lemma sextw_sxv v : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv v)) + 0)) = wz (sxv v).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite wz_unsigned by (apply sxv_range). rewrite Z.add_0_r. unfold wz, sxv.
  rewrite <- (Z_to_bv_mod64 (bv_swrap 32 (bv_swrap 32 v mod 2^64))). f_equal.
  rewrite !swrap32_eq'. mlia.
Qed.
Lemma sextw_sxv' v : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv v)))) = wz (sxv v).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). rewrite <- (Z.add_0_r (bv_unsigned _)). apply sextw_sxv. Qed.

(* [comment removed for export] *)
Lemma all_word mword : 0 <= mword ->
  Z_to_bv 64 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 (bv_swrap 32 (Z.shiftl 2 (mword mod 32)))) + -1))
  = wz (sxv (2 ^ (mword mod 32 + 1) - 1)).
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#$x>p%1p%2p%3p%4p'2p'3g0000S10g000Np,4CE__O1g002?!s4/3jS11g004FS12f1O2g004dS13Q!sa$5BS14g005bS15g006IS16g006gS17Q!s%-g007LS18O1O1S19O1S1:O1S1;O1S1<O1S1=g0081g008QS1>!s\$!sT&?Q14f2Q1>Q!sP%@O2S1AO2S1BO2S1Cg008oS1DQ1?Q!s`&!sN$EO1O2S1FO2!t{%9LS1Gg009fQ16Q1EO1S1HO1S1Ig00:IS1JQ1HQ15Q!tZ$:oS1Kf0g00;LS1L!t\%2O2!uy$;jS1Mg00=NS1Ng00?7S1OQ!tQ&KQ14f3Q!tv%P!ta$!sb&S1Q!s5,S1R!uV%SO3i201zpB0120Q!vz'?TS1T!sw$!s}%!uh$UO2S1VQ10Q1GQ1IQ!u&-!tG%!s2%f0O2S1WQ!us%!u3'S1XO2S1YO2S1ZQ1SO3!tA/Q1TQ1UQ!vf,!sZ&[!v^$!t>$0f!sL%!tb+P!uL%\!sp'g00@1S1]!u#'g00@YS1^Q12Q1?O2S1_Q11!s4$PO2Q!s?&!sr%4f4!vR&`O2O2pB1000!s+%!sZ'!sh$ag00A5S1bg00AQS1c!sd&5!sd&df1!t]$000i212Ha!ti$1Q1aQ1b!sp'!tA%d!t70!sK$]!ut0Q!t~,!v/,e!u-'[!sc'S1f!tw'!t3%c!sl-!t],!tW7[!tO1g00B5S1gf6Q1@f4O3!sN'!uQ$h!s4'4f7!s9$!sc'f2g00BfS1ig00C@S1jg00CfS1k!vV'!uB$eS1lO1Q1ff5Q!s0%!su'8!su&!wY39!s>&!t7'!zY%DGS1mg00DgS1nO1g00ESS1oQ!s3&F3S1pQ10!#36%FQS1qQ10!sB%oS1rg00GSS1s!s;'H>S1tg00H]S1uQ1ug00I=S1vg00I]S1w!tD%JHS1x!s1&kS1y!zT$8O2S1zg00KN!sA%L1S1{!sA$!yD$|!~J$8O1O3O3g00LTS1}Q!sn$Q1|Q1zO3O4g00M;S1~O7g00M[Q!th&Q1vO2S!{<$N=f0f2Q!v~$NoS!wo$OOS2!vQ$GQ!s6%of0f2O2Q22O3dg00P[!t4$2f1O3O4S23i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yN$5!};+Q1Tf0!yP$!}C%f0O2O3!yV$5f0!x&,:!x&'1i267__arith!t$$6i276__sat4!s6$7i28!s6%2!s6$8i29!s6%0!s6$9i2:!s6%1!s6$:!sL';!s<%3!s6$;!sr%!#5],A!#5S/24g00Q:!~z%!s@'!uF$0!z5%f0O2S25g00Q]S26!z\,2f1O2S27O2S28Q1^Q27f!}T$!sG'3f!#7@&R8S29f2f1f0O3f1n20010!s#$12!s-%0!~z'<1b!vx$<i2=1!#3+$=!t]&25Q28!}N-<!s+$=f0f3Q1@Q1m!{Q$Q!{Y,R_S2:!yK&!{R%Q1r!y^,tQ!{>$Q1vQ!{4$Q!za&!v5$;g00S=S2<!s<'@O2S2=O4Q1~O7Q20Q2!w#%!wc%!s2%4!}`'!sS$>f!wo%6O3i2>2H!s4%>S2?!tz3Q!tuP!tj%dS2@!tj'!#5]'2A!toDe!td+5O6!zz&24Q1V!}@$TKS2B!sz$Q!{A'IQ1ZQ1MQ1NQ!#<=/`!y^/!tR/CO1O1!#:e'2B!#;Y,4!#;\4Q1QO2!#;Z1O2S2D!s:$S2EO2!sg$GQ1If0!so32C!sc&!||%012<g00Tg!u3$!tE&O1S2FQ2FQ2E!tD-R!tD+i!sS%!#6J%2!s:$!ut%!#<p$O!s\$KQ1X!#<v'g00UDS2GQ!s%+!#AN%2!t<$IO1S2J!v+%KO!#7`'!y+$LO2Q!s;%!#3@'4f0!uc&M!to-Of1!w$1!sH$N!#>^2!tl&f0!s|%!t-8!u:-KQ2M!w/,!sZ4FO2Q!t2<Q1Of!z+0O!tBK!s5-f1!tC8!taBM!#@[,UiS2P!t,<0!#EE&!s%kE!{5$!s$PS2QO1S2!yy$!t[$!s6%SO1S2TO2Q!s@-!s%~7Q2S!tzE!s$CS2U!we1RO2Q!u<,2UO2g00VJS2V!#3T&UQ12O3S2WO1S2X!y$'!x}=!sx5!t><S2Y!sg$TQ2Ug00VcS2ZQ2Y!s[$O2Q14!s3,O3!~0'9!s;'!#7E%2UO2S2[Q!#:l,!tm<2!tmR\!t+&]!t<%2]!t\&!tZ%g00W@S2^Q!sN&!sI$U!#9i%_!t_$!s7%!t_=3!t_R`!t_&aO2Q11Q2a!t<$!t_/gS2bQ!sN&Q2W!x4'Z!tQ<4!tQRc!sG&!wY+g00XMS2dQ!sA'!tD+!uo>5!tDRe!t%&e!xw,ZQ!s<'!t9A6!t9P!sx+!#4D/Of7!#Ky,!sX7!|%6Of8!s[<S2f!{a+!uA$f!yq&Q14!s3,!{\0!s;%Q!{Q<Of9!t=>g!yP&h!zf&h!t1&!t/'^Q!sI&Q!zy<Of:!t/>i!t/&j!zY&j!zY0Q2bQ!sI&!zT:Of;!t+>k!z43Q2dQ!s<'!z/9Of<!sw>l!sa&l!yg0l!yg9Of=!xmB!yG&!sR$>!sR9!#6P'T!#6P%mO1S2n!u1'!sa$?!sa2S2o!y='T!to$o!ss$!y=&!s3'!y=0!s;%!#5s&TO2S2p!yH1!t8$@!t84q!sT&r!y8&r!t+&!y8-q!t&+!u;%2S2s!yC'T!t&,A!t&4t!t&&u!y3&u!y35!sI%Q2m!y3-!st$B!st4v!tU&!x{1v!sg2!t]+C!sg4w!sQ&w!xk0!s<&!sa/D!x98!x[,!#3p0E!y19!#3p6!xe/!sk1F!skFS2x!y,1x!wr&!y,$!s3'!y,0!s;%Q!xz6!tM1G!tMHy!x>&z!x|&z!tA&!yB-!sI%Q!y76!t?1H!t?H{!t?&|!yW&|!yW5{!xn2!yW&!t<1I!t<H}!xV&!yw1}!t/2!uE8J!t/H~!sG&~!z?0!s<&!t%;K!t%F!sh+!#:],fL!s_8!#:P3fM!sN2S30!y}'UQ2ZQ30!s`$!y}%!s3+!y}/!s;&!#:C:fN!t041!sW$S3!#^X%3!tk%!y`/!sI&!#:6:fO!sz43!sz&4!yC%34!yC4!sI&!#:%7fP!sw45!w1&!x~0!s<'!#9t6fQ!sj46!sT%36!xa/!s<'!sd2R!xX9!#3}%fS!sE/!#3P+fT!t9&7!~{037!sP$!w|&!s3'!w|0!s;%!~{5fU!sx&8!sG$S39!wl&9!sl&!wl-!sI%!~N5fV!sj&:!sj&;!w\&;!w\5!sI%!}y2fW!sg&<!sD%!wL2<!sZ2!tC%X!sZ&=!sD%3=!w<0!s<&!sT+Y!vo-10f5Q1iQ1jQ!#fZ$!v[&2peS3>O1!vA+f0!v'$f0!sH&f=!s]1!|8%2[eS3?!s]/8!s]%8!sH&fEQ!s}1@!sF%@!s}'M!sF2H!sF%H!sF'UQ!t-1!#le$fP!t-']!sF2X!sF%X!~&+!#Y%$!#ph,dQ1!tS$!#WV+S3!s7$GQ10f`Q3@O3S3AeQ3A!#l=&!s^$e!s^4!#lL,!sH$f!sH6!#j,-!sK$g!sK4!#l0,0!#lq2!sY$h!#Z-$3!#>j,S3C!#m-@!t@$3CO!#n_3g!tP$feO3Q!#l~'3B!zg,P!t=&!#CY+1@!zT$O1!vA&i!}7&1@Q2Zfi!#lh'4!s2&S3D!}80!s=$!yT%g00Y3O2Q2>eO3!}E,3D!vI%3D!ss&g00YYg00Z5fj!sz&EeQ3Ef0!uY$af6f0f1O2!#eK&a!um0!vT%m!w/2S3F!v+&12=f7!#o#-3F!wq8n!wq<!v5$!s%Kg00[]S3GQ1ng00\=S3Hg00\iS3I!sD%]RS3J!s1%^;S3K!s]$!#;?&S3Lg00^\S3M!sI%_ES3NQ!s%Ig00_dS3OO1O1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O2S3]O3S3^Q!u-$Q!u%$Q3LQ!tg$Q3[O2S3_O3!sE'!s<%ZO2S3`!sY:XO2S3aO3S3b!s\1VO2S3c!s4'UO2S3dO3!s$%S3eO3Q3H!sD'OO2S3f!s7$!t38!v%%\O1S3gO1S3hO2S3iO3S3j!sX:gO2S3k!u@,!sE+`O3S3l!ty1WO2S3m!s:1TO2S3n!t+:QO2S3oO3!s6'PO2S3p!uT'O3!uS&!sv/NQ3hO1S3qO2S3r!sB'i!s/']!s/'_!s/'`Q3b!svAO!yr%sQ3fO3S3t!sJ$f!sP7!s%%qO1S3uO1S3vO1S3wO2S3x!sR1vO2S3y!tl-e!tM%g00`CS3z!s@'f!s/%g00`oS3{!s1%aXS3|Q1!#9e$S3}Q3sO3S3~!t''SO2S40!su&bAS4!}F&!s$,Q!|p$!u8-!v>+!zp+d!s/&4!u&+RO2S42!vG6!sc+k!s/'a!x8-c!sXH!wU/!vG/YO2!sr-mO!xi9!xV5!sv+!|<+!sk+d!zl+42Q3o!sy:o!s/'pQ3t!sB+!|J8xO3S4!{h5yO3S44!uE1uO2!s7'!|`+]Q3_O3S45!tT0!t8/fQ3p!tO<!#5Y'!$1<&O2!zP4!s%/wO1S46O1O1S47O1S48O1S49O1S4:O1S4;O2S4<!#4J149O2S4=!s:'{!s+$!zB$1?O2S4>!sN'8O2S4?!sd37O2S4@!s:16O2S4A!v\$!wE6f!vV1NQ4;O1S4BO2S4C!w134=!#4/4!tS/!s:+A!s:,]Q3l!xi94<!tw1:O2S4D!sC'AQ44!sX<!sM,!uc'!y-6rO3S4EQ!x^,!uo0!vy/>!#t1+O2S4F!xu&!sO%s!sX04>Q3fO3!s4'FQ3nO!ye;!#8C64BO1S4GO1S4HO2S4I!v\5!v,&GO2S4J!v{6DO3S4K!uw4A!sO'!#5Y'yQ4E!wA/!tq'g00bmg00cYQ10Q17!#w#,4Lg00d:!se$!{W$!#Hp$8!{e'>Q!#w\-!s%iJO1!s$Z2O4O!#9@7!w1%HO!uI$MO1S4NO2S4O!sO04MO2S4P!v^'J!s/'K!w84@!wL,xQ3y!vp1z!yh1}!y6&!s:/!y|'17!s%~!s%~7Q4LO1S4Q!wXD!s$~O2Q3s!vx3}Q42O3!xn:NO1S4R!sb'!|s8RO!se,4CQ4<!xJ0!#=g$!#4-,!yW'!yL,I!yU4CQ4K!y68!#6i'~!s/'p!yK-a!tD2O3!#?32!s$7!$/1&!s_$!$11+d[S4S!t\$!s+4!$9|$?O2f7!$/^&O4f3!s>&;O2O4f2!sR09O2f5!s2&=!}&$4f1!sz68O2f4!s2&<!sn$?!sF0:O2f6!s2&>!sn%O4Q!$;M+e9S4T!$1/7!s=:!$1]AQ2@Q!$39'g00e]S4UQ1u!$2?DQ2@Q!$<:%!v/$!sh$O8Q!se'!t^W!sv&:O2S4VQ1}!s7&2I!t/+!t,Bg00f?S4W!v%[!t>%4QO2S4X!tA'!s^@4XQ!$7#'2TO2S4Y!v&'!t{C!u:>cS4Z!u:U4YQ1}Q2;!tO'6S4[Q!x=Gg00gGS4\!sk$V!uD'RO2S4]O3Q1}Q!sB%!$A5$4Y!wo'7Q2HO1!~}$4XO3!xsL!s=;!ujV!tz&UO2S4^!uu4_!uuLjS4`!x>&!uj8^!zJ'GQ4L!uj&!u|,GQ1!$Q-'4a!#AX$b!v/O!zpb19O2S4c!zpIcQ2<Q!zedQ!yrJ!ve&!s+&b!$>N&!#Xu&O3Q!yz@2GQ!vo%O3Q4c!vq~!vq34LO2S4d!vqId!vq~!vq=!zo%VQ2A!vdF19!vd'd!zW~!zW4!{}&2S4e!viIe!vi$^!vid!~YI!vc'd!~TBH!vY%e!vY~!vY-z!vIH1z!vI~!vI=c!vIA4a!#5r$z!vI7!uFC1}Q!y>+O8!s$;!$JX:!$RN$i2?4__x!#h2$?i2@4__x!$By$@i2A4__x!sP%Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__x7!s4$Di2E4__x8!s4$Ei2F4__x9!s4$Fi2G5__x1!#l=$Gi2H!s5$!$T+$Hi2I!s5$!t]%Ii2J!s5$!t^%Ji2K!s5$!t_%Ki2L!s5$!t`%L!v3$!s%M!#m+%f?!#id+GQ10f7f>!#k{,f<!#px$<!#sI'mg00hMS4!$\z%S4g!#wc+:!#t2$!#w`&f@O2S4hf>!#m?-WQ!sa,i!#}T'f?!#?$%j!#}D'!sd%kf=!sd,S4l!th,7!th%!#xh'!tW-Q1Kf?!$#<21KQ4hf9!tZ/!sq';O2S4mQ1^f;!st4!$4+$4h!tV/!s`,:!tS%:!#t7&!uI+!u?%4kf<!s]1!t5+!sV&l!w=&=f>!sM'!s+n125!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Lf0Q14fo!#qj$4n!#p]+4n!#pV-fBfIfAfPfHfWfkf^fVfefOf]fdf7f:f@fGfNf>fUf=f\f<fcf;fjOL!$T{$i2M7!$[<$!}k%Mi2N!s7&!$[d$Ni2O2z!$\X$O!#w}&fYO3ei2P3H!s]&Pi2Q3H!sY&Qi2R3H3!$V,$Ri2S!sw&!s7%S!s}%!t<'T5heq_y!s5$Ti2U2H!sk%Ui2V2H6!s2$Vi2W3H1!s?%Wi2X3H1!s@%Xi2Y3H2!s@%Yi2Z3H2!s@%Zi2[2r!$^P$[i2\2q!s2%\i2]3H29!s3$]i2^3H28!s3$^i2_3H27!s3$_!sk'`3H25!s3$`i2a2r!#5+$ai2b2q!s2%bi2c3H2!t,%ci2d3H!#5R%di2e3H!#5e%e!tr'f3H2!v%%fi2g2r!sE%gi2h2q!s2%hi2i3H1!tr%ii2j3H1!tr%ji2k3H1!tr%k!s+$Xi2l3H1!tr%li2m2r!v,%mi2n2q!s2%ni2o3H1!tr%oi2p3H1!tr%pi2q3H1!tG%q!s+$Wi2r3H1!tr%ri2s2r!s2%si2t2q!s2%ti2u2H!tq%ui2v2H!tp%vi2w2H!to%w!s+$Vi2x2H!tn%xi2y1r!s1$yi2z1!t?%zi2{2H!tk%{i2|2H!tj%|i2}2H!ti%}!s+$U!s+$>!$Zc&OO2g00hjS4o!$u>%!s:$O6Q1WQ!s:+f0!s9%Y!s9,Q1XO2O6i2~1!z9%~O8!$[i%2DO2S4pg00j[Q2DO1!$^+%IQ4pQ1SO3eQ1\f0O6!tY'Bg00lE!$d7%2?O3O6g00lnQ1H!$\d&CO!#|u$mXQ1CO1O6!$c<%30<CEIL_RANGE_!z2$30i315mwordpB0131o").
Qed.

Lemma lor_range64 a b : 0 <= a < 2^64 -> 0 <= b < 2^64 -> 0 <= Z.lor a b < 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. apply (zr_lor a b); unfold inr64; lia. Qed.

Lemma land_range64 a b : 0 <= a < 2^64 -> 0 <= b -> 0 <= Z.land a b < 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. apply (zr_land_l a b); unfold inr64; lia. Qed.

(* [comment removed for export] *)
Lemma sxv_testbit_lo v i : 0 <= v < 2^32 -> 0 <= i < 32 -> Z.testbit (sxv v) i = Z.testbit v i.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. rewrite <- (Z.mod_pow2_bits_low (sxv v) 32 i) by lia. rewrite sxv_mod32. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

Lemma sxv_cases v : 0 <= v < 2^32 -> (v < 2^31 /\ sxv v = v) \/ (2^31 <= v /\ sxv v = v + 2^64 - 2^32).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. unfold sxv. rewrite swrap32_eq'.
  destruct (Z.lt_ge_cases v (2^31)); [left|right]; split; auto; pow_lits; Z.div_mod_to_equations; nia.
Qed.

(* [comment removed for export] *)
Lemma free_assert_ok freed avail idx :
  0 <= freed < 2^32 -> 0 <= avail < 2^32 -> 0 <= idx < 32 ->
  Z.testbit freed idx = false -> Z.testbit avail idx = false ->
  Z.land (sxv (2^idx)) (Z.lor (sxv freed) (sxv avail)) = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HF HA HI TF TA.
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.lor_spec, Z.bits_0.
  destruct (Z.lt_ge_cases n 64).
  2:{ rewrite (Z.bits_above_log2 (sxv (2^idx))); [reflexivity| apply sxv_range |].
      pose proof (sxv_range (2^idx)). destruct (Z.eq_dec (sxv (2^idx)) 0) as [->|]. cbn; lia.
      apply (Z.lt_le_trans _ 64); [apply Z.log2_lt_pow2; lia | lia]. }
  destruct (Z.lt_ge_cases idx 31).
  - rewrite (sxv_small (2^idx)) by (split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
    rewrite Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec idx n); [|reflexivity]. subst n. cbn.
    rewrite !sxv_testbit_lo by lia. rewrite TF, TA. reflexivity.
  - assert (idx = 31) by lia. subst idx.
    (* [comment removed for export] *)
    assert (Hlt : forall v, 0 <= v < 2^32 -> Z.testbit v 31 = false -> v < 2^31).
    { intros v Hv Hb. destruct (Z.lt_ge_cases v (2^31)); auto.
      exfalso. assert (Z.testbit v 31 = true); [|congruence].
      rewrite Z.testbit_true by lia. replace (v / 2^31) with 1 by (Z.div_mod_to_equations; nia). reflexivity. }
    pose proof (Hlt freed HF TF). pose proof (Hlt avail HA TA).
    rewrite (sxv_small freed), (sxv_small avail) by lia.
    destruct (Z.lt_ge_cases n 31).
    + replace (Z.testbit (sxv (2^31)) n) with false; [reflexivity|].
      symmetry. rewrite sxv_testbit_lo by lia. rewrite Z.pow2_bits_eqb by lia. apply Z.eqb_neq. lia.
    + assert (Lg : forall v, 0 <= v < 2^31 -> Z.testbit v n = false).
      { intros v Hv. destruct (Z.eq_dec v 0) as [->|]. apply Z.bits_0.
        apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ 31); [apply Z.log2_lt_pow2; lia| lia]. }
      rewrite (Lg freed), (Lg avail) by lia. apply andb_false_r.
Qed.

(* [comment removed for export] *)
Lemma sxv_zero v : 0 <= v < 2^32 -> sxv v = 0 <-> v = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. destruct (sxv_cases v H) as [[? ->]|[? ->]]; lia. Qed.

(* [comment removed for export] *)
Lemma add_bit_nocarry v idx : 0 <= v < 2^32 -> 0 <= idx < 32 -> Z.testbit v idx = false ->
  v + 2^idx < 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros Hv Hi Hb.
  assert (HL : Z.land v (2^idx) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec idx n); [subst; rewrite Hb; reflexivity | apply andb_false_r]. }
  rewrite (Z.add_nocarry_lxor _ _ HL).
  assert (0 <= 2^idx < 2^32) by (split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
  apply Z_bounded_by_bits; [lia | apply Z.lxor_nonneg; lia |].
  intros k Hk. rewrite Z.lxor_spec, (Z_testbit_high 32 v k), (Z_testbit_high 32 (2^idx) k) by lia. reflexivity.
Qed.

Lemma sxv_congr v w : v mod 2^32 = w mod 2^32 -> sxv v = sxv w.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros E. unfold sxv. rewrite !swrap32_eq'. f_equal. f_equal. rewrite <- Zplus_mod_idemp_l, E, Zplus_mod_idemp_l. reflexivity. Qed.

Lemma lor_sxv_mod32 f a : 0 <= f < 2^32 -> 0 <= a < 2^32 ->
  (Z.lor (sxv f) (sxv a)) mod 2^32 = Z.lor f a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. rewrite <- zb_land_mask, zb_land_lor_distr_l, !zb_land_mask, !sxv_mod32, !Z.mod_small by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma addw_word x y : Z_to_bv 64 (bv_swrap 32 (x + y)) = wz (sxv (x + y)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity. Qed.

Lemma sxv_eq_iff v w : sxv v = sxv w <-> v mod 2^32 = w mod 2^32.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). split; [| apply sxv_congr]. intros E. rewrite <- (sxv_mod32 v), <- (sxv_mod32 w), E. reflexivity. Qed.

(* [comment removed for export] *)
Lemma free_all_test freed avail idx li :
  0 <= freed < 2^32 -> 0 <= avail < 2^32 -> 0 <= idx <= li -> li < 32 ->
  (sxv (sxv (2^idx) + Z.lor (sxv freed) (sxv avail)) = sxv (2^(li + 1) - 1)
   <-> Z.lor freed avail + 2^idx = 2^(li+1) - 1).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros HF HA HI HL. rewrite sxv_eq_iff.
  rewrite <- Zplus_mod_idemp_r, lor_sxv_mod32, <- Zplus_mod_idemp_l, sxv_mod32 by lia.
  assert (X1 : 0 < 2^idx) by (apply Z.pow_pos_nonneg; lia).
  assert (XY : 2^idx < 2^(li+1)) by (apply Z.pow_lt_mono_r; lia).
  assert (Y32 : 2^(li+1) <= 2^32) by (apply Z.pow_le_mono_r; lia).
  pose proof (Z_lor_range freed avail ltac:(lia) ltac:(lia)).
  assert (HLr : Z.lor freed avail < 2^32).
  { apply Z_bounded_by_bits; [lia | apply Z.lor_nonneg; lia |]. intros k Hk.
    rewrite Z.lor_spec, (Z_testbit_high 32 freed k), (Z_testbit_high 32 avail k) by lia. reflexivity. }
  set (X := 2^idx) in *. set (Y := 2^(li+1)) in *. set (L := Z.lor freed avail) in *.
  clearbody X Y L. rewrite (Z.mod_small X) by lia. mlia.
Qed.

(* [comment removed for export] *)
Lemma le4_congr (a b : word) : bv_unsigned a mod 2^32 = bv_unsigned b mod 2^32 -> le4 a = le4 b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros E. unfold le4. rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned a) 32), <- (Z_to_le_bytes_mod 4 (bv_unsigned b) 32) by (cbn; lia). rewrite E. reflexivity. Qed.

Lemma free_store_val freed idx : 0 <= freed < 2^32 -> 0 <= idx < 32 -> Z.testbit freed idx = false ->
  le4 (wz (sxv (sxv (2^idx) + sxv freed))) = le4 (wz (freed + 2^idx)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. pose proof (add_bit_nocarry freed idx ltac:(lia) ltac:(lia) ltac:(eassumption)).
  assert (0 < 2^idx) by (apply Z.pow_pos_nonneg; lia).
  apply le4_congr. rewrite !wz_unsigned by (first [apply sxv_range | lia]).
  rewrite sxv_mod32, <- Zplus_mod_idemp_r, sxv_mod32, <- Zplus_mod_idemp_l, sxv_mod32, !Z.mod_small by lia. lia.
Qed.

Lemma sllw2_word e : 0 <= e ->
  Z_to_bv 64 (bv_swrap 32 (Z.shiftl 2 (e mod 32))) = wz (sxv (2 ^ (e mod 32 + 1))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. rewrite Z.shiftl_mul_pow2 by (apply Z.mod_pos_bound; lia).
  replace (2 * 2 ^ (e mod 32)) with (2 ^ (e mod 32 + 1)) by (rewrite Z.pow_add_r by (try apply Z.mod_pos_bound; lia); lia).
  unfold wz, sxv. rewrite Z_to_bv_mod64. reflexivity.
Qed.

Lemma addiw_m1_word y : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (wz (sxv y)) + -1)) = wz (sxv (y - 1)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  rewrite wz_unsigned by (apply sxv_range). unfold wz, sxv. rewrite <- (Z_to_bv_mod64 (bv_swrap 32 _)). f_equal.
  rewrite !swrap32_eq'. mlia.
Qed.

Lemma rw_cells_congr segs m A cs cs' :
  cells_bytes cs = cells_bytes cs' -> cells_size cs = cells_size cs' -> cells_wf cs' ->
  rw_cells segs m A cs -> rw_cells segs m A cs'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros EB ES WF [[_ B] W]. split; [split; [exact WF| rewrite <- EB; exact B] | rewrite <- ES; exact W]. Qed.

Lemma le1_neg1 : le1 (Z_to_bv 64 (-1)) = [b8 255].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). cbn. f_equal. apply bv_eq. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End WithCeiling1.
Ltac mem_after_store ::=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB;
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
          footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c');
          let m' := fresh "m" in
          let E := fresh "EQ" m' in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:E;
          clear HB; try rename H' into H
        end
    end
  end.

Section WithCeiling2. Context {CE__ : Ceiling}.
Definition frozen (P : Prop) : Prop := P.

(* [comment removed for export] *)
End WithCeiling2.
Ltac mem_after_store ::=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F ?pc ?fc ?rv (write_to_mem ?m (wa (?A + Z.of_nat ?kn)) ?bs) ?ro) =>
    let c' := cell_of_bytes bs in
    let n := eval cbv in (csize c') in
    lazymatch goal with
    | H : rw_cells segs m A ?cs0 |- _ =>
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          let HB := fresh "HB" in
          pose proof (rw_cells_bound segs m A cs H) as HB; cbn [cells_size csize Nat.add] in HB;
          try lazymatch goal with
          | HI : mem_inv segs m |- _ =>
              apply (mem_inv_store_cbytes segs m (wa (A + Z.of_nat kn)) c') in HI;
              [ | exact I | apply (rw_cells_store_ok segs m A cs kn c0 _ H); [cells_cbv; reflexivity | reflexivity] ]
          end;
          change bs with (cbytes c');
          let H' := fresh "CH" in
          pose proof (rw_cells_write segs m A cs kn c0 c' H ltac:(cells_cbv; reflexivity) ltac:(reflexivity) I) as H';
          clear H;
          cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H';
          transport_chunks segs m (A + Z.of_nat kn)%Z (cbytes c');
          footprint_after_store segs m (A + Z.of_nat kn)%Z (cbytes c');
          let m' := fresh "m" in
          remember (write_to_mem m (wa (A + Z.of_nat kn)) (cbytes c')) as m' eqn:Heqm;
          clear Heqm; clear HB; try clear m; try rename H' into H
        end
    end
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section WithCeiling3. Context {CE__ : Ceiling}.
Lemma wr_at_sub : forall segs m A n A' n',
  wr_at segs m A n -> A <= A' -> A' + n' <= A + n -> wr_at segs m A' n'.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros segs m A n A' n' (H0 & H1 & H) LA LB. split; [lia|]. split; [lia|].
  intros i Hi. replace (A' + i) with (A + (A' - A + i)) by lia. apply H. lia.
Qed.

Lemma rw_cells_prefix : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) -> rw_cells segs m A cs1.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros segs m A cs1 cs2 [[WF B] W].
  apply cells_wf_app in WF. destruct WF as [WF1 WF2].
  rewrite cells_bytes_app in B. apply bytes_at_app in B. destruct B as [B1 _].
  split; [split; [exact WF1 | exact B1] |].
  rewrite cells_size_app in W. eapply wr_at_sub; [exact W | lia | lia].
Qed.

Lemma bytes_at_at : forall segs m a a' bs, bytes_at segs m a bs -> a = a' -> bytes_at segs m a' bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros; subst; assumption. Qed.

Lemma rw_cells_of_bytes : forall segs m A cs,
  cells_wf cs -> bytes_at segs m A (cells_bytes cs) -> wr_at segs m A (Z.of_nat (cells_size cs)) -> rw_cells segs m A cs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros. split; [split|]; assumption. Qed.

(* [comment removed for export] *)
Lemma area_of_slot : forall (a : aptr) k, snd a mod 4096 = 0 -> 0 <= k < 101 ->
  area_of (aadd a (24 + 40 * k)) = a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros [ar ao] k Hm Hk. unfold area_of, aadd. cbn [fst snd] in *. f_equal.
  replace (ao + (24 + 40 * k)) with ((24 + 40 * k) + (ao / 4096) * 4096) by (Z.div_mod_to_equations; nia).
  rewrite Z.mod_add, Z.mod_small by lia. Z.div_mod_to_equations; nia.
Qed.

Lemma page_off_mod : forall b o x, b mod 4096 = 0 -> o mod 4096 = 0 -> 0 <= x < 4096 -> (b + o + x) mod 4096 = x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros b o x Hb Ho Hx.
  replace (b + o + x) with (x + (b / 4096 + o / 4096) * 4096) by (Z.div_mod_to_equations; nia).
  rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
Qed.

Lemma base16_mod : forall b po, b mod 4096 = 0 -> po mod 16 = 0 -> (b + po) mod 16 = 0.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros b po Hb Hp. replace (b + po) with ((b / 4096) * 256 * 16 + (po / 16) * 16) by (Z.div_mod_to_equations; lia).
  rewrite <- Z.mul_add_distr_r, Z.mod_mul. reflexivity. lia.
Qed.

Lemma optr_eqb_refl : forall q : aptr, optr_eqb (Some q) (Some q) = true.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros [qa qb]. unfold optr_eqb, aptr_eqb. cbn. rewrite N.eqb_refl, Z.eqb_refl. reflexivity. Qed.
End WithCeiling3.
