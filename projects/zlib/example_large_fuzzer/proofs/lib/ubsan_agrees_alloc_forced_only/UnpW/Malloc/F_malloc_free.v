(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep SFModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl.
Import ListNotations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_malloc_free () := KReplay.lz_vm "##WqI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t?~lWin;!t?-C56Stdlib6ZArith6BinInt1Z2leK!v4?1C!sD+4Init5Logic8eq_ind_r!s~<6moduloC45stdpp9bitvector;definitions8bv_swrap!tQ>N02!sD=8positive!sKI3!t}=shiftl!v%@2!sd<3powI!vF72eq00I!uz@2bv00!vEA7Z_to_bv!tN=add!u1@3C:!z%q4UnpW!z-&9!s,%Rep2wz!t7~c=F_m!sG&ree3sx!v0>sub!sC=mul!sC<>pow_pos_nonneg!|G>t!xa84True00!s^<:pow!t&'4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&K!yz;1!tY29Datatypes:comparison!tc>7!sL%eK!sm;4list01I!u$5:ZM!s1';!s|%!xd$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr05!sIE2!sIE7!sIE!u,E3Op201K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4find!|b<9pow_add_r!#3-73and!}H>=mod_pos_bound!|:@!woJ5!sMI3!#>/76!#>/$C3!#:F$7tactics<f_equal_help!#<pF1!#41<div_mod!tM83not!#7u<div!vfAneg!vf%!sM+5!ug$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#6qF2K!#8r<1!#D-r3Lib9LiaTuning9zify_don!#7|B!#356!#7|:3!y[D5Psatz06!sOK4!#48=3Pol!{EF!sp&2!u^<3nat!sEC1!u|N2!taK5!sOK7!tLN!txO!v|D2!sGC3!#4&?!sD7!#<x28!w?<6opti!|4%!slD5!sJF!#:tE3!sIE4!#7V75False00!#F_~!#F_0;swrap32_eq'!#31v7ZBridge=!#J}%_mod64!#6H;?!#M9$_mul_pow2!#Kz@;bv_unsigned!u3w6MStateA!t2'_lit_wrap!#LX~!#LX+;wz!uU,!y$~!y$19sxv_range".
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
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#$x>p%1p%2p%3p%4p'2p'3g0000S10g000Np,4CE__O1g002?!s4/3jS11g004FS12f1O2g004dS13Q!sa$5BS14g005bS15g006IS16g006gS17Q!s%-g007LS18O1O1S19O1S1:O1S1;O1S1<O1S1=g0081g008QS1>!s\$!sT&?Q14f2Q1>Q!sP%@O2S1AO2S1BO2S1Cg008oS1DQ1?Q!s`&!sN$EO1O2S1FO2!t{%9LS1Gg009fQ16Q1EO1S1HO1S1Ig00:IS1JQ1HQ15Q!tZ$:oS1Kf0g00;LS1L!t\%2O2!uy$;jS1Mg00=SS1Ng00?AS1OQ!tQ&KQ14f3Q!tv%P!ta$!sb&S1Q!s5,S1R!uV%SO3i201zpB0120Q!vz'?^S1T!sw$!s}%!uh$UO2S1VQ10Q1GQ1IQ!u&-!tG%!s2%f0O2S1WQ!us%!u3'S1XO2S1YO2S1ZQ1SO3!tA/Q1TQ1UQ!vf,!sZ&[!v^$!t>$0f!sL%!tb+P!uL%\!sp'g00@;S1]!u#'g00@cS1^Q12Q1?O2S1_Q11!s4$PO2Q!s?&!sr%4f4!vR&`O2O2pB1000!s+%!sZ'!sh$ag00A?S1bg00A[S1c!sd&5!sd&df1!t]$000i212Ha!ti$1Q1aQ1b!sp'!tA%d!t70!sK$]!ut0Q!t~,!v/,e!u-'[!sc'S1f!tw'!t3%c!sl-!t],!tW7[!tO1g00B?S1gf6Q1@f4O3!sN'!uQ$h!s4'4f7!s9$!sc'f2g00C0S1ig00CJS1jg00D0S1k!vV'!uB$eS1lO1Q1ff5Q!s0%!su'8!su&!wY39!s>&!t7'!zY%DQS1mg00E1S1nO1g00E]S1oQ!s3&F=S1pQ10!#36%F[S1qQ10!sB$G9S1rg00G]S1s!s;'HHS1tg00HgS1uQ1ug00IGS1vg00IgS1w!tD%JRS1x!s1%K5S1y!zT$8O2S1zg00KX!sA%L;S1{!sA$!yD$|!~J$8O1O3O3g00L^S1}Q!sn$Q1|Q1zO3O4g00MES1~O7g00MeQ!th&Q1vO2S!{<$NGf0f2Q!v~$O9S!wo$OYS2!vQ$GQ!s6$P9f0f2O2Q22O3dg00Pe!t4$2f1O3O4S23i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yN$5!};+Q1Tf0!yP$!}C%f0O2O3!yV$5f0!x&,:!x&'1i267__arith!t$$6i276__sat4!s6$7i28!s6%2!s6$8i29!s6%0!s6$9i2:!s6%1!s6$:!sL';!s<%3!s6$;!sr%!#5],A!#5S/24g00Q!#4{%!s@'!uF$0!z5%f0O2S25g00QgS26!z\,2f1O2S27O2S28Q1^Q27f!}T$!sG'3f!#7@&RBS29f2f1f0O3f1n20010!s#$12!s-%0!~z'<1b!vx$<i2=1!#3+$=!t]&25Q28!}N-<!s+$=f0f3Q1@Q1m!{Q$Q!{Y,RiS2:!yK&!{R%Q1r!y^,tQ!{>$Q1vQ!{4$Q!za&!v5$;g00SGS2<!s<'@O2S2=O4Q1~O7Q20Q2!w#%!wc%!s2%4!}`'!sS$>f!wo%6O3i2>2H!s4%>S2?!tz3Q!tuP!tj%nS2@!tj'!#5]'2A!toDe!td+5O6!zz&24Q1V!}@$TUS2B!sz$Q!{A'IQ1ZQ1MQ1NQ!#<=/`!y^/!tR/CO1O1!#:e'2B!#;Y,4!#;\4Q1QO2!#;Z1O2S2D!s:$S2EO2!sg$GQ1If0!so32C!sc&!||%012<g00U!{$%!tE&O1S2FQ2FQ2E!tD-R!tD+i!sS%!#6J%2!s:$!ut%!#<p$O!s\$KQ1X!#<v'g00UNS2GQ!s%+!#AN%2!t<$IO1S2J!v+%KO!#7`'!y+$LO2Q!s;%!#3@'4f0!uc&M!to-Of1!w$1!sH$N!#>^2!tl&f0!s|%!t-8!u:-KQ2M!w/,!sZ4FO2Q!t2<Q1Of!z+0O!tBK!s5-f1!tC8!taBM!#@[,V3S2P!t,<0!#EE&!s%kE!{5$!s$PS2QO1S2!yy$!t[$!s6%SO1S2TO2Q!s@-!s%~7Q2S!tzE!s$CS2U!we1RO2Q!u<,2UO2g00VTS2V!#3T&UQ12O3S2WO1S2X!y$'!x}=!sx5!t><S2Y!sg$TQ2Ug00VmS2ZQ2Y!s[$O2Q14!s3,O3!~0'9!s;'!#7E%2UO2S2[Q!#:l,!tm<2!tmR\!t+&]!t<%2]!t\&!tZ%g00WJS2^Q!sN&!sI$U!#9i%_!t_$!s7%!t_=3!t_R`!t_&aO2Q11Q2a!t<$!t_-X1S2bQ!sN&Q2W!x4'Z!tQ<4!tQRc!sG&!wY+g00XWS2dQ!sA'!tD+!uo>5!tDRe!t%&e!xw,ZQ!s<'!t9A6!t9P!sx+!#4D/Of7!#Ky,!sX7!|%6Of8!s[<S2f!{a+!uA$f!yq&Q14!s3,!{\0!s;%Q!{Q<Of9!t=>g!yP&h!zf&h!t1&!t/'^Q!sI&Q!zy<Of:!t/>i!t/&j!zY&j!zY0Q2bQ!sI&!zT:Of;!t+>k!z43Q2dQ!s<'!z/9Of<!sw>l!sa&l!yg0l!yg9Of=!xmB!yG&!sR$>!sR9!#6P'T!#6P%mO1S2n!u1'!sa$?!sa2S2o!y='T!to$o!ss$!y=&!s3'!y=0!s;%!#5s&TO2S2p!yH1!t8$@!t84q!sT&r!y8&r!t+&!y8-q!t&+!u;%2S2s!yC'T!t&,A!t&4t!t&&u!y3&u!y35!sI%Q2m!y3-!st$B!st4v!tU&!x{1v!sg2!t]+C!sg4w!sQ&w!xk0!s<&!sa/D!x98!x[,!#3p0E!y19!#3p6!xe/!sk1F!skFS2x!y,1x!wr&!y,$!s3'!y,0!s;%Q!xz6!tM1G!tMHy!x>&z!x|&z!tA&!yB-!sI%Q!y76!t?1H!t?H{!t?&|!yW&|!yW5{!xn2!yW&!t<1I!t<H}!xV&!yw1}!t/2!uE8J!t/H~!sG&~!z?0!s<&!t%;K!t%F!sh+!#:],fL!s_8!#:P3fM!sN2S30!y}'UQ2ZQ30!s`$!y}%!s3+!y}/!s;&!#:C:fN!t041!sW$S3!#^X%3!tk%!y`/!sI&!#:6:fO!sz43!sz&4!yC%34!yC4!sI&!#:%7fP!sw45!w1&!x~0!s<'!#9t6fQ!sj46!sT%36!xa/!s<'!sd2R!xX9!#3}%fS!sE/!#3P+fT!t9&7!~{037!sP$!w|&!s3'!w|0!s;%!~{5fU!sx&8!sG$S39!wl&9!sl&!wl-!sI%!~N5fV!sj&:!sj&;!w\&;!w\5!sI%!}y2fW!sg&<!sD%!wL2<!sZ2!tC%X!sZ&=!sD%3=!w<0!s<&!sT+Y!vo-10f5Q1iQ1jQ!#fZ$!v[&2peS3>O1!vA+f0!v'$f0!sH&f=!s]1!|8%2[eS3?!s]/8!s]%8!sH&fEQ!s}1@!sF%@!s}'M!sF2H!sF%H!sF'UQ!t-1!#le$fP!t-']!sF2X!sF%X!~&+!#Y%$!#ph,dQ1!tS$!#WV+S3!s7$GQ10f`Q3@O3S3AeQ3A!#l=&!s^$e!s^4!#lL,!sH$f!sH6!#j,-!sK$g!sK4!#l0,0!#lq2!sY$h!#Z-$3!#>j,S3C!#m-@!t@$3CO!#n_3g!tP$feO3Q!#l~'3B!zg,P!t=&!#CY+1@!zT$O1!vA&i!}7&1@Q2Zfi!#lh'4!s2&S3D!}80!s=$!yT%g00Y=O2Q2>eO3!}E,3D!vI%3D!ss&g00Ycg00Z?fj!sz&EeQ3Ef0!uY$af6f0f1O2!#eK&a!um0!vT%m!w/2S3F!v+&12=f7!#o#-3F!wq8n!wq<!v5$!s%Kg00[gS3GQ1ng00\GS3Hg00]3S3I!sD%]\S3J!s1%^ES3K!s]$!#;?&S3Lg00^fS3M!sI%_OS3NQ!s%Ig00_nS3OO1O1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O2S3]O3S3^Q!u-$Q!u%$Q3LQ!tg$Q3[O2S3_O3!sE'!s<%ZO2S3`!sY:XO2S3aO3S3b!s\1VO2S3c!s4'UO2S3dO3!s$%S3eO3Q3H!sD'OO2S3f!s7$!t38!v%%\O1S3gO1S3hO2S3iO3S3j!sX:gO2S3k!u@,!sE+`O3S3l!ty1WO2S3m!s:1TO2S3n!t+:QO2S3oO3!s6'PO2S3p!uT'O3!uS&!sv/NQ3hO1S3qO2S3r!sB'i!s/']!s/'_!s/'`Q3b!svAO!yr%sQ3fO3S3t!sJ$f!sP7!s%%qO1S3uO1S3vO1S3wO2S3x!sR1vO2S3y!tl-e!tM%g00`MS3z!s@'f!s/%g00a9S3{!s1&bS3|Q1!#9e$S3}Q3sO3S3~!t''SO2S40!su&bKS4!}F&!s$,Q!|p$!u8-!v>+!zp+d!s/&4!u&+RO2S42!vG6!sc+k!s/'a!x8-c!sXH!wU/!vG/YO2!sr-mO!xi9!xV5!sv+!|<+!sk+d!zl+42Q3o!sy:o!s/'pQ3t!sB+!|J8xO3S4!{h5yO3S44!uE1uO2!s7'!|`+]Q3_O3S45!tT0!t8/fQ3p!tO<!#5Y'!$1<&O2!zP4!s%/wO1S46O1O1S47O1S48O1S49O1S4:O1S4;O2S4<!#4J149O2S4=!s:'{!s+$!zB$1?O2S4>!sN'8O2S4?!sd37O2S4@!s:16O2S4A!v\$!wE6f!vV1NQ4;O1S4BO2S4C!w134=!#4/4!tS/!s:+A!s:,]Q3l!xi94<!tw1:O2S4D!sC'AQ44!sX<!sM,!uc'!y-6rO3S4EQ!x^,!uo0!vy/>!#t1+O2S4F!xu&!sO%s!sX04>Q3fO3!s4'FQ3nO!ye;!#8C64BO1S4GO1S4HO2S4I!v\5!v,&GO2S4J!v{6DO3S4K!uw4A!sO'!#5Y'yQ4E!wA/!tq'g00c7g00ccQ10Q17!#w#,4Lg00dD!se$!{W$!#Hp$8!{e'>Q!#w\-!s%iJO1!s$Z2O4O!#9@7!w1%HO!uI$MO1S4NO2S4O!sO04MO2S4P!v^'J!s/'K!w84@!wL,xQ3y!vp1z!yh1}!y6&!s:/!y|'17!s%~!s%~7Q4LO1S4Q!wXD!s$~O2Q3s!vx3}Q42O3!xn:NO1S4R!sb'!|s8RO!se,4CQ4<!xJ0!#=g$!#4-,!yW'!yL,I!yU4CQ4K!y68!#6i'~!s/'p!yK-a!tD2O3!#?32!s$7!$/1&!s_$!$11+deS4S!t\$!s+4!$9|$?O2f7!$/^&O4f3!s>&;O2O4f2!sR09O2f5!s2&=!}&$4f1!sz68O2f4!s2&<!sn$?!sF0:O2f6!s2&>!sn%O4Q!$;M+eCS4T!$1/7!s=:!$1]AQ2@Q!$39'g00egS4UQ1u!$2?DQ2@Q!$<:%!v/$!sh$O8Q!se'!t^W!sv&:O2S4VQ1}!s7&2I!t/+!t,Bg00fIS4W!v%[!t>%4QO2S4X!tA'!s^@4XQ!$7#'2TO2S4Y!v&'!t{C!u:>mS4Z!u:U4YQ1}Q2;!tO'6S4[Q!x=Gg00gQS4\!sk$V!uD'RO2S4]O3Q1}Q!sB%!$A5$4Y!wo'7Q2HO1!~}$4XO3!xsL!s=;!ujV!tz&UO2S4^!uu4_!uuKh4S4`!x>&!uj8^!zJ'GQ4L!uj&!u|,GQ1!$Q-'4a!#AX$b!v/O!zpb19O2S4c!zpIcQ2<Q!zedQ!yrJ!ve&!s+&b!$>N&!#Xu&O3Q!yz@2GQ!vo%O3Q4c!vq~!vq34LO2S4d!vqId!vq~!vq=!zo%VQ2A!vdF19!vd'd!zW~!zW4!{}&2S4e!viIe!vi$^!vid!~YI!vc'd!~TBH!vY%e!vY~!vY-z!vIH1z!vI~!vI=c!vIA4a!#5r$z!vI7!uFC1}Q!y>+O8!s$;!$JX:!$RN$i2?4__x!#h2$?i2@4__x!$By$@i2A4__x!sP%Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__x7!s4$Di2E4__x8!s4$Ei2F4__x9!s4$Fi2G5__x1!#l=$Gi2H!s5$!$T+$Hi2I!s5$!t]%Ii2J!s5$!t^%Ji2K!s5$!t_%Ki2L!s5$!t`%L!v3$!s%M!#m+%f?!#id+GQ10f7f>!#k{,f<!#px$<!#sI'mg00hWS4!$\z%S4g!#wc+:!#t2$!#w`&f@O2S4hf>!#m?-WQ!sa,i!#}T'f?!#?$%j!#}D'!sd%kf=!sd,S4l!th,7!th%!#xh'!tW-Q1Kf?!$#<21KQ4hf9!tZ/!sq';O2S4mQ1^f;!st4!$4+$4h!tV/!s`,:!tS%:!#t7&!uI+!u?%4kf<!s]1!t5+!sV&l!w=&=f>!sM'!s+n125!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Lf0Q14fo!#qj$4n!#p]+4n!#pV-fBfIfAfPfHfWfkf^fVfefOf]fdf7f:f@fGfNf>fUf=f\f<fcf;fjOL!$T{$i2M7!$[<$!}k%Mi2N!s7&!$[d$Ni2O2z!$\X$O!#w}&fYO3ei2P3H!s]&Pi2Q3H!sY&Qi2R3H3!$V,$Ri2S!sw&!s7%S!s}%!t<'T5heq_y!s5$Ti2U2H!sk%Ui2V2H6!s2$Vi2W3H1!s?%Wi2X3H1!s@%Xi2Y3H2!s@%Yi2Z3H2!s@%Zi2[2r!$^P$[i2\2q!s2%\i2]3H29!s3$]i2^3H28!s3$^i2_3H27!s3$_!sk'`3H25!s3$`i2a2r!#5+$ai2b2q!s2%bi2c3H2!t,%ci2d3H!#5R%di2e3H!#5e%e!tr'f3H2!v%%fi2g2r!sE%gi2h2q!s2%hi2i3H1!tr%ii2j3H1!tr%ji2k3H1!tr%k!s+$Xi2l3H1!tr%li2m2r!v,%mi2n2q!s2%ni2o3H1!tr%oi2p3H1!tr%pi2q3H1!tG%q!s+$Wi2r3H1!tr%ri2s2r!s2%si2t2q!s2%ti2u2H!tq%ui2v2H!tp%vi2w2H!to%w!s+$Vi2x2H!tn%xi2y1r!s1$yi2z1!t?%zi2{2H!tk%{i2|2H!tj%|i2}2H!ti%}!s+$U!s+$>!$Zc&OO2g00i4S4o!$u>%!s:$O6Q1WQ!s:+f0!s9%Y!s9,Q1XO2O6i2~1!z9%~O8!$[i%2DO2S4pg00jjQ2DO1!$^+%IQ4pQ1SO3eQ1\f0O6!tY'Bg00l!$pV$AQ2?O3O6g00m=Q1H!$\d&CO!#|u$mgQ1CO1O6!$c<%30<CEIL_RANGE_!z2$30i315mwordpB0131o").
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
Proof. ltac2:(KReplay.run1z (kr_t_F_malloc_free ()) [] "#%L+p%1p%2p%3p%4p%5p'2g0000S10g000Np,4CE__O1g002?!s4/4dS11Q!sM$=SS12f1O!s5&9LS13g009fg006IS14g006gS15Q!s%1g007LS16O1O1S17O1S18!s2%9O1S1:O1S1;O1S1<g00:IS1=Q1;g005bS1>Q14Q!sN%?g00:oS1@f0g00;LS1AQ!s{$2O2O2g00;jS1BQ12g00?AS1Cf2g008QS1D!sN&S1EO1O1O3i201zpB0120g00TUQ1<Q!tD+BS1FQ1>Q1?Q1@Q!s2'f!sf$Gg008oS1HQ1D!uS$!uK&I!s6$:!t3%JO2Q!tj+S1KO2S1LQ1JO2S1MO2!t;$3Q1<f0!tC%!t2+Q1EO2!sO&NO2O3i211b!tv$1g00U1Q10!ty+O1S1OQ1OQ1M!sg-Cf1Q!uf-PO2S1Q!sy$g00C0S1R!sj%pB1000Q1OO2Q!xN$Q1C!sm$@Q1KQ1HQ!uI$g00UNS1SQ!s%,!ug&T!s,%U!t5%VO2!sZ+!wt$O2S1WO2Q!s@%0!uf$0Q1Ff0!uU&XQ1NO3!wI%!tO2f1!s]&!sg7!tu-@Q1X!w-,!sZ4!wL$!t2;Q1P!t3L!s5,f!t4:!tRAX!tR'g00V3S1Y!t,<1!yl'!s%k:!{U$!s$LS1ZO1S1[O1S1\O1S1]O2!ta'!s6$^O1S1_O2Q!s@/!s%~Q!t@%`!u1E!s$;S1aO1S1bO1S1cO1S1d!ww1!u>$!uH,d!|6$VTS1e!x|'dg004FS1fO3S1gO1S1h!sA'!y<=!s}5!tC<S1iQ1@g00?^S1j!t>%VmS1kQ1i!s`$O2!s~$!s3'O3!}r%g00RBS1l!s@'g00@cS1mQ1f!s6$S1ng00QgS1og003jS1p!sA$!{D=3!u-Rq!t6&rO2Q1mQ1r!tp&!tn+WJS1sQ!sN&!sI$dQ1fO2S1tQ1o!s7'!t_=4!t_Ru!t_&vO2Q1pQ1v!t<$!t_-X1S1wQ!sN&Q1g!x7'k!tQ<5!tQRx!sG&f!wm-XWS1yQ!sA+g!#3nD6!tDRz!sG&z!tD'!uI$!s<'!t9@7!t9P!sx,!#4t-Cf8!#9k+!sX9!|B5Cf9!s[<S1{!sJ$j!y7$kQ1{!yq&!sc$!s3'!uc,l!s;'Q1n!yp$!{Q5Cf:!t=>|!yP&}O!zf%}!t1&!t/'sQ!sI&Q!zy<Cf;!t/>~!t/%20O!zY$20!zY0Q1wQ!sI&!zT:Cf<!t+=21!z43Q1yQ!s<+!z/8Cf=!sw>!w}&2!w&-kQ22!yg9Cf>!sq2S23!yJ:!sU$?!tH9!#6q'_!u@$S24O1S25!s<'!sa$@!t846!y@'_!tr$6!ss$O!y@$!s3+!y@/!s;&Q!#6$%_O2S27!yK1!t8$A!t848!sT&9!sd%29!t+&!y;,!sI&!t&$!u;$2S2:!yF'_!t&,B!t&4;!t&&<O!y6%<!y64!sI&Q24!y6-!st$C!st4=!tU&!x~1=!sg3!t]'D!sg4>!sQ&>!xn0!s<&!sa/E!x99!x[+!#3s0F!z#2!#3s<!xe0!sk1G!skFS2?!y,1?!wr&!y,$!s3'!y,0!s;%Q!xz6!tM1H!tMH@!x>&AO!yB%A!tA&!yB-!sI%Q!y76!t?1I!t?HB!t?&CO!yW%C!yW5B!xn3k!t<6J!t<HD!sG&!yw1D!t/3!uE7K!t/HE!sq&E!z?0!s<&!t%;L!t%F!sh,!#:`+fM!s_9!#:S2fN!sN2S2F!y}'d!to$F!s`$O!y}%!s3'!y}0!s;%!#:F:fO!t04G!sW$S2HO!y`%H!s|&!y`-!sI%!#:9:fP!sz4I!sz&JO!yC%J!yC5!sI%!#:+7fQ!sw4K!sT&!x~1K!sj3!tc-R!sj4L!sT%2L!xa0!s<&!sd2S!ww9!#3}%fT!sE-!#3P,fU!t9&M!~{1M!sP$O!w|%!s3'!w|0!s;%!~{5fV!sx&N!sG$S2OO!wl%O!sl&!wl-!sI%!~N5fW!sj&P!sj&Q!w\&Q!w\5!sI%!}y2fX!sg&R!v/&!wL1R!sZ3!tC$Y!sZ&S!sD&S!w<0!s<&!sT+Z!w6/0f5Q1Rg00CJS2Tg00D0S2U!#<<&!vE$eS2VO1!vK+f0!v5$f0!sH&f=Q1RQ2TQ!s]&!|B&neS2W!s]/8!s]%8!sH&fEQ!s}1@!sF%@!s}'M!sF2!|B%fH!sF'UQ!t-1P!sF%P!t-']!sF2X!sF%X!tp+0!s%Gg00[gS2Xg00E1S2Yg00\GS2Zg00]3S2[!sI%^fS2\!s1%_OS2]Q!s%Ug00_nS2^O1O1S2_O1S2`O1S2aO1S2bO1S2cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO2S2pQ!t~$Q!ty$Q2mO2S2q!s:1fO2S2rg00]\S2s!uS&ES2t!v+$!#6{&S2u!sW'dO2S2vO3S2wO3O3O3Q2Z!sB'^O2S2xg00c7S2yg00ccS2z!sp$!#\k$g00dDS2{!sT$!t1%!~Y$6!s4'D!sP$5!s%~15Q!#^Q/!s%eUO1!s$QS2|!s,%}O1S2~O1!s$]S30O1S3!s4%2O4!wU&!xP/!z,%oO1S32O1S33O2S34!sJ's!s+$uQ2qO3S35!s=4!sj%jO2S36O3S37!t'1cO2S38!sV4aO2S39!y6%!y:+xQ2yQ!x},!#eV'3:Q!y$0_O2S3;!y'3!vK$3<O1S3=O2S3>O4O3S3?!uf933O1S3@O1S3AO2S3B!sJ032O2S3C!s:'!{y'!uS,!uE2gO2S3DO3S3E!sH'vQ38!uV,O3g00`MS3FQ!#3$&a9S3G!s1&bS3H!uQ,IQ2xO3S3J!tE'G!s+$!sH%dO2S3K!uB-^!}6$3LO3S3M!tn:]Q3AO1S3NO2S3OO3S3P!sP33!vL$Q!sg:nO2S3RO3S3S!vk1lO2S3T!s:1kO2S3U!u3'D!ss4eO2S3V!v;/!vA+bKS3W!#9\$Z!tp4BO3S3X!v36!x_%YQ3CO3!sE1YQ3R!s:5!{2%!t/'36!u51hO2S3[Q3D!tj/!z_63:O1S3\!zZ1DQ1`!#Ed$!z\1!zW%]!};A3NO1S3^O1S3!xw$`!uy1!#6q&3<!xa%a!v1$!sJ03a!u{/!#8-'!}n+!uy,!tE%iO2S3bO3!se-!um0!uo,!#3;7]Q3_O1S3cO1S3dO1S3!xJ$f!x%3!|d&!zz$gO3S3h!tp32qQ3TO3S3iO3S3j!tH+!tB13eO1S3!yv$l!uH'!vC'3O!v,$O3S3m!sc/3L!|O1DQ2}!v^%n!|v&oO3S3p!xP45!xP&q!xP&3>!xC-AQ15!s%~1SQ1\!#8$@!s$CS3r!s/$!z-2!v&21[!v&%sQ3L!|73s!x{$!s^:S!s%y!uq%!#8F%tO1S3uO1!s$\2S3vQ3[!u;3vQ36!uc5!{@3kO1S3wO1S3xO1S3yO2S3z!vB6`!|M+!y2,!vt$Q3O!|ZH!~J${!|B9!tZ&yO!v/$|O2S3}O3S3~Q3mO3S40!s|+!#9Q&!uG-x!t|,{!x59!y:$2Q3U!xV;2|!sG%TO3!xq~!xq/2~O1S4!xJE!s$=2Q3R!w;-!#9G$!s$%!{n4!#<8&3xO2S42O!#6M0!~K0c!t''l!sL<c!z2$43!s{'cO2S44!vz3K!#7J%!sc$43!t|1!to6xO3S45!u-:wO2S46!t16f!wx,KQ3g!v,,F!xX915!s%~15!#;H$47!x+D!s$@S48!w%%9!v5&:!uC1YQ3{!v&3IQ2v!#4u;5!s%~15Q!t}$!s$`S4;!z4$2r!xR6bO3S4<!uQ<!sa$!}u+40!#4:/!{}+3!|,,!|/83O!{V243!#?K-4<!s=-D!{-6!#>L344O3S4=!sF'R!s/'TQ3U!ze<Y!#:?/o!sC049!xe$S4>!t9'!#6:$`O2S4?!v=:bO1S4@O2S4A!sV'bO2S4B!w-249Q3VO3!wG$!v]=3!v[2!#JZ4!#E<&!#JA+w!s8'9Q4?!t'1!us+!#Iz'!#IQ&!#Hq'!#HX+!#T`'!#GP'!#7u,[!sC'rQ!#HB4!u<'!u4&XQ2Y!u:-b!s/'{!wB$O!#:^3!#P4+p!tQ3!zm/V!th-8O3S4C!tN+2!#O]47O1S4D!#G|0IO2S4E!#B]/!#Gr7!#EF1!xL$F!z|22uQ2p!s:53TO3S4G!ur32r!s/&4CQ4B!vZ0!#B1;5!s%~1!#WDs!s%$3!#ECYS4HO1S4I!sPE!s$D2!#@>-!#<G2SQ1ZO1S4J!#8L$K!#Lh44K!#Oe5!wY'!s^'L!xi54KQ2q!~Q3L!|Q%!s4,6!|F2!#CO73^O2S4!}_+!#VQ&4!~'+RQ4G!si;!#5='!#>n-P!sr3!#TO13a!#R>/Z!s=-U!u$9!|x'!#YJ2DQ4IO1S4N!#Qq25Q4H!wf%!|z:3lO3S4O!uc'!#7}'`!u;34F!#Vc$4P!tc2!#894!xx-!#7z'!#7o2IQ3DO3S4!#5f'lQ3f!ug-!#7G&!#A#84NO2S4R!t80!t/'4!w4+V!xq'RQ3[!t&3!#;~/!#8K/BQ3j!#3#/!v<'!#8e5VQ2v!v-/!#Q?4!#5c'!#5X%u!wO1!w8,!yD+!v1+!#<I'!#Z+&!w|,[O3!#X16!vG4!#5#~!#5#,!s+p3q!#3tC!s$4S4S!s,%TO1!s$d!#4z/!vl6S!s+x47O1S4!#h<S!s$,S4V!u3%!#GV<SQ4SO1S4W!#6O$X!#L|=!sJ'YQ4M!sv24X!#E+%!#7%$YQ4F!zH4!#4[-q!#_K3aO!#_K0!#8r$S!v|~!y/i!}r%!uO+!#at04@!#oR~!#oR/!#Sg_1!u@+!#6Z'!#QV2IQ!#Go-z!#4,3fO3S4!#3v'g!s@-`O3S4!#6k2!t77L!s8'!#5E'!#K0&44!sm$!sh0!#56/z!tG-!sX%MQ3i!#5]A3!um$S4\!~;?S!s%{!~6[S4]!s3+2!#`s5!u0/[!sL%S4^!#V=$!sO/4^!#@$$!s4+!w$02!#I>46O1!}l45Q4V!tc%_!{P~!{P13tO1S4!$P3]!#A243~!{63!#\$,!{<,!#A8'B!sU3!#F$$pO!#5J-!#Z6:2~!#9G>!vg$!xD-!#@J+!sl/IO2Q38!}F546Q3l!tT1!#q4%!#4P3!#vo26!~b6!#Z'1n!z,0!#b`1Y!#P1-!v7,zO3S4a!sw'2Q4O!tm4Q!#HE1!#f0+|O1S4bO1S4cO1S4dO2!ug33lQ!#EU&!u-,2x!ti1I!|56I!#\G$3T!vF0!s3$!#U]-!#D4-!#3b'!#C#&2p!#`y'!u:-!tK'44!ye-MO3S4eO3S4f!|l/!#zl-!#4L20!~?94\Q39!~S<5!#M1$1O2!#7V-!#M0'!#b74!#35-5Q!#3b'2S4gQ3g!tJ3g!#>95L!#Nz-!s:+!#TU,!sb+2q!#3v+g!wA+!s$1!v:'!v42IQ4?!sw,}!w%'!yo+M!#kb,!si4!sU+!yU+!#ss'!#9X'[!sp-X!t_@9!s/&2v!s/'!zt$4c!z\,hQ4f!sf;!y&+!{S+4dO1S4hO2S4iO3!sM94bO2S4j!sE+!up+!uA+4!#ZZ&3P!#v6%!tP0!s{%x!ve&!#nu7!$3v04h!#6--!t3'i!s/'j!t<'gQ44!t8+!}9<!#GS1!s%z^!#8;7!s$O!}#19!u;1n!#ao%!s:-4AQ3bO!#pY1]O2!{R$!wI-!#nr-!s$3!y26!}^/!#|I&4e!s/'!w'+!#`4&4G!#Uv1!#bO>!{l,!{c'!#:w'!#X:+!$&t'R!u@2!uD/!#6%1!s0/g00DQQ2YO1O!$+7$E]!s4$g00deS4k!t<$!s+,g00F=S4lQ10f8O2f4Q!s2%<O2O4f2!sQ'!s:$:O2f6g00RiS4mQ10O1O4O4f1!sv/!sQ&9O2f5!s2&=!sq$3!sF0;O2f7Q!sl-O4g00F[!s6$g00eCS4ng00G]S4o!s;'HHS4pg00HgS4qQ4qg00IGS4rg00fIS4sQ!sQ&Q4pQ!sG$Q!sB$G9S4t!sB:IgS4u!u}%L;S4vQ1!$[w$S4wg00SnS4xg00K5S4y!w[$\O2S4z!t{$MES4{O7Q!t&9Q!s}$Q4zg00SGS4|Q!t'&_O2S4}O4Q4{O7O7g00egS4~Q4qO1Q4n!sr9n!u5:fmS50!sY9!td@}g00L^S51Q4w!tY'6S52Q!tW+!se>g00gQS53!sp$!v5$1TO2S54!uY']O2S55O3Q51Q!sM$g00JRS56!tJ%!s[&3uO2O3Q4zO3!tQ'8Q!v#Cs!ucVwQ4x!tB&4DO2S57!t>&!s^A57Q!w|,dO2S58!w|+Q!wwXQ!wrW58Q!wm39!wmKh4S5:!zE%Q!wW0Q!wR%58!v6'`!wR$57!wR~!wR31!$,t%2S5;!wWI;!wW$}!wLd!{MI!vH'3!x{'!xx%!$H6&O3!vq8!{E,q!sJ%;!vq~!vq33:O2S5<!vlI<!vl~!vl=!zM$!#31+D!vlJ18!sJ%<!z_~!z_45!z_+=!vqI=Q4|Q!#3,e!~?I!vk'<!~:A3t!vY%=!vY~!vY46O2S5>!vTI>!vT~!vT=;!vTA17!vT%>!vT8!uFB51Q!yI+O8!s$9g00Me!sm,rO2g00NGf0f2!$[;$O9S5?g00OYS5@O2Q13Q!s6$P9f0f2O2Q5@O3dg00Pe!u#$ff1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x!%/|$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__x9!s4$=i2>5__x10!s5$>i2?!s5$!t\%?i2@!s5$!t]%@i2A!s5$!t^%A!uk$!s%G!$\S&:O2S5AQ1mf:!$]>%S5BQ24g00hWS5C!$_}$S5D!$cN+8!$_u%!$cK%f>O2f<O!$c9,oQ!sx+d!sx%EQ1gQ!ss,F!$iQ'f>!#AP%G!$iA'f?O2S5H!sy/S5I!u$,6!$^U$!$vi'!ti-Q1@f>!$k93!tv'!s~$Jf8!ty-5B!se,23Q1@Q5J!uB3!tD%!$vu$f9!$_s&!u:+!u0%5Hf;!s~/EQ5I!sG%f<f=!s>'!s+h125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$Af0f8f?f7fFf>fMfbfTfLf[fEfSfZf6f=f5fDf4fKf3fRf2fYf1f`OIi2B7__arith!|=$Bi2C2H0!s2$Ci2D2H5!s2$Di2E3H1!s?%Ei2F3H1!s@%Fi2G3H2!s@%Gi2H3H2!s@%Hi2I2r4!s2$Ii2J2q!s2%Ji2K3H28!s3$Ki2L3H27!s3$Li2M3H26!s3$M!sk'N3H2!s`%Ni2O2r3!s2$Oi2P2q!s2%Pi2Q3H2!s3%Qi2R3H22!s3$Ri2S3H21!s3$S!tr'T3H19!s3$Ti2U2r!sR%Ui2V2q!s2%Vi2W3H1!tr%Wi2X3H1!tr%Xi2Y3H1!tr%Y!s+$Fi2Z3H1!tr%Zi2[2r!t?%[i2\2q!s2%\i2]3H1!tr%]i2^3H1!t:%^i2_3H1!sM%_!s+$Ei2`2H!tq%`i2a2r!v~%ai2b2q!s2%bi2c2H!tp%ci2d2H!to%di2e2H!tn%e!s+$Di2f2H!tm%fi2g1r!s1$gi2h1q!s1$hi2i2H!tj%ii2j2H!ti%ji2k2H!th%k!s+$Ci2l1H!s1$lQ1Qg00i4S5K!%Hw%Q1PO2O6Q1GQ!s:+f1!s9%L!s9,Q1KO2O6O8!%EM&LO2g00jjQ1LO1O6!||$!%E4%!%G#,!%Ii%!#Ew'2O2Q1BQ12Q1PO1O1O3eg00m!s\%B!sV&O1!t&$oT!tJ+!s=$g011F!tp/3O6i2m<CEIL_RANGE_!wQ%mi2n1ypB012no").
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
