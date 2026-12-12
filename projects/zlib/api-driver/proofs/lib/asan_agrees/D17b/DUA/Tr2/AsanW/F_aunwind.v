(*                        (                   ,                C3; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/AsanW/F_aunwind.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/AsanW/F_aunwind.v (0 replay
   lines), unchanged: its one code address at an offset is BufferedStackTrace::UnwindFast + 0xc0; the 11-15 offset holds in r2
   (                     that function "equal", 88/88). Same names. Three speed splits (    ) in the UnwindImpl proof: the
   11-15 `do 11 step.` (4.5 s u at load 137), `do 8 step.` after the 64-byte frame (3.6 s u) and `do 12 step.` (2.4 s u) are cut
   into runs of at most 6 steps. *)
(* reloc14 2e13579f7422093d64b87e47b7850839 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_aunwind () := KReplay.lz_vm "##n+C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!vdV3Lib4Step8rw_cellsC<!wQUD17b3DUA3Tr25AsanW4AImg5asegs!w7>Z!vj/!uL24list02I!uJY5Cells4cell00K!sje4C!yp@7Z_to_bv!uDB1!{Na3rngC!t015Logic8eq_ind_r!xpZ8PropExec7v_auipcC56Stdlib6ZArith6BinInt1Z6shiftl!v+A9bv_signedK!}FD1!sqAD!vw&_obligation_!{p3!uz%2eq00!u-<3addK!s];!tRB;bv_un!uG%!|q_F!sk'_!uK'add_r!tKA6!sM%!#3TH4sext!wbEconcat!}N@1!y`db!y`&!{X[!vP$<sf_evtF_stepI!uz:?!s<2>!v2$!sE+=machine_state!#5|[6MState2MS!sgZ5Frame3mkR!tPa6ret_pcK!#8]B2!x1dseg_romK!z:@5Instr5instr02K!zfItree!sSQ1!ufD1C!y6Y:fetch_word!#<Q;4bool!#>z-!sF82!tPZ8is_ecall!tN=prod00I!wPM0I!~=?!u@>!t8$1!#3vADecodeC:d!s-$_any!z'[!~E$ast8sf_congTK!vbY>!~D'result!yF4!#8<$4True!#<ub=!#4@'_acc!#7@H9bvmap_set!vGZ3Mem3sxb!y9<3nat!xF>!sE$2!sEA!|P[=memory_accessI!x/i0!#8=Z!tT%_report!#8=W!#9w-lift!ta&F!v=ZCinterp_eff!vA&es!yLA3Sem4exec!#6yM6!sRHmsiz!#6K>!#4w$1K!tmEcore!sO=!wkQ!#?Tc6v_addiI!u,J0!#6g<list00!{o[ov_read_bytes!#Bg@:bv_extrac!#Bh>N!}KM6BvBase@le!tM%_to_word!uBZ@range_meets_vvar!#7?i3!snj!#@mZ!#O<$6c!wi%!#73\Asext!x0'!w8$!#J:^@!#T,&!yV%at!uT`7cell!skc5csize!v@^2wa!#PV<of_n!to\!vQ$D!#Me6!#3Ob9b_add!#M]$!~aY!#>V&!#85$!#9s_9stepF_gen!#3$+5Lists7ListDef6Forall!{sX!#@`,6acc_in!t|a=rng_acc_litZ'!#B]73and01!y'<2le!#X,75proj!s]=3leb!z#=leb_le!v_C1!#<XM>!#S@?3!#=qD5alu64!t@Haluop!#;fd8alu_addi!u]N8!tCc7v_sltiu!u_N5!}vdalu!tD%!#YMEnd!sKEnot!x?E2w!wh[!#U&%;!#U&$_fol!#\Q_@!#5a&lit_self!{~<7add_0!#ah[!#W2&w1_lit!ylN4C!#KI;fst!sC=snd!#5:`9evtF_done".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.



(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma asan_inited_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem),
  rw_cells asegs m AddrA.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asan10AsanInitedEv) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aunwind ()) [] "#$QJp%1p%2p%3p%4p%5p'2g0000g0018S1!s-$[S11g0029S12Q!s%1g002^S13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%|g003CQ!tq$3oS1:!th$!t`&;O1S1<Q19O2S1=Q10Q11Q!tj%>O1S1?!sf%4TS1@!sD'5O1S1AO1S1BO1pB1000S1Cg0056g006;S1Df0g007LS1E!v'-:Q!tJ&:!vC2!sA1!s/+!tq&FO1!s/%GO1S1H!s4%!s$9S1Ig007jS1Jg008JS1Kg009Ng00:RS1LQ1AQ1E!t$%2S1MO1S1Ng00;8S1OQ1KO1O3S1PO4g00;XfSQ!u60!s%87!tF%Q!t[7R!sfF!s%+:!s+42Q1FO1S1SO1!s$IS1TO3g00<ZS1U!x#%=8Q1LQ18!tX-!t12:!s24!s%+;!t39V!s,%W!s:/XO2S1Yg00>@g00>`S1Z!yB$!s~%!y|$[!sP%\g00?HS1]Q1\!td$!xj2!xg'O1S1^!s/'_O1S1`g00?kS1a!s`$`O2O3S1bO2!sl$S!xA%cO2S1d!ur%@^S1eQ19f0!uzR2Q!y}CfO2S1gO3i201bpB0120S1hQ!w<$!t;%g00A8S1iQ1cQ1XO2O2Q1hg00AUS1j!sL$gO2!tf'iQ1cg00AoS1k!s7$YO2O2O2S1lg00BYQ1XQ1cO2O6Q!uH$Q1lQ1gO3e!s5'd!s5%g00ClS1m!sj%g00DQS1nQ1>!t_%E<!s1$\!w`$SO1S1oQ1b!tS$og00EdS1pO2O5O3O3S1qg00FBQ1YQ1b!tI/qQ1gQ19e!z%$GJS1rQ1DfUg00HUS1s!sM$s!~_$I\S1tg00J]S1ufUfTfSfRfQfPfOfNfM!w\-!}G&vfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7OOf6g00K^S1wfUO1f5g00LcQ19O1S1xf4g00MES1yQ1DO1O7O3i213ms'!wt$1S1zQ1u!t`3fL!tOMf6OOf5Q1Yf4Q1xf3Q!t9&Q1]!w+$E!{7-!#5J1!s8/_!ym/{!z$5|Q1a!sv$|!{V%}g00NM!t3$<!t3$[O1S1~!sL$!s7%{O1O2O3!w|$S20!s:$4O1S21Q!wT$O9S22Q19Q!s+@g00Of!vl%23g00PSS24Q19f6O2Q23O4Q!s5%FO2S25!s8/NO2S26!sr'3!s<&>!s]&S27!sP+RO2S28!tJ1!sV'B!sV+9!s8&JO2S2:!sN3:!sN+;O4S2<!t'+TO2S2=!uU7!sa'D!sa+>!s8&LO2!sK3<!sK+?O4S2@!s=&PO2S2A!s~9@!sY+B!s8&HO2S2C!sN38!sN+DO4S2EO4O4S2FQ1x!wa=!sb'E!sb+G!s8&M!u25=!sK+HO4S2I!s=&QO2S2J!s~9A!sY+K!s8&IO2S2L!sN39!sN+MO4S2NO4S2O!sB&SO2S2P!u4?C!sd+Q!s8%Q1gO2S2R!sO3;!sO+S!xG+OO2S2T!t#9?!sV+U!s8&GO2S2V!sN37!sN+WO4S2XO4!wC%Yf5!#8z3!}a%WO1S2Z!}P+2S2[!~W2O7S2\Q1jQ1@Q1?O1S2]!t<$?Q1}O2S2^O2Q1eQ2]g00Q5S2_Q1DQ1YO2Q2^O3dQ1jg00R7S2`g00RWS2aO2S2b!sZ$`g00S7S2cQ1}O1Q2a!sW%Q1@g00T7S2dg00TWS2eg00UCS2fO2S2gO1S2hQ24Q2gg00UaS2iQ2eQ2fQ20Q21O4O2S2j!tf&hg00VAS2k!t2&jO3dg00W2S2lQ!#Dw&X;S2mQ1sQ1t!zc=!s+%WQ2V!~v&TQ2UO4Q!y',!xe&fKO2Q2SO4S2n!xN+UO2S2oQ2OO4S2p!{tC!#4%$S2qQ26Q27O4S2rQ28Q2<O4S2sQ!~a3!~I'0O2S2tQ2?O4Q2AQ!}4%O4f6Q2[f5Q1xf4!xG,O2i221tpB0122!#;H$f0O5g00YCS2ug00Y_S2vQ1DfUQ1zQ2\!#6i$ZkS2wQ1<!v]$!#7X$!#7P-2!#8k62!s>:!s2+G!#8m,2x!s3/yO!#9522z!#8[$S2{g00[[Q1MO1S2|Q2YO5!{R6:Q!{J1}!{J6~Q1JQ2!#BB%\ZS30O2S31Q2iQ19Q3!#BK'IO2S32g00]9S33g00]XS34O1O4S35Q1Og00^7S36O1O3S37!|H'9O1S38Q1xO2S39Q1Ug00_<S3:g00`DS3;Q1s!uR$3<g00aKS3=!tl'g00bVS3>Q1Dg00caS3?!t[&21O2S3@g00dHg00e4g00e`S3AQ2{!w`6!vh$2O3!sA$o!s8$xO1S3B!sI$oQ3B!vs$3CO5S3Dg00f@S3EQ2Yf5Q!~v&O5O3f3O3O2S3FQ3<Q1eQ3<f0Q2mQ!u:&g00fiS3G!|]'!y@'2{Q2|!zn'!{g/!{48R!{&4S3HO5f6Q2}!{/4Q37!ta%IO3i231m!{9$3Q!#JM&h0S3JQ1gQ1Z!u^$CO2S3KO!t;$!u7$Q3:Q3;Q2dg00i7S3LQ1!sJ$MO1S3N!u^$@g00i`Q1BO1S3O!sW$NO1S3Pg00j@S3QQ1Df4f0Q33Q!x~'R!v5$NQ3GQ3MQ2iQ!t#$Q3E!v401nQ1A!#FI$kES3S!s1&nS3TQ1Ag00lLS3Uf0O1O4O3!#4NBDQ2C!#4N%AQ2BO4!v|$@!#46'VO2S3VQ2sO4S3W!#46B!#5A$S3X!#5D/nO4S3YQ2o!sV1G!w}$HO4Q2JQ2N!w}%O5S3Zf7Q!#I5$2[Q3@O3f6!yb$f5O4Q1JQ!|u-f1!v_,Q1OQ!|W'[O3O2Q2`Q!w7$mLS3\Q1D!w5-3g00nTS3]!w^&^g00o\S3_!s6&`n010!s#$20000S3ai241xi252bsn10112400021112501Q3;Q3M!{B&d!x#'<f1!{P-Q!{K+3LQ1=f1f4i261ci276c_regsi287c_f!s1%94c_pci2:6c_fcsri2;!sM$svn0112600015012712812912:12;!t%+3!sKC9f1f2!sKC?f1f1!sKB38f1f0!sK>f0!}1,f2O3O2i2<<access_valuei2=2m'n200112<00012112612=i2>6resulti2?4acc!wB&>!sK'<12?S3bQ3_Q!#5k,cQ3]!s6/di2@1r!sa%@00031!sj&0Q3IO3!#Qr$!#Qo-Q1iQ1fQ3K!#Qj$!~V/!~>&Q3OQ3PQ!}k>!{-$2}!z{-S3eQ!zY&3a!y[7bQ3cQ3d!twG@Q3OO1S3fQ24Q3Og010dQ1NO1O2Q3f!t~;!#6y%!t}'3e!#5b%!|9%Q!|4$Q32!|5,Q3^Q!{s3!u0Wi2A1o!u5$A!w-&2|!vv,!|37!#5J,f0Q!#7tC!v>0j!s{82~!#8H'gO2!#6G'Q3S!s+$TQ1AQ3UQ1JQ1BQ1MQ1OQ1BO1O3!#6I$g011hQ1MO1O6Q!#7g$3!vJ/4g0135!s=%1IQ1PQ34Q1N!sF'Q32f2!#=v&KO1Q24Q1KQ1NO2S3h!#EU$!sA&g014B!sg%O2Q3hO3e!uJ$!#4m+!sT$!s6,g015G!xl%!sQ%19g016J!{,$Ig017H!s^&O1S3i!t;&9!u4$iO3eO<O6!{_-!#Yu$gO2!{g&g017h!{v+6!#7C%1g!va$o!v[$CO3!v@$99S3j!sA$o!s;%6!zI'FQ3!#Z<$1:CS3kQ1DQ2\!t&$;HS3l!s6$!#>y,!#VJ=!#DT02z!#Cw33m!#V-%3m!#@1$nQ3DQ21Q1jQ!#KV'3nO2S3o!#KV&Q!#KQ$2[O2Q3oO3dQ!#K<&Q2cQ3n!#K7-!#Jm&Q!#Jh'!t,$O4O2S3p!#Jh&Q2k!s^%3pO3dO>O6g01<PQ31g01=1S3qfUO1Q35!#:W&g01>6fUQ1RQ1TQ1I!yP+!#[c%f!u7%f!#[s+!s6$`Q3AO2S3rg01?Bg01?]S3s!sl$IO2S3tQ3s!xw%!#\T,3u!s9$RQ1TO2S3vO2S3wg01@9S3x!#N+&1@TS3y!sp'Q3AO3S3zQ3t!#if$Q3tQ3z!s2%g01A1S3{!sS,rQ3zdO4Q!su'Q3yQ3uQ3v!sp+|Q3w!sp'wQ3|!s2'{!sN,rQ3|dO4O4O:g01AQQ36Q!vV%O2S3}O6Q!#K7'!#_Z'!#NT,!#DfC!#S}$!ut$~!#Lu6!#_=&!#Ly2!#3p$1!t9-!#WX-OQ!#UP2!#U8&2|O2S40Q!#Tx$TQ!#S{'41f5Q!#K0642Q1tQ!sE$!#TB5!#M+'!#h]$43O1S44!#L',45!sy66!z0'Q39Q1U!}U$!#J^'Q3>Q1DQ3?Q3@g01B2!}6$1!#^}$47Q1pQ1aQ!s/$!#J<&47!td'!#nl$48!sI&48!sI2!#iN&!si'!~2+!#rn$49!#K9,<!t9&!#P6+!s%F!sh$!~f'4:O!~y34;!t0<!sT$2O3O5S4<Q3EQ!wZ/!#L8,4=!#L88!#:Y,!z<I40!#K|44>f6Q45!#;+4!#F['O2!z<&3!#;-:!xN,!t~%?!#8}%<Q4=Q4?O3eQ!#6~$42O2Q!#6y$!z>9!#fE6!#7#,4!#p&3S4@!#6y%4@O2O3S4AQ4<!#6y24AO2S4B!#6y2}O2Q4B!#6y24A!#6y@!t,$O4O2S4C!#6y-!s^$4C!#6y%Q3}!#?^%3JQ2|!#OA%!#R8'1:!s%:^!uX5DO1S4E!#Rc%4E!u]%FO2S4GO2S4HQ!#@e$!#q%-!#<B&!~]%Ig01B^!#70%O2S4J!#@H-19Q4J!#=8'!sg+4IQ4GO2O2Q4J!#oZ+4H!s5%g01C<S4Kg01CdS4L!uY$!#=3&4FO3O3S4Mg01DP!sA$o!s;%!#o5&4MQ4J!#o5$Q!#o0$V!#6O7!#Oh-!#O873~!#O83f7Q1wfVO1f6Q1xf5!#6D5!{[9!#>69!#mZ:2!s>94D!x&/N!x=5O!s95P!{&'P!xK%Qg01EYS4RQ4L!#Xw5!si$!#3Z,!sA/N!sA&4FO4S4SQ!#9&/!#:=H4JO2S4T!#:=7!#]P3!#8K0U!#3N5!}>/QO2S4V!}>245O2Q4V!}>4Q!}>BS!}>+W!}>0QO1Q4W!su$!#dq%Q!#dl1!ymD2t!ym74U!yi52!#b}%!{8$f0O5Q2u!#Zw&1FES4X!{P$!~\23!#:0$!s4,!xf%Y!#Od,!~,$!sd&!#A|'4Z!}p3ZO2Q!}=$GMS4[!sT$!}=+Y!}=%\g01H9!sA$o!s;%!}=+\Q4Z!}=0W!#@f8!s+;MQ2L!#Zl%JQ2KO4!vj$I!#Zl'WO2S4]Q3YO4S4^!#ZlB!#[_8S4_Q3V!sS1q!~W$7O4!#hC&!wh$8Q1wfWO1f7Q1xf6!#?h-`!~Z+!xpJ4T!xpH!#3:Q!sJ2!$&{$4a!~p5b!s95c!#3'&c!yC%dQ4RQ4[!~c7b!~~=a!~~'!wY$e!~~0!{}E!~~%ZO2S4f!#6w7!#q|643!u?-2S4g!|T4!#3'0dO2S4h!#3'2UO2Q4h!#3'3d!#3'Ae!#3''i!#3'/dO1Q4i!#3'>!zn/!zA82t!zA74g!z=4!#3'+\Q4Z!#3'/Q3JfV!~}1p!~x'p!xV%jO2S4kO2S4!tw%e!#lu$!$8L$4m!#by%!w^$g01ICS4nQ18f0g01IhS4oQ18g01JMS4pO2S4qO!|r$!s[,!|C&O4S4r!#]12v!t@&!t51Q!t0$Q3JfWQ4kO2Q!t3$f0O2!t&$!sm12f!#?r$fVO2S4s!s6$!sw:!yT$f0!sw'!#M>$4t!s{+i2B1z!t$$B!to%fV!tn>f0Q!sb-!uN1wfVO1!sb8f0!sW2j!t'3!sc%O4S4uO2!t9&V!t9$g01K2!sC$!#;p&4sO2g01L<!s<'iQ4s!xH$g01MIQ4s!s=%!v/?!s[&4k!#Bk$!uI&u!#Br%!s^84l!sN14pg01Mj!#Y@&fV!#8s,jO3S4vO3S4wQ3jfVQ1o!s;$!te>4wQ!y]&4uQ4m!#94+X!#94P;Q2:!#8A%8Q29O4!|s$r!#94'XO2Q4_O4S4x!#91B!#9|8S4yQ4]!sS03XQ3~!#mA/!}n$!y&$XO1f8Q1xf7!#Db4S4z!~vK4f!~v4S4{!~y7!#L]62!#8w,!$@-3S4!$3`&4!$3`$4}g01No!#Qv6Q!#8S0!#?\,<!#?\-!xp&~!#8X%!tw$!#<5:50!#7P0}O2S51!#7P2gO2Q51!#7P3}!#7PA~!#7P&52!#7P/}O1Q52!#7P%4m!zQ$!#7P1!y5-!x`8!ye$g01O[Q!{1$f0!#hR$!xt4g01P8!sJ,!x|5!#7p&!}b6!|h$WQ4vO3!|,+r!#8;%g01PU!|0%4zQ!ve%1sQ4`O2O5ODi2C3sfEpB212COD!s-2:O:!s2'i2D4RIMG!tT$Di2E3INI!s3$E!#TQ$i2F2fc!s2$Fi2G1F!s1$Gi2H2t6!s2$Hi2I2t5!s2$Ii2J2t4!s2$Ji2K2t!{T%Ki2L3s11!s3$Li2M3s10!s3$Mi2N2s9!s2$Ni2O2s8!s2$Oi2P2s7!s2$Pi2Q2s!t<%Qi2R2s!t<%Ri2S2s!t<%Si2T2s!t<%Ti2U2s!vx%Ui2V2a!sn%Vi2W2a!sn%Wi2X2a!sn%Xi2Y2a!sn%Yi2Z2a!sn%Zi2[2a!sn%[i2\2a!u7%\i2]2a!u6%]i2^2s!s>%^i2_2s!s>%_i2`2t!sb%`i2a2t!sJ%ai2b2t!sJ%bi2c2tp!s2$ci2d2g!s2%di2e2s!s2%ei2f2ra!s2$fi2g3RN!ws%go").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma get_current_thread_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ctx t lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  rw_cells asegs m AddrA.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m AddrA.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] ->
  rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  0 < ctx -> ctx + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG ctx 4096 ->
  evtF asegs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 t) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asan16GetCurrentThreadEv) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI -> TI TK T88 TSD CT C0 C1 RIMG RSTK RCTX.
  unfold ATP, ATP88, ATSD in *.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 16%nat ST.
  do 3 step.            (* [comment removed for export] *)
  do 4 step. if_false.  (* [comment removed for export] *)
  lstep. step.          (* [comment removed for export] *)
  do 7 lstep.           (* [comment removed for export] *)
  step. if_cases K; zify_cond K; [exfalso; lia|]. step.   (* [comment removed for export] *)
  do 3 step.            (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp). finish.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma stack_top_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (t top bot : Z),
  mem_inv asegs m ->
  a0 = Z_to_bv 64 t ->
  rw_cells asegs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells asegs m (t + 40) [C1 (Z_to_bv 8 0)] ->
  0 <= bot -> bot < top -> top <= 2^47 -> 0 <= t -> t + 4096 <= ATOP ->
  rng RNG t 4096 ->
  evtF asegs RNG (fun ms' => exists a1', ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 top) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asan10AsanThread9stack_topEv) fc None m (seg_rom asegs)).
Proof.
  intros until bot. intros MI -> TB SW B0 BT TT T0 TC RT. atop_facts.
  lstep. step. step. if_lit.  (* [comment removed for export] *)
  do 2 step.                  (* [comment removed for export] *)
  do 3 zstep.                 (* [comment removed for export] *)
  rewrite (sel_mask_true (bot <? top) top) by (first [apply Z.ltb_lt; lia | lia]).
  step. apply evtF_done. eexists. reflexivity.
Qed.

Lemma stack_bottom_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (t top bot : Z),
  mem_inv asegs m ->
  a0 = Z_to_bv 64 t ->
  rw_cells asegs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells asegs m (t + 40) [C1 (Z_to_bv 8 0)] ->
  0 <= bot -> bot < top -> top <= 2^47 -> 0 <= t -> t + 4096 <= ATOP ->
  rng RNG t 4096 ->
  evtF asegs RNG (fun ms' => exists a1', ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 bot) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN6__asan10AsanThread12stack_bottomEv) fc None m (seg_rom asegs)).
Proof.
  intros until bot. intros MI -> TB SW B0 BT TT T0 TC RT. atop_facts.
  lstep. step. step. if_lit.  (* [comment removed for export] *)
  do 2 step.                  (* [comment removed for export] *)
  do 3 zstep.                 (* [comment removed for export] *)
  rewrite (sel_mask_true (bot <? top) bot) by (first [apply Z.ltb_lt; lia | lia]).
  step. apply evtF_done. eexists. reflexivity.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma uchain_invalid_nil : forall m top pc p f k tr,
  uchain m top pc p f k tr -> ~ (p < f /\ f < top - 16 /\ f mod 8 = 0 /\ (0 < k)%nat) -> tr = [].
Proof. intros m top pc p f k tr H Hn. destruct H; [reflexivity| exfalso; apply Hn; auto | exfalso; apply Hn; auto]. Qed.

(* [comment removed for export] *)
Definition uwf_post (S pc top spf : Z) (raf s0f s1f s2f s3f s4f s5f s6f : word)
    (gp tp t0 t1 t2 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (size : nat) (tb : list word) (tr : list Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists a2' a5' a6' a7' m' tb',
    ms' = MS (mkR raf (Z_to_bv 64 (spf + 64)) gp tp t0 t1 t2 s0f s1f
                  (Z_to_bv 64 S) (Z_to_bv 64 pc) a2' (Z_to_bv 64 4096) (Z_to_bv 64 (S + 16)) a5' a6' a7'
                  s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc raf) fc None m' (seg_rom asegs)
    /\ munch [(S + 8, S + 12); (S + 16, S + 2056)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ rw_cells asegs m' (S + 8) [C4 (Z_to_bv 64 (Z.of_nat size + Z.of_nat (length tr)))]
    /\ u64arr asegs m' (S + 16) tb' /\ length tb' = 255%nat
    /\ (forall i, (i < size)%nat -> nth_error tb' i = nth_error tb i)
    /\ map bv_unsigned (firstn (length tr) (skipn size tb')) = tr.

End CANSEC1.
Local Ltac uwf_epilogue := do 10 step.   (* [comment removed for export] *)

(* [comment removed for export] *)
Local Ltac uwf_tail IH HC size tb :=
  let K3 := fresh "K3" in let K4 := fresh "K4" in let K5 := fresh "K5" in let Etr := fresh "Etr" in
  let AL2 := fresh "AL2" in let NA2 := fresh "NA2" in
  step; if_cases K3; zify_cond K3;
  [ pose proof (uchain_invalid_nil _ _ _ _ _ _ _ HC ltac:(lia)) as Etr; rewrite Etr in *; uwf_epilogue
  | step; if_cases K4; zify_cond K4;
    [ pose proof (uchain_invalid_nil _ _ _ _ _ _ _ HC ltac:(lia)) as Etr; rewrite Etr in *; uwf_epilogue
    | do 2 zstep; step; if_cases K5; zify_cond K5;
      [ (* [comment removed for export] *)
        assert (AL2 : _ mod 8 = 0) by (change 7 with (Z.ones 3) in K5; rewrite Z.land_ones in K5 by lia; exact K5)
      | assert (NA2 : _ mod 8 <> 0) by (change 7 with (Z.ones 3) in K5; rewrite Z.land_ones in K5 by lia; exact K5);
        pose proof (uchain_invalid_nil _ _ _ _ _ _ _ HC ltac:(lia)) as Etr; rewrite Etr in *; uwf_epilogue ] ] ].

Local Ltac all_exits_post MU WM SZC TB LTB :=
  apply evtF_done; unfold uwf_post; do 6 eexists; split; [reflexivity|];
  split; [exact MU|]; split; [exact WM|]; split; [assumption|];
  split; [cbn [length app]; rewrite ?Z.add_0_r; exact SZC|]; split; [exact TB|]; split; [exact LTB|];
  split; [intros; reflexivity| reflexivity].

Local Ltac push_exits_post MU WM SZC TB LTB size :=
  apply evtF_done; unfold uwf_post; do 6 eexists; split; [reflexivity|];
  split; [exact MU|]; split; [exact WM|]; split; [assumption|];
  split; [cbn [length app]; replace (Z.of_nat size + Z.of_nat 1) with (Z.of_nat (Datatypes.S size)) by lia; exact SZC |];
  split; [exact TB|]; split; [rewrite upd_length; exact LTB|];
  split; [let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AKit.nth_error_upd_other; lia|];
  cbn [length app]; rewrite skipn_upd_here by lia; cbn [firstn map]; rewrite unsigned_lit by lia; reflexivity.

Section CANSEC2. Context {rc : runConstT}.
Lemma uwf_loop : forall m0 top pc prev frame k tr,
  uchain m0 top pc prev frame k tr ->
  forall RNG (gp tp t0 t1 t2 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) fc (m : amem)
         (S spf lo : Z) (raf s0f s1f s2f s3f s4f s5f s6f : word) (size : nat) (tb : list word),
  (forall i, frame - 16 <= i < top -> m (wa i) = m0 (wa i)) ->
  mem_inv asegs m ->
  prev < frame -> frame < top - 16 -> frame mod 8 = 0 ->
  Z.of_nat size + Z.of_nat k = 30 -> length tb = 255%nat ->
  rw_cells asegs m (S + 8) [C4 (Z_to_bv 64 (Z.of_nat size))] ->
  u64arr asegs m (S + 16) tb ->
  rw_cells asegs m spf [C8 s6f; C8 s5f; C8 s4f; C8 s3f; C8 s2f; C8 s1f; C8 s0f; C8 raf] ->
  ATOP <= lo -> lo <= spf -> spf + 64 <= S -> S + 2072 <= frame -> top <= 2^47 -> 0 <= pc < 2^64 ->
  rng RNG lo (top - lo) ->
  evtF asegs RNG (uwf_post S pc top spf raf s0f s1f s2f s3f s4f s5f s6f gp tp t0 t1 t2 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc size tb tr m)
    (MS (mkR raf (Z_to_bv 64 spf) gp tp t0 t1 t2 (Z_to_bv 64 30) (Z_to_bv 64 (top - 16))
             (Z_to_bv 64 S) (Z_to_bv 64 pc) (Z_to_bv 64 frame) (Z_to_bv 64 4096) (Z_to_bv 64 (S + 16)) (Z_to_bv 64 (Z.of_nat size)) a6 a7
             (Z_to_bv 64 APGSZ) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrA.f__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj + 0xc0)) fc None m (seg_rom asegs)).
Proof.
  intros m0 top pc prev frame k tr H.
  induction H as [prev frame k Hn | prev frame k fp rav H1 H2 H3 H4 B1 B2 Hra
                | prev frame k fp rav tr H1 H2 H3 H4 B1 B2 Hra Hfp HC IH];
    intros until tb; intros AG MI PF FT AL SK LTB SZC TB FR CEIL LOS SPS SPV TOP PC RR; unfold APGSZ in *.
  - (* [comment removed for export] *)
    assert (K0 : k = 0%nat) by (destruct k; [reflexivity| exfalso; apply Hn; repeat split; auto; lia]). subst k.
    pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 2056)] m) as MU. pose proof (wmono_refl asegs m) as WM.
    step. if_cases K; zify_cond K; [| exfalso; lia].
    uwf_epilogue.
    apply evtF_done. unfold uwf_post. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [cbn [length]; rewrite Z.add_0_r; exact SZC|]. split; [exact TB|]. split; [exact LTB|].
    split; [intros; reflexivity| reflexivity].
  - (* [comment removed for export] *)
    pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 2056)] m) as MU. pose proof (wmono_refl asegs m) as WM.
    step. if_cases K; zify_cond K; [exfalso; lia|].
    assert (B2' : bytes_at asegs m (frame + -8) (le8 (Z_to_bv 64 rav))).
    { eapply bytes_at_agree; [replace (frame + -8) with (frame - 8) by lia; exact B2|].
      intros i Hi. rewrite length_le8 in Hi. apply AG. lia. }
    pose proof (bytes_at_read8 _ _ _ B2') as R2.
    step. clear R2 B2'.
    step. if_cases K1; zify_cond K1; [| exfalso; lia].
    uwf_epilogue.
    apply evtF_done. unfold uwf_post. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [cbn [length]; rewrite Z.add_0_r; exact SZC|]. split; [exact TB|]. split; [exact LTB|].
    split; [intros; reflexivity| reflexivity].
  - (* [comment removed for export] *)
    pose proof (munch_refl [(S + 8, S + 12); (S + 16, S + 2056)] m) as MU. pose proof (wmono_refl asegs m) as WM.
    step. if_cases K; zify_cond K; [exfalso; lia|].
    assert (B2' : bytes_at asegs m (frame + -8) (le8 (Z_to_bv 64 rav))).
    { eapply bytes_at_agree; [replace (frame + -8) with (frame - 8) by lia; exact B2|].
      intros i Hi. rewrite length_le8 in Hi. apply AG. lia. }
    assert (B1' : bytes_at asegs m (frame + -16) (le8 (Z_to_bv 64 fp))).
    { eapply bytes_at_agree; [replace (frame + -16) with (frame - 16) by lia; exact B1|].
      intros i Hi. rewrite length_le8 in Hi. apply AG. lia. }
    pose proof (bytes_at_read8 _ _ _ B2') as R2.
    step. clear R2 B2'.
    step. if_cases K1; zify_cond K1; [exfalso; lia|].
    step. if_cases K2; zify_cond K2.
    + (* [comment removed for export] *)
      replace (rav =? pc) with true in * by (symmetry; apply Z.eqb_eq; lia).
      pose proof (bytes_at_read8 _ _ _ B1') as R1.
      step. clear R1 B1'.
      uwf_tail IH HC size tb.
      * (* [comment removed for export] *)
        all_exits_post MU WM SZC TB LTB.
      * all_exits_post MU WM SZC TB LTB.
      * (* [comment removed for export] *)
        eapply evtF_mono.
        { lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
            eapply (IH RNG gp tp t0 t1 t2 _ _ s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc mm S spf lo raf s0f s1f s2f s3f s4f s5f s6f
                       size tb) end.
          all: try eassumption; try lia.
          intros i Hi. transitivity (m (wa i)); [apply MU; unfold wa; rewrite unsigned_lit by lia; cbn; lia | apply AG; lia]. }
        intros ms' PO. cbn [app] in *. exact PO.
      * all_exits_post MU WM SZC TB LTB.
    + (* [comment removed for export] *)
      replace (rav =? pc) with false in * by (symmetry; apply Z.eqb_neq; lia).
      do 3 zstep.                                         (* [comment removed for export] *)
      step.                                               (* [comment removed for export] *)
      rewrite (Z.shiftl_mul_pow2 (Z.of_nat size) 3) by lia. change (2^3) with 8.
      replace (S + 16 + Z.of_nat size * 8) with (S + 16 + 8 * Z.of_nat size) by lia.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        pose proof (u64arr_store_ok asegs mm (S + 16) tb (Z.of_nat size) (wa (S + 16 + 8 * Z.of_nat size)) TB ltac:(lia) eq_refl) as SOK end.
      step.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mm _ _) _) =>
        pose proof (u64arr_write asegs mm (S + 16) tb (Z.of_nat size) (Z_to_bv 64 rav) TB ltac:(lia)) as TB2 end.
      clear TB. store_done. rename TB2 into TB.
      pose proof (bytes_at_read8 _ _ _ B1') as R1.
      step. clear R1 B1'.
      replace (Z.of_nat size + 1) with (Z.of_nat (Datatypes.S size)) in * by lia.
      replace (Z.to_nat (Z.of_nat size)) with size in TB by lia.
      uwf_tail IH HC (Datatypes.S size) (upd tb size (Z_to_bv 64 rav)).
      * push_exits_post MU WM SZC TB LTB size.
      * push_exits_post MU WM SZC TB LTB size.
      * eapply evtF_mono.
        { lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
            eapply (IH RNG gp tp t0 t1 t2 _ _ s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc mm S spf lo raf s0f s1f s2f s3f s4f s5f s6f
                       (Datatypes.S size) (upd tb size (Z_to_bv 64 rav))) end.
          all: try eassumption; try lia.
          - intros i Hi. transitivity (m (wa i)); [apply MU; unfold wa; rewrite unsigned_lit by lia; cbn; lia | apply AG; lia].
          - rewrite upd_length. exact LTB. }
        intros ms' PO. unfold uwf_post in PO |- *.
        destruct PO as (a2' & a5' & a6' & a7' & m' & tb' & -> & MU' & WM' & MI' & SZ' & TB' & LTB' & OLD & NEW).
        exists a2', a5', a6', a7', m', tb'. split; [reflexivity|].
        split; [eapply munch_trans; [exact MU| exact MU']|]. split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|].
        split; [cbn [length app]; replace (Z.of_nat size + Z.of_nat (Datatypes.S (length tr))) with (Z.of_nat (Datatypes.S size) + Z.of_nat (length tr)) by lia; exact SZ'|].
        split; [exact TB'|]. split; [exact LTB'|]. split.
        { intros i Hi. rewrite (OLD i) by lia. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AKit.nth_error_upd_other. lia. }
        cbn [length app]. rewrite (skipn_S_nth tb' size (Z_to_bv 64 rav)).
        2:{ rewrite (OLD size) by lia. apply nth_error_upd_here. lia. }
        cbn [firstn map]. rewrite unsigned_lit by lia. f_equal. exact NEW.
      * push_exits_post MU WM SZC TB LTB size.
Qed.

(* [comment removed for export] *)
Definition unwind_fast_post (S pc top : Z) (sp : word) (raf s0f s1f s2f s3f s4f s5f s6f : word)
    (gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
    (tb : list word) (tr : list Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists a2' a3' a4' a5' a6' a7' m' tb',
    ms' = MS (mkR raf sp gp tp t0 t1 t2 s0f s1f
                  (Z_to_bv 64 S) (Z_to_bv 64 pc) a2' a3' a4' a5' a6' a7'
                  s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc raf) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (S + 8) [C4 (Z_to_bv 64 (1 + Z.of_nat (length tr)))]
    /\ u64arr asegs m' (S + 16) tb' /\ length tb' = 255%nat
    /\ map bv_unsigned (firstn (Datatypes.S (length tr)) tb') = pc :: tr.

Lemma unwind_fast_spec : forall RNG (raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (S pc bp top bot lo : Z) (tb : list word) (tr : list Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp <= S ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 top -> a4 = Z_to_bv 64 bot -> a5 = Z_to_bv 64 30 ->
  rw_cells asegs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells asegs m APGSZ [C8 (Z_to_bv 64 4096)] ->
  (exists szj, rw_cells asegs m (S + 8) [C4 szj]) -> u64arr asegs m (S + 16) tb -> length tb = 255%nat ->
  uchain m top pc bot bp 29%nat tr ->
  0 <= bot -> bot < bp -> bp < top - 16 -> bp mod 8 = 0 -> top <= 2^47 -> S + 2072 <= bp -> 0 <= pc < 2^64 ->
  rng_aimg RNG -> rng RNG lo (top - lo) ->
  evtF asegs RNG (unwind_fast_post S pc top sp raf s0f s1f s2f s3f s4f s5f s6f gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo tb tr m)
    (MS (mkR raf sp gp tp t0 t1 t2 s0f s1f a0 a1 a2 a3 a4 a5 a6 a7 s2f s3f s4f s5f s6f s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj) fc None m (seg_rom asegs)).
Proof.
  intros until tr. intros ST CEIL LO SPS MI -> -> -> -> -> -> GPG PG [szj SZC] TB LTB UC B0 BB BT BA TOP SB PC RIMG RR.
  unfold GOT_PGSZ, APGSZ in *.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 64%nat ST.
  do 9 step.                                   (* [comment removed for export] *)
  step. do 3 zstep.                            (* [comment removed for export] *)
  step. if_lit.                                (* [comment removed for export] *)
  do 3 step.                                   (* [comment removed for export] *)
  step. if_lit.                                (* [comment removed for export] *)
  step. zstep.                                 (* [comment removed for export] *)
  step.                                        (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (u64arr_store_ok asegs mm (S + 16) tb 0 (wa (S + 16)) TB ltac:(lia) ltac:(f_equal; lia)) as SOK end.
  step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem ?mm _ _) _) =>
    pose proof (u64arr_write asegs mm (S + 16) tb 0 (Z_to_bv 64 pc) TB ltac:(lia)) as TB2;
    rewrite Z.mul_0_r, Z.add_0_r in TB2 end.
  clear TB. store_done. rename TB2 into TB. cbn [Z.to_nat upd] in TB.
  step. if_cases K0; zify_cond K0. 2:{ exfalso. rewrite Z.shiftr_div_pow2 in K0 by lia. Z.div_mod_to_equations. lia. }
  step. if_cases K1; zify_cond K1. { exfalso. lia. }     (* [comment removed for export] *)
  step. if_cases K2; zify_cond K2. { exfalso. lia. }     (* [comment removed for export] *)
  zstep. step. if_cases K3; zify_cond K3. { exfalso. lia. }   (* [comment removed for export] *)
  zstep. step. if_cases K4; zify_cond K4.                (* [comment removed for export] *)
  { exfalso. apply K4. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact BA. }
  zstep. step.                                 (* [comment removed for export] *)
  replace (top + -16) with (top - 16) by lia.
  change (Z_to_bv 64 1) with (Z_to_bv 64 (Z.of_nat 1)).
  eapply evtF_mono.
  { lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (uwf_loop m top pc bot bp 29 tr UC RNG gp tp t0 t1 t2 _ _ _ _ _ _ s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc mm
                S (bv_unsigned sp + -64) lo raf s0f s1f s2f s3f s4f s5f s6f 1%nat (upd tb 0 (Z_to_bv 64 pc))) end.
    all: try eassumption; try lia.
    - intros i Hi. apply MU. unfold wa. rewrite unsigned_lit by lia. cbn. lia.
    - rewrite upd_length. exact LTB. }
  intros ms' PO. unfold uwf_post in PO. unfold unwind_fast_post.
  destruct PO as (a2' & a5' & a6' & a7' & m' & tb' & -> & MU' & WM' & MI' & SZ' & TB' & LTB' & OLD & NEW).
  exists a2', (Z_to_bv 64 4096), (Z_to_bv 64 (S + 16)), a5', a6', a7', m', tb'.
  split. { replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) by lia. rewrite Z_to_bv_bv_unsigned. reflexivity. }
  split. { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. intros x Hx. cbn in Hx |- *. tauto. }
  split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|].
  split. { (* [comment removed for export] *)
    match goal with FRH : rw_cells asegs ?mx (bv_unsigned sp + -64) ?cs, STH : stk asegs ?mx' lo _ |- _ =>
      constr_eq mx mx';
      pose proof (rw_cells_transport asegs _ _ _ _ cs FRH MU' WM' ltac:(cbn [disjoint_from cells_size csize]; lia)) as FR';
      pose proof (stk_transport_disjoint asegs _ _ _ _ _ STH MU' WM' ltac:(cbn [disjoint_from]; lia)) as ST'
    end.
    eapply stk_release in FR'; [| exact ST' | lia]. cbn [cells_size csize Nat.add] in FR'.
    replace (bv_unsigned sp + -64 + Z.of_nat 64) with (bv_unsigned sp) in FR' by lia. exact FR'. }
  split; [exact SZ'|]. split; [exact TB'|]. split; [exact LTB'|].
  destruct tb' as [|w tb'']; [cbn in LTB'; lia|].
  specialize (OLD 0%nat ltac:(lia)). cbn [nth_error] in OLD.
  destruct tb as [|w0 tb0]; [cbn in LTB; lia|]. cbn in OLD. injection OLD as ->.
  cbn [firstn map skipn] in NEW |- *. rewrite unsigned_lit by lia. f_equal. exact NEW.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End CANSEC2.
Notation unwind_impl_W sp S t :=
  ([(bv_unsigned sp - 160, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056); (S + 2056, S + 2064); (t + 3168, t + 3169)]%Z) (only parsing).

Section CANSEC3. Context {rc : runConstT}.
Definition unwind_impl_post (S pc bp t : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (tr : list Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' tb',
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch (unwind_impl_W sp S t) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (S + 8) [C4 (Z_to_bv 64 (1 + Z.of_nat (length tr)))]
    /\ u64arr asegs m' (S + 16) tb' /\ length tb' = 255%nat
    /\ map bv_unsigned (firstn (Datatypes.S (length tr)) tb') = pc :: tr
    /\ rw_cells asegs m' (S + 2056) [C8 (Z_to_bv 64 bp)]
    /\ rw_cells asegs m' (t + 3168) [C1 (Z_to_bv 8 0)].

Lemma unwind_impl_spec : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (S pc bp ctx t top bot lo : Z) (tb : list word) (tr : list Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 160 -> bv_unsigned sp <= S ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 pc -> a2 = Z_to_bv 64 bp -> a3 = Z_to_bv 64 0 -> a4 = Z_to_bv 64 1 -> a5 = Z_to_bv 64 30 ->
  (* [comment removed for export] *)
  rw_cells asegs m AINITED [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells asegs m ATSDK [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] ->
  rw_cells asegs m GOT_PGSZ [C8 (Z_to_bv 64 APGSZ)] -> rw_cells asegs m APGSZ [C8 (Z_to_bv 64 4096)] ->
  (* [comment removed for export] *)
  rw_cells asegs m (t + 8) [C8 (Z_to_bv 64 top); C8 (Z_to_bv 64 bot)] ->
  rw_cells asegs m (t + 40) [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (t + 3168) [C1 (Z_to_bv 8 0)] ->
  (* [comment removed for export] *)
  (exists szj, rw_cells asegs m (S + 8) [C4 szj]) -> u64arr asegs m (S + 16) tb -> length tb = 255%nat ->
  (exists bpj, rw_cells asegs m (S + 2056) [C8 bpj]) ->
  (* [comment removed for export] *)
  uchain m top pc bot bp 29%nat tr ->
  AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP -> (ctx + 4096 <= t \/ t + 4096 <= ctx) ->
  0 <= bot -> bot < bp -> bp < top - 16 -> bp mod 8 = 0 -> top <= 2^47 -> S + 2080 <= bp -> 0 <= pc < 2^64 ->
  rng_aimg RNG -> rng RNG lo (top - lo) -> rng RNG ctx 4096 -> rng RNG t 4096 ->
  evtF asegs RNG (unwind_impl_post S pc bp t ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo tr m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrA.f__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj) fc None m (seg_rom asegs)).
Proof.
  intros until tr. intros ST CEIL LO SPS MI TP -> -> -> -> -> -> INI TI TK T88 TSD CT GPG PG TT SW UW [szj SZC] TB LTB [bpj BPJ] UC
         C0 C1 T0 T1 CT2 B0 BB BT BA TOP SB PC RIMG RR RCTX RT. unfold sclr, iclr, KLS, AIMG_LO in *.   (* [comment removed for export] *)
  unfold AIMG_HI, AINITED, ATSDI, ATSDK, ATP88, ATSD, GOT_PGSZ, APGSZ in *.
  pose proof (munch_refl (unwind_impl_W sp S t) m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 80%nat ST.
  do 3 step. do 3 step. do 3 step. do 2 step.                                     (* [comment removed for export] *)
  do 6 step.                                        (* [comment removed for export] *)
  step.                                             (* [comment removed for export] *)
  step. callp asan_inited_spec; [exact INI|]. step. if_lit.        (* [comment removed for export] *)
  box RT.   (* [comment removed for export] *)
  step. call_sp get_current_thread_spec;
    [exact ST | exact CEIL | lia | exact MI | exact TP | exact TI | exact TK | exact T88 | exact TSD | exact CT | lia | exact C1 | solve_rng | ].
  unbox RT. rename POST into ST. try rename MI0 into MI.
  lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI end.
  step. if_cases K; zify_cond K; [exfalso; lia|].     (* [comment removed for export] *)
  zstep. lstep. step. step.                           (* [comment removed for export] *)
  step. if_lit.                                       (* [comment removed for export] *)
  step. step. callp stack_top_spec; [exact MI | reflexivity | exact TT | exact SW | lia | lia | lia | lia | exact T1 |].
  do 3 step. callp stack_bottom_spec; [exact MI | reflexivity | exact TT | exact SW | lia | lia | lia | lia | exact T1 |].
  step. step. if_lit.                                 (* [comment removed for export] *)
  do 8 step.                                          (* [comment removed for export] *)
  step.                                               (* [comment removed for export] *)
  (* [comment removed for export] *)
  carve_frame 64%nat ST.
  do 3 step. do 3 step. do 2 step.                                        (* [comment removed for export] *)
  do 6 zstep.                                         (* [comment removed for export] *)
  change ((Z.b2z (30 <? 1) + -1) mod 18446744073709551616) with 18446744073709551615.
  rewrite (land_ones_l bp) by lia.
  step.                                               (* [comment removed for export] *)
  step. if_lit. step. if_lit. step. if_lit.           (* [comment removed for export] *)
  do 5 step.                                          (* [comment removed for export] *)
  do 8 step.                                          (* [comment removed for export] *)
  release_frame FR0 ST (bv_unsigned sp + -80).
  step.                                               (* [comment removed for export] *)
  (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (UC' : uchain mm top pc bot bp 29 tr)
      by (eapply uchain_frame; [exact UC|]; intros a Ha; apply MU; unfold wa; rewrite unsigned_lit by lia; cbn; lia) end.
  name_sp sp (-80). rewrite <- Hsp in ST.
  eapply evtF_cut.
  { eapply unwind_fast_spec;
    [ exact ST | exact CEIL | | | exact MI | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | exact GPG | exact PG | eexists; exact SZC | exact TB | exact LTB | exact UC' | | | | exact BA | | | exact PC
    | exact RIMG | exact RR ].
    all: lia. }
  cbv beta. unfold unwind_fast_post.
  lazymatch goal with |- forall ms', _ -> evtF _ _ _ _ => idtac end.
  lazymatch type of MU with munch _ _ ?mcur => post_call asegs mcur end.
  unname_sp.
  clear UC'. rename PC0 into ST. rename PC1 into SZ'. rename PC2 into TB'. rename PC3 into LTB'. rename POST into TR'.
  lazymatch goal with H : mem_inv asegs _ |- _ => rename H into MI' end.
  (* [comment removed for export] *)
  step.                                               (* [comment removed for export] *)
  do 6 step. do 6 step.                                       (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. unfold unwind_impl_post. do 17 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [exact SZ'|]. split; [exact TB'|]. split; [exact LTB'|]. split; [exact TR'|].
  split; assumption.
Qed.
End CANSEC3.
