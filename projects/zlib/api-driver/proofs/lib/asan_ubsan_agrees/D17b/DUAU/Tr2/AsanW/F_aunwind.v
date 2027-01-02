(* RETARGET r1 (                      ,                       , for            ;                   port_r4 +             + retarget_r5): D17b/DUAU/Tr2/AsanW/F_aunwind.v = the 11-15 ASan+UBSan text                                                                   (unreplayed       copy, md5         ), the allocator instance's fake-stack part, carried to the r2 ASan+UBSan pin (                    ). Module paths D17b.Both.AsanW -> D17b.DUAU.Tr2.AsanW; image values by AddrAU name; asan_inited / tsd_key_inited / tsd_key by name; one pc UnwindFast + 0xc0 by name. No statement changed;     sentence splits only: each `do N step.` / `do N zstep.` sentence is N sentences. *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 2e13579f7422093d64b87e47b7850839 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (dslasan) *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_F_aunwind () := KReplay.lz_vm "##p[C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!vj\3Lib4Step8rw_cellsC<!w][D17b4DUAU3Tr25AsanW4AImg5asegs!wD>Z!vw/!uY24list02I!uW_5Cells4cell00K!spk4C!z1@7Z_to_bv!uPB1!{mg3rngC!t615Logic8eq_ind_r!y7`8PropExec7v_auipcC56Stdlib6ZArith6BinInt1Z6shiftl!v8A9bv_signedK!}kD1!sqAD!w'&_obligation_!|=3!v$%2eq00!u-<3addK!s];!tRB;bv_un!uG%!}>eF!sq'_!uQ'add_r!tQA6!sM%!#4#H4sext!whEconcat!}l@1!yljb!yl&!{pa!v\$<sf_evtF_stepI!v-:?!s<2>!v>$!sE+=machine_state!#6[a6MState2MS!sm`5Frame3mkR!t\g6ret_pcK!#9NB2!xOjseg_romK!z^@5Instr5instr02K!{2Itree!sSQ1!ulD1C!yNY:fetch_word!#=H;4bool!#?q-!sF82!tPZ8is_ecall!tN=prod00I!wPM0I!~a?!u@>!t8$1!#4BADecodeC:d!s-$_any!z1a!~c$ast8sf_congTK!vhY>!~b'result!yL4!#8l$4True!#=Yh=!#4d'_acc!#7pH9bvmap_set!vS`3Mem3sxb!yK<3nat!xX>!sE$2!sEA!|b[=memory_accessI!x;i0!#8gZ!tT%_report!#8g]!#:O-lift!tg&F!vCZCinterp_eff!vG&es!yXA3Sem4exec!#79M6!sRHmsiz!#6c>!#57$1K!tmEcore!sO=!wqQ!#@8i6v_addiI!u3J0!#7,<list00!{{[ov_read_bytes!#CQ@:bv_extrac!#CR>N!}WM6BvBase@le!tM%_to_word!uBZ@range_meets_vvar!#7Wi3!snj!#A9`!#P>$6c!wo%!#7KbAsext!x<'!wD$!#K6d@!#UN&!yh%at!uff7cell!sqi5csize!vXd2wa!#Qj<of_n!t{b!vi$D!#Ny6!#4#h9b_add!#Nw$!#39X!#?@&!#8k$!#:We9stepF_gen!#3^+5Lists7ListDef6Forall!|Q^!#AV,6acc_in!u0g=rng_acc_litZ'!#C_73and01!yI<2le!#Ye75proj!s]=3leb!zE=leb_le!vkC1!#=HM>!#Tl?3!#>aD5alu64!t@Haluop!#<Vj8alu_addi!ucN8!tIi7v_sltiu!ukN5!~Bjalu!tJ%!#[3End!sKEnot!xQE2w!wza!#VP%;!#VP$_fol!#^Ce@!#6?&lit_self!|D<7add_0!#cfa!#Xd&w1_lit!z2N4C!#Lc;fst!sC=snd!#5jf9evtF_done".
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
  rw_cells asegs m AddrAU.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1)] ->
  rng_aimg RNG ->
  evtF asegs RNG (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                      F (ret_pc ra) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN6__asan10AsanInitedEv) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_aunwind ()) [] "#$Q@p%1p%2p%3p%4p%5p'2g0000g001>S1!s-$aS11g002?S12Q!s%1g002dS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%|g003IQ!tq$45S1:!th$!t`&;O1S1<Q19O2S1=Q10Q11Q!tj%>O1S1?!sf%4ZS1@!sD'5O1S1AO1S1BO1pB1000S1Cg005<g006GS1Df0g007_S1E!v'-:Q!tJ&!s%2:!sA-!s//!tq&FO1!s$,S1G!s5/!sA1Hg008=S1Ig008]S1Jg009gg00;1S1KQ1AQ1E!s}%2S1LO1S1Mg00;WS1NQ1JO1O3S1OO4g00<7fSQ!u30!s%87!tF%P!t[7Q!sfF!s%%!uj/2!vB-FO1S1RO1!s$IS1SO3g00=?S1T!w|%=]Q1KQ18Q!wM3!tF2!wJ/!s%+!y0$U!t89V!s,%W!s8,XO2S1Yg00>kg00?KS1Z!yB$!t+%!sr$[!sP%\g00@3S1]Q1\!tg-!tI/3!s~,^!s,%_O1S1`g00@VS1a!s`$`O2O3S1bO2!sl$R!xD%cO2S1d!uu%AIS1eQ19f0!u}O!yv>fO2S1gO3i201bpB0120S1hQ!w5$!t1%g00AcS1iQ1cQ1XO2O2Q1hg00B@S1j!sL$gO2!t\'iQ1cg00BZS1k!s7$YO2O2O2S1lg00CDQ1XQ1cO2O6Q!u>$Q1lQ1gO3e!s5'd!s5%g00D]S1m!sj%g00EBS1nQ1>!t_%Em!s1$\!wV$RO1S1oQ1b!tS$og00FUS1pO2O5O3O3S1qg00G3Q1YQ1b!tI/qQ1gQ19e!yz$HAS1rQ1DfUg00IRS1s!sM$s!~U$JYS1tg00K`S1ufUfTfSfRfQfPfOfNfM!wR-!}@&vfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7OOf6g00LgS1wfUO1f5g00N2Q19O1S1xf4g00NTS1yQ1DO1O7O3i213ms'!wt$1S1zQ1u!t`3fL!tOMf6OOf5Q1Yf4Q1xf3Q!t9&Q1]!w+$E!{,-!y{/!~<2_!ym/{!z$5|Q1a!sv$|!{L%}g00Ob!t3$<!t3$[O1S1~!sL$!s7%{O1O2O3!w|$S20!s:$4O1S21Q!wT$PNS22Q19Q!s+@g00Q;!vl%23g00QhS24Q19f6O2Q23O4Q!s5%FO2S25!s8/NO2S26!sr'3!s<&>!s]&S27!sP+RO2S28!tJ1!sV'B!sV+9!s8&JO2S2:!sN3:!sN+;O4S2<!t'+TO2S2=!uU7!sa'D!sa+>!s8&LO2!sK3<!sK+?O4S2@!s=&PO2S2A!s~9@!sY+B!s8&HO2S2C!sN38!sN+DO4S2EO4O4S2FQ1x!wa=!sb'E!sb+G!s8&M!u25=!sK+HO4S2I!s=&QO2S2J!s~9A!sY+K!s8&IO2S2L!sN39!sN+MO4S2NO4S2O!sB&SO2S2P!u4?C!sd+Q!s8%Q1gO2S2R!sO3;!sO+S!xG+OO2S2T!t#9?!sV+U!s8&GO2S2V!sN37!sN+WO4S2XO4!wC%Yf5!#8p3:Q!#:}+O2S2Z!~O2O7S2[Q1jQ1@Q1?O1S2\!t4$?Q1}O2S2]O2Q1eQ2\g00RJS2^Q1DQ1YO2Q2]O3dQ1jg00SLS2_g00SlS2`O2S2a!sZ$_g00TLS2bQ1}O1Q2`!sW%Q1@g00ULS2cg00UlS2dg00VXS2eO2S2fO1S2gQ24Q2fg00W6S2hQ2dQ2eQ20Q21O4O2S2i!tf&gg00WVS2j!t2&iO3dg00XGS2kQ!#De&YVS2lQ1sQ1t!z[=!s+%WQ2V!~n&TQ2UO4Q!x{,!x]&fKO2Q2SO4S2m!xF+UO2S2nQ2OO4S2o!{lC!#3y$S2pQ26Q27O4S2qQ28Q2<O4S2rQ!~Y3!~A'0O2S2sQ2?O4Q2AQ!}+%O4f6Q2Zf5Q1xf4!xG,O2i221tpB0122!#;@$f0O5g00Z^S2tg00[:S2uQ1DfUQ1zQ2[!#6a$\LS2vQ1<!v]$!#7P$!#7H-2!#8c62!s>L!#Bi3S2w!s3/x!sF5y!#8b$S2zg00]<Q1LO1S2{Q2YO5!{Y6!tB+VO1S2|O1S2}!su+2S2~!{i530Q1IQ2c!yE%^AS31O2S32Q2hQ19Q31!t3'HO2S33g00^`S34g00_?S35O1O4S36Q1Ng00_^S37O1O3S38!|g'9O1S39Q1xO2S3:Q1Tg00`cS3;g00akS3<Q1s!ub$3=g00c2S3>!tl'g00dCS3?Q1Dg00eNS3@!t[&2!tr$Ag00f5g00fag00gMS3BQ2z!x#6!vx$2O3!sA$o!s8$wO1S3C!sI$oQ3C!w'$3DO5S3Eg00gmS3FQ2Yf5Q!#3=%O5O3f3O3O2S3GQ3=Q1eQ3=f0Q2lQ!u:&g00hVS3H!||'!y_'2zQ2{!{5'!|-/!{S8R!{I4S3IO5f6Q2~!{N4Q38!ta%JO3i231m!{X$3Q!#J]&i]S3KQ1gQ1Z!u^$DO2S3LO!t;$!u7$Q3;Q3<Q2cg00jjS3MQ1CO2S3NO1S3O!u^$@g00kSQ1BO1S3P!sW$OO1S3Qg00l3S3RQ1Df4f0Q34Q!x~'S!v5$OQ3HQ3NQ2hQ!t#$Q3F!v401nQ1A!#F`$m8S3T!s1&aS3UQ1Ag00n?S3Vf0O1O4O3!#4mBDQ2C!#4m%AQ2BO4!v|$@!#4U'VO2S3WQ2rO4S3X!#4UB!#5`$S3Y!#5c/mO4S3ZQ2n!sV1G!w}$HO4Q2JQ2N!w}%O5S3[f7Q!#IL$2ZQ3AO3f6!yb$f5O4Q1IQ!|u-f1!v_,Q1NQ!|W'\O3O2Q2_Q!w7$o?S3]Q1D!w5-3g010GS3^!w^&_g011OS3`!s6&an010!s#$20000S3bi241xi252bsn10112400021112501Q3<Q3N!{B&c!x#'=f1!{P-Q!{K+3MQ1=f1f4i261ci276c_regsi287c_f!s1%94c_pci2:6c_fcsri2;!sM$svn0112600015012712812912:12;!t%+3!sKC9f1f2!sKC?f1f1!sKB39f1f0!sK>f0!}1,f2O3O2i2<<access_valuei2=2m'n200112<00012112612=i2>6resulti2?4acc!wB&>!sK'<12?S3cQ3`Q!#5k,dQ3^!s6/ei2@1r!sa%@00031!sj&0Q3JO3!#R1$!#R--Q1iQ1fQ3L!#R%$!~V/!~>&Q3PQ3QQ!}k>!{-$2~!z{-S3fQ!zY&3b!y[7cQ3dQ3e!twG@Q3PO1S3gQ24Q3Pg012WQ1MO1O2Q3g!t~;!#6y%!t}'3f!#5b%!|9%Q!|4$Q33!|5,Q3_Q!{s3!u0Wi2A1o!u5$A!w-&2{!vv,!|37!#5J,f0Q!#7tC!v>0j!s{830!#8H'hO2!#6G'Q3T!s+$UQ1AQ3VQ1IQ1BQ1LQ1NQ1BO1O3!#6I$g013aQ1LO1O6Q!#7g$3!vJ/4g0154!s=%1HQ1OQ35Q1M!sF'Q33f2!#=v&JO1Q24Q1JQ1MO2S3!#Et%!sA&g016G!sg%O2Q3iO3e!uJ$!#5C+!sT$!s6,g017R!xl%!sQ%19g018[!{,$Hg019_!s^&O1S3j!t;&9!u4$jO3eO<O6!{_-!#Z4$gO2!{g&g01:?!{v+6!#7C%1g!va$o!v[$DO3!v@$;VS3k!sA$o!s;%6!zI'GQ3hO3eg01<fS3lQ1DQ2[!t&$=kS3m!s6$!#>y,!#Va=!#D[02y!#D/33n!#VE%3n!#@1$oQ3EQ21Q1jQ!#Ku'3oO2S3p!#Ku&Q!#Kp$2ZO2Q3pO3dQ!#K[&Q2bQ3o!#KV-!#K4&Q!#K/'!t,$O4O2S3q!#K/&Q2j!s^%3qO3dO>O6g01?9Q32g01?ZS3rfUO1Q36!#:W&g01@efUQ1QQ1SQ1H!yP+!#[z%f!u7%e!#\2+!s6$_Q3BO2S3sg01B7g01BRS3t!sl$HO2S3uQ3t!xw%!#\k,3v!s9$QQ1SO2S3wO2S3xg01BnS3y!#NK&1CIS3z!sp'Q3BO3S3{Q3u!#is$Q3uQ3{!s2%g01CfS3|!sS,sQ3{dO4Q!su'Q3zQ3vQ3w!sp+}Q3x!sp'xQ3}!s2'|!sN,sQ3}dO4O4O:g01DFQ37Q!vV%O2S3~O6Q!#KV'!#_q'!#Ns,!#DfC!#T<$vO2S40!#M<6!#_T&!#M@2!#3p$1!t9-!#Wo-OQ!#Ug2!#UO&2{O2S41Q!#U7$TQ!#T:'42f5Q!#K0643Q1tQ!sE$!#TY4!#Kn/44!sd65!ys'Q3:Q1T!}@$!#JI'Q3?Q1DQ3@Q3Ag01Dg!|y$1!#_#$46Q1pQ1aQ!s/$!#J#&46!tO'!#nd$47!sI&47!sI2!#iF&!si'!}u+!#rf$48!#J|,<!t9&!#P@+!s%F!sh$!~Q'49O!~d34:!t0<!sT$2O3O5S4;Q3FQ!wE/!#K{,4<!#K{8!#:D,!z#I41!#Kg44=f6Q44!#:o4!#FF'O2!z#&3!#:q:!xN,!t~%>!#8h%=Q4<Q4>O3eQ!#6i$43O2Q!#6d$!z%9!#fG6!#6j,!vk$!v~2?!#6d%4?O2O3S4@Q4;!#6d24@O2S4A!#6d2~O2Q4A!#6d24@!#6d@!t,$O4O2S4B!#6d-!s^$4B!#6d%Q3~!#?I%3KQ2{!#O+%!#Q{'1:!s%7^!uS3CO1S4D!#RI%4D!uX%EO2S4FO2S4GQ!#@K$!#pt-!#<$&!~C%Hg01ES!#6n%O2S4I!#@--19Q4I!#<v'!sg+4HQ4FO2O2Q4I!#oW+4G!s5%g01F1S4Jg01FYS4!uT%!#<q&4EO3O3S4Lg01GE!sA$o!s;%!#o2&4LQ4I!#o2$Q!#o,$V!#657!#ON-!#Nv740!#Nv3f7Q1wfVO1f6Q1xf5!#6&5!{V9!#=t9!#mW:2!s>94C!x&/MO!zj4N!s95O!z}'O!xK%Pg01HTS4QQ4K!#X]5!si$!#3U,!sA/M!sA&4EO4S4RQ!#8h/!#9{H4IO2S4S!#9{7!#wk62|O1S4T!uG+2S4U!#3Q5!}A/PO2S4V!}A244O2Q4V!}A4P!}ABR!}A+W!}A0PO1Q4W!su$!#d~%Q!#dy1!yuD2s!yu74U!yq52!#c2%!{@$f0O5Q2t!#Ze&1I@S4X!{X$!~_23!#:3$!s4,!xn%Y!#OR,!~5$!sd&!#Aj'4Z!}x3ZO2Q!}E$JNS4[!sT$!}E+Y!}E%\g01K:!sA$o!s;%!}E+\Q4Z!}E0W!#@T8!s+;MQ2L!#ZZ%JQ2KO4!vj$I!#ZZ'WO2S4]Q3ZO4S4^!#ZZB!#[M8S4_Q3W!sS1p!~_$7O4!#hP&!wh$8Q1wfWO1f7Q1xf6!#?k-`!~b+!xpJ4S!xpH!#3BQ!sJ2!$&v$4a!~x5b!s95c!#33&c!yC%dQ4QQ4[!~k7b!#3-<a!#3-&YO4S4e!#3-/!{}E!#3-$ZO2S4f!#7#7!#DN3!~~1g!|O4!~~1dO2S4h!~~3UO2Q4h!~~4d!~~Be!~~+i!~~0dO1Q4i!~~?!zi/!z<82s!z<74g!z84!~~,\Q4Z!~~0Q3KfV!~x1p!~s'p!xQ%jO2S4kO2S4l!tw$e!#l^$!$8B$4m!#bb%!wY$g01LJS4nQ18f0g01LoS4oQ18g01MTS4pO2S4qO!|m$!s[,!|>&O4S4r!#\r2v!t@&!t51Q!t0$Q3KfWQ4kO2Q!t3$f0O2!t&$!sm12e!#?u$fVO2S4s!s6$!sw:!yO$f0!sw'!#M#%t!s{+i2B1z!t$$B!to%fV!tn>f0Q!sb-!uN1wfVO1!sb8f0!sW2j!t'3!sc%O4S4uO2!t9&V!t9$g01N9!sC$!#;s&4sO2g01OI!s<'iQ4s!xH$g01P\Q4s!s=%!v/?!s[&4k!#Bn$!uI&u!#Bu%!s^84l!sN14pg01Q=!#Y%&fV!#8n,jO3S4vO3S4wQ3kfVQ1o!s;$!te>4wQ!y]&4uQ4m!#9/+X!#9/P;Q2:!#8<%8Q29O4!|s$q!#9/'XO2Q4_O4S4x!#9+B!#9w8S4yQ4]!sS03YQ40!#m&/!}n$!y&$XO1f8Q1xf7!#De4S4z!~vK4f!~v4S4{!~y7!#L[62!#8r,!$@#3S4!$3`&4!$3`$4}g01RH!#Qt6P!#8N0!#?W,<!#?W-!xp&~!#8S%!tw$!#<0:50!#7P0}O2S51!#7P2gO2Q51!#7P3}!#7PA~!#7P&52!#7P/}O1Q52!#7P%4m!zQ$!#7P1!y5-!x`8!ye$g01S!#Y^$9f0!#h;$!xt4g01SQ!sJ,!x|5!#7p&!}b6!|h$WQ4vO3!|,+r!#8;%g01Sn!|0%4zQ!ve%1sQ4`O2O5ODi2C3sfEpB212COD!s-2:O:!s2'i2D4RIMG!tT$Di2E3INI!s3$E!#TO$i2F2fc!s2$Fi2G1F!s1$Gi2H2t6!s2$Hi2I2t5!s2$Ii2J2t4!s2$Ji2K2t!{T%Ki2L3s11!s3$Li2M3s10!s3$Mi2N2s9!s2$Ni2O2s8!s2$Oi2P2s7!s2$Pi2Q2s!t<%Qi2R2s!t<%Ri2S2s!t<%Si2T2s!t<%Ti2U2s!vx%Ui2V2a!sn%Vi2W2a!sn%Wi2X2a!sn%Xi2Y2a!sn%Yi2Z2a!sn%Zi2[2a!sn%[i2\2a!u7%\i2]2a!u6%]i2^2s!s>%^i2_2s!s>%_i2`2t!sb%`i2a2t!sJ%ai2b2t!sJ%bi2c2tp!s2$ci2d2g!s2%di2e2s!s2%ei2f2ra!s2$fi2g3RN!ws%go").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma get_current_thread_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ctx t lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 16 ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  rw_cells asegs m AddrAU.d__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m AddrAU.d__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)] ->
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
        F (Z_to_bv 64 AddrAU.f__ZN6__asan16GetCurrentThreadEv) fc None m (seg_rom asegs)).
Proof.
  intros until lo. intros ST CEIL LO MI -> TI TK T88 TSD CT C0 C1 RIMG RSTK RCTX.
  unfold ATP, ATP88, ATSD in *.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 16%nat ST.
  step. step. step.            (* [comment removed for export] *)
  step. step. step. step. if_false.  (* [comment removed for export] *)
  lstep. step.          (* [comment removed for export] *)
  do 7 lstep.           (* [comment removed for export] *)
  step. if_cases K; zify_cond K; [exfalso; lia|]. step.   (* [comment removed for export] *)
  step. step. step.            (* [comment removed for export] *)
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
        F (Z_to_bv 64 AddrAU.f__ZN6__asan10AsanThread9stack_topEv) fc None m (seg_rom asegs)).
Proof.
  intros until bot. intros MI -> TB SW B0 BT TT T0 TC RT. atop_facts.
  lstep. step. step. if_lit.  (* [comment removed for export] *)
  step. step.                  (* [comment removed for export] *)
  zstep. zstep. zstep.                 (* [comment removed for export] *)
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
        F (Z_to_bv 64 AddrAU.f__ZN6__asan10AsanThread12stack_bottomEv) fc None m (seg_rom asegs)).
Proof.
  intros until bot. intros MI -> TB SW B0 BT TT T0 TC RT. atop_facts.
  lstep. step. step. if_lit.  (* [comment removed for export] *)
  step. step.                  (* [comment removed for export] *)
  zstep. zstep. zstep.                 (* [comment removed for export] *)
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
  split; [let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AKit.nth_error_upd_other; lia|];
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
        F (Z_to_bv 64 (addr! (AddrAU.f__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj + 0xc0))) fc None m (seg_rom asegs)).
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
      zstep. zstep. zstep.                                         (* [comment removed for export] *)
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
        { intros i Hi. rewrite (OLD i) by lia. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AKit.nth_error_upd_other. lia. }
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
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer18BufferedStackTrace10UnwindFastEmmmmj) fc None m (seg_rom asegs)).
Proof.
  intros until tr. intros ST CEIL LO SPS MI -> -> -> -> -> -> GPG PG [szj SZC] TB LTB UC B0 BB BT BA TOP SB PC RIMG RR.
  unfold GOT_PGSZ, APGSZ in *.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (S + 8, S + 12); (S + 16, S + 2056)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 64%nat ST.
  step. step. step. step. step. step. step. step. step.                                   (* [comment removed for export] *)
  step. zstep. zstep. zstep.                            (* [comment removed for export] *)
  step. if_lit.                                (* [comment removed for export] *)
  step. step. step.                                   (* [comment removed for export] *)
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
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj) fc None m (seg_rom asegs)).
Proof.
  intros until tr. intros ST CEIL LO SPS MI TP -> -> -> -> -> -> INI TI TK T88 TSD CT GPG PG TT SW UW [szj SZC] TB LTB [bpj BPJ] UC
         C0 C1 T0 T1 CT2 B0 BB BT BA TOP SB PC RIMG RR RCTX RT. unfold sclr, iclr, KLS, AIMG_LO in *.   (* [comment removed for export] *)
  unfold AIMG_HI, AINITED, ATSDI, ATSDK, ATP88, ATSD, GOT_PGSZ, APGSZ in *.
  pose proof (munch_refl (unwind_impl_W sp S t) m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 80%nat ST.
  step. step. step. step. step. step. step. step. step. step. step.                                       (* [comment removed for export] *)
  step. step. step. step. step. step.                                        (* [comment removed for export] *)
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
  step. step. step. callp stack_bottom_spec; [exact MI | reflexivity | exact TT | exact SW | lia | lia | lia | lia | exact T1 |].
  step. step. if_lit.                                 (* [comment removed for export] *)
  step. step. step. step. step. step. step. step.                                          (* [comment removed for export] *)
  step.                                               (* [comment removed for export] *)
  (* [comment removed for export] *)
  carve_frame 64%nat ST.
  step. step. step. step. step. step. step. step.                                          (* [comment removed for export] *)
  zstep. zstep. zstep. zstep. zstep. zstep.                                         (* [comment removed for export] *)
  change ((Z.b2z (30 <? 1) + -1) mod 18446744073709551616) with 18446744073709551615.
  rewrite (land_ones_l bp) by lia.
  step.                                               (* [comment removed for export] *)
  step. if_lit. step. if_lit. step. if_lit.           (* [comment removed for export] *)
  step. step. step. step. step.                                          (* [comment removed for export] *)
  step. step. step. step. step. step. step. step.                                          (* [comment removed for export] *)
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
  step. step. step. step. step. step. step. step. step. step. step. step.                                         (* [comment removed for export] *)
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. unfold unwind_impl_post. do 17 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [exact SZ'|]. split; [exact TB'|]. split; [exact LTB'|]. split; [exact TR'|].
  split; assumption.
Qed.
End CANSEC3.
