(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Z_kit Z_adler32.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Z_dview Z_dkit Z_ukit Z_adler32 Zg_adler32_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum ZChkArith ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_adler32_loops () := KReplay.lz_vm "#$~HI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only3Lib4Step8rw_cellsC:!t0q4UnpW3Lib5Image5usegsC56Stdlib6ZArith6BinInt1Z3addC!y6@;bv_unsigned!y=>Z03!u@x1U@Zg_adler32_loops8az_frame!wcw5Frame3stk!vR<2le!vn=sub!vD@2!s}>t!s}=pow!zi25Logic3and!}u@Z01!vEw3Mem7mem_inv!wM}5munchK!}ZA2!}z=pro!v<0!sF81!t-B1!uV~wmono!#3jwExec8evt_step!}P~!}P07az_pos!{->lor!sC=mul!v&w6MState2MS!#37}mkR!#6F@7Z_to_bvK!#:PB2!tts6Common8PropExec7seg_romK!#<{G4tree02!sSO1!uZD1!xs<6shiftlK!#5C;1!#5^72eq00!#?D:?!s<2>!u&$!sE+>ms_svc_pendingI!sl[achine_result00!snZ=!sn'state!uK\4stepK!uAi1K!w9;1C!s@78eq_ind_r!~+~;lift!to&!t5~:interp_eff!#F:@3Sem4exec!|7A5Instr5instr09!sRHaluop03K!#I<C1!#4/@D!#4/%_obligation_1K!uKEcore!#;Kt!#4C26v_slli!u9A6bv_add!wPE5alu64!#K4H4zext!uU~!uU$8alu!uW%!zj}8step_gen!#39Y:fetch_word!#B1<bool!#B1>!sF$2!tPZ8is_ecallI!|SM0!xTBDecodeC:d!s-$_any!#BN{3ev!y_~!y_%4v_!#Ay=6modul!#E$w7ZBridgeBinr64!#Oy'_lit!t=~e6zr!t1$!uh;>pow_pos_nonneg!#>[74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uY$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!~,>uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!wo<8B!uq&C!z@@CZ!sT$Checker_sound!#73A1!sxA=!sx0C!zt<4find!#:\}A!#3X-_wrap!#ATM9!#@,~Exec6alu_o!#FOw8StepFast;sf_!#T`&!#DtM:!tc~st8sf_congT!#D/~!#D/%add!#D/A9bv_!y<%!#?HY=ov_read_bytes!|H<3nat!~u>!sE$!#H=A:bv_extract!#`,=N01!u@K6BvBase@le!u3%_to_word!#:u;9add_assoc!#Nd76!#Nd$!#XbwCells6c!w'%!t/|4cell!#cf|3le8!t&{8load_u64!#EcwStep@!#mw&!{V%atI!wN~ell00!xW~!xW$5!zi}7cell_atI!~P@0!tO}5csize!}^<sym!zH{2wa!#Jm<of_nat!zb|=wa_of_!#W?%!#\:;trans!tS|D!#?_'!#Xo&!#VaC!#V9's!#V9~!#V9%9b_add!t8w!#>#/<sf_load_goal!#?eM6!sRHmsize04!u8~st?sf_install!u@$I!#]rI0!x[I9bvmap_set!#D4~t;sf_pair_eq1!t7~!t702!w^~!w^%load8_direc!v]~ast=sf_addr_zto!#3Y97f_equal!tV~st6!tV$!x0~ast7sf_refl!#?&|!#5h&lit_self!#8x;7add_0_r!#NrM!#gy~!#eJ+addi!#4|M!#Cww!#xq$;stk_release!#\%?3!sD@!#XhE4!sIE3!#@Y|:!#EL$!#@^$!tV4;ZifyClasses;rew_iff_rev!sQB5mkrel!#>`8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#[~H1!#o[End!sKEnot!#p$D2w!#4Bw!#Zc%6ret_p!#uZN!#Lox!$-|'done!#z\9x!$#1;x00!$/X~!$/X-;shl16_small!tB~!tB09PC_AZ_FIN!wBs1Z7ZChkAdl4RLIM!t,}8RQ_bou!#Wdt!t1,2RQ!u6~RH!u6~!u6&H!u6~RT!u6~!u6&!#bQs1Z9ZChecksum5ABASE!#4WM!$6U~!$6U$v_auipc!#CT{F!#RG6_r!#eHDconca!#RF~!uv%b!uv&!$L?~ge>ro!#^V%image!t<~mage:ro!#f+%bC!#\J:6length!xf|8!uh'!t0w2FP9!#J?%eq!u9|@!w{+!#cS%!}C~!}C'mulhu!$?NAr!#BOD7mul_div!#XuHulop!#AJt!uT4m!uT%!#5UMB!tb~!tb$5v_sub!#PNM!#77~!#77$alu_sub!t6~!t6$6v_srli!#Jp59SatDivModCZ_mod!$,{%!s,&!#T;<div_mod!#ME73no!$Mv=div!sC<=mod_pos!#>8$!#jI;:comparison!$87=!sL/2!#Hp7!$1+$!#Ktw9LiaTuning9zify!#JD%!wE4!$1p:3!#O>C5Psatz06!sOK2!tLN2!s{K5!sOK7!sOK!#VW>3Pol!#WC7!u>;!$2tF7!#WpD!$3?F3!#OO75False00!#3zM7!~j~!~j$!$Cn$r!$Cnt!#6m5add!#6A~!#6A'!t6~!t6'5v_lu!vR~!vR&b_lu!#b+N1!#@5~!#@5%addiw!$L@H32!sNFlow3!#<I~!#<I$w!u-%!vjN;!yZ~!yZ'!$awy!$Eb&9zr_!#De%!t4~:zr_mod_any!#EJM!zi~!zi%5m!v}$!#]z~!#]z,3azq!t:~!t:06az_fin!$jC~!$jC2red1!#ae~!#ae5MOD".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Lemma land_ones64 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Ltac br_norm K := zify_cond K; rewrite ?unsigned_lit in K by lia; rewrite ?land_ones64 in K by lia.
Ltac br_true := let K := fresh "K" in if_cases K; br_norm K; [clear K | exfalso; lia].
Ltac br_false := let K := fresh "K" in if_cases K; br_norm K; [exfalso; lia | clear K].
Ltac br_cases K := if_cases K; br_norm K.

Definition PC_AZ_FIN : Z := 0x1b280.      (* [comment removed for export] *)
Definition PC_AZ_MOD : Z := 0x1b238.      (* [comment removed for export] *)
Definition PC_AZ_TAIL : Z := 0x1b214.     (* [comment removed for export] *)
Definition PC_AZ_TAIL1 : Z := 0x1b218.
Definition PC_AZ_BYTES : Z := 0x1b21c.    (* [comment removed for export] *)
Definition PC_AZ_DO16 : Z := 0x1b100.     (* [comment removed for export] *)
Definition PC_AZ_NMAX : Z := 0x1af48.     (* [comment removed for export] *)
Definition PC_AZ_IN16 : Z := 0x1af60.     (* [comment removed for export] *)
Definition PC_AZ_SHORT : Z := 0x1ae44.
Definition AZ_TRAP : Z := 0x1b2c4.    (* [comment removed for export] *)

(* [comment removed for export] *)
Definition az_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition az_frame (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) : list cell := CB 24 j :: az_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.

(* [comment removed for export] *)
Definition az_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v lo : Z) (m0 : mem) : machine_state -> Prop := adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc v lo m0.

Lemma shl16_small : forall b, 0 <= b < 2 ^ 48 -> b ≪ 16 mod 18446744073709551616 = b * 2 ^ 16.
Proof. intros b Hb. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. lia. Qed.

(* [comment removed for export] *)
Ltac az_epilogue FR STK sp := do 14 zs; release_frame FR STK (bv_unsigned sp); zs.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_fin : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (q1 t0 t1 t2 q8 q9 q10 q11 q12 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (a b lo : Z) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -128) (az_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j) ->
  stk usegs m lo (bv_unsigned sp + -128) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
  0 <= a < 2^16 -> 0 <= b < 2^16 ->
  mem_inv usegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono usegs m0 m ->
  evt usegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z.lor (b * 2 ^ 16) a) lo m0)
    (MS (mkR q1 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 q8 q9 q10 q11 q12 (wz b) (wz a) q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_FIN) fc None m (seg_rom usegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_adler32_loops ()) [] "#+-tp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%Bg002;Q!u=$2gS1;!u4$!u+&<O1S1=Q1:O2Q10Q11Q!u0%>O1S1?!sc%3LS1@!sD'5!s^%AO1pB1!vE$BQ1Bg003nS1CQ!s%$g004LS1DQ1AO1S1Eg004lg006NS1Ff5g0083S1Gg008PS1HQ19f`O2g009:S1I!tm$!vX$JO1S1K!s@%Xfaf]f\f[fZfYfXfWfVfUfTfSfRf0O>O4g00;IS1LQ1Ff6f2Q1GQ!t%%aO2Q1KO2!sI$<gS1Mf3g00=CS1N!sI&b!t2$=`S1OQ!tD%PO2!s:$>>S1Q!sL&c!s8%ZS1RQ1O!vd/S!s6$;!s%1!sB&TO1S1UO1!s4%VO2S1W!so$?7S1XQ1Mg00?RS1Yf7O2Q1Qf7Q1RQ!sy&!ya$ZO2S1[O2O2S1\Q1\g00@0S1]Q1Ff;!sq$APS1^g00C0S1_g00CPS1`!wR%O2S1ag00D0S1b!s9%f8!uG&g!v3&DPS1cQ1aO1S1dO3f;f<O3g00E0S1eQ1Ff<f=!s7$FPQ1Fg00H2S1ffjfifhfgfffefdfcfbfaf`f_f^!wo&@f?g00IbS1gg00J?S1hf;Q1[O2f<O2f:f=OES1ig00J\S1jg00L:S1kfZg00MXS1lQ19!x5,i!x5'2S1m!tF$!xu2Q!sW$f;O2S1n!s3&<O2S1ofQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAOOS1pf@!s\%!xK'!s%5;!s+-2!xV'2!x\/qO1S1rO1S1s!xa%!s=%tO1S1uO1S1vO1S1wO1S1x!sG+2S1y!vJ$N>S1zQ1:O1S1{f>g00N`S1|Q1FO1O7S1}Q!vE$PHS1~!~:$!s+?g00Q5!ss%20g00QbS21Q1:fAO2Q20O4Q!s5%QO2S2!s80WO2S23!sr&20!s<&I!s]&S24!sP+hO2S25!tJ0!sV+M!sV+6!s8&SO2S27!sN3E!sN+8O4S29!t'+ZO2S2!uU7!sa+O!sa+;!s8&UO2S2<!sN3G!sN+=O4S2>!s=&YO2S2?!t%9K!sY+@!s8%Q1nO2!sL3C!sL+AO4O4O4Q1{!w\<!s\+P!s\+B!s8&VO2S2C!sN3H!sN+DO4S2E!s=&gO2S2F!t%9L!sY+G!s8&RO2S2H!sN3D!sN+IO!x=+Q1m!uY+!t+8N!s\+J!sX'lQ19g00RDS2K!}`%!vG$S2LQ1ZO2O2!vS5F!sl+M!xZ+XO2S2N!tD9J!sV+O!tD'oO2S2P!sO3B!sO+Q!wT%O4!~26;Q!}102Rf?Q1{f>Q!|w,2Sg00RdS2Tg00S?S2UQ1@!|Y&Vg00SYQ1}O1Q1{O3Q2Ug00T_S2Wg00UgS2XO1g00VnQ1FQ1}O2S2Yg00WjS2ZQ2XQ2!{m$[O3g00Y2S2\Q2VQ1{O2g00YLS2]Q2WQ!sk&Yj!td'g00[Q!#6|$]7!uJ-4O1S2^O2S2_g00]^g00^JS2`g00_6S2aQ1=!ur'<O1S2bO1S2cg00_YS2d!sD-;!#589!#5>'7!#4}'2e!#52+!s9'fO1O2O3Q!t@,rO1Q!t0+!sY$!sF'1Q1qO1S2gQ1ZQ2dQ!s/$O2O3S2hO4S2ig00`LS2jQ!#7;$y!wh$O5O3f>O3O2!v?'Q2U!s1'f0Q!v|%1j!}6<!yD&QQ2H!#5D%NQ2O!zA+iO2S2k!sL'!{G&fTO2S2lQ2MO4S2m!sS+[O2S2n!sS'EQ!#4V'2GQ2PQ!|d%O4S2o!~pC!zq'pQ23Q2!sZ$qQ25Q29O4S2r!|v/!#;S+jO2S2sQ1KO2S2tO2S2uO2S2v!t+1;!sc0!}V,!|L$w!}V,2=O4Q!#5_'!#5G+lQ19f=O2S2xO2S2yQ2AO4S2z!|i&AQ2Rf@Q1{f?!|J,O2S2{O3i201mpB0120Q2]!#:+$a5Q1nQ1HQ2gQ2h!~x%:!x2-!x03!vZ/2rQ!uT:f0O2S2|!u;+!tm,g00b\S2}!uj$yQ2_O3!t}6Q!t}%11b!t}$1Q2\!t_,[!}L$cAS2~Q2`Q1ng00ci!zo$9Q2hO3!}|$dTQ1n!uI%6Q!~K$f=!~[$!z|-!#3f+!{i$>!#D`,!|y/2Q!|X$!|k130!|W$>Q30!|4$31Q2iQ2^Q2\Q1@Q1?O1S32!v,$?Q31O2S3!|4$UQ32g00gaS34!t^$yO2Q33O3dQ2\g00hcS35g00iCS36O2S37!sZ$!s9$cS38Q31O1Q36!sW%!t9$`g00jcS39!#E1$3:O1S3!wP$3:Q1bQ!s?$!tl%O4O2S3<!tW&;g00kOS3=!s{&<O3dO>O6O4!y6$Cf;!#JW$l@S3>!t{$ffk!#E9AAf@Q1gQ1hf<!#C:<!s%%JO1S3!vF$@O1S3A!v~1BO1S3CO2!{S$3Df;f>OES3E!zJS!|x+f0!|l5!|FB3i221z!zB$2!|A+m]!sy,;!sy$S3FO2S3G!}|$!|N&1:f0!#3$&gg00oBS3HQ2Kf<!sY&I!v=C!s%~!s%<3B!{O3!s$uS3JO2S3Kf=O2O2S3LO3!~D']Q1CQ3HQ3F!#N-,8O1S3MO2S3NO2!{0$U!xE,1gf0!#6A%2x!xK&!sx+!wz%Cf<!s\5!t4$IQ3NO2f0!s\4\!sQ4FQ3J!#M:$O2S3OO2Q2wg00obS3Pf<g011QS3Q!s0$34S3!u3%VO2S3SQ1QQ1YQ1SO2S3TQ1M!s4$VO2!s?'WO2!#Tf$!#Tl%3U!sK'!sY$Vg013\S3Wg0148S3X!t&%f1!t~$000i232Ha!u2$3S3YQ3VQ3W!si'!t'/!sF$ZQ!tl%!vq%[Q!ta+3M!ta+3N!ta3\!s|&!tL%3M!tL,!tF']!tF0!sh0!sF$^!tF&!{d%_!tF,1Z!v%,[!tF3`!tF01Z!tF5a!uf1[!tF3!#Sg$cg014\S3cO1Q1DQ3cO1g015HS3dQ1Cf1O2S3eg015fS3fQ1C!sE$6DS3gg016hS3h!s;'7SS3ig0182S3jQ3jg018RS3kg0192S3lQ!sQ&Q3iQ!sG$Q!sB%VS3m!sB:::S3nQ1Cg01:eS3o!u$$YO2g01;HS3pg01;oS3q!s>$3O2S3rO4g01<RS3sO7S3tQ!t&9Q!s}$Q3rg01=2S3ug01=YS3v!s<$!t6%!yz$wQ11Q16O1O3O4Q3sO7O7S3xQ1zQ3jO1Q!uM9Q!tGEQ3uQ!t=&wQ19!t,-O8g01><!sd,kO2S3yg01>^f0f!}<$35g01?PS3z!#:P%5g01@0f0f!}h$zO3dg01@\!vO%f!u4$S3{i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!yh$7S3|!su$X!yh%f0!#[H$0Q!#[5%3}!sB,!yM$~Q1Qf1!{X$!z:07S40f0fCf;O2S41i287__arith!tE$8i297__sat64!s7$9i2:!s7&5!s7$:i2;!s7&6!s7$;i2<!s7&7!s7$<i2=!s7&8!s7$=i2>!s7&9!s7$>O2O2O6!#5y%3GO2S42g01A;Q3FO1O6!#5n242Q2w!#5g$OO3eQ2~g01BhS43Q!#;#$3S44g01CT!s6&2!sj+44Q3OQ1:eO3g01E;S45Q1FQ3E!#=FV3IO2S46!#=BI!#CF<!#MM4!sA2!s>2TO1S47O1S48!#:O'49!#:b34:!s95;!#D@%4;O2O3S4<g01FdQ4!#N?&2c!#N:+!sf$!#NZ+!sA09!#Nu2!t^%=!sI&4=O2!{O$4>Q2^!#AES3L!vr9!#_M5;Q1wO1S4?!u\+2S4@!#A]3!}`$!#Fi&4<O2S4A!#Fi&Q!#Fd$2RO2Q4AO3dQ!#FO&Q38Q4<!#FJ-!#F24!uX$O4O2S4B!#F2&Q3=!s^%4B!~]%GPS4C!u_$:!#P~KAQ27!#OJ$4D!u~$@O4S4!#Zk&jO2S4FQ2>O4S4!#ZR&\O2S4!#ZR'qQ!#Px+6Q2yQ28O4S4IO4S4JO4S4K!#PrB!#RN$S4L!#RQ&S4MQ2kQ2mO4S4N!#Pr8kO2S4O!#Pr$4PO2S4QO2S4R!t+1BQ2|Q2DO4!#Ra0!#PO,!~u$S4SQ2!u$$T!xt&BQ4@fAQ1{f@!#NM-i2?1tpB012?Q2~Q43Q46Q2xO3Q3Lf0O5!#C?%!#Ij$[O2S4UQ1CQ!#JR'l!#JTABfA!#JR%=Q3CO2f>O2S4Vf<f?OES4W!x?,!vu/4NQ!uo6!vT/gf0!u`%O2!v,+!ubB3!#Ic01I6S4XQ2ug01J]S4YQ11!|%$qO1S4ZO1S4[Q2aQ4[!|H1!#mr&4\O1S4]Q2dQ4[Q4]!~w%^O2S4_!#JI+`Q2VQ1:O2S4`Q1b!s4%Q1@Q1EQ2Vg01KES4aQ1Ff@f0g01LJS4bQ!s%7g01Li!#4H4c!#Xr&g01MHS4dQ19g01N1S4e!s1&OS4ff0O1O4S4gO2S4hQ1{i2@1xi2A2bsn10112@00021012A0!#LL+!x#%1[!x#%O2S4iO4!u>,!|M%lO2S4j!sZ&4VO2S4kO4S4l!#It&S4m!w<%!{Z,2tQ4_!x+$4mg01OOS4nQ2sQ1KQ4]O3!vZ$C!sO$sQ1IQ15O1S4oO2!sb'!w5$g01P2S4p!sQ&4OQ4oO2S4q!#J3%!w97Q!w4%!#5k%f0O2S4rQ!ve$!v6$!v'B>!v'%?!v'%s!v'5mO2S4t!sZ2!{`$?O2S4uO2S4vO4S4w!zO0@Q1EO1S4x!sm$Eg01PNg01QoS4yfl!#7G$Q4x!uL;f0!u4<!ts$4wO3i2B1o!tA$B!wT%fl!zd&!sx/2|!sX,!#Z@+4`Q4l!#7M$!sS/4jQ!y#$4lO3eQ!z:$Q!z5$Q4fg01SP!u1&4g01Tl!s3$6!wG&!#gO&4qO2S4z!wH$g01VM!sC%4PQ1_g01X7S4{g01YXS4|Q!|%:!s%=c!|?3!s$3S4}f;O2Q1_Q4{Q4yf]O1!s3,^!s3/_!s3/`!s3/a!s3/b!s3/c!s3/d!s3/e!s3/f!s3/g!s3/h!s3/lO1Q1cQ4{O1O3!s$=S4~!vHU!s%~!s%~!s%]}!xx450!s951!s952!s953!s954!s955!s956!s957!s958!s95!#F445!#F445;!yK'4cQ4zf:!#b4%4{O1Q21!yk,O2S5!#ao%!sE&g01[9Q4~Q5;O2Q5<O3eQ2\g01\[S5=Q4c!sT%!s1$g01]:!sp'1O3eg01^ZS5>!#:3$_6Q1GQ4Pg01`QS5?Q5;O1S5@O2S5AO1Q4zg01a1Q4qQ5Ag01bXS5BQ1CQ4q!s:%!u+$CQ4qO2Q5>Q1CQ5A!s@$>!#8F+1GQ1KQ5@O2O2!sE$n!s<$!s9$3O4O4O6!s-$<O!t\&Q4]O2f0O6i2C1HpB212C!#Bp1Q2uO2!#:D%g01c6S5C!#:V'6Q!#i_$2ug01ddS5DQ4[Q19Q4^O3S5EO3S5Fg01eOS5GQ2uQ4[!sA$!#Mh$!#6B,g01g9S5HQ1Ff?Q5FQ4cQ1EQ4gpB012AS5IO5!#O%,U!#_A$O4S5J!#9q2kO2S5K!#M{&D!sL%L!x%$!tA$5JQ5LQ4`eO3Q!#N~$4W!#B[P4i!#BMI!#Ns9!#KE-!s52;!sA64\!{4/M!{G5N!s95O!#Nh%5OO2O3S5Pg01hcS5Qg01iOS5RQ3z!#v4,3!#v4-!sv$!s\$S!sI'S!sD-M!#N{%4^O5S5T!#N`/!vY&GQ4jQ4JO4S5U!vpI!w{$V!vs0S5WO4O4S5XfB!#Nz3;Q!#Nr/5Y!#Fg3S5Z!#Nu/5PO2S5[!#Nu14@O2Q5[!#Nu25P!#Nu@!um$O4O2S5\!#Nu-!s^$5\!#Nu$j;S5]Q1F!tb'f@!|<&4QQ!|%%^Q4cQ5I!#?h%ZQ1`g01khS5_Q1BO2S5!|/$!s4$Q2jg01lQS5!wX%:Q5Sf0!vl0!s+52IQ2l!#ND$5bQ2:Q2GO4S5cQ5KQ2EO4S5d!|C&]O2S5e!wo'MQ!#On+JQ4S!#z#$5fO4S5g!$,ED!#Q/%5h!#Q/&Q!#Pz&5i!#O\8lO2S5j!#O\$5!xz$!s8$m!t%1p!yD'sO2Q!$2-$!#QY-!#Od,!#Eo$5n!#Qk$5o!}Y%O5fC!wI'@!#w@$BQ1{O5fAO4O2pB012@!#Sh%5ZO2g01mA!#3b%!#4I$@Q!wz'O5S5p!#D$$Q4kf0O7Q!#TR@5dQ4tQ5gO4S5q!v`,5iQ!u]6|!uU+!u2'fCQ5Y!t}$fA!#Qp-!#Qk%!tT$g01nj!t~'!tk1O5O;!#5D+!|a$!|B4!#4\B!#4e1!#4\9!s%%48O1S5rO1S5s!#4@$t!#4I&u!#4\4v!s95w!#4o&w!#49$xQ5QQ!#4e25!#4e/v!#4e&y!#4e6u!#\b+!#R&$5sO1S5z!#Qp%5z!sb%{O5S5|!#5'/!#4r-!s+/4LQ25!#X#$5}!#X#'5~Q4RQ5WO4S60O4S61!#4m5!vT+vO1S62O1S6!#At+2S64!#4}465!#4}0xO2S66!#4}15YO2Q66!#4}3x!#4}A|!#4}&67!#4}/xO1Q67O3dQ!#4x<!#>1&5{O3O3S68!#5'%h!{q&!#4s0Q!#4n+y!#4n'!{wE!~V%vO2S69!|&0S6:!~925Y!~9B65O2S6;g020SS6<!#N$'4~Q5:fhQ68!#DR9h!yY$2g022@S6=Q68!#BV&I!$Fs$6>O2S6?!#B:%5?Q5:O1O2Q5BQ1:!sU$!#5M&4P!z0$S6@O2S6!#bz&6?!sS8!#Bf$4QO2S6B!zh%2Q6AQ5GQ4Q!z{${O3Q5C!s|'O6g023kS6!$LH$!#5k%O1S6DQ6@!#DZ0!ss$S6E!#Dv%6EQ6@!#Df,zO3O4O6!sx$4HS6FQ4OQ6>!sB$!vC%CQ6>O2O5O5O:g025lS6GQ6;O1!#3w-!{k$!{<4!#AUK!#3wE12Q1rO1S6HO1O1S6I!#3S,6J!#3f36K!s95L!#3y%6L!~i$6M!#3y6;!$:[$6N!#4%-!st$!sZ$O!#4%5!tM$!#4%/6IO1S6P!#4%%6P!sb%QO5S6R!#B-;!{y3F!$6v$6SQ2nQ4IO4S6TO4S6UQ1{Q!#4%$V!#Ap7!#3q0W!#3q5X!#3q/6MO2S6Y!#3q164O2Q6Y!#3q26M!#3q@!uW$!#3q$Z!#3q-!s^$6Z!#3qH6Q!#3q$[!#3q%g!#3qA6O!#3q7!s+/5hQ2k!#jD$6\!#@>'6]Q5mQ6:O4S6^!#3l/64!#3lBXO2S6_Q!#3g19fgQ6[!#3g9g!#3g$Q6=Q6[!#3b,2Q4ZO1S6`O1S6aO2S6b!#3j,9!#3j-[!#3j/6PO2S6cO2S6d!#3j&b!sS86B!zF%2Q6d!#3_+6Q!#3_'!sD$6Q!#3Z'6DQ6c!#3R/!sf%S6e!#3R&eQ6c!#3R+6P!#3R&Q!#3M%aQ1KQ59!#3M&a!#3M&Q6GQ6_!#3H1VfBQ!zk4!#@AE!#39-!#3H?!v|%fO1S6gO1S6hO1S6!#h9%S6j!#364k!s95l!#3I&l!~1%m!#3I62Q6NO1S6n!#3I/k!#3I&o!#3I6j!#3I3!tr$p!#3I&p!sb%qO5S6r!#3I/6!#@L,!#@&$!{c5!$KR'fO2S6s!#I5$6tQ!#NP%S6u!#NS'6vO4S6wO4S6x!#@g8;Q!#@_$yO!#3l,z!#3l5{!#3l0mO2S6|!#3l2WO2Q6|!#3l3m!#3lAr!#3l'}!#3l/mO1Q6}!#3lIq!#3l$~!#3l%f!#3lBo!#NO1!#Ii$!s2&}Q4HQ5fO4S70O4S71Q1{Q!#3[2W!#3[B{O2S72!#3[28ffQ6~!#3[9f!#3[,~!#3[,7O1S73O2S74!#3S,8!#3S-~!#3S0pO2S75O2S76!s?&74!sS86B!zP%2Q76!#3S,q!#3S+p!#3S375!#3S0!sf$S77!#3S%77Q75!#3S,p!#3S173Q1KQ58!#3S%73!#3S-72!#3S1xfBQ!zR4!#?uE!#3SK!s;&<O1S78O1S79O1O1S7!#b},S7;!#3G37<!s95!$%L$>Q7=!~B$7>!#?}86NO1!#3W-!sq$!sW$?!#3W5!tJ$!#3W/7:O1S7@!#3W%7@!sb%AO5S7B!#?z5!s+%4EQ4!$Zr9eO2S7C!#3Q$7DQ2<Q2=O4S7EO4S7FQ4jQ6TO4S7G!{n$wO4S7H!#@=8!#3O-7I!#3O47J!#3O/7>O2S7K!#3O2zO2Q7K!#3O27>!#3O@!ur$O4O2S7L!#3O-!s^$7L!#3OH7AO3O3S7M!#3O%e!#3OA7?!#3O'!#3,$!#7p%]!#M02!w9,F!w/&NQ!#M6%S7O!#M9'7PO4S7Q!#3q0z!#3qA7JO2S7R!#3q27feQ7M!#3q9e!#3q+7M!#@N/12Q2bO1S7SO1S7TO1S7UO2S7V!#4%,7!#4%,7M!#4%/7@O2S7WO2S7X!#4%&V!sS86B!zz%2Q7X!#4%+7A!#4%'!sD$!#4%1W!#4%/!sf%S7Y!#4%&YQ7W!#4%+7@!#4%2UQ1KQ57!#4%&U!#4%/R!#4%0!{K$!{+4!#YqH!#Lu-!#4%9!vy%Z!#3@$[!#3I&\!#3\4]!s95^!#3o&^!~Z%_!#3o57S!#3j/]!#3j&`!#3j6\!#3j3ZO1S7a!#3j&a!sb%bO5S7c!#3j/!~t%!#<:/}Q!$]}'!#3p1dO2S7d!{g&eQ!$^6&7fO4S7gQ4RQ6vO4S7hO4S7i!#Z+;!vj%uO1S7jO1S7kO1S7lO!#4&,m!#4&5n!#4&0_O2S7o!#4&17IO2Q7o!#4&3_!#4&Ac!#4&'p!#4&/_O1Q7p!#4&Ib!#4&$q!#4&%d!#4&B`!#g|7!#gZ$!#46%tQ2C!#DG$7rO4S7sQ4tQ!#@d$tQ1{Q!#3q17I!#3qBnO2S7u!#3q26fdQ7q!#3q9d!#3q,q!#3q+6fO1S7vO2S7w!#3a,6!#3a-q!#3a0aO2S7xO2S7y!#3a&w!sS86B!zq%2Q7y!#3a,b!#3a+a!#3a4x!#3a0!sf$S7z!#3a&zQ7x!#3a,a!#3a2vQ1KQ56!#3a&v!#3a/u!#3a1ifBQ!zc4!#Y[H!#3aE12Q6n!#30${!#3=-|!#3P4!$#<47~!#3c&~!~S$80!#@T82bO!#@T0}!#3h%81!#3h6|!#3h3{O1S82!#3h%82!sb%3O5S84!#@T5!#?o$!{=&S!#me+!#3h1cO2S85!#3h$8!$@[+87O4S8!s0$9!{^$hO4S8:!#@T7!#3P/8;!#3P48<!#3P/80O2S8=!#3P2mO2Q8=!#3P280!#3P@!ur$O4O2S8>!#3P-!s^$8>!#3PH8!$/|$8?!#3P%c!#3PA81!#@T+t!#7u2!#YZ$7EO4S8@Q5mQ7PO4S8A!#3?0m!#3?A8<O2S8B!#3?25fcQ8?!#3?9c!#3?+8?!#3?+5rO1S8CO2S8D!#3?,5!#3?,8?!#3?/82O2S8EO2S8F!s?&8D!sS86B!zH%2Q8F!#3?+83!#3?'!sD$!#3?08E!#3?/!sf%S8G!#3?%8GQ8E!#3?+82!#3?18CQ1KQ55!#3?%8C!#3?-8B!#3?0!zq$!zR4!#YRH!#3?93@!~U$8H!~h48I!s95J!~{&8J!}f%K!#?`69!~v/!sl$!sR$L!~v6!tE$!~v,3M!~n&3M!sZ%MO5S8N!~n0!}x%!zm&g!#Xu+!#XI$!~t8bO2S8O!~t&PQ!$JJ&8QO4S8RO4S8SO4S8T!#Xu:7kO1S8UO!~v-V!~v6W!~v1KO2S8X!~v28;O2Q8X!~v4K!~vBN!~v+Y!~v0KO1Q8Y!~vJM!~v%Z!~v&b!~vCL!#?H1!#>~$!s2%!#Xu$!s>&e!$#a'8[O4S8\O4S8]Q1{Q!#3/18;!#3/BWO2S8^!#3/24fbQ8Z!#3/9b!#3/,Z!#3/+18O1S8_O2S8`!#3/,4!#3/-Z!#3//3MO2S8aO2S8b!#3/&`!sS86B!za%2Q8b!#3/,M!#3/'!sD$!#3/1a!#3//!sf%S8c!#3/&cQ8a!#3/+3M!#3/2_Q1KQ54!#3/&_!#3//^!#3/1TfBQ!zc4!#Y-H!#3/9!#~V$S8d!~t5!%'648f!#3/&f!~#%g!#?+878O!#?+/8!%'N%S8h!#346d!#?+2!#8[$i!#?+&i!sb%jO5S8k!#XZ;!s+%!$X|$!#301!xj$!$0W%8mO4S8n!#;E+oQ4jQ!#?+$p!{B$SO4S8q!#?+7!#340r!#345s!#340gO2S8t!#342VO2Q8t!#343g!#34Ak!#34'u!#34/gO1Q8u!#34Ij!#34$v!#34%a!#34Bh!#34'!~Y%!s2&@!#XZ+!#X8$!s>&6Q!$1l&8wO4S8xO4S8y!#340V!#34BsO2S8z!#3423faQ8v!#349a!#34,v!#34+!#Ef${O2S8|!#34,3!#34-v!#?=0iO2S8}O2S8!#e$&8|!sS86B!zY%2Q8~!#34,j!#?=+i!#344}!#?=0!sf$S90!#34%90Q8}!#?=,i!#342{Q1KQ53!#34&{!#34/z!#341qfBQ!zc4!#X9H!#31-!#34,!#qF$S91!~y49!$Jo493!#34%93!}w$94!#3456`O1S95!~l,!so$!sU$6!#325!tH$!#q?0fO1S97!#32%97!sb%8O5S99!#?H0p!$2e>!#381`O2S9:!#38$9;O4S9<Q2kQ7fO4S9=Q4RQ8RO4S9>O4S9?!$3$=7jO1S9@O1S9!%+m+2S9B!#3B49C!#3B/94O2S9D!#3B2rO2Q9D!#3B294!#3B@!v&$O!sx$E!#3B-!s^$9E!#3BH98O3O3S9F!#3B%`!#3BA96!$@p=!$@_$8PO4S9GQ5KQ7rO4S9HQ4tQ8\O4S9IQ1{Q!#3B2r!#3BA9CO2S9J!#3B22f`Q9F!#3B9`!#3B+9F!#3B,ZO1S9KO2S9L!#3B,2!#3B,9F!#3B/97O2S9MO2S9N!s?&9L!sS86B!zi%2Q9N!#3B+98!#3B'!sD$!#3B09M!#3B/!sf%S9O!#3B&OQ9M!#3B+97!#3B19KQ1KQ5!%+k$CQ9K!#3B-9J!#3B0!{:$!zc4!#WrH!#3B9!#d=$S9P!#3/4Q!s95R!#3B&R!~/%S!#?P84ZO!#?P/!sq$!sW$T!#3D6P!#3D27TO1S9U!#3D&U!sb%VO5S9W!#?P5!#>k$!s8/!$2$$!#3D1_O2S9X!#3D%Y!$;3$87O4S9ZO4S9[Q1{Q!#3A$\!#?M7!#310]!#315^!#310SO2S9_!#3119BO2Q9_!#313S!#31AW!#31'`!#31/SO1Q9`!#31IV!#31$a!#31%_!#31BT!#31'!~V%!#375hQ2kQ8mO4S9b!#CE'9cQ5mQ8xO4S9d!#31/9B!#31B^O2S9e!#3121f_Q9a!#319_!#31,a!#31,:O1S9fO2S9g!#31,1!#31-a!#310UO2S9hO2S9i!#31&g!sS86B!zV%2Q9i!#31,V!#31+U!#314h!#310!sf$S9j!#31&jQ9h!#31,U!#312fQ1KQ51!#31&f!#31/e!#311\fBQ!zc4!#WdH!#3193?O1S9kO1S9l!~y5m!s95n!#34&n!}w%o!#?P6H!#3//m!#3/&p!#3/6l!#3/217O1S9q!#3/&q!sb%rO5S9s!#3//!~<%!s2&=!$1f2!$1K$!#351!zF$t!#35%u!$Y8$8QO4O4S9vO4S9w!#Wi:!#??$!%VW-9y!#345z!#340oO2S9{!#342]O2Q9{!#343o!#34As!#34'|!#34/oO1Q9|!#34Ir!#34$}!#34%^!#34Bp!#??1!#>u$!s2&<Q4HQ8[O4S9~O4S:0Q1{Q!~{3]!~{CzO2S:1!~{30f^Q9}!~{:^!~{-!#I^'I!$89$:2O2S:3!~{-0!~{/}!~{1qO2S:4O2S:!$dd&:3!sS86B!zJ%2Q:5!~{-r!~{,q!~{4:4!~{1!sf$S:6!~{&:6Q:4!~{-q!~{2:2!~{$0!~{&:2!~{/:1!~{2wfBQ!zR4!#WXH!#KJ:h!~R$:!$my4:!$my4:9!~x&:9!}h$::!#?-6s!~x/!sl$!sR$;!~x6!tE$!~x,!#L$$!s/$!sZ%<O5S:=!#WK;!#Vw$!s2%!$0d$!~j+5e!~`%:>O4O4Q4jQ9Z!$`:$9vO4!#>f8!~X/:?!~X5:@!~X0::O2S:!%4i29yO2Q:!%4i3::!~XA!u\$!~X$:!%4i/!s^$:B!~XI:<!~X$:C!~X&]!~XB:;!~X+!~6%!~R&c!$0i2!$0X$!#B['wO4S:DO4S:E!~f1y!~fB:@O2S:F!~f24}f]Q:C!~f:]!~f,:C!~f-IO1S:GO2S:H!~f,4}!~f-:C!~f15O2S:IO2S:J!~f'H!sS86B!z@%2Q:J!~f,:<!~f,5!~f5I!~f1!sf$S:K!~f'KQ:I!~f-5!~f3!s\$4}!~f'G!~f0F!~f$!%/U$4X!t^$YQ!%3Q+!$SB&1!$SB$:LO2S:M!%VZ/f!%0G+:N!%0G24PQ:!#f$$:N!tr,1P!%0B-4OQ1Y!%0:$4P!t8&Q!%05'5j!sD$S:OQ!%SB'4rfm!%-N&S:P!%8D%5jQ!s2&!%,B+!to$m!%,2-!%2`$!sB&lflO3e!t}&5jO2g027QS:Q!%+k%:Og029;S:RQ5j!s8$1GQ5k!ts$f0O6!$wp26B!ue'!x<%!s3$6Q2~g029\S:S!|c1LO3S:TO3S:Ug02:H!x}'L!$w`&1:Q:Ufk!%FI$!#7T%1ffm!%:gACfBQ4uf=f@OE!#535!#Tv$!s2%!$,{$9u!#4z$tQ!#<y$VQ1{Q:EO4fCQ:?f!$j,0!#8d9;!#8g02!s%7;Q!%_C$S:W!#8Q4X!s95Y!#8d&Y!z=%Zg02<1Q:!$v/6!sf$!%F+,!sA/W!sA&:LO4S:[!#8E/!uc%!#4N'4jQ:D!$lx%!#CR5!uY/t!u#3O2S:\!vL2!%El1:ZO2S:]!#8%1:?O2Q:]!#8%3Z!#8%A[!#8%'^!#8%/ZO1Q:^O3dQ!%EgS8Q2<Q20!#76%6!#;$$!#7R'23Q9YO!%}y+nO2S:_!v\'bQ!$u2'7DQ5nQ2=!$pd$Q!$txA!#lb%:`Q4FQ8PO4!#\W&Q2|!sY:!$,=%:a!tX%!wr'gQ1hf?!%:a$@O!$#4$9;O4!#v,/!sX-!sK%Q2M!$ti%4fDQ:\fCQ1{fB!x2,!$r_'2~Q:SQ5lQ:TO3flf0O5g02<]Q1FfAf=!~{$!%5W$|Q4}f<!%7S-!%7F~!%7FUi!s3/m!%7SI:bf:f;Q3SQ3UQ3YQ3ZQ3_Q3`Q3aQ!%]x%CQ1cQ!%]v02>!s>$!%]y$2O2f!s:$aQ1CO1O4Q!%^#%Q3g!%Za8!%ZxBpg02??!s4$!%]1$!&6;%2S:c!%\L&PO2S:dO!%[=&!%\?+!t'HbS:e!}$$!sv+KO2S:f!sv+O8Q3yQ3{!%[0$!%Z|$!%Zs$!yO$7i2D4__x!y]%D!vF'Mf0Q1Nf1!#;<$2Q1Mf1Q1Gf!&4;&!%Zc-!s+$D!%h3&fqO2S:gfBf>O3!%Ze$!%ZZ$!%ZO$!%ZD$!%Z9$O8Q!&:W$Af=!#:^%5?g02@EQ:b!#4e$O4g02Aj!#=&&!t/$mO2S:hQ1GQ1GQ:h!uh&iQ5?!%:E;5!$Sp4:jO1S:kO2S:lO3S:m!t2&!t$%:i!w_&nO3g02B!tM%!#=}$CO1Q1Cf0!#Cm&!s9+Q1Cg02C!#=v$Cf1f0O3O1i2E1y!sR$E!sX&:hQ:h!#A+&hO2Q:lQ:ng02CX!wF'!s%/G!t</!s1:G!tn'\!tS%D>!t^+DaQ1G!t[$2!#Es'0i2F1n!s1$FQ:iQ:i!t]'iO2Q:kQ1Pg02EEQ5=!tW,5?Q5?!tO:5=!sg&5?f0O1!#G&':jQ1P!sA&!ya$<OBO<!}\@!}Y1Q3e!}<,!%f@B2EjQ!{u&!s+$3rQ:fO3Q!|m/!{s@Q!xQ'f0!yv%f0!yu$!#D'%!{V%!{P+rO2S:oO1!{LB4Q:m!%UV&!zr$!sd%nO2S:p!t,%:k!%qn$!{u%Df@f0O4!ta$2f1Q:pf0O6!sC&Cf?Q:pO4!#GA'fp!#G@0Y!#G@&!#@%%!#U4$!#EL&g02FQS:rQ19f0g02G6S:sQ19g02G[O2S:t!{W$H@S:ufqO1!%t$1!u1%pO2S:v!vK':Q!su$Q4rQ!sq$!#@+,3!#L7$S:wO3Q!sw0!%V>%fp!th+!sl%f0Q!sS5!#GF%Q:ufpO1!#GK&!s5&!s<'!#GU':vO2Q:Q!s;$6!~'$v!#I>$:RQ:v!%fP$}!u=$!#Fp,qO3S:xO3S:yQ5GfpQ4[!s;$!#Fm+!uZ$:yQ:t!tm%pO1!#F}2qfpfofn!#G,;GfF!#>G%B!#>G$CO2S:zfAfDOES:{!#A9BDQ2N!#A9$9tQ6t!#@{'oO2S:|!#?p24!$[Z%:}!#v#&!sW+qO2S:~!#@O9!$`B%;0Q4jQ7eO4Q9!sE'!#@c0fBO2S;!wV$O!#B,H3!t%&2Q4tQ7DO4S;3Q!#C,'!sN,k!sN&4!%8O&!u0+pO2S;5!t,95K!s]&!%7r/Q:zO2S;7O2!#Dd$9X!sX&7!%ax/!wR$;8O2S;!$_#$!s$%S;:fGQ:\fFQ1{fE!#K1;!#K4,9!$rv1S;!%im&;!%im$;<g02Ib!#J-&Y!#J-+3?!#JI0!%B82!|_&3!zn%;!#[m&!tr%!|@$!tv2O7S;>!#I^/;<O2S;?!#I^2\O2Q;?!#I^2;!%hLA;!#Za';@!#I^-!s^$;@!#I^W!xb%!{K$XQ7NO4Q!x^+;6!#Ir&!x~+rO2S;A!sF'3Q8l!s2'4Q;9!yR&!zWE!|e%S;BQ:_!|h$S;CQ!|a+!|P%2G!sp$!|F;4j!sj&D!#Io5C!~N%DO2O2S;EO2!|gADO2S;FO2S;G!|j+O4S;HfHf0fGQ1{fF!#Iz5!#4R$!#53$qQ:xO3!#4\'qO1!#J1%JN!x_${Q;>g02L0S;I!tG$:g02LJS;J!s4%Q!s/~!s/8B!s%$XQ2U!y>H;2!$ik&!#l$+!#ow'uO2S;!~l'L!yC+~O2S;M!xk4!sB$yO2S;!xu'O!$bJ+20Q:~!s=&!#6A,p+01AO!&JU07!xh&f{O2S;Q!t03sO2S;R!sq&SO4S;TQ!#7\4!sR%wO2S;U!sR&V!y20Q!yZ%W!sY-!|>%S;X!{S?6t!t&&|O2S;Y!t@3tO2S;Z!so&[!vQ+}O2S;\!ts9xO2S;]!sY&^!$4s0:!s=&_!vQ1@O2S;`!tl6!s{+zO2S;a!xG%!|V5Q!|V%R!uz%bO!&M|,;A!tA&cO4!#9J6!t+$vO2S;!$gQ%;!#Sv0!sz$Q;B!||'fVQ:u!xU%1fUQ1{fT!#Y1,1jQ1k!sD$!uM$f~f}f>f=f<f|f{Q;bf;f:f9f8f7f6f5fzfyfxfwfvfuftfsfrfqf4f3f2f1OO!t850!~;-3Q1XQ1^Q1_Q1aQ!&]d'P!#Bj$!vs+fO4Q1dO3fSf0!sZ&eQ1F!s5-]Q1Ff0O2S;g!#Dz%0fPQ;fO4!#W5$O2i2G2m'pB012GO2i2H2t!#G?$HO2i2I2t5!s4$IO2i2J2t!#Ex$JO2i2K2t!#C1$KO2i2L2a7!s4$LO2i2M2a!sl%MO2i2N2a!sl%NO2i2O2a!sl%OO2i2P2a!sl%PO2i2Q2a!#5/$QO2i2R2a!&,U$RO2i2S2t!sB%SO2i2T2t!sB%TO2i2U2t!#K]$Uf`Q!#53&!#4}~!#4}g0Q!%0F%Q4jQ!}7$!},+!|j2;!#\P%;h!|j$!|]27eQ;aQ;cO4S;i!{n,!{S2!%6h$;j!{V+!#3:2;TQ!#3&';VQ2FQ!#3d$Q!#6>1;O!}\6P!}\%!#4X%kO2Q;P!#7N-;LQ;WQ;2!|y+U!{g&@O1fTQ1{fS!|y7!|t%|fn!|v${fzQ;k!|v2!|t5p!|v-!t54!|vFO!#Lb%~O2S;l!|s'R!|s1!s5+!|i-OQ;l!|i,!|c'!|]'!|W'!|Q'!|K'!|E'!|?'!|9'!|3'!|,'!|#'!{y'!{s'!{m%f_!{_~!{_9!{VR!{4+!#fS%S;mQ!%+\%Q5KQ;SO4!z?3!sY+:|!sY&n!zP786Q;N!z/$S;o!z20!{g/O!zZ%p!zD+!{g4iQ!#=Y';eQ6s!|9&Q!#;T1;^!{g6O!{g%!|t&qO2Q;h!#i#-;[Q;jQ;0!{g+TQ:uf~O1fSQ1{fR!{d3!{_&{fmflf<fzfyQ;q!{a2!{_5o!{a-!t/1!{^F!&s'&}O2S;r!{^'Q!{^1Q!{^6NQ;r!{^~!{^8f^!{V~!{V0!{MR:`Q!%$$%Q4FQ;cO4!yl3!{<,_!{<&s!y}78PQ;]!y\$S;t!y_0!{</N!z/%u!yq+!{<4oQ;a!s2'LQ7C!{f&!|z,!sB&V!{<6N!{<%!|I&vO2Q;n!}e%!s[&SQ;pQ;m!{<+SQ:uf}O1fRQ1{fQ!{<4!{:%z!#X|%yfxQ;v!{<2!{:5n!{<-!t/1!{<FM!{<&|O2S;w!{<'P!{<1P!{<6MQ;w!{<~!{<0fZ!{4~!{'V5hQ!${C%Q2k!#=a$!y[2!{'+4!$?+%;x!yl78mQ;U!yK$S;y!yN0!{'/!$i7$;z!y`+!{'4tQ;!&pC&;[Q7d!{U&!|i,!sB&e!{'6M!{'%!|8&{O2Q;s!}T%!s[&cQ;uQ:`!{'+RQ:uf|O1fQQ1{fP!{'4!{%%y!#a#%xfwQ;{fe!{'0!{%5m!{'-!t/1!{'FL!{'&{O2S;|!{''O!{'1O!{'6LQ;|!{'~!{'$fY!z{y!zrR4LQ!$wA%Q25!#<l$!yJ3D!yJ79;Q;d!y%$S;}!y+0!za/L!yT%~!y>+!za4yQ;]!s2'SQ85!{3&!|G,!sB&L!za6L!za%!{n%<0O2Q;x!}2%!s[&PQ;zQ5h!za+QQ:uf{O1fPQ1{fO!za4!z_%x!#h`%wfvQ<0fdfc!za-!z_5l!za-!t/1!zaF!&q'%fzO2S<1!za'N!za1N!za6KQ<1!za{Q;1!zZp!zQR2pQ!$rb%Q2F!#<%$!y:36!y:79YQ;K!xq$S<2!xt0!zQ/KO2S<3O2S<4!y1+!zT4}Q;U!s2'cQ8O!z~&!|%,!sB&[!zT6K!zT%!{a%<5O2!|P$!#QP+;hQ;~Q4L!zT+PQ:ufzO1fOQ1{fN!zT4!#Xb&!#p4$vfuQ<5fcfbQ<3!zU+!zS5k!zU-!t01!zUFJ!zU&yO2S<6!zU'M!zU1M!zU6JQ<6!zUsQ;8!zMg!zDSBQ!$mn%Q6s!#;B$!y&3}!y&79uQ;Z!xa$S<7!xd0!zD/JO2S<8O2S<9!xy+!zD3<2Q;d!se'PQ8l!zn&!{t,!sB&S!zD6J!zD%!':p$<:O2!|C$!#P,+;nQ<4Q2p!zD+OQ:ufyO1fNQ1{fM!zD4!#V0&!#wP$uftQ<:fbfaQ<8Q<3!zE&!zC5j!zE-!t11!zEFI!zE&xO2S<;!zE'L!zE1L!zE6IQ<;!zEkfX!z<^!z3S;Q!$h]%Q7C!#:l$!xq2;4!xq7:>Q;R!xP$S<<!xS0!z3/IO2S<=O2S<>!xh+!z347Q;!#EF'hQ9:!z]&!{c,!sB&c!z36I!z3%J!z3%?O2!|2$!#N|+;sQ<9Q2!#ga+NQ:ufxO1fMQ1{fL!z34!#TZ&!#~[$tfsQ<?faf`Q<=Q<8f_!z3$!z15i!z3-!t11!z3FH!z3&wO2S<@!z3'K!z31K!z36HQ<@!z3cfW!z'U!yzSJQ!$cJ%!#Cd&!x`3:a!x`7!sd&0Q4!'56%;A!xM$S<A!xP0!z0/HO2S<BO2S<C!xe+!z04<Q;Z!se'n!{f$!zZ$!{`,!sB&P!z06H!z0%I!z0%DO2!|/$!#N%+;xQ<>Q2;!z0+MQ:ufwO1fLQ1{fK!z04!#SN&!$,c$sfrQ<Df`f_Q<BQ<=f^f]f5!$->7!z0,!t11!z0F!$4X&vO2S<E!z0'J!z01J!z06GQ<E!z0[fV!z$L!ywS6!$^a&!#C2&!xO37N!xO7!yw+2n!sd%:~!x<$S<F!x?0!yw/GO2S<!s'$H!xT+!yw4AQ;!$lK&;s!{c$!#c$%K!yw1h!yw6G!yw%H!yw%IO2!|+$Q7!#7<'DQ<CQ2J!yw+LQ:ufvO1fKQ1{fJ!yw4!#RB&!$4Z$rfqQ<If_f^Q<GQ<B!'R:%!$556!yw,!t11!ywFF!yw&uO2S<J!yw'I!yw1I!yw6FQ<J!ywSfK!yoC!yfSG!#3y'!#BT%!x>36t!x>8_Q;5!wu$S<K!wx0!yX/FO2S<LO2S<M!x5+!yX4FQ!$/b+x!{D$!z&$!{>,!sB&n!yX6F!yX%G!yX%NO2!$0{$8!$0{,<HQ26!yX+KQ:ufuO1fJQ1{fI!yX4!#Q9&!$;2$qfpQ<Nf^f]Q<LQ<G!'][%!$;e6O!yX+!t11!yXFE!yX&tO2S<O!yX'H!yX1H!yX6EQ<O!yXKfJ!yP:!yGS@!#3I'!#Ah%!x,37D!x,8XQ:|!wd$S<P!wg0!yG/EO2S<QO2S<R!w|+!yG4K!$4m+;D!z}$!yq$!zw,!sB&s!yG6E!yG%F!yG%SO2!$?i$8O!s[&:}Q<M!$5|%!yG$JQ:uftO1fIQ1{fH!yG4!#P'&!$aX$pfoQ<Sf]f\Q<QQ<L!'cz%!$B+6NfM!yG&!t11!yGFD!yG&sO2S<T!yG'G!yG1G!yG6DQ<T!yGCfI!y?1!y6SO!$0F&!#@|&!wt37e!wt1;C!wE0;G!wE+!xh4P!$<52!y:%!z@,!sB&x!xh6D!xh%E!xh%UO2!zg$!$<Z/<R!$<Z'O4fIQ:ufsO1fHQ1{fG!xh4!#NN&!$g@$ofnQ<Uf\f[Q;FQ<Q!'ib%!$Gl6!'cQ$1OO!t12!xhFCQ:o!x^'F!x^1F!x^6!sU%!x^9fH!xV$!xM4;HfHQ:ufrO1!$=;3!up&!#J3&!$j0$nfmQ;Ef[fZQ;8Q;F!'f[%!$J\6!'fA%OO!t12!upFBQ:g!up'E!up1E!up6!sU%!up1fEQ2T!u_&;>!uB&!#EE&!$lJ$mflQ;7fZfYQ;1Q;8!'hu%!$Lv6!'h[%OO!$F5=<V!uE;AQ:v!uE'DfEO3S<W!uH,!s8&X!s8$]!uZ$O2S<Y!uU&E!se&S<ZO2S<[O2S<\O2Q2\Q2XQ<VO2Q2TQ<WQ<\f8!s1$XQ<[f7!s1$YQ<Zf9f1!{N'!s$A!$OxJ!$Og$Q;>OFeO4OBi2V3sfEpB212Vi2W3STK!s3$W!s+$Ci2X2FR!s2$XOB!sM%OB!s$;!sF%Q3Kg02Ldf<!'DR%97O2!'DO+!s4$!'DO%!sE+S<]O!'DZ/!'DW/97!'DW2!'DT/!sb0!sC$!$[9X!$eO9!'Ans1Q6f!'Bz/!$dfB!s_$}Q1XQ!'@,&<]O!$dH1Q4!$[bA!s+$=!s+$>O2O6!wu+2LQ3Pf;Q3Q!$iJ2[Q3\Q3]Q3^!ve03|Q40f0fBf:O2!tCP2O6!'3N&iQ2SO3e!s7/1!'bl&l!$[k$NXO2!'g`3O3ei2Y2WM!v9$Yi2Z2MU!s2$Zi2[2MI!s2$[i2\2H!'\^$\!yI%i2]4SP6!$>3$]i2^2LO!s2$^!s+$W!s+$Xi2_1j!s1$_i2`2l!'&\$`!s+$1i2a1!'NX$ai2b2m!zK%!t4%0i2c2fc!s2$ci2d1F!s1$d!s+$H!s+$!ti%J!s+$Ki2e3q2!$@I$ei2f3q!x\&fi2g3q2!$@G$gi2h3q2!$@F$hi2i3q2!u8%ii2j3q2!#62$ji2k3q2!$@#$ki2l3q2!tk%li2m3q19!s3$mi2n3q18!s3$ni2o3q1!tP%oi2p3q1!tP%pi2q3q1!tP%qi2r3q1!t6%ri2s3q1!t6%si2t3q1!t6%ti2u2q!t5%ui2v2q!t4%v!s+$S!s+$T!s+$Ui2w2q!si%wi2x3s!sv&xi2y3s!sv&yi2z2s!sv%zi2{2s!sv%{i2|2s!u'%|i2}2s!u&%}i2~2s!u%%~i302s!vR$30i312s!vQ$31i322s!u@$32i332s!tG$33i342s!tF$34i352tp!s2$5i362g!s2%6i372s!s2%7i382r!xw$38o").
Qed.

(* [comment removed for export] *)
Ltac az_magic MI :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    let bs := eval vm_compute in (option.default [] (image_bytes usegs 0x106b0 8)) in
    let RO := fresh "ROM" in
    assert (RO : ro_cells usegs mm 0x106b0 [CB (length bs) bs])
      by (apply ro_cells_image; [exact MI| vm_compute; reflexivity| lia| cbn; lia]);
    cbn [length] in RO end.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition azq (x : Z) : Z := Z.shiftr (x * 4223091239536077) 64.

Lemma az_red_core : forall x, 0 <= x < RLIM ->
  x - Z.shiftr (Z.shiftr (x - azq x) 1 + azq x) 15 * 65521 = x mod ABASE.
Proof.
  intros x Hx. pose proof (RT_div x Hx) as E. unfold RT, RH, RD, RQ, AMAGIC_IMAGE in E. unfold azq.
  change (983265 * 4294967296 + 221234637) with 4223091239536077 in E.
  rewrite (Z.add_comm (Z.shiftr (x - _) 1)). rewrite E.
  rewrite (Z.mod_eq x ABASE) by (unfold ABASE; lia). unfold ABASE. lia.
Qed.

Lemma az_red1 : forall x, 0 <= x < RLIM ->
  x - (Z.shiftr ((Z.shiftr (x - (azq x) mod 18446744073709551616) 1 + azq x) mod 18446744073709551616) 15 * 65521) mod 18446744073709551616
  = x mod ABASE.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx) as Q. pose proof (RH_bound x Hx) as R. pose proof (RT_bound x Hx) as T.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Q, R, T. change (983265 * 4294967296 + 221234637) with 4223091239536077 in Q, R, T.
  fold (azq x) in Q, R, T. rewrite (Z.add_comm (azq x)) in T. unfold RLIM in *.
  rewrite (Z.mod_small (azq x)) by lia.
  rewrite (Z.mod_small (Z.shiftr (x - azq x) 1 + azq x)) by lia.
  rewrite (Z.mod_small (_ * 65521)) by lia.
  apply az_red_core. unfold RLIM. lia.
Qed.

Lemma az_red2 : forall x, 0 <= x < RLIM ->
  x - Z.shiftr ((Z.shiftr (x - (azq x) mod 18446744073709551616) 1 + azq x) mod 18446744073709551616) 15 * 65521
  = x mod ABASE.
Proof.
  intros x Hx. pose proof (RQ_bound x Hx) as Q. pose proof (RH_bound x Hx) as R. pose proof (RT_bound x Hx) as T.
  unfold RT, RH, RD, RQ, AMAGIC_IMAGE in Q, R, T. change (983265 * 4294967296 + 221234637) with 4223091239536077 in Q, R, T.
  fold (azq x) in Q, R, T. rewrite (Z.add_comm (azq x)) in T. unfold RLIM in *.
  rewrite (Z.mod_small (azq x)) by lia.
  rewrite (Z.mod_small (Z.shiftr (x - azq x) 1 + azq x)) by lia.
  apply az_red_core. unfold RLIM. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_mod : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (q1 t0 t1 t2 q8 q9 q10 q11 q12 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (a b lo : Z) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -128) (az_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j) ->
  stk usegs m lo (bv_unsigned sp + -128) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
  0 <= a < RLIM -> 0 <= b < RLIM ->
  mem_inv usegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono usegs m0 m ->
  evt usegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z.lor ((b mod ABASE) * 2 ^ 16) (a mod ABASE)) lo m0)
    (MS (mkR q1 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 q8 q9 q10 q11 q12 (wz b) (wz a) q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_MOD) fc None m (seg_rom usegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_adler32_loops ()) [] "#'n&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%Bg002;Q!u=$2gS1;!u4$!u+&<O1S1=Q1:O2Q10Q11Q!u0%>O1S1?!sc%3LS1@!sD'!uX$AO1S1BO1pB1!vH$CQ1Cg003nS1DQ!s%$g004LS1EQ1BO1S1Fg004lg006NS1Gf5g0083S1Hg008PS1IQ19f`O2g009:S1J!tp$!v[$KO1S1L!s@%Xfaf]f\f[fZfYfXfWfVfUfTfSfRf0O>O4g00;IQ1Gf6f2Q1HQ!s~%aO2Q1LO2!sF$<gS1Mf3g00=CS1N!sI&b!t/$=`S1OQ!tA%PO2!s:$>>S1Q!sL&c!s8%ZS1RQ1O!vd/S!s6$;!s%1!sB&TO1S1U!s2%VO1S1WO2S1X!sr$?7S1YQ1Mg00?RS1Zf7O2Q1Qf7g02PJS1[O2O2S1\Q1\g00@0Q1Gf;!s`$APg00C0S1]g00CPS1^!w>%O2S1_g00D0S1`!s9%f8!u6&g!uz&DPS1aQ1_O1O3f;f<O3g00E!t'$<f=O3g02Qif<f4O2S1bQ!tp$Q1Zg02SLS1cf<O1O2!s:$!s2$f<!tt%dQ1bQ1dg02Tif>f6O2S1e!sd/VLS1ff>!sd+!s2$f>!sd%gQ1eQ1gg02Wif@f8O2S1h!sd/YLS1if@!sd+!s2$f@!sd%jQ1hQ1jg00FPQ1Gg00H2S1kfpfofnfmflfkfjfifhfgfffefdfcfbfafFfEg00IbS1lg00J?S1mg00oBS1nfAg02ZiS1oO2Q1RQ!xS&!~;$pO2S1qO2Q1nfBQ1oO2O2f@fCOES1rg00J\S1sg00L:S1tf`g00MXS1uQ19!zU,o!zU'2S1v!ts$_f^!{F/Q!sW$fAO2S1w!s3&BO2S1x!{`0QfPfOfNfMfLfKfJfIfHfGOOS1yfF!s\%!zk'!s%%!z^+!s8/!sA/2!z|/zO1S1{O1!s$'S1|O1S1}!s6,~!s1+20O2S21!vq$N>S22Q1:O1S23fDg00N`S24Q1GO1O7S25Q!v?$PHS26Q1:Q!s+@g00Q5!ss&7g00QbS28Q1:fGO2Q27O4Q!s5%WO2S29!s8/]O2S2!sr+7!s<&O!s]&S2;!sP+nO2S2<!tJ1!sV'S!sV+=!s8&YO2S2>!sN3K!sN+?O4S2@!t'+`O2S2A!uU7!sa'U!sa+B!s8&[O2S2C!sN3M!sN+DO4S2E!s=&_O2S2F!t%9Q!sY+G!s8%Q1wO2!sL3I!sL+HO4O4O4Q23!w\=!s\'V!s\+I!s8&\O2S2J!sN3N!sN+KO4S2L!s=&mO2S2M!t%9R!sY+N!s8&XO2S2O!sN3J!sN+P!u,%!uY%v!uY,!t+7T!s\+Q!sX'!|9J8!{R%R!{z,!{g,SO2S2TO2S2U!t?3L!t?+V!y,+^O2S2W!to9P!sV+X!to'xO2S2Y!sO3H!sO+Z!x#%O4!~W6;Q!}_,O2S2[fEQ23fDQ!}J-\g00Rdg00S?S2]Q1@!}%&^g00SYQ25O1Q23O3Q2]g00T_S2_g00UgS2`O1g00VnQ1GQ25O2S2ag00WjS2bQ2`Q2!y'$cO3g00Y2S2dQ2^Q23O2g00YLS2eQ2_Q!sk&Yj!ta'g00[Q!#7s$]7!uG-4O1S2fO2S2gg02\Kg00_6S2hQ1=!ug'<O1S2iO1S2jg00_YS2k!sD-;!s+=!s%>V!xQ%l!x\,m!xo5n!s3/oO1O2O3Q2hQ11Q12Q!ta%pO1S2qQ1OQ2nO1S2rQ2kQ2qQ2rO2O3S2sO2S2tg00`LS2uQ1yfFQ21!wv$O5O3fDO3O2!vP'Q2]!s1'f0Q!w5%1s!}o=!s+%ZQ2O!#5}%WQ2X!zO+oO2S2v!sL'!|$&fZO2S2wQ2VO4S2x!sS+aO2S2y!sS'LQ!#57+NQ2YQ!}E%O4S2z!#3QB!#7Y$S2{Q2:Q2;O4S2|Q2<Q2@O4S2}!}W1!#<-&p!#<-'O2S2~!s{1BQ2UQ2DO4Q!#5l+G!sn/fC!s^$30Q2HO4S31!|H&GQ2[fFQ23fE!|%,O2S32O3i201mpB0120Q2eQ1:g02]7Q21g00RDS33g01J]S34!x<$sO2!z/'zO1S35O1S36O2S37O2!t_$!x$+!w~4!vP/}Q!uS6!wG$0O2S38!u]+!u:'S39fGg00b\S3:Q19Q21Q2gO3!uM6Q!uM%11b!uM$1!uM%!w0,37Q20O2!t~=39!vP;!t%$!s|'d!s`,cO2!t-0!x;$Q21!x7%g02^_S3;Q20Q37O2O6Q!u:'g01ddS3<Q1>Q19g02`OS3=Q1>Q2qQ11Q!w#%>Q2sQ1uQ3>Q1ZO2S3?O5O3O3g02a7!v$$s!s|$2ag00f=Q1G!|o0!#5g+!}l$>!#IN0!#Ab,!~;$!~[13@Q2kQ1>Q3@!~#$3AQ2tQ2fQ2dQ1@Q1?O1S3!x&%?Q3AO2S3CO2Q2]Q3Bg00gaS3DQ1G!v&$Q3CO3dQ2dg00hcS3Eg00iCS3FO2S3G!sZ$!s9$cS3HQ3AO1Q3F!sW%!t9$^g00jcS3I!#J0$3JO1S3KQ28Q3JQ1`Q!s?$!tl%O4O2S3L!tW&Kg00kOS3M!s{&LO3dO>O6O4g02b_Q1GfD!#;j02!v;4!s5%7!v4'N!vG3O1S3OQ1]Q1B!w'$A!w''!sb'35!sQ/P!vt$AQ3PO2O3!s^=2!s^2Q!s^'Q!s^;!s%%<O1S3!#=d%S3S!s\'S!s\8{O1S3T!sJ'T!t`>!s%+TO1S3U!th/V!sf'V!sf5Z!sB&1Z!yZ%W!t,4UO1S3X!si'X!si-3WQ1aQ1BO1O3!s$1S3Yf8Q2d!yL$1?PS3!|&$[!y_'2dMQ1GQ3OQ3YO3Q3ZO3dg0134S3\Q1SQ1WO2S3]Q1QQ1ZQ1SO2S3^!#NX$!sB$!s?'XO2!#Ui$!#Uo%3_!sK'!sY$`g013\S3ag0148S3b!t&%f1O3pB0000i222HapB0122S3cQ3`Q3a!si'!t'/!sF$dQ1!sp$\S3eO1Q1EQ3eO1g02>aS3fQ1DO1g015fS3g!s3'9VS3hg016hS3i!s;'7SS3jg0182S3kQ3kg018RS3lg01::S3mQ1Dg01:eS3nQ1D!#3^%og01;HS3pQ!s<%3OO2S3qO4g01<RS3rO7g01><Q!t6&Q3lO2S3sg01>^f0f2Q!wE,1@0f0f2O2!w@+@\!t8%f1O3O4S3ti234__ffpB2123i248__varmap!s8$4i255__wit!s5$5!vR&3OO2f0i267__arith!sD$6i277__sat64!s7$7i28!s7&5!s7$8g02Aj!sk$HQ3Og01`QS3ug01LJS3vQ!s%7g01LiS3w!{L'xO1S3yO1S3zO1S3{!s<%|O1S3}O2S3~!#S[,8O1S40O2S4!#U4&HQ3O!sA$5O1S42O2S43Q41O2S44g02BU!#X&$!sR$Df0i291x!yN$9!s9%!wz$2C:Q1Mf1f0O2O1i2:1y!sJ$:!sP&3~Q43g02CX!st'!s%/H!t$$!s{'!s19H!sS&2d!t?%D>!tJ+DaQ1H!tJ&4O2!#>v$i2;1n!s1$;!||$O!s`%!wo$Q3}Q42g02EEg01\[S45!t\,3uQ3u!tT:45!sl'uf0O1!t:&9Q3|Q42!sA&42O2O<OBQ41Q41!s;'1O2O<Q3]Q3_Q3cQ3dQ!~N%!wR%6Q!~C+40!~C+41!~C247!}^&!~-%40!~-,!~$&48!~$0!sh0!sF$9Q1aQ!}{/Q!}v&Q!}q&Q3h!|W,jQ!}]$Q3lQ!}S&2?bS4:!uy$q!}F&!ug$3Q3pg01=YS4;!sD$!}w%SO2S4<Q19O3S4=O4Q3rO7Q3sQ3!|M%3!|b%!|Y&44f0!|F%!|;%!|0%i2<!|A&!s=%<i2=!s7&!sH%=O4!{0,3ug02f7Q1BQ3YO2S4!#^D$41O2eO8g02fW!#<J$3OQ1]g01X7S4?g01YXS4@Q4>!s]$Q1aQ4?O!~r$!#EX&1I6Q2TQ34Q3>Q2hQ3>Q!#Qz8;!|Z$!s$/S4AO1S4BQ2kQ3>Q4BO2O3S4CO2S4D!#Cz+^Q1@Q1FQ2^g01KES4EQ1GfFf0Q3|!#J'&g01MHS4FQ19g01N1S4G!s1&OS4H!zT$4S4IO2S4JQ23i2>2bsn10112900021012>00!#T93;!#?G0!#TB1;!u^:!sG5!sn52!sh4!t'2!s%8UO1S4K!ve1!s$uS4LO2S4MO2S4N!#Gl&S4O!#Hm22SQ4DO2O2Q!sB&@Q1FO1S4P!vg$Fg01PNQ4@Q3|!z5&Q!z5%P!xG2f0Q!w^$!wX64NO3i2?1o!tT$?!tQ&4M!y4,38Q!tt,Q!#U3$4N!#E#$!s1$!sE$eQ!y4$Q!y/$Q4HQ3Y!y'%Rg02h9!s;$RQ4L!#4I&!#Eh%1D!#J@%4RO2Q4LO3dO4O6Q!zC%E!v&&3OO2S4S!zO$g02iZ!sC%!#E=$4?Q4Q!|I,S4TQ3wQ4QQ3|Q4Sf0!#G[%4?O1Q28!sU%O2S4U!tP&!sA%g01[9Q!sb$O2Q4UO3eQ2dQ45Q3|!sO%!s1$g01]:Q!w-$!sG%!|&$_6!~f+Q3wO1O2O1S4V!t/&:Q4SQ4VO3eO<O6!#RF1Q2TO2!xU&g01c6S4W!xg+!#M4'TQ3<!~Y$9Q4CO3O3S4Xg01eO!sA$>!s;%6!wX%g01g9!v?%4XQ3|Q1FQ4I!x,$>S4YO5S4Z!wy&!x0&ZQ4NQ2^eO3g01E;S4[Q1GQ1kfrfq!#k%?HfGQ1lQ1mQ1nfCQ!#ji$O!|m=2Q1!|k6S4\O1S4]!#k6$D!sm$S4^O2fBfEOE!#VY<!s+%HQ2>!#X;%FQ2G!#Wf'pO2S4_Q2E!s8+bO2S4`!s^'|Q!#X++=Q30Q2?!#Sg%4a!#WxB!#YT$S4b!#YW&S4cQ2vQ2xO4S4d!#Wx8q!#Wx-4e!s{1IQ2UQ2KO4!#Y^0!#Wx,DO2S4fO2S4gQ2PO4S4h!#W{%HQ2[fGQ23fF!#R=;!wP5;!s+1!#6J42Q4A!wl/i!x#5j!s95k!#S+%4k!#9e$lg01hcg01iOQ3Z!tf$=Q2jQ!#`A'!sk$!sQ$m!sD7i!#_L%4CO5S4nQ2f!#Y?+!wo/4dQ!vr54N!vr+!vL-!#g15!v4/}O1S4oO1S4pO1S4qO1S4r!uY+2S4s!w32O7S4tQ2dQ!#UU'4lO2S4u!#UU&Q!#UP%[O2Q4uO3dQ!#U;&Q3HQ4l!#U6-!#Tv4!uk$O4O2S4v!#Tv&Q3M!s^%4v!#Jp$j;!t0$!t_%fF!~Y&4Y!#7q&bQ1^g01khS4wQ1CO2Q1`Q!s1$Q2ug01lQ!w7$:Q4mf0!{b=!s+%PQ2w!}%&AQ2NO4S4x!|r&qO2S4yQ2L!}++cO2S4z!wl'cQ!}8,QQ4gQ2V!}&%{O4S4|!}/C!~H%S4}!~K'S4~Q!~D&S50!}/9r!}//51!s{1{!}/$;O4!~m0!}//EO2S5!sa$3Q2?O4S5!#kN%O5fI!#7H&[!#_j$HQ23O5fG!#J1'9!#_3%4tO2S55f0g025lQ55O1O;!#bE'kDQ4fQ4M!#Bt'1:f0!tM%g02llS56Q1mfE!#;~$40!u@%7!#=++eQ1Df!#Kq$]!ux,!s\%0!s\/Q57O3i2@1z!sa$@!#:b$!sV0D!t418O2!#=:&fO2S59g00obS5:fDg011QS5;fD!#K'/46Q47Q48Q49Q1D!#Ir2g015HS5<Q1Df1O2S5=Q!#To+6DS5>!#J%6g0192S5?!#JE8!#J\=Q3o!#JD$;oS5@!t^$3O2S5A!#J6%S5B!sfA5Ag01=2S5C!#J~&!#;$@!s%O4\!#6?2!s$CS5DO1S5EO2!u6+FO7S5GQ22Q3kO1Q!vB:!u]EQ5CQ!#ME'O7O8!#MI:i2A4__x1!yX$AS5!#S+$!$'Q%f0O2S5IQ1Qf0Q!tv$2S5J!sE,!xa$KQ1Qf1!#QW$!#P:-AS5Lf0fIfAO2!#NR4!#NG$!#N<%2!#ff$!{T3Q59!{U18O3eg02mLS5M!|]%n6S5N!|~&4S5Og02nb!}6'O6S5P!s}&5OQ58Q1:eO3S5QQ!#AM's!#AOAIfH!#AM%4^Q!#@f&E!#@f$5RO2fCfF!#@f'!#5J-50Q!#4M44N!#4M'!#4#$S5SO4fIQ4sfHQ23fG!#>3A;!#=|3!#>37!s512i!z+%T!z5'!$4Q$5V!zO5W!s95!#cF$>Q5XO2O3S5Yg030JS5ZQ5NQ!#wq'3RO1S5[!#>'+!sq$!#vQ&!sI%UO1S5\!sI-V!sI0!#>i-!tz$!t=$]O4S5^!#>i/!s+/4xQ4!#8:'!$$g%Q57O2S5_Q2KO4O4Q4zQ4{O4Q23Q!w5&!#>t2;Q!#>T/5`!wT2O7!#>Q/5YO2S5a!#>Q14sO2Q5a!#>Q25Y!#>Q@!uS$O4O2S5b!#>Q-!s^$5b!#>Q$GPS5c!|,$:!#y0K?Q2C!#=p%yQ2=O4S5!#FL%frO2S5!#B@'{Q38!zV$!#=~'dO2S5f!w%'~Q!#>2'2BQ53Q2D!zz%gO!$,QC!#?B$S5h!#?E'5iQ!#?;%S5j!#={8s!#={/k!x_1b!|T$XO4!#?d/!#={-FO2S5lO2S5m!#{P$5n!t~%oO4fJQ5`fIQ23fH!#uZ-i2B1tpB012BQ5MQ19Q5NQ52!#3^%pQ57f0O5Q5PQ!#3D-t!#3FAJfI!#3D%5R!#3D'F!#3D%qO2fDfG!#M+75dQ!wf/!vD/!#=o$F!#5p+S5!x=$sO2S5t!x6'5fQ5gO4S5u!{]$!up:!#3lB!#Jy:!s+$!#3M&v!#3:4w!s95x!#3M&x!~6%yQ!#3H-!~Z0w!~u0!#qz%!sA%v!sA&!~u%z!~u0!ua%!s2&jQ!yN55_!yN+!y$%!v3$!#J`5;Q4qO1S5!$;S+2S5|!yL4!~r1yO2S5}!~r25`O2Q5}!~r4y!~rBz!~r+~!~r0yO1Q5~O3dQ!~mTVQ2J!~m%4`Q2Q!~J+sO2S60!vD,!z&5G!z&-61O2S62O2S63!vl$!sn+eO2S64!wF'iQ!#3F'2IQ5m!#72%O4S65!#3:B!#4d$S66!#4g'67!{u$|O4S68!#3:8t!#3:-69!xj1}Q38!#K%$6:!#4{/!#3=-GO2S6;O2S6<Q2DO4S6=!y;&KQ5|fJQ23fI!#3:-!#35&!~|+!#Iy%316S6>Q5lQ5s!#I|5Q1NfGQ1nQ61!#EVn5D!}'3!s$ES6?!vN%@O2S6A!#KJ1F!#KJ21Nf0!#J^%6!w/$O2Q!s\+@!s\%Q1nQ5rQ!#r|$!se4Gf0!s\4d!sH0F!sg&!th%O2S6B!#K{'5!zj$Cg01A;S6DQ5rO1O6!sC'lO2S6EQ5:fFQ5;fF!#L6;5HQ5Lf0fKfC!#EqU1NQ6EQ6C!u>%BO3eg00cAS6Fg032\S6G!xh&3S6Hg033HS6I!x{'!sr+6HQ6B!#Ef$!#9E+u!#9GAKfJ!#9E&q!#9E'G!#9E$6JO2fEfH!#9E'!|v/68Q!{y55t!#_I$4zQ6!|s$K!{S;!#8uE!s55!s;/!#95,2RO1S6LO1S6M!zG/!$,R/S6O!s,%PO!zp4!$+[$>Q6QO2O3S6Rg01FdS6SQ6G!#9%&6!#9%+!si$!#9D+!#EV-!tB$!sj$T!sD'!#F?,!tm$!sD$UO4S6V!#9b/!#4s4!#4Q%!s8%!#=H&6AO2!#=$&69Q!w$+!#EV4!#9b/6W!#3t3!#9b/6RO2S6X!#9b2|O2Q6X!#9b26R!#9b@!uP$O4O2S6Y!#9b-!s^$6Y!#9bWDQ2:!#9b%zQ2B!#8r'tO2S6Z!zA,!#9b4H!#9b-[O2S6\O2S6]!zi$!sn+fO2S6^!w@,!#9n'2{Q6<!w8&O4S6_!#9bB!#;Y$S6`!#;\&S6aQ!#;U-38!#;,/!#9m2u!#9m/b!t-05hQ63Q2N!#Bm$!s@&I!#9j/HO2S6cO2S6d!#;h%S6e!y;$LQ6WfKQ23fJ!#9j56FQ6GQ6;Q62O3Q6A!#9u/50S6fQ6A!tq$1!$?z$6gQ2hQ6g!z3$3O1Q2k!s4-!{N%hO2S6i!#:P656Q1NfHQ1nQ6[!#7A%S6j!se,S6kO2S6l!#980Q6@!#]]4f0!tD-2S6mQ!s]+!#]X36@!sR1n!#8Y'6AO2S6oQ5:Q6@Q5;Q6@!#8>:g036WS6p!yx&K!yx/q!uC$!$${%6q!s1,?O2S6r!$4>&n!sb&M!sb/s!sL&!{;$u!$&F-g037HS6v!s\&L!s\/w!s\$g037i!v7$DQ6?Q1ZO3S6xO1S6y!s<'s!y{$mQ6?g038BS6zQ!tA&O2Q6tO2O3!t<+8_S6{!sE%Q2dg039Fg039lO!$+8&!tx%|eS6}O3Q1YQ6uQ1QQ6t!sw&g03:RS6~g03:nS70!u0&N!u0-71!sl%72eQ72p-0Q!$0Q/]Q3eg03<Vg03=BS73Q1Dg03=kS74Q1DQ3zO2S75Q!s?$Q!s:&yO2!s1'xO2S76!$CF$3>TS77Q!sj'?@!s-&i!vM%!s[,wO2S78O3!sQ+@R!s-%A;!tc$J!yR&Q75!sK'Q76!sd'v!#x/%S79!$<&$g03A\S7:!w%$!uH$Q!tU'!sZ'{O2!s7'9Q78O3O3Q7:O2!#dH&O3O3S7;!$:@-CS7<!sW$!s+-!$/Z%f4Q!#dk$4O2O4S7=f2!s7&3O2S7>O4f!$0-'O4!$00'!#e,8Q!#e$[Q!#d{%!$i\%2S7?!$08'!sc?7?Q!#dx'!y2%@!#bQ'S7A!#cM+!t~:!#gD93BH!u?U7@g02EjS7BQ3o!tT'6S7C!tT+!#da@!ux%!zc$DQ7BQ4:!y`%Bl!t+%!sH&35O2O3Q7?O3S7E!t6'8!uaD!wa\7D!wQID!x6$!#j$&O7!t`Yg03CO!s?7f6O6Q5F!s~/!#l-\2??S7F!w=$A!vi&G!u\IG!#iO3S7HO8O8!#iX<!#iP$i2C4__x!#<-$Ci2D4__x!#9l$Di2E4__x4!s4$Ei2F4__p!#j0$F!#5>3YQ!#ih&!#71&xg03D!#72%!#7c$f4!#7b'f5O2f3!#7S+!#j[+4O2Q1Mf4f!#M^$1Yf7Q1Qf3!#k/%!sO+Q1Nf4f5O2S7I!#7v$7I!#k42!s+512A!s+$C!s+$D!s+$E!s+$FS7Jf0!tS&PO2Q6z!#8<%P!#8<-K!#6g%KQ1nQ!s4&S7LfPf2f3fCfHO9!#MQ$!tw0O!#;r+O!st/M!sf&NO2S7O!u=&O!u=&ei2G2H1!su$Gi2H2H!$<s$Hi2I1H!s1$I!#N_:i2J!$<y%!s=%JO!#mc76o!#?/-Q6nO3eQ6Fg03DPS7PQ6Ag00ciS7QQ6gQ19Q6hO3S7RO3S7Sg03E<S7TQ6AQ6h!t,-7SQ6n!#O'2v!#O,ALfK!#O'%6J!#O''H!#O'$7UO2fFfI!#O'+!#F?3!#Eu1!#Ek-6jO2S7VO2!#F0&6bQ!#D|<!#O;<2!#O;6!s+/2!#l]$7WO1S7X!#Na37Y!s95!$RK$>Q7!$RK$7[g00]^S7\Q7P!#Nt5!si$!#a:,!sA/X!#F-%7]Q6hO4S7!#m40!vQJ6l!vF9!#NY2!u}'4pO1S7_O1S7`!uO+2S7a!#Hs3!#Ni/7[O2S7bO2S7c!#Nl/6WO2Q7b!#Nl27[O!#Nl%S7!#No97!#mG'7e!#No-!sa$7e!sa$f!#NrTKQ2W!#Nr$5fQ2IO4S7g!#N,%uO2S7h!#LD+!#Nu4I!~K/iO2S7!zJ$kQ2N!#Nu,gO2S7l!w\-^!w\,6d!wT&S7mO4S7n!#NxB!#Po$S7o!#Pr&S7pQ6ZQ6:!#Nj:v!#Nj-7q!y:16Q6]Q2=O4!#P[/!#Nj-IO2S7rO2S7s!#Pp%S7t!yL$MQ7afLQ23fK!#Nj87PQ7VQ7RO3Q6l!#Nj/FeS7uQ6lQ6\!#N761H!#N:%IQ1nQ7i!#N:&7v!#N:,7wQ7i!s=%x!$Dq'7y!$Dq26k!#MR&\O2S7z!sX%{Q!sP86!%,f$7|!sE$dQ1:Q7|!$@S'7|Q7|O3eQ7{Q3;Q6[Q6kO2!$@_4!|s$!t8%Q4WQ6k!s3%6Q6Fg029\S7}!ur&3S7~g03HKS80!v,'!#6f+~Q7|!#6f2w!#6hAMfL!#6f%7U!#6f'I!#6f$81O2fGfJ!#6f'!z,5!yc%!z]&!#WP07wO2S82O2!#W;&7qQ7tO4S83!x{9!#}cQ!#_%67!#}0'S84!#6]385!s95!#61$>Q86O2O3S87Q6SQ7}!#^$5!sd$!#6k8!t:$!#^|,!s\'5[O2O3O4S88!#}1;7gQ!#3;47xO2!~s'7lQ7m!#y9$!vX&!#6{2;Q!#6k/89!|t4!#6k/87O2S8:!#^V17aO2Q8:!#6h287O!#^V?!uP$O4O2S8;!#6e-!s^$8;!#^VW;Q2F!#6b$64Q2{O4S8<!#5r%vO2S8=!#4<+38!#oa$8>!#6='hO2S8?!z^,!#6I'4}Q7s!zK&S8@!#}+D!#87$S8A!#8:'8BQ!#80>NfJ!#C`+J!#8;,8C!#4A&8D!#4A,8EO2S8FO2S8G!#8R/!#7:2w!#7:-8H!tx06`Q7k!#tY$!#8x-!#7:-J!s^%I!#92&8JO4S8KO4fNQ89fMQ23fL!#7:9}Q82Q7jO3Q7x!#7:+Q6>Q6c!#7597!wl$L!#p61HQ!#p6<7j!uR%Q!s\+!#p6,6[!#p6:I!#p6%!s\/!#7'$VO2Q7zQ6DQ6[!#od,6cO2S8MQ5:fHQ5;fH!#odCMfE!#odX8M!#7y&7V!#Gm$Q6G!vR&3S8NQ6I!v`'!sc+8NQ7V!#7h2x!#7jANfM!#7h%81!#7h'J!#7h%OO2fHfK!$%t78<Q!|Y/!z728EQ8!$~Q$8PO2!|t$O4Q8?Q8@O4S8QQ23Q!yY;!#opZ!#8612Q6LO1S8!%2x,S8S!#7h2TO1S8U!s<1O1S8V!#8$&V!#8$$WQ!#oc:!sd$!$&%8!t=$!se$XQ!$&b4!th$!sD$YO4S8Z!#83/!vA%!w70!#3D68L!#89+8HQ8JO4!vs$!#832!#86$_O1S8[!u]+2S8\!}u4!#8;0WO2S8]!#8;189O2Q8]!#8;3W!#8;AZ!#8;'^!#8;/WO1Q8^!#8;WXQ2A!#8;%^Q4b!#7m'wO2S8_!#5:+!z]2!#6m$K!~~$q!#Vc&!#6X,`Q6q!z|%aO2S8bQ2Q!#H1,iO2S8c!w],!#8~'5hQ8I!wU&O4S8d!#8rB!#:G$S8e!#:J+fQ8=Q!#:/+!#7r2x!#7r/g!sx07o!sZ08CO2S8hO2!#r|$!#:h-!#8,-K!sq%i!#:z'j!yZ$OQ8\fNQ23fM!#p&;7r!#8&$8L!#8&-fQ8LQ!#oJ28F!#nu17v!#79+6m!sF,!#7'&8!wY$I!u?$LO2S8kQ5:Q7vQ5;Q7v!#6x;6p!#l0&!#m|&sO2Q!#m|'7NO2S8l!#Zg-Q6vQ!#k>%Q!#m0'7M!#\L'Q6zQ!#YR%O2!sg$!#\V'6{!s@%Q!#l`&8lQ1QQ7N!#]N'~Q70!#Zx'8meQ8m!#^+2!#i?+!#i4/7=f2!#he+f1!#iK37>!zQ$!#h~A!#gHZQ!#fSQTO2S8nQ7BQ!#f0~!#f0'8n!#cRG8n!#f0:!#cXH!#cP$!#cH$!#c@$!#c8$Q!#`m,R!#`m-R!#C=-o!yk%8oQ1nQ!s4&S8pfRf2f3fEfJ!#`m7Q!#D3+Q!st/!#4V&S8r!#`j$8r!#`j&!sl$G!s+$!#`YA!s+$!#`N98kQ!#`N-82!#?_%7PQ8LQ7RO3S8sQ7T!~=$!#`1-8sQ82!#?_2y!#?aAOfN!#?_&O!#?_'K!#?_%tO2fIfL!#?_'!#6H4!#5~$!#8-%!#?e08DO2S8u!#?],gQ!#5'<Q7[Q!#]t1!t<D8G!t%7!#Mo4!#<Z0v!#6M3Q!#]F18\!#]F'7dQ!#\OVGQ2y!#;V$7lQ4}!#:Q'xO2S8w!#8v8!#;V'LQ1nQ!#|'%!#;V0xQ6w!#9j&yQ2B!#;S,jO2S8z!vF-c!vF-i!vF&O4S8{!#;SB!#=_$S8|!#=b&S8}Q!#=[-38!#<v/!#;a2y!#;a/!%C'08A!sZ06qO2S90O2Q2I!#En$!sM%!#NT0f!%[U$91!$M'$92O4S93!x\$PQ8vfOQ23fN!#\|;8u!#\|$8F!#;d,7uQ8FQ8h!#;d1a!#\B'94!#[p28E!#;N&hO2S95!tc%6Q!sP+8P!s2$!#;}$P!#\/'8PQ8PO3eQ96Q3;Q8CQ8E!#\/68FO2Q!s}%Q4WQ8E!s3%6!#O#&!t}$3S97Q80!u3'!~Z+97Q8P!~Z3z!~\BPfO!~Z't!~Z+L!~Z%98O2fJfM!~Z,!yO4!y,2!~Z0`O2S99O2!y@&S9:Q8~Q!w|=!#K3E!#[}B2p!#JU'9;!#Jh39<!s95=!#J{%9=O2O3S9>!#[}/!#JB-!sd$!#[}8!t:$!$Z852j!#[}%9?!#5+0!vf-!v4%!|/28b!{t+92!}l%fP!#Jh6!ur'4oO1S9@O1S9AO1S9B!uZ+2S9C!|,4!#Jx/9>O2S9D!#Jx2vO2Q9D!#Jx29>!#Jx@!u`$O4O2S9E!#Jx-!s^$9E!#JxWNQ4`!#6H$8?Q5h!#5F'yO2S9F!#3]8!#6H'MQ6t!#6@-Q6s!#4F%9G!w'$!su+kO2S9H!{?-z!{?,91!{+&O4S9I!#6=B!#8F$S9J!#8I&S9KQ!#8B:8x!~M$!#7p$S9L!#6P8z!#6P-9!%aO08eQ38!#Kz$9N!#8D/!#6@-M!sa%O!#_N$9!%W&%fQQ9CfPQ23fO!#\#;99Q90O3Q8a!#l;/J3Q33Q!%U'%hQ2qQ1pQ!%ZP$1p!|]%QO2Q36O2O1Q1!#\L24]O2S9R!#KS+dQ1:Q9R!#64'9RQ9RO3eQ!%R9&Q!%R4'3>Q9QQ!%Qy$S9Sg03KYQ9QO1!#5d+SQ9R!#5d2{!#5fAQfP!#5d%98!#5d'M!#5d%TO2fKfN!#5d'!xv/9LQ!w[58y!w[$Q8cQ9PO4S9U!w8;!#5Q3!#Y733NO1S9!$hQ49W!#4o&W!w8%Xg03M?!#4S6!$ge&9QO2S9Y!#4@/!{:5!zp89RO2S9Z!#?]&9MQ!uJ+!#BQ4!#430[!y{4!#430XO2S9\!#4319CO2Q9\!#433X!#43AY!#43']!#43/XO1Q9]!#43W=Q4z!#43%cQ66!#3<'zO2S9^!xc,!#437NQ1n!#R8&!#4;/7!v:$_O2S9`O2S9a!yH$!t'+lO2S9b!wX,!#4M'7oQ9O!wM&O4S9c!#4AA!#6?%S9d!#6B&S9eQ!#6;-38!#5d/!#4-2{!#4-/f!t-08|Q9G!#[9$!#62-!#4'-N!s^%g!#>J'h!yM$RQ9[fQQ23fP!#4'5!}y$!#3x/MkQ9R!%CX3!#>N,!%hS,9iO1S9jQ!%CI$9j!|,%k!wG%!#yo3!sm2!%i7,S9!wL$m!#4V2m!#4V+mQ9m!#4V-g03OSQ7}g03P;Q9RO1!%9{&>Q9k!%Vw%9ng03PcQ9RQ!td$!#4g'nQ9m!#4g2|!#4iARfQ!#4g&T!#4g'N!#4g%oO2fLfO!#4g+!yD4!xz29Z!xz'9fQ!wq=!#C76!#g27!#C7<12Q9!%5s,S9!#CG'!s9,q!s95r!#5K&!%m/$9sg03RK!#5K6q!#C;<p!#5f&kO3S9t!#5f0!vAC!#5f%mO2S9u!vL7!#C35;Q!#B{$!$lp+2S9w!{f4!#5n0sO2S9x!#5n2[O2Q9x!#5n3s!#5nA!%c]'9y!#5n/sO1Q9y!#5nWQQ5f!#5n%zQ6`O4S9z!#4l%{O2S9{!#3'+!#5q47O!#5b-MO2S9|O2S9}O2S9~Q4b!#4?$M!wJ-b!ze-g!w?&S:0O4S:1!#5[B!#7g$S:2!#7j&S:3Q9^Q9N!#5M:|!#5M-:4!y$1JQ9a!#U0$!#7>-!#5M-O!s^%5!#Cd&:6!y4$SQ9wfRQ23fQ!#5M6nQ9m!#fD09`Q1IQ!$W;'!%ck$!s/$!{f$:7!#5+856Q1nQ9|!#^;$!sS$2S:8!#f}11nQ9_!#w@756f0!s]&Q!s]+!%5N4!sf$!t109O!#gW&9`O2S::Q6DQ9_!#B},!sd+::!t0+9!#]|+9`Q!$?B':7O3S:;O3S:<Q7TQ9`Q!ug$6S:=!st&:<Q:9!%-,%:>!#65+}!#67ASfR!#65&o!#65'O!#65$:?O2fMfP!#65'!yv5!yT%!zN&eQ9u!#=T&:4Q:!yu$@!x\9!#RI<!#621!s+2!s>-!%Sr&S:AO1S:B!#5{3:C!s95D!#66%:D!yN%EQ!$?8-!$/K-!sd$!$/051OQ!t:$2O3Q:!|[$F!$/8;9zQ!~]5:8O2S:G!~:-:0!$'H$!vK&!#Dw5!#6/-:H!|H4!#6//:EO2S:I!#6/2wO2Q:I!#6/2:E!#6/@!uS$O4O2S:J!#6/-!s^$:J!#6/WBQ64!#6/$9HQ7oO4S:K!#6/%|O2S:L!#3e+38Q4}!vE%<!z1,!#5e'8eQ:5!z1&S:MO!$/-B!#7O%S:N!#7R':O!wi09u!w^&S:P!#5g8}!#5g/Q!x^1dQ9~!#TO$!#7M-!#5g-P!s^%R!$0T$:S!t:%TO4fTQ:HfSQ23fR!#`U;9}Q!~f%UQ:8f0O5Q:=Q!~N/~!~PBTfS!~N&:?!~N+P!~N&VO2fNfQ!$&A7:KQ!w_/!v9/!#5X$!#Ia'PQ7L!#IY0KO2S:W!#n1$:XQ3XO2S:YO2S:ZO2S:[!xR-:MO4S:\!{t$!v3:!#3AB2!#3A92Q!#3/$]!~t5^!s95_!#3/&_!#3/$`!#3//!#^U-!sd$2!%9L7!t:$!#3/+a!#3//!u\%!s2&PQ!ya5:G!ya+!y>%!v-$!#B55!#3&$@O1S:bO1S:cO!#34,d!yj4!#340`O2S:e!#341:HO2Q:e!#343`!#34Aa!#34'f!#34/`O1Q:f!#34WIQ6^!#34%bQ8AO4S:!$K,&}O2S:h!vO,!zS;8r!zL-8qO2!#=B+S:iO2S:jO2S:k!w5$O4Q!&4U':O!#3~+8|Q:R!~{+lO4S:m!#3uA!#5=%S:n!#5@+o!|U09u!{b&S:p!#3u8~!#3u/!$KJ0:2Q38!#CM%r!#5l/!#3x-Q!sa%s!#^^$:t!y`&UQ:dfTQ23fS!#3u5!#3g+!#Q0&S7Q:Z!#O[$1!#PK3mQ:iQ9l!t8%u!#B=1:Y!#B521mf0!sU&Q!sU+!%'`1mQ:Y!sy+v!#B,'!#39$wQ5:Q:Yg03T]Q:XQ3Xg03VCQ:WQ6?!%P^<!%sOA!#~AY5CQ!$i>'!$hBBQ3p!$bm-!%s_;1YQ6|Q1MQ6?!#|G%!%so6!#|<-O3!un0!%v3^!$$f%!&$K%X!%P='!t|=!&#8$X!tt9O4!$>T4mQ:w!xp+vO3e!%A;$g03WjS:x!z%&4S:yg03XV!z9'O6S:z!#Fq&yQ:v!#Fq&{!#;I'p+01@!#;NAUfT!#;L&V!#;L'Q!#;L%|O2fOfR!#Ft+!~E-:pQ!}:5:[!#^M%MQ!|l%S:}!|o9Q2!$O>X!s>1!$_$+S:~O1S;0!#:]3;1!s952!#:p%;2O2O3S;3Q5ZQ:x!#F^5!sd$!#Fy8!t:$2O3Q7]O4S;4!#Fy;:gQ!#7A4:uO2S;5!#6f,:l!#Fy%!vP%!#Fy4!#:k/;6!#4`3!#:k/;3O2S;7!#:k2dO2Q;7!#:k2;3!#:k@!uS$O4O2S;8!#:k-!s^$;8!#:kW{Q7l!#:k$2MQ8eO4S;9!#:k%~O2S;:Q:rO4Q4!#yH&:o!#:'+9JQ:s!#8}&;;!#FkC!#;}%S;<!#<$';=!w[09u!wP&S;>!#9t7!|Z$!#9w-;?!xS1NQ:kQ6`!#Hn-!#X50fRO2S;@O2S;A!$%~$;!#U_$;CO4fVQ;6fUQ23fT!#9z5!%M,$:xQ:j!~k%;DQ:u!#Ft$zQ!~Q2A!~VEVfU!~T'|!~T+R!~T%;EO2fPfS!#Fz7;9Q;!~N-!vH0m!#F}2RQ8p!#F}/8o!#?W-Q9lO2S;FO2S;GO2S;HQ66!{t$4_Q;;O4S;IQ23Q!v>;!#3IB2!#3I92Q!#32$J!~w5!%vU3S;L!#32&L!#32$M!#32/!#Fa-!sd$!#F|8!t:$!#32+N!#32/;!#p~,;>Q!yo5;5!yo+!yI%!v-$!#F|5;Q:bO1S;OO!#3/,P!ym4!#3/0MO2S;Q!#3/1;6O2Q;Q!#3/3M!#3/AN!#3/'R!#3//MO1Q;R!#3/V4bQ8?!#3/%<Q8!&/r'!}G&S;S!vG,!zMAS!$<p+S!$<p,;T!#qA4;T!zg6UO2S;VO2S;W!wV$O4!%^>+;=!#4X+9dQ;A!#3U%O4S;X!#4LA!#5^%S;Y!#5a+Z!|u09u!|$&S;[!#4L;A!#4L/\!y[1nQ38Q7o!#IH-!#Qq0fSO2S;]O2S;^!$$5$;_!z%&WQ;PfVQ23fU!#4I5!#48+!$[J';@Q;G!#GC7!wK&;U!w9&O2S;`!$[Y1RQ!$[Y<;V!s\%Q!s\+!$[Y,;F!$[Y:S!$[Y%!s\/!%Li0R!sg&!te,a!#H6'!#4K$bQ6DQ;F!$[~,!#7r$cQ5:fRQ5;fR!$[~CWfOO2S;d!#F=A2!$\%6;cQ;b!u<%a!$\%+!w1%3S;eQ6I!w?'O6S;f!sf&;eQ;a!#DI%;g!#8v/B!#8{GWfV!#8y%;E!#8y'S!#8y%hO2fQfT!#8y'!{R/;[Q!zD5;!#Oc%;iQ2vQ!yy?!#8+G!%Kr%;!&%w4;!&%w&;!&%w$;l!$[0/!%KR-;!&%p%Q6TQ6UO4S;m!#7F0!uK:!u:%!|[2;`O2S;n!#@'%!uS&!#CR4!#7I0o!|m4!#7I0lO2S;p!#7I2PO2Q;p!#7I3!&%=A!uS$!#7I$q!#7I/lO1Q;q!#7IW}Q8c!#7I%vQ9J!#7I-AO2S;r!xo,!#7I@T!#7I+T!#7I-s!#7I5s!#7I5t!}r%u!y{$O4S;v!%P$+;Z!#7U+:2Q;^!#6R%O4S;w!#7IA!#9x1S;xQ!#9n-9u!#8_%S;y!#7F;B!#7F/z!t10;<Q;W!#Eo%{!#9@/38!#9@'O4fXQ;ofWQ23fV!#dG86GQ;]Q;VO3S;|Q;`f0O5Q;fQ!~Y2C!~^KXfW!~\'h!~\+T!~\&}O2fRfUOES;!$?\&!vh/;yQ!u]+!uL2!vB0!xe&;!%G7&!xW$!#<,'<0!un9!#POD8TO1S<1!~y4<!#Oe&<!#Oe$<3!$g'0!$fh,!sd$2O3Q8XQ8YO4S<!#OM6!y|?n!y|+Q23Q!uC&!#CA5!s%/;Q1|!u+3O1O2S<5!xk4S<6!#32/<3O2S<!#O^2;oO2Q<!#O^3<!#O^A<!#O^'<!#O^/!s^$<!#O^W5hQ8!$5R%4_Q9dO4S<9!#35+BO2S<!{|-!#35@U!#35+U!#35,<;!#354<;!#354<<!sK$8A!we$!%4V';x!x=,:NQ38!~;&!#PuC!#5[2!#5N-9!#4B'<=!#3%;C!#3%-<>!t-0;YQ;uQ8e!#EL-!#N@2!v0&<<!|X/!z>'O4fYQ<5fXQ23fW!#CP6!#37'!#B1$;h!'8p$l@S<?!#3B+D!#3GMYfX!#3E&}!#3E'U!#3E$<@O2fSfVOES<A!yO9<9Q!x{Qg03Z<S<BfUO!$;g5!s>%!xv6CO2S<D!xy+S<E!x|<!#GY-!&7@$<F!y66<=Q!x-5!#;BE<BfT!u1:T!u18G!{%%eO4S<H!y0EC!y0P!#H10;}!~r$!xy$!wx5!vRIQ;}!tI%!vP@!u@2<F!tyM6{fTQ1o!#g#o!%So'!w9%I!#g&CQQ1Z!sS$!#g&6S<J!&l7&!{m$Ke!$m{$!#g`$;}O2Q1Q!w3$o!yv%L!uK+6p!|K&!$hr%U!s0'!s;-Q1nfW!sb&!$ov/<J!#K'$Q!t@%<Lg03[hp+01E!~5S!#|3'Q<D!{6<V!{6&V!{6:V!{66O2Q9m!'>C9`!'<h2fWQ1nfV!ve&MQ<@!'<Z&!xl06pfW!x$&N!vV&W!vK+!s>%O!vY,!#pw&!vY/S<PQ6p!sA&S<Q!sl&YO2Q!sa/[!sa8RQ!$rq%!zC2!$rV$!%\`$2O2!%\[N!&?#B3pQ!%U9$7?!&Ab&PO2O3!zv&S<S!$p>'<S!$p:H!u;'Mf0Q1Nf1!sx%2Q1Mf1Q1Nf2!s7&!%Rc4!#Tj&p+01IO2S<TfYfUO3!#Rb@Q1MfTQ!'Ip&!z^$O2S<U!t5&e!xP0<NQ<PQ<QQ!w3&!w02!&FX+!vo[5CQ!&iP$4<Q11!'3k$!vl,V!vl,V!vlC!tn$Qf0Q1X!~F$f1!&vp2Af0Q<TfTO!%3#AQ1QQ<U!sd$e!&mr51pO2S<W!&mr+1pO!&y7'q!zc3X!&mr/1p!&mr3<Y!&xt0!sh/!sF$Z!wF&6p!{n&S<[!|6&[!|62]!sF&\!tT3]!x+Y!&H8_!#7t'!%_ED!&I1I!y?/6!y?-!&IA>!y3%S<!'P,$YQ!&I/&!#5j%!%^8,1q!|u3S<_f0Q<\f8!yIC!s+$Ji2K!%ZU%!$zE$K!#9s+<M!y:%<M!t6&!|v2WQ<XQ<YQ!x\+<[Q<]Q<^Q!tR$1nf\!#;=$7!tYI!tN4@!tN&@!tN'!'MD$Oki2L2Mb!sV$Li2M2Ma!s2$M!#Ao+G!#9[%g03]WS<`fT!#>B0!ypX!&O5,G!x+Ea!xt$J!wu/!%b/$!wu1bQ!#a86!%b|+T!~x%TQ!'VW$e!$r;$!#di%!#iM9<BfS!#<V9S!#<V5!sO'<`fS!xQ1aQ<bf0fVfN!x17!ts,S!ts%S!ts0!#DJ$;~Q<6O3eOBi2N3sfE!sb$NOB!s-~!s-Fi2O3ROM!s3$O!ty&1rQ2\O3eO6i2P2T!yw%Pi2Q2T!yw%Qi2R3Hb!v%%Ri2S3Ha!s3%Si2T2Q!sX%Ti2U2Q!sX%U!t%'!#@TD@f?!#M4%1nf;!#CJ%!'WV%<!#CI%f:f=OEQ1sQ1tfZ!#PB1fiO!#P?&!t7$!'_U1!#Km%;O!'=b%f<O2!'W/8fFfEfDfCfBfAOOf@!sV%g03_GO2f?Q23f>!#H;-ei2V2WM!{_$Vi2W2MU!s2$Wi2X2M!&oL$Xi2Y2H!'@A$Y!#9=$i2Z4SP6!#Hz$Zi2[2LO!s2$[i2\3STK!s3$\i2]2FR!s2$]i2^1j!s1$^i2_2l!&uw$_!s+$1i2`1!'46$`i2a2m!#:L$!s8%0i2b2fc!s2$bi2c1F!s1$ci2d2t6!s2$di2e2t!}u%ei2f2t!%nF$fi2g2t!tt%gi2h3q27!s3$hi2i3q2!sd%ii2j3q!~\&ji2k3q2!sf%ki2l3q2!sg%li2m3q2!#Sk$mi2n3q2!%oG$ni2o3q2!u'%oi2p3q19!s3$pi2q3q18!s3$qi2r3q1!tP%ri2s3q1!tP%si2t3q1!tP%ti2u3q1!t6%ui2v3q1!t6%vi2w3q1!t6%wi2x2q!t5%xi2y2q!t4%yi2z2t!sd%zi2{2t!sc%{i2|2t!sb%|i2}2q!s>%}i2~3s!t0&~i303s!t0%30i312s!t0$31i322s!t0$32i332s!u=$33i342s!u<$34i352s!u;$35i362s!vd$36i372s!vc$37i382s!tl$38i392s!tG$39i3:2s!tF%:i3;2tp!s2$;i3<2g!s2%<i3=2s!s2%=i3>2r!y7$3>o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Ltac get_x13 R := lazymatch R with TNode (TNode _ (Some _) (TNode _ (Some _) (TNode _ (Some ?v) _))) None _ => v end.
Ltac get_x14 R := lazymatch R with TNode _ None (TNode _ (Some _) (TNode _ (Some _) (TNode _ (Some ?v) _))) => v end.
Lemma TNode_eq3 : forall {A} (l l' r r' : tree A) (v v' : option A),
  l = l' -> v = v' -> r = r' -> TNode l v r = TNode l' v' r'.
Proof. intros; subst; reflexivity. Qed.
Lemma Some_eq1 : forall {A} (x y : A), x = y -> Some x = Some y.
Proof. intros; subst; reflexivity. Qed.
Lemma wz_eq1 : forall x y, x = y -> wz x = wz y.
Proof. intros; subst; reflexivity. Qed.
Lemma MS_eq2 : forall r r' (F : bvmap 5 word) (pc pc' : word) (fc : bv 32) rv (m : mem) ro,
  r = r' -> pc = pc' -> MS r F pc fc rv m ro = MS r' F pc' fc rv m ro.
Proof. intros; subst; reflexivity. Qed.
Ltac zreg_eq :=
  lazymatch goal with
  | |- ?x = ?y =>
      first [ constr_eq x y; reflexivity
            | is_evar x; reflexivity
            | is_evar y; reflexivity
            | lazymatch goal with
              | |- MS _ _ _ _ _ _ _ = MS _ _ _ _ _ _ _ => apply MS_eq2; zreg_eq
              | |- TNode _ _ _ = TNode _ _ _ => apply TNode_eq3; zreg_eq
              | |- Some _ = Some _ => apply Some_eq1; zreg_eq
              | |- Z_to_bv _ _ = Z_to_bv _ _ => apply wz_eq1;
                   first [ lia
                         | lazymatch goal with |- ?u = ?v => is_Zlit u; first [is_Zlit v | unfold v] end; reflexivity
                         | cbn [fst snd adl_raw map bZ app]; lia ]
              | |- mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ => unfold mkR; zreg_eq
              | |- _ = mkR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => unfold mkR; zreg_eq
              end ]
  end.
Ltac set_acc A B :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    let va := get_x14 R in let vb := get_x13 R in
    replace va with (wz A) by (cbn [bZ map adl_raw fst snd]; f_equal; lia);
    replace vb with (wz B) by (cbn [bZ map adl_raw fst snd]; f_equal; lia) end.
Ltac az_rd BY p i :=
  let RD := fresh "RD" in
  pose proof (u8ro_read usegs _ p _ i _ (wa (p + i)) BY eq_refl ltac:(lia) eq_refl) as RD;
  try (replace (p + 0) with p in RD by lia).

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma bZ_cons : forall c d, bZ (c :: d) = bv_unsigned c :: bZ d.
Proof. reflexivity. Qed.

Lemma az_bytes : forall (d : list byte) (q1 sp' gp tp t0 t1 t2 q8 q9 x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b : Z),
  bytes_at usegs m p d -> d <> [] -> 0 <= p -> p + Z.of_nat (length d) < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists x15',
      ms' = MS (mkR q1 sp' gp tp t0 t1 t2 q8 q9 (wz (-1)) (wz (p + Z.of_nat (length d))) (wz 0) (wz (snd (adl_raw (bZ d) a b))) (wz (fst (adl_raw (bZ d) a b)))
                   x15' q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6) F (wz PC_AZ_MOD) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp t0 t1 t2 q8 q9 (wz (-1)) (wz p) (wz (Z.of_nat (length d))) (wz b) (wz a) x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_BYTES) fc None m (seg_rom usegs)).
Proof.
  induction d as [|c d IH]; intros until b; intros BY NE Hp Hl MI; [congruence|].
  cbn [length] in Hl, BY |- *. rewrite Nat2Z.inj_succ in *.
  pose proof (u8ro_read usegs m p (c :: d) 0 c (wa (p + 0)) BY eq_refl ltac:(lia) eq_refl) as RD.
  replace (p + 0) with p in RD by lia.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at usegs m (p + 1) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. exact (proj2 BY). }
  unfold PC_AZ_BYTES. ustep AZ_TRAP. do 5 zs.
  replace (wz (a + bv_unsigned c + b)) with (wz (b + (a + bv_unsigned c))) by (f_equal; lia).
  rewrite bZ_cons, adl_raw_cons.
  destruct d as [|c2 d2].
  - cbn [length] in *. replace (Z.succ (Z.of_nat 0)) with 1 in * by reflexivity. zs. br_false.
    apply evt_done. eexists. cbn [bZ map adl_raw fst snd]. replace (1 + -1) with 0 by reflexivity. reflexivity.
  - pose proof (Nat2Z.is_nonneg (length d2)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_true.
    eapply evt_mono; [eapply evt_eq; [| eapply (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m (p + 1) (a + bv_unsigned c) (b + (a + bv_unsigned c)));
                      [exact BY' | discriminate | lia | lia | exact MI]]; zreg_eq |].
    intros ms' (x15' & ->). eexists. zreg_eq.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma Forall_bZ : forall d, Forall (fun b => 0 <= b < 256) (bZ d).
Proof.
  induction d as [|c d IH]; [constructor|]. rewrite bZ_cons. constructor; [|exact IH].
  pose proof (bv_unsigned_in_range 8 c) as R. change (bv_modulus 8) with 256 in R. lia.
Qed.

Lemma adl_bnd : forall d u v U V N, 0 <= u <= U -> 0 <= v <= V -> Z.of_nat (length d) <= N ->
  0 <= fst (adl_raw (bZ d) u v) <= U + 255 * N /\ 0 <= snd (adl_raw (bZ d) u v) <= V + N * (U + 255 * N).
Proof.
  intros d u v U V N Hu Hv HN.
  destruct (adl_raw_bound (bZ d) u v (Forall_bZ d) ltac:(lia) ltac:(lia)) as [H1 H2]. rewrite bZ_length in H1, H2.
  set (n := Z.of_nat (length d)) in *. assert (Hn : 0 <= n <= N) by lia.
  assert (M1 : 255 * n <= 255 * N) by lia.
  assert (M2 : n * (u + 255 * n) <= N * (U + 255 * N)) by (apply Z.mul_le_mono_nonneg; lia).
  lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_tail1 : forall (d : list byte) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (q1 t0 t1 t2 q8 q9 q10 x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (p a b lo : Z) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -128) (az_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j) ->
  stk usegs m lo (bv_unsigned sp + -128) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
  bytes_at usegs m p d -> d <> [] -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^63 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv usegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono usegs m0 m ->
  evt usegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR q1 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 q8 q9 q10 (wz p) (wz (Z.of_nat (length d))) (wz b) (wz a) x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_TAIL1) fc None m (seg_rom usegs)).
Proof.
  intros until j. intros FR STK LO SP63 BY NE LE Hp Hl Ha Hb MI MU WM.
  destruct (adl_bnd d a b (2^32) (2^39) 15 ltac:(lia) ltac:(lia) LE) as [B1 B2].
  unfold PC_AZ_TAIL1. zs.
  eapply evt_cut.
  { eapply evt_eq; [| eapply (az_bytes d); [exact BY | exact NE | lia | lia | exact MI]]. reflexivity. }
  intros ms' (x15' & ->).
  eapply az_mod; first [exact FR | exact STK | exact MI | exact MU | exact WM | unfold RLIM; lia].
Qed.

Lemma az_tail : forall (d : list byte) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (q1 t0 t1 t2 q8 q9 q10 x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m m0 : mem) (p a b lo : Z) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -128) (az_frame ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j) ->
  stk usegs m lo (bv_unsigned sp + -128) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 ->
  bytes_at usegs m p d -> Z.of_nat (length d) <= 15 -> 0 <= p -> p + Z.of_nat (length d) < 2^63 ->
  0 <= a <= 2^32 -> 0 <= b <= 2^39 ->
  mem_inv usegs m -> munch [(lo, bv_unsigned sp)] m0 m -> wmono usegs m0 m ->
  evt usegs (az_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (Z.lor ((snd (adl_raw (bZ d) a b) mod ABASE) * 2 ^ 16) (fst (adl_raw (bZ d) a b) mod ABASE)) lo m0)
    (MS (mkR q1 (wz (bv_unsigned sp + -128)) gp tp t0 t1 t2 q8 q9 q10 (wz p) (wz (Z.of_nat (length d))) (wz b) (wz a) x15 q16 q17 q18 q19 q20 q21 q22 q23 q24 q25 q26 q27 t3 t4 t5 t6)
        F (wz PC_AZ_TAIL) fc None m (seg_rom usegs)).
Proof.
  intros until j. intros FR STK LO SP63 BY LE Hp Hl Ha Hb MI MU WM.
  unfold PC_AZ_TAIL. destruct d as [|c d].
  - cbn [length Z.of_nat]. zs. br_true. cbn [bZ map adl_raw fst snd].
    eapply az_mod; first [exact FR | exact STK | exact MI | exact MU | exact WM | unfold RLIM; lia].
  - pose proof (Nat2Z.is_nonneg (length d)) as L2. cbn [length] in *. rewrite !Nat2Z.inj_succ in *.
    zs. br_false. replace (Z.succ (Z.of_nat (length d))) with (Z.of_nat (length (c :: d))) by (cbn [length]; lia).
    eapply az_tail1; first [exact FR | exact STK | exact BY | discriminate | exact MI | exact MU | exact WM | cbn [length]; lia].
Qed.

(* [comment removed for export] *)
Lemma firstn_blk : forall (q : nat) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (d : list byte),
  firstn (S q * 16) (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::d)
  = [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15] ++ firstn (q * 16) d.
Proof. reflexivity. Qed.
Lemma firstn_blk0 : forall (d : list byte), firstn (0 * 16) d = [].
Proof. reflexivity. Qed.
Lemma bZ_app : forall xs ys, bZ (xs ++ ys) = bZ xs ++ bZ ys.
Proof. intros. unfold bZ. apply map_app. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_blk16 : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (q1 sp' gp tp q22 q23 q24 q25 q26 q27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b n : Z),
  bytes_at usegs m p (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  0 <= p -> p + 16 < 2^63 -> mem_inv usegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt usegs (fun ms' => exists q23' q24' q25',
      ms' = MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) (wz (p + 16)) (wz (n - 16)) (wz (snd ab)) (wz (fst ab))
                   (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) (wz 15) (wz (p + 16)) q23' q24' q25' q26 q27 (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
               F (wz 0x1b20c) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) (wz p) (wz n) (wz b) (wz a)
             (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) (wz 15) q22 q23 q24 q25 q26 q27 (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
        F (wz PC_AZ_DO16) fc None m (seg_rom usegs)).
Proof.
  intros until n; intros BY Hp Hl MI. cbv zeta.
  az_rd BY p 0. az_rd BY p 1. az_rd BY p 2. az_rd BY p 3. az_rd BY p 4. az_rd BY p 5. az_rd BY p 6. az_rd BY p 7.
  az_rd BY p 8. az_rd BY p 9. az_rd BY p 10. az_rd BY p 11. az_rd BY p 12. az_rd BY p 13. az_rd BY p 14. az_rd BY p 15.
  unfold PC_AZ_DO16. do 16 (ustep AZ_TRAP). do 51 zs. cbv beta.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 3 eexists. zreg_eq.
Qed.

(* [comment removed for export] *)
Lemma az_do16 : forall (q : nat) (d : list byte)
    (q1 sp' gp tp q22 q23 q24 q25 q26 q27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b n : Z),
  bytes_at usegs m p d -> (1 <= q)%nat -> 16 * Z.of_nat q <= Z.of_nat (length d) -> Z.of_nat (length d) = n -> n < 16 * Z.of_nat q + 16 ->
  0 <= p -> p + n < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists q23' q24' q25',
      ms' = MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) (wz (p + 16 * Z.of_nat q)) (wz (n - 16 * Z.of_nat q))
                   (wz (snd (adl_raw (bZ (firstn (q * 16) d)) a b))) (wz (fst (adl_raw (bZ (firstn (q * 16) d)) a b)))
                   (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) (wz 15) (wz (p + 16 * Z.of_nat q)) q23' q24' q25' q26 q27 (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
               F (wz 0x1b210) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) (wz p) (wz n) (wz b) (wz a)
             (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) (wz 15) q22 q23 q24 q25 q26 q27 (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
        F (wz PC_AZ_DO16) fc None m (seg_rom usegs)).
Proof.
  induction q as [|q IH]; intros until n; intros BY Hq Hlo Hn Hhi Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hn. rewrite !Nat2Z.inj_succ in Hlo, Hn.
  assert (BY' : bytes_at usegs m (p + 16) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at usegs m p ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H. exact H. }
  rewrite firstn_blk, bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_blk16; [exact BY | lia | lia | exact MI] |].
  intros ms' (q23' & q24' & q25' & ->).
  zs. destruct (Nat.eq_dec q 0) as [->|NZ].
  - br_false. rewrite firstn_blk0. cbn [bZ map adl_raw]. apply evt_done. do 3 eexists. zreg_eq.
  - br_true.
    lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
      let va := get_x14 R in let vb := get_x13 R in
      lazymatch va with Z_to_bv _ ?A => lazymatch vb with Z_to_bv _ ?B =>
        eapply evt_mono; [eapply (IH d) with (p := p + 16) (a := A) (b := B) (n := n - 16);
                          [exact BY' | lia | lia | lia | lia | lia | lia | exact MI] |] end end end.
    intros ms' (q23'' & q24'' & q25'' & ->). do 3 eexists. zreg_eq.
Qed.

(* [comment removed for export] *)
Lemma bv_swrap32_eqm : forall a b, (a - b) mod 2^32 = 0 -> bv_swrap 32 a = bv_swrap 32 b.
Proof.
  intros a b H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 32) with 4294967296 in H. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.
Lemma swrap32_cnt : forall c, - 2^31 <= c < 2^31 - 1 -> bv_swrap 32 (c mod 18446744073709551616 + 1) = c + 1.
Proof.
  intros c Hc. rewrite (bv_swrap32_eqm _ (c + 1)); [apply bv_swrap32_id; lia|].
  replace (c mod 18446744073709551616 + 1 - (c + 1)) with (- (c - c mod 18446744073709551616)) by lia.
  rewrite (Z_div_mod_eq_full c 18446744073709551616) at 1.
  replace (18446744073709551616 * (c / 18446744073709551616) + c mod 18446744073709551616 - c mod 18446744073709551616)
    with ((c / 18446744073709551616) * 4294967296 * 4294967296) by lia.
  rewrite <- Z.mul_opp_l. change (2 ^ 32) with 4294967296. apply Z.mod_mul.
  lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma az_iblk16 : forall (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : byte) (rest : list byte)
    (q1 sp' gp tp q11 q12 q21 q22 q23 q24 q25 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b c : Z),
  bytes_at usegs m p (c0::c1::c2::c3::c4::c5::c6::c7::c8::c9::c10::c11::c12::c13::c14::c15::rest) ->
  0 <= p -> p + 16 < 2^63 -> - 2^31 < c < 2^31 - 1 -> mem_inv usegs m ->
  let ab := adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b in
  evt usegs (fun ms' => exists q1' q21' q22' q25',
      ms' = MS (mkR q1' sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12 (wz (snd ab)) (wz (fst ab))
                   (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21' q22' q23 q24 q25' (wz (p + 16)) (wz (c + 1)) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
               F (wz 0x1b068) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12 (wz b) (wz a)
             (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21 q22 q23 q24 q25 (wz p) (wz c) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
        F (wz PC_AZ_IN16) fc None m (seg_rom usegs)).
Proof.
  intros until c; intros BY Hp Hl Hc MI. cbv zeta.
  az_rd BY p 0. az_rd BY p 1. az_rd BY p 2. az_rd BY p 3. az_rd BY p 4. az_rd BY p 5. az_rd BY p 6. az_rd BY p 7.
  az_rd BY p 8. az_rd BY p 9. az_rd BY p 10. az_rd BY p 11. az_rd BY p 12. az_rd BY p 13. az_rd BY p 14. az_rd BY p 15.
  unfold PC_AZ_IN16. do 16 (ustep AZ_TRAP). do 50 zs. cbv beta. rewrite (swrap32_cnt c) by lia.
  set_acc (fst (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b))
          (snd (adl_raw (bZ [c0;c1;c2;c3;c4;c5;c6;c7;c8;c9;c10;c11;c12;c13;c14;c15]) a b)).
  apply evt_done. do 4 eexists. zreg_eq.
Qed.

(* [comment removed for export] *)
Lemma az_in16 : forall (j : nat) (d : list byte)
    (q1 sp' gp tp q11 q12 q21 q22 q23 q24 q25 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p a b : Z),
  bytes_at usegs m p d -> (1 <= j <= 347)%nat -> 16 * Z.of_nat j <= Z.of_nat (length d) ->
  0 <= p -> p + Z.of_nat (length d) < 2^63 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists q1' q21' q22' q25',
      ms' = MS (mkR q1' sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12
                   (wz (snd (adl_raw (bZ (firstn (j * 16) d)) a b))) (wz (fst (adl_raw (bZ (firstn (j * 16) d)) a b)))
                   (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21' q22' q23 q24 q25' (wz (p + 16 * Z.of_nat j)) (wz 0) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
               F (wz 0x1b06c) fc None m (seg_rom usegs))
    (MS (mkR q1 sp' gp tp (wz (-6)) (wz (-7)) (wz (-8)) (wz (-13)) (wz (-14)) (wz (-1)) q11 q12 (wz b) (wz a)
             (wz (-3)) (wz (-4)) (wz (-5)) (wz (-15)) (wz (-16)) (wz (-17)) q21 q22 q23 q24 q25 (wz p) (wz (- Z.of_nat j)) (wz (-9)) (wz (-10)) (wz (-11)) (wz (-12)))
        F (wz PC_AZ_IN16) fc None m (seg_rom usegs)).
Proof.
  induction j as [|j IH]; intros until b; intros BY Hj Hlo Hp Hl MI; [lia|].
  rewrite Nat2Z.inj_succ in *.
  do 16 (let c := fresh "c" in destruct d as [|c d]; [cbn [length] in Hlo; lia|]).
  cbn [length] in Hlo, Hl. rewrite !Nat2Z.inj_succ in Hlo, Hl.
  assert (BY' : bytes_at usegs m (p + 16) d).
  { lazymatch type of BY with bytes_at _ _ _ (?a0::?a1::?a2::?a3::?a4::?a5::?a6::?a7::?a8::?a9::?a10::?a11::?a12::?a13::?a14::?a15::d) =>
      change (bytes_at usegs m p ([a0;a1;a2;a3;a4;a5;a6;a7;a8;a9;a10;a11;a12;a13;a14;a15] ++ d)) in BY end.
    pose proof (proj2 (proj1 (bytes_at_app _ _ _ _ _) BY)) as H. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ] in H. exact H. }
  rewrite firstn_blk, bZ_app, adl_raw_app'.
  eapply evt_cut; [eapply az_iblk16; [exact BY | lia | lia | lia | exact MI] |].
  intros ms' (q1' & q21' & q22' & q25' & ->).
  zs. destruct (Nat.eq_dec j 0) as [->|NZ].
  - br_false. rewrite firstn_blk0. cbn [bZ map adl_raw]. apply evt_done. do 4 eexists. zreg_eq.
  - br_true.
    lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
      let va := get_x14 R in let vb := get_x13 R in
      lazymatch va with Z_to_bv _ ?A => lazymatch vb with Z_to_bv _ ?B =>
        eapply evt_mono; [eapply evt_eq; [| eapply (IH d) with (p := p + 16) (a := A) (b := B);
                          [exact BY' | lia | lia | lia | lia | exact MI]]; zreg_eq |] end end end.
    intros ms' (q1'' & q21'' & q22'' & q25'' & ->). do 4 eexists. zreg_eq.
Qed.
