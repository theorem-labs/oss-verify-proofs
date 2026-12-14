(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanIMemcpy.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/AS/AsanIMemcpyB.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import SumsLib Sums_codeB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanIMemcpyB () := KReplay.lz_vm "#$/+C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS7SumsLib7code_atK47Corelib7Numbers7BinNums1Z01!tKr<AsanIMemcpyB=im!s/$_wordsI!tV+4Init5Logic3and00!sA82eq!s@49Datatypes6option00I45stdpp9bitvector;definitions2bv00!ux>N02!sD=8positive!sKI3C4ELinuxProcessSemantics?!s<2>Riscv!sE+:fetch!vC$!wTr5Hoare3at_K!vfC!xws:Sums_codeB7W_64968C56Stdlib6ZArith6BinInt1Z3add!zd@2!tk~!tk%c!t0~!t0$70!t0~!t0%4!t0~!t0%8!t0~!t0%!wN~!wN%8!wN~!wN%8!wN~!wN%88!#6/74True!#61=3nat00!#4S:5Riscv7Prelude5bvmap!#5LF1I!}p?0!#5$w6ret_ok!t&r8PropExec4getrK!#9NC1K!wL=1!#5C;2le!sB>t!sB<6of_na!sF=3sub!#<69x00I!vIq6CatSim6msteps!xTt!wP,mkst!#@1~>asanreflect_fx!#Biy4memk!{px:regs!sM%C4!y0&5Lists4List2In!v\~B<!#Cg&clob!xr{9u64_rangeC!}I@;bv_unsigned!|4=powC!#5w:7nat_indK!#6@?!~U92ex!#Azs!uy+6regupd!uvA7Z_to_bv!{&z2b_!uo83and01K!#3f~!#D-s!uJ'!~\2!#<$;4bool!#<%J6bv_eqb!wsA4BvWf!yE|v_addi!zf:q!{$4!#J+4!w7{6mc_lbuK!w/A!#Ie~D!#GQ%!v:78eq_ind_r!#6I'9micromega;ZifyClasses7rew_iff!sMB5mkrel!t89iff_refl!siEapp!#4|;>pow_pos_nonneg!sN<:pow!sJ&!wA=list01I!t_5:ZM!tj,!t#$!wY$!#E@=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!~j>!uq%1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!#<O=!~^%1!sxA=!sx0C!y]<4find!zB@3!sD@1!zBF8!sJF5!wPI3!sMI5!t@F3!#7ey5mc_sb!#7D~!#Vew!#;_':getr_other!#Ql=N00!#=S@5bv_eq!#8#76!#99$!#NG75Fals!#TO/!#S\<0!t+89!sh$_ind!sE83not!#HT{!vY$same!yrz8sb_val_!#AoA9bv_!#IZ%!u`{step_addi!#fNY8is_ecall!|7~!|7%c!t0~!t0$8!#U0{;!w+$bne_ft!u<~!u<%4!u<{4c_eq!#P{<eqb!#Zn<eqb_eq!#BnA!#>#6!#Bn:2!#97C5Psatz06!sOK4!#?M=3Pol!#>|-!#a353!t6K2!#Sx@!u{O!#B>E!x|s7StepTac6u_Z2bv!tOE7!tOteq!#O^%jalr!t+z<!}h$jalr_x0!}i~!}i%8!#VP~s!#ZIs!#_t$7at!#9/$!t'w>!#`y+_upd!#U48or!#kW-!s@20!sZ<2!u$x?!u$-ref!#;Vr<Ref!#bg$Lib:runs_trans!#6q24Znat5Nat2Z8inj_succ!sJ>9i!#SV'!#9+zbtgt!#<G~!#<G$tk!#9s;7eqb_neq!#JjE7!y1x@!y1-!w{$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition imemcpy_words : list (bv 32) :=
  [W_64968; W_6496c; W_64970; W_64974; W_64978; W_6497c; W_64980; W_64984; W_64988].

Definition imemcpy_clob : list reg := [11; 12; 13; 14].

Section IMEMCPY.
  Variable segs : list Segment.
  Variable base : word.
  Variable mem0 : word -> option byte.
  Variables dst src : word.
  Variable n : Z.
  Variable bs : list byte.
  Variable rom : word -> option byte.
  Hypothesis HCODE : code_at segs base 0 imemcpy_words.
  Hypothesis HOK : cpyH segs mem0 dst src n bs.

  #[local] Abbreviation MK := (memk mem0 dst bs).
  #[local] Abbreviation B := (b_ bs).
  #[local] Abbreviation CL := (fun r => In r imemcpy_clob).
  Let Hn0 : (0 <= n)%Z := cHn _ _ _ _ _ _ HOK.
  Let Hnws : (bv_unsigned src + n < 2 ^ 64)%Z := cHnws _ _ _ _ _ _ HOK.
  Let Hnwd : (bv_unsigned dst + n < 2 ^ 64)%Z := cHnwd _ _ _ _ _ _ HOK.

  Ltac get_code :=
    let HC := fresh "HC" in
    pose proof HCODE as HC; cbn [code_at imemcpy_words Z.add Pos.add Pos.succ] in HC;
    destruct HC as (C0 & C4 & C8 & C12 & C16 & C20 & C24 & C28 & C32 & _).

  Ltac mlbu F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lbu _ _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vn.
  Ltac msb F D kk :=
    chain_step; [reflexivity
      | eapply (mc_sb _ _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | apply sb_val_b | lia | lia]
      | step_simpl]; vn.

  Lemma imemcpy_loop : forall (i : nat) regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = at_ dst n ->
    (0 <= k < n)%Z -> Z.of_nat i = (n - 1 - k)%Z ->
    exists regs',
      msteps segs (mkst regs (at_ base 12) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanIMemcpyB ()) [] "#&<Xp%1p%2p%3p%4p%5p%6p%7p'2p,5HCODEg0000p,4segsp,4baseg001OS10g001mO4g003WS11g0042S12g004LS13g004nS14g005QS15g005oS16Q!s%-g006TS17O1O1S18O1S19O1S1:O1S1;!s<%<O1S1=g0079S1>!tY&g008;S1?!ta&Q10O2O2g009TS1@Q1<g00:6O2O3S1AQ11Q12Q1=Q!sf+Q!sa+g00;XS1BQ!uG$<5S1CQ!tX%DO2S1EO2O2Q!sy'<S!sy%F!sy@Q1BQ1EQ!sg%G!sg0>5!sg%H!sgEG!sg&I!sg0?WS1J!sj%K!sjEI!sj&L!sj0A9S1M!sj%N!sjEL!sj&OO2S1P!sm-B[S1Q!sm%R!smEO!sm&SO2S1T!sm-D=S1U!sm%V!smES!sm&WO2S1X!sm-E_S1Y!sm%Z!smEW!sm$O2S1[!sj-GAS1\!sj%]g00HcS1^O2S1_O2S1`O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fg00I?S1gg00I^Q!{U$JJS1h!{O$!{G&iO1S1jQ14Q15!s>$;O1S1kO1S1lO1S1mO2S1nQ1mg00JoS1og00KMS1pf1O!uH%mg00LiS1qf3g00NFS1rQ1jQ1C!t2$g00NiS1sO3S1tO2S1uf!uC$v!sb%Q1qf4Q!sX,hQ1i!tg%wQ!s[%xO2S1y!vJ$3srcf2!v'%z!sf,5!sf16!s+$!uU&{O1S1|O1S1}!sv&~O2S20!sv%dstf3!sv$21!sv,6!sv-6Q!si$22O1S23!si%24O2!sf+p,1nO2S25O3S26Q11g00OES27Q10f5!~^$OaS28f5!sP%O2S29!t:$og00P=S2:f9!vE$P]S2;Q2;p,1n!v\'O2S2<f6O2S2=O3g00Q:S2>Q1n!s%$1g00QTS2?!#40+S3S2@g00TPS2Af:!yy-23O2S2Bg00V;S2Cp,4mem0!u;'2bsf8O4S2Dp,3romO5S2EQ2@Q2Af0f9Q!sW7!uG$4S2F!sY,G!ts$WWS2H!yi$jO1S2Ig00Y7S2JQ2If0g00YNO3i201rpB0120S2Kf:f0O3S2LO2i215regs'!sC$1S2MO2pB1000!s+Gi221kpB1122i233ret!s3$3i244regs!s4$4S2Ni251i!s4$5S2Of0Q1AQ1f!}\$FQ1eQ!s:%!s1$11Q1HQ1d!s:&!s1$11Q1KQ1c!s:&!s1$11Q1NQ1b!s:&!s1$11Q1RQ1a!s:&!s1$11Q1VQ1`!s:&!s1$11Q1ZQ1_!s:&!s1$11Q1]Q1^!s:&]Q1^g00[7S2P!{r%O1Q11Q!z%$g00\YS2QQ1l!sB&2S2RO2Q28Q2Rg00]C!{6'!|$%2S!s6$kO1S2TO2S2UO2O2Q!t%$dst!t%-Q!s|'dstO2S2V!s|&VQ2UO2S2WO2Q1gg00]`Q1gQ2N!x#$5!z`$mQ1oQ!#32&vQ1zQ21Q26Q!{i'Q2:g00^AS2XO1Q!{J&^`S2YQ1nQ2Mg00_:S2ZQ!s%$f9!}P1h!~H-2[!s,%\!}Z&]g00`YS2^Q1l!u8$5Q19O1S2_g00a?S2`!{[%7O2!}K%aO3S2bQ1~Q!~&%cQ1x!#3|'!~D'dO3S2eg00bYS2fQ!}0+!|8&9Q2B!|98f7O4S2g!|7,h!sX%Q2ef8Q!|P/iO3Q2HQ2Kf9Q2eO3S2jg00c4S2k!t:+hQ!~B$dSS2lg00f9S2mQ1ng00fYS2n!v@$!vF$!v+$g00gFS2o!s7%O!u:%p!vh'0!vN&qO3f9!w&%2pQ!v+%rn010!s#$20001g00giS2sQ2B!#;8$2tQ!uJ/uQ2ig00iHS2vQ13Q1mO1g00ibS2w!s3$O2S2xg00jDS2y!#CG+!vJ/!w3'!#3g%3HO!v#$B!t4%Q1JQ!u1,wQ1sQ!uN%1w!uN&z!sC$5Q!#7W${!uV%Q2oQ!s2$!sK&|f7!s$$RQ2vQ2mg00kbS2}O2S2~g00lBS30g00mdS31!{&$!#9r&7O2S3!#8u$2Q1mf0!sA,8O2O3i261b!{e$6Q2vQ1mQ32O2Q1qf9Q1xO2S33f4O6S34g00nBS35!{m+Q!{h%;Q2<!t5%6O3!sC&10Q36O3S37g00niS38!s<$o!sE%O1Q1of0i271x!tI$7!s>-!#9\$oN!s9%f1f0O3S39O1i281y!sU$8!s[%S3:!tT+1of0!sq'0O1S3;g00olS3<Q1g!tJ'!u'%:!sS0!s1-g!uw$oQ2:f0O1O2!t4'=Q2XQ10!sD&10O2O<S3>Q36Q3!vS%oQ36O2S3?O<f0O4S3@Q37g010QQ2SQ2TO2S3AQ28!sl$SO2!#4T&T!#4F$10Q2U!#9%0S3B!sK'SO2S3CQ1^g0119!sw%f1O3pB0000i292Ha!ty$9S3DQ!sP$!sa'!s{/!sF$E!v|$11]S3Fg012=S3GO1g012iS3HQ!s3&3IS3I!wC$O2S3Jg013gS3K!wh$g014ES3Lg014iS3M!s;'5TS3Ng0163S3OQ3Og016SS3Pg0173S3Q!tG%7^S3R!s1%8AS3S!vo$!yR$Tg018dS3U!w&'S3VO3g019GS3WQ3TO4g019nS3XO7g01:NQ!tK&Q3PO2S3Yg01;0f0f2!|1'1;bS3ZO2Q12!s6%<Bf0f2O2Q3ZO3dg01<n!t<%f1O3O4S3[i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!wE$=S3\!{I+Q1Bf0!u>$f0O3!wE$=S3]f0f;O1i2>7__arith!sn$>i2?7__sat33!s7$?i2@!s7&4!s7$@i2A3Hi0!s3$AS3^Q!yy$Q3AQ3BQ3DQ!xH$!zG$F!x4$Q!x<,=MS3_!sA$!xB$2O2S3`f!s@$kS3a!vb$O4S3bQ!xQ,>IS3c!w#,NQ!xB$Q!x=$>mS3d!sB7Q3L!s=9Q!tL$Vg01?QS3e!x;$Q3XO7S3f!s[BTg01@8S3gQ!yC&!#>L%2S3h!sk+iO7Q2wQ3OO1Q!ti;!t7DQ3eQ!sz+O7O8Q3YQ3[!xx%!xl%!xc%!x[%i2B4__x!#3'$BS3j!wF&!#?i&f!{%$kQ28f0!|V%lO2!sD,!s8$mQ27f1f2O2!}^0=!s+$BS3nf0p,1nf;f5O!y/%>!y5%!y&%!x{%!xx5p-0!xx6Q3J!xO'Q!xJ9!vZ=g01@_S3o!sE7f3O6!wF/f!vXEC4__p!|C%CS3p!t~&11Q3kf1O2Q3m!v+4CS3qf0Q28f;!#@g%3r!v6AS3s!v9<!v<7b!v<[!v494O6S3tQ!zZ1!z@@R!zF'!#5Y$!#Md'3uO3S3v!z^1!w&B!zT%!w$'w!um,11f2Q!zI$27Q1Bf1!t7,f!zD8!wD'xf0!zy&;O2S3y!zW+4!wG=zOIQ!#?u+!#V5'23!#V5&3{Q1m!#Ei1lQ2Zf:Q2]Q!#G/'2_Q!#Fz&8!#Fz%3|O3S3}f0Q!#Oe,3~!#Ey&ZQ2ZQ3}!#GA&Q1xQ2d!#D]$!#F7+40O3!vA$6Q!#F$,!tQ%b!u%/CQ1:O1S41O2S42!#Do-43!sW,2sQ42!#E<$44!#Gy7Q1Bf7!xH-45O4S46!st,7Q2iQ2xg01ACS48!#EFKQ2bQ42!#EG&M!#ED&}!#ED,}!#Dw$4!#GR$|f7f7Q2afNQ2~g01B`S4:!wr'qf9Q1~O2S4;!#Df3dst!#Df$!vW%S4<!xP-!sD$7O2S4=Q4<!#D}%4=O2Q4;f3O6Q1q!vx$!t&$>g01DBS4?f9!x[$aQ1~Q12Q2I!w|$]O3S4@g01EeS4AQ14f0O1Q14!#NV$!#XI$4f2O1!#DP$!#Ek&Qf3f2O2!s/%1!tw%1000S4B!sI,2f1!sI%2f0O2!sc&4f3O1!sA$3S4C!s\%Q4C!s\,4f3!s\%4!#Zo$!sI%g01FCf2!tT%f1n20!#KG&12!s-%0i2D2b!#8w$Di2E2b!#5Q$Ei2F1n!s1$FS4DQ!u\44!}3%D!s+$E!s+$FS4Ef0!x?$~Q2]f1O4!to+!s<%O2S4F!s4&2]O2S4GO3g01FgS4H!~`$}!~i%p-0f0g01GCS4Ig01G`S4J!s;$Q1^Q4IQ4Ii2G1pn0112G0003!uN$!uS&S4K!sG$H1z!sG$H0003001012G!s'$i2I1e!uS$IS4L!zG$\f0O6Q!t;$HEQ4If0O2S4Mi2J1HpB212Ji2K2Hc!s2$K!s8%!sh$Kg01HdS4NQ4@O1eO5S4OO6S4PQ3^!z=&2a!zi/3|!~8,!zC$2aO2!z<&2]O2g01I=S4Q!z9,!z6$2]Q2qO3S4RQ4DQ!w0'!s<$!w0-4G!v}'qO2S4SO3Q!vx%2\!vx-Q4I!vf%!v=1!v`'!v8'TQ1s!#>l$6!w:$M!um'!uy3Q4NQ4RO1eO4O6S4Ug01J_!#Uf'S4VQ3sQ3zOJ!#6p641!#6p&4W!#6p6!#6G$!#4`98!#4`-XO4S4Y!#4`+ZQ!#6DN!#nn$iO1!s$$2Q!#5R-[!s['mQ1nQ!#Ui$49!#UJ-!#4y&!#Rr%4\O3!x?$ZQ2bQ49Q2s!xQ&49!xQ$L?S4]Q2{Q1r!s+$!u<%!#Sc,!uM'!st$^O2S4_O2O3!#VA0!s}$P!#7~%`!u%0a!#7U'LgS4bQ2l!uv+bQ1P!sR+Q1QQ49!s%$^fJ!#Ke'NIS4cQ1Q!vx%dg01OIS4eO=!x1&!#6}$!#;d4!#:w&sf0Q!uW9O3!x[%fO3Q4`Q!ww/g!ww-S4h!t9'=Q!s2+!#7p&Q45O2S4i!tS?f0!t05j!y%/!sy&T!u@@!t@,XO2S4kO3S4lf0!s|0m!z#@!xq$1~Q4iO3S4nQ1T!wo0o!yr62zQ!yX$4nQ2Z!s+$z!yX&!s2$O2Q!x|41!x|&T!x|&p!t30q!x|%Q!xw0!tZ1Q1U!t5$zQ4^fF!xw%Q4cQ1U!xr%rg01PkS4s!xr+!#;x%xO2S4t!vc:4lQ1xQ!x[%p!vS0u!x[0v!sz&33Q!s2,2!s2,!#[_&!xg&w!t=?!xg%!t<1x!xg6X!u&@!t@,!xg$yO3S4z!xg2{!u:0|!xj74n!uw$wO3S4}Q1X!w]0!#DB$lQ4}!x&$X!x&%50!sK/51!~$+RM!x+/!st0Q1Y!#4@+23!#4@+23!#3J$52!#`Y%1|O1S53!#5J,6!#f|,!s%-!#g%$!s$5S54!t,&53Q54!t,&5fB!#C5$T1S5!w%+!zo$1~O2S57!s7$!#X<%USS58f0!sG$zQ24!~q$59Q3Z!vm+5!#Cz&4iQ!s2+!{h&4O2S5!#D/&2mQ58Q4kf0O2S5<!sj0!zi1!s^%>Q!s=-f9!s<&?!s<,25!s2'oQ1BQ2V!z3%5@!s7$!u8&W0S5Af!#l<%!#J,%!sS$!#Oi%5B!uJ%CO2S5D!tc,H!t#&5B!st+Q5A!t6'XO2S5E!u@%F!s[/!#To'!sX'f1!sL%G!sL$!#>=$!#DP%5H!#DP%39!sU,2f1O2S5I!s{&1000S5JQ5H!sI,3f!u$$K!sI-g01WM!t9%f0!#Dn8L1m!tr$L!s+$F!tx&5JpB1!s;$112Ff0Q5EQ5BQ!#ex98O2S5L!#ex-5LO3S5MQ!#es7!t8$!#en+!#eA,3;Q3>Q5LQ5L!#d'%5LO2S5NO<f1O4Q5M!#Sx81og01WmS5OQ3Gg01XMS5Pg01Y9S5!#aU%YbS5!#aU%ZK!s-&lS5S!#?e&5Tg01[JS5U!sC%\3S5VQ5V!tg$O1S5WO2S5XO3Q!sH$Q2!xZ$YO3g01\RS5ZO2!#UO&O3S5[!#UT+!#^_$`f1!#^d%3O2S5\O4S5]!#UnC!#^4@Q3Wg01]>S5^!vJ$!s+$!#]c%h!uO+_Q3uO3Q3hO3S5`!#]p&5a!#V:+!#W;f5O6S5b!u$BhQ3gQ5_!#^H'!#WeRR!sl'uO3S5cO3S5dQ3W!sH,5_O3S5e!u[+fO8!#WvHi2M4__x!}f%M!s+$C!yv/!{A,2;Q2;f2!#F8,5g!}S%!w#$iQ11f4Q28f2f3!$1K$!#f3&2Q1Bf3!s_/jO2S5k!sB$f4O2S5lO3S5m!#}_1!#Y#0M!#Y,$!#Y&'<O2S5np,1nf<Q2Vf3f6O6!#Y/:O!#]j$JQ5Cg01]aS5o!~6$!#]c5!ut0!|g$Q5PQ!|]$!{i&5VQ5WO1S5pO2S5q!sB'X!sK3!|P$2S5rQ5YO3O3S5sO3S5tQ!|C3u!|C3!s+$5\f2Q!#gs+5vf1!s5,!|PeQ!|K0!yr'w!|V'8O2S5xO3S5y!yl&!|F[!tXCeQ5x!zw+zQ5b!t9]f!}\;6O6S5{!}/L!td$!}5,!{G$|!tr+}O8!|mK!|e/i2N4__p!#W\$N!z$3!|v2!#a{1S5~O3!#ia+3O2S60f4!#iu-2O2S61f6!#ua'1Bf3f4!#j#/!|lD!s+$Nf0Q2WQ3r!#g?$!|k%5f?O8!|m;!#pIJ!#g9F!w_?5|Q3gg01_?!t'$!#:/$SO2Q1lO3S62!wi'63!xW+63!wpI!u#&28Q1B!#mu$Q2U!#yB%B!#mh$!#xK2!v^&!#mh$Q2Vp,4HnwdO!#j^5S64!#47&O6!#B[/5@O!x$$5Q5oQ5@!#4AA!#4>+s!#3L266!#k?e!{|F!#jN&Q3t!}__5bO7S6!}GP5d!#kq'!#ksN!|~%S68!}%11Q3m!xD$!s0%4!|F+5k!|@4!#l%1!|4%S69!|7,Q2V!|1$6!|1T1oQ!x%-!#ARD!#@OE!|Q@eQ3gQ!|9+!wFI5d!s[0O8S6:!#5WN!ua,5i!|`+3!|q-5k!$'53!#4Q4!#wa&Q2Vf3!|{'5!w7;!|x$!#M~+iQ25O2S6;Q3ZO3eQ5?f2O6Q5>Q!#jM,24Q!#c=%4!#jM$6<!#c=/4!#gG624O2S6=Q4G!#c=+3!ue%!#c='!#g,&!s11!#cS+!#g346>!sB2!#g+&00!#d03!sA'!w3$I!#g?/!#d,A6<!#f{$6?O6Q5;Q4?!#[<'!v'01~O3S6@!v'21~!v'-6=Q4F!ux=!uF,!u,:S6AQ1sQ1}!u0J!#i,%6B!#ok$4}!wO&CQ4?!#We'!u;1xO3S6D!u;3x!u;1!#ld%xO2S6E!uF/!tn&w!tnJD!tn&FO6Q57Q4Q!vx,!#qI+qO3S6G!t`/!s<$!#j9-FQ!#j-,1}Q!#iVP6GO1eO4S6H!vE+1~O2S6I!vE0!#s--!vE%J!tc2!vE04FQ!v:-!#oe/!{I/!xb$!{,_!w3LJ!w3&KO6O>!#Xt&[Q!#]r54}!s?$!#]?'!s=+g01_bS6Lf8!#g$%2|O2!#jo/!#]g'a@!#]g1!sw,Q1\Q!$Qp/!#k',!#j:,Q2|f8f>!#\i$bd!#\f0tO2S6MQ!#q3+f9!#[a'6N!#cL0!sR$OQ!s=-f9!s<&P!s<+f8Q6N!#qm$f8O2Q6Pf5O6Q6O!#5R-1t!xq't!#5R%Q!xq0t!#us7!t8$R!#5R-!un+!#5W;IQ1^!#5L8!#3%CS!#53OQ!y+$O6Q6M!#50/!ua/!#50$T!ua2!#500R!#50-!uV'!tZ%!#4]KT!tZ'!};&!vW$U!};1!te/!};$V!te3!#4Z/R!};0!te1!|GKV!te&S6W!|G'f8Q4|!$1^>!#['-b!#Q?rT!#ZT+!#Q-at!#Z3F!$;>'!#P&KT!u%$c!#EaX!#EU+!#OU00!#OU,1!$%v$1f3!#YD$1!#YD+f2Q5j!#ck&!#Et:f0Q3y!#Ny$f3f5!#AX<!sz%p,1nQ45!y_'!$[~$o!#mw6!$SD$;!$2f:9!$2f$O3S6X!#t1-!$+?&!#nZ+!s8%f:!$RC80O4!#7C/!$3B&!s|%!$3B/:!$3B,!#hB&g01dFS6Y!#7F'0O2Q4Xf0!#Hj%JQ6Lf8!$D6$6O6O7Q50g01eeS6Z!#|G'WQ1D!#Ni$!u}+51Q2iO3eO7Q4pQ!sR-S!sR$S6[O6Q2sQ3!#^a-6\!sP$!$O]$!s>+3S6]!t&0!#q,16\!#rh%!#p]+6^!tL%Q!$Ob$Q4t!#7b/x!#3@&x!#7b%_!#3@/x!#7b06E!#7W/wQ!$+|1!#3;B_!#<\%`!#4}%n!#Ae%a!#6d0!tc-!#6d$b!tc2!#6d0E!#6d/wQ!#979K!#?:b!#7XJb!u\&c!y;$4`!xb/O!xb&d!xb%4=!xb/e!xb%dst!xb1f!xb9!vO%6e!#~5%!xb-g!xb&!$7Q%4>Q4O!t[%4!t[-!$,`$3S6h!t-047!zn+2t!sU-!$>%$3S6i!t]7rQ!$Z,06j!sl'g01gBS6kQ2IQ!$e[%Q5O!xN&!s/%24!s8'~!s8']Q3FQ2IO1O3!s$%S6l!}`&0S6mf9Q!$^a$2dg01hfS6n!yK-xO3g01i@S6oQ6DQ6oQ6JQ6!#t,$!t&$1xO3Q4I!#4#$Q2v!s_%O2O3!tq%!|[$lO3eS6pQ6kQ!t?%!$`,%g01iZS6qQ6b!t%$@!t%,1~!zp&r!t=1~!t=&S6sO2S6tO2Q6q!s`$tQ6nQ6rQ6s!tU'~O2!uh%!tY'~!tY'u!tY'!}v+6qQ6_!tS$<Q6oQ4@!tE0!~0%v!tH&wO2S6x!tH&<Q6xQ6q!sX$w!tQ$vQ4I!tQ&2]!tQ'!tS+2]!tS%g01j4!tR$O2O7S6y!#;G$jeO4O4i2O2Hi!wj$Oi2P2Hk!s2$Pi2Q3H1!#cF$Qi2R3H1!x8%Ri2S3H1!$<2$Si2T2H!s2%Ti2U4Hret!s4$U!s+$!sf%!s_%4!$fi$!$fcJQ5Vf:O1!$fb'1k!#84'2hQ1n!#8}$f0Q2B!$$~-6z!z-%!$oT$!st$mQ1qf0Q1tO2f9!#e0$!s=/xO2Q4y!s>5~O2Q4k!s>424O2!#:7$2L!#;K%2S6{!tD,2Gi2V2r!uq%V!$ep&O2Q!$hp$!tf%!}B-EQ6zO3Q6{O2i2W2r!vl%WQ4}Q!$gV0!$g#&4}!uj$!#3B,|!tt/6Uf8O3S6}!u//Q4}!#7^%~!$'o$70!sX-I!$1o$71!s:-C!$iK$72!$h&'4}O3S73O2S74O2S75O2S76O2Q!$h60uQ6|Q2xQ!$f-_2zQ!$eJ'TQ2~Q30Q34!#}2/5Vf!%&:$77Q!$d%-BQ2:f;O!#js,!$d:$78!#}@J7!$bv0!$\;&!#8C'79!sA%S7:!t:&O1S7;O1Q!$cuM3=!u8&Q7;!s^'!sa'5V!sa&7:g01m@S7<f;!uM'!$dS';O1O2O<O<!$d8%!$d,'7=Q78g01mdS7>f<O!$qL':f<!u7%?!#bz/3\Q3]f0f<O1!#Dm4i2X4cstr!s4$X!#D{$S7@Q!t3$Q!t-&!sw3jQ!$Y3'<f6O!$U{:!su&!srApQ!$Vy&<!$-6%7A!s|GS7B!t#AwQ3xf0Q!#yN&f6!$SR;!sx+C!$SX'!$SA2!$RZ'4z!#4@17DO!$;~443Q47!|7&!$Pw]!$P]2PQ2~Q4:Q4PQ7@Q4UQ4VQ7BQ7C!$En'!$EW24ZQ!to9[Q4a!to'!$B9ILQ4dQ!$Aw=4g!t:-S7E!sM'=Q!s2,!$@}14j!tm/!#XE%!$@\14m!u9:oQ4q!u97!$>S=HQ4rQ!$>>,!$>324u!u90F!x|'3Q!s2,2!s2,!$=[24x!uE6!$=:14{!t10G!uH/~!#]X-nIS7HQ1XQ4]Q53Q55!#]Y2!uq$g01of!$<BB52Q55fDQ2~Q!$:w'!$:l,Q59Q2}!tb,I!wt,!s2+!$:J/<!sU0!z:'5>Q!s2,?!s2,25!s2'oQ!$9x,Q5D!sm,!$9J7F!sF/!#6t%!$95'G!sC$Q4NQ5HO1S7K!$9$%4NQ39O!sM+I!sj&1000S7LQ7K!s@'K!s@-g021J!$8s>!tS$8!#85'Q1oQ7!$8h$8!s+$7!$8n75Vf<!#94$MQ!$8k-B!#7R%!#:b,5LO3S7N!#:bKM!s?/!#:G$!t9&O!#:GV<O1Q7O!#:G=Q7<f<!u,'!#:B'<!#:B'!$:O$!$:D'7NQ7>f=!#::-=!#=B$!#v361!$0l4!$0P'rQ5R!s/$T!$0I%O3!#{u1!$9]7!$qI,4O2S7Pf3!$0@+O4S7Q!#^+ce!$0-&iO2S7R!$$?&7S!#w{_!$-%$7R!$1;$7!#]9$!$:Q'7U!t''g021k!#yL8fO6!$-SPi2Y4__x4!s4$Y!w^060!zs+f4!#A[-V!#^,%3!$-\0O3S7WQ5mQ4I!$-%KYf!y7$AO1p,1nf=!$,|$4!#|o;!#=F%O!$7o+Q!$7j$!#>N=!$0r3!$7w=p!}H%t!z$C!$7,$!s1$7Pf4!yv/!ysC!y;b!y,&!$75a5zQ!$5_0!$6`i7!$ta/!$5z&!$5|SY!s+$!$'z%!x-6!zY+!zJ%5g!%BX$!$5]+4O2f6!$+D$60f8!$5d-4f5!$5d;!zg>!#el$!s+$!$5p%7AQ2:f@O1!#F=$!zy&f6fBO:!z}A!zl4!$2v%!{D+O6Q!$2i'!#Fh>68Q!$-=&7A!$A7$6fB!|LC!sy@!|50!$?y+!#63D!{>E!#4p+Q6:!y+W!xr37WQ28Q5l!$7J-3Q7V!$7K2!#44I@!#44%!$Dw%4!$,s&7!vmA!$,y,6;Q2}!$,n0!$&r&6BO6Q6CQ!$#0&6HO6Q6IQ!#{30?!%O'05S!$uw$7XO2O2Q7GQ!#j0+6|O2!$Yo%7XO2!#c^-WQ7X!#in1!#{}'!#E/$!sX$!#E#/!#j2+[O6Q6\Q!#iS16^!sK%!#i1,6`O6Q6aQ!#e2,dO6Q6eQ!#dS16g!sb&!#d17!#cw3!t['2tQ!#ce16j!sC,fQ6}Q76Q6WQ2fQ70Q75!#Hj/1!$nq%4y!#J`+!$v6$wO2Q6~Q4Q!#w[,!#k>'qO3S7Y!#k>2q!#iY1S!#k>/!$'RO7Y!$n&%!u,$1Q74!#He2!u,%k!#H5+Z!#Hd,Z!u<'iO2!y^3!sx$2Q73!#I02!sx$25!sx,[!#I/,[!#I/,[!#I/,[!$rA&5O2!{7C!#el&!vo+!#f$34iQ6uQ!#c%%73eO4!s$,Q1nQ6{!#_u/1!#`d$:!#`411!#`d$!$ce'1Bf9!#@%-\!#8U&!sX/~!%Si,Q!sI8!#a1,HQ2Kf;f1!$lX$O2Q!%S%,!|^2Af3!%Hr:Q1Bf;!tg,!#ub2f0f<!#uK/!tF&=f0O3!%@n%VO2f0!ts'uf<!u'0y!uy0<!uy/]!uV44!uy3!sI7!uy3>f4!uy+!sP/5!wH5!#pE-7^!t&1!%Xl,Q!sB3!st$!tF3?f5!tF%!w?@7!w???!t^/_!wB6@!wB7A!wB;qf7!uj27_!u?48!w&21Bf@!xn-!sU5!un3Bf8!un&!sN+4;!sv0A!sv;5?!so/Cf9O3!v]B;!v]?C!v]/`!v]6D!v]7Ef0O3S7a!v`9;!zA3`!v14<!v14Ff<!u@$!sL/=!sL4Gf=O3!ud@?!ud?G!}\@H!ua7I!y@=?!tm4Jf@O3fLfAfJQ1BfI!#MJ,Hf=f9f5f1!#V82M!#T}$b!$h/%IO2S7c!#VB1M!#VB/7cO3S7d!#VBKb!#VB4!tC&eO!#VBUMO1Q7e!#VBAM!u,'!#VB'M!#VB'7cQ7c!s?&7cO2O<fBO4S7fQ7dQ7>fN!#VM-N!zY%g!$j+:!#OE3!$`'-Y!#VEO5\!#V;0!#OC~!#OC+!$5`$wQ3T!$5UK6!%H7D!#W{Ev!$U+'!sS@vQ3g!%Ha0!$^HV!wy06!~B%oQ5jQ5h!~y%61f5!$]r,Q5j!#I\$5j!$]gR!#m|$N!#m|$Q2:fR!#Ia%Nf3f4fH!#IYBQ!zG0!z81!z5=!#]S'rO3!z7$!z5;!$oqbv!yL05_!yL6!$:kE!z4+!u-%!$pG$!sq+!$U?X!xB%79Q!$c@$2Q1of1!#Ta$!x=$O3!x#;f0!wv%!wt&f4!#qzBO:!#8S?B!#8S>J!#8S?K!#8S6B!#8S,1!#<]AC!tJ?K!tJ@L!tJ7C!tJ/!tH@D!tH?L!tH@M!tH7N!#;A4!tF8E!tF?M!tF@N!tF17a!~a&!t02F!t0?N!t0>1fO!uP7Ff1!#?,AH!t@?P!t@7S7h!uM+Q!tC7R!vm4!tC,!sb+3!sb9If4O3!$,Q:!s_$K!u#?S!wK@T!t@7U!t|/f5Q!%ns5J!tA?R!tA>5fS!tA7Tf5O3f1g022O!s6%Jf5f9f0O6!$4R$Z3AG!t`%Zi2[3RU!%s8$[!#r0$!#r-'10121!#r-,!#T>$V!sL+1!sL,127!sL$212Ii2\2A!$>t$\i2]3R!$5N%]!t,Ci2^3R!$5n%^!t47!sS1_3R!$66%_!sSE`2R!sR%`!sRC!s+$WQ!#Sd$!{A?2!w}?:!y@@;!w}7<!{>1!#82,WeO!#vJ$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$!$8y5i2a2IH!s2$!%jz$5f0O!#n|$5i2b2Hd!x$$bi2c2Hs!s2$ci2d2_!sZ%di2e3C3!sy%e!v^'1!x4<f3C!#xJ%f!sS+!w_<g3C2!tY%g!sSEh3C2!s3%h!sSEi3C16!s3$i!sSEj3C!ze&j!sSEk2C!uV%k!z7El2C!uU%l!sREm2C!s2%m!sR=i2n2HC!wj$no").
Qed.

  Theorem imemcpy_run : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = dst -> getr regs 11 = src -> getr regs 12 = Z_to_bv 64 n ->
    exists regs',
      msteps segs (mkst regs (at_ base 0) mem0 rom) (mkst regs' ret (wbytes mem0 dst bs) rom)
      /\ regs_agree CL regs regs'.
  Proof.
    get_code. intros regs ret Hret H1 H10 H11 H12.
    pose proof (u64_range src) as Hs. pose proof (u64_range dst) as Hd.
    rewrite <- (memk_n _ _ _ _ _ _ HOK). change mem0 with (MK 0).
    destruct (Z.eq_dec n 0) as [Hz|Hnz].
    -
      eexists. split.
      + ab_tk C0 D_64968 ltac:(condz).
        aret C32 D_64988 ret.
        rewrite Hz. apply mst_refl.
      + apply regs_agree_refl.
    - eapply (runs_trans segs _ (fun r => mkst r (at_ base 12) (MK 0) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src 0 /\ getr r 13 = at_ dst 0
                         /\ getr r 12 = at_ dst n /\ regs_agree CL regs r)).
      + eexists. split.
        * ab_ft C0 D_64968 ltac:(condz).
          av C4 D_6496c (at_ dst n) ltac:(apply v_add_at; lia).
          an C8 D_64970.
          apply mst_refl.
        * post; rewrite ?at_0; try reflexivity. unfold imemcpy_clob. solve_regs_agree.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & AG).
        destruct (imemcpy_loop (Z.to_nat (n - 1)) r1 ret 0 Hret R1 R11 R13 R12 ltac:(lia) ltac:(lia))
          as (r2 & RUN & AG2).
        exists r2. split; [exact RUN | eapply regs_agree_trans; eassumption].
  Qed.
End IMEMCPY.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.

Definition asan_imemcpy_entry : word := 0x69a2c.

Lemma asan_imemcpy_code :
  code_at Tgt_gzio_fuzzer_both.M.loaded_segments asan_imemcpy_entry 0 imemcpy_words.
Proof. unfold imemcpy_words. code_at_vm. Qed.

Theorem asan_imemcpy : forall mem0 (dst src : word) n bs rom regs (ret : word),
  cpyH Tgt_gzio_fuzzer_both.M.loaded_segments mem0 dst src n bs ->
  ret_ok ret -> getr regs 1 = ret ->
  getr regs 10 = dst -> getr regs 11 = src -> getr regs 12 = Z_to_bv 64 n ->
  exists regs',
    msteps Tgt_gzio_fuzzer_both.M.loaded_segments
           (mkst regs asan_imemcpy_entry mem0 rom) (mkst regs' ret (wbytes mem0 dst bs) rom)
    /\ regs_agree (fun r => In r imemcpy_clob) regs regs'.
Proof.
  intros mem0 dst src n bs rom regs ret HOK.
  rewrite <- (at_0 asan_imemcpy_entry).
  apply (imemcpy_run _ _ mem0 dst src n bs rom asan_imemcpy_code HOK).
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
