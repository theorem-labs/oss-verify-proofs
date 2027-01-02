(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflArmLib6d carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflArmLib6dp () := KReplay.lz_vm "#$c|I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!vAX4D17b3J6P9InflCtx6p4LMEM00K!w6r2iw01!uX25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wG>Z01C!txr6ir_putC!vlh5cv_NO!sri6ic_retC8!ssT5Hoare6ret_ok!sfV8PropExec4getr!v8mR0K!}5D1!|JG1!y9@!}5-!z6-4True01C!tP@4BvWf!ugjic_sp!{N<3add!t7i9IMG6P_TOP!svkNF_FRAME!svi;INF_SCRATCH!ybm!vy>2lt!w==pow!#4E72eq!#4D=6modulo!y0mZP!v%m!srk4ic_S!sqjcv!sqk5ic_I0!vLm!sroNI!uZmP!tfn!srlic_WB!tfm!srpN!}~9or0!utj8ic_flush!sujcv!suo7ic_TOT!ubj7cv!stn8ic_hooks!x]mfa!srn!#=yi6cv_opq!ssi9ic_nofastI!#@M<!wfj6ic_o_Z!ssjoffimg!thoS!ssoI!ssoP!ssoW!~hmd_fZC9!stT2E16SymAux3se!#F'=sub!tzpS!stpI!stpP!stp!xRpZ!vVpZ!vVpZO!stp!vVpS!u`pS!y8pS!u`pI!tjpI!tjpP!stnsp47!sti9ic_Sbelow!svi6lm_ro!#U2dRod6p;rod6p_clea!#Y~jlm_scC;!srY2DP2Zi4IS6P;is6_scalarsK!#9pT3J6S8ISLayout7is_ptrs!#`lt9iset_head!t$s3w_!#F]mh!#[Si7lm_lens!#>JYMemRel5cell!uS\2DP5DPImg5psegsK!#i]:3nat!#`:3!sE2!x~g6ZIface7arr_get!xvs7is!w8%!x-lwork!ttw!s~Z!tt68lm_codes!tus8is!t#\!#729winC!#nF7not!#3tu_wind!#9Bj5lm_in!w'uc_in!#oZX!#5iBc!x#mo!toxr!xbuc_outbuf!xbmz!#9Pjizs6p!tfmf!#?ki8iframe!tik7!yD%c!#;;_4cell!y3s6ir!{-Z!#6t9map_f!u^`6mapped!taqZ!suqS!suqP!suqW!#GdZ3J6P=InflArmLib6dp3FXGCicset_next_in_fact!#<Fs;ic_avail!#9Eu=!u60!u0w!t%$!#8]u<!v4+!t'i!#E@%3arr!u}wtota!x/w<!t&+!w&v6ic_msg!u&wdata_type!t's8ic_adle!x4t:!{3'in!$0eU7CatExec6wbyte!#OIY:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tO$K!#6Tg!$97$1!#7IcRod6p8ROD6P_LO!$1]@;bv_unsigned!tGpHI!#K278eq_ind_rK!$=JB2!#=r_=!y0%_insideC4!#l=%9micromega9SatDivModCZ_mod_nonneg!s,&!#ln;>pow_pos!sNC:pow!sJ&K!$03:1!$@F;:comparison!$0Y=7!sL%e!vi<4list01I!ut5:ZM!s1';!s|%!w#$!$A_-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#\]<!v>%!uvG3!t\I3!t\E3!x;<8B!t<&!sH6!{+-CZ!sT$Checker_sou!xp?bool!$Ke-!sF81!t@A=!t@0!sR6!{`&4find!uxE7!$;x<of_natC!#6/;length!~dB2K!uD@!~d02!xFD5Psatz06!sOK!tLO!z87!#3L+3!sD@!ztG6!sJF7!$,P75False00!#:8_Bfields_write_other!#nBe:is6_layout!stf8is6_vals!srkSIZE!srfA!u\,_within!wQ`Acell!wP0!}^E5!$+I<mul!}{=eq_dec!ym26Specif7sum!#4A$!$-7_9!uE%nil!#7>H1!#Uch:msg6p_addr!#@y73and01!wo`?cell!wn&same!ss`@!ss-!}5%!u}^<!#Wk,p>!#`[&!ycK4!tIl;!tI,k!#G_`!#^S$_!#Gf$".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.


Lemma icset_next_in_facts : forall c m,
  ic_avail_in (icset_next_in c m) = ic_avail_in c
  /\ ic_next_out (icset_next_in c m) = ic_next_out c
  /\ ic_avail_out (icset_next_in c m) = ic_avail_out c
  /\ ic_input (icset_next_in c m) = ic_input c
  /\ ic_outbuf (icset_next_in c m) = ic_outbuf c
  /\ ic_total_in (icset_next_in c m) = ic_total_in c
  /\ ic_total_out (icset_next_in c m) = ic_total_out c
  /\ ic_msg (icset_next_in c m) = ic_msg c
  /\ ic_data_type (icset_next_in c m) = ic_data_type c
  /\ ic_adler (icset_next_in c m) = ic_adler c
  /\ ic_next_in (icset_next_in c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

Section S_next_in.
  Variable v : icv.
  Hypothesis C : ictx v.
  Lemma LMEM_store_next_in : forall s c r M m,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s (icset_next_in c m) r) (wbytes M (zw (cv_ZP v + 0)) (Z_to_le_bytes 8 (cv_I0 v + m))).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflArmLib6dp ()) [] "#0N4p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001Pg002hg004@S10g004cS11g005AS12Q!s%1g005fS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g006KQ10Q11Q15!sY%;O1S1<pB1!tL%6mS1=g007KS1>p,1vg008XS1?f4f3f2O3f1O3g009mS1@g00:HS1Ag00:dS1Bg00;BS1Cf3O1O2Q1AQ!s2%g00<YS1Dp,1vO1O2O2g00=ep,1vp,1C!s5$?2g00@2g00A3!sN%g00B?Q!up$BbS1E!ug$!u_&FO1S1Gg00CGS1H!s=$g00Ceg00DAQ1GQ!s;&O2dO3O2!sD$Dd!t?,S1IQ1@Q!u1$F0S1JQ1Jg00FMg00G]S1K!tb$HmS1L!s0$J?S1M!u5'Q!up$KKS1NQ!s<'g00KgS1O!tG$!tv,P!s6$E!s%1!sB&QO1S1RO1S1SO1S1TO1S1UO2S1V!tA$LDS1WQ!wS$L^S1X!t9+!sy$!xN$YO2S1ZQ1BO3S1[O2S1\O2S1]g00M>!uc,!u`$NQ!wf$NJS1^!u?'S1_!sB'JQ!s='!u8'!s%+QO1!u#%`O1S1aO1S1bO2Q1VO2Q!tp$Q1X!sd1!z@$cO2S1d!tk&eO2S1f!uN$OV!th9PaS1g!th,h!th-g!th7E!s/'!t`$i!ts%!ty'jO2S1k!tr3!sn+!vW$l!tj&mO2S1n!tj$Ql!tj9S8S1o!tj,p!tj-o!xn+TDS1q!y:,V!si&A!u,$!}P$rQ!sG/N!s4+Q1OQ!yA&!xy$sO2S1tO2O2S1uO2S1v!tl$UP!tl9V\S1w!tl,x!tl-!s=&Q!}2,!tg0B!s?0N!s4+Q!tL'yO2S1z!tL$Wh!tL2A!tL%Y4S1{!tL,|!tL-{!v:+Z@S1}!tQ0g00[LS1~!sU$!wh%!sG&!w]%20!s='{!s=-!tI&!ur&Q!sz/A!sg-!vm+!}#%FO1S21O1S22O1S23O2S24O2!vd-!t4+!yF0!tH+YO2S25!tP&!v8$26O2S27!u>%f!v89]5S28!to/!s4'!{/'!~j+29!#5m'^D!ss9_RS2:!wr/!s4'!ud-8O1S2;O2S2<!st&``!st2!sw,aoS2=!sw0!s4&Q!sd%!sU2c;S2>!sU0>!sU5!sR&dGS2?!sR0?!sR0!tk&eTp!#8P-fdS2@g00g@!s=0hMS2A!#3f,b!s<$iZ!uO-2A!~:-j!sF$jg!uo/!xQ%!}2+S2B!sZ$!}r&!s@-!#;N'l4!sf5!|9+S2C!sf$!|l5!sf+mA!tn2!yb+!zq+g00nN!ua0o\S2Dg010]S2EQ2E!#8A,KO2S2FQ1LO2S2G!|l$K!s4&H!v;04g011:!tK/DQ2GQ2H!vA04g012H!sL/B!sO-!v644!uN'13!#7d-2C!s[-!v'4!s[,4d!t^8!v144g0162!sR1!uR-!u847@!sR>!u;5g018N!sX>!u85g019\!sX>!u88:jp!vv3!u/-!v|@<8p!v|3!sa0!w&>=F!tv2!s^/!tv8>T!sX2!tg3!v0:?bp!uV4!sa5!tA5!ty+A0p!u\4!t83!sg@B!#@k/A!|5-!#8G,22!#6Y$IO2S2JO2g01CL!s^2kQ2G!s@$D!xT$Q1?fWfVfUO3fTfR!ud$EiS2KfTO1g01G;!sL'XfWfVO3S2LfUfS!sO$HGS2MfU!w?+g01IV!yE-!#;j+2Ng01J`S2Og01L:S2PQ2L!sW$MNS2Q!sN'!s|$NZ!tA'YfXfWO3S2RfVfT!sC$OhS2Sg01PkS2TfV!#AbBFO1S2UO1S2V!#A`'2WO2S2XQ1Pg01R2S2YQ2Yg01RQS2Z!sH%[!#D@32Q2U!sB%\O1S2]!sr'^g01S0S2_Q1=g01TBS2`Q2PQ2R!sH$2O7g01U!uH+ZfYfXO3S2afWfUO4Q2SQ2TfW!u>C!s+$29O1S2b!tG%c!#D&,2dO2S2eQ1PQ!u181EQ14!sT,f!s/'gQ!u-'VhS2h!u-$a!u--X@!u-'[fZfYO3S2ifXfV!u-+X!u-E!w?,!tD'jO2S2kQ1rQ!w@$Q2[O1S2lO1S2m!sj-E!s/0!#@Z$n!sr3o!u8+YOS2p!u8$i!u8-Zh!u8'\f[fZO3fYfW!y_$\5S2qQ20O1S2r!uE&Z!}9-!#Mc$!tn$Z!}I-!t>+\NS2sQ2PQ1?f]f\f[O3S2t!tI'!}n+]!tO%2tfZfX!vV+Z!#3E,!t73q!t72_4S2ug01`MS2vQ!t1,g01aa!uT'^f]f\O3S2wf[fY!t6+[!#3l,!t63Cg01bnS2xQ2wO1!t?-dBS2yQ2v!s>&!t:&e!#35'_f^f]O3S2zf\fZ!vk$fhS2!vX$f\!s_$zO1O3g01h4!s['`f_f^O3f]f[!sX$i@S2|!sX$]O2g01jO!sP'af`f_O3S2}f^f\!sS$k]S2~Q2Tf^Q1JQ2FQ1HQ2]O1S30O2S31!y_'!s%%mO1S32!y8&33g01l_S34Q2xQ2}!s=$5g01n6!t?'bfaf`O3f_f]!t<$oES35f_!#=I$O3g020I!sR'cfbfaO3f`f^O4Q35f`!#?p/3g021X!sS'dfcfbO3faf_!sS%a!#=e/3g022g!sS'efdfcO3fbf`!sS%!#=463g024!u/+ffefdO3fcfaO4Q2rQ35fd!#9<53!zL'25Efffc!#F8%!#Sp$26gS36g028CS37!sE%S38O1Q36ffO1O3!sS/9aS39Q!sE%9!sE5;=S3:!sE&:!sE/g02<ZS3;Q2u!sE%2u!sd03;Q2y!s@&y!s~5=hS3<!s~&<!sE5?DS3=!sE&=!sE5@aS3>!sE&>!sE5B8S3?!sE&?!sE5CUS3@!sE&@!sE'!sB&DnS3A!sB$fc!#M>&!s$1!sp+Q36Q37fgfdO2S3B!v~%g!t;0Q39Q!s@%9!s@4:!s@&:!s@0!vo&B!vo%g!vo5!s@$y!st4<!st&<!s@4=!s@&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!s=%A!s=$fd!vQ7Q!#_j$Q1?fiQ37fhfeO2fg!{a$FIS3Cffg02GK!#Z^0BO2S3DO1S3Eg02HOS3FQ33!#WT-fe!t-$3O3f0!wX0iffO2!wU%i!wU57fjfgO2S3G!w^%j!w^5!s@$:!s@0!w^&G!w^%j!w^5!s@$y!st4<!st&<!s@4=!s@&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!w^+GO1fg!w^9!v51kfhO2S3H!v5%k!v55!s@$:!s@0!v5&H!v5%k!v55!s@$y!st4<!st&<!s@4=!s@&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!v5+HO1fh!v55!zk-mQ37flfiO2fkO3Q3CfjQ3EQ!zF5i!zF5!vo$mfj!zF%9fm!vl57fnfkO2S3I!vu%n!vu5I!vu%n!vu5!s@$y!s@0!vu&!st$<!s@4=!s@&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!vu+IO1fk!vu7!uq1oflO2S3J!uq%o!uq5J!uq%o!uq5!s@$y!s@0!uq&!st$<!s@4=!s@&=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!uq+JO1fl!uq3!yf-qQ37fpfmO2fo!yf%n!yf9m!yf5!vS$qfn!yf%:fq!vP57frfoO2S3K!vY%r!vY5!s@$y!s@0!vY&K!vY%r!vY5!s@$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!vY+KO1fo!vY5!uU1sfpO2S3L!uU%s!uU5!s@$y!s@0!uU&L!uU%s!uU5!s@$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!uU+LO1fp!uU1!y--!uS$tfqO2fs!y-%r!y-9q!y-1!v7+ufr!y-$2ufu!v457fvfsO2S3M!v=%v!v=5M!v=%v!v=5!s@$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!v=+MO1fs!v=3!u91wftO2S3N!u9%w!u95N!u9%w!u95!s@$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!u9+NO1ft!u9/!xN-!u7$xfuO2fw!xN%v!xN9u!xN5!sb$yfv!xN%yfy!up57fzfwO2S3O!uy%z!uy5!s@$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!uy+OO1fw!uy1!tu1{fxO2S3P!tu%{!tu5!s@$=!s@4>!s@&>!s@4?!s@&?!s@4@!s@&@!s@'!tu+PO1fx!tu,!wn-}Q37f|fyO2f{!wn%z!wn9y!wn1!uW+}fz!#7F$<f}!uT57f~f{O2S3Q!u]%~!u]5!s@$>!s@4?!s@&?!s@4@!s@&@!s@'!u]+QO1f{!u]/!tY0p+01@f|O2S3R!t\$!s7$!t_5!sC$>!sC7?!sC&?!sC7@!sC&@!sC-!th+RO1f|!th'!wE,p+01B!ti&Af}O2!sb%!wN$~!wN9}!wN5!uS'Bf~!wQ%!uP$B!uP5!sL$C!t2%2S3S!u_+C!u_5S!u_+C!u_5S!u_+C!u_2SO1!u:&!wJ4!tO'D!ud$O2S3T!tO+D!tO5T!tO+D!tO5T!tO+D!tO2T!tO%A!tO%!w11F!tP&E!v>%!w4$D!w4$!uA$!w78!sQ&!w:3!uC'F!u{%2!u@+F!u@5!sO$G!t;%2S3U!uO+G!uO5U!uO+G!uO2U!tZ%D!uO'!t04H!uQ$O2S3V!t0+H!t05V!t0+H!t02V!t0%EO3!vW3J!t1&I!uX%!vW$H!vW+G!vW<F!vW5!t|'J!uZ%2!ty+J!ty5!sO$K!t;%2S3W!u0+K!u02W!t=%HO3!v80!si'L!u2$O2S3X!si+L!si2X!si%IO3!uq1N!sj&M!tr%!uq$L!uq+K!uq<J!uq5!t]'N!u9%2!tZ+N!tZ2!sL$O!t8%2!su%LO3g02IL!th-Q!sO&P!tm$O2S3Y!s^$O3S3Z!tn&N!tn<MO2O2S3[O3S3\Q1:!vU$Ag02JYg02KhS3]Q19f0O2S3^O2Q1NQ3^g02LRO2O2g02MaS3_Q1<!tQ$f1O1Q1<!u:$<f0g02N?S3`Q1;O1O3i201opB0120fjf1f0O2!tn&P!tn<O!tn%af1O4g02Na!sU&DQ3af1g02OlS3b!$2813c!$/C&!s=&O2!s7'!sE$d!s4'l!#~/&!s+%S3eg02P]S3fQ1PQ1UO2S3g!#~|&PO2S3h!sa'UO!$#='V!sl'S3i!s/'j!sN'!s\$kQ2@g02QES3l!t$%f1O3pB0000i212Ha!v5$1S3mQ!sS$!sd'VO2S3n!tr+!sI$oQ!tm%2!{1$pQ!tb+2I!tb+2J!tb,q!s/'r!t&&!tR%2I!tR,!tL's!tL02JO2S3t!tL1uQ3b!#]A,cO2S3v!t}'^!w53c!s1,d!w23w!u>';O2S3x!u>-;!u>,<!u>,y!s/'z!u>1;!u>5{!u>1<O2S3|!u>1}!tL&1sO2S3~!tL,1s!xH,t!tL+4!u,'41!tL01s!tL442!x21tO2S43!tL044!vd$M!zs/45!sW'!$?N+!zh,Z!v\246!}t$!tW$kf3f0f1O2i221!y`%2S47Q3kQ!tF$!s5$8f4g02QiS49g02RCg02Ri!z`'O2Q3heS4:O1S4;Q40!|t%!t'%8!t'%!s~'<Q3kQ!vl$!s5$=f9Q!s^%>Q3yp+01S!s^&>!s^1?!s^$t!s^'@f?!s^&AQ3qp+01V!s^&C!s^1B!s^$n!s^'CfD!s^&DQ3ip-0!#i2$SJS4Eg02SjS4FO1g02TVS4GQ!s3&U6S4HQ1=f1O2S4Ig02UTS4JQ1=!sE$V2S4Kg02VVS4L!s;'WAS4Mg02W`S4NQ4Ng02X@S4Og02X`S4PQ!sQ&Q4MQ!sG$Q!sB$YDS4Q!sB;hS4R!u#%ZSS4SQ1=!#fl$4Tg02[6S4Ug02[]S4V!sA$3O2S4WO4g02\@S4XO7S4Yg02\`S4Z!t27f3O6S4[O7S4\Q3`Q4NO1Q!t]9Q!tX$Q!tH$]DS4]g02]kS4^!s<$WQ4TO3S4_O4Q4XO7O8g02^N!so,OO2S4`g02_0f0f2Q!ym$_bS4ag02`BS4bO2Q1WQ!s6%bf0f2O2Q4bO3dg02aN!uq%f1O3O4S4ci234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y;$6i274__p!s4%7S4d!y,%Q1!$=s%f0O2!xh%e!|^'Jf!#k-%4f!|h-126!s+$7S4gf0Q1f!#5%'p+01bO3i287__arith!tW$8i297__sat57!s7$9i2:!s7&6!s7$:i2;2z!sT%;i2<!sC&5!s7$<i2=!s7&4!s7$=!sN'>!s=&2!s7$>i2?!s7&1!s7$?!sN'@!s=&0!s7$@i2A!s7%49!s7$A!sN'B!s=&8!s7$B!sC-@!sw->i2C!sw&3!s7$C!td-<!s+$:!s+$9i2D!sO&!sx%DQ3cQ3eQ3gQ3jQ3mQ3oQ3pQ3rQ3sQ3uQ3vQ3wQ3xQ3zQ3{Q3}Q3~Q41Q42Q44Q45Q!#5#,47Q48Q!#4604<Q4=Q!#3j04?Q4@Q!#3F04BQ4CQ!~z'!xv&4E!~f$Q!~n&Q4IQ!~Z&Q4K!|&9!~<8Q4[!s@<!|r@!|b+!~P%bO2S4hO3S4iQ!~P$amS4j!sJ$!sG%PO2S4kQ11Q1TO1O3S4l!}>&Q!~V:4O6S4mO7O7S4n!~XJ!td%_!tC'cO2S4oO3S4pQ4]Q!t_&kQ19O3S4q!~g+Q4`Q4c!xd$!y;%!zy%5!}B%!}:%i2E4__p!#7k$ES4r!wS,1@f1!}P'Jf0!v+&sQ1VO2f2O2O2S4t!}]$JQ4f!te&u!#>H,!}^/!s+$ES4vf0Q1eQ1_!}g2!ti%!za%9!z~-;!{8-=!s8->!s+$?!s8-!|,%A!s8-!|K<!s+$!|@<!s+$D!uO&3Dg02bPS4wg02c0S4xQ1;Q3aO2O1O2S4y!uf$!|]2vQ3w!vc'=g02cPS4zQ4Fg02d0S4{g02d\S4|!sD%eES4}Q1=Q3!vq$~Q!s?$Q!s:%2lO2S50!s4'ZO2S51O3O3g02enS52O2Q!t&$Q4{!s_1mO2!s7&!se,!$0S$O2S53O3O3Q!se%!}'%!s7$!#<w+fZS54!su$HQ1=f2O2S55f1g02g8S56!zj$O4S57!}X[!{X@!{O%!$8`4!s%28!$6W0!s$'S58O2S59!|+$!#=7$!$[/%2S5:!}W+!tP?5:Q4U!tV7!$:w'E!$8:,!s%$!$:z-!t`5;O2!}O'7!~U,K!#?f9gVS5<!vVViQ4]Q59!uYH!w'K!un429!u_=!ug,=O2S5>!wI$W!upK!yC<YQ4m!sd,g02h:S5?!z-m_!vV$!y1Pp!uK+O6O8O8!#6nBi2F4__x!#6h$F!#6|$!#3''!#T|$Q58f!$T6$f1Q!yH$2Q1~!#48$f!$SW$S5@Q58!#Nk$5=f1!#\J'NQ1Bf2O2f4O!$U8'Jf3!#Ar$5A!s=%Nf4Q1JQ5A!#7T$5B!#Ur%h^S5C!#K}-!s+2!#7m&F!#7s$!#BP$!#Vo$5O2!#7q'f4p!#`<&NO!#B4$8i2G6__sat!#A/$Gi2H!s6%!#AV$Hi2I!s6%!#Aw$IQ2q!u5&3D!t1&!}m$D!#OS$5DQ4!#iQ$1eO7O6i2J2Hx!vl$Ji2K1!s1%KQ2KQ3\O1S5EeQ5Eeg02i;Q2T!ti$!$Io,2jKg02kYQ2Op+01QQ!$IK+S5FQ2!sR,O3g02leS5G!tg$[fgg02n1!#B+hK!#B+5N!#B+5Q!#B+5T!#B+4Q!#B%X!#KOK!~30S5H!#?QHS5I!tj'!#IT%!xH%J!#IL55Kf0Q1n!wD+p+01_O3S5L!yl%!#=@,!#>f~!#>fF!xo~!xo\!#Gu~!#Gu]jO2O3S5MQ4UQ!#GO,!#G4$5N!z=I5M!z=$!#FeP!#F]$!#FZ=jO2S5O!#FZ-5P!#6w+!sD$Q!#FY?f0Q1mQ1h!zq24S5R!t]$!#FY~!#FYX!#ea'5GO2S5S!#FH&!{6~!{6XQ4dQ!#U<6`O!x]%!vx~!vxSS5T!v^~!v^\rQ!#N69`!#N6~!#N6aQ4wQ!#N+%[O2O1S5UO2S5V!ze%S5W!w07!v|$!#B0$!#5S2!#KpD!#H@W^!#DA&hO3S5X!#;a/!#4wF!#EK'O7S5Y!#5Y'!tZW!#5p%!t`+TO3S5Z!#J&H!s[%ZQ4oO3S5[!#I,1!#6cGF!w?&!#F0$5@f0!#E}%O!#E}$S5\!sB'QQ1Jf2!#Er%]!#n9%JQ5]!#En%^!sX%!#EV4f0!#o9,!#4n%fy!~g0G!s+$H!s+$Ii2L!#E4$!sH%L!#Gu&kQ3D!tl&V!#t',S5_O2e!tt'S!sK%!s:$O?Q2MQ3\!#64+2NQ5FO4e!s>62OQ2PQ3ZO1S5`!#E%,O4eg02oFS5a!#Eb'2X!$d-%2^!$]a$Q2`!~8$!#mn$DQ3[ff!#3[~!#3[Z!|m3!#Ui$!|r,!z,@k!yw$k!zZ+!ys9!wq$PQ1PO2f0!xQ-!#4W~!#4WO4wQ2[O1!tp$eS5b!#J+~!#J+~!#J+d!#Cp02W!#Cp$c!#C'P!#J<0!#BZ$2WO2S5d!#BW6Q!#J+~!#J+~!#J+~!#J+n!#HaJ!#94%cg030US5e!~A'!xz%^!$/~$S5f!#I/e!#Hd&Q5dg0318S5gQ1P!t3$S5hO2S5i!#Hu?Q!#H]~!#H]Y5TQ!#@\8!yP5!$&f$3O2S5j!$&f,3!$&f+4!$#f15k!$&c03!$%=35l!$&c0!sh/!sF$mQ3b!%5y15nQ1|!$%++25!tD3o!{LAQ!#C&[!#AYa!zB$!#AKI!#A=$!#4s+!#A=P!#@|+iQ!#@r&5^Q5d!#@hLp!$>>$S5!#|J$8!z&ei2M!#x\%!s7%Mi2N!s7%6!#<O$Ni2O!s7&!#`/$O!#b`'Q2XQ5hO2!#Aq-2XO2O2eO@!$w`$Q3\!#@_7Q5`!$w8$eQ!#A1-!$~9&!$}h&Q2h!#A12eQ!#<D~!#<D~!#<Dud!#<D$q!#<DedO2S5r!#<D~!#<D~!#<D~!#<D~!#<DVqQ!#<?2g!#<?&s!#<?orQ!#<:%gO2S5tO2S5u!#<:~!#<:~!#<:E5jQ5kQ5lQ5mQ5nQ!#:P~!#:P_s!#:PTq!#:Pbu!#:P/r!#:P8Q!#:5l!s+$M!s+$N!s+$!#9l-eQ5t!#9l1e!#9l4!#9B5!#9l9!%7&$mQ!%6D&Q2p!#9l2d!#Sw~!#Sw~!#Sw;!#kG$rO2S5v!y:$v!#T&Fr!sY$!#T&~!#T&`mO1S5w!ts$e!#>d~!#>d~!#>ds!#pt%x!#>dejO2S5y!#>d~!#>d~!#>d~!#>d~!#>dVx!#>d%5v!xu'o!#>d&z!#>doyQ5gQ1r!t-$S5{O2S5|!#>d~!#>d~!#>d~!#>d~!#>d5z!#>dTx!#>db|!#>d/y!#>d~!#>dDkQ5{!#>d1k!#>d4!#>:5!#>d,2r!#>g+O!%M'JQ2sp+01R!#>}'!$cd6NO2S5}O2S5~fdf0O!$2ViL!#4[5O!#4[5R!#4[5U!#?Gv!%w2&S60Q4]Q60!#?LF!v}&!sc+!#?V6S!#W5%!#?Y~!#?YG!$G%%!t}-S6!#?cI!#3RQ!$1;r5HQ4[!$Ay,!$6vJ!$/Y'!#>Y$!$YZ&Q!$6w6f0Q27!|H+p+01T!#wC/!~^s!w=y!uh'!#7oV!$5>:m!$5X`5:O3S63!$5P1!$Uy85O6!$GR0!t0IeQ1=Q60!t9$O3S64!#>v/S65!#8uH!#?#-S6!vm11@f2!$65,f!|L$7!$64$!${,%!$61%5g!|o'!$6M%68!#?L8F!#?R-S69f0Q26Q1|!%xr,!zL0!$_v$!zL~!zLB!#7z~!#7z5!$5Q8a!$5Q~!$5QY6:!v^~!v^\!$5Q;a!$5Q~!$5Qk5~!$\W%6;!$5N%6<!#Fv}!#6064Q1=Q55f1!$[P%3O2S6=O4!$6L|!$ZQ%E!#=6'>Q4hO3Q!$K</6?!sqA6!sV$6>!#GK'!#Hn_!#6K%!tm$6>!$6Y$6@!#H|G!s[&@Q4o!u:2O7S6A!#7;Hi2P4__x3!s4$PS6B!ww,!$Uw'2Q1bO2!$6t&67!#6w$!sF&68Q5A!#H%%B!$6\:!s+$PS6C!#t{/!#7-6B!|L0!#J4{!#I9'!#9E+!&&u,!#JM,6;!%w],O2eO@i2Q3Hwn!vO$QQ!%p:&!%-E%OQ3EQ5~O3S6D!#JFM!%pF$!#4'$!%1B$Qp!#J;%6Ep+01PO3O1O!%pY,eQ3_!%L2$!sE%1!s3$!tX$6D!%p\Jf0O2S6FO!#='$2g031US6G!%}Y,BO2g0325S6H!%3]%!sB/3S6IQ2qQ6IO1S6JO2Q6HQ6IQ6J!v30!%1R$aO3S6K!tiK!uO&R!uj%f0Q6IQ3!s?$1!za$!t-/R!%2Z;QO2O2O3S6L!tF<f0!t?0T!t?%i2R1z!v4$Rg032US6M!t>,Q!t><P!#?x$NO3S6O!ua=!t?/S!#48$PO6!ux+f0O6i2S2E!$&g$Sf0O1Q6J!#Q9+Q!vdF6PQ3DQ6Nf!#d-iN!#<+5Q!#<+5T!#<+5WQ2@Q!#Nf~!#NfG62eS6Q!v+~!v+O!#?2-5IQ!$],$v!yc0!#Bj~!#BjY!v[~!v[[66Q69f0Q1uQ1p!#4L,!vg0!#IR-!vg~!vg~!vg~!vg&!#J09c!#J0~!#J0ZR!v^~!v^\!#J0;c!#J0~!#J0k6N!#J0&!$`?%S6T!#J0w6BQ!#D71!}k7F!#D7~!#D7,!#<7&!#D7-!&IB'!#D7-S!sR+!#D7%!#=3+i2T1si2U1ei2V1nn200112T00021112U1112Vi2W2s!#cG$WQ2uQ3YO1fIO6!#hS+!#AQLQ2v!$U\$6U!#hq&!#D=%!zn$!#D=3!&4c<!sU'!#D4+Q6G!s>&O!#D0%Q!#D'+!s>/3S6VQ2qQ6VO1!sK5P!sK+W!sK$WO1!t_'K!t_CQ!ua,!#T@$!#D4'!t0/Q!t0+X!#DI56L!t4<!#Cy+!~<%!#G~&012RQ!#Co$6O!tr=!sb/!#CD%YO6!tc&R!#CE$!#C?,2qQ6XO1!#CD/!uuARO1Q6Y!#CE%dQ!#@B~!#@Bdz!uD+p!$jY~!$jY\!v[~!v[Z!#d$$!s%/Q!#S{+!#X}'!%6:1!%6|&53Q!%6f$!%5z1!#YN2!s+-!#YU$6O2S6Zf4!#qu&O4f2!sA&5O2S6[O4f1Q!#YwF!#h~:!#hC88O6!#iX`6>O!#iUH9O6S6\!%2+^!$/zBU!#\1&5!%63'!t[;:O6O7S6]!tY~!tY$29!tYD;O6S6^!v4z^!s+,5>!#x<,iO1S6_O2S6`O3!%7y82bO1S6aO1S6!s0$cO1O1S6dO2S6eO3S6!$Zv$!w8%4O2S6g!u`B<O6S6h!u`]!s|9=O6!$%nA:!#aI:65!%7$$!%7+D!#p2,Pi2X4__x4!s4$Xi2Y4__x!sN%Yi2Z4__x!sV%Z!s+$!#pb%i2[4__p!#`Y$[i2\4__p!sj%\i2]4__p!sj%]i2^4__p!sj%^!#4=G1@f6!#qW-2O!&kJ$f7O!%87/6O2S6if9!s:%6if;O!%8D+Q1JQ5=Q6_O2Q!xU%jf6O2f=!sJ$f?Q1Af5f6!#rN,5!#rN-!s?%!#rK/!s+;!#bX1!s+$X!s+$Y!s+$Z!#r{-!s+$[!s+$\!s+$]!s+$^f0!#zw$!#=,%jO1O2Q1\Q1fQ1nQ1yQ1x!%g],!#FL'!%_z'!&\v'!se'!#;q0p+01bp+01cp+01dp+01fO!#;'$!#<,~!#<,R6RQ!#J#x!z0C=!%J^833!%J^'!%J[%[O2Q!%JV7!#;Z=6Zf4!#;D%7O2O4f2!#;^,!sW'6[f3!s=,!#nXE?!#6?T5:g033\Q4T!#3D&6!#4lB!#m~9!#nwB!#<?+gO!#o&;!#:Dq!#7e&2b!#:D+6\!t>E!#;~~!um+Q!#;[z!#:W/F!up-h!w0~!%JDN]Q!#<9'!#:K-A!#:K+!#:OP!#:G$!#:?$!#:7$i2_4__x!#:9$_!#:E-!#:=$!#:5$!~aE1WQ1=!%e@$3Q!%J%&!#tI+3!#tI$1!$+O+f4!$+a+!$3_&8O2!#:0&!#:D$8O2!#:7&6i!#9u%Q1AQ6jf9O2f?!sc/7!t&$f7f9O!%Le/7!#:9-8!sB%Jf9!%,R$6k!t`'Q6kQ1c!#;o&!#:WC!#:cT_!#:i:f0!#:K+!$6:,!#:Q,!#:H4^!#:Q/a!#:Q,f?p!%MY&Vp+01Yp+01Zp+01[p+01]O!#9\$!#ZM~1!',d,!#ZM-!#S;&!#ZN3!sS&!#ZN3!#Z?8!t:$WQ2y!#Z9$E!#Z9/!#T`<Q2x!#Z&%l!#Us,Q!#Z8/1=Q36p!#Xd&=Q1@Q2~!#Z;%3D!#sO1Q3AQ6E!sd$5S6m!sS01!&ZC-cO2S6nQ2mf0O5!sM=YO2S6oQ33Q3<!t#%5S6p!sV=HQ!#Hb$qO2S6r!tk'!uw'39!tk+!si?17O1S6sO2S6tQ2mQ3:!tI&!s[?2\O1S6uO2S6v!t~$=!s[F!#JZ$wO2S6xQ33g034CS6yQ3>!sc%!seB1`O1S6zO2S6{!ub$!%6r&5S6|!s_<2;O2S6}Q33!'-r'O5S6~!uT@fO1S70O2S71!s_$!'/2&5S72!s_<3!sW$3!sW$?!sW,4!v1@cO1S75O2S76!vf$@!xf'77!v#=!#NR$!&rq%S78O2S79!x&$?!se&O!&@^%O2S7:O2S7;O2S7<O2S7=!s@'!|t$R!{['9!{[1!{42!z{$!|$&Q!tn%>!sM$!z\1!zC4f0!z=$!tC;:!tC7!t$I!u$&Q!}4&7?!sU1t!|{'7!'3K'!tK3<!tK=!sn,oQ33!}k'!t27!u:&!v2&@!t=>=!t=K!th&!sy&A!tH,7@!sS1v!tj'7;!tC,!tE3>!tE=!t&C!u&&!tW&B!sG1xQ33Q6yf0!}m$7:!tP/!tR3?!tRO!t7:!u@&!'E6$5S7C!sp$!~V$!~'%!}P%!|}%!|K/!|$$f0!{z/!tz?@!tzU!tZA!tW,6!wv'!tj1!v>&!w,&D!tuGp+01M!#:=C!}3&!u6p!v?&!t{$Q!t{;S7E!t~+!sh'p+01N!#<17!w7&!#:F/!sT%!#3|-P!#8m/!sF&!|=-!sF8!#3;9!t<:!~--!st8!{z-!sF8!zh1P!#:p1!sK&!#:Y1!sE3!#:G1!sE2!#:,2!sE3!#9s1!sE3!x/-!u7%!sC/!zI-!sC$!xI9Q!z055}O5Q7EO2f`!sw,P!xY<R!wC6Q!xY0S!u24Q!xY0!sF8!xY:S!t<9!xY-!st8!xY-!sF8!xY1S!xY6Q!xYAQ!xYAQ!xYAQ!xYAQ!xY0S!xY1Q!xY0S!xYFp+01R!wh0T!tA4R!wh0!sF8!wh:T!wh6R!wh0!st8!wh-!sF8!wh1T!wh6R!whAR!whAR!whAR!whAR!wh0T!wh1R!wh0T!wh;!sw+!$@;%S!$@;;RO2S7FO2O3S7!%t&$3Q7F!ta-Q7G!xN0U!u#0!sD$!xL-!sD6!xJ:U!#KE27G!xH0!sp6!xF-!sD6!xD1U!#JS27G!xB=!sC$!x@;Q7G!x>=!sC$!x<;!sC$!x:-U!x:,!sA$!x8-U!x8;O2O2f0!xo,T!wS0V!yT4U!wU0W!sF7!wW:W!|{6U!wY0!st8!w[-!sF8!w]1W!|{6U!|{AU!|{AU!|{AU!|{AU!wg0W!wg,!sC&!wi-WO!|{Cp+01V!wF0X!t?4V!wF<X!wF6V!wF0!st8!wF-!sF8!wF1X!wF6V!wFAV!wFAV!wFAV!wFAV!wF0X!wF1V!wF0X!wF9!su+!#5A%W!#5A;VO2S7H!#5A$I!#5A&H!t_-Q7I!|l0Y!t}0!sD$!xJ-!sD6!xH:Y!#5A3I!xF0!sp6!xD-!sD6!xB1Y!#5A3I!#5A>I!#5A>I!#5A>I!#5A>I!x80Y!x8,!sA$!x6-YO!#5AIX!w50Z!yR4Y!w7<[!|Y6Y!w90[!st7!w;-!sF8!w=1[!|Y6Y!|YAY!|YAY!|YAY!|YAY!wG0[!wG,!sC&!wI-[O!|YAp+01Z!v|<\!v|6Z!v|0\!tk4Z!v|0!sF8!v|1\!v|6Z!v|AZ!v|AZ!v|AZ!v|AZ!v|0\!v|1Z!v|0\!v|7!ss+!#4U%[!#4U;ZO2S7J!#4U$K!#4U&J!t]-Q7K!#4U/]!t{0!sD$!|F-!sD6!xF:]!#4U3K!xD0!sp6!xB-!sD6!x@1]!#4U3K!#4U>K!#4U>K!#4U>K!#4U>K!x60]!x6,!sA$!x4-]O!#4UI\!vo<^!|76]!vq0_!y~4]!vs0!sF8!vu1_!|76]!|7A]!|7A]!|7A]!|7A]!w#0_!w#,!sC&!w%-_O!|7?!v`$!vL0`!t;4^!vL0!sF8!vL1`!vL6^!vLA^!vLA^!vLA^!vLA^!vL0`!vL1^!vL0`!vL5!sq+!#3[%_!#3[;^O2S7L!#3[$M!#3[&L!|$0M!#3[/a!ty0!sD$!#3[,!sD6!{j:a!#3[3M!xB0!sp6!x@-!sD6!x>1a!#3[3M!#3[>M!#3[>M!#3[>M!#3[>M!x40a!x4,!sA$!x2-aO!#3[I`!vC0b!yN4a!vE0c!sF7!vG1c!{_6a!{_Aa!{_Aa!{_Aa!{_Aa!vQ0c!vQ,!sC&!vS-cO!{_=!v<$!v&0d!t94b!v&3d!v&6b!v&Ab!v&Ab!v&Ab!v&Ab!v&0d!v&1b!v&0d!v&3!zD,!~a%c!~a<bO2S7N!~a%O!~a'N!{-0O!~a0e!tw0!sD$!~a-!sD6!~a:e!~a4O!{D0!sp6!x>-!sD6!x<1e!~a4O!~a?O!~a?O!~a?O!~a?O!x20e!x2,!sA$!x0-eO!~aJd!u}0f!yL4e!v#3g!{=6e!{=Ae!{=Ae!{=Ae!{=Ae!v10g!v1,!sC&!v3-gO!{=;!ur$!u`3h!u`6f!u`Af!u`Af!u`Af!u`Af!u`0h!u`1f!u`0h!u`1!yX,!}u%g!}u<fO2S7P!}u%Q!}u'P!zB0!#p90i!tu0!sD$!}u-!sD6!}u:i!}u4!#p30!sp6!zv-!sD6!x:1i!}u4!#p,=!sC$!}u=!#p%=!sC$!}u=!#o}0i!x0,!sA$!x--iO!}uJh!u_3j!zs6i!zsAi!zsAi!zsAi!zsAi!ui0kO!zs0i!uk0kO!zs9!uM$!u9Aj!u9Aj!u9Aj!u9Aj!u90l!u91j!u90l!u9/!xg,!}+%k!}+<jO2S7R!}+%S!}+'R!yQ0S!}+0m!yo2S!}+0!sD6!}+:m!}+4S!}+0!sp6!}+-!sD6!zK1m!}+4S!}+?S!}+?S!}+?S!}+?S!x-0m!x-,!sA$!x+-mO!}+Jl!zLAm!zLAm!zLAm!zLAm!uD0oO!zL0m!uF0oO!zL7p+01n!tpAn!tpAn!tpAn!tp/20!tp1n!tp/!sC%!|<9o!|<<nO2S7T!|<%U!|<'T!xa0U!|</2!zC3!#tl/!sD7!|<9!sP$2!sR3!|<,!sp7!|<,!sD7!|<0!sG$!sI4!|<=!#t`=Q7!#t^=!sC$!|<=!#tZ/!u'&!sA,!x&-1O!|<I20!z'@21!z'@21!z'@21!t}03!z'021!u#03!z'6p+022!tOA2!tOA2!tO04!tO12!tO04!tO'!w5,!{R$23!{R;22O2S7V!{R%W!{R'V!ww0W!{R05!x=2W!{R0!sD6!{R:5!{R4W!{R0!sp6!{R-!sD6!{R15!{R4W!{R?W!{R?W!{R?W!{R?W!x&05!x&,!sA$!x$-5O!{RJ4!ybA5!ybA5!t^07!yb15!t`07!yb4p+026!t-A6!t-08!t-16!t-0!sC$!zh57!zh<6O2S7X!zh%Y!zh'X!w50Y!zh09!wS2Y!zh0!sD6!zh:9!zh4!#w'/!sp7!zh-!sD6!zh19!zh4!#v}=!sC$!zh=!#vy=!sC$!zh=!#vu/!u'&!sA,!w~-9O!zhJ8!yAA9!t?0;!yA19!tA0;!yA2p+02:!se0<!se1:!se0<!ua1!y~%;!y~<:O2S7Z!y~%[!y~'Z!vK0[!y~0=!vi2[!y~0!sD6!y~:=!y~4[!y~0!sp6!y~-!sD6!y~1=!y~4[!y~?[!y~?[!y~?[!y~?[!w~0=!y~/[!w|0=!y~K<!sx0>!xx1=!sz0?O1O5g035TS7\!x}0>!x}<=O2S7]O2S7^O3S7_!y$']!uM0_!y$0@O1O5S7`!sG1!y'-!sG&a!sG1!y-:@O1O2S7bO5S7c!sX1!y4-!sy&d!sG1!y7-!sG&e!sG1!y:1@O1O1S7fO5S7g!sO1!y@2S7h!sF1!yC2S7i!sF0!yF3S7j!sF1!yI2S7k!sF1!xR-!u@&l!sD-!xS-!sD&mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2g035o!yQ&>!xX+!%;|g2;!%;|42>!%;|42A!%;|42D!%QWH2PO3S7x!$n{,!%QZ~!%QZL7y!va~!va\!%QZ:2PO4S7z!u2$!vd~!vdU{!%Q`/33O1S7|!%2d%eO7Q7\Q7`Q7wg037<S7}!{/+!#4J1Q3DQ7^fY!w[~!w[Z!&IC~!&IC7oO3S7~!$~}&!&I;\1cO2S80!&I;7!}G~!}GZ!xg~!xg]!xj]!'`0O7~Q5vO3S81Q!&I$d!'_A'80Q1r!%=#2!&Hr2!#3Z~!#3ZX!%']&nQ5wO2S8!#3R%Q7yQ!#3t1!%^V$7^!%^V%83!%^V%84!#8%~!#8%Y!y]A!&$%V!yD&_!%3\G!'fp$!#3]+7!yqAQ1!&#F+!'Fg%cO2S85!yi%!s8%BO2S86O!%0W&86!sK&7Q85O!%0[$126!%b$,O1S8!z$%!z-~!z-U!u^$8!%-Y+83Q6nO2O2eO=Q7\Q7aQ7vQ!#:Z-!#G]0!#:Z%U!#:Z~!#:Z~!#:Zm!%PU$YO2O3S89!#:beYO2S8:!#:b~!#:b~!#:b~!#:b~!#:bU89!#@H$8;!#:bo:!+3$$!#:b~!#:b}oQ7|O2S8<!#:b+!#:;~!#:;~!#:;R;!#:;S!#36+!#:;TYO2S8!'{$$Q!#:1&87Q8=!#9~+Q!#9q~!#9q`<!#9q/o!#9q-cQ7u!#9q/rQ33Q7b!#9j%Q!#9j~!#9j~!#9jr6q!#9j$>!#9jd6qO2S8?!#9j~!#9j~!#9j~!#9j~!#9jV>!#9j%@!#9jo?!#9j~!#9j~Q1JQ6r!#9j%A!#9j~!#9j~!#9j\@!#9jT>!#9j[!#3,$B!#9j4B!#9j~!#9jkA!#9j/r!#9j-dQ7t!#9j/!#lA0!#9q%M!#9q~!#9q~!#9qss!#9q$C!#9qesO2S8D!#9q~!#9q~!#9q~!#9q~!#9qVC!#`A%E!#9qoD!#`A~!#`A~Q1JQ6t!#`A%F!#9q~!#9q~!#9q\E!#9qTC!#9q\sO2S8G!yB%!#9q-G!#9q~!#9qkF!#9q/t!#9q-eQ7s!#9q/!#~k0!#9q%I!#9q~!#9q~!#9qsu!#9q$H!#9qeuO2S8I!#9q~!#9q~!#9q~!#9q~!#9qVH!#Ld%J!#9qoI!#Ld~!#Ld~Q1JQ6v!#Ld%K!#9q~!#9q~!#9q\J!#9qTH!#9q\uO2S8L!#Ld4L!#9q~!#9qkK!#9q/v!#9q-gQ7r!#9q/xQ33Q7f!#9j%E!#9j~!#9j~!#9jsw!#9j$M!#9jewO2S8N!#9j~!#9j~!#9j~!#9j~!#9jVM!#9j%O!#9joN!#9j~!#9j~Q1JQ6x!#9j%P!#9j~!#9j~!#9j\O!#9jTM!#9j\wO2S8Q!#9j4Q!#9j~!#9jkP!#9j/x!#9j-hQ7q!#9j/!$KX/!#9p%A!#9p~!#9p~!#9psz!#9p$R!#9pezO2S8S!#9p~!#9p~!#9p~!#9p~!#9pVR!#9p%T!#9poS!#9p~!#9p~Q1JQ6{!#9p%U!#9p~!#9p~!#9p\T!#9pTR!#9p\zO2S8V!#9p4V!#9p~!#9pkU!#9p/{!#9p-iQ7p!#9p/!$^&/!#9p%=!#9p~!#9p~!#9pr2;O2S8WO3S8X!#9sd!st%Y!#9s~!#9s~!#9s~!#9s~!#9sVX!#9s%Z!#9soY!#9s~!#9s~Q1JQ6}!#9s%[!#9s~!#9s~!#9s\Z!#9sTX!#9s[!#3,$\!#9s4\!#9s~!#9sk[!#9s/}!#9s-jQ7o!#9s-!$pW0!#9s%9!#9s~!#9s~!#9sr70O2S8]O3S8^!#9sd!st%_!#9s~!#9s~!#9s~!#9s~!#9sV^!#9s%`!#9so_!#9s~!#9s~Q1JQ71!#9s%a!#9s~!#9s~!#9s\`!#9sT^!#9s[!#3,$b!#9s4b!#9s~!#9ska!#9s-71!#9s-kQ7n!#9s/!%'+/!#9s%5!#9s~!#9s~!#9sr3!xv$cO3S8d!#9sd!st%e!#9s~!#9s~!#9s~!#9s~!#9sVd!#9s%f!#9soe!#9s~!#9s~Q1JQ73!#9s%g!#9s~!#9s~!#9s\f!#9sTd!#9s[!#3,$h!#9s4h!#9s~!#9skg!#9s/3!#9s-lQ7m!#9s/!%=Y0!#9t%1!#Li~!#Li~!#Lis5!#rP$i!#Lfe5O2S8j!#9q~!#9q~!#9q~!#9q~!#9qVi!#9q%k!#9qoj!#9q~!#9q~Q1JQ76!#9q%l!#9q~!#9q~!#9q\k!#9qTi!#Lf\5O2S8m!#9q4m!#9q~!#9qkl!#9q/6!#9q'!#9h,!%O}0!#9h%0!#9h~!#9h~!#9hs8O2S8nO3S8o!#9ke!st$p!#9k~!#9k~!#9k~!#9k~!#9kVo!$ef%q!#9kop!$ef~!$ef~Q1JQ79!$ef%r!#9k~!#9k~!#9k\q!#9kTo!#9k\8O2S8s!$ef4s!#9k~!#9kkr!#9k/9!#9k%O4!s$9i2`3Z88!v&$`i2a3Z9!|U%a!-N/$n200100001012!s/$00i2b1H!sK$bi2c3Z8!+@H$c!sX+1!sX3!sS'd3Z7!'8c$d!sSEe3Z6!'j/$e!sSEf3Z5!u/%f!sSEg3Z4!ui%g!sSEh3Z4!s3%h!sSEi3Z3!uW%i!sSEj3Z2!uW%j!sSEk3Z1!uW%k!sSEl2Z!uV%l!sREm2Z!s2%m!sR=Q3A!'Sm$0O6Q3@!s2%1O6Q3?!s2%5O6Q3>!s2%9O6Q3=!s2%=O6Q3<!s2%AO6Q3:!s2%MO6Q39!s2%QO6Q36!s2%UO6Q!/;R$Q3\Q3YO3e!s6-6UO3eg038Jp!/He%p!'?8'[f_!+wv~!+wvZ!+WdZg039bS8tQ1=Q!s+%5:Q6`O3S8uQ6eO3S8v!#;s%6`!s7&w!+Uo1!t5BiQ4]Q8v!#5~+!#=7&!u'X!#6t$u!tI'!sjW!'cr$!#85+!sj;!'{?[8uQ8W!vC&!#9CN!sd,]O3!vN,!tnxc!tn`n!tn/!tW`!+^i'!tWX!+#$5!/O9$1O1S8xO2!tv-!s$+!#CdF!,m401JQ2EQ2Ef1Q6_O2S8y!'zH$8zQ1JQ6_!s4&{!+]f+4sQ8zO2O!'gA&4uQ2Ef2!se&|!s>'f2Q4f!s3&!'{U&8|!-\X$!s?%!sa$!s<%70O2!sy+!sT-30!sT88!sT'!sQ-1b!sQ7!vG$!s$-!#F33Ff0!'g>,!%s#+1I!+vm~!vY&5V!/bP/!v`%}!vx+!s?+!#?u$!v9/}!vg%!#@6&5V!s<&!vg9}!#hP%~!sW6!vj5}!vj%!sQ4!vj3eg03:E!#9P$DQ5UO3eO9Q!/Ml$Q3\O2eQ1IQ1]!#T\'1OQ8~Q33Q34p!'Uu%3DQ5~f_!#HRg!+noo!#Ne\!'v>\!#9l+[!+ykK!#UJ,!#;'$4W!#;'$90Q8cO3S91!#UMV!'r}'0!'st,B!xw$y!yc%9!|\77!'q:%M!|V,b!+@p~!+@p~!+@pB!z+r!z/t!-88YW!-7z6!#VxN91!#ie$93!#Vxe!-8,+f0!-7z,!#4Y%92Q1cO2S94!#W8?f0Q1[!{6%!-lY-!zd1!t[%!#W[~!#W[X8~!#jH$95!#W[%6:Q!+yq~!#Hq~!#Hq2!#4a%90!#HM$96Q!#HP&!+'bJXQ4]Q96!#HPh!zp%!,CBO!#6\+!#B[_0!+=z,97Q8{!#6t+5@Q97!#=i'AQ94!,Cs-9!#@d=!'uB'!{N-J!#@d~!#@d%95!#>z'6;Q8~O!#k{%!&<x$6DQ31!#>C/O5ei2n5Csp_o!so$n!&BU&\!sQ+Q6l!sO$g03;ZS98!#Ql$!/zs$3EQ3[f]O6Q35Q3\!/df&eQ!sM'!v$,b!sS&\!sS+!sB-!sY0!$sy&1!/SL$[f[!sY,!sB,!sY0!&Bp&!+,4'!s_%Z!s_,!sH3O3eQ2r!sh&O!/dh4Q3EQ5~fZf0O1!+Xr%Q!/e>$Q!+{u/!/e?1eOCi2o3F1!-qU$oi2p3F1!#WI$p!#]'10!#Wu4q2F9!s2$q!sREr2F!#Xu$r!sREs2F!#8-$s!sREt2F!uf%t!#YI1!sR6u2F!|q%u!sREv2F!#[v$v!sREw2F!+J:$w!sREx2F!#]K$x!sREy2F!w_%y!sR?2!sR$z6Mmap_W!s6$zi2{!s6%P!s6${i2|!s6%S!s6$|i2}!s6%Z!s6$}i2~!s6%!-x3$~i305MoutcpB2130i313Mfr!s3$1i323Mzs!s3$2i334Mout!s4$3i344Minp!s4$4i354Mwin!s4$5i366Mcode!s`%6i375Mwork!s5$7i385Mlen!sD%8i393Ms!tM%9i3:4Mrod!s4$:i3;3CSb!s3$;i3<5Csp47!s5$<i3=3CP!u{$3=i3>3CI!s3%>i3?3CI!v,$3?i3@3CS!s@%@i3A3CS!s@%Ai3B3CSI!s3$Bi3C3CZ!sM%Ci3D3CZO!s3$Di3E3CZ!sM%Ei3F3CZ!vx$3Fi3G3Cf!sZ%Gi3H3Cf!t%%Hi3I3Cf!sZ%Ii3J3Cf!sZ%Ji3K3Cf!wQ$3Ki3L3Co!sg%Li3M3Co!sg%Mi3N3Co!sg%Ni3O3Co!sg%Oi3P3Co!sg%Pi3Q7Cnofas!w\%Qi3R6Chook!vz%Ri3S5CTOT!yR$3Si3T6Cflush!s6$Ti3U3CWB!s3$Ui3V3CP!sP%Vi3W3CI!s3%Wi3X2C!tN%Xi3Y3CZ!tu%Yi3Z3Cs!xr%Zi3[4Cre!tX%[i3\4HputpB013\i3]2HM!s2$]i3^1m!s1$^i3_1!s<%_i3`1r!s1$`i3a1c!s1$!//l$To").
Qed.

End S_next_in.

Lemma icset_avail_in_facts : forall c m,
  ic_next_in (icset_avail_in c m) = ic_next_in c
  /\ ic_next_out (icset_avail_in c m) = ic_next_out c
  /\ ic_avail_out (icset_avail_in c m) = ic_avail_out c
  /\ ic_input (icset_avail_in c m) = ic_input c
  /\ ic_outbuf (icset_avail_in c m) = ic_outbuf c
  /\ ic_total_in (icset_avail_in c m) = ic_total_in c
  /\ ic_total_out (icset_avail_in c m) = ic_total_out c
  /\ ic_msg (icset_avail_in c m) = ic_msg c
  /\ ic_data_type (icset_avail_in c m) = ic_data_type c
  /\ ic_adler (icset_avail_in c m) = ic_adler c
  /\ ic_avail_in (icset_avail_in c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

Section S_avail_in.
  Variable v : icv.
  Hypothesis C : ictx v.
  Lemma LMEM_store_avail_in : forall s c r M m,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s (icset_avail_in c m) r) (wbytes M (zw (cv_ZP v + 8)) (Z_to_le_bytes 4 m)).
  Proof.
    intros s c r M m HM Hput.
    open_ictx C. open_lmem HM.
    pose proof (icset_avail_in_facts c m) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6P_TOP in CoZ. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx CoZ CZP. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other DPImg.psegs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZW. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZI. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZO. cbn. lia.
    - unfold izs6p in *. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      apply cell_write_same; [lia | cbn; lia].
    - apply (iframe6p_other v C); [exact Mfr | lia | cbn; lia | unfold iframe6p_ok, INF_FRAME; unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

End S_avail_in.

Lemma icset_next_out_facts : forall c m,
  ic_next_in (icset_next_out c m) = ic_next_in c
  /\ ic_avail_in (icset_next_out c m) = ic_avail_in c
  /\ ic_avail_out (icset_next_out c m) = ic_avail_out c
  /\ ic_input (icset_next_out c m) = ic_input c
  /\ ic_outbuf (icset_next_out c m) = ic_outbuf c
  /\ ic_total_in (icset_next_out c m) = ic_total_in c
  /\ ic_total_out (icset_next_out c m) = ic_total_out c
  /\ ic_msg (icset_next_out c m) = ic_msg c
  /\ ic_data_type (icset_next_out c m) = ic_data_type c
  /\ ic_adler (icset_next_out c m) = ic_adler c
  /\ ic_next_out (icset_next_out c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

Section S_next_out.
  Variable v : icv.
  Hypothesis C : ictx v.
  Lemma LMEM_store_next_out : forall s c r M m,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s (icset_next_out c m) r) (wbytes M (zw (cv_ZP v + 24)) (Z_to_le_bytes 8 (cv_P0 v + m))).
  Proof.
    intros s c r M m HM Hput.
    open_ictx C. open_lmem HM.
    pose proof (icset_next_out_facts c m) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6P_TOP in CoZ. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx CoZ CZP. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other DPImg.psegs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZW. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZI. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZO. cbn. lia.
    - unfold izs6p in *. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      apply cell_write_same; [lia | cbn; lia].
    - apply (iframe6p_other v C); [exact Mfr | lia | cbn; lia | unfold iframe6p_ok, INF_FRAME; unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

End S_next_out.

Lemma icset_avail_out_facts : forall c m,
  ic_next_in (icset_avail_out c m) = ic_next_in c
  /\ ic_avail_in (icset_avail_out c m) = ic_avail_in c
  /\ ic_next_out (icset_avail_out c m) = ic_next_out c
  /\ ic_input (icset_avail_out c m) = ic_input c
  /\ ic_outbuf (icset_avail_out c m) = ic_outbuf c
  /\ ic_total_in (icset_avail_out c m) = ic_total_in c
  /\ ic_total_out (icset_avail_out c m) = ic_total_out c
  /\ ic_msg (icset_avail_out c m) = ic_msg c
  /\ ic_data_type (icset_avail_out c m) = ic_data_type c
  /\ ic_adler (icset_avail_out c m) = ic_adler c
  /\ ic_avail_out (icset_avail_out c m) = m.
Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

Section S_avail_out.
  Variable v : icv.
  Hypothesis C : ictx v.
  Lemma LMEM_store_avail_out : forall s c r M m,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s (icset_avail_out c m) r) (wbytes M (zw (cv_ZP v + 32)) (Z_to_le_bytes 4 m)).
  Proof.
    intros s c r M m HM Hput.
    open_ictx C. open_lmem HM.
    pose proof (icset_avail_out_facts c m) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6P_TOP in CoZ. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx CoZ CZP. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other DPImg.psegs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZW. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZI. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZO. cbn. lia.
    - unfold izs6p in *. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      apply cell_write_same; [lia | cbn; lia].
    - apply (iframe6p_other v C); [exact Mfr | lia | cbn; lia | unfold iframe6p_ok, INF_FRAME; unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

End S_avail_out.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Restore.
  Variable v : icv.
  Hypothesis C : ictx v.

  Lemma LMEM_restore : forall s c r M hd bi,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW (iset_bits (iset_hold s hd) bi)
                (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)) r)
         (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M
            (zw (cv_ZP v)) (Z_to_le_bytes 8 (cv_I0 v + ir_next r)))
            (zw (cv_ZP v + 8)) (Z_to_le_bytes 4 (ir_have r)))
            (zw (cv_ZP v + 24)) (Z_to_le_bytes 8 (cv_P0 v + ir_put r)))
            (zw (cv_ZP v + 32)) (Z_to_le_bytes 4 (ir_left r)))
            (zw (cv_S v + 96)) (Z_to_le_bytes 8 hd))
            (zw (cv_S v + 104)) (Z_to_le_bytes 4 bi)).
  Proof.
    intros s c r M hd bi HM Hput. pose proof (ic_S _ C) as CS.
    pose proof (LMEM_store_next_in v C s c r M (ir_next r) HM Hput) as H1. rewrite (Z.add_0_r (cv_ZP v)) in H1.
    pose proof (LMEM_store_avail_in v C s _ r _ (ir_have r) H1 Hput) as H2.
    pose proof (LMEM_store_next_out v C s _ r _ (ir_put r) H2 Hput) as H3.
    pose proof (LMEM_store_avail_out v C s _ r _ (ir_left r) H3 Hput) as H4.
    match type of H4 with LMEM _ (mkW _ ?c4 _) ?M4 =>
      replace (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)) with c4 by (destruct c; reflexivity);
      assert (H5 : LMEM v (mkW (iset_hold s hd) c4 r) (wbytes M4 (zw (cv_S v + 96)) (Z_to_le_bytes 8 hd)))
    end.
    { eapply (LMEM_store_scalar v C s _ r _ _ 96 _ H4); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6p_upd_hold_h _ (cv_S v) _ s hd (lm_sc _ _ _ H4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    eapply (LMEM_store_scalar v C _ _ r _ _ 104 _ H5); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
    apply (is6p_upd_bits_h _ (cv_S v) _ _ bi (lm_sc _ _ _ H5)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
  Qed.
End Restore.
End FXG.
