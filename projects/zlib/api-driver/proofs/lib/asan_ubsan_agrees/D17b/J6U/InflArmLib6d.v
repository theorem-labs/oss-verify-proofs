(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflArmLib6d () := KReplay.lz_vm "#$mgI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t4y5icall!t+}regs00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!vG^4D17b3J6U8InflCtx64LMEM00K!wAx2iw01!uc25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wR>Z01C!t~x6ir_putC!v}m5cv_NO!swn6ic_retC8!sxZ5Hoare6ret_ok!sl\8PropExec4getr!vNrR0K!}aD1!|vG1!yZ@!}a-!zW-4True01C!tP@4BvWf!uloic_sp!{t<3add!t<n8IMG6_TOP!szn9INF_FRAME!s{n;INF_SCRATCH!yzr!w4>2lt!wP=pow!#4~72eq!#4}=6modulo!yHrZP!v3r!swp4ic_S!svocv!svp5ic_I0!v`r!swtNI!uirP!tps!swqic_WB!tpr!swuN!~b9or0!v'o8ic_flush!szocv!szt7ic_TOT!uqo7cv!sys8ic_hooks!x{rfa!sws!#?@n6cv_opq!sxn9ic_nofastI!#Av<!x#o6ic_o_Z!sxooffimg!trtS!sxtI!sxtP!sxtW!#3Qqd_fZC9!syZ2E16SymAux3se!#Gx=sub!u,uS!syuI!syuP!syu!xquZ!vjuZ!vjuZO!syu!vjuS!uouS!y[uS!uouI!ttuI!ttuP!syssp47!syn9ic_Sbelow!s{n6lm_ro!#W|jRod6:rod6_clea!#\~olm_sc!swe3IS6;is6_scalarsK!#;#Z3J6S8ISLayout7is_ptrs!#d>z9iset_head!t-y3w_!#H]rh!#^hn7lm_lens!#?u_MemRel5cell!uccD6U6Segs6u8s6u_segsK!#ma:3nat!#cj3!sE2!yMm6ZIface7arr_get!yEy7is!wU%!xPqwork!u#}!t+`!u#58lm_codes!u$y8is!t,b!#8:8winC!#rf7not!#4j{_wind!#:Uo5lm_in!wA{c_in!#t,^!#6jBc!xCro!tz~r!y+{c_outbuf!y+rz!|@o4izs6!torf!#AMn7iframe6!#70qoutc!#<Ze4cell!yVy6ir!{]`!#7w8leftc!u#y7ir!t,$!u$rmap_f!wqf6mapped!tlvZ!szvS!szvP!szvWC;!szc!y[$ArmLib6d3FXGCicset_next_in_fact!#?jy;ic_avail!#<Y{=!uB0!u<}!t/$!#;l{<!vF+!t1o!#I@%3arr!v7}tota!xM}<!t0+!wB|6ic_msg!u6}data_type!t1y8ic_adle!xRz:!{c'in!$8r[7CatExec6wbyte!#T2_:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tU$K!#7Tl!$Aq$1!#8NiRod67ROD6_LO!$9t@;bv_unsigned!tKtHI!#ON78eq_ind_rK!$F9B2!#?<e=!yI%_insideC4!#rd%9micromega9SatDivModCZ_mod_nonneg!s,&!#s=;>pow_pos!sNC:pow!sJ&K!$8<:1!$I;;:comparison!$8b=7!sL%e!vo<4list01I!ut5:ZM!s1';!s|%!w,$!$JT-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#aN<!v>%!uvG3!t\I3!t\E3!x;<8B!t<&!sH6!{+-CZ!sT$Checker_sou!xp?bool!$TZ-!sF81!t@A=!t@0!sR6!{`&4find!uxE7!$D%<of_natC!#65;length!~dB2K!uD@!~d02!xFD5Psatz06!sOK!tLO!z87!#3L+3!sD@!ztG6!sJF7!$4H75False00!#:>eBfields_write_othe!#Z;e3IS6:is6_lay!#WIg3IS68is6_vals!sunSIZE!suiA!ue,_within!wcfAcell!wb0!}vE5!$30<mul!~;=eq_dec!z,26Specif7sum!#4Y$!$4|e9!uK%nil!#7\H!#EljCtx69msg6_addr!#AC73and01!x#f?cell!w~&same!syf@!sy-!}]j;!#YO,=!#du%!y}K4!tMq:!tM+k!#HCf!#`Y$_!#HJ$".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.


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
    ltac2:(KReplay.run1z (kr_t_InflArmLib6d ()) [] "#0kup%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001Vg0034g004RS10g0055S11g005SS12Q!s%1g0068S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g006]Q10Q11Q15!sY%;O1S1<pB1!tL%7?S1=g007]S1>p,1vg008oS1?f4f3f2O3f1O3g00:JS1@g00:eS1Ag00;AS1Bg00;_S1Cf3O1O2Q1AQ!s2%g00=<S1Dp,1vO1O2O2g00>Mp,1vp,1C!s5$?_g00@eg00Al!sN%g00C=Q!up$C`S1E!ug$!u_&FO1S1Gg00DES1H!s=$g00Dcg00E?Q1GQ!s;&O2dO3O2!sD$Eb!t?,S1IQ1@Q!u1$G3S1JQ1Jg00GPg00HdS1K!tb$J9S1L!s0$KPS1M!u5'Q!up$LaS1NQ!s<'g00M=S1O!tG$!tv,P!s6$E!s%1!sB&QO1S1RO1S1SO1S1TO1S1UO2S1V!tA$MZS1WQ!wS$N4S1X!t9+!sy$!xN$YO2S1ZQ1BO3S1[O2S1\O2S1]g00NT!uc,!u`$NQ!wf$OeS1^!u?'S1_!sB'JQ!s='!u8'!s%+QO1!u#%`O1S1aO1S1bO2Q1VO2Q!tp$Q1X!sd1!z@$cO2S1d!tk&eO2S1f!uN$Q6!th9RFS1g!th,h!th-g!th7E!s/'a!tl%i!tu%!s3%jO2S1k!tr3!sn+!vW$l!tj&mO2S1n!tj$SV!tj9TgS1o!tj,p!tj-o!xn+V8S1q!y:,V!si&A!u,$!}P$rQ!sG/N!s4+Q1OQ!yA&!xy$sO2S1tO2O2S1uO2S1v!tl$WI!tl9XZS1w!tl,x!tl-!s=&Q!}2,!tg0B!s?0N!s4+Q!tL'yO2S1z!tL$Yk!tL2A!tL%[<S1{!tL,|!tL-{!v:+\MS1}!tQ0g00]^S1~!sU$!wh%!sG&!w]%20!s='{!s=-!tI&!ur&Q!sz/A!sg-!vm+!}#%FO1S21O1S22O1S23O2S24O2!vd-!t4+!yF0!tH+YO2S25!tP&!v8$26O2S27!u>$^8!v89_LS28!to/!s4'!{/'!~j+29!#5m'``!ss9b3S2:!wr/!s4'!ud-8O1S2;O2S2<!st&cF!st2!sw,dZS2=!sw0!s4&Q!sd%!sU2ekS2>!sU0>!sU5!sR&g<S2?!sR0?!sR0!tk&hNp!#8P-icS2@g00j?!s=0kQS2A!#3f,b!s<$lc!uO-2A!~:-j!sF$n5!uo/!xQ%!}2+S2B!sZ$!}r&!s@-!#;N'oG!sf5!|9+S2C!sf$!|l5!sf'10Y!tn2!yb+!zq+g011!|b-g013>S2Dg014ES2EQ2E!#8A,KO2S2FQ1LO2S2G!|l$K!s4&H!v;04g014!#;0,Q2DQ2GQ2H!vA04g016!vA/2B!sO-!v644!uN+7H!s[/C!s[-!v'4!s[,8[!t^8!v144g019n!sR1!uR-!u84;A!sR>!u;5g01<T!sX>!u85g01=g!sX>!u88?:p!vv3!u/-!v|@@!#AJ,!v|&!sa0!w&>A`!tv2!s^/!tv8C3!sX2!tg3!v0:D!#3Z-!uV&!sa5!tA5!ty+E!|&0!u\%!t83!sg@Fl!sg-1A!|5-!#8G,22!#6Y$IO2S2J!|n$H?!s^2kQ2G!s@$I!y-$Q1?fWfVfUO3fTfR!ud$JfS2KfTO1g01L<!sL'XfWfVO3S2LfUfS!sO$MMS2MfU!w?+g01N_!yE-!#;j+2Ng01OoS2Og01QOS2PQ2L!sW$RiS2Q!sN'!s|$T:!tA'YfXfWO3S2RfVfT!sC$UMS2Sg01VVS2TfV!#AbBFO1S2UO1S2V!#A`'2WO2S2XQ1Pg01WhS2YQ2Yg01XGS2Z!sH%[!#D@32Q2U!sB%\O1S2]!sr'^g01XfS2_Q1=g01Z>S2`Q2PQ2R!sH$2O7g01[\!uH'ZfYfXO3S2afWfUO4Q2SQ2TfW!u>C!s+$29O1S2b!#C{+!tQ%cO2S2dQ1PQ!u-81E!#Bi$2e!sW'fO1S2g!s2%hQ!u1'\oS2i!u1$a!u1-^M!u1'[fZfYO3S2jfXfV!u1+X!u1E!wB,!tP'kO2S2lQ1rQ!wC$Q2[O1S2mO1S2n!sj-E!s/0!#@]$o!sr3p!u8+_aS2q!u8$j!u8-a@!u8'\f[fZO3fYfW!yb$bRS2rQ20O1S2s!uE&Z!}<-!#Mf$!tn$Z!}L-!t>+bkS2tQ2PQ1?f]f\f[O3S2u!tI'!}q+dK!tO$2ufZfX!vV+Z!#3H,!t73q!t72e\S2vg01g;S2wQ!t1,g01hU!uT'^f]f\O3S2xf[fY!t6+[!#3o,!t63Cg01igS2yQ2xO1!t?-kAS2zQ2w!s>&!t:&la!t:'_f^f]O3S2{f\fZ!vk$n2S2|p,1vf\!s_${O1O3g01oB!s['`f_f^O3f]f[O4g020SS2!vq$f]O2g021f!sP'af`f_O3S2~f^f\!sS$39S30Q2Tf^Q1JQ2F!y<,!y$'S31O2S32!yi'!s%%nO1S33!sH'4g024AS35Q2yQ2~!s=$5g025^!tI'bfaf`O3S36f_f]O4Q!tD%_!tD'bO2S37Q!sp$72S38Q2yQ36!sp+8P!sp'cfbfaO3f`f^!u8$9dS39f`!#>H$O3g02:n!sR'dfcfbO3faf_O4Q39fa!#@o/3g02<!vf+efdfcO3fbf`!sS%!#>d03g02=V!sS'ffefdO3fcfa!sS%c!#;%53g02>j!sY'gfffeO3fdfbO4Q2sQ39fe!#:;53!{H'2@>fgfd!#G7%!#To$2AeS3:g02CGS3;!sE%S3<O1Q3:fgO1O3!sS/DkS3=Q!sE%=!sE5FMS3>!sE&>!sE/g02H0S3?Q2v!sE%2v!sd03?Q2z!s@&z!s~5IDS3@!s~&@!sE5JfS3A!sE&A!sE5LIS3B!sE&B!sE5MfS3C!sE&C!sE5OIS3D!sE&D!sE'!sB&PhS3E!sB$fd!#N=&!s$1!sp+Q3:Q3;fhfeO2S3F!v~%h!t;0Q3=Q!s@%=!s@4>!s@&>!s@0!vo&F!vo%h!vo5!s@$z!st4@!st&@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!s=%E!s=$fe!vQ7Q!#`i$Q1?fjQ3;fiffO2fh!{a$RIS3Gfgg02SQ!#[]0BO2S3HO1S3Ig02T[S3JQ34!#XS-ff!t-$3O3f0!wX0jfgO2!wU%j!wU5;fkfhO2S3K!w^%k!w^5!s@$>!s@0!w^&K!w^%k!w^5!s@$z!st4@!st&@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!w^+KO1fh!w^9!v51lfiO2S3L!v5%l!v55!s@$>!s@0!v5&L!v5%l!v55!s@$z!st4@!st&@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!v5+LO1fi!v55!zk-nQ3;fmfjO2flO3Q3GfkQ3IQ!zF5j!zF5!vo$nfk!zF%=fn!vl5;foflO2S3M!vu%o!vu5M!vu%o!vu5!s@$z!s@0!vu&!st$@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!vu+MO1fl!vu7!uq1pfmO2S3N!uq%p!uq5N!uq%p!uq5!s@$z!s@0!uq&!st$@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!uq+NO1fm!uq3!yf-rQ3;fqfnO2fp!yf%o!yf9n!yf5!vS$rfo!yf%>fr!vP5;fsfpO2S3O!vY%s!vY5!s@$z!s@0!vY&O!vY%s!vY5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!vY+OO1fp!vY5!uU1tfqO2S3P!uU%t!uU5!s@$z!s@0!uU&P!uU%t!uU5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!uU+PO1fq!uU1!y--!uS$ufrO2ft!y-%s!y-9r!y-1!v7+vfs!y-$2vfv!v45;fwftO2S3Q!v=%w!v=5Q!v=%w!v=5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!v=+QO1ft!v=3!u91xfuO2S3R!u9%x!u95R!u9%x!u95!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!u9+RO1fu!u9/!xN-!u7$yfvO2fx!xN%w!xN9v!xN5!sb$zfw!xN%zfz!up5;f{fxO2S3S!uy%{!uy5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!uy+SO1fx!uy1!tu1|fyO2S3T!tu%|!tu5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!tu+TO1fy!tu,!wn-~Q3;f}fzO2f|!wn%{!wn9z!wn1!uW+~f{!#7F$@f~!uT5;p+01@f|O2S3U!u`$!s7$!uc5!sC$B!sC7C!sC&C!sC7D!sC&D!sC-!ul+UO1f|!ul/!th4Af}O2S3V!th+A!th5V!th+A!th5V!th+A!th5V!th+A!th2VO1f}!th'!wT,p+01C!ti&Bf~O2!sb%3Q3G!uV$!w`9~!w`5!uV'!vR&2!uV+C!uV5!sO$!tt&2S3W!ue+D!ue5W!ue+D!ue5W!ue+D!ue2WO1!u@&!wP4!tO'E!uj$O2S3X!tO+E!tO5X!tO+E!tO5X!tO+E!tO2X!tO%!#yR%!w71G!tP&F!v>%!w:$E!w:+D!w:8!sQ&!w=3!uC'!s`%!w=%!u@$G!u@5!sO$H!t;%2S3Y!uO+H!uO5Y!uO+H!uO2Y!tZ%E!uO'!t04I!uQ$O2S3Z!t0+I!t05Z!t0+I!t02Z!t0%FO3!vW3K!t1&J!uX%!vW$I!vW+H!vW<G!vW5!t|'K!uZ%2!ty+K!ty5!sO$L!t;%2S3[!u0+L!u02[!t=%IO3!v80!si'M!u2$O2S3\!si+M!si2\!si%JO3!uq1O!sj&N!tr%!uq$M!uq+L!uq<K!uq5!t]'O!u9%2!tZ+O!tZ2!sL$P!t8%2!su%MO3g02UX!th-R!sO&Q!tm$O2S3]!s^$O3S3^!tn&O!tn<NO2O2S3_O3S3`Q1:!vU$Ag02Vjg02X=S3aQ19f0O2S3bO2Q1NQ3bg02XgO2O2g02Z:S3cQ1<!tQ$f1O1Q1<!u:$<f0g02ZXS3dQ1;O1O3i201opB0120fkf1f0O2!tn&Q!tn<P!tn%ef1O4g02[:!sU&HQ3ef1g02\KS3f!#YG,cO2S3g!$0W&!$6T'!s7'c!s1,d!$#@&!s+%S3hg02]<S3iQ1PQ1UO2S3j!$$5&PO2S3k!sa'UO!$$N'V!sl'S3l!s/'m!sN'!s\$nQ2@g02]dS3o!t$%f1O3pB0000i212Ha!v2$1S3pQ!sS$!sd'VO2S3q!tr+!sI$rQ!tm%2!{q$sQ!tb+2I!tb+2J!tb,t!s/'u!t&&!tR%2I!tR,!tL'v!tL02!|7$w!tL1xQ3f!#xg,YO2S3y!t}'M!w23!sE$z!s4'Z!w53{!uA';O2S3|!uA-;!uA,<!uA,}!s/'~!uA1;!uA440!uA1<O2S41!uA042!tL&1sO2S43!tL,1s!xK,t!tL+4!#{o%S45!tL01s!tL56!x51tO2S47!tL18!vg$!$;A/49!sW'!$<_'Q!v\,l!v\24!{o$N!tW$nf3f0f1O2i221!yc%2S4;Q3nQ!tF$!s5$<f4g02^HS4=g02^bg02_H!zc'O2Q3keS4>O1S4?Q44!|t%!t'%8!t'%!s~'@!s~$1!s~'Af9Q!s^%BQ3}p+01T!s^&>!s^1CQ3nQ!yg$!s5$Df?!s^&EQ3tp+01W!s^&C!s^1F!s^$q!s^'GfD!s^&HQ3lp-0!#iG$_iS4Ig02`IS4JO1g02a5S4KQ!s3'US4LQ1=f1O2S4Mg02b3S4NQ1=!sE$bQS4Og02c5S4P!s;'c`S4Qg02d?S4RQ4Rg02d_S4Sg02e?S4TQ!sQ&Q4QQ!sG$Q!sB%cS4U!sB:fGS4V!u#%g2S4WQ1=!#g%$4Xg02gUS4Yg02h<S4Z!sA$3O2S4!#tz$h_S4\O7S4]g02i?S4^!t27f3O6S4_O7S4`Q3dQ4RO1Q!t]9Q!tX$Q!tH$icS4ag02jJS4b!s<$[Q4XO3S4cO4Q4\O7O8g02jm!so,SO2S4dg02kOf0f2Q!ym$lAS4eg02laS4fO2Q1WQ!s6$mAf0f2O2Q4fO3dg02mm!uq%f1O3O4S4gi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y;$6i274__p!s4%7S4h!y,%Q1!$?/%f0O2!xh%i!|^'Jf!#kC%4j!|h-126!s+$7S4kf0Q1!#9O+p+01cO3i287__arith!tW$8i297__sat57!s7$9i2:!s7&6!s7$:i2;2z!sT%;i2<!sC&5!s7$<i2=!s7&4!s7$=!sN'>!s=&2!s7$>i2?!s7&1!s7$?!sN'@!s=&0!s7$@i2A!s7%49!s7$A!sN'B!s=&8!s7$B!sC-@!sw->i2C!sw&3!s7$C!td-<!s+$:!s+$9i2D!sO&!sx%DQ3gQ3hQ3jQ3mQ3pQ3rQ3sQ3uQ3vQ3xQ3yQ3{Q3|Q3~Q40Q42Q43Q45Q46Q48Q49Q!#5#,4;Q4<Q!#4604@Q4AQ!#3j04CQ4DQ!#3F04FQ4GQ!~z'!xv&4I!~f$Q!~n&Q4MQ!~Z&Q4O!|&9!~<8Q4_!s@<!|r@!|b+!~P%bO2S4lO3S4mQ!~P$nLS4n!sJ$!sG%PO2S4oQ11Q1TO1O3S4p!}>&Q!~V:4O6S4qO7O7S4r!~XJ!td%c!tC'cO2S4sO3S4tQ4aQ!t_&oQ19O3S4u!~g+Q4dQ4g!xd$!y;%!zy%5!}B%!}:%i2E4__p!#7k$ES4v!wS,1@f1!}P'Jf0!v+&wQ1VO2f2O2O2S4x!}]$JQ4j!te&y!#>H,!}^/!s+$ES4zf0Q1eQ1_!}g2!ti%!za%9!z~-;!{8-=!s8->!s+$?!s8-!|,%A!s8-!|K<!s+$!|@<!s+$D!uO&3Hg02noS4{g02oOS4|Q1;Q3eO2O1O2S4}!uf$e!|c5!vc'=g02ooS4~Q4Jg030OS50g031;S51!sD$31dS52Q1=Q33O2S53Q!s?$Q!s:%2mO2S54!s4'ZO2S55O3O3g032MS56O2Q!t&$Q50!s_1nO2!s7'!se+!$1d$O2S57O3O3Q!se%!}'%!s7$!#<w'339S58!yo$LQ1=f2O2S59f!s@$WS5:!zj$O4S5;!}X[!{X@!{O%!$9w4!s%28O1O1S5<O1!s$3S5=O2S5>!|/$!#=:$!$\F%2S5?!}Z+!tS?5?Q4Y!tY:E!s+4!s/129!tU'@!tj5!tr,AO2!}d'7!~j,!vf8g0345S5B!vkVmQ4aQ5>!ukH!w@Ki!uI;CO2S5D!w=$[!uRK!y:<]Q4q!sd,g034YS5E!y}mc!v8$!x}Pt!uK+O6O8O8!#6eBi2F4__x!#6_$F!#6s$!~z+!#Ts$Q5=f!$UA$f1Q!y&$2Q1~!#4/$f!$Tb$S5FQ5=!#Np$5Cf1!#\A'NQ1Bf2O2f4O!$VC'Jf3!#Ai$5G!s=%Nf4Q1JQ5G!#7K$5H!#Ui$35=S5I!#Kt-!s+2!#7d&F!#7j$!#BG$!#Vf$5O2!#7h'f4p!#`3&OO!#B'$8i2G6__sat!#@~$Gi2H!s6%!#AM$Hi2I!s6%!#An$IQ2r!u5&3H!t1&!}a$J!#OJ$5JQ4}O2O2O1eO7O6i2J2Hx!vl$Ji2K1!s1%KQ2KQ3`O1S5KeQ5Keg035ZQ2T!ti$!$Jz,370g038AQ2Op+01RQ!$JV+S5LQ2N!#OB+3g039PS5M!tg$_fhg03:_!#A{hL!#A{5O!#A{5R!#A{5U!#A{4Q!#AxX!#KFK!~30S5N!#?HHS5O!tj'!#IK%!xH%P!#IC55Qf0Q1n!wD+p+01`O3S5R!yl%!#=7,!#>]~!#>]F!xo~!xo\!#Gl~!#Gl]jO2O3S5SQ4YQ!#GF,!#G'$5T!z=I5S!z=$!#F\P!#FT$!#FQ=jO2S5U!#FQ-5V!#6w+!sD$W!#FP?f0Q1mQ1h!zq24S5X!t]$!#FP~!#FPX!#]c'5MO2S5Y!#F?:!{6~!{6HQ4hQ!#U36aO!x]%!vx~!vxSS5Z!v^~!v^\vQ!#N,9a!#N,~!#N,aQ4{Q!#M{%_O2O1S5[O2S5\!ze%S5]!w06!v^$!#B0%!#5S2!#KgD!#GzWb!#DA&lO3S5^!#;a/!#4wF!#EK'O7S5_!#5Y'!tZW!#5p%!t`+XO3S5`!#IdH!s[%`Q4sO3S5a!#I,1!#6cGF!w?&!#F0$5Ff0!#E}%U!#E}$S5b!sB'WQ1Jf2!#Er%!#r?&JQ5c!#En%d!sX%!#EV4f0!#s?,!#4n%fz!~g0G!s+$H!s+$Ii2L!#E4$!sH%L!#Gu&kQ3H!tl&\!#l,,S5eO2e!tt'Y!sK%!s:$O?Q2MQ3`!#64+2NQ5LO4e!s>62OQ2PQ3^O1S5f!#E%,O4eg03<7S5g!#Eb'2X!$e<%2^!$^i$Q2`!~8$!#me$HQ3_fg!#3[~!#3[Z!|m3!#U`$!|r,!z,@o!yw$o!zZ+!ys9!wq$PQ1PO2f0!xQ-!#4W~!#4WO4{Q2[O1!tp$eS5h!#J+~!#J+~!#J+d!#Cp02W!#Cp$i!#C'P!#J<0!#BZ$2WO2S5!#la7Q!#J+~!#J+~!#J+~!#J+n!#HaJ!#94%ig03=LS5k!~A'!xz%^!$/u$S5l!#I/e!#Hd&Q5jg03=oS5mQ1P!t3$S5nO2S5o!#Hu?Q!#H]~!#H]Y5ZQ!#@\+f!%5F15pQ1|!$#=+25!$#=15q!z+C!$'9$3O2S5r!$'9,3!$'9+4!sz3s!$'603!$%h35t!$'60!sh/!sF$u!{LAQ!#C&[!#AYa!zB$!#AKI!#A=$!#4s+!#A=P!#@|+oQ!#@r&5dQ5j!#@hLp!$>5$S5v!t4$8!z&ei2M!#xS%!s7%Mi2N!s7%6!#<O$Ni2O!s7&!#`/$O!#b`'Q2XQ5nO2!#Aq-2XO2O2eO@!$xh$Q3`!#@_7Q5f!$x@$eQ!#A1-!%#G&!$~p&Q2i!#A12fQ!#<D~!#<D~!#<Duc!#<D$w!#<DecO2S5x!#<D~!#<D~!#<D~!#<D~!#<DVwQ!#<?2h!#<?&y!#<?oxQ!#<:%hO2S5zO2S5{!#<:~!#<:~!yF$5pQ!#;dC5rQ5sQ5tQ!#:P~!#:P_y!#:PTw!#:Pb{!#:P/x!#:P8Q!#:5l!s+$M!s+$N!s+$!#9l-dQ5z!#9l1d!#9l4!#9B5!#9l9!%82$nQ!%7L&Q2q!#9l2e!#Sw~!#Sw~!#Sw;!#kG$rO2S5|!y:$|!#T&Fr!sY$!#T&~!#T&`nO1S5}!ts$e!#>d~!#>d~!#>dsk!#>d$~!#>dekO2S60!#>d~!#>d~!#>d~!#>d~!#>dV~!#>d%5|!xu'p!#>d%61!#>dn60Q5mQ1r!t-$S62O2S63!#>d~!#>d~!#>d~!#>d~!#>d4!xS%!#>dP~!#>da63!#>d-60!#>d~!#>dDlQ62!#>d1l!#>d4!#>:5!#>d,2s!#>g+P!%N3JQ2!~Z$S!#>}'!$c[6OO2S64O2S65fef0O1!#4[hM!#4[5P!#4[5S!#4[5V!#?Gv!%x=&S66Q4aQ66!#?LF!v}&!sc+!#?V6S6!$St$!#?Y~!#?YG!$Fx%!t}-S68e!#3Rv!$1;r5NQ4_!$Ay,!$6vJ!$/Y'!#>Y$!$YQ&Q!$6w6f0Q27!|H+p+01U!#wC/!~^s!w=y!uh'!#7oV!$5>:q!$5X`5?O3S69!$5P1!$Up85O6!$GR0!t0IkQ1=Q66!t9$O3S6:!#>v/S6;!#8uH!#?#-S6<!vm01@f2!$65,f!|L$=!$64$!$z|%!$61%5m!|o'!$6M%6>!#?L8F!#?R-S6?f0Q26Q1|!%y},!zL0!$_m$!zL~!#7z~!#7zT!$5Q8b!$5Q<S6@!uh-!#I7~!#I7y!v^q!$5Q;b!$5Q<S6A!uY-!#:D~!#:D7!$5T165!$\Q%6!$un%6Ce!#Fy}!#6368Q1=Q59f1!$[J%3O2S6DO4!$6O|!$ZH%E!#=9'EQ4lO3Q!$K?/6F!#G{A9Q4aQ6E!#GN'!#Hq`:!#T[+6E!$6\$6G!#I#G!s[&GQ4s!u:2O7S6H!#7>Hi2P4__x3!s4$PS6I!ww,!$Uz'2Q1bO2!$6w&6=!#6z$!#If&>Q5G!#H+%H!$6_:!s+$PS6J!#t~/!#716C!|O0!#J7{!#I<'!#9H+!&+',!#JP,6!&3D-O2eO@i2Q3Hwn!vO$QQ!%qE&!%-?%PQ3IQ65O3S6K!#JIM!%qQ$!#4-$!%1<$Rp!#J>&Lp+01QO!%m0$!%qd'eQ3c!%LA$!sE%1!s3$!tX$6K!%qgJf0O2S6MO!#=-$2g03>LS6!&:Y-BO!s<$lS6O!%3W%!sB/3S6PQ2rQ6PO1S6QO2Q6OQ6PQ6Q!v30!%1L$eO3S6R!tiK!uO&S!uj%f0Q6PQ3c!tO$B!sE$!t--S!%2T;RO2O2O3S6S!tF<f0!t?0U!t?%i2R1z!v4$Rg03?LS6T!t>,R!t><Q!#?{$UO3S6V!ua=!t?/T!#48$WO6!ux+f0O6i2S2E!$&6$Sf0O1Q6Q!#Q<+!vdG6WQ3HQ6Uff!#</hO!#</5R!#</5U!#</5XQ2@Q!#Ni~!#NiG68eS6X!v+~!v+O!#?5-5OQ!$]0$v!yc0b!$Q@~!$Q@X!v[~!v[[6<Q6?f0Q1uQ1p!#4L,!vg0!#IU-!vg~!vg~!vg~!vg&!#J39d!$X^~!$X^Y6Y!v^~!v^\!#J3;d!$X^~!$X^k6U!#J0&Z!$X[%6[!#J0w6IQ!#D71!}k7G!#D7~!#D7,!#<7&!#D7-!&JP'!#D7-!&4u+!#D7%!#=3+i2T1si2U1ei2V1nn200112T00021112U1112Vi2W2s!#cJ$WQ2vQ3]O1fIO6!#hV+!#AQLQ2w!$U_$6\!#ht&!#D=%zp!#D=6!&5n<!sU'!#D4+Q6N!s>&P!#D0%Q!#D'+!s>/3S6]Q2rQ6]O1!sK5Q!sK+^!sK$^O1!t_'R!t_CR!ua,!uF$!#D4+!t0/R!t0+_!#DI56S!t4<!#Cy+!t+$!#Cy%!#Ct$Q!#Co$6V!tr=!sb/!#CD%`O6!tc&S!#CE$!#C?,2rQ6_O1!#CD/!uuASO1Q6`!#CE%eQ!#@B~!#@Bdz!uD+p!$j\~!$j\\!v[~!v[Z!#d'$!s%/Q!#S{+!#X}'!%641!%6v'7Q!%6`$!%5t1!#YN2!s+-!#YU$6O2S6af4!#qx&O4f2!sA&5O2S6bO4f1Q!#YwF!#i%:!#hF88O6!#i[`6EO3!#iXG9O6S6c!%2/^!$/}BY!#\1&5!%5p'!t[;:O6O7S6d!tY~!tY$29!tYD;O6S6e!v4zb!s+,5D!#x?+5<O1S6fO2S6gO3!%7^2!%9m&S6hO2S6iO3S6jQ4!%;R'4O2S6k!uMB<O6S6l!uM]!s|9=O6!$%^A?!#a6:6;!%6p$!%6tD!#oz,Pi2X4__x4!s4$Xi2Y4__x!sN%Yi2Z4__x!sV%Z!s+$!#pR%i2[4__p!#`F$[i2\4__p!sj%\i2]4__p!sj%]i2^4__p!sj%^!#4&G1@f6!#qG-2O!&lE$f7O!%8#/6O2S6mf9!s:%6mf;O!%84+Q1JQ5CQ6fO2Q!xU%nf6O2f=!sJ$f?Q1Af5f6!#r>,5!#r>-!s?%!#r;/!s+;!#bE1!s+$X!s+$Y!s+$Z!#rk-!s+$[!s+$\!s+$]!s+$^f0!#zg$!#<r%kO1O2Q1\Q1fQ1nQ1yQ1x!%_O,!#F9'!%cJ'!&]q'!se'!#;^0p+01cp+01dp+01ep+01gO!#:p$!#;r~!#;rR6YQ!#Ilx!z0C=!%JE834!%JE+!%JB$[O2Q!%J=7!#;G=6af4!#;1%7O2O4f2!#;K,!sW'6bf3!s=,!#nEEE!#6+T5?g03@YQ4X!#3D&6!#4lB!#mk9!#ndB!#<++k!#m3$!#4_6!#:1q!#7e&2b!#:1+6c!t>E!#;k~!um+Q!#;Hz!#:W/F!up-l!w0~!%J4NaQ!#<9'!#:K-H!#:K+!#:OP!#:G$!#:?$!#:7$i2_4__x!#:9$_!#:E-!#:=$!#:5$!~aE1WQ1=!%e#$3Q!%Iq&!#t6+3!#t6$1!$+?+f4!$+Q+!$3O&8O2!#:0&!#:D$8O2!#:7&6m!#9u%Q1AQ6nf9O2f?!sc/7!t&$f7f9O!%LU/7!#:9-8!sB%Jf9!%,B$6o!t`'Q6oQ1c!#;o&!#:WC!#:cT_!#:i:f0!#:K+!$6&,!#:Q,!#:H4^!#:Q/b!#:Q,f?p!%MI&Wp+01Zp+01[p+01\p+01^O!#9\$!#Z:~1!'-_,!#Z:-!#S$&!#Z;3!sS&!#Z;3!#Z+8!t:$WQ2z!#Y~$E!#Y~/!#TM<Q2y!#Yo%p!#U`,Q!#Y}/1=Q3:p!#XQ&=Q1@!&e1$Q6KQ3H!#s<1Q3EQ6L!sd$5S6q!sS01!&Z?-cO2S6rQ2nf0O5!sM=YO2S6sQ34Q3@!t#%5S6t!sV=HQ12Q2bO1S6uO1S6vO2S6w!ts'!v#'3=!ts+!sq@7O1S6xO2S6yQ2nQ3>!tQ&!s[?2\O1S6zO2S6{!u-$A!s[F12Q!t~%|O1S6}O2S6~Q34g03A@S70Q3B!sk%!smC`O1S71O2S72!uj$!%6r&5S73!s_<2;O2S74Q34!'/}'O5S7!u\AfO1S76O2S77!s_$>!s_,8!s_@]O1S79O2S7:!s_$?!s_,;!vAC|O1O1S7<O2S7=!v{$D!y''7>!s`93!v+$?!x,$C!sS&O!&@V%O2S7@O2S7AO2S7BO2S7C!s@'!}#$R!{f'=!{f1!{?2!{-$!|3&R!t\%D!sM$!zg1!zF4f0!z@$!tC;>!tC7!t$I!u$&R!}?&7E!sU1y!}-'7B!v&,!tK1@!tK=!sn,sQ34!}v'!t27!u:&!v2&F!t=>A!t=K!th&!sy&G!tH,7F!sS1{!tj'7A!tC,!tE3B!tE=!t&C!u&&!tW&H!sG1~Q34Q70f0!}h$7@!tP/!tR3C!tRO!t7:!u@&!'$I$5S7I!sR$!~Q$!}~%!}K%!|p%!|9/!|$$f0!{z/!tz?D!tzU!tZA!tW,=!wv'!tj1!v>&!w,&J!tuGp+01N!#:HC!}3&!u6p!v?&!t{$Q!t{;S7K!t~+!sh'p+01O!#<<7!w7&!#:I/!sT%!#3|-Q!#8h/!sF&!|=-!sF8!#3;9!t<:!~--!st8!{z-!sF8!zh1Q!#:k1!sK%!#:T2!sE3!#:B1!sE3!#:$1!sE3!#9f1!sE3!x/-!u7%!sC/!zI-!sC$!xI9Q!z0564O5Q7KO2fa!sw,Q!xY<S!wC6R!xY0T!u24R!xY0!sF8!xY:T!t<9!xY-!st8!xY-!sF8!xY1T!xY6R!xYAR!xYAR!xYAR!xYAR!xY0T!xY1R!xY0T!xYFp+01S!wh0U!tA4S!wh0!sF8!wh:U!wh6S!wh0!st8!wh-!sF8!wh1U!wh6S!whAS!whAS!whAS!whAS!wh0U!wh1S!wh0U!wh;!sw+!$@3%T!$@3;SO2S7LO2O3S7!%s}$4Q7L!ta-Q7M!xN0V!u#0!sD$!xL-!sD6!xJ:V!#KH27M!xH0!sp6!xF-!sD6!xD1V!#JN27M!xB=!sC$!x@;!sC$!x>;!sC$!x<;!sC$!x:-V!x:,!sA$!x8-V!x8;O2O2f0!xo,U!wS0W!yT4V!wU0X!sF7!wW:X!|{6V!wY0!st8!w[-!sF8!w]1X!|{6V!|{AV!|{AV!|{AV!|{AV!wg0X!wg,!sC&!wi-XO!|{Cp+01W!wF0Y!t?4W!wF<Y!wF6W!wF0!st8!wF-!sF8!wF1Y!wF6W!wFAW!wFAW!wFAW!wFAW!wF0Y!wF1W!wF0Y!wF9!su+!#5A%X!#5A;WO2S7N!#5A$!#EE&7N!t_-Q7!#E-0Z!t}0!sD$!xJ-!sD6!xH:Z!#5A3!#E$0!sp6!xD-!sD6!xB1Z!#5A3!#Dz=!sC$!#5A<!#Dv=!sC$!#5A<!#Dr0Z!x8,!sA$!x6-ZO!#5AIY!w50[!yR4Z!w7<\!|Y6Z!w90\!st7!w;-!sF8!w=1\!|Y6Z!|YAZ!|YAZ!|YAZ!|YAZ!wG0\!wG,!sC&!wI-\O!|YAp+01[!v|<]!v|6[!v|0]!tk4[!v|0!sF8!v|1]!v|6[!v|A[!v|A[!v|A[!v|A[!v|0]!v|1[!v|0]!v|7!ss+!#4U%\!#4U;[O2S7P!#4U$!#MA&7P!t]-Q7Q!#4U/^!t{0!sD$!|F-!sD6!xF:^!#4U3Q!xD0!sp6!xB-!sD6!x@1^!#4U3Q!#4U>Q!#4U>Q!#4U>Q!#4U>Q!x60^!x6,!sA$!x4-^O!#4UI]!vo<_!|76^!vq0`!y~4^!vs0!sF8!vu1`!|76^!|7A^!|7A^!|7A^!|7A^!w#0`!w#,!sC&!w%-`O!|7?!v`$!vL0a!t;4_!vL0!sF8!vL1a!vL6_!vLA_!vLA_!vLA_!vLA_!vL0a!vL1_!vL0a!vL5!sq+!#3[%`!#3[;_O2S7R!#3[$S!#3[&R!|$0!#Tu0b!ty0!sD$!#3[,!sD6!{j:b!#3[3!#To0!sp6!x@-!sD6!x>1b!#3[3!#Ti=!sC$!#3[<!#Te=!sC$!#3[<!#Ta0b!x4,!sA$!x2-bO!#3[Ia!vC0c!yN4b!vE0d!sF7!vG1d!{_6b!{_Ab!{_Ab!{_Ab!{_Ab!vQ0d!vQ,!sC&!vS-dO!{_=!v<$!v&0e!t94c!v&3e!v&6c!v&Ac!v&Ac!v&Ac!v&Ac!v&0e!v&1c!v&0e!v&3!zD,!~a%d!~a<cO2S7T!~a%U!~a'T!{-0!#V[0f!tw0!sD$!~a-!sD6!~a:f!~a4U!{D0!sp6!x>-!sD6!x<1f!~a4U!~a?U!~a?U!~a?U!~a?U!x20f!x2,!sA$!x0-fO!~aJe!u}0g!yL4f!v#3h!{=6f!{=Af!{=Af!{=Af!{=Af!v10h!v1,!sC&!v3-hO!{=;!ur$!u`3i!u`6g!u`Ag!u`Ag!u`Ag!u`Ag!u`0i!u`1g!u`0i!u`1!yX,!}u%h!}u<gO2S7V!}u%W!}u'V!zB0W!}u0j!tu0!sD$!}u-!sD6!}u:j!}u4!#]+0!sp6!zv-!sD6!x:1j!}u4!#\~=!sC$!}u=!#\z=!sC$!}u=!#\v0j!x0,!sA$!x--jO!}uJi!u_3k!zs6j!zsAj!zsAj!zsAj!zsAj!ui0lO!zs0j!uk0lO!zs9!uM$!u9Ak!u9Ak!u9Ak!u9Ak!u90m!u91k!u90m!u9/!xg,!}+%l!}+<kO2S7X!}+%Y!}+'X!yQ0Y!}+0n!yo2!#][0!sD6!}+:n!}+4Y!}+0!sp6!}+-!sD6!zK1n!}+4Y!}+?Y!}+?Y!}+?Y!}+?Y!x-0n!x-,!sA$!x+-nO!}+Jm!zLAn!zLAn!zLAn!zLAn!uD/20O!zL0n!uF/!sC%O!|]7o!tpAo!tpAo!tpAo!tp01!tp1o!tp01!tp,!ww,!|<$20!|<<oO2S7Z!|<%[!|<'Z!xa0[!|</22!y#2[!|</!sD7!|<9!sP$2!sR3!|<,!sp7!|<,!sD7!|<0!+>^$!sI2!|<>!#bg=!sC$!|<=!#bc=!sC$!x+-2!x+,!sA$!x&-2O!|<I21!z'@22!z'@22!z'@22!t}04!z'022!u#04!z'6p+023!tOA3!tOA3!tO05!tO13!tO05!tO'!w5,!{R%4!{R;23O2S7\!{R%]!{R'\!ww0]!{R06!x=2]!{R0!sD6!{R:6!{R4]!{R0!sp6!{R-!sD6!{R16!{R4]!{R?]!{R?]!{R?]!{R?]!x&06!x&,!sA$!x$-6O!{RJ5!ybA6!ybA6!t^08!yb16!t`08!yb4p+027!t-A7!t-09!t-17!t-0!sC$!zh58!zh<7O2S7^!zh%_!zh'^!w50_!zh0:!wS2_!zh0!sD6!zh::!zh4!#fN/!sp7!zh-!sD6!zh1:!zh4!#fH=!sC$!zh=!#fD=!sC$!zh=!#f@/!u'&!sA,!w~-:O!zhJ9!yAA:!t?0<!yA1:!tA0<!yA2p+02;!se0=!se1;!se0=!ua1!y~%<!y~<;O2S7`!y~%a!y~'`!vK0a!y~0>!vi2a!y~0!sD6!y~:>!y~4!#dm/!sp7!y~-!sD6!y~1>!y~4a!y~?a!y~?a!y~?a!y~?a!w~0>!y~/a!w|0>!y~K=!sx0?!xx1>!sz0@O1O5g03BUS7b!x}0?!x}<>O2S7cO2S7dO3S7e!y$'c!uM0e!y$0AO1O5S7f!sG1!y'-!sG&g!sG1!y-:AO1O2S7hO5S7i!sX1!y4-!sy&j!sG1!y7-!sG&k!sG1!y:1AO1O1S7lO5S7m!sO0!y@3S7n!sF1!yC2S7o!sF1!yF2S7p!sF1!yI2S7q!sF1!xR-!u@&r!sD-!xS-!sD&sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2g03C!yQ'?!xX+!%;tg2<!%;t42?!%;t42B!%;t42E!%QOH2QO3S7~!$o-,!%QR~!%QRL80!va~!va\!%QR:2QO4S8!&_z$!vd~!vdU2!%QX/34O1S83!%2o%eO7Q7bQ7fQ7}g03DCS84!{/+!#4J1Q3HQ7dfY!w[~!w[Z!&I>~!&I>7sO3S85!%#0&!&I6\1cO2S86!&I67!}G~!}GZ!xg~!xg]!xj]!'_zO85Q5|O3S87Q!&H{d!'_3'86Q1r!%=22!&Hm2!#3Z~!#3ZX!%'h&rQ5}O2S88!'?@%80Q!#3t1!%^N$7d!%^N%89!%^N%8:!#8%~!#8%Y!y]A!&#yV!yD&c!%3gG!'fb$!#3]+7!yqAQ1!&#>+!'Fb%cO2S8;!yi%!s8%BO2S8<O!w['8<!sK&=Q8;O!%0f$126!%ax,O1S8!xr%!z-~!z-U!u^$88!%-d'89Q6rO2O2eO=Q7bQ7gQ7|Q!#:Z-!#G]0!#:Z%U!#:Z~!#:Z~!#:Zm!%PM$YO2O3S8?!#:beYO2S8@!#:b~!#:b~!#:b~!#:b~!#:bV?!#@H%A!#:bo@!+7%$!#:b~!#:b}sQ83O2S8B!#:b,!#:;~!#:;~!#:;QA!#:;T?!#:;\YO2S8C!yB%!#:1&8=Q8C!#9~+Q!#9q~!#9q`B!#9q/s!#9q-iQ7{!#9q/wQ34Q7h!#9j%Q!#9j~!#9j~!#9jr6v!#9j$D!#9jd6vO2S8E!#9j~!#9j~!#9j~!#9j~!#9jVD!#9j%F!#9joE!#9j~!#9j~Q1JQ6w!#9j%G!#9j~!#9j~!#9j\F!#9jTD!#9j[!#3,$H!#9j4H!#9j~!#9jkG!#9j/w!#9j-jQ7z!#9j/!#lA0!#9q%M!#9q~!#9q~!#9qsx!#9q$I!#9qexO2S8J!#9q~!#9q~!#9q~!#9q~!#9qVI!#`A%K!#9qoJ!#`A~!#`A~Q1JQ6y!#`A%L!#9q~!#9q~!#9q\K!#9qTI!#9q\xO2S8M!yB%!#9q-M!#9q~!#9qkL!#9q/y!#9q-kQ7y!#9q/!#~k0!#9q%I!#9q~!#9q~!#9qsz!#9q$N!#9qezO2S8O!#9q~!#9q~!#9q~!#9q~!#9qVN!#Ld%P!#9qoO!#Ld~!#Ld~Q1JQ6{!#Ld%Q!#9q~!#9q~!#9q\P!#9qTN!#9q\zO2S8R!#Ld4R!#9q~!#9qkQ!#9q/{!#9q-mQ7x!#9q/!$9=$l!#9j%E!#9j~!#9j~!#9js}!#9j$S!#9je}O2S8T!#9j~!#9j~!#9j~!#9j~!#9jVS!#9j%U!#9joT!#9j~!#9j~Q1JQ6~!#9j%V!#9j~!#9j~!#9j\U!#9jTS!#9j\}O2S8W!#9j4W!#9j~!#9jkV!#9j/~!#9j-nQ7w!#9j-!$KX0!#9p%A!#9p~!#9p~!#9pr71!#9p$X!#9pd71O2S8Y!#9p~!#9p~!#9p~!#9p~!#9pVX!#9p%Z!#9poY!#9p~!#9p~Q1JQ72!#9p%[!#9p~!#9p~!#9p\Z!#9pTX!#9p[!#3,$\!#9p4\!#9p~!#9pk[!#9p-72!#9p-oQ7v!#9p/!$^&/!#9p%=!#9p~!#9p~!#9pr2;O2S8]O3S8^!#9sd!st%_!#9s~!#9s~!#9s~!#9s~!#9sV^!#9s%`!#9so_!#9s~!#9s~Q1JQ74!#9s%a!#9s~!#9s~!#9s\`!#9sT^!#9s[!#3,$b!#9s4b!#9s~!#9ska!#9s/4!#9s-pQ7u!#9s/!$pW/!#9s%9!#Le~!#Le~!#Les6O2S8cO3S8d!#Lhe!st$e!#9s~!#9s~!#9s~!#9s~!#9sVd!#9s%f!#9soe!#9s~!#9s~Q1JQ77!#9s%g!#9s~!#9s~!#9s\f!#9sTd!#Lh\6O2S8h!#9s4h!#9s~!#9skg!#9s/7!#9s-qQ7t!#9s/!%'+/!#9s%5!#9s~!#9s~!#9ss9!#_Z$!+pZe79O2S8j!#9p~!#9p~!#9p~!#9p~!#9pVi!#9p%k!#9poj!#9p~!#9p~Q1JQ7:!#9p%l!#9p~!#9p~!#9p\k!#9pTi!#9p\9O2S8m!#9p4m!#9p~!#9pkl!#9p/:!#9p-rQ7s!#9p/!%=V0!#9q%1!#9q~!#9q~!#9qs<O2S8nO3S8o!#9te!st$p!#9t~!#9t~!#9t~!#9t~!#9tVo!#9t%q!#9top!#9t~!#9t~Q1JQ7=!#9t%r!#9t~!#9t~!#9t\q!#9tTo!#9t\<O2S8s!#9t4s!#9t~!#9tkr!#9t/=!#9t&!#9k-!%O}0!#9k%0!#9k~!#9k~!#9kr31O2S8tO3S8u!#9kd!st%v!#9k~!#9k~!#9k~!#9k~!#9kVu!$ef%w!#9kov!$ef~!$ef~Q1JQ7?!$ef%x!#9k~!#9k~!#9k\w!#9kTu!#9k[!#3,$y!$ef4y!#9k~!#9kkx!#9k/?!#9k%O4!s$9i2`3Z88!v&$`i2a3Z9!|U%a!-My$n200100001012!s/$00i2b1H!sK$bi2c3Z8!+@@$c!sX+1!sX3!sS'd3Z7!'8c$d!sSEe3Z6!'j:$e!sSEf3Z5!u/%f!sSEg3Z4!ui%g!sSEh3Z4!s3%h!sSEi3Z3!uW%i!sSEj3Z2!uW%j!sSEk3Z1!uW%k!sSEl2Z!uV%l!sREm2Z!s2%m!sR=Q3E!'Sx$0O6Q3D!s2%1O6Q3C!s2%5O6Q3B!s2%9O6Q3A!s2%=O6Q3@!s2%AO6Q3>!s2%MO6Q3=!s2%QO6Q3:!s2%UO6Q!/<U$Q3`Q3]O3e!s6-6\O3eg03EWp!/Ik%p!'?8'_f`!+wq~!+wqZ!+W\Zg03G3S8zQ1=Q!s+%5?Q6gO3S8{Q6iO3S8|!#;s%6g!s7&}!+Ug1!t5BmQ4aQ8|!#5~+!#=7&!u'X!#6t${!tI'!sjW!'c}$!#85+!sj;!'{7[8{Q8]!vC&!#9CN!sd,cO3!vN,!tnxt!tn`n!tn~!tn$!+^x'!tnX!+#7112Q!'O3%1O1S8~O2!u5/!tva!t8'2gO1S90O2!u-rEQ!/Q#&!u3$91!u30!s$-!#F2F!,oU01JQ2EQ2Ef1Q6fO2S9!'|y%93Q1JQ6f!s4&4!+`++4wQ9!'jo%!sh$4yQ2Ef2!se&5!s>'f2Q4j!s3&!'~-&95!-^p$!s?%!sa$!s<%76O2!sy+!sT-31!sT8<!sT91b!sT7!xY$!&6x%!sQ+90!sQ7!vw$!s$0!#I13Ff0!'jG,!%u}+1J!+yf~!w1&5\!/fT/!w8%6!wP+!s?+!#Bs$!v;/6!w?%!#C4&5\!s<&!w?96!#En$97!sW6!wB86!-=:$98!sW5!wE66!wE%!sQ4!wE5eg03G!/N>$3HQ5[O3eO9Q!/RH$Q3`O2eQ1IQ1]!#X5'1PQ97Q34Q35p!'YN%3HQ65f`!#L'6!#Kw$!#=A-!#L'A!+rCP3nf=!-aX/99Q4Df>!-aL$9:!#LC$!+r[3!#RV\!'z:\!#=]+_O7S9;!#Y>T!#>w$4[!#>w$9<Q8tO3S9=!#SUP!uq%!'v|'!-^L&9>Q!#YR&Q92!z\&?!#S`6!'u<%M!}O,cO3S9!}:%!#MX:!}@%C!s8-!#Yh~!#Yh;!zM~Q2@Q!z<$Q!z5?!z8t!-<,Y[!-;o79A!#ZuN9=!#mb$9BQ!#Zud!-;}+f0!-;r-9C!#5&&?Q1cO2S9D!#[8?f0Q1[!{B%!-t4/!zm04S9E!ta$!zm~!zmT!u]&!$<3%9F!#[^%!{+~!{+EQ!,+a%!v-~!v-;S9G!ur~!urHA!tp-!xz~!xz66CeS9H!#RZ<!u|4!#RZ~!#RZa!#:V%9<!#R6$9IQ!#R9&!+5VJ^Q4aQ9!%Gy+S9J!#R<_!#4_$!,M%O!#<T+!#Iy_0!+Gq,9KQ94!+5a+5FQ9K!#5I$!-9B&9D!,M]-9?!#GU<!+#Y'!#5=,KO3S9!#Fb$!#GX~9F!#E='6BQ9!$CU'!&Fj$6KQ32!#D\/O5ei2n5Csp_o!so$n!&LG&`!sQ+Q6p!sO$!#EQ58!sH$8p!#EQ/_!#>&~!#>&[!#>#X!#DHV9<!-DS$9!%JJW!#D%1!#K-$!%JK8!#Cl~!#Cl~!#Cl~!#Cln!#B_Q!%JK%9!%JKf!#BG+!%JK$S9Q!#vY@!#Ay~!#Ay`8!#Ay%R!#Ay%9GQ!#<;~!#<;U!#:_bP!#:_TN!#:_X!#:'+Q!#:'/O!#:'8Q!#9h~!#9h&R!#9h/8!#9h47!#8s/O5e!sf$!#9_-!sH&!#9_&g03HoS9Sp!+m<$GQ2!/KG$_f]O6Q39Q3!0%@'eQ!sM'!#<d+b!sS&\!sS+!sB-!sY0!%8L&1j!sY&[!sY,!sB,!sY0!&_C&!+Ij'!s_%Z!s_,!sH3O3eQ2s!sh&P!0%B4Q3IQ65fZf0O1!+u=%Q!0%p$Q!,@@/!0%q1eODi2o3F1!/5r$oi2p3F1!#st$p!#yV10!#tH4q2F9!s2$q!sREr2F!#uH$r!sREs2F!#4{$s!sREt2F!uf%t!#ut1!sR6u2F!{w%u!sREv2F!#xI$v!sREw2F!+fp$w!sREx2F!#]p$x!sREy2F!w_%y!sR?2!sR$z6Mmap_W!s6$zi2{!s6%P!s6${i2|!s6%S!s6$|i2}!s6%Z!s6$}i2~!s6%!/<P$~i306MleftcpB2130i315Mou!s5&1i323Mfr!s3$2i333Mzs!s3$3i344Mout!s4$4i354Minp!s4$5i364Mwin!s4$6i376Mcode!s`%7i385Mwork!s5$8i395Mlen!sD%9i3:3Ms!tM%:i3;4Mrod!s4$;i3<3CSb!s3$<i3=5Csp47!s5$=i3>3CP!v3$3>i3?3CI!s3%?i3@3CI!v=$3@i3A3CS!s@%Ai3B3CS!s@%Bi3C3CSI!s3$Ci3D3CZ!sM%Di3E3CZO!s3$Ei3F3CZ!sM%Fi3G3CZ!w0$3Gi3H3Cf!sZ%Hi3I3Cf!t%%Ii3J3Cf!sZ%Ji3K3Cf!sZ%Ki3L3Cf!wa$3Li3M3Co!sg%Mi3N3Co!sg%Ni3O3Co!sg%Oi3P3Co!sg%Pi3Q3Co!sg%Qi3R7Cnofas!w\%Ri3S6Chook!vz%Si3T5CTOT!yb$3Ti3U6Cflush!s6$Ui3V3CWB!s3$Vi3W3CP!sP%Wi3X3CI!s3%Xi3Y2C!tN%Yi3Z3CZ!tu%Zi3[3Cs!xr%[i3\4Cre!tX%\i3]4HputpB013]i3^2HM!s2$^i3_1m!s1$_i3`1!s<%`i3a1r!s1$ai3b1c!s1$b!|1$To").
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
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6_TOP in CoZ. unfold ROD6_LO, ROD6_HI in Hx. clear - Hx CoZ CZP. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other s6u_segs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZW. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZI. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZO. cbn. lia.
    - unfold izs6 in *. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      apply cell_write_same; [lia | cbn; lia].
    - apply (iframe6_other v C); [exact Mfr | lia | cbn; lia | unfold iframe6_ok, INF_FRAME; unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Mleftc |- *; apply (cell_write_other _ _ _ _ _ _ _ Mleftc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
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
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6_TOP in CoZ. unfold ROD6_LO, ROD6_HI in Hx. clear - Hx CoZ CZP. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other s6u_segs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZW. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZI. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZO. cbn. lia.
    - unfold izs6 in *. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      apply cell_write_same; [lia | cbn; lia].
    - apply (iframe6_other v C); [exact Mfr | lia | cbn; lia | unfold iframe6_ok, INF_FRAME; unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Mleftc |- *; apply (cell_write_other _ _ _ _ _ _ _ Mleftc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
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
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6_TOP in CoZ. unfold ROD6_LO, ROD6_HI in Hx. clear - Hx CoZ CZP. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other s6u_segs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZW. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZI. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZO. cbn. lia.
    - unfold izs6 in *. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6, ?F7, ?F8, ?F9, ?F10, ?F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      apply cell_write_same; [lia | cbn; lia].
    - apply (iframe6_other v C); [exact Mfr | lia | cbn; lia | unfold iframe6_ok, INF_FRAME; unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Mleftc |- *; apply (cell_write_other _ _ _ _ _ _ _ Mleftc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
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
      apply (is6_upd_hold_h _ (cv_S v) _ s hd (lm_sc _ _ _ H4)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    eapply (LMEM_store_scalar v C _ _ r _ _ 104 _ H5); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
    apply (is6_upd_bits_h _ (cv_S v) _ _ bi (lm_sc _ _ _ H5)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
  Qed.
End Restore.
End FXG.
