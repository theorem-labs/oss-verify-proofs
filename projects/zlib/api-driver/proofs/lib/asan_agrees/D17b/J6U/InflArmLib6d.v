(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflArmLib6d () := KReplay.lz_vm "#$dgI:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!vAX4D17b3J6U8InflCtx64LMEM00K!w5r2iw01!uW25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wF>Z01C!txr6ir_putC!vkg5cv_NO!sqh6ic_retC8!srT5Hoare6ret_ok!sfV8PropExec4getr!v6lR0K!}1D1!|FG1!y6@!}1-!z3-4True01C!tP@4BvWf!ufiic_sp!{J<3add!t6h8IMG6_TOP!sth9INF_FRAME!suh;INF_SCRATCH!y\l!vt>2lt!w8=pow!#4<72eq!#4;=6modulo!y&lZP!v#l!sqj4ic_S!spicv!spj5ic_I0!vHl!sqnNI!uWlP!tdm!sqkic_WB!tdl!sqoN!}r9or0!uqi8ic_flush!sticv!stn7ic_TOT!u_i7cv!ssm8ic_hooks!xWlfa!sqm!#=`h6cv_opq!srh9ic_nofastI!#@2<!wai6ic_o_Z!srioffimg!tfnS!srnI!srnP!srnW!~[ld_fZC9!ssT2E16SymAux3se!#Eb=sub!tyoS!ssoI!ssoP!sso!xMoZ!vRoZ!vRoZO!sso!vRoS!u]oS!y1oS!u]oI!thoI!thoP!ssmsp47!ssh9ic_Sbelow!suh6lm_ro!#TXdRod6:rod6_clea!#YHilm_sc!sq_3IS6;is6_scalarsK!#9YT3J6S8ISLayout7is_ptrs!#`0t9iset_head!t$s3w_!#F;lh!#Zrh7lm_lens!#>1YMemRel5cell!uQ]D6U6Segs6u8s6u_segsK!#h{:3nat!#_\3!sE2!y%g6ZIface7arr_get!xys7is!w=%!x2kwork!tsw!s~Z!ts58lm_codes!tts8is!t#\!#7+8winC!#mb7not!#3tu_wind!#9;i5lm_in!w%uc_in!#nuX!#5hBc!w}lo!tnxr!x`uc_outbuf!x`lz!{bi4izs6!tclf!#?ah7iframe6!#6$koutc!#;4_4cell!y+s6ir!{#Z!#6i8leftc!tss7ir!t#$!ttlmap_f!wS`6mapped!t`pZ!stpS!stpP!stpWC;!st]!y1$ArmLib6d3FXGCicset_next_in_fact!#>+s;ic_avail!#;,u=!u60!u0w!t%$!#:Fu<!v4+!t'i!#F|%3arr!u}wtota!x/w<!t&+!w&v6ic_msg!u&wdata_type!t's8ic_adle!x4t:!{3'in!$1jU7CatExec6wbyte!#Q2Y:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tO$K!#6Rf!$:9$1!#7FcRod67ROD6_LO!$2`@;bv_unsigned!tEnHI!#Ll78eq_ind_rK!$>GB2!#=h_=!y'%_insideC4!#m`%9micromega9SatDivModCZ_mod_nonneg!s,&!#n9;>pow_pos!sNC:pow!sJ&K!$1::1!$AC;:comparison!$1`=7!sL%e!vi<4list01I!ut5:ZM!s1';!s|%!w#$!$B\-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#^<<!v>%!uvG3!t\I3!t\E3!x;<8B!t<&!sH6!{+-CZ!sT$Checker_sou!xp?bool!$Lb-!sF81!t@A=!t@0!sR6!{`&4find!uxE7!$=#<of_natC!#6/;length!~dB2K!uD@!~d02!xFD5Psatz06!sOK!tLO!z87!#3L+3!sD@!ztG6!sJF7!$-l75False00!#:8_Bfields_write_othe!#X1_3IS6:is6_lay!#UQa3IS68is6_vals!sohSIZE!socA!uS,_within!wE`Acell!wD0!}RE5!$,`<mul!}o=eq_dec!ya26Specif7sum!#45$!$/N_9!uE%nil!#72H!#E0dCtx69msg6_addr!#@k73and01!wm`?cell!wl&same!ss`@!ss-!}#d;!#WW,=!#b5%!y_K4!tGk:!tG+k!#GM`!#^7$_!#GT$".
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
    ltac2:(KReplay.run1z (kr_t_InflArmLib6d ()) [] "#0etp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001Pg002hg004@S10g004cS11g005AS12Q!s%1g005fS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g006KQ10Q11Q15!sY%;O1S1<pB1!tL%6mS1=g007KS1>p,1vg008WS1?f4f3f2O3f1O3g009lS1@g00:GS1Ag00:cS1Bg00;AS1Cf3O1O2Q1AQ!s2%g00<XS1Dp,1vO1O2O2g00=cp,1vp,1C!s5$>og00?og00A0!sN%g00B;Q!up$B^S1E!ug$!u_&FO1S1Gg00CCS1H!s=$g00Cag00D=Q1GQ!s;&O2dO3O2!sD$D`!t?,S1IQ1@Q!u1$EkS1JQ1Jg00FHg00GVS1K!tb$HeS1L!s0$J6S1M!u5'Q!up$KAS1NQ!s<'g00K]S1O!tG$!tv,P!s6$E!s%1!sB&QO1S1RO1S1SO1S1TO1S1UO2S1V!tA$L:S1WQ!wS$LTS1X!t9+!sy$!xN$YO2S1ZQ1BO3S1[O2S1\O2S1]g00M4!uc,!u`$NQ!wf$N?S1^!u?'S1_!sB'JQ!s='!u8'!s%+QO1!u#%`O1S1aO1S1bO2Q1VO2Q!tp$Q1X!sd1!z@$cO2S1d!tk&eO2S1f!uN$OJ!th9PTS1g!th,h!th-g!th7E!s/'a!tl%i!tu%!s3%jO2S1k!tr3!sn+!vW$l!tj&mO2S1n!tj$Q^!tj9RiS1o!tj,p!tj-o!xn+T4S1q!y:,V!si&A!u,$!}P$rQ!sG/N!s4+Q1OQ!yA&!xy$sO2S1tO2O2S1uO2S1v!tl$U?!tl9VJS1w!tl,x!tl-!s=&Q!}2,!tg0B!s?0N!s4+Q!tL'yO2S1z!tL$WU!tL2A!tL%X`S1{!tL,|!tL-{!v:+YkS1}!tQ0g00[6S1~!sU$!wh%!sG&!w]%20!s='{!s=-!tI&!ur&Q!sz/A!sg-!vm+!}#%FO1S21O1S22O1S23O2S24O2!vd-!t4+!yF0!tH+YO2S25!tP&!v8$26O2S27!u>%P!v89\^S28!to/!s4'!{/'!~j+29!#5m']l!ss9_9S2:!wr/!s4'!ud-8O1S2;O2S2<!st&`F!st2!sw,aTS2=!sw0!s4&Q!sd%!sU2b_S2>!sU0>!sU5!sR&cjS2?!sR0?!sR0!tk&e6p!#8P-fES2@g00fa!s=0gmS2A!#3f,b!s<$i9!uO-2A!~:-j!sF$jE!uo/!xQ%!}2+S2B!sZ$!}r&!s@-!#;N'kQ!sf5!|9+S2C!sf$!|l5!sf+l]!tn2!yb+!zq+g00mi!ua0o6S2Dg0107S2EQ2E!#8A,KO2S2FQ1LO2S2G!|l$K!s4&H!v;04g010T!tK/DQ2GQ2H!vA04g011!w--Q2B!sO-!v644!uN'12n!s[/C!s[-!v'4!s[,4;!t^8!v144g015H!sR1!uR-!u846U!sR>!u;5g017b!sX>!u85g018o!sX>!u88:<p!vv3!u/-!v|@;Ip!v|3!sa0!w&><V!tv2!s^/!tv8!#B_-!sX$!tg3!v0:?0p!uV4!sa5!tA5!ty+@=p!u\4!t83!sg@A!#?%/A!|5-!#8G,22!#6Y$IO2S2JO2g01BW!s^2kQ2G!s@$Cfp,1vQ1?fWfVfUO3fTfR!ud$E2S2KfTO1g01FB!sL'XfWfVO3S2LfUfS!sO$GMS2MfU!w?+g01HY!yE-!#;j+2Ng01IcS2Og01K=S2PQ2L!sW$LQS2Q!sN'!s|$M\!tA'YfXfWO3S2RfVfT!sC$NiS2Sg01OlS2TfV!#AbBFO1S2UO1S2V!#A`'2WO2S2XQ1Pg01Q8S2YQ2Yg01QWS2Z!sH%[!#D@32Q2U!sB%\O1S2]!sr'^g01R6S2_Q1=g01SHS2`Q2PQ2R!sH$2O7g01T`!uH'ZfYfXO3S2afWfUO4Q2SQ2TfW!u>C!s+$29O1S2b!#C{+!tQ%cO2S2dQ1PQ!u-81E!#Bi$2e!sW'fO1S2g!s2%hQ!u1'UmS2i!u1$a!u1-WE!u1'[fZfYO3S2jfXfV!u1+X!u1E!wB,!tP'kO2S2lQ1rQ!wC$Q2[O1S2mO1S2n!sj-E!s/0!#@]$o!sr3p!u8+XSS2q!u8$j!u8-Yl!u8'\f[fZO3fYfW!yb$[8S2rQ20O1S2s!uE&Z!}<-!#Mf$!tn$Z!}L-!t>+[QS2tQ2PQ1?f]f\f[O3S2u!tI'!}q+\k!tO$2ufZfX!vV+Z!#3H,!t73q!t72^6S2vg01_OS2wQ!t1,g01`c!uT'^f]f\O3S2xf[fY!t6+[!#3o,!t63Cg01aoS2yQ2xO1!t?-cCS2zQ2w!s>&!t:&d]!t:'_f^f]O3S2{f\fZ!vk$ehS2|p,1vf\!s_${O1O3g01g2!s['`f_f^O3f]f[!sX$h=S2!vq$f]O2g01iJ!sP'af`f_O3S2~f^f\!sS$jWS30Q2Tf^Q1JQ2F!y<,!y$'S31O2S32!yi'!s%%nO1S33!sH'4g01kYS35Q2yQ2~!s=$5g01m0!tI'bfaf`O3S36f_f]O4Q!tD%_!tD'bO2S37Q!sp$n>S38Q2yQ36!sp+oV!sp'cfbfaO3f`f^O4g020dS39f`!#>H$O3g021h!sR'dfcfbO3faf_O4Q39fa!#@o/3g0236!sS'efdfcO3fbf`!sS%!#>d03g024D!sS'ffefdO3fcfa!sS%c!#;%53g025R!sY'gfffeO3fdfbO4Q2sQ39fe!#:;53!{H'26`fgfd!#G7%!#To$28AS3:g029]S3;!sE%S3<O1Q3:fgO1O3!sS/;;S3=Q!sE%=!sE5<WS3>!sE&>!sE/g02>4S3?Q2v!sE%2v!sd03?Q2z!s@&z!s~5?BS3@!s~&@!sE5@^S3A!sE&A!sE5B;S3B!sE&B!sE5CRS3C!sE&C!sE5DoS3D!sE&D!sE'!sB&FHS3E!sB$fd!#N=&!s$1!sp+Q3:Q3;fhfeO2S3F!v~%h!t;0Q3=Q!s@%=!s@4>!s@&>!s@0!vo&F!vo%h!vo5!s@$z!st4@!st&@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!s=%E!s=$fe!vQ7Q!#`i$Q1?fjQ3;fiffO2fh!{a$GcS3Gfgg02He!#[]0BO2S3HO1S3Ig02IiS3JQ34!#XS-ff!t-$3O3f0!wX0jfgO2!wU%j!wU5;fkfhO2S3K!w^%k!w^5!s@$>!s@0!w^&K!w^%k!w^5!s@$z!st4@!st&@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!w^+KO1fh!w^9!v51lfiO2S3L!v5%l!v55!s@$>!s@0!v5&L!v5%l!v55!s@$z!st4@!st&@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!v5+LO1fi!v55!zk-nQ3;fmfjO2flO3Q3GfkQ3IQ!zF5j!zF5!vo$nfk!zF%=fn!vl5;foflO2S3M!vu%o!vu5M!vu%o!vu5!s@$z!s@0!vu&!st$@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!vu+MO1fl!vu7!uq1pfmO2S3N!uq%p!uq5N!uq%p!uq5!s@$z!s@0!uq&!st$@!s@4A!s@&A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!uq+NO1fm!uq3!yf-rQ3;fqfnO2fp!yf%o!yf9n!yf5!vS$rfo!yf%>fr!vP5;fsfpO2S3O!vY%s!vY5!s@$z!s@0!vY&O!vY%s!vY5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!vY+OO1fp!vY5!uU1tfqO2S3P!uU%t!uU5!s@$z!s@0!uU&P!uU%t!uU5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!uU+PO1fq!uU1!y--!uS$ufrO2ft!y-%s!y-9r!y-1!v7+vfs!y-$2vfv!v45;fwftO2S3Q!v=%w!v=5Q!v=%w!v=5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!v=+QO1ft!v=3!u91xfuO2S3R!u9%x!u95R!u9%x!u95!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!u9+RO1fu!u9/!xN-!u7$yfvO2fx!xN%w!xN9v!xN5!sb$zfw!xN%zfz!up5;f{fxO2S3S!uy%{!uy5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!uy+SO1fx!uy1!tu1|fyO2S3T!tu%|!tu5!s@$A!s@4B!s@&B!s@4C!s@&C!s@4D!s@&D!s@'!tu+TO1fy!tu,!wn-~Q3;f}fzO2f|!wn%{!wn9z!wn1!uW+~f{!#7F$@f~!uT5;p+01@f|O2S3U!u`$!s7$!uc5!sC$B!sC7C!sC&C!sC7D!sC&D!sC-!ul+UO1f|!ul/!th4Af}O2S3V!th+A!th5V!th+A!th5V!th+A!th5V!th+A!th2VO1f}!th'!wT,p+01C!ti&Bf~O2!sb%3Q3G!uV$!w`9~!w`5!uV'!vR&2!uV+C!uV5!sO$!tt&2S3W!ue+D!ue5W!ue+D!ue5W!ue+D!ue2WO1!u@&!wP4!tO'E!uj$O2S3X!tO+E!tO5X!tO+E!tO5X!tO+E!tO2X!tO%!#yR%!w71G!tP&F!v>%!w:$E!w:+D!w:8!sQ&!w=3!uC'!s`%!w=%!u@$G!u@5!sO$H!t;%2S3Y!uO+H!uO5Y!uO+H!uO2Y!tZ%E!uO'!t04I!uQ$O2S3Z!t0+I!t05Z!t0+I!t02Z!t0%FO3!vW3K!t1&J!uX%!vW$I!vW+H!vW<G!vW5!t|'K!uZ%2!ty+K!ty5!sO$L!t;%2S3[!u0+L!u02[!t=%IO3!v80!si'M!u2$O2S3\!si+M!si2\!si%JO3!uq1O!sj&N!tr%!uq$M!uq+L!uq<K!uq5!t]'O!u9%2!tZ+O!tZ2!sL$P!t8%2!su%MO3g02Jf!th-R!sO&Q!tm$O2S3]!s^$O3S3^!tn&O!tn<NO2O2S3_O3S3`Q1:!vU$Ag02L2g02M?S3aQ19f0O2S3bO2Q1NQ3bg02MiO2O2g02O6S3cQ1<!tQ$f1O1Q1<!u:$<f0g02OTS3dQ1;O1O3i201opB0120fkf1f0O2!tn&Q!tn<P!tn%ef1O4g02P6!sU&HQ3ef1g02QAS3f!#t[,YO2S3g!$0W&!$8m,!s7%!sE$h!s4'Z!$#C&!s+%S3ig02R2S3jQ1PQ1UO2S3k!$$8&PO2S3l!sa'UO!$$Q'V!sl'S3m!s/'n!sN'!s\$oQ2@g02RZS3p!t$%f1O3pB0000i212Ha!v5$1S3qQ!sS$!sd'VO2S3r!tr+!sI$sQ!tm%2!{t$tQ!tb+2I!tb+2J!tb,u!s/'v!t&&!tR%2I!tR,!tL'w!tL02!|:$x!tL1y!tL';O2S3z!tL-;!tL,<!tL,{!s/'|!tL1;!tL5}!tL1<O2S3~!tL040!tL&1sO2S41!tL,1s!wV,t!tL+4!s/+3!tL01s!tL444!w@1tO2S45!tL16Q3f!$:O147!sW'!$;m'Q!yv,l!yv248!sh$!#a4'cO2S49!sT'^!zk3c!s1,d!sp3:!}t$!uI$of4f0f1O2i221!y`%2S4;Q3oQ!u8$!s5$<f5g02S>S4=g02SXg02T>!z`'O2Q3leS4>O1S4?Q42!|t%!t'%9!t'%!s~'@Q3oQ!w^$!s5$Af:Q!s^%BQ3{p+01T!s^&>!s^1C!s^$x!s^'Df?!s^&EQ3up+01W!s^&C!s^1F!s^$r!s^'GfD!s^&HQ3mp-0!#iG$T_S4Ig02U?S4JO1g02UkS4KQ!s3&VKS4LQ1=f1O2S4Mg02ViS4NQ1=!sE$WGS4Og02WkS4P!s;'XVS4Qg02Y5S4RQ4Rg02YUS4Sg02Z5S4TQ!sQ&Q4QQ!sG$Q!sB%YS4U!sB:[=S4V!u#%[hS4WQ1=!#g%$4Xg02\KS4Yg02]2S4Z!sA$3O2S4[O4g02]US4\O7S4]g02^5S4^!t27f3O6S4_O7S4`Q3dQ4RO1Q!t]9Q!tX$Q!tH$^YS4ag02_@S4b!s<$[Q4XO3S4cO4Q4\O7O8g02_c!so,SO2S4dg02`Ef0f2Q!ym$a7S4eg02aWS4fO2Q1WQ!s6$b7f0f2O2Q4fO3dg02bc!uq%f1O3O4S4gi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y;$6i274__p!s4%7S4h!y,%Q1!$?/%f0O2!xh%i!|^'Jf!#kC%4j!|h-126!s+$7S4kf0Q1!}b,p+01cO3i287__arith!tW$8i297__sat57!s7$9i2:!s7&6!s7$:i2;2z!sT%;i2<!sC&5!s7$<i2=!s7&4!s7$=!sN'>!s=&3!s7$>i2?!s7&2!s7$?!sN'@!s=&1!s7$@i2A!s7&0!s7$A!sN'B!s=%48!s7$Bi2C!s7&9!s7$C!sT-@!t0->!td-<!s+$:!s+$9i2D!t7&!sx%DQ3gQ3iQ3kQ3nQ3qQ3sQ3tQ3vQ3wQ3yQ3zQ3|Q3}Q40Q41Q43Q44Q46Q47Q48Q49Q!#5#,4;Q4<Q!#4604@Q4AQ!#3j04CQ4DQ!#3F04FQ4GQ!~z'!xv&4I!~f$Q!~n&Q4MQ!~Z&Q4O!|&9!~<8Q4_!s@<!|r@!|b+!~P%bO2S4lO3S4mQ!~P$cBS4n!sJ$!sG%PO2S4oQ11Q1TO1O3S4p!}>&Q!~V:4O6S4qO7O7S4r!~XJ!td%c!tC'cO2S4sO3S4tQ4aQ!t_&oQ19O3S4u!~g+Q4dQ4g!xd$!z\%!zy%5!}B%!}:%i2E4__p!#7k$ES4v!wS,1@f1!}P'Jf0!v+&wQ1VO2f2O2O2S4x!}]$JQ4j!te&y!#?:,!}^/!s+$ES4zf0Q1eQ1_!}g2!ti%!za%9!z~-;!{8-=!s8-!{V%?!s8-!{t%A!s8-B!s+$!|@T!s+$D!uO&3Hg02ceS4{g02dES4|Q1;Q3eO2O1O2S4}!uf$e!|]0!|3%!vc&=g02deS4~Q4Jg02eES50g02f1S51!sD%fZS52Q1=Q33O2S53Q!s?$Q!s:%2mO2S54!s4'ZO2S55O3O3g02gCS56O2Q!t&$Q50!s_1nO2!s7'!se+!$1d$O2S57O3O3Q!se%!}'%!s7$!#<w+goS58!yo$LQ1=f2O2S59f1g02hMS5:!zj$O4S5;!}X[!{X@!{O%!$9w4!s%28O1O1S5<O1!s$3S5=O2S5>!|/$!#=:$!$\F%2S5?!}Z+!tS?5?Q4Y!tY:E!s+4!s/129!tU'@!tj5!tr,AO2!}d'7!~j,O!#?{9hkS5B!vkVmQ4aQ5>!ukH!w@Ki!uI;CO2S5D!w=$[!uRK!y:<]Q4q!sd,g02iOS5E!y}mc!v8$!x}Pt!uK+O6O8O8!#6eBi2F4__x!#6_$F!#6s$!~z+!#Ts$Q5=f!$UA$f1Q!y&$2Q1~!#4/$f!$Tb$S5FQ5=!#K+$5Cf1!#\A'NQ1Bf2O2f4O!$VC'Jf3!#Ai$5G!s=%Nf4Q1JQ5G!#7K$5H!#Ui%j3S5I!#Kt-!s+2!#7d&F!#7j$!#BG$!#Vf$5O2!#7h'f4p!#`3&OO!#B'$8i2G6__sat!#@m$Gi2H!s6%!#A6$Hi2I!s6%!#A]$IQ2r!u5&3H!t1&!}a$J!#P<$5JQ4}O2O2O1eO7O6i2J2Hx!vl$Ji2K1!s1%KQ2KQ3`O1S5KeQ5Keg02jPQ2T!ti$!$Jz,2k`g02lkQ2Op+01RQ!$JV+S5LQ2N!#P4+3g02n4S5M!tg$_fhg02o=!#A{hL!#A{5O!#A{5R!#A{5U!#A{4Q!#AxX!#KFK!~30S5N!#?HHS5O!tj'!#IK%!xH%P!#IC55Qf0Q1n!wD+p+01`O3S5R!yl%!#=7,!#>]~!#>]F!xo~!xo\!#Gl~!#Gl]jO2O3S5SQ4YQ!#GF,!#G'$5T!z=I5S!z=$!#F\P!#FT$!#FQ=jO2S5U!#FQ-5V!#6w+!sD$W!#FP?f0Q1mQ1h!zq24S5X!t]$!#FP~!#FPX!#^U'5MO2S5Y!#F?&!{6~!{6XQ4hQ!#U36aO!x]%!vx~!vxSS5Z!v^~!v^\vQ!#N,9a!#N,~!#N,aQ4{Q!#M{%_O2O1S5[O2S5\!ze%S5]!#N%0!v^,!#B0%!#5S2!#KgD!#GzWb!#DA&lO3S5^!#;a/!#4wF!#EK'O7S5_!#5Y'!tZW!#5p%!t`+XO3S5`!#IdH!s[%`Q4sO3S5a!#I,1!#6cGF!w?&!#F0$5Ff0!#E}%U!#E}$S5b!sB'WQ1Jf2!#Er%!#jR&JQ5c!#En%d!sX%!#EV4f0!#kR,!#4n%fz!~g0G!s+$H!s+$Ii2L!#E4$!sH%L!#Gu&kQ3H!tl&\!#lw,S5eO2e!tt'Y!sK%!s:$O?Q2MQ3`!#64+2NQ5LO4e!s>62OQ2PQ3^O1S5f!#E%,O4eg030OS5g!#Eb'2X!$e<%2^!$^i$Q2`!~8$!#nW$HQ3_fg!#3[~!#3[Z!|m3!#U`$!|r,!z,@o!yw$o!zZ+!ys9!wq$PQ1PO2f0!xQ-!#4W~!#4WO4{Q2[O1!tp$eS5h!#J+~!#J+~!#J+d!#Cp02W!#Cp$i!#C'P!#J<0!#BZ$2WO2S5!#la7Q!#J+~!#J+~!#J+~!#J+n!#HaJ!#94%ig031^S5k!~A'!xz%^!$/u$S5l!#I/e!#Hd&Q5jg032AS5mQ1P!t3$S5nO2S5o!#Hu?Q!#H]~!#H]Y5ZQ5]Q3f!%5@15pQ1|!$$%+25!$#715q!z+C!$'}$3O2S5r!$'},3!$'}+4!sz3s!$'z03!$&T35t!$'z0!sh/!sF$u!{LGQ!#C&[!#AYa!zB$!#AKI!#A=$!#4s+!#A=P!#@|+oQ!#@r&5dQ5j!#@hLp!$>5$S5v!t4$8!z&ei2M!#xS%!s7%Mi2N!s7%6!#<O$Ni2O!s7&!#`/$O!#b`'Q2XQ5nO2!#Aq-2XO2O2eO@!$xh$Q3`!#@_7Q5f!$x@$eQ!#A1-!%#G&!$~p&Q2i!#A12fQ!#<D~!#<D~!#<Duc!#<D$w!#<DecO2S5x!#<D~!#<D~!#<D~!#<D~!#<DVwQ!#<?2h!#<?&y!#<?oxQ!#<:%hO2S5zO2S5{!#<:~!#<:}5pQ!#;dC5rQ5sQ5tQ!#:P~!#:Pey!#:PTw!#:Pb{!#:P/x!#:P8Q!#:5l!s+$M!s+$N!s+$!#9l-dQ5z!#9l1d!#9l4!#9B5!#9l9!%82$nQ!%7L&Q2q!#9l2e!#Sw~!#Sw~!#Sw;!#kG$rO2S5|!y:$|!#T&Fr!sY$!#T&~!#T&`nO1S5}!ts$e!#>d~!#>d~!#>dsk!#>d$~!#>dekO2S60!#>d~!#>d~!#>d~!#>d~!#>dV~!#>d%5|!xu'p!#>d%61!#>dn60Q5mQ1r!t-$S62O2S63!#>d~!#>d~!#>d~!#>d~!#>d4!xS%!#>dP~!#>da63!#>d-60!#>d~!#>dDlQ62!#>d1l!#>d4!#>:5!#>d,2s!#>g+P!%N3JQ2tp+01S!#>}'!$c[6OO2S64O2S65fef0O1!#4[hM!#4[5P!#4[5S!#4[5V!#?Gv!%x=&S66Q4aQ66!#?LF!v}&!sc+!#?V6S6!$St$!#?Y~!#?YG!$Fx%!t}-S68e!#3Rv!$1;r5NQ4_!$Ay,!$6vJ!$/Y'!#>Y$!$YQ&Q!$6w6f0Q27!|H+p+01U!#wC/!~^s!w=y!uh'!#7oV!$5>:q!$5X`5?O3S69!$5P1!$Up85O6!$GR0!t0IkQ1=Q66!t9$O3S6:!#>v/S6;!#8uH!#?#-S6<!vm01@f2!$65,f!|L$=!$64$!$z|%!$61%5m!|o'!$6M%6>!#?L8F!#?R-S6?f0Q26Q1|!%y},!zL0!$_m$!zLy!#7z~!#7zY!$5Q8b!$5Q~!$5QY6@!v^~!v^\!$5Q;b!$5Q~!$5Qk65!$\N%6A!$5N%6B!#Fv}!#6068Q1=Q59f1!$[G%3O2S6CO4!$6L|!$ZE%E!#=6'DQ4lO3Q!$K</6E!#GxA9Q4aQ6D!#GK'!#Hn`:!#TX+6D!$6Y$6F!#H|G!s[&FQ4s!u:2O7S6G!#7;Hi2P4__x3!s4$PS6H!ww,!$Uw'2Q1bO2!$6t&6=!#6w$!#Ic&>Q5G!#H%%H!$6\:!s+$PS6I!#t{/!#7-6C!|L0!#J4{!#I9'!#9E+!&+$,!#JM,6!&+I+!#JS%i2Q3Hwn!vO$QQ!%qB&!%-<%PQ3IQ65O3S6J!#JFM!%qN$!#4'$!%19$Rp!#J;&Kp+01QO!%m,$!%qa'eQ3c!%L>$!sE%1!s3$!tX$6J!%qdJf0O2S6LO!#='$2g032^S6M!%~d,BO2g033>S6N!%3T%!sB/3S6OQ2rQ6OO1S6PO2Q6NQ6OQ6P!v30!%1I$eO3S6Q!tiK!uO&S!uj%f0Q6OQ3!$xx%!sE$!t--S!%2Q;RO2O2O3S6R!tF<f0!t?0U!t?%i2R1z!v4$Rg033^S6!t>-R!t><Q!#?x$TO3S6U!ua=!t?/T!#48$VO6!ux+f0O6i2S2E!$&9$Sf0O1Q6P!#Q9+R!vdF6VQ3HQ6Tff!#<+hO!#<+5R!#<+5U!#<+5XQ2@Q!#Nf~!#NfG68eS6W!v+~!v+O!#?2-5OQ!$],$v!yc0!#Bj~!#BjY!v[~!v[[6<Q6?f0Q1uQ1p!#4L,!vg0!#IR-!vg~!vg~!vg~!vg&!#J09d!#J0~!#J0ZX!v^~!v^\!#J0;d!#J0~!#J0lT!#J0&!$`?%S6Z!#J0w6HQ!#D71!}k7G!#D7~!#D7,!#<7&!#D7-!&JM'!#D7-Y!sR+!#D7%!#=3+i2T1si2U1ei2V1nn200112T00021112U1112Vi2W2s!#cG$WQ2vQ3]O1fIO6!#hS+!#AQLQ2w!$U\$6[!#hq&!#D=%zp!#D=6!&5k<!sU'!#D4+Q6M!s>&P!#D0%Q!#D'+!s>/3S6\Q2rQ6\O1!sK5Q!sK+]!sK$]O1!t_'Q!t_CR!ua,!uF$!#D4+!t0/R!t0+^!#DI56R!t4<!#Cy+!t+$!#Cy%!#Ct$Q!#Co$6U!tr=!sb/!#CD%_O6!tc&S!#CE$!#C?,2rQ6^O1!#CD/!uuASO1Q6_!#CE%eQ!#@B~!#@Bdz!uD+p!$jY~!$jY\!v[~!v[Z!#d$$!s%/Q!#S{+!#X}'!%611!%6s'7Q!%6]$!%5q1!#YN2!s+-!#YU$6O2S6`f4!#qu&O4f2!sA&5O2S6aO4f1Q!#YwF!#h~:!#hC88O6!#iX`6DO3!#iUG9O6S6b!%2+^!$/zBY!#\1&5!%5m'!t[;:O6O7S6c!tY~!tY$29!tYD;O6S6d!v4zb!s+,5D!#x<+5<O1S6eO2S6fO3!%7[2!%9j&S6gO2S6hO3S6iQ4!%;O'4O2S6j!uMB<O6S6k!uM]!s|9=O6!$%[A?!#a6:6;!%6m$!%6qD!#ow,Pi2X4__x4!s4$Xi2Y4__x!sN%Yi2Z4__x!sV%Z!s+$!#pO%i2[4__p!#`F$[i2\4__p!sj%\i2]4__p!sj%]i2^4__p!sj%^!#4&G1@f6!#qD-2O!&lB$f7O!%7|/6O2S6lf9!s:%6lf;O!%81+Q1JQ5CQ6eO2Q!xU%mf6O2f=!sJ$f?Q1Af5f6!#r;,5!#r;-!s?%!#r8/!s+;!#bE1!s+$X!s+$Y!s+$Z!#rh-!s+$[!s+$\!s+$]!s+$^f0!#zd$!#<r%kO1O2Q1\Q1fQ1nQ1yQ1x!%`>,!#F9'!%gS'!&]n'!se'!#;^0p+01cp+01dp+01ep+01gO!#:j$!#;r~!#;rR6XQ!#Ilx!z0C=!%JB834!%JB+!%J?$[O2Q!%J:7!#;G=6`f4!#;1%7O2O4f2!#;K,!sW'6af3!s=,!#nEEE!#6+T5?g034eQ4X!#3D&6!#4lB!#mk9!#ndB!#<++j!#m3$!#4_6!#:1q!#7e&2b!#:1+6b!t>E!#;k~!um+Q!#;Hz!#:W/F!up-k!w0~!%J1NaQ!#<9'!#:K-G!#:K+!#:OP!#:G$!#:?$!#:7$i2_4__x!#:9$_!#:E-!#:=$!#:5$!~aE1WQ1=!%d|$3Q!%In&!#t6+3!#t6$1!$+<+f4!$+N+!$3L&8O2!#:0&!#:D$8O2!#:7&6l!#9u%Q1AQ6mf9O2f?!sc/7!t&$f7f9O!%LR/7!#:9-8!sB%Jf9!%,?$6n!t`'Q6nQ1c!#;o&!#:WC!#:cT_!#:i:f0!#:K+!$6#,!#:Q,!#:H4^!#:Q/b!#:Q,f?p!%MF&Wp+01Zp+01[p+01\p+01^O!#9\$!#Z:~1!#W],!#Z:-!#S$&!#Z;3!sS&!#Z;3!#Z+8!t:$WQ2z!#Y~$E!#Y~/!#TM<Q2y!#Yo%o!#U`,Q!#Y}/1=Q3:p!#XQ&=Q1@!&e-$Q6JQ3H!#s<1Q3EQ6K!sd$5S6p!sS01!&Z<-cO2S6qQ2nf0O5!sM=YO2S6rQ34Q3@!t#%5S6s!sV=HQ12Q2bO1S6tO1S6uO2S6v!ts'!v#'3=!ts+!sq@7O1S6wO2S6xQ2nQ3>!tQ&!s[?2\O1S6yO2S6z!u-$A!s[F12Q!t~%{O1S6|O2S6}Q34g035LS6~Q3B!sk%!smC`O1S70O2S71!uj$!%6o&5S72!s_<2;O2S73Q34!'/z'O5S74!u\@fO1S75O2S76!s_$>!s_,7!s_@]O1S78O2S79!s_$?!s_,:!vAC{O1O1S7!t~$<!v{$D!y''7=!s`931O2S7>!x,$C!sS&O!&@S%O2S7?O2S7@O2S7AO2S7B!s@'!}#$R!{f'=!{f1!{?2!{-$!|3&R!t\%C!sM$!zg1!zF4f0!z@$!tC;>!tC7!t$I!u$&R!}?&7D!sU1x!}-'7A!v&,!tK1@!tK=!sn,rQ34!}v'!t27!u:&!v2&E!t=>A!t=K!th&!sy&F!tH,7E!sS1z!tj'7@!tC,!tE3B!tE=!t&C!u&&!tW&G!sG1}Q34Q6~f0!}h$7?!tP/!tR3C!tRO!t7:!u@&!'$F$5S7H!sR$!~Q$!}~%!}K%!|p%!|9/!|$$f0!{z/!tz?D!tzU!tZA!tW,<!wv'!tj1!v>&!w,&I!tuGp+01N!#:HC!}3&!u6p!v?&!t{$Q!t{;S7J!t~+!sh'p+01O!#<<7!w7&!#:I/!sT%!#3|-Q!#8h/!sF&!|=-!sF8!#3;9!t<:!~--!st8!{z-!sF8!zh1Q!#:k1!sK%!#:T2!sE3!#:B1!sE3!#:$1!sE3!#9f1!sE3!x/-!u7%!sC/!zI-!sC$!xI9Q!z0564O5Q7JO2fa!sw,Q!xY<S!wC6R!xY0T!u24R!xY0!sF8!xY:T!t<9!xY-!st8!xY-!sF8!xY1T!xY6R!xYAR!xYAR!xYAR!xYAR!xY0T!xY1R!xY0T!xYFp+01S!wh0U!tA4S!wh0!sF8!wh:U!wh6S!wh0!st8!wh-!sF8!wh1U!wh6S!whAS!whAS!whAS!whAS!wh0U!wh1S!wh0U!wh;!sw+!$@3%T!$@3;SO2S7KO2O3S7L!}O&7K!ta-Q7L!xN0V!u#0!sD$!xL-!sD6!xJ:V!#KH27L!xH0!sp6!xF-!sD6!xD1V!#JN27L!xB=!sC$!x@;!sC$!x>;!sC$!x<;!sC$!x:-V!x:,!sA$!x8-V!x8;O2O2f0!xo,U!wS0W!yT4V!wU0X!sF7!wW:X!|{6V!wY0!st8!w[-!sF8!w]1X!|{6V!|{AV!|{AV!|{AV!|{AV!wg0X!wg,!sC&!wi-XO!|{Cp+01W!wF0Y!t?4W!wF<Y!wF6W!wF0!st8!wF-!sF8!wF1Y!wF6W!wFAW!wFAW!wFAW!wFAW!wF0Y!wF1W!wF0Y!wF9!su+!#5A%X!#5A;WO2S7M!#5A$N!#5A&M!t_-Q7N!|l0Z!t}0!sD$!xJ-!sD6!xH:Z!#5A3N!xF0!sp6!xD-!sD6!xB1Z!#5A3N!#5A>N!#5A>N!#5A>N!#5A>N!x80Z!x8,!sA$!x6-ZO!#5AIY!w50[!yR4Z!w7<\!|Y6Z!w90\!st7!w;-!sF8!w=1\!|Y6Z!|YAZ!|YAZ!|YAZ!|YAZ!wG0\!wG,!sC&!wI-\O!|YAp+01[!v|<]!v|6[!v|0]!tk4[!v|0!sF8!v|1]!v|6[!v|A[!v|A[!v|A[!v|A[!v|0]!v|1[!v|0]!v|7!ss+!#4U%\!#4U;[O2S7O!#4U$P!#4U&O!t]-Q7P!#4U/^!t{0!sD$!|F-!sD6!xF:^!#4U3P!xD0!sp6!xB-!sD6!x@1^!#4U3P!#4U>P!#4U>P!#4U>P!#4U>P!x60^!x6,!sA$!x4-^O!#4UI]!vo<_!|76^!vq0`!y~4^!vs0!sF8!vu1`!|76^!|7A^!|7A^!|7A^!|7A^!w#0`!w#,!sC&!w%-`O!|7?!v`$!vL0a!t;4_!vL0!sF8!vL1a!vL6_!vLA_!vLA_!vLA_!vLA_!vL0a!vL1_!vL0a!vL5!sq+!#3[%`!#3[;_O2S7Q!#3[$R!#3[&Q!|$0!#Y_0b!ty0!sD$!#3[,!sD6!{j:b!#3[3!#YY0!sp6!x@-!sD6!x>1b!#3[3!#YS=!sC$!#3[<!#YO=!sC$!#3[<!#YK0b!x4,!sA$!x2-bO!#3[Ia!vC0c!yN4b!vE0d!sF7!vG1d!{_6b!{_Ab!{_Ab!{_Ab!{_Ab!vQ0d!vQ,!sC&!vS-dO!{_=!v<$!v&0e!t94c!v&3e!v&6c!v&Ac!v&Ac!v&Ac!v&Ac!v&0e!v&1c!v&0e!v&3!zD,!~a%d!~a<cO2S7S!~a%T!~a'S!{-0T!~a0f!tw0!sD$!~a-!sD6!~a:f!~a4T!{D0!sp6!x>-!sD6!x<1f!~a4T!~a?T!~a?T!~a?T!~a?T!x20f!x2,!sA$!x0-fO!~aJe!u}0g!yL4f!v#3h!{=6f!{=Af!{=Af!{=Af!{=Af!v10h!v1,!sC&!v3-hO!{=;!ur$!u`3i!u`6g!u`Ag!u`Ag!u`Ag!u`Ag!u`0i!u`1g!u`0i!u`1!yX,!}u%h!}u<gO2S7U!}u%V!}u'U!zB0V!}u0j!tu0!sD$!}u-!sD6!}u:j!}u4!#aL0!sp6!zv-!sD6!x:1j!}u4!#aF=!sC$!}u=!#aB=!sC$!}u=!#a>0j!x0,!sA$!x--jO!}uJi!u_3k!zs6j!zsAj!zsAj!zsAj!zsAj!ui0lO!zs0j!uk0lO!zs9!uM$!u9Ak!u9Ak!u9Ak!u9Ak!u90m!u91k!u90m!u9/!xg,!}+%l!}+<kO2S7!&>e$7X!}+'W!yQ0X!}+0n!yo2X!}+0!sD6!}+:n!}+4X!}+0!sp6!}+-!sD6!zK1n!}+4X!}+?X!}+?X!}+?X!}+?X!x-0n!x-,!sA$!x+-nO!}+Jm!zLAn!zLAn!zLAn!zLAn!uD/20O!zL0n!uF/!sC%O!|]7o!tpAo!tpAo!tpAo!tp01!tp1o!tp01!tp,!ww,!|<$20!|<<oO2S7Y!|<%Z!|<'Y!xa0Z!|</22!y#2Z!|</!sD7!|<9!sP$2!sR3!|<,!sp7!|<,!sD7!|<0!+>[$!sI2!|<>!#fe=!sC$!|<=!#fa=!sC$!x+-2!x+,!sA$!x&-2O!|<I21!z'@22!z'@22!z'@22!t}04!z'022!u#04!z'6p+023!tOA3!tOA3!tO05!tO13!tO05!tO'!w5,!{R%4!{R;23O2S7[!{R%\!{R'[!ww0\!{R06!x=2\!{R0!sD6!{R:6!{R4\!{R0!sp6!{R-!sD6!{R16!{R4\!{R?\!{R?\!{R?\!{R?\!x&06!x&,!sA$!x$-6O!{RJ5!ybA6!ybA6!t^08!yb16!t`08!yb4p+027!t-A7!t-09!t-17!t-0!sC$!zh58!zh<7O2S7]!zh%^!zh']!w50^!zh0:!wS2^!zh0!sD6!zh::!zh4!#it/!sp7!zh-!sD6!zh1:!zh4!#in=!sC$!zh=!#ij=!sC$!zh=!#if/!u'&!sA,!w~-:O!zhJ9!yAA:!t?0<!yA1:!tA0<!yA2p+02;!se0=!se1;!se0=!ua1!y~%<!y~<;O2S7_!y~%`!y~'_!vK0`!y~0>!vi2`!y~0!sD6!y~:>!y~4`!y~0!sp6!y~-!sD6!y~1>!y~4`!y~?`!y~?`!y~?`!y~?`!w~0>!y~/`!w|0>!y~K=!sx0?!xx1>!sz0@O1O5g036[S7a!x}0?!x}<>O2S7bO2S7cO3S7d!y$'b!uM0d!y$0AO1O5S7e!sG1!y'-!sG&f!sG1!y-:AO1O2S7gO5S7h!sX1!y4-!sy&i!sG1!y7-!sG&j!sG1!y:1AO1O1S7kO5S7l!sO0!y@3S7m!sF1!yC2S7n!sF1!yF2S7o!sF1!yI2S7p!sF1!xR-!u@&q!sD-!xS-!sD&rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2g0376!yQ&?!xX+!%;tg2<!%;t42?!%;t42B!%;t42E!%QOH2QO3S7}!$o-,!%QR~!%QRL7~!va~!va\!%QR:2QO4S8!&HU~!&HUWS81!%QX/34O1S82!%2o%eO7Q7aQ7eQ7|g038CS83!{/+!#4J1Q3HQ7cfY!w[~!w[Z!&I;~!&I;7sO3S84!%#0&!&I3\1cO2S85!&I37!}G~!}GZ!xg~!xg]!xj]!'_wO84Q5|O3S86Q!&Hxd!'_0'85Q1r!%=22!&Hj28!&U1~!&U1[1JQ6qQ5}O2S87!'?=%7~Q!#3t1!%^N$7c!%^N%88!%^N%89!#8%~!#8%Y!y]A!&#yV!yD&c!%3gG!'f_$!#3]+7!yqAQ1!&#>+!'F_%cO2S8:!yi%!s8%BO2S8;O!%0b&8;!sK&<Q8:O!%0f$126!%ax,O1S8!xf%!z-~!z-U!u^$87!%-d'88Q6qO2O2eO=Q7aQ7fQ7{Q!#:Z-!#G]0!#:Z%U!#:Z~!#:Z~!#:Zm!%PM$!#hv$8>!#:beYO2S8?!#:b~!#:b~!#:b~!#:b~!#:bV>!#@H%@!#:bo?!+/9$!#:b~!#:b}rQ82O2S8A!#:b,!#:;~!#:;~!#:;Q@!#:;T>!#:;\YO2S8!+5U%!#:1&8<Q8B!#9~+Q!#9q~!#9q`A!#9q/r!#9q-hQ7z!#9q/vQ34Q7g!#9j%Q!#9j~!#9j~!#9jr6u!#9j$C!#9jd6uO2S8D!#9j~!#9j~!#9j~!#9j~!#9jVC!#9j%E!#9joD!#9j~!#9j~Q1JQ6v!#9j%F!#9j~!#9j~!#9j\E!#9jTC!#9j[!#3,$G!#9j4G!#9j~!#9jkF!#9j/v!#9j-iQ7y!#9j/!#lA0!#9q%M!#9q~!#9q~!#9qsw!#9q$H!#9qewO2S8I!#9q~!#9q~!#9q~!#9q~!#9qVH!#`A%J!#9qoI!#`A~!#`A~Q1JQ6x!#`A%K!#9q~!#9q~!#9q\J!#9qTH!#9q\wO2S8L!yB%!#9q-L!#9q~!#9qkK!#9q/x!#9q-jQ7x!#9q/!#~k0!#9q%I!#9q~!#9q~!#9qsy!#9q$M!#9qeyO2S8N!#9q~!#9q~!#9q~!#9q~!#9qVM!#Ld%O!#9qoN!#Ld~!#Ld~Q1JQ6z!#Ld%P!#9q~!#9q~!#9q\O!#9qTM!#9q\yO2S8Q!#Ld4Q!#9q~!#9qkP!#9q/z!#9q-lQ7w!#9q/}Q34Q7k!#9j%E!#9j~!#9j~!#9js|!#9j$R!#9je|O2S8S!#9j~!#9j~!#9j~!#9j~!#9jVR!#9j%T!#9joS!#9j~!#9j~Q1JQ6}!#9j%U!#9j~!#9j~!#9j\T!#9jTR!#9j\|O2S8V!#9j4V!#9j~!#9jkU!#9j/}!#9j-mQ7v!#9j-!$KX0!#9p%A!#9p~!#9p~!#9pr70!#9p$W!#9pd70O2S8X!#9p~!#9p~!#9p~!#9p~!#9pVW!#9p%Y!#9poX!#9p~!#9p~Q1JQ71!#9p%Z!#9p~!#9p~!#9p\Y!#9pTW!#9p[!#3,$[!#9p4[!#9p~!#9pkZ!#9p-71!#9p-nQ7u!#9p/!$^&/!#9p%=!#9p~!#9p~!#9pr2;O2S8\O3S8]!#9sd!st%^!#9s~!#9s~!#9s~!#9s~!#9sV]!#9s%_!#9so^!#9s~!#9s~Q1JQ73!#9s%`!#9s~!#9s~!#9s\_!#9sT]!#9s[!#3,$a!#9s4a!#9s~!#9sk`!#9s/3!#9s-oQ7t!#9s/!$pW/!#9s%9!#Le~!#Le~!#Les5O2S8bO3S8c!#Lhe!st$d!#9s~!#9s~!#9s~!#9s~!#9sVc!#9s%e!#9sod!#9s~!#9s~Q1JQ76!#9s%f!#9s~!#9s~!#9s\e!#9sTc!#Lh\5O2S8g!#9s4g!#9s~!#9skf!#9s/6!#9s-pQ7s!#9s/!%'+/!#9s%5!#9s~!#9s~!#9ss8!#_Z$h!#9pe8O2S8i!#9p~!#9p~!#9p~!#9p~!#9pVh!#9p%j!#9poi!#9p~!#9p~Q1JQ79!#9p%k!#9p~!#9p~!#9p\j!#9pTh!#9p\8O2S8l!#9p4l!#9p~!#9pkk!#9p/9!#9p-qQ7r!#9p/!%=V0!#9q%1!#9q~!#9q~!#9qs;O2S8mO3S8n!#9te!st$o!#9t~!#9t~!#9t~!#9t~!#9tVn!#9t%p!#9too!#9t~!#9t~Q1JQ7<!#9t%q!#9t~!#9t~!#9t\p!#9tTn!#9t\;O2S8r!#9t4r!#9t~!#9tkq!#9t/<!#9t&!#9k-!%O}0!#9k%0!#9k~!#9k~!#9kr31O2S8sO3S8t!#9kd!st%u!#9k~!#9k~!#9k~!#9k~!#9kVt!$ef%v!#9kou!$ef~!$ef~Q1JQ7>!$ef%w!#9k~!#9k~!#9k\v!#9kTt!#9k[!#3,$x!$ef4x!#9k~!#9kkw!#9k/>!#9k%O4!s$9i2`3Z88!v&$`i2a3Z9!|U%a!-Mv$n200100001012!s/$00i2b1H!sK$bi2c3Z8!+@@$c!sX+1!sX3!sS'd3Z7!'8c$d!sSEe3Z6!'j:$e!sSEf3Z5!u/%f!sSEg3Z4!ui%g!sSEh3Z4!s3%h!sSEi3Z3!uW%i!sSEj3Z2!uW%j!sSEk3Z1!uW%k!sSEl2Z!uV%l!sREm2Z!s2%m!sR=Q3E!'Sx$0O6Q3D!s2%1O6Q3C!s2%5O6Q3B!s2%9O6Q3A!s2%=O6Q3@!s2%AO6Q3>!s2%MO6Q3=!s2%QO6Q3:!s2%UO6Q!/<R$Q3`Q3]O3e!s6-6[O3eg039!/Tu'p!'?8'_f`!+wn~!+wnZ!+W\Zg03:gS8yQ1=Q!s+%5?Q6fO3S8zQ6hO3S8{!#;s%6f!s7&|!+Ug1!t5BmQ4aQ8{!#5~+!#=7&!u'X!#6t$z!tI'!sjW!'c}$!#85+!sj;!'{7[8zQ8\!vC&!#9CN!sd,bO3!vN,!tnxs!tn`m!tn~!tn$!+^x'!tnX!+#7112Q!'O3%1O1S8}O2!u5/!tva!t8'2gO1S8~O2!u-rEQ!/P|&!u3$90!u30!s$-!#F2F!,oR01JQ2EQ2Ef1Q6eO2S91!'|y$92Q1JQ6e!s4&3!+`++4wQ92O2O!'ir&4yQ2Ef2!se&4!s>'f2Q4j!s3&!'~-&94!-__$!s?%!sa$!s<%7!&>#'!sT131!sT8;!sT91b!sT7!xY$!&6x%!sQ+8~!sQ7!vw$!s$0!#I13Ff0!'jG,!%u}+1J!+yc~!w1&5\!/fQ/!w8%5!wP+!s?+!#Bs$!v;/5!w?%!#C4&5\!s<&!w?95!#En$96!sW6!wB85!-=7$97!sW5!wE65!wE%!sQ4!wE5eg03;!/Q~$3HQ5[O3eO9Q!/RE$Q3`O2eQ1IQ1]!#X5'1PQ96Q34Q35p!'YN%3HQ65f`!#L'g!+r@o!#R>\!'yz\!#=E+_O7S98!#X~T!#>_$4[!#>_$99Q8sO3S9:!#S=P!uq%!'vd'!-^1&9;Q!#Y:&Q9!#Y;%9!#SH7!'t|%M!}7,cO3S9!#M@~!#M@X!z5~!z5\!z8t!-;jY[!-;T79>!#Z]N9:!#mJ$9!#CW$!#Z]`!-;b+f0!-;W-9!#4j'<Q1cO2S9A!#Zx?f0Q1[!{B%!-w}/!zm04S9!yq%!#[F~!#[FX9!$;s%9C!#[F%6@Q!+}T~!#L\~!#L\2!#4p%99!#L8$9DQ!#L;&!+/XJ^Q4aQ9!+5D+S9E!#L>_!zy%!,G$O!#6n+!#C{_0!+As,9FQ93!+/c+5FQ9F!{c%G!s]&9A!,G\-9<!#AW<!'y['!{W-KO3S9!-4J$!#AZ~9C!#??'6AQ9!$=W'!&@l$6JQ32!#>^/O5ei2n5Csp_o!so$n!&FI&`!sQ+Q6o!sO$!#?S57!sH$8!#?S0_!#?S~!#?S~!#?S5!#>bV99!->R$9I!#>TV!#>C1!#E0$J!#pX7!#>-~!#>-~!#>-~!#>-n!#<yQI!#<y%K!#<ye!#<a+J!#<a%L!#p[@!#<;~!#<;`7!#<;%M!#<;~!#<;_!#:_bK!#:_TI!#:_X!#:'+L!#:'/J!#:'8Q!#9h~!#9h&M!#9h/7!#9h4!#8s0O5e!sf$!#9_-!sH&!#9_&g03<]S9Np!+g>$GQ2!/EF$_f]O6Q39Q3!/{?'eQ!sM'!#<d+b!sS&\!sS+!sB-!sY0!%2N&1j!sY&[!sY,!sB,!sY0!&YE&!+Cl'!s_%Z!s_,!sH3O3eQ2s!sh&P!/{A4Q3IQ65fZf0O1!+o?%Q!/{o$Q!,:B/!/{p1eODi2o3F1!//q$oi2p3F1!#mv$p!#sX10!#nJ4q2F9!s2$q!sREr2F!#oJ$r!sREs2F!#4{$s!sREt2F!uf%t!#ov1!sR6u2F!{w%u!sREv2F!#rK$v!sREw2F!+`r$w!sREx2F!#sx$x!sREy2F!w_%y!sR?2!sR$z6Mmap_W!s6$zi2{!s6%P!s6${i2|!s6%S!s6$|i2}!s6%Z!s6$}i2~!s6%!/6O$~i306MleftcpB2130i315Mou!s5&1i323Mfr!s3$2i333Mzs!s3$3i344Mout!s4$4i354Minp!s4$5i364Mwin!s4$6i376Mcode!s`%7i385Mwork!s5$8i395Mlen!sD%9i3:3Ms!tM%:i3;4Mrod!s4$;i3<3CSb!s3$<i3=5Csp47!s5$=i3>3CP!v3$3>i3?3CI!s3%?i3@3CI!v=$3@i3A3CS!s@%Ai3B3CS!s@%Bi3C3CSI!s3$Ci3D3CZ!sM%Di3E3CZO!s3$Ei3F3CZ!sM%Fi3G3CZ!w0$3Gi3H3Cf!sZ%Hi3I3Cf!t%%Ii3J3Cf!sZ%Ji3K3Cf!sZ%Ki3L3Cf!wa$3Li3M3Co!sg%Mi3N3Co!sg%Ni3O3Co!sg%Oi3P3Co!sg%Pi3Q3Co!sg%Qi3R7Cnofas!w\%Ri3S6Chook!vz%Si3T5CTOT!yb$3Ti3U6Cflush!s6$Ui3V3CWB!s3$Vi3W3CP!sP%Wi3X3CI!s3%Xi3Y2C!tN%Yi3Z3CZ!tu%Zi3[3Cs!xr%[i3\4Cre!tX%\i3]4HputpB013]i3^2HM!s2$^i3_1m!s1$_i3`1!s<%`i3a1r!s1$ai3b1c!s1$b!|1$To").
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
