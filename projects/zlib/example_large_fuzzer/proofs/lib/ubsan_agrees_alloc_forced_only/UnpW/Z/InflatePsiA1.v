(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage AdlerModel RefInflateSafeD RefInflateSafeT RefInflateSafeH RefInflateSafeK RefInflateSafeA1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import InflatePsi InflatePsi1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InflatePsiA1 () := KReplay.lz_vm "#%%2I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<InflateState2iw00!t2~tate=i!s3%_state!t=~!t=%5icall!t5~!t5'regs00C!t5t?Ref!t8'afeD4WINVK!xv~!xv&1I47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z!uyw!tj07is_mode!t5~!x?$CHECKC:!t3q4UnpW1Z:!t8&Psi3PPw!t4z;!t4,1;PP_bind_run!xG29Datatypes4unit!x/~!x/%2gs!x&~!x&$abind!u]=bool!u]~!u]&AMC!tP<negbC56Stdlib6ZArith6BinInt1Z3eqb!|S~!|S'wrapK!~$?1!tSu!zQ'Arms8NEEDBITS!tS@2!sD=8positive!sKI3!{>~!{>%r!t0~!t0$u!t0~!t0$9irset_out!t7u6ZIface6wrap32!{d=su!{d~!{d$6ir!uYy!|r2r_lef!t5~!t5$2uc!t0~tate?icset_total!y1~!y1&64!y1=add!ub~tate<ic!u_~!x$3!#;O~tate:i!x#+!t8~tate8is!t6&!#;:;and!#;:<4la!#=H>list00!#Ft~ate4ares!#;<v!{E&9arr_slic!#F:~!#7l$c_outbuf!t7~tate3w_c!#7R~!#7R%p!}A~!}A%3w_!#<Iu!#@|-?set_adler_check!t<~rmsBUPDATE_CHECK_bytes!~_~!~_'!uOz!}[4tK!#L0@!#F7~rms4HOLD!vm~!vm'fla!#MA~!#@3$ZSWAP32!vP~rms6go_bad!#6X{HMSG_incorrect_data!zK%K!#Oj@!um~Arms8INIT!#LP0!tU8!#N#~rms8set!#Y%~!#Y%&6LENGTH!uC~rms:arm_!t7{!#_R1H5gs_eqC!#^G66eq_!#Vc4!sB%3and!#aA~!#aA'CORE!t5~!t5'REGS!t5~!t5&2MF!#5C~!#NP%hold!t5~!t5'bits!vQ~!vQ'WF!#9~~!#9~%w!uC~!uC-6common!#8s{7arr_len!#fR~!#fR$2PP!#LW;2le!z=~!z='nex!#X,~!#X,&hav!uD~!uD$8ic_in!#Ixw!|\4HB!z;~rr_get!y->!sB=3pow!#chF1K!#:+62eq01!#:b78!#:b$_r!#us~!#S_'!#;W~!#;W$H=!#gy&_spec!vn<>pow_pos_nonneg!#=Z74True00!sj<:pow!sf&K!#W]@1I4!sj&9micromega:ZM!s1';!t#%!v-$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!uN<8B!t<&C!ww@CZ!sT$Checker_sound!sXA=!sX0C!x3<4f!#E$:2or!#|e-!~<0x!|h~!|h+6pulled!#_h~!#_h'2!uE~!uE%K:!uE%!#fc~!#fc%6ir_re!t4~!t4$5ir_in!$#-~!$#-%!vW'psi!#:M<mul!zP~!zP&5gr_eq!t6~!t6'u!t6~!t60c!t6~!t6/s!t6x!zN0!#n7$!#aF~!#aF&;!#tK$adler!v[~!v[&B!#fD1!wx~!wx+KC!#M/$_update!vt{!ua37HOLD!y@~!y@&9i!#]4~!#]4,3BA!#f3~!uB%!zJ$msg!we~!we&9!#e%$!#39~!#39'7aret_eq!#9V~!#9V%7PP_ARu!#TS~!#TS%9PPw_tran!#k%~!#dE&EXT!|V~!|V&_length!t7~!#[X&extra!#~$;3or!$18~tate4DIS!vp~!vp$7DIST!x#~!x#&5MATCH!#5S~ate3LIT!#Q]A2K!#Q]L2!#N%C5Psatz06!sOK4!#OF=3Pol!#X&-!$=|53!t6K2!u|<3nat!sEC1!vBN1!taK5!sOK7!#Us?3!sD@2!#T=E8!#SjD3!sIE5!sIE2!#TXH!#VAF3!ww<6option!t;8!t^24!#9d~!#9d$4pend!t5~!t5'PSIW!#3R~!$/R$!#l|~!#l|$K;abind_asso!$3%~!#Ks$rset!#qiy!t87!#t2x!#C<2;!$#d&!#DR~!#DR';!#I=&!#DV~!#DV+6PP_arm!t8z<!t8,A1>!$#X+_psiK!#~0;1!{|~!{|&9CORE_keepI!#5NB!#aKu5ZProg3bl!#U'~tate=is_window_!t;~!t;&8is_wsiz!$B4~!$B4$!uK'!uG~!uG+!#wA~!#wA's_w!#y`~!#y`'s_le!#Nf~!t5+wor!z,~!z,+code!uE~!uE+san!xsv@!#4C0A1;CORE!#Q4{!#l&3REGS_cview!#6o~!#6o%!t;$ini!$#f~!$#f$K<!t:$out_re!#\0u!$#p%3arrK!#{8<!#LQN3!v2~!v2&;!#d&%keep!#J,E:!sJ<!#z4$!#LuF7!sJF1!#@q~!#@q%=!$q%&leave!#r:~!#r:&PPw_!#r>$!xGu!$Bb-9arm_!$uv~!#b0/arm_psi".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma arm_BAD_psi : arm_psi BAD arm_BAD.
Proof.
  intros w0 s c r HW E HQ. unfold arm_BAD. arun2 ur_eq. rewrite aleave_eq. cbn [PP]. ppw E HQ.
Qed.

Lemma arm_DONE_psi : arm_psi DONE arm_DONE.
Proof.
  intros w0 s c r HW E HQ. unfold arm_DONE. arun2 ur_eq. rewrite aleave_eq. cbn [PP]. ppw E HQ.
Qed.

Lemma arm_MEM_psi : arm_psi MEM arm_MEM.
Proof. intros w0 s c r HW E HQ. unfold arm_MEM. rewrite areturn_eq. exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma arm_LIT_psi : arm_psi LIT arm_LIT.
Proof.
  intros w0 s c r HW E HQ. unfold arm_LIT.
  arun2 gr_eq.
  destruct (Z.eqb_spec (ir_left r) 0) as [L0|L0].
  { rewrite aleave_eq. exact HQ. }
  arun2 gs_eq. arun2 uc_eq. arun2 ur_eq. rewrite set_mode_eq.
  winv_open2 HW E HC HR. regs_open HR.
  apply PP_ARun. ppw E HQ.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma arm_LENGTH_psi : arm_psi LENGTH arm_LENGTH.
Proof.
  intros w0 s c r HW E HQ. unfold arm_LENGTH. arun2 gs_eq.
  pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR.
  destruct (negb (is_wrap s =? 0) && negb (is_flags s =? 0)) eqn:Cwf.
  - aflat.
    destruct (NEEDBITS_spec c 32 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
    + eapply PP_bind_run; [exact EQ|]. cbv beta. aflat. arun2 HOLD_eq. aflat. arun2 gs_eq.
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_psi r r1 HP1) as PS1.
      acase2 Cbad.
      * aflat. arun2 go_bad_eq. arun2 aret_eq. ired. rewrite aret_eq. apply PP_ARun. ppw E HQ.
      * aflat. arun2 INITBITS_eq. arun2 aret_eq. ired. aflat. arun2 set_mode_eq.
        apply (PP_arm DONE arm_DONE _ _ _ _ arm_DONE_psi).
        -- winv_split.
           ++ core_keep HC. apply CORE_length; exact HC.
           ++ apply REGS_init. exact HR1.
           ++ exact HMF.
           ++ exact I.
           ++ rewrite Ep1. exact HWB.
        -- reflexivity.
        -- ppw E HQ.
    + eapply PP_bind_leave; [exact EQ|]. exact (PPw_pulled w0 s c r r1 HQ HP1).
  - arun2 aret_eq. ired. aflat. arun2 set_mode_eq.
    apply (PP_arm DONE arm_DONE _ _ _ _ arm_DONE_psi).
    + winv_split.
      * core_keep HC. apply CORE_length; exact HC.
      * exact HR.
      * exact HMF.
      * exact I.
      * exact HWB.
    + reflexivity.
    + ppw E HQ.
Qed.

(* [comment removed for export] *)
Ltac check_tail2 HC HCK HR1 Ep1 HWB E HQ :=
  aflat; arun2 ur_eq; aflat; arun2 HOLD_eq; aflat; arun2 gs_eq; cbv zeta;
  let Cbad := fresh "Cbad" in
  acase2 Cbad;
  [ aflat; arun2 go_bad_eq; arun2 aret_eq; ired; rewrite aret_eq; apply PP_ARun; ppw E HQ
  | aflat; arun2 INITBITS_eq; arun2 aret_eq; ired; arun2 set_mode_eq;
    apply (PP_arm LENGTH arm_LENGTH _ _ _ _ arm_LENGTH_psi);
    [ winv_split;
      [ core_keep HC; apply CORE_length; exact HC
      | eapply REGS_cview; [| reflexivity | reflexivity]; apply REGS_init; apply REGS_out_reg; apply REGS_out_reg; exact HR1
      | exact HCK
      | exact I
      | rewrite Ep1; exact HWB ]
    | reflexivity
    | ppw E HQ ] ].

Lemma arm_CHECK_psi : arm_psi CHECK arm_CHECK.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflatePsiA1 ()) [] "#+&{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10g001TS11g003CS12g004jS13g006QS14g0088S15f2f1f0O3O1g009\S16g00:6S17g00:TS18f!sB%<;S19O3g00=`S1:f5Q15f4f3f2O3O2g00?FS1;Q!t@$A5S1<f6g00AUQ11Q11f0i201spB0120O2S1=!sP%C7S1>g00D\S1?Q1<Q1?g00E<S1@Q1?!tG$F^S1Ag00G<S1Bg00GYS1Cf0!sB$I@S1DO2O1Q1>!sd+I^S1Eg00KES1Fg00KcS1GQ!s%-g00LHS1HO1O1S1IO1S1J!s2%KO1S1LO1S1M!su$>Q13!s{%Lm!s1$3f0i211r!u?$1O2S1N!s>$!tL,NOS1OQ!w/$P1S1Pf0g00QZS1Qg00S:S1Rg00SWS1Sf1!u:$U=S1Tf1O1O2O1O2!t$&1!tN'!s}&VdS1UQ!x6$XFS1V!s}$Z5S1Wg00[US1Xg00\2S1Yf0O1Q1QQ1RQ1Sf!v:$Tf2!t,'O1O2i221c!t6$2!t64]^S1Z!wb%_@S1[f0Q1WQ!t+$`jS1\!t+13!t+%3!t+/!xR&!t#+1Q1?Q!x^$!t6+!s%$@Q1<!uw$bRS1]Q1AQ!xM$c0S1^Q!xP%Q1FQ!wf%_O2Q!xX%S1`!sR%!tT,4!tT%4!tP%!sN&O2Q!yp$cNS1aQ17!t_&0g00cnS1bQ!s<&g00eTS1cQ!{X$g7S1dg00h`S1ef0!y+%fQ!w{$jCS1gg00kiS1h!sB'i!tU,5!tU%5!tU%S1jO2Q1jO4f0O3i231w!v8$3!tG-mLS1kg00o:S1lf1g010kS1mf1O!}J&i245byte!|G%4S1nO4g012SS1oQ1<g0147S1pO2S1qn010!s#$20000!xE/Q!zO$Q1Pf0Q1T!u0$!y}&S1rO1S1s!sT'7!xs$14WS1t!s4$!x-2!w}%?O1Q1]Q!wO,?!sR$!x/%16:S1u!x+%!ww&v!uQ$7bS1wf1O1!tw3m!t`%!wy&!zH'19IS1xg01:nS1y!x+&o!sA%<`S1zO2S1{pB!#5F$|O4S1}!se/=@S1~!s[/>gS20O2S21!s[&22O4S23!t]1!z|&4S24i254hold!s9$5S25O4S26!sc'7O4S28!s4'9O4!s`'!s9%!s-5S2:!w;&2;O4S2<!sb'=O4S2>Q2!v7/100!|61f0!uS'<g01?GS2?g01@nS2@!v:$g01BTS2A!t<,BQ1qi262okn01126!uX06S2C!u%'Q15f5f4f3O3S2Df5Q2Dg01D=S2E!#7c&!sO%!sL&5f2Q14Q2DO1g01Ee!xk$8f6O1!|R$1FAS2Fg01F\S2Gf7O1Q!s5$HCS2Hf6f5O2S2I!s:%IjS2Jf0f7g01KOS2Kf5!s{$M6S2L!|X$4!sO%N]S2Mf0!se$3Q16!t8%PBS2N!t0$1D!s='Q1g!tY%DO3pB1!w$$OO2!s$%i271z!uC$7f3Q19f2O6Q2FQ2G!sZ$2FQ2Hf5f4O2!s2$JQ19f6Q2Kf4O1Q2Lf4!t`&Q2MQ19!sP$!tE'2N!tE+!tW,5!tW0!tT'!t@&!v8%Q!v&'QjS2P!s;'!sh&S!v-&SSS2Q!s8$df6!|;$3Q!uL'g01U4S2Rf9!}|'!#<7%!}b,!}\%Cf8!}K+Q!z/72CQ15f8f7f6O3O5O3f0Q2Gf9!v8+9f8!u4&Pf:!tw28O1Q!tr+9!tr&!v9+:!v949!v96!t5&:f9!t5+;!t529!t5/:!t53;!t54:!t54Q2Rf=!vID<!vIG<f;f:!vI,Hf<f;!u0+>!u02<!u0/=!u03>!u04=!u06!t#$?!t#2=!t#/>!t#3?!t#4>!t#2Q2RfA!v/D@!v/G@f?f>!v/,PfA!tz2@!tz/A!tz3B!tz4A!tz4!ss-A!ss/B!ss3C!ss4B!ss0Q2RfE!umDD!umGDfCfB!um+!tn+C!tn/D!tn3F!tn4E!tn0f9Q2HfFfE!ul$g01VYS2SQ1Dg01W5S2TfFO1!y'&!s=&X\S2U!s=,!t#&XQ!sR%Q!sB,Q!#6>$ZCS2VfGO1O2S2WO3!sr+Q1g!t+2Q1T!t#6!sM%!sB-!ud'!sz&X!sz$g01[kS2YQ2K!tV%L!sq-7!u7/]PS2Z!s:$VfH!#A;$S2[O2g01_1S2\Q2[Q1F!#IB,KO1S2]O1O1O1S2^!#82$81ipB1128!t%$\Q2Wg01_MS2_!sc'!#Iq$2`Q1LO2S2aO2!sN$XQ2a!#7K&!s$,Q2RfJ!y?DI!y?GIfHfG!|-,!vw$2TfH!w112UfI!x27I!x2%I!w1-2VfJ!w1%b!x,2I!x,4I!x,7!u,$T!sz01d!sz'c!sz&!x$$!tL$L!sl-!x$,Q!w{+K!w{'d!vq&dQ!w\%!wW1bQ!w:+c!w::!v'-J!v'7J!v'%J!v'1K!u/%e!v'2J!v'4J!v'7J!v'%J!v'1!sz&f!v'/!tL$L!sl-!v'7L!v''g!ub&g!v'8e!v',f!v'6Q2RfN!z=DM!z=GMfLfK!z=3UfL!v~7M!v~%M!v~1N!v&%h!v~2M!v~4M!v~7!ts$T!sz01d!sz'i!v~/!tL$L!sl-!v~7O!v~'j!v]&j!v~8h!v~,i!v~8!uo1N!uo%N!uo1O!ts%k!uo2N!uo4N!uo7N!uo%N!uo1!sz&l!uo/!tL$L!sl-!uo7P!uo'm!uN&m!uo8k!uo,l!uo4Q2RfR!ymDQ!ymGQfPfO!#;E2!vj$P!vj%P!vj1QO!#F@%!vg-Q!vg4Q!vg7!t^$!sB+!vg'R!vg%n!vg/Q!vg%Q!vg@S!vg'o!vF&o!vg8!u/'!t6$!vs,n!vs6!uI-R!uI4R!uI7R!uI%R!uI1S!uI%p!uI/R!uI%R!uI@T!uI'q!tt&q!uI@S!uI1p!uI2Q2RfV!y<DU!y<GUfTfS!#4'11gfT!vD4U!vD7!t1$!sB+!vD'V!vD%r!vD/U!vD%U!vD@W!vD's!uo&s!vD@V!vD1r!vD4!u5-V!u57V!u5%V!u51W!u5%t!u5/V!u5%V!u5@X!u5'u!t`&u!u5@W!u51t!u50Q2RfZ!xQDY!xQGYfXfW!xQ3TfX!v07!sw$TfY!v01Z!v0%v!v0/Y!v0%Y!v0@[!v0'w!u[&w!v0@Z!v01v!v02!ty1Z!ty%Z!ty1[!ty%x!ty/Z!ty%Z!ty@\!ty'y!tL&y!ty@[!ty1x!ty-Q2Rf^!x%D]!x%G]f\f[!#7j41gf\!ut%\!ut1]O!#7j+!uq$]!uq%]!uq@_!uq'z!uD&z!uq@^!uq1!tJ'!s=,!wv,!tS%^!tS%^!tS@`!tS'{!s~&{!tS@_!tS9_!tS0Q2Rfb!wPDa!wPGaf`f_!|S,!uN$`!uN%`!uN'!uK,Lfa!s;%S!s2&Q1Fg01_jS2|Q!s%/!#Lb$!#M@&}O1S2~O!#H80K!sr'\!s2&Q2_Q2`!t3+!|&+!vt7d!vt&30!sh%30!vt@c!vt9c!vt4f!vtDe!vtGefdfc!vt%!#Se%0!vd0c!vd-cO1Q!v;6d!v;-d!v;/d!v;Dg!v;'!sh&31!v;@f!v;9f!v;2!t;:h!t;'2!t;&2!t;@g!t;9!s=,!wN%j!wNDi!wNGifhfg!#3n+!u67j!u6'3!u6&3!u6@j!u69j!u60!sY1k!sY9!s=/Rfn!ugDm!ugGmflfk!~,,!tT-m!tT9n!s=,!t8+p!t8,1?g01`OS34Q1?f0O2S35Q16!to$!sU'q!sU+f0O3!sA$!sG1s!sG12Rfu!ud:f!uR?tfsfrO3S36O5O3i292Cw!wk$9f1!tA3r!tA+S37Q20O3g01`iS38g01aGS39Q1<O!#xr'<Q!#|q+!ta$2<Q2CO4i2:1xpB012:S3:Q15fsfrfqO3S3;O5Q!sl'!uH&f0O3i2;1a!sX$;g01bmfrQ1Lfsfqfeg01d]S3<Q!#[P&3=Q2\!zK$`O2S3>!#@R&!sB$?!sB'a!zI$000!#mv%3@!{%'!s\$Ag01eES3Bg01eaS3C!t,%f1O3!#qT$i2<2H!ta%<S3DQ3AQ3B!si'!t'/!sF$EQ!to%2LfsO1O2S3FQ!th+2Lft!#4E&1D!#4A+u!#4A$!tu1G!t8&!t`%2LfvO1!td,!t^'H!t^1_!sR,!sx0!sR$Ig01fES3Jg01feS3KO1Q1aQ3KO1g01gQS3L!#{2%1goS3M!s3'hMS3Ng01i1S3O!s;'i\S3P!xk%g01j;S3Qg01j[S3RQ!sL&Q!sG'Q!sB$k?S3S!#cQ$kjS3T!|P$DO2S3Ug01lMS3VQ!s<&!x0$WO4Q1pO7Q!sx9Q!ss$Q3WQ!s^,!#bK-G!#<6+S3XO1S3Y!#<>%3ZO2!t&&O7g01m4!t-,QO2S3[g01mVf0f2Q!}o$Q20O2!|1%g01nHf0f2O2!{}$dg01o4!uA%f1O3O4S3\i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?Q2FQ3?!x1$LQ!tk$2f0i2@7__arith!sL$@i2A6__sat1!s6$Ai2B!s6%2!s6$Bi2C!s6%3!s6$Ci2D!s6%4!s6$DO6g01oSS3]g01omS3^!$/J$Q!#Gf$!~0+E!tT$6O2S3_Q1!#A]$p!#3F&0O3S3`O3!#Dz%H!s9$2S3aQ2Fg020GS3bfr!s:%c!#8|&LQ2L!#~t$S3dQ3]!#F/%!s;%Q2LfrO1O3Q2\!s9'1XQ1L!x<$JO1S3eO2S3fO2S3gO!#Im'i2E2r'!{m$EO2Q!uD:3_g0220S3h!yK$`!#G+&!u#$Q!tq&!tF,L!xU&7Q2U!$%K&3O2S3i!tC%!t='O2Q3]Q!v`@15fuftfsO3S3jO2S3k!vk0uft!vk%l!vk-t!vW%m!tj$b!vz'n!s5$!vW8s!vW$!v5/!v/DkQ!v&&l!v&+!t>%nQ!u\3Q2Rfv!#7}&!#84&3:Q3j!#;f%!uwCvfuft!v_%o!ut0vfu!ut%p!ut-u!ue%q!ut&!v'&r!ut=t!utT!th+wfvfuO3S3sO2S3t!tk0wfv!tk%u!tk-v!t\%v!tk&!tz&w!tk=u!tk:Q2Rfx!vs7sO5O3S3xf0!u->yfxfw!vp%y!u'0yfx!u'%z!u'-x!tt%{!u'&w!s5%|!u'=w!u'4!tW;zfyfx!tW%}!tW0zfyf1O3S3~!tW-yf1O2S40!tW&x!s5%!$$7$!#3#&1O1!|e%!tc+1!tc%x!~|-1O1Q3f!tm/Rf|!vl615f{fzfy!#CQ$S42!#S,$!u=4|f{fz!u=$43!u=0|f{f3O3S44!u=-|f4O2S45!u=&{!s5%6!u=04!u=4!$,d%{!u=-4!u=4!t-$}f5O2S47!t-&|!s5%8!t-05!t-45!t-%|!t--5!t-0Q2Rp+01A!vF8p+01@f~f}!vI'9f0Q2H!s=%7O2S4:!t]%!s8%8O2S4;!t`08!t`48!t`$!sW$!tc-8!tc2!s{'Af9O2S4<!s{09!s{49!s{+A!s{-9!s{-!u^&E!u^<Dp+01Cp+01!#~>%S4=f0!tU&Cf;O2S4>!tU0<!tU4<!tU+D!tU-<!tU0!sg-=!sg4=!sg+E!sg-=!sg+!u<&I!u<<!wb$Gp+01F!u<'?!#`O%!tA$?!tA4@!tA+H!tA-@!tA,1;!t6%p+01L!t;0Kp+01J!t_$O3S4@!|,%!s@,fAO3S4Af=g023V!sN$fAf5O!#4p&1!$+&'1S!sl%1!sB0!$+c%g!sB7T!sB%T!sB5g025CS4B!sG$4B!sG,!sD'6iS4C!sD%C!sD+O!#5&0!ti%B!ti+J!ti4B!ti+!sB3T!sB%T!sB64B!sB$!td%J!td,Q4C!s?%C!s?+!zu0!#y+02<!#Nt$p+01Mp+01LfC!$-24D!u3+L!u34E!u3+M!u34E!u3+M!u34E!u3+M!u31E!u3+M!u3/!tA-F!tA+N!tA4F!tA+N!tA4F!tA+N!tA1F!tA+N!tA'!vL&R!vL<Qp+01P!$'?,!tm+H!tm+P!tm4I!tm+Q!tm4I!tm+Q!tm1I!tm+Q!tm,!s{-J!s{+R!s{4J!s{+R!s{1J!s{+!s?$!uh+V!uh<Up+01T!#~j,!tO+L!tO+T!tO4M!tO+U!tO1M!tO+!s?$O2g028NS4D!tT$fNfB!vZ0Xg02:<S4EQ3e!#|y,!#{\&1XQ!sA'!sf$!sD&!s2+!zt2N!wj+V!wj4N!uD+!sB+!#RU%!tD+S!s2&!t</!~U+38Q!#W^-3!vo$!$U$'!vu%:Q!$GQ':S4F!w$&Yp+01XfOO3S4G!#W_/p+01[!#Wb%!#W]$S4HQ1;!t,%p+01ZQ1NQ4FQ4GfOQ4Gg02:Y!#Es$!$H8%1!t005!tu3!#8N$!$O:,!$Q8&P!v,$!#}E$O1S4I!#E9%1S4JO1S4K!yG01!$P,'UQ12Q1V!$UB&Q!$VC2!#}L-O1S4LO!$U@+2O!$VA/Q1ZQ11Q!$V7+Q!$V22!#{v-O1S4MO!$V5U!$Q60!t%'S!t%%S!t%'N!#]H%!$Pg%!$U]-Q!$UX+Q1c!ye$f!sl$!$U#,T!su%T!su'OO2Q4O!$U#$!t}$3S4PQ1nO4Q!$T,3!$Ox>S4Q!yj0RQ!yY$!y<&!#<d&ZQ4KQ!sB$!#<P+!y&%Q4JfOO1O3S4Sg02<AS4TQ4J!yK04!yK9!xX:4I!x@/S4UO1S4V!yD:!xO:!y+0!x7Y4M!#bA&4W!wzQ4NO2Q4N!wb1X!wbNS4Y!wZ0Z!w811PfO!y/,O!y/%O!y/'[O2S4\O3S4]!x68VQ4ZQ4]!x6-Q4U!t#$O1Q!s_%^g02=i!s=&!xU'\!x5;!wI;!x5/0S4_O1S4`!x54!wXOL!wX+a!wXRMO2Q4M!wX/!wUFS4b!wM0c!vO+1V!wP&!zv&!v]+[!uj%S4d!vi&e!wJ8`Q4cQ4e!wJ%Q4_!s|$O1Q!s]+fg02?Q!s@'!s>&!wF4!uo%!vZ+!|%2!vc:I!vc+g!vcRLO2Q4L!vcJS4h!v[0iQ15Q1[!v^&!y?&!un+!vV+j!uz,k!vY,1!#:K+=Q4iQ4kQ4jQ4kQ!$[\2Q!sg+!#:G9!v31!#7X$^Q1CQ4jO1Q!$fY,!vM'[!#7]'S4l!vMPIO2Q4I!vM1!sQ'kQ1l!v+&Z!v+0Z!|H-S4mQ1mQ4m!#ph$O1!sl$4!w83100S4!#sg028!wB0oQ!vk'4lQ1?Q!#rC+!uz2m!uz24gO2!#rT1!sX1!u9%\!u90\O1Q!#<7&S4p!sy3W!sy&!#@'$^!zr-!we/f1!w224P!v\8^!tI0^O1Q4O!tI'q!v\$qO1S4r!v_BQ4o!z^,]!sz0]O1Q4N!sz's!~Z&\!~Z0\!sJ0tQ1PfS!s7$S4uO3S4v!#u%$F4CupdpB112F!#u'+!vp7[!tQ0[!#:p,!vm3aO2S4wQ20O3!{X3!v[-X!s4,!w2+!vd$4s!vC$sO1S4x!vC%S4yQ4o!yT,zQ15Q4p!uo&[!uo0[!xZ0{Q1PfR!s7$S4|O3S4}!#Ed3^!#Ed/!~<$!tv+!wC%4XQ4zQ4}!|_'dQ1eQ4}O1O1!|i$gQ1h!s6'!#8#'S4~Q4}Q34!t=$!sx%O1!}U/!sG$O3!#VM1]!u~'p!u~$pO1S50!tH,4{!tC+4|!t>/O3S5!tO$o!tx$pQ15g02A9S52Q4pQ51O2S53g02BcS54Q4{!s9$Q!v4$55g02DNQ51Q4pQ4{Q4|O4g02FC!yp%4pQ53!tR+!w,'!tT$fR!uk056p+01JQ34Q17Q2N!zJ&O2S57!s;&1u!s;-8Q58!s>'!uj&!z}'56O3S59!#mx'1mQ53O1Q59O3eO9Q2P!s6%!#6T7s!#4+06!#4+-5:Q15Q52!z%$!z/$4x!w#-t!w#,u!|T&Q4N!w#%;O2S5<Q54Q4tQ!s4%=Q!|`$5>!yo4_!#LU05?!xV0^Q1sQ5:Q5>!#<c%5<Q5=Q1r!tE$S5@O3S5AQ4TQ1r!sB&4u!#<`47!sx$!$t='!ue%4!ue0B!t+-PQ4uQ1T!t2$O2S5CO3S5DO5Q!tl&7!tl,tQ5BQ5DQ2KQ5CO1S5EQ5Dg02H9S5F!sv&5C!~C5!#>B7!$,6,!$uq4vQ2KQ1PQ1PfTQ4OO2S5GQ1TQ5G!#Dq%5HQ1wQ5HO1S5I!#=q1!$uw0}Q!$ta2S5J!v+0KQ!uf/1!uf,=Q!sB$!uP$D!#=^4!ug+5!#5w25<O!#=?61!$xF+Q1u!sL&!sG%5E!uF$EO1S5L!uF4!sQ$!#4p%5M!#;e>52Q4q!{&$qQ4r!#4M,Vp!#9+-Yp!#9+&O!#7Y+!{H$5G!s<&Q4OO4O3O2S5N!uDHN!uD-HQ!w\6!sI$!t=%!#=G?52!#9X%`!#9X/`O!#Rs,!$J>-O1S5!#<?&5PQ1lQ5P!t=$PO1S5Q!u{3_!u{0_O1Q!sd,RO1S5S!#7i&PfV!sB$S5T!sL&Q5!v3$S5UO2S5V!v6HV!v6,!{;%5T!{1$T!tA%WO1S5X!xl$XO1S5Y!vV6V!vV0!#3R$!$At:f1!{Z9Z!#^+$!v|,a!v|0a!v|/W!v|%W!v|'!#Fy&5\!v|$\!tc$\O1!vy3`!vy0`O1Q!sa,]!yy+1PfW!s?$S5^!sI&Q5[!vv%_O2S5`Q54Q5]Q!s4%a!vR$^!vR$^!sr%b!#`6$i2G4Cba!#@<$G!#@<:!ug+_!ug0_!ug/!$S4-O1S5c!u+'d!ug$d!ug$dO1S5e!uj3^!uj0!uG$c!|b21PfU!s<$S5f!sF&Q5c!|l'g!y\Hg!y\4f!v0$f!u%'h!yY$hO1S5i!yY6g!yY'S5j!#Bh7!#;l$xQ!%+j'!yq+{!#6+/k!y[$V!wi$RQ!{o%lQ5WO3S5m!#;83b!#;81n!#;8/a!t?+5kQ5m!#@2'IcS5oQ5Vg02KLS5pO2S5qg02LoS5rQ5lQ1yO2!tB&sg02NXS5tQ1y!tf$!t[$4!t6$?!t6,{Q2CQ5sQ1zQ!sY$PDS5u!sH$zQ5s!v,2!#zd&!s?$5ng02QnS5v!st,p!sk%SYS5w!s9&5!{Y$!yp$!xw%3S5xQ5sp+01[Q38!x=$9Q1!$CH'g!zD+g!$X#%5y!s?$XQ!#fp$1F!$KT&!$qg&5zQ!#g3,!s\'{Q2L!}b&2!yN'BQ5pg02UES5|O2S5}!#h4$VkS5~p!~M'R!$:L$g02XTS60!s>&O2Q1F!$7]$2O2S6!#XL$7g02Z<S62Q62!t,+ZYS63O!s6,\=S64!tU%!s8&]dS65!sn%6Q!tI-!tt0_IS67!tE,Q1D!#4k168!s71!s41O2!#EO%WO1!vu,O2S69O!#j\&!vX1!sI+!#je%_!v[2f0Q!vU$6:Q!uu'Q!up'f0Q!uj&f0Q!ud+f0Q!u^';!u^6f0Q!uXB<!uXAS6=O!$/#&7S6>Q!#mb$^fVfJO3S6?!#me-!y8,!$`~$6@Q!$^`&S6A!v#3^!v#-!#6^$6!#n]0!$_t%g!sG'!#mi0!#<x$!sB0!#mi'!#ni%S!s2&!t?/!s$'S6CQ3=Q3@Q3DQ!$CB,!zK+S6D!$CE-p+01b!s}%!$CH/p+01c!t#%!$CK/6E!$CK1p+01d!$CN56F!$CN7!sU&O!$CQ26Gp-0!s%%!v#$!s%6g02`lS6HQ3Kg02aLS6Ig02b8S6J!sD%baS6K!s1%c!s9&ck!}0&S6Lg02dIS6M!s@%e2S6NQ!s%'g02eQS6O!~w&6PO1S6QO2S6RO3Q!sZ$Q6OO2S6SO3g02f0S6TO2S6UQ!t_$Q6IQ!tU'f\!s-%gEQ17Q5zO2!sg'PO2O3S6V!sQ%Q6RQ6SO3O3Q!sr%WQ3JQ3KO1!s:$!$FF'2gnS6X!sW$!s+-!$FX%f4g02hLS6YQ17f7O2O4S6Zf2Q!s7%6O2S6[O4f1!sc85!sM&8O2S6\O4f3!sA'O4S6]O4Q!$GZ'2hjS6^!$F58N!s=9!$Fc=g02iNS6_!s1%j1S6`!tf$T!s+$eO2S6ag02jTS6bQ17!$Fw'2S6cO3S6dQ!s>%1IO2S6eO3S6fg02k7S6gQ!s}$Q!sx%6aQ!sh,!%&X'6hO2S6iO3!sC&3XO2S6jO3S6k!$Gn%S6l!uOW!tf'G!t~+mQ6g!s<'HO2S6n!t0+og02k^S6p!sv7f:O6O7S6qO7g02lBS6r!#<=$!wLQ6lQ!t-:;O6S6sO7Q!t#Y!$L2@UQ3VQ6j!ua+t!tT;<O6S6u!tTF!w;@_!wA,3YO2S6vQ!xM%g!xm,3XO1!$M='!t=+!xRXn!uT$m!uT+w!tmH!zU-!{O%5zO2S6xQ6fO3Q3UO3g02ldS6y!sO$mQ6nO3S6zO3!t=$!{</xQ6k!sZ&!$O^'O8S6{O8O8O8Q3[Q3\!$Nk$!$N_$!$NV$i2H4__x!#dC$Hi2I4__x!#;L$Ii2J4__x!#E1$Ji2K4__x!#E}$Ki2L4__x5!s4$Li2M4__x6!s4$Mi2N4__x7!s4$Ni2O4__x8!s4$Oi2P4__p!t>%Pi2Q4__p!t>%Qi2R4__p!t>%R!#8LC!#=#4f2O2S6|f3!#?|'3ef4O2S6!$?\$6~!#<I,!%[l$f8O2S7!%<v0!s`'3O2!sd$71!s:,5O2f6O2S72O3S73f:!$;R+Df7O2S74f<O!#^~'Xf9f7O2f:O3S75!sP%f4f5!#=K$!#E_'!#As,f6O2!so%6!#Kx%Q1R!%I8$!#BJ6f8O2f9!sB%DO2S77!#=72!s+212H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!$<s$!#=L'Q2~O2S78!#@[/\!#@['d!#@[3\!#@['d!#@[3\!#@[,\!#@['!$iB'S79O2S7:Q79!$c9'p+01eO1O2S7;Q2!s~'!tn/U!s:,!s{&!tn&!tu1f=f5fop+01CO?!$W3$!$Vq$!$Vg$!$V]$i2S!$Vm$5!s6$Si2T3HP!$WR$T!#K</^!t1%!#D@$7<!x[36AO2S7=!#F<%5}Q1X!#FR%`!#JU,Q!#JP$!$pr$!#JP-7>!#GY&6!s]-!#I:I!#EA02S7?!yn/6BO2S7@!#J^+19!#Hx$7AQ!tE,!#Kj&19!#Hy&!s1$!#K`'19!#H{&7B!uO/!s{-!#H|@7C!#H|A7D!t,%EeQ18!t-&p+01\!%R]$!w9/!w-+1BQ18Q5oQ52Q!#]],!tl+!#k2,_O1!vM-!#]/-7FO2S7GQ5pO2S7HO1S7I!v@$!x2%Q!s9%J!x3/!s:$!x11!vg37I!vg+7I!vg-7I!vg&Q7J!u<,7I!v]A!s4-10!$jG01O2Q!x`'!xU0!vc'!uB%!xY6!sG+!x`+!s8,!xg,!s:,!u,%!xk7!sJ,!u;J!xo8KO2O2e!x[5g02mGS7L!wP&M!ug17L!|a+S7N!si84Eg02nnS7O!}^&PQ!sl04EQ7O!|7$!st1Q!st+!~e2Q5WO1S7RO2S7S!~i07OQ!#P:,!sN$O2Q2L!s0&O2S7TQ7LQ5q!yW%RQ7R!}s1UO2Q!tH3Q1hQ5xO1S7VO1S7W!s9'sO1S7XO1S7Y!#9v1!tV27!%/F%L!s0&!u`$g030US7Z!sn$!t]+YQ7WO2!v7/!so0!$AA&!s0&!so$Q7Z!tm$!u7%[!u2%1:Q5xQ5sO2eO5O5Q1oQ1!#[h'S7\Q5u!s7-O6!#^<%aQ1<Q7\O3e!s7/1!$'g,zQ2B!#~$$!%ah,S7]!u=%3eO:!s`0!#_z/Q5sO5!sJ%!s?,}!s?$mO5g0328S7^!t@'!#`k,|!sJ&7O!#AI$G!#dg%5jQ1z!#aP:~!tO021!#aK-7_!tA$Q!#`m4~Q!sB$!#u#&VQ5lg033fS7`g035PS7aQ5W!#?/%DO2S7bO3S7cg037:S7d!#``+3!#``1!tP$Q7cQ20Q7c!wG$?!s2%!sQ&!tT,2?Q!%f4%Q!%f/&Q7c!tb'oQ5VQ2@O2S7eQ5lQ!tP%fg038hS7gQ2@!tS&7bO4g03:VS7hQ2@Q2A!t,%!s]'g03<@S7ig03>3S7jQ2GQ5oQ7G!#`X,|!#O>&!$p&$GQ2}!%,;&!s$,S7kO2S7lO1S7m!|F$H!#eE%!#8,$nQ7`Q7a!#mb'!#=_&o!vf/pO2S7q!sd$PQ!sr%!$fG$B!#@}%!#|y$`O!$k%$!#AV+W!s8&!#Y7%7sO2S7tO2S7uO2S7vg03>NS7w!sd$Q7lp+01VQ34g03@:S7xg03@\S7yO1g03B8S7z!#44,{Q16Q7xQ7yO1Q7z!tg$Q!sH,3e!#~9$g03CeS7|!s`-}!tp&7|!s[&|!s[3!#BU$g03EMS7~!sa,80O2S81!um'Q!sl$~!sl$O2Q80!sg-N!s\-!$nF'N!t?%!sC,!tt-G6S83!s[-4!s[&83!s[%!sC,!s[-H^S85!s[-6!s['5!s[&5!uQ4!$^r$!sV&7!ws'C!sV%!sC,!v%4JFS88!sa-9O2S8:!v%088!v%+9!sg5KmS8;!sg-<O2S8=!sg1;!sg+<!sg5MTS8>!sg-?O2S8@!sg1>!sg+?!vF/O<S8A!sa-!zx'8A!vF&!sC+3eg03PcS8!v$%p+01VO2S8D!#I8+5!x`%S8E!#ar$8E!%-k%eO?Q7jQ7qQ7ug03RRS8FQ7n!s%$pg03T?S8G!s4$og03UkS8HQ7n!}0,Q!s6$fVQ5OfNO4O4O3!{t%WZS8IQ2VQ7!%,y$34Q8IQ1d!s6&O6!tE$rQ7tf3Q7jQ3BQ7sg03Y7S8J!#mH&!#=?+7!}n0a!}n0f!}i/!#gK$p!$cH$gfVO1f=O6O4S8K!tm$4Q2FQ7mQ7v!#=,&!#4V&2@O2S8LO1!sH$!#3C$JQ2@Q8LQ1DQ1D!%qC'2@!v>%O3Q7sO!#fJ%!ss'7e!sh%2H!#65%!#Q;$JQ18!sB$S8MQ7eQ2KQ7bO1S8NQ2L!s1&O!t0+8M!#73&!}>-e!#4\2!#5`%5b!#5Q,8P!sL&S8Q!v0%!to4ZQ7fO1S8R!tw+1e!s9&SQ1h!s1&T!u//8RO1S8UQ8RQ2KQ8TO1Q2L!s-$S8V!u+,UQ8SQ8T!u+/!t4$!u+11h!#9q&`!w;$Q5aQ8PO3!$7w$!%to3eQ14!tb$!|k+!wo$WQ!#t+&5xQ7fp!#sp6!#sZ1!#TJ$5{!vH$O!#s5,2@!#M_$8X!#oY4Q2@!#G}'2@!#Gv,2@!#M_&8Y!#r<62@!#M_A8Z!#O{A69O2Q!#ob-Q6?Q!#mI16DQ6EQ6FQ!#kZE!#it$g03YS!#iK&!#iT'!#ij$NQ6Q!#3u$[!#id'!#jJ%Q6SQ8[!#iu%O2!#jh1Q6K!s+$L!sJ&S!sO&!#jC6!#iS/6Zf2!#i=+!#ip1!s+&\f8!sI-5!s2-3!sI'[!sI/!~E$!#j&%!#dVn!#`c%d!#hs,!%i2$8\!#cD%!#iB1eO3Q6iO3S8]!#b\&8^Q6q!#doa!%3:$8\!#dL2!uaQ8^Q!#gw~VQ6i!to+!#gYn2|Q6hO1O2!v~&gQ6v!#gNI!#fyT6x!xd,3U!{+$3UO3Q!#ff98]!#ff4!s$'!#fe:!#f]$!#fU$!#fM$!#fE$!#f=$!#f5$!#f,$!#e}$!#eu$!#em$!#eeV6|f7O2Q71O3Q!#e4$SQ1L!&&K&!sM,}f9O2Q72O3!&#N&74f=O2Q!#d['5f6O2S8_!#d^;7O2S8`!#6m'!#d_%!&0d$8aO2Q!#dAC!#dGj78Q!#b|%!#bI$!#bqD!#bj;L!#bl+@!#bl:!#bb$!#b[+!#bE41XQ6@!#=I%bO2S8c!#90%8X!#[$+!#9O'`O1Q!#8}C7?O2Q!#_c$!#_`4S8d!tW3!tA+!#_c$8LO1S8e!#^o-!s9%f!#^o/8!%qw$!#^o=8e!#;w'8e!#;w,8e!#\h&8f!tH,8e!#^od!#\_98cQ7L!u;&g!sR+!#\H:Q7OQ!wQ%hQ!sU-!#\%<!#C;$iO2S8j!#ZQ?!$'9$8O!#>k$kQ7LQ7e!vd%RQ8i!#[|/8l!tC4!#[l$!#BK$m!#[d@8!%iW$8VO!#Zn%8R!t6+m!#[U&!#Zv07f!#Zv$!#Yb/2AQ7f!#Yz9<!sG$!#VT7O5!#[4<20!#[478nQ7c!#[4>!#X9&!#[4323!#[4&Q!#[//~Q22!#[&2i2U1b!tH$U01!yR%f0O!#m4$G!s+$U!$]F2!$N#25M!$DI6!t7$DO5O3S8oeQ8o!#]#0!$iv05!#8$$0S8pO4S8q!sc'S8r!u9$1!s]'=Q8p!sC&7!#_6'!th$8r!u|36!sl'!si$7!si'tQ25!si9!sa3A!vx58!s?$>!vx3sQ27!s@&7O6i2V3HCK!v\$V!t/&]!t/1!sn%5!t/'!sJ2!y_$!$Z<'50Q4~O3!$Yi&!vq%seQ8s!tj'<!s_'!$^674y!v{$4S8tO4!sj'!u6$!$fN,!sX$8t!sE&!y5'!#;<$?Q4w!#a9$!$\-1q!$[K+4}!#cs+4}O3g03Z?p!$Zs%p+01JQ5!#Qa+Q4p!#Y1'\!#WG$58!#<P&u!sD%!$Z]+!#X=+!$ZR&O!#Y|&50!s;-3eO6Q2P!se%!$ZL95:Q4v!$TE+<!$Xs14v!$nX&sQ4tQ5@O3S8u!$Xk%!s:%!$Xk>!$XQ$!sb&CO3S8v!$XA<8vQ5E!s+$F!sY-!$X4:5KQ!ss/!$VN28vQ4sQ8v!$m-5!t%'!$VN34sO!$JBE4!%]<+Q5EQ!$VF34x!$Ix%8wQ!$k$>q!t;H!%^r+!$UE74rO!$U@EP!t9G!sL%!t9&XQ!$S$35QO!$R{@!$RZ+\Q5]Q!$PM&pB!$PE?d!tjHd!tj-hQ!$N935e!w:'x!$N4D!$Mr%PQ5R!$LK$8y!#k[7!sU,8y!#i|,P!#y+$8zQ5rQ5R!$M;,8{Q!$M6%!t&'!$M688{Q1zQ8{Q!$M1'8{!$M19!s?$5nQ!$M+08{!#Wy-8{p!#Wy06>!#UUK!w,%!#U[>Q!$@Z+W!s/4U!#Td-!#Th<!$@$0!s<'YQ17f9O2f7!#T?-f2Q!$@$&]!#TKCg03[m!s?6!#O;4g03\QS8|g03]1S8}!s[58|!#OY78|!$=X3G!#Pe$1O2Q6gQ3U!#O%&6Q!s~:!$;&68|f;O6O6O7g03]U!sG7O5O6Q!$=u[!s@;oQ6uO7!#T}[!$>w<=O6!s|]!$>G;>!s|1{!#S'ri2W4__x9!s4$W!s+$!#S9/i2X4__p!#wj$X!|IK!#5B0f8!#54+!%OW%20!$5N$7!$:&,2f1!#SI$!#Sg-6~Q76O3f=!$9Z-8O2f?O!$9W,:!s9$;!sz%!#Sn78`f8!#Sc+8aO!$9>69O2f:!sL+O!#SxxW!#S~4!s+$X!#T+-!#8R4!$b<$f!$b</fO!$b<,!&+@-O1S8~!#8b%9!&f3+!$oV+\Q8~O2S91Q1TQ91!sZ&92Q1wQ92!&fL5Q90!#BF$^Q1C!s3$!#:U$!$9ib6!$9k-B!#U}G!$5FU8zO1S93!#Ta/!s9$4!#Ta0zO!#TaA93!#Ta'93!#Ta,93!#Ta&94!tH,93!$2=Y!#TaD7=Q7L!u;&5!#TaA7PQ!sJ-!#S9+!$1?-7T!sJ&U!#S]91hQ8{O1S96O1S97!#Se@96!~D%L!s0&O!$/Z&8{!$0F+97!#So88{!$/g38{O3S98!#Jr+8{!$/g298!#SY17]!t<%!$/EA8{!$/E98y!#O=2!$/@/8y!$/@38x!$/@?7_Q!#BI9!sB&!#BD&PQ5R!$,7$99Q7d!#C2,!$-\799Q20Q99!$-\+99!$-\G99!#C^/2@O2S9:!tK,;Q!$-W%!t_'4Q!$-R0!sS'Q7iQ!$-H'5PQ7kO2S9<O1S9=Q!#x1%RQ7pO2S9!%_^$PQ!sE%?Q7tO2S9!tI$AQ!$+^&9!u+$VQ!$+839<!$+82!$'y-!sD%!$'y-!$'W49!%`y$!$'W$!$'E-!sc$!$'E/!$'--!sD$!$'-/!$&o-!sD%!$&o-!$&]-!sD$!$&]/!$&;4!te'9!sE$!$%q3!sE'<!sE$!$%O3!sE'?!sE$!$%8,!tg%!$%8,Q!$$|1!wM%B!$$|$9B!$$|09>Q9@Q8F!z=$RQ7pQ8G!s/$oQ8!xA$!$$m/5R!$$m2Q!$$h$5!#_B$!s6%5S!$$c&!xk$f3Q!$#W-9=Q9A!#|q+9:O1S9C!s@$!yO%JQ2@Q9:!$#O4!yw%!$#O3!sc%!z?&!$#J/!t&%DQ9:Q8NQ!$#:,9D!{i'!y3-!&oQ'!#~l=9;O1S9E!#~l-!s9%FQ1h!s1&G!tQ0EO1S9HQ9EQ2KQ9G!#~l$9GO1S9I!t^,HQ9FQ9G!t^0!&g|&!y|'!#~l-\!#~l%]!#~lC9;O1eQ!#~a09;p+01[Q!#i~@9D!#<;-!vj%!$Ig09:!#<;CD!#<;+D!#<;-D!#<;'J!t@0!#<;z!#iv$!u;%K!#<;A8hQ!sJ-!#;o+!#iQ-8k!sJ%!#hr;!xQ%L!#<3AG!v_$9IO!#<-%9E!#<%'L!#<%89;!#hr89;!#hrR99!#hr38nQ99!#hPD!s`&!#hP4!#<?4!#hP&!#<:-!#hK`8w!#hK:8vO5O3S9MeQ9M!tl0!#h-$8vO5S9N!#h-88v!#gC29N!#h-78v!#h-:!si5!sa3u!#h-94v!#h-:4!sz$!#h#C!#gK$eO!'-$$F!w$:F!w$&1!#k[-!tA$4nQ29O4!sq$kO5S9O!t]0!sE$!sC&!uY,Z!vD$O!#B92!#lW04h!ta$0S9PO4S9Q!t1'!wL39P!t-9!s~+!sa&f!#CR4!u;+`!tz$b!'0n%9RO4S9S!s\$e!v~24`Q9R!s@&!t?<!sa%^!t?>V!sr$Y!t?'TO4S9U!s\$]!t?3VQ9T!s@&!t?<!sa%S!t?>K!sr$Q!t?'V!wy&GO5S9W!t?1KQ9V!sC&!wy3WO3S9XeQ9X!zJ1<!ss'!sp$3!tL'NQ2;!sp,i2Y3PS!yg%Yi2Z2_!#W2$Zi2[3El!$ii$[f1f0O2n20!}\%1012!}e&i2\1!sX%\i2]3E!$jC%]!sX=!sS'^3Eo!sS%^!sS?212\!ue&L!v~0!uV&!#rC&i2_3Hb!sw%_i2`3Hn!s3%`!tYC!s+$T!u#Ea3HR!sy%a!sS+1!sS;b2E!#Z/$b!sREc2r!s~%c!sR712:!sR+f0O1!&8O;o!&8O&p!&8O'!&6q$r!&8O4!sj;t!sj'u!sj+!&5p$w!sj2Q!&4~83y!sg'z!sg+!&4T$|!sg+!sY3}!sY'~!sY'!&3V$!&3M%!&2}'!&=[0!#A[&!sz&!&2g243!s|&44!s|+5!s+$6!s|,4!s|44!s|12FQ!&1k$4!&RN'!&1:$!s\15!s\-Q49f0Q!&0j$!&0^%!&03'!s\18!s\/2FQ!&07%!&/d'!sT1!'6g&O2Q4=f0Q!&/6%!&-c'!sT1<!sT,!sL+=!sL4!'4J&Q!&,~$\!&,{%!sL2!'39%3g03^9!}9$<p!&,e,4@Q!&,=$3_j!s>$p!&,t0fAp+01Ff5O7O9i2d3Hh!{T%!'Bp$_!}Ui!}N2!sL?b!sLH!}BHn21!sD'2!s/$!s'$i2e1opB212e!#4],>Q2CQ3;!#>Y2MQ2=!s@&!#B1&9!wB$?Q37!#}L+?Q1<ft!#C8%3;Q20Q3;!#V?+3;!#V?,ft!#DP73;!#V<'fs!#V;%Y!&Td%9Z!#V9$!&Tu%!#V6+ftQ!sK%!#V1-fs!#V0%[O1S9\!yy$H!s_$2S9]!s5$PQ!sC%^Q!$\K0!&XB&!$\H,!&W9%3S9_!$\K%9`O2S9aO2S9bO2S9cQ7wfsQ9[fiQ34!#V],!&T9$Q!#Vq1[!sB,!$#a'7|!sR,!#Vz%!sM$|!sM1!#Vt&!&U:%9d!{o,!#W6'!&lx$9d!s\-N!t'02N!t'%!s=&!sM+83!sM083!sM%!s=&!sM,5!sM15!sM&5!sM1!&\-$!sM+1C!sM%!s=&!uH288!uH'e!uH288!uH+e!s\4;!s\'f!s\3;!s\+f!s\4>!s\'g!s\3>!s\+g!uf-A!uf1A!uf&A!u?'8Cfsfi!#mf,Q5!wM%S9h!#XV%h!#XV1]Q9bfe!s1$^Q9afa!$Y@%9`Q8Jf\!#Wf$!#Wh%\Q9c!#Wh,YO1S9i!s@$!{1%!#Wh$YQ2Kfq!#j>$q!'J^,2@!|Q%Q9`O!#Wn/!si118!t$&j!sq=9j!sq&!y],!&x>%3Q!|&'O!#Wl5ZO1S9k!#Wl/!s9$lQ1h!s1&m!#Wl/kO1S9nQ9kQ2KQ9m!#Wl%mO1S9o!t\,nQ9lQ9m!t^0kO!#Wl:ftQ2@O2!&bi$!#Wi?Z!#Wi'ftQ3;Q9Zfn!%L87!~x%!s,$O!%,Q;Q2U!sG'!&Vn$2O2S9pQ1?!yc$!sX$5~f!%eC%!#X;&!&`=%!%$--9q!sZ'Y!sW'!$E/C!$|\$!tu/O2Q1XQ!tN+6:Q!s~+6;!s~'!%HeBO!$W~+!%FC/FQ3GQ3HQ3IQ!#w]%7!$$_&!$$W2YQ17f2O2f1!s2&3O2!$$,,!%8=]!%=N&!$P?\!$U\'mO3Q6c!$PJ'S9rQ!%8C%nQ6n!s>%VQ9r!$PB'!#|3L!v?,!yd$f0f0!yZ=f1O2f!#Cx$1DO2S9sQ1R!sY%O2Q9s!wV%!#y12f0Q!&eg$Q2U!s,$1gfvO1O!&`5$!#uk$A!s+$!#uq/!{E,q!sZ%q!#6'$t!{H?q!{H'!sS&uO2S9v!{K3s!{K2s!{K5w!{K0s!{KM!t{1x!{N&!tQ'7AQ!t%+7B!t%'!%/7B!~r&8fsO1fo!#xc$!u~/!t,+1BQ9j!#cF/YO1S9y!#cF0Y!ue3!}/'!#cF'j!#cF+j!#cF-j!#cF'y!t@0!%'r]Q!vB41B!ua&!u?%!vN+!%-+,!sD$!%-%+!s5%!%,~,!s7%!%,{&!x^%!t&2!u%^O!#:Z'!wJ17L!w6&z!uM17!&oq%!s^8!#dM$!zg%{Q!sa1{!sa0S9|eQ9|!#eG&!#9J$3;O1S9}O1S9~Q1g!#:<$:0!#eWA!&wr$9oO!#eW&!&yB$1RQ:0Q9!'#2$!s`9}!|o&!s0&!#{F'3;!#{F$!zi&:!#:O$!#f3+ft!#H2$Q9Z!#e@+!s;%1!#f,>3;!#f,&!sS%8n!t9%!#a+'9!#a+99!#a+$i2f3RN!$^1$fi2g3RN!#5P$g!#WoDh3RI!$2l$h!sSEi3RH!t5%ii2j2RB!s2$j!s_C!#XDDk3RP!$4N$k!sSEl2R!sR%l!sREm2R!$5$$m!sREn3RN!#9-$n!sSEo2R!sR%o!sREp2R!w%%p!sR=i2q7HR_copy!xC$qi2r3HW!w$%ri2s3HWF!s3$s!wnEt3HM!sS%t!sSEu2HR!s2$u!sREv2HC!s2$v!sR=i2w2HW!u;$wi2x3HW!#`H$xQ2Rf6Q1!#lj8!$5A%C!#Y6&2O!'$t;2D!$S1+!sw$g03aXS:1Q2D!|D$i2y2H!#_X$yi2z1E!s1$!'m;$!'wX$!#Vs$!&B3%i2{2w!uY%{g03c@Q19Q:1O2eo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section TypeArms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma arm_TYPEDO_core_psi : forall M, (M = TYPE \/ M = TYPEDO) -> arm_psi M (arm_TYPEDO iv flush).
  Proof.
    intros M HM w0 s c r HW E HQ.
    assert (HW' : CORE s /\ REGS c r /\ (common s /\ ir_bits r < 8) /\ ir_out r = arr_len (ic_outbuf c) /\ (is_wbits s = 0 -> ir_put r = 0)).
    { destruct HM as [-> | ->]; [winv_open2 HW E HC HR | winv_open2 HW E HC HR]; repeat (split; [assumption|]); assumption. }
    clear HW. destruct HW' as (HC & HR & [HCm Hb8] & HWF & HWB). regs_open HR.
    assert (Hpd : pend s = 0) by (unfold pend; rewrite E; destruct HM as [-> | ->]; reflexivity).
    assert (HQ' : forall s' c' r', ir_put r <= ir_put r' -> PSIW * (8 * ir_have r' + ir_bits r') + pend s' <= PSIW * (8 * ir_have r + ir_bits r) ->
                   ir_put r' = ir_put r -> PPw w0 (mkW s' c' r')).
    { intros s' c' r' A1 A2 A3. eapply (PPw_trans _ _ _ HQ). unfold PPw, PSI, PSIr. cbn [w_r w_s]. rewrite Hpd. lia. }
    unfold arm_TYPEDO. arun2 gs_eq. acase2 Clast.
    - (* [comment removed for export] *)
      arun2 BYTEBITS_eq. rewrite set_mode_eq.
      pose proof (land7_mod (ir_bits r) ltac:(lia)) as L7.
      assert (Hm8 : 0 <= ir_bits r mod 8 <= ir_bits r) by (split; [apply Z.mod_pos_bound; lia|apply Z.mod_le; lia]).
      apply PP_ARun. apply HQ'; sacc; [lia| |reflexivity]. pend_lit. rewrite L7. rewrite wrap32_id by lia. unfold PSIW. lia.
    - (* [comment removed for export] *)
      aflat.
      destruct (NEEDBITS_spec c 3 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
      + eapply PP_bind_run; [exact EQ|]. cbv beta.
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_psi r r1 HP1) as PS1.
        pose proof HR1 as (_ & _ & _ & _ & _ & _ & [RB1 RHO1] & _).
        aflat. arun2 BITS_eq. aflat. arun2 us_eq. aflat. arun2 DROPBITS_eq. aflat. arun2 BITS_eq. sacc.
        rewrite (wrap32_id (ir_bits r1 - 1)) by lia.
        assert (Hb8' : ir_bits r1 - 1 - 2 < 8) by lia.
        acase2 Ct0; [|acase2 Ct1; [|acase2 Ct2]].
        * (* [comment removed for export] *)
          aflat. arun2 set_mode_eq. arun2 aret_eq. ired. rewrite DROPBITS_eq. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
          apply PP_ARun. apply HQ'; sacc; [lia| |lia]. pend_lit. unfold PSIW. lia.
        * (* [comment removed for export] *)
          aflat. arun2 us_eq. aflat. arun2 set_mode_eq.
          unfold fixedtables.
          acase2 Cz.
          -- aflat. arun2 DROPBITS_eq. aleave2. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
             apply HQ'; sacc; [lia| |lia]. pend_lit. unfold PSIW. lia.
          -- arun2 aret_eq. ired. rewrite DROPBITS_eq. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
             apply PP_ARun. apply HQ'; sacc; [lia| |lia]. pend_lit. unfold PSIW. lia.
        * (* [comment removed for export] *)
          aflat. arun2 set_mode_eq. arun2 aret_eq. ired. rewrite DROPBITS_eq. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
          apply PP_ARun. apply HQ'; sacc; [lia| |lia]. pend_lit. unfold PSIW. lia.
        * (* [comment removed for export] *)
          aflat. arun2 go_bad_eq. arun2 aret_eq. ired. rewrite DROPBITS_eq. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
          apply PP_ARun. apply HQ'; sacc; [lia| |lia]. pend_lit. unfold PSIW. lia.
      + eapply PP_bind_leave; [exact EQ|]. pose proof (pulled_psi r r1 HP1) as PS1. apply HQ'; [lia| |lia]. rewrite Hpd. lia.
  Qed.

  Lemma arm_TYPEDO_psi : arm_psi TYPEDO (arm_TYPEDO iv flush).
  Proof. apply arm_TYPEDO_core_psi. right; reflexivity. Qed.

  Lemma arm_TYPE_psi : arm_psi TYPE (arm_TYPE iv flush).
  Proof.
    intros w0 s c r HW E HQ. unfold arm_TYPE.
    destruct (iv_flush_exits iv && ((flush =? Z_BLOCK) || (flush =? Z_TREES))).
    - rewrite aleave_eq. exact HQ.
    - exact (arm_TYPEDO_core_psi TYPE (or_introl eq_refl) w0 s c r HW E HQ).
  Qed.
End TypeArms.
