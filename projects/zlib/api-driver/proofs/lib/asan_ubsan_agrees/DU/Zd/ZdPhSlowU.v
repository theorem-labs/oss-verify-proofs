(*                   (zlib 1.4; the row "the boundary fact across deflate() at a level <> 0", part 3): deflate_slow.
   The same fact as part 2 (ZdPhFastU: PH3 and the lead's FWQ from one loop pass to the next), on
   spec/zmodel/DeflSlowModel's reading of the pass: fill_window, then slow_p1 = sdispatch o slow_front.
   - slow_front: INSERT_STRING at strstart when lookahead >= MIN_MATCH (insert = 0 there by FWQ), then the lazy
     match bookkeeping (prev_length := match_length, the search), which keeps every field read here;
   - sdispatch, the previous match wins: deflate_slow_insert puts strstart + 1 .. strstart + prev_length - 2 in, each
     only when it is <= max_insert = strstart + lookahead - MIN_MATCH: that test IS the third bound. lookahead drops
     by prev_length - 1 and strstart grows by the same, so strstart + lookahead stays. Two unsigned stores
     (max_insert, lookahead) are exact because prev_length <= lookahead + 1 and 1 <= strstart (the spine's di_slow);
   - sdispatch, a literal or the first byte held back: strstart + 1, lookahead - 1.
   The loop and deflate_slow take the model invariant of each pass from the spine (DeflInvSlow2.strip_run /
   sloop_run). deflate_slow's end: the held-back literal, insert := min(strstart, MIN_MATCH - 1) with lookahead = 0.
   Model-level, image free. A LEAF over the model; nothing that exists is edited. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateInvHash DeflateInvKeep OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTally DeflInvFw DeflFastModel DeflSlowModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflRoom DeflInvTfb DeflInvFbo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflPendFw DeflPendFwPost.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvFast DeflInvSlow DeflInvSlow2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdPhFwU ZdPhFastU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdPhSlowU () := KReplay.lz_vm "##^eI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!tR[2DU2Zd9ZdPhFastU2SWC56Stdlib6ZArith6BinInt1Z2leK!tT?1C!v$x;ds_strstart!tj<3add!tMy9MIN_MATCH!us@2!sD=8positive!sKI3!u>zds_insertC!tS+4Init5Logic3notI!s?72eq!yvd7!yv$wU2KX!x0=sub!upy<set!yX,!|8k5SW_byK!vQ;1!vk29Datatypes4prod!vq^!ub36ZIface3arr!uSl3swk!xbj5KX_by!ssj3khkK!vw<list01I4!yx&9micromega:ZM!s1';!z5%!tQ$!#6T-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool00K!sFA1!t@A=!t@0C!y}<4find!#7u76eq_!y+5!#4M&x!{`4!#8S%an!#4Hn!#7+/?set_prev_length!#8W<lebC!v];3fst!tnl9!tn&Lz=!#;`$_string!uwy>ds!uv0!#;2xds_lookahead!w%<8leb_spec!{,<8BoolSpec00!#D>=!#Bn<6eq_d!t-46Specif7sum!|5%!zz89False_ind!#6}?3!sD@1!#6}E8!sJF7!#C9F!#41<6option!#5E7!#4z53!t`F3!}q85!vS$!}sn!|',;update_has!ztz8!#Er$_h!#AKr7arr_get!#Gy|window!{-88!#7&$_r!tLl=DeflFastM!wh$ins_chain!#C~k8ih_range!#4L|hash_size!u'l<!u~+_kx!#DLA!}>7!#DL:!}jE5Psatz06!sOK4!#A'=3Pol!#3O-!#Pr53!t6K2!u|<3nat!sEC1!vBN!#6eF5!#5RH5!#D@D4!#@^8or!#BO3!#@x+1K!#@x;1!zAmSW_!}De!~MA@!#@2/_eq!#Mji7KX_mono!u,qSlow!u,$6sistep".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ===================================================================== *)
(** ** deflate_slow_insert: strstart + 1 .. go in while they are <= max_insert *)

(** one step: strstart + 1; INSERT_STRING there when it is <= mi; prev_length - 1 *)
Lemma sistep_kx : forall s mi Ins E,
  SW s -> 0 <= ds_strstart s -> mi + MIN_MATCH <= E -> E <= 65536 -> 0 <= ds_insert s ->
  (ds_insert s <> 0 -> mi <= ds_strstart s) ->
  KX Ins (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E s ->
  exists Ins',
    KX Ins' (ds_strstart s + 2) (ds_strstart s + 2 - ds_insert s) E (sistep s mi)
    /\ SW (sistep s mi) /\ ds_strstart (sistep s mi) = ds_strstart s + 1
    /\ ds_prev_length (sistep s mi) = ds_prev_length s - 1
    /\ ds_lookahead (sistep s mi) = ds_lookahead s /\ ds_insert (sistep s mi) = ds_insert s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdPhSlowU ()) [] "#$7qp%1p%2p%3p'2g0000S10g001VS11Q11p-0pB1000Q11g0024S12f3O1g003@S13g003\S14g004:S15f4O1O2Q!s?$5\S16f4g0069S17O2f2!sA$f3g007YS18g0087S19Q!s%Og008\S1:O1O1S1;O1!s$?S1<!tB$Q!tq$9AS1=f7O1O2g00:aS1>g00;:S1?Q11Q1=f8O1Q14O3O1Q13f8Q15f9O1O2!u{%g00;TS1@f7Q16!sB&Q18Q!t[$2S1Ag00<^S1BQ1AQ1=!sa%f6f9O5!sW&:!sW/!vr%=;S1Cf;f0O2Q!wB$>^S1Df<f0g00?mS1Eg00@GS1FQ!s%01Q1!u>%@gS1GO2Q1GO2S1H!s=$!s'$S1Ig00B;S1Jf<!tY$8O4Q12f0!x/$CHS1Kf;f2Q1Bf2Q1=f=!u=%Lf:f=f1f3Q1EQ1Hg00DUS1M!sE%O8Q1@!s\%Lf:f1O5!sL$1!uW&>!v01NO2Q!v{$f3Q1NO3S1OeQ1O!up%E`S1Pg00F@S1Q!ta$FlS1RQ!s3&GLS1SQ11f!sp$Tg00GjS1UQ11!sE$HHS1Vg00HlS1W!s;'IWS1Xg00J6S1YQ1Yg00JVS1Zg00K6S1[!tG%KaS1\!u&$\!s7%LDS1]!s7$:O2S1^g00LgS1_!s9$!uD,`O3S1aQ1`O3g00MJS1b!si%Q1^Q!sT,9Q!z\'cO2O3O4g00N1S1dO7g00NQQ!t~&Q1ZO2S1eg00O3f0f2Q!xZ$OeS1fg00PES1g!v^&!s6$ef0!|Q%gO3dg00QQ!t@$4f1O3O4S1hi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!sr$?!x8'6f0!up/i!zt/!sB$!uQ$pB1123f0Q15f@O1O1i247__arith!t2$4i255heq_!tP%5!t0+f3!sx0!yQ+!s}$S1jeQ1jg00R0!sU&4!|E3RLS1k!#4P1!s2+g00RfS1lQ1@f0f1Q1Bf!~=$A!{l$>g00SAS1mQ1f!}%%TgS1nf6f@!|_$UDS1oQ1!#5J%UaS1pf5f6O2O3f5n010!s#$2!#6+$qQ1Bg00WBS1rQ1q!{e/O2S1sO5Q1lQ12Q1sO1!s1$!ux%5!s7$f6O3!s;-r!sL&BQ1rfA!sr0!sM,g00XgS1t!sR&t!uL$3!si'=!s=&!uc%3O2!s$'i264Ins'!x\$6O2i271z!s3$7g00ZJf4f>!uu$ZlS1uQ13!s7+[PS1vf>f4O2Q1n!s=%O3Q1nf5f?O2!vd$!sW$!v_$Q1vf@f6O2Q!wf=Q!wa&Q16f9!y~/w!ur$wQ1=fD!s8%xfAQ!wp'f2Q!w_'Q1pf8f9!wZ$8!wZ3y!v`%Q1y!wU3z!wU,z!wU3zO1f9!wU3z!wU+D!#500{!sP0t!sP&t!u,$!wS/!s=$!uD%!wS-!wK'f1Q13f7fA!w/%lQ1=fCO1Q14!s7$\LS1|!ss+!s@'3S1}Q1>Q1}!{u%!sH-D!sH+~!sH$~O!~3+=fE!sC'20f0Q20f0i281e!tZ$8f0O1Q1>Q2!#8k$\!uQ+=fF!s^&f=!sK%3fEQ15fF!tL%!#8K,G!vA021!#8K'<Q21O3S22eS23Q22p-!x2%!s%%PQ1QO1Q!#8H+]KS24!sA$SQ11f2O2S25f1Q!s;/3O2S26f3g00]iS27Q11O1O4O4Q!#8q+^GS28!#6l+XQ1Y!s%$Zg00^k!s?7Q1V!s=9[!tH$]!}5%_OS29!#86+O2S2:Q1b!#8Q&4O2S2;O4Q1dO7O6S2<g00`4S2=Q1YO1Q!tb9!tIBag00`VS2>!tT%!tL+2S2?!t9&Q!t/B!s=;<!s_+!tQ@2?Q2>Q1^!uO'8Q!uG_2;Q2>Q2:!u22g00a=!s]7f5O6O8!s$%Q1eQ1!#9W$0!#:x$!#:o$!#:g$i294__x!s4%9i2:4__x3!s4$:i2;4__p!#;9$;!zE1!zh$2!{P$g00aaS2@!#4\&3Q16f!{B0A!#<x$!sZ$4!sZ$Q!sU-f4f3!#Dc&!#ET$f5O2f7!s8%!s+812!#<<$9!s+$:!s+$;f0Q2@Q1=fIO1fHQ15!s/$3f6f@fAO8!#<Q$!#<H$i2<1H!s1$<O2i2=1n!uZ$!}i$i2>1sn200112>0002101281112=i2?2s!vc%?Q1}g00b>S2Bf8g00c]S2Cf8!w[$e<S2D!{d%fTS2E!#GP$6f9!#=I%O3!sC%h4!#<@$hRS2Ff9f:f0O3Q10!#8[I<!w&/GQ1BQ2GQ1=fG!s8%HfDQ1mf!#79&1O!#8,02I!#8,'2IO!#8,02IO1f<!#8,1!sL%!sr$!#4j1J!#8,1!sP%t!tW$!#8,,!s=%!tn%!#8,5i2@1d!s3$@g00j3f9Q!vd$Q2E!#JZ$6f:!v_&f8!t@&!yD$0!#<6$0g00k!sQ$O2O2g00lhf:f;f1fDf;Q16f;!u&/KQ1Bf;!#7X%O2!v\$K!s5+S2LfCfCf8f9f0!#7]%2Bf:Q2Cf:O1!tg,:!tg%;!xH+S2M!{R+1Q2MO3S2NeS2OQ2NQ23Q22!|T-1g00n>S2PQ1Qg00n^S2Qg00oJS2R!sD$10!yA%10!#HK$11=!u8&g011[S2S!s=%2DS2TQ!s%-g012cS2UO1O1S2VO1S2WO1S2X!v<$3Q!t-$Q!se$Q2XO2!s71W!s73VO2S2Y!s4'UO2S2ZO3!s$%g013BS2[O2!#:<&O3!#:>&!#9|%!#:/34O2S2\f3Q!#:&5!#5xX!#9J$a!#8+I!srC2>Q!#8xK!#;LDQ2!#9v+]Q2>!#;B&<O2S2^!t5h\!t5$?!#Mo+!tA'1S2_O2S2`O3!uL$]!v@h;!#:|/!#:-+13n!st\!x&+!#=rC14RS2aQ!vY+O7!#;3&!#;5B!#;,$!#:}&A4__x4!s4$AQ!}L-!}u&3Q1iO3!#:@$!#Z+%4Q!#Xr'6f4Q2_O2f5!s7&4!#Ij$!#4D%Q16f5!#3w-bO2Q1vQ2b!si$!#;7&!#;'QAf0f>fF!#:}+1f6fBfCfDO9!#;#0B5heq_!v#%B!#6&+;!#6&$;!tS&eQ!#4G2!#E60Q1T!}M+!w]A^!x22!wL?S2c!sZ$3f0Q1i!v%$!s<$df0f>O1!u?/!u6&!ttna!ttK!sW$v!tq0!tnL!tq5!#5_-!#5J&S2e!u-Hg0159S2f!u9'?!~&&!s7%a!s7$S2g!uLH!{h%S2h!tv'3Q1Bf0f!#;J%1if1!z\&!z>+S2if0!#B7&>O2!uvYe!#8-`?Q1bQ!#JG'!#HSH!x]%!v7+!~{I!u6'!#=X%14O3Q1v!#A}$!#FH$!}r-!vB+!v?-f5O3!vAF!|wa^!|wJj!xR%f0f0!|v,kf0fF!{-K!s%$2PQ1QQ2Q!#>T&Y!#>]0TQ2UO1O2Q!#>T$Q!#>K@!s+%\f2!{p,f1Q26!#>Aa1^Q!#bA'2]Q1`O3!#<Ig!w7%!#PV$;O2S2l!#=HmlQ!#=0'?!{BQ!#dy&!sf4!#;NR!#;F;0Q16f2!#_=03f1!#;,$3!#;#$2_O2f3!s7+3!s7%4!#:}9!#:q:!#:m'Ff>f1f6fCO7!z\6!t2%;Q17O2fCO2eODQ1@!#5w%\S2mfE!#Yk$!u5%f<O3O2i2C1q!uZ$CQ2KQ2LfCQ2F!#J8$O3O5g0166S2n!#N0F=!#=g-o!~p$oQ1=fHO1O2fEQ1mQ2Ff<f=f3O3S2p!#_A%2pO!#N:1q!#N:+qO!#N:1qO1f=!#N:2!sL$BQ1rfHO!#cp8Q1t!sM&t!t^$!#N7-!s=$!tu%!#N73!zE$mfF!vX0=O3!sF&CS2rg016PS2sQ1@Q2rQ2GQ!#Pk%Q2Ff;f<f2O3S2t!ud't!ud3u!ud,uO1S2v!ug1u!#P{$S2w!uj1uO1Q2JO3S2x!u\1uO!#Pm+S2y!u_-!s@$!#Pp%S2zO2S2{O2S2|O2S2}O2Q1K!u8/2tQ2u!#OG%HQ1M!u2$O2O8Q2sQ2vQ2}Q1!sL&!sJ$IQ1J!sJ&g016k!us%f:O4O4!sY$wQ2|!#P=$f<O2!s9$xQ2{!#PP&J!s:&yQ2z!#aC&!u>%!#aR'!#Tm%O4!s$,i2D2K!#<d$Di2E2H!~5%E!#f^/9f:O2O3g018A!#VI$!tV&0!ss$6i2F!~m&Fi2G2Z!~s%Gi2H2L!#c\$H!xp%vfAf7O2Q!{xGwQ!#hA%f8!z\&8!xj3~!xj,~!{P3~!#gk5!sL%!#gW2!s<%!#gW3!s=%!#gW9fAQ!zq$fAQ16f8!}q-30Q1BQ30!#gM%O2S31f@Q1mf7!u=&7!u=232!u=+32O1S3!tm/5!s:$f8O3S34!uC032!}m+C!sx/S35O3S36!uZ0!sS%t!t`$3S37!u],!s@%=!s@'8O2S39O2S3:O2S3;!{=$fAQ30Q31f@f7Q32g019ifA!w^$f8!u_+f@!sL,f!#z'0!to2<!#Wl'8Q3<O3S3=eS3>Q3=Q2cQ2df0f:!#?%0Q!sD&hQ!#D^&EO1f:!#D^0!sK'jQ2kf0fB!si1O<!}A+!$#`$!}@%33Q3;Q1D!uP$!}?+!sH%f6!}1%34Q3:!{Y&8!|u%36Q39!uZ&35!s:&7Q38!}1,C!}11C!}15I2Gt!yf$I!#aS$J1bn200212J000010211000!s'$i2K2b!|g%K!s+$J!vz&?O!#wT$S3?f0O6!sB$<!#`tF3?!zh$?Q1=f?!w_%@f<!#rB'Q1nQ15Q1Cf?f4O2S3AO1S3Bf>O!#r[/Q3AQ3BO2O3Q3A!#r^13C!#7]%3C!{Z3D!{Z,D!}q23DO1f4!}q2!sL%!{T$?!yc1E!~,2!sP%t!uI$!~,-!s=%!u`%!#aW5e!vPJ!vA;!wS/!u^/FO1S3G!vS5FQ3G!vS%F!vS3H!vS'H!ss3!#e++3!#e+23I!vS7IO1Q!v?5I!v?9I!v?@S3JeQ3J!vFOg01;8f?f>O2S3K!u2,K!u23K!u27K!u28K!u29K!xKAi2L2K!~l%Li2M2W!s2%Mi2N2s!s2%Ni2O1!$%S$Oi2P1K!sc$Pi2Q2HI!s2$Qi2R2I0!s2$Ri2S3E16!s3$Si2T2HM!s2$Ti2U2S!sK%Ui2V1W!s1$Vi2W1E!s1$Wi2X3Ins!s3$Xi2Y2mi!s2$Y!s+$>o").
Qed.

Lemma slow_insert_kx : forall n s mi Ins E,
  Z.of_nat n = ds_prev_length s -> 1 <= ds_prev_length s ->
  SW s -> 0 <= ds_strstart s -> mi + MIN_MATCH <= E -> E <= 65536 -> 0 <= ds_insert s ->
  (ds_insert s <> 0 -> mi <= ds_strstart s) ->
  KX Ins (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E s ->
  exists Ins',
    KX Ins' (ds_strstart (deflate_slow_insert n s mi) + 1)
       (ds_strstart (deflate_slow_insert n s mi) + 1 - ds_insert (deflate_slow_insert n s mi)) E
       (deflate_slow_insert n s mi)
    /\ ds_strstart (deflate_slow_insert n s mi) = ds_strstart s + ds_prev_length s
    /\ ds_lookahead (deflate_slow_insert n s mi) = ds_lookahead s
    /\ ds_insert (deflate_slow_insert n s mi) = ds_insert s.
Proof.
  induction n as [|n IH]; intros s mi Ins E Hn Hpl W S0 HM E16 I0 HI K.
  { exfalso. cbn in Hn. lia. }
  destruct (sistep_kx s mi Ins E W S0 HM E16 I0 HI K) as (Ins1 & K1 & W1 & S1 & P1 & L1 & I1).
  rewrite deflate_slow_insert_step. cbv zeta.
  remember (sistep s mi) as s1 eqn:Es1.
  assert (K1' : KX Ins1 (ds_strstart s1 + 1) (ds_strstart s1 + 1 - ds_insert s1) E s1).
  { rewrite S1, I1. replace (ds_strstart s + 1 + 1) with (ds_strstart s + 2) by lia. exact K1. }
  destruct (Z.eqb_spec (ds_prev_length s1) 0) as [Z0|Z0]; cbn [negb].
  - exists Ins1. split; [exact K1'|]. split; [lia|]. split; [exact L1 | exact I1].
  - destruct (IH s1 mi Ins1 E ltac:(rewrite Nat2Z.inj_succ in Hn; lia) ltac:(lia) W1 ltac:(lia) HM E16
                ltac:(lia) ltac:(rewrite I1, S1; intros X; pose proof (HI X); lia) K1')
      as (Ins2 & K2 & S2 & L2 & I2).
    exists Ins2. split; [exact K2|]. split; [lia|]. split; [congruence | congruence].
Qed.

(* ===================================================================== *)
(** ** slow_front: INSERT_STRING at strstart, then the lazy match bookkeeping *)

(** the bookkeeping and the search keep every field read here; prev_length takes match_length *)
Lemma slow_front2_f : forall s hh,
  fq (DeflInvSlow2.slow_front2 s hh) = fq s /\ ds_prev_length (DeflInvSlow2.slow_front2 s hh) = ds_match_length s.
Proof.
  intros s hh. unfold DeflInvSlow2.slow_front2. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; [| split; reflexivity].
  match goal with |- context [longest_match ?x hh] =>
    destruct (longest_match_shape x hh) as (v & EV); destruct (longest_match x hh) as [sx ml] end.
  cbn [fst] in EV. subst sx.
  match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity.
Qed.

Lemma slow_front_k : forall s Ins E,
  SW s -> 0 <= ds_strstart s -> 0 <= ds_insert s -> E = ds_strstart s + ds_lookahead s -> E <= 65536 ->
  KX Ins (ds_strstart s) (ds_strstart s - ds_insert s) E s -> FWQ s ->
  exists Ins4,
    KX Ins4 (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E (DeflInvSlow2.slow_front s)
    /\ SW (DeflInvSlow2.slow_front s)
    /\ ds_strstart (DeflInvSlow2.slow_front s) = ds_strstart s
    /\ ds_lookahead (DeflInvSlow2.slow_front s) = ds_lookahead s
    /\ ds_insert (DeflInvSlow2.slow_front s) = ds_insert s
    /\ ds_prev_length (DeflInvSlow2.slow_front s) = ds_match_length s.
Proof.
  intros s Ins E W S0 I0 EE E16 K Q. unfold DeflInvSlow2.slow_front.
  destruct (Z.leb_spec MIN_MATCH (ds_lookahead s)) as [L|L].
  - assert (Z0 : ds_insert s = 0) by (unfold FWQ, FWQ0 in Q; lia).
    set (h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 2))).
    pose proof (insert_string_eq s (ds_strstart s) h eq_refl) as IE.
    destruct (insert_string s (ds_strstart s)) as [s1 hh]. cbn [fst] in IE. subst s1.
    assert (Hh : 0 <= h < ds_hash_size s) by (apply ih_range; exact W).
    unfold MIN_MATCH in L.
    pose proof (ins_chain_kx s (ds_strstart s) h Ins (ds_strstart s) (ds_strstart s + 1)
                  (ds_strstart s - ds_insert s) (ds_strstart s + 1 - ds_insert s) E E K W Hh
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold MIN_MATCH; lia)) as K1.
    pose proof (SW_ins_chain s (ds_strstart s) h W) as W1.
    set (s1 := ins_chain s (ds_strstart s) h) in *.
    destruct (slow_front2_f s1 hh) as (F & PLe).
    destruct (fq_eqs _ _ F) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    exists (fun q => Ins q \/ q = ds_strstart s).
    split; [apply (KX_by _ _ _ _ s1); [exact K1 | unfold khk; rewrite F1, F2, F3, F4; reflexivity]|].
    split; [exact (SW_fq _ _ F W1)|].
    split; [rewrite F5; reflexivity|]. split; [rewrite F6; reflexivity|]. split; [rewrite F7; reflexivity|].
    rewrite PLe. reflexivity.
  - destruct (slow_front2_f s NIL) as (F & PLe).
    destruct (fq_eqs _ _ F) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    exists Ins. cbv beta iota.
    split; [apply (KX_by _ _ _ _ s); [apply (KX_mono _ _ _ _ _ _ _ _ K); lia | unfold khk; rewrite F1, F2, F3, F4; reflexivity]|].
    split; [exact (SW_fq _ _ F W)|].
    split; [exact F5|]. split; [exact F6|]. split; [exact F7 | exact PLe].
Qed.

(* ===================================================================== *)
(** ** sdispatch *)
Lemma sdispatch_k : forall s Ins E,
  SW s -> 0 <= ds_strstart s -> 0 <= ds_insert s -> 0 <= ds_lookahead s ->
  E = ds_strstart s + ds_lookahead s -> E <= 65536 ->
  (MIN_MATCH <= ds_prev_length s -> 1 <= ds_strstart s /\ ds_prev_length s <= ds_lookahead s + 1) ->
  KX Ins (ds_strstart s + 1) (ds_strstart s + 1 - ds_insert s) E s -> FWQ s ->
  PH3 (fst (sdispatch s)) /\ FWQ (fst (sdispatch s)).
Proof.
  intros s Ins E W S0 I0 L0 EE E16 SL K Q. unfold sdispatch.
  (* the two arms without a winning previous match: one byte forward, lookahead - 1 *)
  match goal with |- PH3 (fst (if ?c then ?A else ?B)) /\ _ => assert (REST : PH3 (fst B) /\ FWQ (fst B)) end.
  { destruct (negb (ds_match_available s =? 0)).
    - (* the held-back byte goes out as a literal *)
      match goal with |- context [tr_tally_lit s ?c] =>
        pose proof (fq_tally_lit s c) as FT; destruct (tr_tally_lit s c) as [t bf] end.
      cbn [fst] in FT.
      assert (FT' : fq (if bf then flush_block_only t 0 else t) = fq s)
        by (destruct bf; [rewrite fq_flush_block_only|]; exact FT).
      cbv beta iota zeta.
      set (t' := if bf then flush_block_only t 0 else t) in *.
      destruct (fq_eqs _ _ FT') as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9).
      match goal with |- context [cs_avail_out (ds_strm ?x)] => set (r := x) end.
      assert (R1 : ds_strstart r = ds_strstart s + 1) by (unfold r; dsr; rewrite T5; reflexivity).
      assert (R2 : ds_lookahead r = ds_lookahead s - 1) by (unfold r; dsr; rewrite T6; reflexivity).
      assert (R3 : ds_insert r = ds_insert s) by (unfold r; dsr; exact T7).
      assert (Pr : PH3 r).
      { exists Ins. apply (KH_of_KX Ins _ _ _ s r K); [unfold khk, r; dsr; rewrite T1, T2, T3, T4; reflexivity
                                                     | rewrite R1; lia | rewrite R1, R3; lia | rewrite R1, R2; lia]. }
      assert (Qr : FWQ r) by (apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3]).
      destruct (cs_avail_out (ds_strm r) =? 0); cbn [fst]; split; assumption.
    - (* the first byte is held back *)
      cbv zeta. cbn [fst].
      match goal with |- PH3 ?x /\ _ => set (r := x) end.
      assert (R1 : ds_strstart r = ds_strstart s + 1) by reflexivity.
      assert (R2 : ds_lookahead r = ds_lookahead s - 1) by reflexivity.
      assert (R3 : ds_insert r = ds_insert s) by reflexivity.
      split.
      + exists Ins. apply (KH_of_KX Ins _ _ _ s r K); [reflexivity | rewrite R1; lia | rewrite R1, R3; lia
                                                     | rewrite R1, R2; lia].
      + apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3]. }
  destruct (Z.leb_spec MIN_MATCH (ds_prev_length s)) as [Hp|Hp];
    [destruct (Z.leb_spec (ds_match_length s) (ds_prev_length s)) as [Hq|Hq] |]; cbn [andb].
  - (* the previous match wins *)
    destruct (SL Hp) as (S1 & PL1). unfold MIN_MATCH in Hp.
    assert (P32 : 2 ^ 32 = 4294967296) by reflexivity.
    assert (Emi : wrap32 (ds_strstart s + ds_lookahead s - MIN_MATCH) = E - 3)
      by (unfold MIN_MATCH; rewrite wrap32_id by lia; lia).
    rewrite Emi.
    match goal with |- context [tr_tally_dist s ?d ?l] =>
      pose proof (fq_tally_dist s d l) as FT; pose proof (kp_prev_length _ _ (kp_tr_tally_dist s d l)) as PT;
      destruct (tr_tally_dist s d l) as [t bf] end.
    cbn [fst] in FT, PT.
    assert (PT' : ds_prev_length t = ds_prev_length s) by exact PT.
    destruct (fq_eqs _ _ FT) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9).
    pose proof (SW_fq s t FT W) as Wt.
    cbv zeta.
    match goal with |- context [deflate_slow_insert _ ?x (E - 3)] => set (b := x) end.
    assert (B1 : ds_prev_length b = ds_prev_length s - 2) by (unfold b; dsr; rewrite PT'; reflexivity).
    assert (B2 : ds_strstart b = ds_strstart s) by (unfold b; dsr; exact T5).
    assert (B3 : ds_lookahead b = ds_lookahead s - (ds_prev_length s - 1))
      by (unfold b; dsr; rewrite T6, PT'; rewrite wrap32_id by lia; reflexivity).
    assert (B4 : ds_insert b = ds_insert s) by (unfold b; dsr; exact T7).
    assert (Kb : KX Ins (ds_strstart b + 1) (ds_strstart b + 1 - ds_insert b) E b).
    { rewrite B2, B4. apply (KX_by _ _ _ _ s); [exact K|]. unfold khk, b. dsr. rewrite T1, T2, T3, T4. reflexivity. }
    assert (Wb : SW b) by (apply (SW_by t); [reflexivity | exact Wt]).
    destruct (slow_insert_kx (Z.to_nat (ds_prev_length b)) b (E - 3) Ins E
                ltac:(rewrite B1, Z2Nat.id by lia; reflexivity) ltac:(rewrite B1; lia) Wb ltac:(rewrite B2; exact S0)
                ltac:(unfold MIN_MATCH; lia) E16 ltac:(rewrite B4; exact I0)
                ltac:(rewrite B4, B2; intros X; unfold FWQ, FWQ0, MIN_MATCH in Q; lia) Kb)
      as (Ins' & Kc & Sc & Lc & Ic).
    set (c := deflate_slow_insert (Z.to_nat (ds_prev_length b)) b (E - 3)) in *.
    match goal with |- context [flush_block ?x 0] => set (r := x) end.
    assert (R1 : ds_strstart r = ds_strstart s + ds_prev_length s - 1) by (unfold r; dsr; rewrite Sc, B1, B2; lia).
    assert (R2 : ds_lookahead r = ds_lookahead s - (ds_prev_length s - 1)) by (unfold r; dsr; rewrite Lc; exact B3).
    assert (R3 : ds_insert r = ds_insert s) by (unfold r; dsr; rewrite Ic; exact B4).
    assert (Pr : PH3 r).
    { exists Ins'. apply (KH_of_KX Ins' _ _ _ c r Kc); [unfold khk, r; dsr; reflexivity | | | ].
      - rewrite R1, Sc, B1, B2. lia.
      - rewrite R1, R3, Sc, Ic, B1, B2, B4. lia.
      - rewrite R1, R2. lia. }
    assert (Qr : FWQ r) by (apply (FWQ_le s); [exact Q | rewrite R2; lia | exact R3]).
    pose proof (fq_after_tally r bf) as FA.
    split; [exact (PH3_fq _ _ FA Pr) | exact (FWQ_fq _ _ FA Qr)].
  - (* the current match is longer: as with no previous match *)
    exact REST.
  - exact REST.
Qed.

(** slow_p1, from a state with its sizes and ranges and the spine's fact on the previous match *)
Lemma slow_p1_k : forall ws hs s, fw_wf ws hs s -> (exists k, 0 <= k /\ ws = 2 ^ k) ->
  (MIN_MATCH <= ds_match_length s -> 1 <= ds_strstart s /\ ds_match_length s <= ds_lookahead s + 1) ->
  PH3 s -> FWQ s ->
  PH3 (fst (slow_p1 s)) /\ FWQ (fst (slow_p1 s)).
Proof.
  intros ws hs s HW POW SL (Ins & K) Q.
  pose proof (SW_of_wf ws hs s HW POW) as W.
  pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_wsr _ _ _ HW) as Lws.
  pose proof (wf_look _ _ _ HW) as Vlook.
  destruct (slow_front_k s Ins (ds_strstart s + ds_lookahead s) W ltac:(lia) ltac:(lia) eq_refl ltac:(lia) K Q)
    as (Ins4 & K4 & W4 & S4 & L4 & I4 & P4).
  rewrite DeflInvSlow2.slow_p1_front.
  set (s4 := DeflInvSlow2.slow_front s) in *.
  apply (sdispatch_k s4 Ins4 (ds_strstart s + ds_lookahead s) W4).
  - rewrite S4. lia.
  - rewrite I4. lia.
  - rewrite L4. lia.
  - rewrite S4, L4. reflexivity.
  - lia.
  - rewrite P4, S4, L4. exact SL.
  - rewrite S4, I4. exact K4.
  - apply (FWQ_le s); [exact Q | rewrite L4; lia | exact I4].
Qed.

(* ===================================================================== *)
(** ** one pass, the loop, deflate_slow: the model invariant of every loop state from the spine *)
Section SLOWK.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : tfb_safe_stmt.
  Hypothesis TR : tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.

  (** the spine's fact on the previous match, at a loop state *)
  Lemma drun_slf : forall s, DRUN 3 0 true s -> 4 <= ds_level s -> lz_strat s ->
    MIN_MATCH <= ds_match_length s -> 1 <= ds_strstart s /\ ds_match_length s <= ds_lookahead s + 1.
  Proof.
    intros s D Hlv Hst Hm. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    destruct (di_slow _ _ _ _ I eq_refl Hlv Hst Hm) as (A & _ & B). split; [exact A | exact B].
  Qed.

  Lemma strip_k : forall s, DRUN 3 0 true s -> 4 <= ds_level s -> lz_strat s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_slow_body s flush)) /\ FWQ (fst (deflate_slow_body s flush)).
  Proof.
    intros s D Hlv Hst P Q.
    destruct (ZdPhFastU.drun_wf ws hs PBL ILEN OCAP tot0 3 true s ltac:(lia) D) as (WF & POW & Hhm & Hih).
    rewrite deflate_slow_body_eq.
    destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hl|Hl].
    - (* fill_window first; the spine's invariant of the filled state *)
      pose proof (fill_window_ph3 ws hs s WF Hl Hhm Hih POW P) as P1.
      pose proof (fill_window_q ws hs s WF Hl Hhm Hih POW Q) as Q1.
      assert (Wd : dwin 3 true ws hs ILEN s) by (eapply DeflInvFast.drun_dwin; exact D).
      pose proof (fw_run _ _ _ _ _ _ Wd Hl) as FR. cbv zeta in FR. destruct FR as (W1 & Z1 & _).
      assert (D1 : DRUN 3 0 true (fill_window s))
        by (unfold DRUN in *; eapply DeflInvFast.dwin_drun; [exact D | exact W1 | exact Z1]).
      pose proof (dwin_fw_wf _ _ _ _ _ _ W1) as WF1.
      assert (Hlv1 : 4 <= ds_level (fill_window s)) by (rewrite (fw_level _ _ Z1); exact Hlv).
      assert (Hst1 : lz_strat (fill_window s)) by (unfold lz_strat; rewrite (fw_strategy _ _ Z1); exact Hst).
      pose proof (drun_slf (fill_window s) D1 Hlv1 Hst1) as SL1.
      cbv zeta.
      set (s1 := fill_window s) in *.
      destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && (flush =? Z_NO_FLUSH)); [cbn [fst]; split; assumption|].
      destruct (Z.eqb_spec (ds_lookahead s1) 0) as [E0|E0]; [cbn [fst]; split; assumption|].
      exact (slow_p1_k ws hs s1 WF1 POW SL1 P1 Q1).
    - exact (slow_p1_k ws hs s WF POW (drun_slf s D Hlv Hst) P Q).
  Qed.

  Lemma sloop_k : forall n s, DRUN 3 0 true s -> 4 <= ds_level s -> lz_strat s ->
    DeflInvFast.lzm s < Z.of_nat n -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_slow_loop n s flush)) /\ FWQ (fst (deflate_slow_loop n s flush)).
  Proof.
    induction n as [|n IH]; intros s D Hlv Hst HM P Q.
    { cbn [deflate_slow_loop fst]. split; assumption. }
    rewrite deflate_slow_loop_step.
    first [ pose proof (DeflInvSlow2.strip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush Hflush s D Hlv Hst) as [_ TP]
          | pose proof (DeflInvSlow2.strip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s D Hlv Hst) as [_ TP] ].
    pose proof (strip_k s D Hlv Hst P Q) as [P1 Q1].
    destruct (deflate_slow_body s flush) as [s1 o]. cbn [fst] in P1, Q1.
    destruct TP as [[EL ES] TP].
    destruct o as [| |bs]; cbn [fst]; [| split; assumption | split; assumption].
    destruct TP as [D1 M1].
    apply (IH s1 D1); [rewrite EL; exact Hlv | unfold lz_strat; rewrite ES; exact Hst
                      | rewrite Nat2Z.inj_succ in HM; lia | exact P1 | exact Q1].
  Qed.

  (** deflate_slow keeps the three-bound fact and FWQ *)
  Theorem slow_k : forall s, DRUN 3 0 true s -> 4 <= ds_level s -> lz_strat s -> PH3 s -> FWQ s ->
    PH3 (fst (deflate_slow s flush)) /\ FWQ (fst (deflate_slow s flush)).
  Proof.
    intros s D Hlv Hst P Q. unfold deflate_slow.
    pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
    assert (HM : DeflInvFast.lzm s < Z.of_nat (lz_fuel s)).
    { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL).
      rewrite Z2Nat.id by lia. lia. }
    pose proof (sloop_k (lz_fuel s) s D Hlv Hst HM P Q) as [P1 Q1].
    first [ pose proof (DeflInvSlow2.sloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush Hflush (lz_fuel s) s D Hlv
                          Hst HM) as [_ LP]
          | pose proof (DeflInvSlow2.sloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush (lz_fuel s) s D Hlv Hst HM)
              as [_ LP] ].
    destruct (deflate_slow_loop (lz_fuel s) s flush) as [s1 r]. cbn [fst] in P1, Q1.
    destruct LP as (EL & ES & LP).
    destruct r as [bs|]; [cbn [fst]; split; assumption|].
    destruct LP as (D1 & L1 & NF).
    (* the loop broke with lookahead = 0: the held-back literal, insert := min(strstart, MIN_MATCH - 1), the tail *)
    cbv zeta.
    match goal with |- context [set_insert ?x _] => set (s2 := x) end.
    assert (F2 : fq s2 = fq s1).
    { unfold s2. destruct (negb (ds_match_available s1 =? 0)); [| reflexivity].
      match goal with |- context [tr_tally_lit s1 ?c] =>
        pose proof (fq_tally_lit s1 c) as FT; destruct (tr_tally_lit s1 c) as [t bf] end.
      cbn [fst] in FT. transitivity (fq t); [destruct t; reflexivity | exact FT]. }
    pose proof (PH3_fq _ _ F2 P1) as P1'. pose proof (FWQ_fq _ _ F2 Q1) as Q1'.
    destruct (fq_eqs _ _ F2) as (_ & _ & _ & _ & _ & L2 & _).
    assert (L1' : ds_lookahead s2 = 0) by (rewrite L2; exact L1).
    set (v := if ds_strstart s2 <? MIN_MATCH - 1 then ds_strstart s2 else MIN_MATCH - 1).
    assert (P2 : PH3 (set_insert s2 v)).
    { destruct P1' as (Ins & HC & HB & HE). exists Ins.
      assert (X0 : forall p, Ins p -> 0 <= p < ds_strstart s2) by exact (proj1 HC).
      unfold KH, KX. dsr. split; [exact HC | split; [| exact HE]].
      intros p Hp. pose proof (HE p Hp) as B3. pose proof (X0 p Hp) as B0. rewrite L1' in B3.
      unfold v. unfold MIN_MATCH in *. destruct (Z.ltb_spec (ds_strstart s2) (3 - 1)); lia. }
    assert (Q2 : FWQ (set_insert s2 v)).
    { unfold FWQ. left. dsr. rewrite L1'. unfold MIN_MATCH. lia. }
    pose proof (fq_deflate_tail (set_insert s2 v) flush) as FT.
    split; [exact (PH3_fq _ _ FT P2) | exact (FWQ_fq _ _ FT Q2)].
  Qed.
End SLOWK.
