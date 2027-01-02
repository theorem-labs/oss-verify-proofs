(*              (the RDI text's projections, item (c),           ): BSLIBV0's held-bits half. A deflate_core_g result
   at INIT_STATE or GZIP_STATE came out of the front's early returns (f1's checks, f2's pending flush or its
   BUF_ERROR), which only lower bi_valid (bi_flush) or leave it alone: the header states always leave INIT / GZIP (the
   zlib header sets BUSY, the gzip header BUSY or EXTRA, the record states NAME / COMMENT / HCRC / BUSY), f2 hands the
   blocks a FINISH state or none, and the blocks and the tail keep the status or set FINISH. So
   `status (result) in {INIT, GZIP} -> bi_valid (result) <= bi_valid (input)`. Status is pushed through each step
   by generalizing it from the inside out, as ZdRdiDeflLfU does for last_flush. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdHdrpU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdHdrpApiU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqDeflateU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdRdiIbvU () := KReplay.lz_vm "##]yI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel8GzHeader9gz_h!s0$00!t#g<DeflateState=d!s3%_state00C56Stdlib6ZArith6BinInt1Z3eqbC!tLs9ds_gzheadK47Corelib7Numbers7BinNums1Z01I!sD+4Init9Datatypes4bool00!sF25Logic2or!s@;eq!s@/!t@60!uaxstatusC!uC;3fst!u`<6option!uH4!v&-prod00!t,<4neg!x1u:ds_pending!t&g9!t&&Lz=flush!t&o!u-1set!wW'!t&s8put_byte!t$u!u+%rm!v-ucset_adler!t&t7!{b$!u'i!y7,:crc32_init!#3D?2!sD=8positive01!sKG3!sKG2!xcuds_level!#3@<orb!#7`<le!~Uh6ZIface>Z_HUFFMAN_ONLY!udt;!yC%ategy!uJ>t!#4yt7OS_CODE!|juBUSY_STATEK!#7d@1!tJt>set_last_flush!|8@3K!#9tB1!y_n4Z_OK!t@D!|]u;set_gzindex!t'g!#C/'8gzh_hcrc!#5>nGz;crc!#;M&!#>;<list!#@Eh!#EO-h_extra!}>=add!vbutext!s|uname!s|p;gzh_comment!v@<4lan!vAwime!tB<6shiftr!tDp6gzh_os!szp=!yw+_len!~GuEXTRA!#6v7!#I~+1C;!tEU4D17b2DU2Zd9ZdRdiIbvU5st_fpK!}XA2I4!w{&9micromega:ZM!s1';!x8%!tU$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!v2<3nat!sEC1!u|N1!wDB!sr76VarMap1t03!sD@!sbA!xF7!sD,!x875Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!#8t<uni!t\?4kind!u`8!t|34K!t|L1!y_>5PExpr!z|F3Op2!xM?!uO$!t8F!uRG6!v}<8B!sJ&C!zR@CZ!sT$Checker_sound!u1=bool01!sxA=!sx0C!z&<4fi!#9dh!#?e+E!#[h&gzip!#\w%_g".
Local Open Scope Z_scope.

Definition NIG (t : deflate_state) : Prop := ds_status t <> INIT_STATE /\ ds_status t <> GZIP_STATE.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac ifsE := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => let B := fresh "B" in destruct b eqn:B end end).
Local Ltac stconst := unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE,
  FINISH_STATE in *.

(*             speed: status through set_last_flush and bi_flush as lemmas (g10: st_fp's ifs over the zeta-expanded,
   fully unfolded body 3.3 s u; st_extra_loop's exact X unfolded xtrip to see through set_last_flush, 5.3 s + Qed 5.0 s) *)
Lemma st_slf : forall s v, ds_status (set_last_flush s v) = ds_status s.
Proof. intros s v. reflexivity. Qed.
Lemma st_bif : forall s, ds_status (bi_flush s) = ds_status s.
Proof. intros s. unfold bi_flush. ifs; reflexivity. Qed.

Lemma st_fp : forall s, ds_status (flush_pending s) = ds_status s.
Proof.
  intros s. rewrite <- (st_bif s). unfold flush_pending, tr_flush_bits. cbv zeta.
  generalize (bi_flush s) as s1. intros s1. ifs; reflexivity.
Qed.

(** status through the header steps, from the inside out (as ZdRdiDeflLfU's lfgen) *)
Local Ltac stgen T E := let H := fresh "S" in pose proof E as H; revert H; generalize T; intros ? ?.
Local Ltac stg1 := match goal with
  | |- context [flush_pending ?x] => is_var x; stgen (flush_pending x) (st_fp x)
  | |- context [hcrc_update ?g ?x ?b] => is_var x; stgen (hcrc_update g x b) (ZdHdrpU.hp_hc_st g x b)
  | |- context [puts ?x ?l] => is_var x; stgen (puts x l) (ZdHdrpU.hp_puts_st l x)
  | |- context [set_status ?x ?v] => is_var x; stgen (set_status x v) (eq_refl : ds_status (set_status x v) = v)
  | |- context [copy_extra ?g ?x ?n] => is_var x;
      stgen (copy_extra g x n) (eq_refl : ds_status (copy_extra g x n) = ds_status x)
  | |- context [?F ?x ?v] => is_var x;
      lazymatch F with
      | set_last_flush => idtac | set_strm => idtac | set_gzindex => idtac | set_pending => idtac
      | set_pending_buf => idtac | set_wrap => idtac | put_byte => idtac | putShortMSB => idtac | crc_pending => idtac
      end;
      stgen (F x v) (eq_refl : ds_status (F x v) = ds_status x)
  end.
Local Ltac stgo := repeat stg1; cbn [fst snd] in *; stconst; lia.
Local Ltac stcase := repeat (cbv beta iota; match goal with
  | |- context [if ?b then ?x else _] =>
      lazymatch b with true => fail | false => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct b
        | (_ * _)%type => destruct b
        end end
  | |- context [match ?o with Some _ => ?x | None => _ end] =>
      lazymatch o with Some _ => fail | None => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct o
        | (_ * _)%type => destruct o
        end end
  end).

Lemma st_zlib : forall s, ds_status (fst (deflate_zlib_header s)) = BUSY_STATE.
Proof. intros s. unfold deflate_zlib_header. cbv zeta. stcase; stgo. Qed.

Lemma st_gzg : forall gzh s, ds_status (fst (deflate_gzip_header_g gzh s)) = BUSY_STATE \/
                             ds_status (fst (deflate_gzip_header_g gzh s)) = EXTRA_STATE.
Proof. ltac2:(KReplay.run1z (kr_t_ZdRdiIbvU ()) [] "#%;Fp%1p%2p%3p%4p%5p'2g0000g001IS10g002jS11g003Gf0O1g004bS12O2S13g005@S14Q14g005`S15g006:S16g006TS17g0072S18g008MS19Q!sz$8jS1:Q17O1!sa%9LQ10Q!s9&O2S1;f0Q14Q1;g009lS1<Q!tR$:JS1=g00;fS1>g00=BS1?g00>^S1@Q!s%=g00@8S1Af2g00ARS1Bg00BnS1Cf2!uJ$DGS1DO!uL$Eg00E`S1Fg00F>S1GQ!s%'g00FcS1HO1O1S1IO1S1JO1S1KO1S1LO2Q1F!sO+GHS1M!s4$M!s%'!s^&NO1S1OO1!s4%P!s,%Q!sd&OO1S1RO2S1SQ12O2!s'7S1T!v:$7!v2%GmS1UQ1TO1S1V!tQ'N!s}%W!s}&!tL,X!sa%g00IGS1Yg00IdS1Zg00JAS1[g00K[S1\!sv$O2g00M8S1]Q1VQ1XO2!su&!u9$^Q12n010!s#$20000!s40!sd&US1_!s0$NnS1`O2O1S1aO1!u?$!w@$PJS1b!xl-g00PjS1cQ1ag00RJS1d!u3%2g00Rh!u2%SJO2S1eO4Q!sb0!sZ%TZS1f!y`%4!ta-101!sT3?g00U<S1g!v3$0Q!y}'VYS1hf3!tu+S1ig00WoS1jQ1:g00YIS1k!sk&0g00YiS1l!sW%@!s%FAf3Q1BQ1C!sY%!z7&mQ!y[%!xz$!xr$ng00[@S1oQ!s%,!xg%!tw&[]S1pf4!tw+!wd$H!s5$!wa1S1q!sa/Q1h!s\0X!sW4O2!vE$!u['7Q1l!sX%^Q12i201xi211ln1011!sW$21012100S1r!sb3g00]3S1s!sg%RQ12!s]7t!s]6^IS1u!s]%!{+%!|F$S1v!sj:wO2!y>$_bS1xg00`@S1y!sf+!~$+K!}4%O1S1zO2S1{O2Q!sV$aVS1|Q!sY'RO2Q!sG%}!sG$Q!sB-v!sB+~!sB4F!~S-G!}0&!t>&20!s^'21O2S22!~$+Q1UQ22O1S23Q!}n%!}a&Q1YQ1ZQ1[Q1\!sH$O2Q1]Q23!}H+!}@E!uT%b6S24!tq%!tP$5!s?'cJS26!s?-7!uI+!s='!v%+28O2!{<:SQ!zg:Q1p!|[-!zb=29!s\'i!zQK3!zQ'!x|62:!sX5s!sX%!zB:2;!sX5u!sX%!z0:2<!wI%xQ1y!sO%!vC$=!y&/3!v_1>!sB4!yb+2?!sB3!yF-@O2S2A!yF1AO1S2B!yF?A!yF+B!yFQQ24!uG-CO2S2D!uw/112101S2E!#:7$2E!#6i2!}@%deS2FO2Q!#789O3O1S2GQ1`O3Q16Q17Q2GQ2FO3O2f!#77%Q1=Q1>Q1?!#6R?@Q1Af1!#6U%1O!#6U&!#6R22H!#<F<2I!v|1IO1S2J!v|?I!v|+J!v|P_O2Q!#;T%2K!|$+S2L!t3$4Q15!v'&18Q19!#:R/4Q!#AS$!#:h0c!v@@n!uj>M!uj1MO1S2N!uj?M!uj+N!uj\OQ!#=l'Q!#=]52O!yFAP!yF0P!yF+g00fBS2Q!vX'EO1S2!}0$!sP%RQ18f2O1O3S2SeS2TQ2S!tF$!w2&f0O1Q18f4!sI%UQ!sq,@f1!ya$O1S2V!sx,VQ18f1!sU%WeS2XQ2W!sx73!sI%Y!sx3Q!sx%Z!sx,Z!sx-[eS2\Q2[Q10Q!sb5R!sb%]!sb,]!sb-^eS2_Q2^!sb9!z-&`!sb,`!sb-aeS2bQ2a!sb'!s2S!t:1!yu,!}N%!yq;!tL$!yp$!sP'!ytI0!uB%c!uB,c!uB-deS2eQ2d!tj9_!sb%f!sb,f!sb-geS2hQ2g!sb4?f1!{2+i!sb,i!zV$S2jeS2kQ2j!xx5!sE$lg00f\S2m!u\%!~G+>!tF$1!tO-n!tH4cf1!|J,O1S2o!tM,o!s`-peQ2p!sd&17!s%%g00gkS2qg00hKS2rg00i7S2sg00icS2t!sI%jLS2u!s1%k5!s_$!t='S2vg00kVS2w!sF%l?S2xQ!s%'g00l^S2y!#@w$zO1S2{!s]%|O3Q!t,$Q!t$$Q2vQ!si$Q2{O2S2}O3S2~!sH:zO2S30O3S31!s9'xQ!t3$2S32O3O3S33O3g00m=S34O2S35Q2qQ2rQ!s/+2s!t''|!s/'}!s/&30Q!sl'6O3Q34O2g00miS37Q2rO1O3O3O3Q1k!s4$g00nIS38!s`$8!u{%ngS39Q17O1f3!s;%Q!s6+g00oES3:Q17f2O2S3;O4O4f1!sN3!s65!sY$3O2O4O4O4g00ocS3<!sE$g010AS3=g010eS3>!s;'1PS3?g011oS3@Q3@g012OS3Ag012oS3BQ!sQ&Q3?Q!sG$Q!sB$3SS3C!uA$14>S3D!xa$HO2S3Eg014aS3FQ!s<&JO2S3GO4g015HS3HO7Q1fQ3@O1Q3=!t,7Q!tD9Q!t?$Q3GQ!t&,MQ1IO1S3IO2S3JO4Q!t,eJQ3Fg015hS3K!t2$F!#T?+3I!#Hb'3LO2S3M!tA2g016K!tCVE!uJ$!st+!sSG!tk+PO1S3NO2!sc&S3OO7S3PO8S3QO8O8g016o!sv,AO2S3Rg017Qf0f2Q2QQ14g018CS3S!~u&!s6$cf0f2O2Q3SO3dg019O!t@$2f1O3O4S3Ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$!#4#%!s%$6Q17!tV$!#=O%f3!s2/Q3LO3S3UQ15Q3U!s<,NO3O2pB1000!s+2125!s+$6!s+$7f0Q18f5!#6=$8!s,%2O1f1f4f7O6i287__arith!u:$8!#BB-!#7-$!#?9+!s8&!#?=$S3Ve!#Bo>!#@H-f1Q1eO4O3O1S3W!sy/3W!su&ei293S1!vL%9i2:3d!s3&:Q1cf2!#6m+f0O2!tz$9i2;3S1!w5%;i2<3d!s3&<Q1>!u\$!sQ';i2=3S10!sD$=i2>3d!s3&>Q1?f!#B`$S3X!sW+=i2?2S9!sI$?i2@2d!s2%@Q1@f!#C<$S3Y!sU+?i2A2S8!sI$Ai2B2d!s2%B!sU&!#>&,2!#>&?2!#>&,2!#>&OS3Z!t]+Ai2C2S7!tQ$Ci2D2d!s2%D!t]&2O2S3[!sU+Ci2E2S6!sI$Ei2F2d!s2%FQ!sK-Ei2G2S5!s?$Gi2H2d!s2%H!sK/Gi2I2S4!s?$Ii2J2d!s2%J!sK/Ii2K2S!{p%Ki2L2d!s2%L!sK/Ki2M2S!xp%Mi2N2d!s2%N!u9&RO2S3\!sU+Mi2O2S!xl%Oi2P2d!s2%P!sU&QO2S3]!sU+Oi2Q2S!xp%Qi2R2d!s2%R!sU&LO2S3^!sU+Qi2S1S!sH$Si2T1d!s1$TQ1m!sI+SQ!#G]'2UQ!#Fo'2YQ!#F%/!#EQ-!#Dy^!#CA-!#Bi-!#B=&2lQ!#A~%!#Ac'!#3v$!#>8'36Q34O2!s7-3!s72!#>Q%!#?h&!#?O+yO2O3S3_!#>W%Q!#>R7Q!#>M,!#=X'2!s65!#>9'!s9%O4Q!#=f%!#:{X!#91$!#;o4QO8Q3RQ3T!wt$!wz%3!s+$!z`%!{3%!#4z$!#7<+1!#70'2!#70%`Q15Q3`!s<,!#706!#7&'!#6|/!#6u%O4!tE$8Q!#6?Q!#O`&!#6D$a!#6D/a!#7;'be!u?$;!s+$!#5^4!s=$=!s+$>Q!#5F-!s9$?!s+$@Q!#50-!s9$A!s+$BQ!#3j-!s9$C!s+$D!}p/!s9%E!s+$!#3H0!s9$G!s+$!#3<0!s9$I!s+$!#300!s9$K!s+$!~|1!s9$M!s+$NQ!~f/!s9$O!s+$PQ!~P/!s9$Q!s+$RQ!~:/!s9$!~;%!~01i2U1bn0112U01!#Sn$!s?$U!#W-BQ2L!#W/42K!#U3AK!#U3?3c!x_0c!#;}&!#i/+2O!#Qw'3d!#Y#D!#la1Q!#l\&f0Q1j!#`|/0!#i['@!s%FAf4!#\\%!sY$!#l3$3e!#\_23f!#dE>5O!#dED3!u#%7f!#koK!s|$!#dD8!sU5s!sU%!#dA93h!sX5u!sX%!#dA93i!#dA,!sO$zO2S3jO!#ca,!t@%O!#ca%3k!sB4!#dA'3l!sB3!#dA+3mO2S3n!#]W/3nO1S3o!#]W=3n!#?a&3o!#dAT!uG,p!s:&6!s:+O!#jT,!uX0O!#jQ:n!y21!#qZ%f0!xW;rO2Q!#p7$w!s|%{O2Q!#n\$~O2Q21O2S3q!v/1qO1S3r!v/?q!v/+r!v/O25O2!#g853s!#b=$3s!~<1!s<%!#g30!~P%t!~P0t!#f},!#lO%!z=+O1S3u!zM0!~VQ!~N2f0!~@@!s%+Af5!~I&!xE$!~I&v!~I4w!~I?6O!~IFx!wG$!}#1f!#oI<3yO!~-6!t8$!~-;z!sX5u!sX%!~-;{!~--6!{Q&S3|O!}N-6!{T/S3}!sB4!~-,~!sB3!~-,40O2S4!#ah/Q41O1S42!z}>4!#am'42!~-U!uG+43!s:&6!s:-4O!~1-!u[145O!~4:!#8@13g!xB70!xB<46O2Q3hO2Q!#6H%3jO2Q3kO2Q3lO2Q3mO2S47!vD17O1S48!vD?7!vD+8!vDO3p!~C7!#m\,!~/649!~//49!~/-!uw&!#cV'3vO1S4:O!#cJ&4:!#Dv%O3S4;eS4<Q4;Q!#jo57!sI%=!#KHH!#fs0!}Z=B!}ZF4>!x>&^O!}26B!}2>4?!sX5u!sX%!}2:4@O!#@w$4A!vA,A!#fe+4BeQ4B!u\9!}f$E!{1&!sk%C!sk,C!sk-DeS4EQ4D!sn<!}b$H!{e/!sv%F!sv,F!sv-GeS4HQ4G!svAK!~v/!sv%I!sv,I!sv-JeS4KQ4J!svAN!#3R-!sv%L!sv,L!sv-MeS4NQ4MQ!#Pr5!t&324fT!vb0O!sz,O!sz-PeS4QQ4P!sn<6fW!sn0!#tE+4R!sn-SeS4TQ4S!ub>26fZ!wR5U!sv,U!sv-VeS4WQ4V!sv4jf!#Gl'4X!sb,X!sb-YeS4ZQ4Y!sb4g!sb-[!sb,[!sb-\eS4]Q4\!sb4?f1Q2F!sb%^!sb,^Q2FO3S4_eS4`Q4_!~R4!sE%aQ!#U1/_!#TF1!#TB+:Q17f1O2!#SkCO!#SA+P!#SAB!t]$6!#7e$3NO3!#?e'f1Q3L!#SI'1!#S32125!#S#$2O1f1!#N5%!#Rv$3beS4bi2V3S1!t4%Vi2W3d!s3&W!#`D$2FO2S4c!#Nq'Vi2X3S1!#\=$Xi2Y3d!s3&YQ1g!#^8&4d!sW+X!sC$!#`i$:Q1j!sI+e!sI+!sC%!#SV'@f!#;A,[!z-1S4f!#Sp9!s]'26fX!{U+S4g!#T-9!sU+4fU!sU-h!#TDR!t|-1yfO!~h1S4i!#Tb9!s]1L!#4?0S4j!#U$9!s]1I!v:3k!#UF9!s]+yfF!uc-l!#U\9!sU%!#:J<CO!#:JEm!#:J>!sh$!#:J:n!sX5u!sX%!#:J:oO2!#i',!#W`|Af6!#H\%6O!#H\'4p!#Wv+!sO$1!#3<$!#3~'mO1S4q!#3w+qQ!$&u'4reS4sQ4r!#?O6!#?r%t!#?Op@!x'Gu!x'&2!x'7@!x'?v!x'7@!x'?w!#9>&x!vA,x!#7v,yeQ4y!#?O=!y0$!#:''z!sk,z!sk-{eS4|Q4{!#=_@!|'$!#:{0}!sv,}!sv-~eS50Q4~!svA!}W$!#?O/51!sv+5!$&M,52eS53Q52!svAL!#?O354!sv,4!sv-5eS56Q55!#?OIR!vb/57!sz,7!sz-8eS59Q58!sn&!#=7-!#<_-!#<3'4aQ4b!{x$!#8L&!#9>,!#8B0!#8~,!#7|0!#8t,!#7f;S!u3+S5:!#7f`M!#7f15;!#7fGJ!xV1S5<!#7fGG!z,1S5=!#7fDD!uc->!#7fYA!~aF5?!~a?A!~a>5@!~a7A!~a>5A!#7f~!#7f+3!yc,Si2Z1o!tZ%Z01!#Pm'!sC$Z!#Z{aQ!$SXE!#_f4!w4$!#_MF5B!#T0/5BO1S5C!#T0=5B!#T0&5C!#_MRQ27O2Q!$MRK29!u?%2:O2Q2;O2Q!$K-%2=O2Q2>O2Q2?O2Q2@O2S5D!u?1DO1S5E!u??D!u?+E!u?PC!#VIT5F!#VI-5F!#l|+!xK%!#aD_!#aAL!#`h13x!u#%3yO2Q3zO2Q!#^c%3|O2Q3}O2Q3~O2Q40O2S5G!v~1GO1S5H!v~?G!v~+H!v~O43O2Q44O2Q!#]2O2O2Q!#\bG5!$LM05IO1S5!$LM>5!$LM'5J!#\bj!y:7K!y:0K!#\]4!#\4'!#[vc4>!zn&^O2Q4?O2Q!#ZA'5!#Vl+5!#Vl,5MeQ5!#Vi&!#Y]-!#Xq-!#X,-!#WA:!#V]-!#Uy-!#U5-!#>@A!#Ol$Y!#>@-!#P#0!#>@,!#>Y1!#OW:!#OA;!#O'T!#Ne;!#NG;!#N%;!#MkL4m!x?/nO2Q!#L6~!#L6-!#Kx9!#KO'!#K9c4u!#6Z,4vO2Q!#I\'5N!zj,N!zj-OeQ5O!yV'!#Hx,!#H4-!#GH-!#F\:!#Ex/!zRA!yx+c!yx;d!yx:!#E=T!#Dw;!#DY;!#D;;!#C}L5?!wM-5@O2Q!#BH~!#BH:!#BCj!#B@d!v&$!#B@GP!#9f0PO1S5Q!#9f>P!#9f'Q!#B@~!#B@%2!#B@KR!u?1RO1S5S!u??R!u?+S!#B@j!#<#6T!#<#/T!#B;&!$2%R!$00:Q3d!#Hd72!yJ+2D!#ac%!$gP&O!#bS,!$in/!w^;2H!yw1!#Mz0!$2I+!#Mz;!sY&3d!$0'J!ss$!$0'L!sU$R!sUJu!sU%!#N`8!v<+y!sL%!vM/!s:'!vM/!s?0v!s?:!#Sn/U!zf1UO1S5V!zf?U!zf+V!#|iT!u;,S5W!zu5S5X!#62%X!sg-!{6@Y!{60Y!{6[4Q1;Q13!s/'!$mZQ0!#b{%0O!$mZ:5Z!#8`,!s'1S5[!wJ1[O1S5\!wJ?[!wJ+\!wJP!$jn,5]!|6-!$<~25]!$<~@5]Q!%%eJQ!%%`0Q1hf1!tH+S5^!#347!sH$!v{$5W!#34%!{e4!s:'!#34B5Z!#34>!tZ,!#34B5^!#34J!sz$!#34L!sU$!#34L!sU$!#34C1O!#3441O!#349!sy%!s?:!#34/_!zh1_O1S5`!zh?_!zh+`!#34T!u;,!#316a!#31%a!#31D!sH1!#3?$b!#3?/b!#3?%S5ceQ5c!$KC=g019nf1f0O2!so%d!so0d!#40&i2[1spB012[i2\3gzh!s3$\o").
Qed.

Lemma st_xtrip : forall gzh s beg c, ds_status (DeflateDeqGz.xtrip gzh s beg c) = ds_status s.
Proof. intros. unfold DeflateDeqGz.xtrip. cbv zeta. stgo. Qed.

Lemma st_extra_loop : forall f gzh s beg lft, ds_status (ZdHdrpApiU.hel_st (extra_loop f gzh s beg lft)) = ds_status s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [reflexivity |]. rewrite DeflateDeqGz.extra_loop_S.
  destruct (_ <? _); [| reflexivity].
  pose proof (st_xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) as X.
  destruct (negb _); cbn [ZdHdrpApiU.hel_st]; [rewrite st_slf; exact X | rewrite IH; exact X].
Qed.

Lemma st_str_pre : forall gzh s beg, ds_status (fst (fst (DeflateDeqGz.str_pre gzh s beg))) = ds_status s.
Proof. intros. unfold DeflateDeqGz.str_pre. stcase; stgo. Qed.

Lemma st_str_loop : forall f gzh str s beg, ds_status (ZdHdrpApiU.hsl_st (str_loop f gzh str s beg)) = ds_status s.
Proof.
  induction f as [|f IH]; intros gzh str s beg; [reflexivity |]. rewrite DeflateDeqGz.str_loop_S.
  pose proof (st_str_pre gzh s beg) as P.
  destruct (DeflateDeqGz.str_pre gzh s beg) as [[a b] c]. cbn [fst] in P. cbv beta iota.
  destruct c; [exact P |].
  destruct (_ =? 0); cbn [ZdHdrpApiU.hsl_st]; [exact P | rewrite IH; exact P].
Qed.

(** each record state keeps the status or moves it to the next one *)
Lemma st_extra : forall gzh s, ds_status (fst (deflate_extra_state gzh s)) = ds_status s \/
                               ds_status (fst (deflate_extra_state gzh s)) = NAME_STATE.
Proof.
  intros gzh s. unfold deflate_extra_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_extra gzh); [| right; reflexivity]. cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (st_extra_loop f gzh s b l) as L; destruct (extra_loop f gzh s b l) as [[[t b1] l1] | t] end;
    cbn [fst ZdHdrpApiU.hel_st] in L |- *; [right; reflexivity | left; exact L].
Qed.

Lemma st_name : forall gzh s, ds_status (fst (deflate_name_state gzh s)) = ds_status s \/
                              ds_status (fst (deflate_name_state gzh s)) = COMMENT_STATE.
Proof.
  intros gzh s. unfold deflate_name_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_name gzh); [| right; reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (st_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *; [right; reflexivity | left; exact L].
Qed.

Lemma st_comment : forall gzh s, ds_status (fst (deflate_comment_state gzh s)) = ds_status s \/
                                 ds_status (fst (deflate_comment_state gzh s)) = HCRC_STATE.
Proof.
  intros gzh s. unfold deflate_comment_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_comment gzh); [| right; reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (st_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *; [right; reflexivity | left; exact L].
Qed.

Lemma st_hcrc : forall gzh s, ds_status (fst (deflate_hcrc_state gzh s)) = ds_status s \/
                              ds_status (fst (deflate_hcrc_state gzh s)) = BUSY_STATE.
Proof.
  intros gzh s. destruct (Z.eq_dec (ds_status s) HCRC_STATE) as [E|E].
  2: { rewrite (DeflateDeqGz.hcrc_state_other gzh s E). left; reflexivity. }
  rewrite (DeflateDeqGz.hcrc_state_eq gzh s E).
  unfold DeflateDeqGz.hcrc_ph1, DeflateDeqGz.hcrc_ph2, DeflateDeqGz.hcrc_room, DeflateDeqGz.hcrc_put, need_room.
  stcase; stgo.
Qed.

Lemma nig_fx : forall gzh s, NIG s -> NIG (fst (from_extra gzh s)).
Proof.
  intros gzh s N. unfold from_extra, from_name, from_comment, NIG in *.
  pose proof (st_extra gzh s) as A. destruct (deflate_extra_state gzh s) as [a [rc|]]; cbn [fst] in A |- *;
    [stconst; lia |].
  assert (Na : ds_status a <> INIT_STATE /\ ds_status a <> GZIP_STATE) by (stconst; lia). clear A N.
  pose proof (st_name gzh a) as B. destruct (deflate_name_state gzh a) as [b [rc|]]; cbn [fst] in B |- *;
    [stconst; lia |].
  assert (Nb : ds_status b <> INIT_STATE /\ ds_status b <> GZIP_STATE) by (stconst; lia). clear B Na.
  pose proof (st_comment gzh b) as C. destruct (deflate_comment_state gzh b) as [c [rc|]]; cbn [fst] in C |- *;
    [stconst; lia |].
  pose proof (st_hcrc gzh c) as D. stconst; lia.
Qed.

(** the header states never end at INIT or GZIP *)
Lemma nig_f3g : forall gzh s, NIG (fst (f3g_spec gzh s)).
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  match goal with |- context [if ?b then set_status s BUSY_STATE else s] =>
    set (s0 := if b then set_status s BUSY_STATE else s) in *
  end.
  clearbody s0.
  destruct (ds_status s0 =? INIT_STATE) eqn:I0; cbv beta iota.
  - pose proof (st_zlib s0) as A. destruct (deflate_zlib_header s0) as [a [rc|]]; cbn [fst] in A |- *.
    + unfold NIG. stconst; lia.
    + assert (G : (ds_status a =? GZIP_STATE) = false) by (rewrite A; reflexivity). rewrite G. cbv beta iota.
      apply nig_fx. unfold NIG. stconst; lia.
  - destruct (ds_status s0 =? GZIP_STATE) eqn:G0; cbv beta iota.
    + pose proof (st_gzg gzh s0) as B. destruct (deflate_gzip_header_g gzh s0) as [b [rc|]]; cbn [fst] in B |- *.
      * unfold NIG. stconst; lia.
      * apply nig_fx. unfold NIG. stconst; lia.
    + apply nig_fx. unfold NIG. apply Z.eqb_neq in I0. apply Z.eqb_neq in G0. split; assumption.
Qed.

(** bi_valid only falls through bi_flush, so through flush_pending *)
Lemma bv_fp : forall s, 0 <= ds_bi_valid s -> ds_bi_valid (flush_pending s) <= ds_bi_valid s.
Proof.
  intros s H.
  assert (B : ds_bi_valid (bi_flush s) <= ds_bi_valid s).
  { unfold bi_flush. destruct (Z.eqb_spec (ds_bi_valid s) 16); cbn [ds_bi_valid set_bi_valid]; [lia |].
    destruct (Z.leb_spec 8 (ds_bi_valid s)); cbn [ds_bi_valid set_bi_valid set_bi_buf put_byte set_pending
      set_pending_buf]; lia. }
  assert (E : ds_bi_valid (flush_pending s) = ds_bi_valid (bi_flush s)).
  { unfold flush_pending, tr_flush_bits. cbv zeta. generalize (bi_flush s). intros t. ifs; reflexivity. }
  rewrite E. exact B.
Qed.

Lemma f1_bv : forall s f a c, f1_spec s f = Some (a, c) -> ds_bi_valid a = ds_bi_valid s.
Proof.
  intros s f a c F1. revert F1. unfold f1_spec, err_return.
  ifs; intros F1; try discriminate F1; injection F1 as <- <-; reflexivity.
Qed.

Lemma f2_bv : forall s f a c, f2_spec s f = F2Ret a c -> 0 <= ds_bi_valid s -> ds_bi_valid a <= ds_bi_valid s.
Proof.
  intros s f a c F2 H. revert F2. unfold f2_spec, err_return. cbv zeta.
  pose proof (bv_fp (set_last_flush s f) H) as FP.
  ifsE; intros F2; try discriminate F2; injection F2 as <- <-;
    cbn [ds_bi_valid set_last_flush set_strm] in *; lia.
Qed.

Lemma f2_fin_st : forall s f a, f2_spec s f = F2Fin a -> ds_status a = FINISH_STATE.
Proof.
  intros s f a. unfold f2_spec, err_return. cbv zeta. ifsE; intros E; try discriminate E.
  all: injection E as <-; apply Z.eqb_eq; assumption.
Qed.

(** a deflate_core_g result at INIT / GZIP holds no more bits than the input *)
Theorem ibv_core_g : forall gzh s f, 0 <= ds_bi_valid s ->
  ds_status (fst (deflate_core_g gzh s f)) = INIT_STATE \/ ds_status (fst (deflate_core_g gzh s f)) = GZIP_STATE ->
  ds_bi_valid (fst (deflate_core_g gzh s f)) <= ds_bi_valid s
  /\ (ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE).
Proof.
  intros gzh s f B0 ST. rewrite deflate_core_g_front in ST |- *. unfold front_spec_g in ST |- *.
  destruct (f1_spec s f) as [[a c]|] eqn:F1; cbv beta iota in ST |- *.
  - cbn [fst] in ST |- *. rewrite (f1_bv s f a c F1).
    destruct (ZdDeqDeflateU.f1_ret_keep s f a c F1) as (Sa & _). rewrite Sa in ST. split; [lia | exact ST].
  - destruct (f2_spec s f) as [a c | a | a] eqn:F2; cbv beta iota in ST |- *.
    + cbn [fst] in ST |- *. split; [exact (f2_bv s f a c F2 B0) |].
      pose proof (ZdHdrpApiU.hpk_f2 s f) as W2. rewrite F2 in W2. cbn [ZdHdrpApiU.f2_st'] in W2.
      rewrite (ZdHdrpU.hp_st _ _ W2) in ST. exact ST.
    + exfalso. pose proof (nig_f3g gzh a) as N3.
      destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in N3; cbv beta iota in ST.
      * cbn [fst] in ST. unfold NIG in N3. tauto.
      * unfold blocks_or_idle in ST. unfold NIG in N3.
        destruct (blocks_cond b f); [| destruct (f =? Z_NO_FLUSH)]; cbv beta iota in ST.
        -- pose proof (ZdDeflResGU.blocks_body_P (fun st => st <> INIT_STATE /\ st <> GZIP_STATE) b f
                         ltac:(cbv beta; stconst; lia) N3) as NB.
           destruct (blocks_body b f) as [c1 [rc|]]; cbn [fst] in NB, ST; cbv beta iota in ST.
           ++ cbn [fst] in ST. tauto.
           ++ rewrite ZdDeqDeflateU.tail_status in ST. tauto.
        -- cbn [fst] in ST. tauto.
        -- rewrite ZdDeqDeflateU.tail_status in ST. tauto.
    + exfalso. pose proof (f2_fin_st s f a F2) as FS.
      unfold blocks_or_idle in ST.
      destruct (blocks_cond a f); [| destruct (f =? Z_NO_FLUSH)]; cbv beta iota in ST.
      * pose proof (ZdDeflResGU.blocks_body_P (fun st => st = FINISH_STATE) a f eq_refl FS) as NB.
        destruct (blocks_body a f) as [c1 [rc|]]; cbn [fst] in NB, ST; cbv beta iota in ST.
        -- cbn [fst] in ST. rewrite NB in ST. stconst; lia.
        -- rewrite ZdDeqDeflateU.tail_status, NB in ST. stconst; lia.
      * cbn [fst] in ST. rewrite FS in ST. stconst; lia.
      * rewrite ZdDeqDeflateU.tail_status, FS in ST. stconst; lia.
Qed.
