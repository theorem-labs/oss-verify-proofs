(*         P2-E13: J6U/InflHdExtM.v ported to the plain image by renames (                  ), then P patches. *)
(*           (E13 remainder,           's piece of                  ): EXTRA with a gz_header, the model. harm_EXTRA on
   the state with its head H <> 0 is arm_EXTRA's result (InflGzExtM's three cases) with the head kept. When bytes are
   taken (copy <> 0) and the header has an extra buffer with len = extra_len - length below extra_max, the buffer gets
   the bytes (inflate.c:740-747): ex_g. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflGzExtMp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InflHdExtMp () := KReplay.lz_vm "##lWC47Corelib4Init5Logic3notI!s?72eq00!s@,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z4landC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState8is_flagsK!td?2!sD=8positive!sKI3!t6@1!uVW4D17b3J6P;InflGzExtMp7ex_copy!wf88eq_ind_rI!vmf;!vm&Head4hres!xP/!tC$9Datatypes4unit!sF?bool00C!ter3AMHC!tB<negb!z4<3eqb!t]s2hw!t>=ltb!{Kt7ir_have!t#t3w_r!vw<3fstI!t@s2iw00!s|g8GzHeader9gz_h!s0$!z7i!t}09is_length!t%wet!u0$!yFvs!t#$!}^<6option!~$?list!voi!wp/h_extra!z2=s!#8rh6ZIface6wrap32!}d=sub!uYp=!uY+_len!t%{max!x#=prod!{pv3w_sK!#9ew1K!#9e@!sF>!ub$1!w,uset!w1%K!|PC!tKq7buf_up!{io9arr_slic!#94t8ic_input!z'wc!#<4wnext!~l=ad!w@h!{I'Arms7hcrc_on!#<7s4ares!#BIpArms9cr!xC&!~Ky2!s}y3!yDt2ur!wzt5iregs!#7Cu:irset!{D%!t&z!#EVw2us!w't=i!s3%_state!w3v;iset!#DD%K!#Lx@2!sFB1K!vptiw!#:2h!~s/8set_mod!xou4NAMEC!~qr9harm_!t$[!#T=75ex_s!#U4gComMp5cm_r!sufHd!tl$4ex_g!wbt!#Kg$!xex:!t%$check!t&vcrc32!#A}j!#A$1s!u+%!}nt!#=e$!#Fi2!#_\+!yCa!t9$HdHcrcMp7ih!xD\!z=8Aexh_ih!#5i%_set!t{eArmLib6p;!zB'_eq!s|m5us!svc!uw/=!uw0!tuor!tuZ!z&;PHead:!{%$!#Vy[!yl98ih!~/]!zg=!ts$!{{75proj!#U0<7eqb_n!xRn@exh_!#IC%!vYvflags!xXg!#;O-:harm_EXTRA".
Local Open Scope Z_scope.

(** the header after taking copy bytes at next (C's zmemcpy into head->extra + len) *)
Definition ex_n (s : inflate_state) (copy : Z) (g : gz_header) : Z :=
  let len := wrap32 (gzh_extra_len g - is_length s) in
  if gzh_extra_max g <? wrap32 (len + copy) then gzh_extra_max g - len else copy.
Definition ex_g (s : inflate_state) (c : icall) (r : iregs) (copy : Z) (g : gz_header) : gz_header :=
  match gzh_extra g with
  | Some l =>
      let len := wrap32 (gzh_extra_len g - is_length s) in
      if len <? gzh_extra_max g
      then gzh_set_extra g (Some (buf_upd l len (arr_slice (ic_input c) (ir_next r) (ex_n s copy g))))
      else g
  | None => g
  end.

Lemma exh_ih_length : forall s h, is_length (iset_head s h) = is_length s. Proof. intros [] h; reflexivity. Qed.
Lemma exh_ih_length_set : forall s h v, iset_length (iset_head s h) v = iset_head (iset_length s v) h.
Proof. intros [] h v; reflexivity. Qed.
Lemma exh_hcrc_on_head : forall s h, hcrc_on (iset_head s h) = hcrc_on s.
Proof. intros [] h; reflexivity. Qed.

(** one round: beta / iota / zeta, the iw projections, the head-oblivious reads *)
Ltac exh_xstep := cbv beta iota zeta; cbn [fst snd w_s w_c w_r];
  rewrite ?ih_flags, ?exh_ih_length, ?ih_head, ?exh_hcrc_on_head, ?ih_check; cbv beta iota zeta.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section M.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.
  Let HB : (H =? 0) = false. Proof. apply Z.eqb_neq. exact HH. Qed.

  Lemma harm_EXTRA_skip_h : Z.land (is_flags s) 1024 = 0 ->
    harm_EXTRA (mkW (iset_head s H) c r, g) = harm_NAME (mkW (iset_head (iset_mode (iset_length s 0) NAME) H) c r, g).
  Proof.
    intros Hf. unfold harm_EXTRA, hus, hur, hbind, hgs, hret, hlift. exh_xstep.
    rewrite Hf. cbn [Z.eqb negb]. exh_xstep.
    rewrite us_eq. exh_xstep. rewrite set_mode_eq. exh_xstep. rewrite exh_ih_length_set, ih_mode. reflexivity.
  Qed.

  Lemma harm_EXTRA_zero_h : Z.land (is_flags s) 1024 <> 0 -> ex_copy s r = 0 ->
    harm_EXTRA (mkW (iset_head s H) c r, g)
    = if negb (is_length s =? 0) then HLeave (mkW (iset_head s H) c r, g)
      else harm_NAME (mkW (iset_head (iset_mode (iset_length s 0) NAME) H) c r, g).
  Proof.
    intros Hf Hc. unfold ex_copy in Hc. unfold harm_EXTRA, hus, hur, hbind, hgs, hgr, hret, hleave, hlift. exh_xstep.
    rewrite (proj2 (Z.eqb_neq _ _) Hf). cbn [negb]. exh_xstep. rewrite Hc. cbn [Z.eqb negb]. exh_xstep.
    destruct (negb (is_length s =? 0)); exh_xstep; [reflexivity|].
    rewrite us_eq. exh_xstep. rewrite set_mode_eq. exh_xstep. rewrite exh_ih_length_set, ih_mode. reflexivity.
  Qed.

  Lemma harm_EXTRA_copy_h : Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 ->
    harm_EXTRA (mkW (iset_head s H) c r, g)
    = if negb (is_length (ex_s1 s c r (ex_copy s r)) =? 0)
      then HLeave (mkW (iset_head (ex_s1 s c r (ex_copy s r)) H) c (cm_r1 r (ex_copy s r)), ex_g s c r (ex_copy s r) g)
      else harm_NAME (mkW (iset_head (iset_mode (iset_length (ex_s1 s c r (ex_copy s r)) 0) NAME) H) c (cm_r1 r (ex_copy s r)),
                      ex_g s c r (ex_copy s r) g).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflHdExtMp ()) [] "#'-Op%1p%2p%3p%4p%5p%6p'2g0000S10g000IS11g000cS12g001AS13g001_S14p,1sO1g0039g003WS15Q!s%=g004<O1!s$7S16O2S17g004aS18O3O1S19Q10Q11Q!tG$5?p,1sp,1rO2S1:Q!sK%g006PS1;Q12Q!t^'!s2$!s@$nS1<g008ES1=O1Q!s3%eS1>Q1<Q!s9%>g009ES1?Q1>!su$:YS1@g00;7S1AQ13f0Q16O2Q18O2!sG$;TS1B!sg%!s+$>!sm$Q1?!sx&@Q1A!s7$2g00<gS1Cg00=DS1Dg00>]S1Eg00@2S1Fg00@OS1Gg00AeS1Hf0O3S1I!v/%Jg00C>S1Kg00DYS1L!uu&HO2S1MO1S1NO2Q1JQ1Nn010!s#$20000!tx&Q!ts0=!ts6g00F4S1OQ!su%P!s_&S1Qg00GMS1Rg00GoS1SQ1!sw$!sc%g00HOS1Tg00IfS1UQ1GQ!u2%O1S1V!t50Cg00JCS1Wg00KUS1Xg00L2S1YQ!s^+1O3S1ZO1S1[Q1N!w&&MMS1\Q!s=%]O2Q1Bg00NhS1^!s\%!uJ'f0Q!x;/AQ1Og00OHS1_f!yo$!uJ$S1`g00P]S1aQ1=g00R4S1bf2O3S1cQ!s;$Q1bg00RTS1d!tf'g00S4S1ef0g00TOS1fQ!v$&g00U1S1gf3Q1WQ1XQ!uF/4O3S1hO1S1i!uF&S1jg00VFS1k!y'%W[S1lg00Y5S1mQ1F!s`,!xi%ng00ZJS1oQ1E!sE,5!w#%pO1S1q!yw%Q1CQ1\Q!t=%rQ!w,$[cS1sQ1j!sH-DQ!s\%t!t_$Q!s-$!yJ1S1uO2O1O2!uD$rQ1jO2Q1u!sK1O4O3O2O2O4O3!s@01i201xi211wi221hn20011!sZ$121!s%$2pB0120!zS$!w6&f0O3!s<%S1v!sv-100Q1vi231ln1!sn'211123!s@$!sQ1f0!~7$!{N9g00\@S1w!{H&x!tM$!yY4g00]XS1y!sj-g00_0S1z!vc1!wS-6!wr'{!vr&{!vr4f!vm$aQ1=f1Q!ym+0f2O4S1|O3S1}g00`JS1~!tH$!sH,1O4O2S20g00aaS21!si&|O3S22i241ai252w'i262rc!vC,3201241251012520126125!wT?!vkF!}$6!vH2c8S23g00dLS24g00eeS25g00gAS26f0!|2'D!t+%!vo:8!vo&27!vo%!s-$!zc228!zc'sQ1o!su$!s9$2i271r!uJ$7!w<%}Q20Q22!v9W!uhGh]S29g00j1S2:g00kRS2;!u`,K!u`@:!u`'<!u`&<!u`4!u]%i281s!uL$8!uLf~Q1=f0O2S2=Q!yi&f0O3S2>i292x'!s|/1!s|$910129!s|&9Q2=Q2>!sLi!z=@!}t%>!#<9+KQ1_Q!#;]$!#:z-a!#=S$loS2?!#3R,2@!sD/mO!sA/A!}X20O1S2B!v:$>!v:%C!v:$>!v:'D!w25!u@8!t$0100!~++g00moS2EQ1Mp,1cp,1rO3S2Fp,1gO4S2G!#4^/f!#=L6!zMBQ29Q2:Q!z>%8O!~9%8S2H!yJ]0!yJ'!~hSoES2Ig010^S2J!tNdg0124S2!|\%!yn4!wT7S2L!z?QBQ2=!s2%i2:2okn0112:!zN/S2M!{`J!#?o-!zw&g013NS2N!#CA%!xm$!~v/!x}$1Q1K!#F7$O2!s:5!#5Y2OO4S2P!{p-!#93/Q2EQ1LQ2P!#DW$p,1cg014]S2Q!tJ$2OO2S2RO3g015lS2S!th02O!zU$5S2TO4O2Q2K!t#2g017:S2UQ2;Q2!#D^$Q2J!t6$!t<&Q2RO3Q!sf$!u1/101S2VO3i2;1z!w7$;Q!#I'%K!#I'-!v`,<!vn0!~r47!#C_$2WO1S2XQ!#H_I!w<$!zW&Jf1!#G^UQQ1RQ!#G71Q!#Fs2!#8V&[f3!sx%!#FA$Q!#F<A`Q!#Ed,!#>N+1Q1ef0Q!#EU+Q!#EP-if6O2O1S2YQ1k!uY$nQ!#DM/r!sP$sQ2Y!s;-tf6O2!s,$!yv3Z!#D6/2YO2Q2Z!#D6J!#?QMQ1v!#CdbQ!#CW:!#5w1!#CM/{f7O2!s,$!#C46!#4\]!#B1lQ23Q24Q25Q!#Au=27f9O2!s,$!x13[!#A\4[O2!#8h%!#AW~!#AW%!#:0/!#AH72<f;O2!s,$!#A/6!#A&j!#@@m!#@fd2BQ2CQ!#?8\2GO1Q!#:'K2V!#A+%!#6f%p,1H!#6aJ!#6NR!#:^/J!#:X9!#V[&2\!#W?Df!#Yd&!#6kO!tU-O!#6r$S2]!#6u{!t<0S2^!#6|B^!#6|-!vP0t!#>&;_!#720^O2S2`Q2_!#75~!#75-S2a!#78~!#78&!v+0{!v+:!~ld!#Iz&b!#7I~!#7I1!uP/!s4-!xV3c!#7W4c!#7W~!#7WV!uA0<!uA:!#7e~!#7e9S2d!#7h~!#7h~!#7hO>Q1w!#GP&>!#7mf!#7/F!#9+$8O2S2eO1S2fQ!~p:S2g!sq<f4Q!}';!x&~!x&~!x&Ii2<1b!su$<!x/&2?!x%K1@!}5%!x,R!wK>!yT,!wR~!wRxS2h!|Yl!wPK!w;;!w^7!w-22f!#@CD!#?}u!#?g/o!#VB&!#?m62O!#9d%2`Q2O!#7f1!#O@~!#O@O!#5B'!#?4H2O!#N~iS2i!ty4S2j!#>aq!wJ+!#>0,O!#>0+S2k!#>3~!#>3A!tk'!#=]$S2l!tZdS2m!#=cJn!sOKo!#46NS2p!ze5!#3J$!#4:I!#3s~!#3s/!{x<!#4%%!#3b5Tp,1g!sT2!#M,'Y!sC'!#Ku/qQ1\!s?%O2S2r!#4=tq!#4=&lp,1cO1!#4C6!tP&!#4I&q!{}-X!sD,2qO2!#4W5S2sO3O2S2t!#4]aS2u!#Lk9v!yJ;!z:J!ys~2<!xe-!y%+!y62!z0X!yv4f0Q!v@:!v+~!v+I1!#k84Q2!}&%:!#99'g018US2!s4$g01:1S2xg01;MS2y!#9[&!zi:!#k3$zO2S2{O2S2|p,1s!zG1S2}!#6<'Q2}!#6=,S2~O!#kl&S30!#ko9~!#jY-5Q26!#m9$!#8{%!tV,!#8},!s;/2S31O3S32!x#0H!}r&HQ2rQ1ep,1g!}X20!|}$!|P$!tK$g!{z233!s;$!{{534!#m08Q!#m'%~!#m'7!ts%5Q!sd$!#m-1O3f0!ti+2!#p,$!#6,cf0!#5%q5!vO,S36!#AXb!|G~!|GS!zX532!yS%f0!yR92!yR/S37!yU78!y<435Q!s<$!xl8!#c$H!xhB!s1'Af!#bK$S39!xL,2GO3S3:!x]5Q2FQ37O4O3S3!#h[0!wh~!whe!u%$!w$57!#vv53<!#VG1!#?wa!|Z+3:Q!vQ~!vQT!u^+<!#Xy0!#3Sf!#J463!#7t-F!|:'2tO2S3>O4O1Q!#FLJ!#;a~!#;a5f0Q!#:i73?!#:i+3?!#:i-3@O!#:i+A!#:i83@!#8?3BQ!v#$!#8}<3@!#8}=C!sd%!#37;Q!#=V+!#3<Z!#Nn3kQ2EQ2wQ1MQ2xf0Q2z!#;g%!$10%O2S3D!$='5!xl'!#8i$S3EO3S3F!vG2!#6O:4!#6O0GO4S3HO2S3I!$6g&Q!sw%J!xe551112521!xe$5Q!#N#J!z0~!z022|!#AV,|O1S3K!yn&S3LO2S3MO1S3N!yt+O!yt:M!$L%%3P!y9-Q!y9$S3RO2S3S!y}=M!#8_%T!z$-S3U!sp-V!z'&S3W!#6=2X!#6=-2:!s}$|!sj'Y!s8$!z;mf0!z'1ZQ3FQ3IQ!xj~!xjf3XO3i2=1i!vG$=!}V$y!uO$g01<gS3[!#<u&EQ3Y!w=-\O3S3]!sS'!vgff0!vOLS3^!vR~!vRCS3_Q!yq+4!vP-Q!vK/2;Q3Y!#7<,YO1S3`!#ZA+!vh,aO3S3b!vhS3^!uPwc!uP32Q3KQ1!$7GOK!ur/f0!#3:'dO2S3eO!$:^'2@Q!$Bu2S3f!~f03e!vF-g!~G&!{CQ!~_03P!~SA!uB5!#ZY$!u#>h!u#/!~b%!t~&i!t~SS3j!u%,=!wE'N!wEN39!tu;kQ3R!vYZ3OQ!#BkB!tS+f0!tM9l!#Fk,QQ!#;o$m!t^O1!#F=-!#9^$3m!#Gm2V!t$$O1S3n!#?a4g01>?S3o!u++3SO!vw03SQ3SO3S3peQ!s&'!~;>!$A;$S3q!xa-rO3S3s!~%;!#5O<!#?}<!#?V06!#?V-O4S3tO3!v+'EO2!#?[+tO3!#6CDuQ!$G[JS3vQ3n!#5ICUQ3q!#=>&!v1'wO3S3x!v1E3uQ!$IfO3y!t`2!#=v$3T!#=v&z!~I2!#?I12Uf0!tz3{!yV+|!t',=!#3B&U!sw>3i!sa+}!sa/!z,/WO2!vA$z!tE$S3~g01>YS40!u'&Q2JO3S41O6Q3qg01?kS42!#Au%Q18O3S43O6!tP<w!#3u&3WO3S44eQ!s&'2IQ2JQ3rO2S45g01AFS46!s9$!zz+4S47!t&1!zo>Q45!#@jM!xCN!u1&8eQ!s&'29Q2HQ3QO2S49g01B\S4:!s9$P!u1-;!u1N9!u1N!|+J!u,&<eQ!s&&n0112<01!#4'$pB212<!#7iG3O!#6=74=!#6=07O4S4>!#6=XQ!#Hv'4>!#6>5!#W,64?O3eQ1KQ3PO1S4@g01ClS4A!#IQ+4B!wH5!#<E=4@!#<A>4CQ!uSQ4?O3S4DeQ4De!#?b%3LO2S4EQ42!#Ih%Q3LO3S4F!tvP1KQ4EO!#>>?4G!#3\/4E!#3U+4H!vm&!u@QeQ3`Q4A!#Kp+4I!u'S1_!$bR'!xL-a!yO&J!$bd$!uL>Q4J!wFUKeQ4K!}h%lQ3\O2S4LQ4:!s4$Y!}c-M!uD@<!#Fb-!}q2L!#;n'3HO3S4N!#TT4!#W\$S4O!#;Q+!sQ$P!~KE!#Mqs!v5%QeQ!s&'!#WM'!v-%!#P9'4Rg01ECS4SQ2k!sC/4S4TO6!#W|&{O2S4Ug01F!$ZZ&HQ2{O3S4V!vqN<!#5r<!tn+4U!tn1WQ4NQ4OQ!veG!#R%~!#R%@!|K%2y!$rQ$4Xg01Gop!$|%+4Y!vEr2wQ1_Q2FO1S4ZQ2xQ2yQ4ZO!#tD+Q1m!sE&[O1Q!$w{$!s6%\O!#tR$O2O2Q4[Q4\!w0%]!w0~!w0qS4^eQ4^e!vpg1zQ2OQ2FO2S4_!uxNn!ux~!uxG`eQ!s&/!#G=9!$ln$!#8b%aO3S4!#UC73_!v[0!#SR+p,1s!#VG'!$=a&!#SZ$4cO2S4dO1S4e!#_n&4f!#_n84d!{n'g!t^-h!#_n$4iO2S4j!#_n;4d!#L\$4k!#_n-4l!sp-m!#_n&4!#N;1S4o!#X{E1M!uZ'N!#Xs54pO3S4q!vV8cQ!t/2!$h%[!#k/$MQ3dO2S4rO!#>8@s!#>80r!t|-t!#WQS!u9+!#WQ&4g!#K513j!sK,!#Us&4e!uX@3kQ4i!tTZ4f!sp$!#UL=!#U'-4h!#U'$4uO!#U'`4u!#Ek14m!#Mp&4v!#mf5!#Mw,4j!#T~04jQ4jO3S4weQ!s&'!z>=4g!{H&x!x6-yO3S4z!z48vQ4v!#RoE4x!#Ps14{O3S4|!sz8y!sz2!#R1$4k!|}'}!y%3|!sW,!#Q]&4l!sK3}!sK/!vN/n!#QG$4}!#QG$4~Q40!t<&!#QB$50O6Q4xQ42!#3D%!#Q=$51!#Q=<4{!{a'4nO3S52eQ!s&'!#Q=$4yO2S53Q!#Q8$!w4,4S54!#O,L53!#Q8y!u+%5eQ!s&'!#Q8$4hO2S56Q!#Q3$!#6@+4S5!#S>M56!#Q3u!u$%8eQ!s&&!#Q3[4f!#5>759!~E17O4S5:!~EYQ!#:;'5:!~F6!#Q365;!#Q3%4gO1S5<Q4A!#:i+5=!#M1O5<!#7w>5>Q!uNQ5;O3S5?eQ5?e!#90%4cO2S5@Q42!#Hq'4cO3S5A!#O&R5!#}O+!t|9B!#9u/5@!#3i+5C!#Q/S!w+&NQ4A!#GX,5D!#Q0g4p!yL&E!#Q0D5E!wHUFeQ5F!#Q0&4aO2S5G!#Q0%!#BZ+4S5H!#Q0Z5G!#EkM!#EBs!u[%IeQ!s&'!#KG%FO2S5JQ!#PD$!%3',4S5K!#LXh5J!#KU~!#KUk!v?%LeQ!s&&!#5XQ!v,>2j!|s-F!#kZ81!$+2/5MO4S5NO!$2a~!$2aN!$9975M!$996!s<$!#6}3OO3S5PeQ!s&'2ep,2HB!yw\!sM,2eQ!$=,-5NO3S5Q!~n0!$9L~!$9LC5OO3eQ1Pg01IB!#5l-R!usf1AQ1O!#V+%8O2Q3:Q!ur~!urXS5SeQ5Se!$<Bg3=!$Fy%!{|~!{|N!$:h33Bp,1g!{}5C!s=&!$:&~!$:&/!$9[7!tS%S5TO3S5U!#Ay&TO2S5V!#cp'!sD%W!vO5!$`50!$8x~!$8xM!$8=43Q!u]'XO2S5Y!#nZ1!wO'S5Z!#4R2[!$'m2!$7Bj3ZQ5UQ5VQ!vu~!vuf!uw+!$6~-Q!$6\r!v$KS5\!$6\~!$6\B5]!v-,!#TH0!$5zS5\!tnw^!tn3!$5zC!$5+-3g!{o'!y6V!$4vI!$4C-3i!}L'_!tANS5`!zT3!$49C3kQ5X!uMZ!$3jD3l!t+R!sb,f0Q5YQ!#3}2!#\m25Y!#\m05YQ5YO3S5aeQ!s&'!zL/!$2EE5\!$0pL5bQ5Z!{]8x!t7I!$0KN5c!t;22:Q!$0??3{!#7e+d!sb,!$0&>5_O1S5e!sS/!w4/ZO2Q3~Q!$/U%Q!$/A@!|A+5ZO3S5feQ!s&'45Q!$-xQ!#8_L!#\fN!tg%geQ!s&'49Q!$-VQ!tgM!#\IJ!tc%heQ!s&&!#MoP4=!~-VeQ4@Q!$+}@4C!s~VS5ieQ5ieQ4EQ!$+4@!$'X-4H!#6kX!$'J$!$'>j!#7#&j!#Y5Ej!v7UkeQ5keQ4LQ!$&z_!z=M!#A6wS5leQ!s&'4RQ4TO6Q4UQ!$%Sj4W!#D9~!#D9oeQ4XQ!$$|j4]!un~!unqS5meQ5m!$#yg4_!umNn!um~!umGneQ!s&/!#>;,!$#Q85]!#5G/!#~o34h!#3y&oO2S5p!#ko1!#=a+q!#NH2r!#?h6!#}N85^Q!sU2!#}NI!#|g-4t!#7GUr!#G41!#|Y35`!sK,!#|YL5o!tTZ!#|YG!t+Q!#F;0pQ!wp3!#F;3p!#F;1pQ5pO3S5seQ!s&'!x@/!#{Z75bQ5q!xo8!#{575c!sU22:Q!#{%35d!sK,!#{%;5e!sK/!uM/qO2Q4~Q!#zg&!#zX@!#DT+qO3S5teQ!s&+3Q!#z<Q!#DTy!tg$ueQ!s&+6Q!#ywQ!#DTu!tc$veQ!s&&!#DTP59!|GVeQ5<Q!#xK@5>!s~VS5weQ!s&$@Q!#wY@!#v}-5C!#43XeQ1NQ!#vbk!#7Y&x!#DTEx!v7UyeQ!s&$GQ!#vF_!#DT~!#DTB!u>$zeQ!s&+JQ!#v$m!#A\~!#A\k!uy${eQ!s&&!#v$o!#lN~!#lNR!#uL5!}Z&!#uM2!}q'!#;f2S5|eQ!s&6S5}!vT7pB0123f0O1Q5}i2>1o!t~%>01!%;I&!sP%!#pNY2v!%8I~!%8IFS5~!w%C!%?10!%E>+!%>R;60!#z#6!s<$!wW561eQ!s&'!#>;-~Q2VO3S62eQ!s&/!~4Y!%1q'Q1@Q2?!w@%!%IC~!%IC[!#|yg!%\i+!u]~!u]b!uSf!%RZ7!&MO'!%=y$63!xn2!%Rg+Q!sB%!%Rf-64Q1\!s>$S65O!&0rt64!$U\/!#>/'!ty%6!#=x$!%Rw365!%Rq%64!%Rq/65Q6!|w$!%`D~!%`D@!yc~!ycMS67eQ67!yjM!~m6!%[V~!%[V4eQ1AQ2O!$Jz$68g01JTS69!u7$>Q68Q2?O3S6:!&]F'!sS&!zW$;pB1000Q6;Q6:!s2%g01JoS6<!sz'f0O4!#3GM!v-068!v-~!v-=!tyW!&,M/DQ1EQ66O1S6=O1S6>!%z@-!s4-!|:1S6?!#Gz&!%l4~!%l4gQ6!td'!%l336?O!%l3'6?!~m~!~mA!%l3p6?!&'ki!tvH!%l,]!wD+!%l,+!s9$!&'7~!&'7H!th'!tW$!&;H~!&;H~!&;H5!#4;~S6@eQ6@e!#TnJ!#97$!%z3geQ2WQ!#8V'2W!#8V%AQ19!#8C%19Q6A!#8O&<!&K~&f1!#8>A!u#,2X!tzl1xg01KP!$A;+O6Q1PQ!$A@$!#XR&4Q1MO1g01Lj!sO1!v{I1AQ13!sl$_!#8'%BO1!&pO-!&%K?!#8r2JQ1KQ6BO1S6CO2Q1JQ6C!#6'0!#8[F!s|&O!sp$!sW+!&?@N6C!sZ%!&O-~!t3&S6D!&?1A6D!s;-t!s]$!s-%!#;p2E!#EQ+1rQ6DO2Q6E!#9H0!#9b~!#9bQ!wd&!&>|T!uw%{!uw4!#:'~!#:'m1!&>m,!uA$!s-$!x:3F!#:P4F!&>a~!&>aW!u5%<!u54!#:r~!#:r~!#:r@!#mH$!#:qI!sj&!#7neS6GeQ6G!#;5-g01N!$NX$S6H!#Ho46H!#4M/!$u|'!&bu1:O4S6IO!&b8@6Ip!%`v+!&b3%1:O2S6JO3Q!&b-11:p,1gO5S6K!%a}?6I!$SE$!%a}1!sy$!sa$!&E=23ei2?2Hc!vt$?i2@2Hf!s2$@o").
Qed.
End M.
End FXG.
