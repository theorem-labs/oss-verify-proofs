(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 2: the header states'
   primitive steps keep DeflInvCore's dcore of the normalized state (ZdDeflInvGU.hn). In a header status hn s is
   zb (sg BUSY_STATE 0 s), and every primitive but the status write commutes with it, so CORE's own lemmas
   (dcore_put_byte, dcore_set_adler, dcore_fp_any, dcore_set_last_flush, dcore_ep0) run on hn s. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz FillWinModel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeflInvG2U () := KReplay.lz_vm "##SbI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib4Init5Logic3and!sA:2eq!s@/7Numbers7BinNums1Z00C!u/x9ds!u&$us!t-l9!t-&Lz=flush_pending!u7y7ds_wrap!t+y:ds_gzindex!t/y;ds_sym_next!t0yCds!wH'_buf_size!t8y=ds_last_!xe$!t2l6ZIface3arr!szl4Prog3blk!}D29Datatypes6option00!#37x5cstrm00C56Stdlib6ZArith6BinInt1Z3eqb!tk<4bool!sc?ltb!xRy<cs_avail_out!~0}strmK!#5e>2!sD=8positive!sKI3!vGzset_bi_valid!#4Ky!t1&buf!#4Kyset!#7d~te?!t0-_bufK!#4Gy!#=4/1!#4Ir7arr_set!s~s5wrap8!~D<4land!{IG1!#3/<add!sC<6shiftr!uLs6wrap16!~=@!u$>leb!sC=sub!t}x32!#?F|!|o~!|o2!#7Y{8set_strm!t,y>!#@Q,!u:|>cset!#:z~!t3,tota!#</~cs_emi!#4=s9arr_slice!xU~!xU&!#:rn!~#/64!u2y<cs!xE,K!#Od;1K!#Od:1!tfy;ds!#?l~!#PP%!#?k$".
Local Open Scope Z_scope.

Lemma hst_hdr : forall st, hdr4 st = true -> hst st = BUSY_STATE.
Proof. intros st H. unfold hst. unfold hdr4 in H. rewrite H. reflexivity. Qed.

Lemma hn_hdr : forall s, hdr4 (ds_status s) = true -> hn s = zb (sg BUSY_STATE 0 s).
Proof. intros s H. unfold hn, hz, hs. rewrite H, (hst_hdr _ H). reflexivity. Qed.

(** an op that keeps a header status commutes with [hn] when it commutes with [sg] and [zb] *)
Lemma hn_hdr_op : forall (op : deflate_state -> deflate_state) s,
  (forall v g t, op (sg v g t) = sg v g (op t)) -> (forall t, op (zb t) = zb (op t)) ->
  hdr4 (ds_status s) = true -> ds_status (op s) = ds_status s -> hn (op s) = op (hn s).
Proof.
  intros op s Hsg Hzb H Es. rewrite (hn_hdr s H), (hn_hdr (op s)) by (rewrite Es; exact H).
  rewrite Hzb, Hsg. reflexivity.
Qed.

(** the normalized header state, field by field *)
Lemma zs_proj : forall s, let t := zb (sg BUSY_STATE 0 s) in
  ds_status t = BUSY_STATE /\ ds_bi_valid t = 0 /\ ds_pending t = ds_pending s /\ ds_pending_out t = ds_pending_out s
  /\ ds_sym_next t = ds_sym_next s /\ ds_strm t = ds_strm s /\ ds_wrap t = ds_wrap s
  /\ ds_pending_buf t = ds_pending_buf s /\ ds_pending_buf_size t = ds_pending_buf_size s
  /\ ds_lit_bufsize t = ds_lit_bufsize s /\ ds_lookahead t = ds_lookahead s /\ ds_last_flush t = ds_last_flush s.
Proof. intros s. destruct s. cbn. repeat split. Qed.

Lemma put_byte_status : forall s c, ds_status (put_byte s c) = ds_status s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_pending : forall s c, ds_pending (put_byte s c) = ds_pending s + 1. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_pout : forall s c, ds_pending_out (put_byte s c) = ds_pending_out s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_sym : forall s c, ds_sym_next (put_byte s c) = ds_sym_next s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_strm : forall s c, ds_strm (put_byte s c) = ds_strm s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_wrap : forall s c, ds_wrap (put_byte s c) = ds_wrap s. Proof. intros [] c; reflexivity. Qed.
Lemma put_byte_bv : forall s c, ds_bi_valid (put_byte s c) = ds_bi_valid s. Proof. intros [] c; reflexivity. Qed.

Local Ltac split_ifs := repeat match goal with |- context [if ?b then _ else _] => destruct b end.

(** what flush_pending keeps *)
Lemma fp_keep : forall s, ds_status (flush_pending s) = ds_status s /\ ds_wrap (flush_pending s) = ds_wrap s
  /\ ds_gzindex (flush_pending s) = ds_gzindex s /\ ds_sym_next (flush_pending s) = ds_sym_next s
  /\ ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s /\ ds_last_flush (flush_pending s) = ds_last_flush s.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeflInvG2U ()) [] "#$mep%1p%2p%3p%4p'2g0000S10Q10g001VS11g0021S12g002KS13g002iS14g004IS15f0O1O1Q14!s/$3Q11Q12Q!sN$5jS16Q!sI,6!sI57HS17!sI-7!sI58iS18!sI-8!sI5:KS19!sI-9!sI'!sF&<5S1:!sF-:!sF%O2!s$'f0!sO%=YS1;Q13!s%C;!s+'!sSG!s%;;!s%4!sA2!s2+!sn?g00>mS1<g00@?S1=Q1<O1Q!s-:g00@a!s[%B?S1>g00B\S1?!s9%C<S1@g00CYS1Ag00E<S1BQ1?Q10Q1>f8g00FZS1Cg00G8S1DQ!s%'g00G]S1EO1O1O1S1F!s,%GO2g00HBS1Hg00IeS1Ig00KFS1Jg00LhS1KQ1JQ1Kg00NNS1Lfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OsS1Mg00P4S1NQ13fqfng00QLS1Og00RbS1Pf9Q!u~$S@S1QQ!s%6!v&&!s$,S1RO2O1O4S1S!v6$SeS1TfnQ1C!sT%2S1UO2Q!tA$Q1SQ1UQ!t>$TBS1Vg00TbS1Wf9O1!sX$FO1S1X!sx%O2Q1T!sV$!sq'!t/$V9S1YO2Q!s'%?!~2%VWS1ZQ1Xf8O2Q1HQ1I!wI%Q1MQ!ud+Q1Of9!t$'!tc$Vf9Q!t=$2g00W4S1[f8!s7&Q1Mn010!s#$20101!s41S1\!uu%]g00WQS1^g00XhS1_Q!s@'`O2Q1]Q1`!s`1!u/,?!~K+Q14!uA%f0!zW,:Q1GO2S1a!uG1!s+%Lftfs!yo~!yoJOsS1b!w$&sfpQ1OQ1Pf;Q!y+,c!x5$fp!y#/d!y#,cQ1d!s\$VQ1Wf;O1Q!xm2d!xm/Q!xh+S1e!vH'!xf$:O2S1f!vH1!tg1f;!s|'!tM$Vf;!xX+[f:!s2+b!xdAg!wf+Q1[Q1_Q1gO1S1h!s=$3Q1@Q1AQ1B!s=&iO1S1jQ1^Q1hO1S1kO2Q1jQ1k!s}3lO2S1m!uP$g00ZIS1nQ1Jg00[oS1oQ1nQ1gQ1Tg00]NS1p!t,&qQ1l!z{&_3S1rg00`XS1sg00b=S1tQ1ig00c[S1u!#5a$e5S1v!sc$Q!sc%4!sc$fZS1w!t,%h1S1xQ1iO1!t&%1!v>$!u'$!t9$O2Q1mO2S1y!wR&y!vNAzO1ft!#:u,Q16Q!s;$o!s;07!s;%m!s;08!s;%A!s;09!s;%r!#;N&Q1:!s8%k!#;@2>f9!|P&{!|}?!|j7u!|l~!|lLOsS1|!{%&tfq!|j&<!|j-}!|j%q!|j/~!|j,}Q1~!|j,<!|j5~!|j:20!|j0;O2S21!vH1!tg1f<!s|'!tM$Vf<!|j-!|v'S22Q1|!y7223!s734O1fu!yH2!s;$p!yH2!s;$n!yH2!s;$B!yH2!s;$s!yH/!s8$l!yH1g00iTS25!sL%ftftO3S26!sp+fofoO3S27!s8,mfmO3S28!s8,AfAO3S29!s8,rfrO3S2:!s5&kfkO3S2!vr$<O2S2=O2S2>!}>$ioS2?!tJ$O2S2@Q25Q27Q2>Q!s<%oO2S2A!s<$8Q2=!s<&mO2S2B!s<$9Q2<!s<&AO2!s9$:Q2;!s9&rO2S2C!s3&kO2O4!s$'!|#1e!}i7e!}i7e!}i7e!}i7e!}i4e!}i3eQ1f!}^KLfv!}Z~!}ZLOsS2D!{o&ufrQ1Of=!|m+fr!}M-2E!{~%=!{~-!|2'S2FQ2D!{m3GO1fv!{m3GO1fq!{m3G!wa48!s;%C!{m3G!xH'!wL'!s8$m!#671!{h+ufuO3S2H!{2,pfpO3S2I!s8,nfnO3S2J!s8,BfBO3S2K!s8,sfsO3S2L!s5&lflO3S2MO2S2NO2S2OO2S2PO2!zY&uO2S2Q!z|$IQ2P!s<&pO2S2R!s<$JQ2O!s<&nO2S2S!s<$KQ2N!s<&B!{c&LQ2M!s9&s!t,+l!{`/S2T!z+022!#4+62!#4+62!#4+62!#4+62!#4+32!#4+2eQ!tW21|!tW6!s;$!tW3!s;$!tW3!s;$!tW3!s;$!tW0!s8$!tW1i201bn0112001!zK%pB2120!s:7!#A=,!#8~${!#<>8!#F$~!#F$If1OsS2U!}d&rfo!#<>%:!#<>+2V!}o%o!}o/W!#<>'2VQ2W!#<>+:!#<>32W!#<>8!#<;/9O!#Kg0!ta2f:!sv&!tG%V!#Ep,[!#Ks'Q2U!#BT?2XO1S2Y!#Ej22XO1O1S2ZQ1^Q2YO1S2[O2Q2ZQ2[!sh1!u//!#759n!u6$!#Eq$!#Kx&;Q1GO2Q20Q!#=m4\Q1TQ1pQ2\O1S2]!tj4!s=$^O1S2_Q1^Q1_!s9&`O1S2aO2Q2_Q2a!s|3b!v9%rQ1sQ1tQ2^Q1u!s~$v!se$Q2]Q2b!wf%w!tO$xQ2^O1Q!s_$!#FZ%2_!s5%!w'%Q2`!s5&S2c!u|%2c!tE3d!#3+6d!#3+6d!#3+6d!#3+6d!#3+3d!#@24Q1a!w[7!wS3!#FV7!#:I1Q1Pf=!{c-eO2Q!#:E$!{T%eQ2E!{T,=!{T5E!#Dl:f!{W0<O2Q!#;$5!vq3g!y6'gO1S2!#Mf3!s=%iO1S2j!y6'!s9$kO1S2lO2Q2jQ2l!s|3m!y62i!y6-gO1Q2hQ2m!y62iO1Q!s_$!y6'j!s5%!y6'k!s5&S2n!ug&o!#=B6o!#=B6o!#=B6o!#=B6o!#=B3o!#=B5!v>,!#a:%!v8%!s3$O2S2p!yDC!#7T6w!#B<~!#B<JOsS2q!zo&vfs!zo&>!zo-r!zF$fs!#7T-s!z~,rQ2s!z~,>!z~5s!z~;t!zI'tO1S2u!zI%f0!w0'!s<$vO1S2w!w6'!s9$xO!{;4y!z=2v!z=-tO1Q2uQ2y!z=2vO1Q!s_$!z='w!s5%!z='x!s5&S2z!t~&{O1fw!z=3{!#H@&!z=/{!#4Q38!s;%D!z=3{!#58&!z=+{!#4x$!z=0!#DY'v!{f0fqfqO3S2|Q11Q!#MF-CfCO3S2}!s>$6Q28O2S2~O2S30O2S31!#C''v!#CH%|Q31!s9&q!s9&7Q30Q!#Lu%}Q2~!sE&C!sE&6Q28Q2@Q2B!#Cl,32!{h<2f!x\'fO1S33!xT'!s4$4O1S35!x3134!x3-!sL$6Q33Q35!x61!sb%7Q!se$!x9&35!s5%!x9&1_!sg&8!s=&S39!xA%3:!#3X5!s;$!#3X2!s;$!#3X2!s;$!#3X2!s;$!#3X/!s8$!#3X/eQ!vHD33Q1^Q38O1S3;!v8:!v0&;!v0-37Q!sU$!v$-;!v$,38!s5&S3<!ux&=!ux7=!ux7=!ux7=!ux7=!ux4=!ux4!#Fe721!#<dU!#4m1f>!#C`&sO2Q1Vf>!#C`,!#O~&S3>Q2q!#3M13?!za&3?O1S3@!#;b2!s=%AO1S3B!#4@%!s9%CO1S3DO2Q3BQ3!#Pp23E!x+2A!{>,3?O1Q3@Q3E!{;2AO1Q!s_$!x6'B!s5%!x6'C!s5&S3F!x6&G!#4K5!s;$!#4K2!s;$!#4K2!s;$!#4K2!s;$!#4K/!s8$n!#;b;F!#;b-F!#;b%3H!#;bNLfx!#;^~!#;^JOsS3I!ym&wftQ1Of?!#Vp+t!#:p0Vf?!yy-!z,'S3J!ye'JO1S3K!#:~1!s<%LO1S3M!yd'!s9$N!#:~33O!yY2L!yY-JO1Q3KQ3O!yY2LO1Q!s_$!yY'M!s5%!yY'N!s5&S3P!yY&QO1fx!yY3Q!#GU&!yY/Q!~~48!s;%E!yY3Q!#3e&!yY+Q!#3M$O!#:~7w!{&'2:!s+$!#XP,DfDO3S3R!s>$HQ2JO2S3SO2S3TO2S3U!#:r'w!#:@%:Q3UQ2C!#X/%3TQ!#W}$3RQ3S!sQ&D!sQ&HQ2JQ2QQ2S!#:k-V!zq<3>!xI'>O1S3W!xA'!s4$XO1S3Y!wx2X!wx-!sL$ZQ3WQ3Y!w{2!sb$[Q!se$!w~'Y!s5%!#:k+!sg%\!s=&S3]!x-&^!~a7^!~a7^!~a7^!~a7^!~a4^!~a3eQ!vHD3WQ1^Q3\O1S3_!v8:!v0&_!#:k-[Q!sU$!v$-_!{$-\!s5&S3`!ux&a!ux7a!ux7a!ux7a!ux7a!ux4a!ux4!#ZR8!#5n'D!#5n-D!#5n&b!#5nA3I!y{'IO1S3c!#3F2!s<$dO1S3e!#3F&!s9$f!#3F4g!w:2d!zL-IO1Q3cQ3g!zI2dO1Q!s_$!wD'e!s5%!wD'f!s5&S3h!wD&i!#3F6i!#3F6i!#3F6i!#3F6i!#3F3i!#3F5!z?>2q!#EN&qO1S3j!wZ'!s4$kO1S3l!v;2k!#EN,!sL$mQ3jQ3l!v>2!sb$nQ3!#wd,3l!s5%!}a,!sg%o!s=&S3p!vI&q!zg7q!zg7q!zg7q!zg7q!zg4q!}aP!vH%3j!}a$oO1S3r!v8:!v0&r!}a/nQ!sU$!v$-r!yC-o!s5&S3s!ux&t!ux7t!ux7t!ux7t!ux7t!ux4t!}aH!#e]L!#[\62n!#W=6n!#W=6n!#W=6n!#W=6n!#W=3n!#mY6!#Vv62z!#Q^6z!#Q^6z!#Q^6z!#Q^6z!#Q^3z!#D95!#LD139!#J{69!#J{69!#J{69!#J{69!#J{39!#MuC3<!tW7<!tW7<!tW7<!tW7<!tW4<!#LT]3F!{w7F!{w7F!{w7F!{w7F!{w4F!w|7!#Hp63P!#7t6P!#7t6P!#7t6P!#7t6P!#7t3P!#7tD3]!v87]!v87]!v87]!v87]!v84]!#6'C3`!tW7`!tW7`!tW7`!tW7`!tW4`!#?EH!#>~73h!w|7h!w|7h!w|7h!w|7h!w|4h!w|Fp!vK7p!vK7p!vK7p!vK7p!vK4p!w|Es!tW7s!tW7s!tW7s!tW7s!tW4s!#9`o!#:0L!u`-1!$;8'!#W^0!s>'g00jIS3uQ1MO1S3v!#sL$!#hi5!$Bj%Q1v!sQ&wQ1_!s1&x!#gH$g00kkS3y!s<&z!#gV'O2S3{Q1TQ1_Q3{!$D]%!#S1%S3|!t$,3|O1!sK$!s-$!#gf%Q3z!#gg/S3}!sr'}!sr1!#go+!uV'ZQ1XQ3vO!$E/8Q3wQ!u3%3z!t&'~!t&'~!tv240Q1VQ3yQ40!t]'2S41Q1[Q3uQ41!s;+!$ETB42O1S43O1S44!#Hs%42O1O1S45O2Q44Q45!sY36!uL%42!x?-_!#C,+4!$8b$p!so$S47Q46O!#C,/43!#F?+42O1Q!sJ%4O2S48!#F?+48O1!sb%1O2S49Q1[Q1AQ49!s='!uj$:!#FG%4:!s=+S4;O!$GD&nQ4;!t}&;!v#A<O1!zb$MO1S4=!}E2!sD%6!sD&>!}N2!sD%7!sD&?!}W2!sD%8!sD&@!}`2!sD%9!sD&A!}i/!sA%:!sA&B!#3K0!|f05!sJ&CO1Q!u25!s<$!u&4!s<$!tz4!s<$!tr4!s<$!tj1!s9$!tb1i217ds_slidpB0121i22!s7$trm!s7$2i23Bds_pending_buf_blk!sB$3i24;ds_head!s;+4i25;ds_prev!s;+5i26=ds_window!s=+6i27;ds_sel!s|,7i28=ds_high_water!s=$8i29;ds_bi_va!t}'9i2:9!s;%buf!s9$:i2;9ds_insert!s9$;i2<:ds_matches!s:$<i2==!u_$atic_len!s=$=i2>:ds_opt!s:+>i2?:ds_sym_en!tG%?i2@;!s:&nex!t6%@i2A>ds_lit_bufsize!s>$Ai2B8ds_depth!s8$Bi2C!vX&p_max!s;$Ci2D!s;+!tK'Di2E7!s;&!s7$Ei2F!u~$l_coun!tH%Fi2G>!s;%max_cod!tH%Gi2H=ds_d!s=1Hi2I=ds_!sT2Ii2J=!sl%tree_dl!s=$Ji2K!s=/fc!s=$Ki2L?ds_dyn_d!sV/Li2M!s?1!sX&Mi2N!s?'l!sX/Ni2O!s?1!sX&Oi2P=ds_nice!x,%!s=$Pi2Q=ds_good!s=-Qi2R!w[$trategy!s;$Ri2S8ds_leve!t<%Si2TA!x}$x_lazy!sh-Ti2UC!sA&chain_leng!w{&Ui2V>!{@'!s>-Vi2W<ds_lookahea!y8%Wi2X>!z3'_sta!zK&Xi2Y!ts&!s;,Yi2ZB!sS+availabl!w\%Zi2[=!tE'!ty,[i2\?!sY+!t]-\i2]!xz%ock!tG-]i2^!|f$ash_shif!s=%^i2_<!s='mas!};%_i2`!s<+bit!|C%`i2a!s<+!{E+ai2b8!}$%_!tQ%bi2c!zs&!v'%ci2d7!u:&!s7$di2e>!~o,!sr+ei2f9!s>+!s9$fi2g!s9$!tl,gi2h!s9%!ti+hi2i!s9%!sr+ii2j!{L$ast_flus!tk%ji2k9ds_metho!tm%ki2l:ds_gzinde!}D%li2m9!s:$!u<+mi2n7ds_wr!}B&ni2o:!#5s+!s:$oi2p>!#6/,ou!w-%pi2qC!#6G1!ty+qi2r>!sC1!s>$ri2s9!#4T%u!u_%s!$b0~!$b0Ni2t1dn0112t0101s112s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121i2u1!w3%uo").
Qed.

Section G.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation dc := (dcore ws hs PBL ILEN OCAP tot0).

  (** put_byte in a header status, with room *)
  Lemma G_put_byte : forall s c, hdr4 (ds_status s) = true -> dc (hn s) -> ds_sym_next s = 0 ->
    ds_pending_out s + ds_pending s + 1 <= PBL -> dc (hn (put_byte s c)).
  Proof.
    intros s c H D SN R.
    rewrite (hn_hdr_op (fun t => put_byte t c) s); [| intros; apply sg_put_byte | intros; apply zb_put_byte | exact H
                                                  | apply put_byte_status].
    rewrite (hn_hdr s H) in D |- *.
    pose proof (zs_proj s) as (St & Bv & Pd & Po & Sn & _). cbv zeta in *.
    eapply dcore_put_byte; [exact HPBL | exact D | rewrite Sn; exact SN | rewrite St; discriminate | rewrite St; discriminate |].
    rewrite Po, Pd, Bv. lia.
  Qed.

  (** flush_pending in a header status (fewer than 8 bits held: it reads no bit) *)
  Lemma G_flush : forall s, hdr4 (ds_status s) = true -> ds_bi_valid s < 8 -> dc (hn s) -> ds_sym_next s = 0 ->
    let s' := flush_pending s in
    dc (hn s') /\ (cs_avail_out (ds_strm s') <> 0 -> ds_pending s' = 0 /\ ds_pending_out s' = 0)
    /\ (ds_pending s' = 0 -> ds_pending_out s' = 0)
    /\ cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s) /\ cs_avail_out (ds_strm s') <= cs_avail_out (ds_strm s)
    /\ ds_status s' = ds_status s /\ ds_bi_valid s' = ds_bi_valid s.
  Proof.
    intros s H B D SN. cbv zeta.
    pose proof (fp_keep s) as (Fs & _).
    assert (FB : ds_bi_valid (flush_pending s) = ds_bi_valid s).
    { unfold flush_pending, tr_flush_bits. rewrite (bi_flush_small s B). cbv zeta.
      destruct s; cbn; split_ifs; reflexivity. }
    assert (E : flush_pending (zb (sg BUSY_STATE 0 s)) = zb (sg BUSY_STATE 0 (flush_pending s))).
    { rewrite (zb_flush_pending (sg BUSY_STATE 0 s)) by (rewrite sg_bi_valid_get; exact B). rewrite sg_flush_pending.
      reflexivity. }
    rewrite (hn_hdr (flush_pending s)) by (rewrite Fs; exact H).
    rewrite (hn_hdr s H) in D.
    pose proof (zs_proj s) as (_ & _ & _ & _ & Sn & _).
    pose proof (dcore_fp_any ws hs PBL ILEN OCAP tot0 HPBL _ D ltac:(rewrite Sn; exact SN)) as FP. cbv zeta in FP.
    rewrite E in FP.
    pose proof (zs_proj (flush_pending s)) as (_ & _ & Pd' & Po' & _ & Sm' & _).
    pose proof (zs_proj s) as (_ & _ & _ & _ & _ & Sm & _).
    destruct FP as (D' & A & P & _ & _ & _ & _ & _ & _ & _ & Ai & Ao & _).
    rewrite Pd', Po', Sm' in *. rewrite Sm in Ai, Ao.
    split; [exact D'|]. split; [exact A|]. split; [exact P|]. split; [exact Ai|]. split; [exact Ao|].
    split; [exact Fs | exact FB].
  Qed.

  (** set_last_flush, in any status *)
  Lemma G_last_flush : forall s v, dc (hn s) -> -2 <= v <= 5 -> dc (hn (set_last_flush s v)).
  Proof.
    intros s v D V.
    rewrite (hn_op (fun t => set_last_flush t v) s); [| intros; apply sg_last_flush | intros; apply zb_last_flush
                                                    | destruct s; reflexivity | destruct s; reflexivity | destruct s; reflexivity].
    apply dcore_set_last_flush; assumption.
  Qed.

  (** the stream's adler (crc32 in the header states), in any status, a value below 2^32 at wrap 2 *)
  Lemma G_adler : forall s a, dc (hn s) -> ds_wrap s = 2 -> 0 <= a < 2 ^ 32 ->
    dc (hn (set_strm s (cset_adler (ds_strm s) a))).
  Proof.
    intros s a D W A.
    rewrite (hn_op (fun t => set_strm t (cset_adler (ds_strm s) a)) s); [| intros; apply sg_strm | intros; apply zb_strm
                                                    | destruct s; reflexivity | destruct s; reflexivity | destruct s; reflexivity].
    assert (Wn : ds_wrap (hn s) = 2).
    { unfold hn, ZdDeflInvGU.hs. destruct (hz s); [unfold zb|]; rewrite ?sg_wrap_get; destruct s; exact W. }
    assert (Sm : ds_strm (hn s) = ds_strm s) by apply hn_strm.
    rewrite <- Sm. apply dcore_set_adler; [exact D | exact A | intros X; rewrite Wn in X; discriminate | intros _; exact A].
  Qed.

  (** the header CRC over the pending bytes from [beg] (wrap 2) *)
  Lemma G_hcrc : forall gzh s beg, dc (hn s) -> ds_wrap s = 2 -> 0 <= beg -> dc (hn (hcrc_update gzh s beg)).
  Proof.
    intros gzh s beg D W B0. unfold hcrc_update.
    destruct (negb (gzh_hcrc gzh =? 0) && (beg <? ds_pending s)) eqn:C; [|exact D].
    apply andb_true_iff in C as [_ C]. apply Z.ltb_lt in C.
    unfold crc_pending. apply G_adler; [exact D | exact W |].
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D) as (_ & _ & _ & Lb & Pp & Po & Pop & Bvr & _).
    pose proof (ct_pb _ (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D))) as U.
    assert (Eb : ds_pending_buf (hn s) = ds_pending_buf s /\ ds_pending (hn s) = ds_pending s
                 /\ ds_pending_out (hn s) = ds_pending_out s)
      by (unfold hn, ZdDeflInvGU.hs; destruct (hz s); destruct s; cbn; repeat split).
    destruct Eb as (Eb & Ep & Eo). rewrite Eb in U, Lb. rewrite Ep in Pp, Pop. rewrite Eo in Po, Pop.
    apply crc32_upd_range. intros b Hb.
    refine (proj1 (Forall_forall _ _) (u8a_slice _ _ _ U _) b Hb). intros _. lia.
  Qed.

  (** the EXTRA copy: [n] record bytes appended at pending (pending_out 0) *)
  Lemma G_copy : forall gzh s n, hdr4 (ds_status s) = true -> dc (hn s) -> ds_sym_next s = 0 -> ds_pending_out s = 0 ->
    0 <= n -> ds_pending s + n <= PBL ->
    Forall (fun b => 0 <= b < 256) (buf_take (match gzh_extra gzh with Some l => l | None => [] end) (ds_gzindex s) n) ->
    dc (hn (set_pending (copy_extra gzh s n) (ds_pending s + n))).
  Proof.
    intros gzh s n H D SN P0 N R BY.
    set (s' := set_pending (copy_extra gzh s n) (ds_pending s + n)).
    assert (H' : hdr4 (ds_status s') = true) by (unfold s'; destruct s; exact H).
    rewrite (hn_hdr s' H'). rewrite (hn_hdr s H) in D.
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D) as (_ & _ & _ & Lb & Pp & _).
    pose proof (zs_proj s) as (St & Bv & Pd & Po & Sn & _).
    pose proof (ct_pb _ (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D))) as U0.
    eapply dcore_ep0; [exact D | rewrite Sn; exact SN | | | | | | | | |].
    - unfold eproj, ezap, s', copy_extra. destruct s; cbn. rewrite arr_len_upd. reflexivity.
    - destruct (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13].
      unfold s', copy_extra. destruct s; cbn in *. constructor; cbn; try assumption.
      apply u8a_upd; assumption.
    - unfold s'. destruct s; cbn; lia.
    - unfold s'. destruct s; cbn; lia.
    - unfold s'. destruct s; cbn in *; lia.
    - unfold s'. destruct s; cbn in *. lia.
    - intros _. destruct s; cbn in *. exact P0.
    - intros X. exfalso. destruct s; cbn in *. exact (X P0).
    - rewrite St. intros [X|X]; discriminate X.
  Qed.

  (** clearing the bits keeps dcore (in a status other than INIT / GZIP) *)
  Lemma G_zb : forall t, dc t -> ds_sym_next t = 0 -> ds_status t <> INIT_STATE -> ds_status t <> GZIP_STATE -> dc (zb t).
  Proof.
    intros t D SN NI NG.
    pose proof (dcore_basics ws hs PBL ILEN OCAP tot0 HPBL _ D) as (_ & _ & _ & _ & Pp & Po & Pop & Bvr & _).
    pose proof (di_po0 _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as P0.
    eapply dcore_ep0; [exact D | exact SN | | | | | | | | |].
    - unfold eproj, ezap, zb. destruct t; reflexivity.
    - destruct (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13].
      unfold zb. destruct t; cbn in *. constructor; cbn; assumption.
    - unfold zb. destruct t; cbn; lia.
    - unfold zb. destruct t; cbn; lia.
    - unfold zb. destruct t; cbn in *; lia.
    - unfold zb. destruct t; cbn in *; lia.
    - unfold zb. destruct t; cbn in *. exact P0.
    - unfold zb. destruct t; cbn in *. intros _. lia.
    - intros [X|X]; contradiction.
  Qed.

  (** back from cleared bits: with nothing pending, any 0 .. 16 bits fit *)
  Lemma G_unzb : forall t, dc (zb t) -> ds_sym_next t = 0 -> 0 <= ds_bi_valid t <= 16 -> 0 <= ds_bi_buf t < 2 ^ 16 ->
    ds_pending t = 0 -> ds_pending_out t = 0 -> ds_status t <> INIT_STATE -> ds_status t <> GZIP_STATE -> dc t.
  Proof.
    intros t D SN Bv Bb P0 Po0 NI NG.
    eapply dcore_ep0; [exact D | unfold zb; destruct t; exact SN | | | | | | | | |].
    - unfold eproj, ezap, zb. destruct t; reflexivity.
    - destruct (di_cty _ _ _ _ (co_inv _ _ _ _ _ _ _ D)) as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13].
      unfold zb in *. destruct t; cbn in *. constructor; cbn; assumption.
    - exact Bv.
    - exact Bb.
    - lia.
    - unfold zb. destruct t; cbn in *. lia.
    - intros _. unfold zb. destruct t; cbn in *. exact Po0.
    - unfold zb. destruct t; cbn in *. intros X; exfalso; exact (X Po0).
    - unfold zb. destruct t; cbn in *. intros [X|X]; contradiction.
  Qed.

  (** a status write from one header status to another is invisible under [hn] *)
  Lemma hn_status_hdr : forall s v, hdr4 (ds_status s) = true -> hdr4 v = true -> hn (set_status s v) = hn s.
  Proof.
    intros s v H V. rewrite (hn_hdr s H), (hn_hdr (set_status s v)) by (destruct s; exact V).
    unfold zb, sg. destruct s; reflexivity.
  Qed.

  (** set_gzindex is invisible under [hn] *)
  Lemma hn_gzindex : forall s v, hn (set_gzindex s v) = set_gzindex (hn s) v.
  Proof.
    intros s v. apply (hn_op (fun t => set_gzindex t v)); [intros; apply sg_gzindex | intros; apply zb_gzindex | ..];
      destruct s; reflexivity.
  Qed.

  (** DI does not read gzindex *)
  Lemma dcore_gzi : forall t v, dc t -> dc (set_gzindex t v).
  Proof.
    intros t v [C I CL Ews Ehs Epbl]. constructor; try (destruct t; assumption).
    - destruct C; constructor; destruct t; assumption.
    - destruct I; constructor; destruct t; try assumption.
      all: first [ match goal with H : cty _ |- cty _ => destruct H; constructor; assumption end
                 | match goal with H : exists _, _ |- exists _, _ =>
                     destruct H as (sy & Dy & Cv); exists sy; split; [destruct Dy; constructor; assumption | exact Cv] end ].
    - destruct CL; constructor; destruct t; assumption.
  Qed.
End G.
