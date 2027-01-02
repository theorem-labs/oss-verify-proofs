(*              (Part D, the deflate top, W r3 / F0b,           ): the P twin of              's representation part.
   normT X (ZdNormT, model level) has the same plain-image memory representation as X: srep_at_normTP. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel STower DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require DS6p ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdNormW. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdNormT.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdNormTP () := KReplay.lz_vm "#$98I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees2E18DSLayout7ds_ptrs00I:!spU8ZlibSpec6zmodel<DeflateState=d!s3%_state00C;!t/U4D17b2DP2Zd4DS6p<ds6p_scalarsC!u$s:set_gzheadC!vvY6STowerCfields_eqm_transfer!t|W!uu'5DPImg5psegs!veg;!ve$l!xp$!svg9!sv$val!tl_U2Zd7ZdNormT5normT!wK[MemRel6!wK%!x8a:!x8,!z,g6ZIface3arr!sug4Prog3blk!}st5cstrm00K!~t~ate01K!#5W05Logic3and01I!sA72eq00C56Stdlib6ZArith6BinInt1Z6moduloC!#5la6p_strm!t5<3pow!#8p=Z02!sa=mul!u5=of_natK!#8c:3nat!#9O-!sE7!vU9!vp$0!v6c=p_pending_buf!uZ=add!t9c8p_window!x:fprev!smfhead!~cn6wrap3!#>eG!xB94True!#@9-!|521C!s@76eq_sym!#7Oi<!u;%_mod32K!tt=1!zs<4list02!#A?;4prod!#A=-!{[70K!seA1!}d@!tkC1!#?Ps9ds_statu!#@StCds!}[/_size!t3t>!t3-out!#Bht!t-,!t&t7ds_wrap!xCx!#Dl%!v-wgzindex!u,xmetho!u,u=ds_last_flush!u0xw!{Gy!t%%bits!t%zmask!}Mx!#;|$!v4y8ds_ins_!x9u<ds_hash!u-y!t++!x?x!t++!xBx=!v8+hift!yIxblock_star!t-u?ds_match_length!v>xprev!t4%!t,tB!u6+availabl!z]u;ds_str!wGy>!u7+!t-y<ds_looka!#;?w>!xL'!yTzC!v<$x_chain!t3{A!t3&lazy!zez8ds_level!z[{ategy!}sxgood!v4z=ds_nice!t,~l!yU%ode!t,xd!t,}!#8H$!t-};ds_heap_len!t'}max!v8xlit_buf!#?uw!|a$ym_nex!#MQxsym_en!#KMxopt!x@x=!#Rq%ic!t,x:!#;M&e!#IHxinse!#<Lu9ds_bi_buf!zDxbi_vali!#O`xhigh_water!t,t7ds_s!u-w>set!#D}~?set!#Bm~e9set_dep!#@Uu<set_bl_count!w@ybl_tree_dl!t-~ee_fc!t-t@!w?$yn_d!u8{!t02!u:~_l!u:~!u:%l!u:{8set_!#KRw8!~z'!#jZi6amap16!#5sw!tu$!t#w!vxx?ds!y'~!t/4!{>v!t/'d!u8~!u8$!#3d{=!#J,$!u6{!t,/d!#Q\x!#:9^!}P0W5amap8!#3Gtds!#=1$".
Local Open Scope Z_scope.

Lemma prevA_normTP : forall (m : word -> option byte) p X, DS6p.ds6p_prevA m p X -> DS6p.ds6p_prevA m p (normT X).
Proof.
  intros m p X H. unfold DS6p.ds6p_prevA in *. rewrite normT_prev, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_prev X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.
Lemma headA_normTP : forall (m : word -> option byte) p X, DS6p.ds6p_headA m p X -> DS6p.ds6p_headA m p (normT X).
Proof.
  intros m p X H. unfold DS6p.ds6p_headA in *. rewrite normT_head, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_head X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.

Lemma arrays_normTP : forall (m : word -> option byte) S X, DS6p.ds6p_arrays m S X -> DS6p.ds6p_arrays m S (normT X).
Proof.
  intros m S X H. unfold DS6p.ds6p_arrays, DSLayout.dsl_arrays in *.
  rewrite normT_lfc, normT_ldl, normT_dfc, normT_ddl, normT_bfc, normT_bdl, normT_blc, normT_depth, nT_heap.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_ltree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H1)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_ltree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H2)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_dtree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H3)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_dtree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H4)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_tree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H5)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_tree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H6)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_count X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H7)]|].
  split; [exact H8|].
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap8 (arr_get (ds_depth X) i))); [intros i; rewrite amap8_get; reflexivity|].
  exact (cells1_wrap8' _ _ _ _ _ _ H9).
Qed.

(** the scalar fields: only match_start / prev_match change, each to a value with the same 4-byte cell *)
Lemma scalars_normTP : forall (m : word -> option byte) S p X gh,
  DS6p.ds6p_scalars m S p (set_gzhead X gh) -> DS6p.ds6p_scalars m S p (set_gzhead (normT X) gh).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdNormTP ()) [] "#$[/p%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1O1g002;S19Q10Q11Q15O1O1O1pB1000g002]S1:g003;g004ES1;Q!s6$5fS1<f4f3f2g0077S1=f1f0O2O4g008Sg009eS1>f5f4g00:mS1?g00<=S1@Q1=f2f1O2f3f4O3Q!s8$g00=KS1Af2O1f1O2S1B!sE%f0Q1;g00>XS1CQ1>f6f5Q1?!s\%f0f2O2f4f5O3O5g00?]S1D!sE,1f3O2f5f6!t5'Q1Af1O!s=-O3i201HpB1120f2!uT%@fS1EQ1:!s%CE!s+'!sSG!s%;E!s%4!sA2!s2+!sn?g00B5S1FQ19Q1FO1!s-;g00CB!sY$CQ1>p+02<p+02;!vR+g00D[S1Gfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5!yo%!yg$sp+028O2p+02:!tx$!xX&F<S1Hg00FWS1I!uw%G1S1Jg00GQS1K!sR%1g00HXS1Lg00I5S1M!|+$!{|&Ng00ISS1OQ1M!{a$S1Pg00J0S1Qg00JPS1RQ!s%7g00JoS1S!sm%T!s,%U!|I%O1S1VO1O2O2S1WO2S1XQ1XO3g00KNS1YQ!t|$Q1JfsQ1LQ1NQ1OQ1PQ1QQ!si$!s^$ZO2S1[Q1[O3S1\Q!s\-g00KiS1]!uU&Q!t1%^Q1^O3S1_!sQ/fq!sD&`Q1`O3S1a!so2M7S1bQ!sr+fpO2!sX&cQ1cO3S1d!sv0o!sD&eQ1eO3S1f!sD0nQ!u,%gQ1gO3S1h!sD/p+029!se&iQ1iO3S1j!se0l!sD&kQ1kO3S1l!sD0k!vJ4RQ!wF%O2!vQ%mQ1mO3S1n!s^0j!tc&oQ1oO3S1p!sD0i!sD&qQ1qO3S1r!sD0h!sD&sQ1sO3S1t!sD0g!sD&uQ1uO3S1v!v{3TS1w!wl1xQ1xO3S1y!so0e!sD&zQ1zO3S1{!so2N]S1|!so1}Q1}O3S1~!sQ2OdS20!sQ021Q21O3S22!tB0b!u3%23Q23O3S24!sD0a!sD&5Q25O3S26!sD0`!sD&7Q27O3S28!sD0_!sD&9Q29O3S2:!sD0^!sD&;Q2;O3S2<!sD0]!u&&=Q2=O3S2>!sD0\!sb&?Q2?O3S2@!sD0[!sD&A!v$%PkS2Bf[O1!s=&CO3S2D!sX0Z!sA&EQ2EO3S2F!sD0Y!sD&GQ2GO3S2H!sD0X!sD&IQ1JQ2BfX!t7+JO3S2K!sS0W!sA&LQ2LO3S2M!sD0V!sD&NQ2NO3S2O!sD0U!sD&PQ2PO3S2Q!sD0T!sD&RQ2RO3S2S!sD0S!sD&TQ2TO3S2U!sD0R!sD&VQ2VO3S2W!sD0Q!sD&XQ2XO3S2Y!sD0P!sD&ZQ2ZO3S2[!sD/Q1bp+02<Q!#6k%2g00R=S2\Q12Q!s+,!#7&$2]!s,%^!#6;&O2S2_!xv&`Q2`O3S2!#4f/fI!tK&bQ2bO3S2c!tK1M!#A<+!tA2!s%2!sJ&]O1S2dO1S2eO1S2f!tW+1S2g!s3,!s9'h!tj&iQ2iO3S2j!uq@!tN,!tQ/14O1S2kO1S2l!t03O2S2m!t2&nQ2nO3S2o!uv0H!uv&pQ2pO3S2q!uvB!tH&gO1S2r!uE3s!t9&tQ2tO3S2u!uEA!v^2!s+/!x?'vO1S2wO1S2xO1S2y!uU5z!tB&{Q2{O3S2|!uU0G!uU&}Q2}O3S2~!xME!uM430!t1%31Q31O3S3!#5T0D!t1%33Q33O3S3!#5T0C!sD&5Q35O3S36!v12!#;w,A!#;w&37Q37O3S3!#5c0A!sq&9Q39O3S3!#5c0@!sD&;Q3;O3S3!#5c0?!sD&=Q3=O3S3!#5c0>!tF&?Q3?O3S3!#5c0=!sD&AQ3AO3S3B!sD0<!t$&CQ3CO3S3!#5m0;!sD&EQ3EO3S3!#5m0:!#<v3T!#<q'3GQ3GO3S3!#6&09!sw&IQ3IO3S3J!sD08!ty&KQ3KO3S3L!sD0!#6T%3MQ3MO3S3Ng00RbS3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3!t%$XO2S3YO2S3!sr$[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2g00S>S4;!vj$XO2Q1HQ1\Q4:Q!s:&[!s:&_Q49!s:'^!s:&aQ48!s:'`!s:&dQ47!s:'c!s:&fQ46!s:'e!s:&hQ45!s:'g!s:&jQ44!s:'i!s:&lQ43!s:'k!s:&nQ42!s:'m!s:&pQ41!s:'o!s:&rQ40!s:'q!s:&tQ3~!s:'s!s:&vQ3}!s:'u!s:&yQ3|!s:'x!s:&{Q3{!s:'z!s:&~Q3z!s:'}!s:%22Q3y!s:&21!s:&4Q3x!s:'3!s:&6Q3w!s:'5!s:&8Q3v!s:'7!s:&:Q3u!s:'9!s:&<Q3t!s:';!s:&>Q3s!s:'=!s:&@Q3r!s:'?!s:&DQ3qg00SXS4<!s?$CQ2Ag00T4S4=f[O1O4!sN$FQ3p!sb'E!sb&HQ3o!s:'G!s:&KQ3nQ!sq&JQ2IQ4=fX!sl+MQ3m!sX'L!sX&OQ3l!s:'N!s:&QQ3k!s:'P!s:&SQ3j!s:'R!s:&UQ3i!s:'T!s:&WQ3h!s:'V!s:&YQ3g!s:'!{@&2[Q3f!s:'Z!s:&aQ3e!s:'!{+&2cQ3d!s:'b!s:&jQ3c!s:'!z\&2oQ3b!s:'n!s:&qQ3a!s:'p!s:&uQ3`!s:'t!s:&|Q3_!s:'{!s:&~Q3^!s:'!yd&32Q3]!s:&3!yd&34Q3\!s:'!yd&36Q3[!s:'!yd&38Q3Z!s:'!yd&3:Q3Y!s:'!yd&3<Q3X!s:'!yd&3>Q3W!s:'!yd&3@Q3V!s:'!yd&3BQ3U!s:'A!s:&DQ3T!s:'C!s:&FQ3S!s:'!yd&3HQ3R!s:'!yd&3JQ3Q!s:'I!s:&LQ3P!s:'K!s:&NQ3O!s:'MO2g00UHO4!s$~!s$>Q1Dg00UdS4>g00VD!#Vj$VdS4?O2S4@g00WCS4AQ1:Q4?g00WcQ1VO4Q4>Q4@Q!s?'Q1PQ1U!s=6MQ16O1!sY9MQ2e!sB=17!sB>!#AY$wO1S4BO1S4C!sR@2eO1S4DO1!tr<2!#D1/!#Ct%4E!#BP%4F!t,>8!tuC12Q2k!sp'GO1!#U4'!uP>l!sT%H!u%@4CO1S4I!sJ@2yO1S4J!uqJvO1S4KO1S4L!tO%M!tOADO1S4N!wnD^!ss%O!sO@4FO1!viG\Q!w^'!sVC8!sG%!un?2\!z^$!sr'!vAE15O1S4P!sYI2\Q!sQH4G!sGCH!ubB4I!t\IBO!wP$Q!t>CJ!suH2x!uSGM!tiILO1S4RO1S4SO!wSJ!zi%TO1S4UO1S4VO1S4W!t;GT!u/GN!u/FfO!yQL2dO1S4XO!yQL!sQG4O!tML\Q!vx%!s|,!|yB!tX,!w]$YO1S4Z!sf/!whFZ!t>Q2\Q!t6%[!s^N2\Q!sV1U!t6D4WO1S4\!sW%S4]!t4J!s\$!#Zl%S4_!uJM!zX$`O1S4a!sd'b!v`J`!sU%c!s,%d!tBC!#[W-!~F%S4eO!w{Q!sVI4]O!wdK\O1S4f!tRI2\Q!sQH4_!uFL^!uF/!#6B<b!uFLaO1S4g!uFM!sQG4d!sG%T!srBcO!x9K!u%0!#qw%S4hO!v'G!s_,!sV0UO4g00XAS4iQ4@O1O3!s$~!s$>Q4>Q1:Q!#u_'!s6%g00XaS4jQ1=Q1Gfs!#x4~!#x4JOsS4kp+029O2S4l!ty'!#_N+!u1+Z<S4mQ!sI/!#_t,g00[aS4n!sF$O2!s[+]AS4o!s[-g00^]S4p!s91`6S4q!s91aQS4r!s91bmS4s!s91dHS4t!s91egS4u!s91gBS4v!s91h]S4w!uC0w!uf3j8S4x!sI0|!sI0Q!#rL+!sY'kXS4y!t71m2S4z!s91nPS4{!s91onS4|!s9011LS4}!s912kS4~!s914KS50!s915lS51!s917KS52!s918oS53!s91:LS54!s91;lS55!s91=JS56!s91>jS57!s91@OS58!s91B2S59!s91CLS5:!s91DiS5;!s91FHS5<!s9-Q2_!sB+GgS5=!sB0h!s/'m!sK+IFS5>!sK0s!s/'z!sK+JeS5?!sK/30!sB+LES5@!tc1MbS5A!sU/!{t11O?S5B!sF$S5C!{w'Q5C!sg+P_S5D!sz1R<S5E!s91SXS5F!s91U4S5G!s91VSS5H!s91WoS5I!s91YJS5J!s91ZeS5K!s91\BS5L!s91]aS5M!s9&iQ1:!#6V~!#6VVQ4jQ1=g01_:g01`Zg01b;g01cVg01e4g01fTg01h4g01iVg01k8g01lZg01n<g01oVQ4kg0210S5Ng022>Q4!#Rp$2Q!s7$3W!s7250!s726Q!s7282!s729S!s72;4!s72<!sH3>!sj,g02?Og02@!tX-2BQ54!s511!s5+!#7y&5O!z`,!#7y0Q4mQ!sD/!z~-Q4n!sA$!zv+4o!sQ/4p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!ti0!#7B0Q4x!sD0!#7=@Q4y!t$0z!s40{!s40|!s40}!s40~!s4/50!s401!s402!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s4/!#66&Q5=!s=0!#612Q5>!sF0!#6+2Q5?!sF/!#6#&Q5@!tJ0A!s4/!yu05B!sA$S5P!#5p+P!s/'D!sk0E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s4&!#5>~!#5>DO3eQ!$AA'4l!vV$p+02<!$AA,!~I$!~E&!sG/O3epB0120i217ds_slid!s7$1i22!s7$trm!s7$2i23Bds_pending_buf_blk!sB$3i24;ds_head!s;+4i25;ds_prev!s;+5i26=ds_window!s=+6i27;ds_sel!s|,7i28=ds_high_water!s=$8i29;ds_bi_va!t}'9i2:9!s;%buf!s9$:i2;9ds_insert!s9$;i2<:ds_matches!s:$<i2==!u_$atic_len!s=$=i2>:ds_opt!s:+>i2?:ds_sym_en!tG%?i2@;!s:&nex!t6%@i2A>ds_lit_bufsiz!w+%Ai2B8ds_depth!s8$Bi2C!vX&p_max!s;$Ci2D!s;+!tK'Di2E7!s;&!s7$Ei2F!u~$l_coun!tH%Fi2G>!s;%max_cod!tH%Gi2H=ds_d!s=1Hi2I=ds_!sT2Ii2J=!sl%tree_dl!s=$Ji2K!s=/fc!s=$Ki2L?ds_dyn_d!sV/Li2M!s?1!sX&Mi2N!s?'l!sX/Ni2O!s?1!sX&Oi2P=ds_nice!x,%!s=$Pi2Q=ds_good!s=-Qi2R!w[$trategy!s;$Ri2S8ds_leve!t<%Si2TA!x}$x_lazy!sh-Ti2UC!sA&chain_leng!w{&Ui2V>!{@'!s>-Vi2W<ds_lookahea!y8%Wi2X>!z3'_sta!zK&Xi2Y!ts&!s;,Yi2ZB!sS+availabl!w\%Zi2[=!tE'!ty,[i2\?!sY+!t]-\i2]!xz%ock!tG-]i2^!|f$ash_shif!s=%^i2_<!s='mas!};%_i2`!s<+bit!|C%`i2a!s<+!{E+ai2b8!}$%_!tQ%bi2c!zs&!v'%ci2d7!u:&!s7$di2e>!~o,!sr+ei2f9!s>+!s9$fi2g!s9$!tl,gi2h!s9%!ti+hi2i!s9%!sr+ii2j!{L$ast_flus!tk%ji2k9ds_metho!tm%ki2l:ds_gzinde!}D%li2m9!s:$!u<+mi2n7ds_wr!}B&ni2o:!#5s+!s:$oi2p>!#6/,ou!w-%pi2qC!#6G1!ty+qi2r>!sC1!s>$ri2s9!#4T%u!u_%s!$Nv~!$NvNi2t1dn0112t0001s112s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121f0O1O8Q1<!ug%Q1BO4!#;v'u2g!y^%ui2v1X!s1$vi2w1!y%%wi2x1S!s1$xi2y1!#<4$yo").
Qed.

Lemma tl_normTP : forall X, TreeModel.tree_lens X -> TreeModel.tree_lens (normT X).
Proof. intros X H. unfold TreeModel.tree_lens in *. nt_rw. exact H. Qed.
Lemma rg_normTP : forall X, ZdRepP.dsk_ranges X -> ZdRepP.dsk_ranges (normT X).
Proof. intros X H. unfold ZdRepP.dsk_ranges in *. nt_rw. exact H. Qed.
Lemma sz_normTP : forall X, ZdRepP.dsizesP X -> ZdRepP.dsizesP (normT X).
Proof. intros X H. unfold ZdRepP.dsizesP in *. nt_rw. exact H. Qed.
Lemma by_normTP : forall X, ZdRepP.dsk_bytes X -> ZdRepP.dsk_bytes (normT X).
Proof. intros X H. unfold ZdRepP.dsk_bytes in *. nt_rw. exact H. Qed.
Lemma wa_normTP : forall (m : word -> option byte) p X, DS6p.ds6p_windowA m p X -> DS6p.ds6p_windowA m p (normT X).
Proof. intros m p X H. unfold DS6p.ds6p_windowA in *. nt_rw. exact H. Qed.
Lemma pba_normTP : forall (m : word -> option byte) p X, DS6p.ds6p_pendA m p X -> DS6p.ds6p_pendA m p (normT X).
Proof. intros m p X H. unfold DS6p.ds6p_pendA in *. nt_rw. exact H. Qed.
Lemma bl_normTP : forall hdr L X S p, ZdRepP.dsk_blocks_hz hdr L X S p -> ZdRepP.dsk_blocks_hz hdr L (normT X) S p.
Proof. intros hdr L X S p H. unfold ZdRepP.dsk_blocks_hz, ZdRepP.dsk_bout, LibInvD.def_blks in *. nt_rw. exact H. Qed.
Lemma wr_normTP : forall (m : word -> option byte) X S p, ZdRepP.dsk_wr m X S p -> ZdRepP.dsk_wr m (normT X) S p.
Proof. intros m X S p H. unfold ZdRepP.dsk_wr in *. nt_rw. exact H. Qed.
Lemma ap_normTP : forall pv S p X, ZdRepP.dsk_apart pv S p X -> ZdRepP.dsk_apart pv S p (normT X).
Proof. intros pv S p X H. unfold ZdRepP.dsk_apart in *. nt_rw. exact H. Qed.
Lemma iv_normTP : forall X S p, ZdRepP.dsk_inv X S p -> ZdRepP.dsk_inv (normT X) S p.
Proof. intros X S p H. unfold ZdRepP.dsk_inv in *. nt_rw. exact H. Qed.

Lemma srep_at_normTP : forall (m : word -> option byte) L HA pv z X S p gh,
  ZdRepP.srep_at m L HA pv z X S p gh -> ZdRepP.srep_at m L HA pv z (normT X) S p gh.
Proof.
  intros m L HA pv z X S p gh H. unfold ZdRepP.srep_at, ZdRepP.srep_at_hz in *.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & SZ & BY & WA & PA & HDA & PBA & BL & WR & AP & IV).
  split; [exact ZS|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [rewrite nT_gzhead; exact GZ|].
  split; [exact (scalars_normTP m S p X gh SC)|].
  split; [exact (arrays_normTP m S X AR)|].
  split; [exact (tl_normTP X TL)|].
  split; [exact (rg_normTP X RG)|].
  split; [exact (sz_normTP X SZ)|].
  split; [exact (by_normTP X BY)|].
  split; [exact (wa_normTP m p X WA)|].
  split; [exact (prevA_normTP m p X PA)|].
  split; [exact (headA_normTP m p X HDA)|].
  split; [exact (pba_normTP m p X PBA)|].
  split; [exact (bl_normTP _ L X S p BL)|].
  split; [exact (wr_normTP m X S p WR)|].
  split; [exact (ap_normTP pv S p X AP)|].
  exact (iv_normTP X S p IV).
Qed.
