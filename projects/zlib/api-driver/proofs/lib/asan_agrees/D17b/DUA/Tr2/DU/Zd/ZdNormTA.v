(*              (W4b part b,           ): the normal twin ZdNormT.normT on the ASan representation. normT X has the same
   ASan memory representation as X (srep_defA_at_normT), as ZdNormT.srep_at_normT has it on U: the DS6a cells read only
   the low bytes normT keeps, the model-level parts read fields normT does not touch, and the shadow and placement read
   array lengths normT keeps. ZdNormT's U proofs, at DS6a / ZdRepA's names. Model and memory facts only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateDeq Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel STower DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdNormW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require Import ZdNormT.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdNormTA () := KReplay.lz_vm "#$8QI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E18DSLayout7ds_ptrs00I:!soT8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A4DS6a<ds6a_scalarsC!u+r:set_gzheadC!vxX6STowerCfields_eqm_transfer!uxg6Segs6a8!uy$egs!vtl;!vt$l!y'$!s{l9!s{$valsC;!syY2DU2Zd7ZdNormT5normT!w_ZMemRel6!w_%!xK`:!xK,!z>f6ZIface3arr!stf4Prog3blk!~-s5cstrm00K!#3-~e01K!#5g05Logic3and01I!sA72eq00C56Stdlib6ZArith6BinInt1Z6moduloC!#5|`6p_strm!t4<3pow!#9#=Z02!sa=mul!u4=of_natK!#8r:3nat!#9^-!sE7!vT9!vo$0!v5b=p_pending_buf!uY=add!t8b8p_window!x7eprev!slehead!~Zm6wrap3!#>oG!x=94True!#@C-!|/21C!s@76eq_sym!#7Bh<!u:%_mod32K!ts=1!zm<4list02!#AH;4prod!#AF-!{U70K!seA1!}^@!tkC1!#?Vr9ds_statu!#@XsCds!}T/_size!t2s>!t2-out!#Bks!t,,!t%s7ds_wrap!x>w!#Dm%!v'vgzindex!u'wmetho!u't=ds_last_flush!u-ww!{?x!t$%bits!t$ymask!}Cw!#;k$!v1x8ds_ins_!x4t<ds_hash!u+x!t'+!x:w!t'+!x=w=!v5+hift!yCwblock_star!t,t?ds_match_length!v;wprev!t3%!t+sB!u4+availabl!zVt;ds_str!wCx>!u5+!t,x<ds_looka!#;+v>!xG'!yNyC!v9$x_chain!t2zA!t2&lazy!z^y8ds_level!zTzategy!}iwgood!v1y=ds_nice!t+}l!yO%ode!t+wd!t+|!#88$!t,|;ds_heap_len!t&|max!v5wlit_buf!#?^v!|X$ym_nex!#M,wsym_en!#K'wopt!x;w=!#RH%ic!t+w:!#;:&e!#I$winse!#<8t9ds_bi_buf!z=wbi_vali!#O:whigh_water!t+s7ds_s!u+v>set!#Da}?set!#BS~9set_dep!#@=t<set_bl_count!w<xbl_tree_dl!t,~e_fc!t,s@!w;$yn_d!u6z!t/2!u8~l!u8~!u8$l!u8z8set_!#K0v8!~o'!#iuh6amap16!#5ev!ts$!s~v!vtw?ds!x}~!t-3!{6u!t-'d!u6~!#3X~=!#Id$!u4z!t+/d!#Q4w!#:#]!}F0W5amap8!#3;sds!#<t$".
Local Open Scope Z_scope.

Lemma prevA_normTA : forall (m : word -> option byte) p X, DS6a.ds6a_prevA m p X -> DS6a.ds6a_prevA m p (normT X).
Proof.
  intros m p X H. unfold DS6a.ds6a_prevA in *. rewrite normT_prev, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_prev X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.
Lemma headA_normTA : forall (m : word -> option byte) p X, DS6a.ds6a_headA m p X -> DS6a.ds6a_headA m p (normT X).
Proof.
  intros m p X H. unfold DS6a.ds6a_headA in *. rewrite normT_head, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_head X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.

Lemma arrays_normTA : forall (m : word -> option byte) S X, DS6a.ds6a_arrays m S X -> DS6a.ds6a_arrays m S (normT X).
Proof.
  intros m S X H. unfold DS6a.ds6a_arrays, DSLayout.dsl_arrays in *.
  rewrite normT_lfc, normT_ldl, normT_dfc, normT_ddl, normT_bfc, normT_bdl, normT_blc, normT_depth.
  assert (Eh : ds_heap (normT X) = ds_heap X) by (destruct X; reflexivity). rewrite Eh.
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
Lemma scalars_normTA : forall (m : word -> option byte) S p X gh,
  DS6a.ds6a_scalars m S p (set_gzhead X gh) -> DS6a.ds6a_scalars m S p (set_gzhead (normT X) gh).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdNormTA ()) [] "#$[Hp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1O1g002;S19Q10Q11Q15O1O1O1pB1000g002]S1:g003;g004DS1;Q!s6$5dS1<f4f3f2g007:S1=f1f0O2O4g008Ug009fS1>f5f4g00;:S1?g00<OS1@Q1=f2f1O2f3f4O3Q!s8$g00=bS1Af2O1f1O2S1B!sE%f0Q1;g00>nS1CQ1>f6f5Q1?!s\%f0f2O2f4f5O3O5g00@2S1D!sE,1f3O2f5f6!t5'Q1Af1O!s=-O3i201HpB1120f2!uT%A:S1EQ1:!s%CE!s+'!sSG!s%;E!s%4!sA2!s2+!sn?g00BHS1FQ19Q1FO1!s-;g00CT!sY$CQ1>p+02<p+02;!vR+g00DlS1Gfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5!yo%!yg$sp+028O2p+02:!tx$!xX&FLS1Hg00FgS1I!uw%GAS1Jg00GaS1K!sR%1g00HgS1Lg00IDS1M!|+$!{|&Ng00IbS1OQ1M!{a$S1Pg00J?S1Qg00J_S1RQ!s%7g00K>S1S!sm%T!s,%U!|I%O1S1VO1O2O2S1WO2S1XQ1XO3g00K]S1YQ!t|$Q1JfsQ1LQ1NQ1OQ1PQ1QQ!si$!s^$ZO2S1[Q1[O3S1\Q!s\-g00L8S1]!uU&Q!t1%^Q1^O3S1_!sQ/fq!sD&`Q1`O3S1a!so2MES1bQ!sr+fpO2!sX&cQ1cO3S1d!sv0o!sD&eQ1eO3S1f!sD0nQ!u,%gQ1gO3S1h!sD/p+029!se&iQ1iO3S1j!se0l!sD&kQ1kO3S1l!sD0k!vJ4RQ!wF%O2!vQ%mQ1mO3S1n!s^0j!tc&oQ1oO3S1p!sD0i!sD&qQ1qO3S1r!sD0h!sD&sQ1sO3S1t!sD0g!sD&uQ1uO3S1v!v{3bS1w!wl1xQ1xO3S1y!so0e!sD&zQ1zO3S1{!so2NjS1|!so1}Q1}O3S1~!sQ2P0S20!sQ021Q21O3S22!tB0b!u3%23Q23O3S24!sD0a!sD&5Q25O3S26!sD0`!sD&7Q27O3S28!sD0_!sD&9Q29O3S2:!sD0^!sD&;Q2;O3S2<!sD0]!u&&=Q2=O3S2>!sD0\!sb&?Q2?O3S2@!sD0[!sD&A!v$%Q6S2Bf[O1!s=&CO3S2D!sX0Z!sA&EQ2EO3S2F!sD0Y!sD&GQ2GO3S2H!sD0X!sD&IQ1JQ2BfX!t7+JO3S2K!sS0W!sA&LQ2LO3S2M!sD0V!sD&NQ2NO3S2O!sD0U!sD&PQ2PO3S2Q!sD0T!sD&RQ2RO3S2S!sD0S!sD&TQ2TO3S2U!sD0R!sD&VQ2VO3S2W!sD0Q!sD&XQ2XO3S2Y!sD0P!sD&ZQ2ZO3S2[!sD/Q1bp+02<Q!#6k%2g00RGS2\Q12Q!s+,!#7&$2]!s,%^!#6;&O2S2_!xv&`Q2`O3S2!#4f/fI!tK&bQ2bO3S2c!tK1M!#A?1Q!tG2!s//!s5,]O1S2dO1S2eO1S2f!t]+1S2g!s,%h!s:,!s@'i!tw&jQ2jO3S2k!u~@!tU,!tO/14O1S2lO1S2m!t03O2S2n!t2&oQ2oO3S2!#4p0H!v'&qQ2qO3S2r!v'E2\Q!uB7s!t6&tQ2tO3S2u!uBA!v_3!s+-!xI'vO1S2wO1S2xO1S2y!uR5z!tB&{Q2{O3S2|!uR0G!uR&}Q2}O3S2~!xWH!tj&g!uX3!tb$30!t@%31Q31O3S3!#5m0D!t@%33Q33O3S3!#5m0C!sD&5Q35O3S36!v@2!#<8,A!#<8&37Q37O3S3!#5|0A!sq&9Q39O3S3!#5|0@!sD&;Q3;O3S3!#5|0?!sD&=Q3=O3S3!#5|0>!tF&?Q3?O3S3!#5|0=!sD&AQ3AO3S3B!sD0<!t$&CQ3CO3S3!#6-0;!sD&EQ3EO3S3!#6-0:!#=73T!#=2'3GQ3GO3S3!#6C09!sw&IQ3IO3S3J!sD08!ty&KQ3KO3S3L!sD0!#6m%3MQ3MO3S3Ng00RlS3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3!t%$XO2S3YO2S3!sr$[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2g00SHS4;!vj$XO2Q1HQ1\Q4:Q!s:&[!s:&_Q49!s:'^!s:&aQ48!s:'`!s:&dQ47!s:'c!s:&fQ46!s:'e!s:&hQ45!s:'g!s:&jQ44!s:'i!s:&lQ43!s:'k!s:&nQ42!s:'m!s:&pQ41!s:'o!s:&rQ40!s:'q!s:&tQ3~!s:'s!s:&vQ3}!s:'u!s:&yQ3|!s:'x!s:&{Q3{!s:'z!s:&~Q3z!s:'}!s:%22Q3y!s:&21!s:&4Q3x!s:'3!s:&6Q3w!s:'5!s:&8Q3v!s:'7!s:&:Q3u!s:'9!s:&<Q3t!s:';!s:&>Q3s!s:'=!s:&@Q3r!s:'?!s:&DQ3qg00SbS4<!s?$CQ2Ag00T>S4=f[O1O4!sN$FQ3p!sb'E!sb&HQ3o!s:'G!s:&KQ3nQ!sq&JQ2IQ4=fX!sl+MQ3m!sX'L!sX&OQ3l!s:'N!s:&QQ3k!s:'P!s:&SQ3j!s:'R!s:&UQ3i!s:'T!s:&WQ3h!s:'V!s:&YQ3g!s:'!{@&2[Q3f!s:'Z!s:&aQ3e!s:'!{+&2cQ3d!s:'b!s:&kQ3c!s:'j!s:&pQ3b!s:'!z4&2rQ3a!s:'!z4&2uQ3`!s:'t!s:&|Q3_!s:'{!s:&~Q3^!s:'!yd&32Q3]!s:&3!yd&34Q3\!s:'!yd&36Q3[!s:'!yd&38Q3Z!s:'!yd&3:Q3Y!s:'!yd&3<Q3X!s:'!yd&3>Q3W!s:'!yd&3@Q3V!s:'!yd&3BQ3U!s:'A!s:&DQ3T!s:'C!s:&FQ3S!s:'!yd&3HQ3R!s:'!yd&3JQ3Q!s:'I!s:&LQ3P!s:'K!s:&NQ3O!s:'MO2g00UQO4!s$~!s$>Q1Dg00UmS4>g00VM!#W'$VmS4?O2S4@g00WLS4AQ1:Q4?g00WlQ1VO4Q4>Q4@Q!s?'Q1PQ1U!s=6MQ16O1!sY9MQ12Q2dO1S4B!sJ>7!sf@12Q2wO1S4CO1S4D!sR@4BO1S4EO1!tz<!#E90!#D3%4F!#BX%4G!t,>8!tuC12Q2l!sp'HO1!#UU'!uP>m!sT%I!u%@4DO1S4J!sJ@2yO1S4K!uqJvO1S4LO1S4M!tO%N!tOAEO1S4O!wnD^!ss%P!wkAGO1!viG\Q!w^'!sVC8!sG%!un?2\!zf$!sr'!vAE15O1S4Q!sYI2\Q!sQH4H!sGCI!ubB4J!t\ICO!wP$R!t>CK!suH2x!uSGN!tiIMO1S4SO1S4TO!wSJ!zi%UO1S4VO1S4WO1S4X!t;GU!u/GO!u/IBO!yVLe!sQI!#Tq&!tk?P!vCK2\Q!vp%!tJ,!|qB!uQ,!wU$YO1S4Z!sf/!w`FZ!t>Q2\Q!t6%[!s^N2\Q!sV1U!t6D4XO1S4\!sW%S4]!t4J!s\$!#[,%S4_!uJM!zP$`O1S4a!sd'b!v`J`!sU%c!s,%d!tBC!#[a-!~>%S4eO!w{Q!sVI4]O!wdK\O1S4f!tRI2\Q!sQH4_!uFL^!uF/!#6:<b!uFLaO1S4g!uFM!sQG4d!sG%T!srBcO!x9K!u%0V!s[%S4!#^u,!ubH!sV0UO4g00XJS4iQ4@O1O3!s$~!s$>Q4>Q1:Q!#ux'!s6%g00XjS4jQ1=Q1Gfs!#xM~!#xMJOsS4kp+029O2S4l!ty'!#_N+!u1+ZDS4mQ!sI/!#_t,g00[hS4n!sF$O2!s[+]GS4o!s[-g00^bS4p!s91`:S4q!s91aTS4r!s91boS4s!s91dIS4t!s91egS4u!s91gAS4v!s91h[S4w!uC0w!uf3j5S4x!sI0|!sI0Q!#re+!sY'kTS4y!t71lmS4z!s91nJS4{!s91ogS4|!s9011DS4}!s912bS4~!s914AS50!s915aS51!s917?S52!s918bS53!s91:>S54!s91;]S55!s91=:S56!s91>YS57!s91@=S58!s91A_S59!s91C8S5:!s91DTS5;!s91F2S5<!s9-Q2_!sB+GPS5=!sB0i!s/'n!sK+HnS5>!sK0s!s/'z!sK+JLS5?!sK/30!sB+KkS5@!tc1MGS5A!sU/!{t11NcS5B!sF$S5C!{w'Q5C!sg+PBS5D!sz1Q^S5E!s91S9S5F!s91TTS5G!s91V2S5H!s91WMS5I!s91XgS5J!s91ZAS5K!s91[]S5L!s91];S5M!s9&iQ1:!#6V~!#6VVQ4jQ1=g01^Sg01`2g01aRg01blg01dIg01ehg01gGg01hhg01jIg01kjg01mKg01ndQ4kg020=S5Ng021JQ4kO1O1O2Q!s7$2b!s724:!s725Z!s727!sH38!sH3:!sH3;X!s72=6!s7+g02>Rg02?Y!sJ,2BQ54!s511!s5+!#7y&5O!z`,!#7y0Q4mQ!sD/!z~-Q4n!sA$!zv+4o!sQ/4p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!ti0!#7B0Q4x!sD0!#7=@Q4y!t$0z!s40{!s40|!s40}!s40~!s4/50!s401!s402!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s4/!#66&Q5=!s=0!#612Q5>!sF0!#6+2Q5?!sF/!#6#&Q5@!tJ0A!s4/!yu05B!sA$S5P!#5p+P!s/'D!sk0E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s4&!#5>~!#5>DO3eQ!$AZ'4l!vV$p+02<!$AZ,!~I$!~E&!sG/O3epB0120i217ds_slid!s7$1i22!s7$trm!s7$2i23Bds_pending_buf_blk!sB$3i24;ds_head!s;+4i25;ds_prev!s;+5i26=ds_window!s=+6i27;ds_sel!s|,7i28=ds_high_water!s=$8i29;ds_bi_va!t}'9i2:9!s;%buf!s9$:i2;9ds_insert!s9$;i2<:ds_matches!s:$<i2==!u_$atic_len!s=$=i2>:ds_opt!s:+>i2?:ds_sym_en!tG%?i2@;!s:&nex!t6%@i2A>ds_lit_bufsiz!w+%Ai2B8ds_depth!s8$Bi2C!vX&p_max!s;$Ci2D!s;+!tK'Di2E7!s;&!s7$Ei2F!u~$l_coun!tH%Fi2G>!s;%max_cod!tH%Gi2H=ds_d!s=1Hi2I=ds_!sT2Ii2J=!sl%tree_dl!s=$Ji2K!s=/fc!s=$Ki2L?ds_dyn_d!sV/Li2M!s?1!sX&Mi2N!s?'l!sX/Ni2O!s?1!sX&Oi2P=ds_nice!x,%!s=$Pi2Q=ds_good!s=-Qi2R!w[$trategy!s;$Ri2S8ds_leve!t<%Si2TA!x}$x_lazy!sh-Ti2UC!sA&chain_leng!w{&Ui2V>!{@'!s>-Vi2W<ds_lookahea!y8%Wi2X>!z3'_sta!zK&Xi2Y!ts&!s;,Yi2ZB!sS+availabl!w\%Zi2[=!tE'!ty,[i2\?!sY+!t]-\i2]!xz%ock!tG-]i2^!|f$ash_shif!s=%^i2_<!s='mas!};%_i2`!s<+bit!|C%`i2a!s<+!{E+ai2b8!}$%_!tQ%bi2c!zs&!v'%ci2d7!u:&!s7$di2e>!~o,!sr+ei2f9!s>+!s9$fi2g!s9$!tl,gi2h!s9%!ti+hi2i!s9%!sr+ii2j!{L$ast_flus!tk%ji2k9ds_metho!tm%ki2l:ds_gzinde!}D%li2m9!s:$!u<+mi2n7ds_wr!}B&ni2o:!#5s+!s:$oi2p>!#6/,ou!w-%pi2qC!#6G1!ty+qi2r>!sC1!s>$ri2s9!#4T%u!u_%s!$O7~!$O7Ni2t1dn0112t0001s112s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121f0O1O8Q1<!ug%Q1BO4!#;v'u2g!y^%ui2v1X!s1$vi2w1!y%%wi2x1S!s1$xi2y1!#<4$yo").
Qed.

Lemma tl_normTA : forall X, TreeModel.tree_lens X -> TreeModel.tree_lens (normT X).
Proof. intros X H. unfold TreeModel.tree_lens in *. nt_rw. exact H. Qed.
Lemma rg_normTA : forall X, ZdRepA.dsk_rangesA X -> ZdRepA.dsk_rangesA (normT X).
Proof. intros X H. unfold ZdRepA.dsk_rangesA in *. nt_rw. exact H. Qed.
Lemma sz_normTA : forall X, ZdRepA.dsizesA X -> ZdRepA.dsizesA (normT X).
Proof.
  intros X H. unfold ZdRepA.dsizesA in *.
  rewrite nT_w_bits, nT_hash_bits, nT_w_size, nT_w_mask, nT_hash_size, nT_hash_mask, nT_hash_shift, nT_lit_bufsize,
    nT_window_size, nT_window, normT_prev, normT_head, nT_pending_buf, nT_pbs, !amap16_len.
  exact H.
Qed.
Lemma by_normTA : forall X, ZdRepA.dsk_bytesA X -> ZdRepA.dsk_bytesA (normT X).
Proof. intros X H. unfold ZdRepA.dsk_bytesA in *. nt_rw. exact H. Qed.
Lemma wa_normTA : forall (m : word -> option byte) p X, DS6a.ds6a_windowA m p X -> DS6a.ds6a_windowA m p (normT X).
Proof. intros m p X H. unfold DS6a.ds6a_windowA in *. nt_rw. exact H. Qed.
Lemma pba_normTA : forall (m : word -> option byte) p X, DS6a.ds6a_pendA m p X -> DS6a.ds6a_pendA m p (normT X).
Proof. intros m p X H. unfold DS6a.ds6a_pendA in *. nt_rw. exact H. Qed.
Lemma bl_normTA : forall hdr L X S p, ZdRepA.dsk_blocksA hdr L X S p -> ZdRepA.dsk_blocksA hdr L (normT X) S p.
Proof. intros hdr L X S p H. unfold ZdRepA.dsk_blocksA, ZdRepA.dsk_boutA, LibRepA.def_blksA in *. nt_rw. exact H. Qed.
Lemma wr_normTA : forall (m : word -> option byte) X S p, ZdRepA.dsk_wrA m X S p -> ZdRepA.dsk_wrA m (normT X) S p.
Proof. intros m X S p H. unfold ZdRepA.dsk_wrA in *. nt_rw. exact H. Qed.
Lemma ap_normTA : forall pv S p X, ZdRepA.dsk_apartA pv S p X -> ZdRepA.dsk_apartA pv S p (normT X).
Proof. intros pv S p X H. unfold ZdRepA.dsk_apartA in *. nt_rw. exact H. Qed.
Lemma iv_normTA : forall X S p, ZdRepA.dsk_invA X S p -> ZdRepA.dsk_invA (normT X) S p.
Proof. intros X S p H. unfold ZdRepA.dsk_invA in *. nt_rw. exact H. Qed.
Lemma sh_normTA : forall (m : word -> option byte) X S p, ZdRepA.dsk_shA m X S p -> ZdRepA.dsk_shA m (normT X) S p.
Proof. intros m X S p H. unfold ZdRepA.dsk_shA in *. nt_rw. exact H. Qed.

Lemma srep_defA_at_normT : forall za zf hdr (m : word -> option byte) L HA pv z X S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z (normT X) S p gh.
Proof.
  intros za zf hdr m L HA pv z X S p gh H. unfold ZdRepA.srep_defA_at_hz in *.
  destruct H as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HDA & PBA & BL & WR & AP & DI & SH).
  split; [exact ZS|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [rewrite nT_gzhead; exact GZ|].
  split; [exact (scalars_normTA m S p X gh SC)|].
  split; [exact (arrays_normTA m S X AR)|].
  split; [exact (tl_normTA X TL)|].
  split; [exact (rg_normTA X RG)|].
  split; [exact (sz_normTA X DZ)|].
  split; [exact (by_normTA X BY)|].
  split; [exact (wa_normTA m p X WA)|].
  split; [exact (prevA_normTA m p X PA)|].
  split; [exact (headA_normTA m p X HDA)|].
  split; [exact (pba_normTA m p X PBA)|].
  split; [exact (bl_normTA _ L X S p BL)|].
  split; [exact (wr_normTA m X S p WR)|].
  split; [exact (ap_normTA pv S p X AP)|].
  split; [exact (iv_normTA X S p DI) | exact (sh_normTA m X S p SH)].
Qed.
