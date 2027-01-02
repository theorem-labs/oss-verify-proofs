(* SPDX-License-Identifier: MIT *)
(* gzio c3: printf's count is the length of its text.  The count [printf_pieces_f] returns (what vsnprintf
   returns) is the total length of its pieces, if the fmt_fp pieces function [FPP] counts its own output.  The
   gz model's gzvprintf takes vsnprintf's result as the output's length, so its contract needs this. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Printf_count () := KReplay.lz_vm "##RSI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list!sF45Logic2eq!s`>6option!t&?prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4Spec;PrintfModel;tail_piecesK!ttC1K!ttA1!ux9or00C56Stdlib6ZArith6BinInt1Z4land!uT{8LEFT_ADJK!xG?1!tM|ZERO_PAD!t/o6Prelim7zlength!vw<3ltb!sC=sub!ul{7INT_MAX!tK=max!{V=bool00!zJD2!t,=ad!yg|:pad!|<4!yi62!sD=8positive!sKI3!sKG1!|m>xorC!vk;3appK!#5+@2!sFB1C4!tI&5Lists4List6concatC!~m76eq_ind!#3175False!#6H94True!y04!sB/1!t?89!s{$_ind!sa82eq!s_:7f_equalC5!wH+!w@&6PosDef3Pos!z+$!wD;7pos_sub!yB@3!zkj1P<!zh%_count@!zi,_len_c!xt<4and!#31=eq!sC>l!yt4!vZ%8!xT%_r!uSy;pad_flags_c!tk=b2z!sC34Znat5Nat2Z9is_nonneg!v8<6!#6bA2le!sB<6of_natI!|,'9micromega:ZM!s1';!s[%!v6$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eK!}t5!yb-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#5g=!ur$1!vY<8B!u#&C!y&@CZ!sT$Checker_sou!#4h3!#;u21!sxA=!sx0C!y^<4f!#7?:3and!#CK=2lt!{n=ltb_!sF>8max_spec!{d@!xQF3!xQI!z:G3!w6B2K!w6@!~402!teD5Psatz06!sOK4!v&>3Pol!{SF!sp&!{2=3nat!sEC1!u|N1!xL@!x%J5!xsE4!zFAge!xlF6!sJF5!|T+4Bool!s'$;andb_true_r!sE6<!sE$false_r!{u=land_0_l!#<#xA!#JU%_!#C$$6_c".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma zlength_concat_app_c : forall {A} (ps qs : list (list A)),
  zlength (concat (ps ++ qs)) = zlength (concat ps) + zlength (concat qs).
Proof. intros. unfold zlength. rewrite concat_app, length_app. lia. Qed.
Lemma zlength_concat_cons_c : forall {A} (p : list A) ps, zlength (concat (p :: ps)) = zlength p + zlength (concat ps).
Proof. intros. unfold zlength. cbn [concat]. rewrite length_app. lia. Qed.
Lemma zlength_concat_nil_c : forall {A}, zlength (concat (@nil (list A))) = 0.
Proof. reflexivity. Qed.
Lemma zlength_concat6_c : forall (p1 p2 p3 p4 : list (list Z)) (a b : list Z),
  zlength (concat (p1 ++ [a] ++ p2 ++ p3 ++ [b] ++ p4)) =
  zlength (concat p1) + zlength a + zlength (concat p2) + zlength (concat p3) + zlength b + zlength (concat p4).
Proof. intros. unfold zlength. rewrite !concat_app. cbn [concat]. rewrite !app_nil_r, !length_app. lia. Qed.

(* one flag bit of a word: clear or set *)
Lemma land_bit_c : forall a n, 0 <= n -> Z.land a (2 ^ n) = 0 \/ Z.land a (2 ^ n) = 2 ^ n.
Proof.
  intros a n Hn. destruct (Z.testbit a n) eqn:E; [right | left]; apply Z.bits_inj'; intros i Hi;
    rewrite Z.land_spec, Z.pow2_bits_eqb by lia; destruct (Z.eqb_spec n i) as [<-|NE];
    rewrite ?E, ?Z.bits_0, ?andb_true_r, ?andb_false_r; try reflexivity.
Qed.
Lemma land_lxor_c : forall a b c, Z.land (Z.lxor a b) c = Z.lxor (Z.land a c) (Z.land b c).
Proof.
  intros. apply Z.bits_inj'. intros i _. rewrite Z.land_spec, !Z.lxor_spec, !Z.land_spec.
  destruct (Z.testbit a i), (Z.testbit b i), (Z.testbit c i); reflexivity.
Qed.

(* the three padding conditions of tail_pieces depend only on the LEFT_ADJ and ZERO_PAD bits *)
Lemma pad_flags_c : forall fl, Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0 ->
  let t1 := Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0 in
  let t2 := Z.land (Z.lxor fl ZERO_PAD) (Z.lor LEFT_ADJ ZERO_PAD) =? 0 in
  let t4 := Z.land (Z.lxor fl LEFT_ADJ) (Z.lor LEFT_ADJ ZERO_PAD) =? 0 in
  (Z.b2z t1 + Z.b2z t2 + Z.b2z t4 = 1).
Proof.
  intros fl H. cbv zeta. rewrite !land_lxor_c. unfold LEFT_ADJ, ZERO_PAD in *.
  replace (Z.lor 8192 65536) with 73728 by reflexivity.
  replace (Z.land fl 73728) with (Z.lor (Z.land fl 8192) (Z.land fl 65536))
    by (change 73728 with (Z.lor 8192 65536); rewrite Z.land_lor_distr_r; reflexivity).
  destruct (land_bit_c fl 13 ltac:(lia)) as [A|A]; destruct (land_bit_c fl 16 ltac:(lia)) as [B|B];
    change (2 ^ 13) with 8192 in A; change (2 ^ 16) with 65536 in B; rewrite A, B in *;
    first [ reflexivity | destruct H as [H|H]; discriminate H ].
Qed.

Lemma pad_pieces_len_c : forall c w l f q, pad_pieces c w l f = Some q ->
  zlength (concat q) = if (Z.land f (Z.lor LEFT_ADJ ZERO_PAD) =? 0) && (l <? w) then w - l else 0.
Proof.
  intros c w l f q E. unfold pad_pieces in E.
  destruct (Z.land f (Z.lor LEFT_ADJ ZERO_PAD) =? 0); destruct (w <=? l) eqn:W; cbn [negb orb andb] in E |- *.
  - inversion E; subst. replace (l <? w) with false by (symmetry; apply Z.ltb_ge; apply Z.leb_le in W; lia). reflexivity.
  - destruct (256 <=? w - l); [discriminate|]. inversion E; subst.
    replace (l <? w) with true by (symmetry; apply Z.ltb_lt; apply Z.leb_gt in W; lia).
    rewrite zlength_concat_cons_c, zlength_concat_nil_c. unfold zlength, zrepeat. rewrite repeat_length.
    apply Z.leb_gt in W. lia.
  - inversion E; subst. reflexivity.
  - inversion E; subst. reflexivity.
Qed.

Lemma tail_pieces_len_c : forall cnt fl w p prefix body ps r,
  tail_pieces cnt fl w p prefix body = Some (ps, r) ->
  Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0 ->
  r = cnt + zlength (concat ps).
Proof.
  ltac2:(KReplay.run1z (kr_t_Printf_count ()) [] "#'o:p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10Q!s%'g000NS11Q10O1Q!s-/!s1%O1S12!sN&nS13g001HS14g001jS15Q!sD$O2S16O1S17g002Jf7f6f5f4f3f2O6g003nS18Q16g004PS19!s\%f1f0O4O2O3g0050S1:Q13!t:%5JS1;f7g005hS1<O2g007IS1=O3!sJ%Q!sE&7gS1>O2Q1=O3!sL$9HS1?Q10f5O2S1@!sQ$@!s{%:cS1Ag00;@S1Bg00;]S1Cf1!s]$==S1Df8f0O2!s6%ZS1EQ1E!t<$7!s/$7f0g00>:S1FQ!ud%G!s>%Q1AQ1BQ1Cf=O2Q1Df;g00>\S1Hf3Q1Df:f2O2O2S1IO2S1JO2S1KQ1GQ14!u~$7g00?9S1Lg00@\S1Mg00A:S1NQ!s%-g00A_S1O!wX%P!s,%Q!s,%RQ1JQ1If<O4!sz+Q1LQ1M!sh2BDS1SQ!sk'TO1!s$%S1UQ1Df<Q1Hf4!u6$f3O2S1VO2S1WO2S1XQ1Wg00BiS1Yf=Q1>O2!t:3!si%f4O2S1Zf4Q1=!sH3RQ1Df>Q1Hf6Q1Df=!wh%[O2S1\O2S1]Q1\Q1Yf?Q1<!t-%8Q16Q!yD'g00CGS1^!zX'f3Q!s3,g00CdS1_!sC+=g00DDS1`!{//aO3S1b!s]-f2!s3/1!s3-Q!sr-<Q!s`%cf0O3!s$'Q1HfAQ1Df?Q1Hf7!uR$f6O2S1dO2S1eO2S1fO2O4O2Q1Gi201xi212p4n10112000021112100!sF$22p3!sA22!sA&32p2!sA23!sA&42p1!sA2400n010!s#$20001!s41!vt2f7f6O!w{$g!|i'f7Q1Hf>Q!|U$g00DdS1hQ10f8O!{-$O3S1ii251EpB1125f0!|3'G!t'36f5!t'%j!~B$E?S1k!sP'7!y4$6p-0!|f$E[S1lg00F8i261o!uK%6!uK$!u4%i271epB0127S1mg00FTS1nQ1gf0O6Q!sb$G0S1oQ1if0O2i281HpB2128!s[$5!~$/!}h,<!}h%:Q1Hf!s0$9f1!}c%pO2S1q!x+$!{-4qQ1pf;!{i6JQ1IQ1Yf<!|2;Vf3!|%;=Q1Hf5Q1ZO2S1rO2S1sQ1rQ1Yf>!{x9Q!{s:Q1c!{JT;!{J$!{G3@Q1]!{&+!zw8!zq8!zk8!zeCQ1jO3Q1KQ!#6v5!wJ7sQ1rf>O4S1t!w+4!#3Q,!wM9df6!wM;@Q1Hf8!~8$f7!xy%uO2S1vQ1uQ1YfA!wSS!w',?!w'$!wbT>!#4-%w!we3CQ1DfAQ1Hf9!u0$!}X%S1xO2S1y!x#~!x#2!~S19f8!~S%z!#3X'9!yc&?!vG$hQ10f:!#3S+{!#3NC8f7!sy%|O3Q!#3I+mQ1nQ1z!~_&Q1oQ1{f0O2!~U7!xV2XQ1Wf=!y06!}&-!yQ9[f5!yQ9fQ1eQ1Yf@!y7Sw!y$Jb!xn3BQ1v!xT}Q!w4%!|l&O1S1}g00GOS1~Q1}f0O2S2!wy%}!uy']Q1\f?O4f0O3!v>'!sF/vQ1ufA!sF'!w_0f1!w04DfBQ1Hf:!{L$f9!{B$21O2Q21Q1YfC!wh&S22!sa7f:O2S23f:!wt$S2!~J7DQ1Hf<Q1DfCf;!t-%5O2S26Q25Q1YfE!x9&S27!~MVC!~MYB!#711S28!x]%GQ1DfEQ1Hf=!u3$f<!u%%9O2S2!ud$;!xz}!}G1=f<!}G$2<!~B+=Q1HfD!~B0>!~B+2=!~B%i292P1!s2$9f1!y64yQ1xfB!|I&2!yy%>!yA4Q!x_/!xF/!wl@4Q!vf$!vBj!v,1>f=!#L7$!z>,CQ1Hf;Q23O2S2?O2Q2?Q1YfD!#3]'}Q!|L0UQ!z4/!sJ$!|T8!t'$F!#C$%DfEf=!xs%@O2Q2@Q1YfG!se0!|sEGf?O2f?!|5&A!|56IQ!#Fk&Hf@O2S2BO2S2CO2Q2CQ1YfJ!|5+D!wG>9!{V:H!#:}$2E!|8TG!|8-S2F!#5o+LQ1DfJ!#5y%DfIfAO2S2G!zM%S2H!xqvCfB!{x%I!{x+!xq$J!{x0D!tO%J!{{%K!{{':2P2!s2$:!{{3!wh%Q1Hf?!xg$!|b%S2LO2Q2LQ1YfH!yh'!|88!x=-!wcM!wQ13Q!vy+!vXU!vC1DfC!|602Bf@!#<;%!{u5GfA!sB$!{m=KfCO2fC!sL-!{T@!{2$NQ1HfFQ1DfMfE!vj%MO2Q2MQ1YfO!{/+N!vJ>>!zM:M!{/&O!sS/8!{/GL!{/+S2P!#=x-QQ1DfO!#8K'NfF!u%%QO2S2RO2S2S!wXaIf!xA$S2T!zu+!~L$P!zu0J!#7o+U!zr';2P3!s2$;!zr8LfDO2fD!xL%!zY8!w%L!vo>2Q!vN-!v&@!um1JfI!zG-RQ2RQ2QQ1YfP!#CC'!zO2!yS$PQ1HfH!wZ$fG!wP%VO2Q2VQ1YfQ!sa&!#A3:DfR!~o&DfQfI!se%WO2Q2WQ1YfS!se0!{/4!vI<C!yj:R!zL&X!sS/=!s3/7!s`:Q!s`&Y!#EF2VQ1DfT!#6_'SfK!y-&2S2Z!wBLOfN!z1%[!z1+O!t+&!z1-P!z1,\!z1'<2P4!s2$<!#>z5DfSQ1HfK!w/$!zp%S2]O2Q2]Q1YfT!xG'!zJ/!vsI!vaK2Yf1!vO-!v1'!ut1PfO!z8'!tRBD!we:S!we&^!|?;!|10Q2Xf2!x51WQ1DfUQ1HfM!x?$fL!x5'!w^%_!ti%!z44fSfR!sH%`!x$+!w:$Z!x$0T!wA%aO2O3pB1000!#O@'2_!sy3QfP!sy%b!v0FE!v0:T!v0&!#XE/?!s3/!#:}0^f3!v01XQ1DfVQ1HfN!v:$fM!v0/!u&3RfQ!u&%dO3g00GiS2e!u/$0!}k'6Q1!uk$!#j=%!s4$f0i2=1pi2>1li2?1zn200112=00012012>12!vd%0fZQ1DfX!#7-%DfWfO!|u'f!sH%Q1DfY!#8o'X!|<'S2gf[Q1Mg00HFf1!#Gg$hO1g00HgS2i!s9%i2@1yi2A2y'n0112@0003001012A!s'$!t2&!ss$2if0!#jB%IHS2jQ2hO1!s]9i2B2x!sy%0!sB,B!s'$!~u%!#`^%!uk$!#`Y$!x\>F!x\:U!x\&k!sS/@!s3/:!x\0cf4!x\1Y!vr$Q1HfO!xf$fN!x\'S2l!x_$2`!#VR$3!u}$lfRO3Q!xR&2!xR-2!xR02f0f1!xC92!s%%i2C1mpB112C!s+$>!s@'!#q0,2f1f0!ue/1f4f0f2O2O3i2D1ai2E2l!#fs%>0002002012D12E!vq$C!s+$>i2F3appp?1!tY$FfH!vm:W!#Q\3B!s3/<!s]:V!wL&mf6!v|+2!xT41!xTDG!wr0m!sA/A!s3/;!sN0kf5!xB1ZQ2f!}d9TfSO4O2f1!x?&2!tL2!uI0!tK=!z>-!tJ/f!#An&!s}0H!w#2!vz=!tL-!vg-3fUO3!#64%!t#0I!sX/!#:5/!#:P-f=!tN0f7!t#-VO!#_$$!s}0J!sV/Y!s@/!#9{-f>!tL0f8!wI/!#<|$0Q1Hf^Q1Df\Q1HfTQ1Df[fS!|n'fWO3S2n!#92%XQ1Hf_!#92/1!sP&!#9/%!{1%!t$,]!sv$Q1HfSQ1DfZfR!t$+V!vO$2n!uS$0!t$&Df]Q1HfU!t_$!#:7$!~E%o!sJ$3!#7M%Hf`!tT/!ui/M!ui/\!yQ2!yD0!sM,[f;!v8,S2p!uJ,0!~l$!wD3L!sc0!s@/!#5Y-f@!sM/Zf:!t2/q!wG'!|y?M!s3-!uM2!~%$r!uU?!s`8[!s`&s!uh/!vn&Df^Q!#Db&]fU!wB,t!#<'$u!}_30fY!#AP,!w]$aQ1Df_Q!#@B&^fV!si%vO2S2wO2S2x!sM&!x+9N!t{/]!s@/!#5d-fB!v+0f<!vx/y!zP-125i2G2ps!x8$G!w7DL!vU/2s!xH?!v}8Z!#O}$!xX-Q2o!#5:5Q2qfX!vZ'!{e$2t!{G'!tn?N!tF:]!#8a3!vM3!uM-r!vN/Q2x!tn8y!$'p&!xJ,bQ1Df`Q!#B\&_fW!xJ%zO2S2{O2!sJ&!xG9O!t}/!#G//I!s3/C!uL0f=!tw,!xD3H1r!xC$H!#F$&!z]3Q2pQ!zy%O3g00IfS2|Q1RQ2wQ2vf`fNfM!#>p'!#5$-NO2O2Q1E!#|:$KMS2}g00KkS2~Q1;f`g00LHQ1!#y#$S30O2Q1=O2Q1AQ2vQ2w!se%B!t6%!sC$!#q4/0O3Q2|Q1UQ2{Q2zQ1Yfa!sq&1fIfH!tb8!#Q2$3!te&Q2}Q!t[$Q31Q!tO1zQ2{!tO+{Q2z!tO?1Df`fXO2S33fXQ1=fDfC!#A{+J!t;31=!t;$S34!t>$S35Q1AfXQ33!t@'33fX!t?=RQ1DfbQ!#KE$DfafY!uL%6O2S37Q36Q1YfcQ1<O2S38f?f>!v&8?!wf,!v#-8!v#136Q37!te+7Q36!tf8g00LeS39!{H%!s%1!tA-R!tw%:!s;%faO2S3;O2!sJ0L!sJ%<!s=2!#[E$3=!s='f`O2S3>!sL2@!sL%?O!~O%!}$'fQ1DfdQ1Hf\Q1Dfcf[O2S3@O2S3AO2S3BO2S3C!sP$f0!#:O,!uG&!vA0fd!v@,S3DQ1AQ1Hf[!wZ$fZO2S3EO2S3F!t7$Q3FO2S3GO2S3H!vc&G!s;&I!vf4S3J!u,,!t^&!vm2f!x2&fbO2S3K!uu2!#N{%!s:0!#ZL$3LO2Q!w24A!sB%!s]%!uk?Q1Yfd!|l$!y5-!uH$!u=8N!u=C!vr3e!z42AQ!wZ%O!vR&BQ!wo%P!t;4Q3KO2S3Qf0O2Q!u\,!uJA!}$%ZQ!wq%R!t3&E!x,%S!t25!uD@3Q!vK6e!vK2S3TQ!uD$!u96O2S3U!u6%!u1E!wU/<!wUJV!u7>3U!v53[Q!|$%W!v5&@!|<%X!u-6!u#$!$>8$!t~3=!tBJ2~f0!u6&WO2Q!t5=!w'9!uy2!w$<!to,g00MCfdf\O2Q3DQ1EQ3TQ1E!s|,f!s|3!$0b%!#50%g00NeS3Yf2O1Q3Yf1O1O2Q3Yf0!s/$1M!$>e$3i2I2t4pB212Ii2J2t!$&{$Ji2K2t1!s2$KQ1~!v?$!uU$3Q10f[Q3;O3S3ZeQ3Z!sE&!~O%cO2S3[!sO+]Q3[O3S3\eQ3\g00OBg00OgS3]Q10fdO2S3^O1g00PGS3_Q1=g00PcS3`Q3^!tw%0Q1`g00QCS3aO1Q11Q3a!sX$QoS3bQ1!#XK&RMS3cQ1!$>j$RkS3dg00SOS3e!s;'T:S3fg00TYS3gQ3gg00U9S3hg00UYS3iQ!sQ&Q3fQ!sG$Q!sB$V=S3j!#>\$VhS3!#L+$!|:$lg00WKS3mg00X2S3n!sA$OO2S3oO4g00XUS3pO7S3qQ1FQ3gO1Q3qO8g00Y5!t<,hO2S3rg00YWf0f2!vm$Eg00ZIS3s!vh&!s6$i!#Vf$Q3sO!uT$[U!tZ%f1O3O4S3ti2L4__ff!w}$Li2M8__varmap!s8$Mi2N5__wit!s5$Ni2O4__x!#UZ$O!xQ$_Q1=!~B%!s0$1O2!#OO&112Of0Q3`Q!x&%fO2O1f1O2i2P7__arith!s}$Pi2Q4cstr!s4$QS3ui2R6heq_pl!s9$Ri2S5heq_n!s5$S!t:&\O2S3veQ3v!z-'K!y]+\Q3KO3S3weQ3w!z-0!yY$x!sO+^Q3xO3S3yeQ3yQ3u!t?%!t6'!t+&AQ!#Rc&ef]!#9R$zQ1DffQ3z!#?T'~Q1Ef0O2S3{!wH%!s^&_!sP$f^!s^%|Q1DfgQ3|O2O2!#m0$E!sU0aQ1Dfhf`!sU%}Q1DfiQ3}O2S3~!sX'!#A&3!#A`$4!#=j3k!~M,f!|'$BQ1Dfj!#HX%Dfifa!s`%1O2Q41O2S4!#B}7!t@%2a!#4[5l!#8`1f2!t6+kQ1Hfc!t@$fb!t6%3O2Q43O2S44!t6=3!#5k6m!#4m1S45f3!t9+lQ1Hfd!tC$fc!t9%6O2Q4!#C]8!#5N'foQ1DfmQ1Hfe!sm$!y5$47O2S48O2S49O2S4:!sP&!#>%?n!ti/;f4!ti%49Q!so%<!#<l5!zN$kO2S4!#75&!ui1n!#<[24>!s~$!ss6!sf+1AfdQ47!tL&7fd!uw6S4?O!#EE&jO2S4@!tM;!w82A!tM=!#N9'<!$%,$!$20$i2T2LT!s2$Tf1!{N0`!{o$f_!ws%!x3$hQ4B!s5%CQ3s!{O8X!sF%D!wD3j!tu/EQ!#5]$BQ3~!|I%4F!xt>!t,-S!t,%G!v+6k!wS4H!t5%!|@?!t&/H!t&%I!|R9!w02J!t&&!|4839Q!#=o&fm!s\/K!#3S&0Q!zs?f0!x27S4LQ4!sm$M!tq,4>!tW&!z18!y^$!yT14A!sW<S4!#k]$3i2U1bpB012U!uB/!~D&!w+2O!uJIQ4;!tB7!uH&PQ4L!t~0!tY'!tT045!t:A4P!t:'>!v/D4L!t/01!$_A%\4S4Q!{n+!#r/%4R!{U$g00\OS4Sf2!#<5+S4TQ4S!sN%!s],!sG$S4U!s]$S4V!sR%Q4VQ4Sf3f2!sd'g00\k!sc%!#o/%!t}%!#r,$!#ee&Ci2V1n!s1$VS4W!tz%Q4T!#o>,VS4Xf0Q48Q49f4O3S4YQ4S!s6%O2Q1A!#6=$mfe!{K%ZQ1EQ!#;N,!#Q`$nff!#;<&S4[!w2'!sF$hQ1DfpfhO2S4\!sI']!|T6UO!#U4/35!#:v,qfiO2fi!#5H5O3S4^!#8D+uQ1DfsQ1HfkQ1Dfr!#5\$_O2S4`O2S4aO2S4b!sP&!#8D7!}2$t!#Gs-BQ4aQ!se%c!#8::qO2S4d!u6,!{\'t!#Q92!si6!s\'f!t:%_fj!u^6S4eO!#8$&pO2S4f!t;8<!t;E!#7v';i2W2LN!s2$W!#7j,fgQ1Dfofg!x`%g!zJ&h!w+&!#>j-35!#77'4\!xR%i!wi8jQ4WQ4Xf0fjQ4_f2O3S4kQ4S!s5$O2S4l!w@&u!#3$-m!t8$E!yC6!zL&n!tY+f0!tX$S4o!yI&vQ1HfnQ1Dfufm!sT%pO2Q4!v[$q!ts8r!y^+Q1H!#M@%Q3Y!w#,x!#4r3s!#Mb%!sJ0!wK0!#Mz0S4t!zk,zQ1DfxQ1HfpQ1DfwfoO2S4uO2S4vO2S4wO2S4x!sP&!#8<6!w?%wQ!sU%y!z[;!sD$z!yF5y!z[4!si5O2S4{!t5$u!tm%|!zE+!tw$}!s}8<!s}CS4~!#9$&X2PF!zB$X!#?@$f0!x^6d!x0$5!#X`-s!x_%51!x_&uQ1HfmQ1Dftfl!sU%2O2Q5!s0$3!x_754!x_2Q3s!x`2w!vA2O1S55!x`2w!x`4S56!xc057Q4s!{2<!#Gg$58!uR&!{$+yQ1Hfq!y:$fp!sJ%9O2Q59O2S5:!uG8;!uG:!#UJ'!u+,{!#@$25<O1S5=!u/1!#ww,}Q1Df{Q1HfsQ1DfzfrO2S5?O2S5@O2S5AO2S5B!sP&!zl2BQ5AQ!sM%C!yT&yO2S5DO!#5R+5C!y<55EO2S5F!sg$?!t?%G!z>+xO2S5H!z>5|!z>3!t$8I!#5`,!z8%:!z88!#M]$5!#j2&51!|483S5K!yc;3sO1O2S5L!wF0z!yL6M!wC1NQ5<!yL0!#Om'!y:+|Q1Hft!w`$fs!tx%OO2Q5OO2S5P!tv8Q!tv,!ta$!y2&!tF-R!sH+p+01AQ1Df~Q1HfvQ1Df}!~V$5SO2S5TO2S5UO2S5V!sS,!xi5UQ!sP%W!x#&|O2S5XO2S5YQ5WO2S5Z!sN$S!t%%[!xP+{O2S5\!y:/W!x86]!x84<!x8+!#Jn'51!xu7O3S5^!v-2!wv&!v//_!#Vf/zO2S5`O!#Vf&tQ5`O3S5aeS5bQ5a!sR&5X!sH+vQ5XO3S5ceS5dQ5cg00]KS5ef~fvO2S5fQ1:Q4QQ4S!s8%!t_'D!sG'gfvO3O2Q4QQ3_fvf~!sJ+5gf~!#ux$S5hQ1Dp+01@fwO2S5i!sF$ep+01!}L$yf0O2S5jO2S5k!t@+!sE%5j!tD-!s9,S5lQ5j!tI,Q5j!sC$!tM,l!s6%!tP&m!sd&CQ1Hfz!$pl%5nQ10p-0Q1`Q!#`F1]mS5o!#^9%!#`?$Q3d!#_b6Q!#_y8Q!#_t&^KS5p!t_$!s+$!#`$%!x/&2S5qQ5qO3S5r!s-$g00^nS5sQ5qO4Q3pO7!#_z&g00_US5t!t;7f2O6S5uO8Q3rQ3!#^v$L!#_3$!#_&&Y4__p!#_&$YS5v!uk$!~r-!t_&!tg/w!s3,!z/,f1!#_P,YS5x!#4G+!|s$Gf!sb$y!s5'!}&5f1Q1Hf|f3O2S5!zn${!z{%!wd$O2S5!}:$}Q5!|q$~Q1Bf3!|}$60!}4'!xX&S61O2S62!sQ$O2O3f7!$k<%Pi2Z2z6!s2$Zi2[2H!s2%[i2\2z5!s2$\i2]2H!s2%]!#_h/!uG/@Q1Df}!#Hd%Df|ftO2S63O2S64O2S65O2S66!sS,!#3i365Q!sP%7Q5\O2S68Q67O2S69!sD$3!sw%:O2Q5`O2S6;!sE$O2O3!$y]$X!s+$<!#3;22}g00`9S6<!#?R$6=!#3K96>!#3K26<!#3K16?Q!~}%!~a$Q5fQ5hQ!}[&kQ5mQ!|6;Q!|1f!{~&5rQ3lO3Q!{a7Q!{A?!{9&6@!{905w!#M8%!zw:6A!zw+!zk16!#;9%!yd0!y^%!yX%!yR%!yL<!xz16;!st+!x<0n0112U01020101f?!#T&$212U!sL-!%3N%Q!#=w'6=!#=w96B!~'0!#=w,!xZ%S6CQ!#=X16D!#=X+!#<f-6C!#<f66!#=}&!#<<95Y!#C/$6FQ5[O2!{P$Q!#;D9!#:t-!t<$!#:t46G!zO~!zOK!s+%q!zU&q!zZ_H!#6m;!zb/!zl>I!zl:!wG,}!wG&JQ60O2Q61O!#5m6!{/\!s%+68!t7&KQ!#4c,L!#4c9!#4'-!xZ%!#4'4M!xZG!s%:_Q3ag00`YS6Ng00aES6O!#<e$anS6P!s1%bWQ10Q2j!#:x&6Qg00c8S6R!sF%caS6SQ!s%'g00d@S6TO1O1S6UO1S6VO1S6WO2S6XO3Q!t0$Q!t'$Q6QQ!sl$Q6VO2S6YO3!s6'TO2S6ZO3O3S6[g00d_S6\O2!u%%Q6N!sm'X!s/'YQ!sU%Q!sM%!{>%!sf%]!#?~,eKS6^!sW$!s+$!#yR$4O2S6_f2!s5&6O2S6`O4S6af1!sO05O2S6bf3!s5&7O2S6cO4S6dO4S6e!|E`!#yO%S!w,+fQ5s!s<-N!s?%1S6gO2S6h!|W&S6i!#ym+!tE]!w6$j!t@1!%>c'6kO2S6l!t@+m!t@`6jg00eiS6n!t:'PO2S6o!~x3!#4&\6fQ6oO3S6pQ!t3,N!vw+!#42&S6r!t;,!s|E3oQ6qO3S6sQ5s!s:,!#5E/!s+3g00fPS6t!td$qQ6pO3Q6hO3Q3lO3S6uQ!sA&oQ6j!z|%l!sC&O3!tt&O8!s$%!#5{?Oi2^4__x2!s4$^i2_4__x!#i?$_i2`4__x4!s4$`i2a4__x5!s4$ai2b4__x6!s4$bi2c4__x7!s4$cQ!#3;83Q10f2f4!#p?&f6f7O3S6vQ4Sf7f5O2Q4SQ1Hf5!|X%w!#vV$!#4v%f4!|T%x!s2$!#5r/1HQ1Bf5Q1H!sy$2S6yO2f8O!#f+'f7!%+n$f:O!#?M+!#88'!s+512O!s+$^!s+$_!s+$`!s+$a!s+$b!s+$cf0Q61f{Q5|f3f|f1!#HW$5f6f@fFO;!#8Ia6L!#@R^!sL2=!sL89!#:{&0!#@x+!#^V86z!#@x26<O1Q55O2Q!#]p16{!#]p+!#\l4!s]$!#@x'!#\J16|!t_'!#[{9=Q5DO2S6}Q5EO2S6~Q5GO2Q5HO2Q!#Z]9!#Y{4!tQ&!#Y{&70!#C&271!#C&870!#C&672!#C&@!u-&XO2S73!#X'$74!#C5P!tG$!#C5475!#C5~!#C5N3l!#C0%!#C5^76!#C53=!#C'5!#C5<77!#C5B!wR&|O2S78!#RH$79!#C@~!tB,\O2S7:!#Q:$7;!#CK,7<!#CKE!xp%!#CK37=!#CK\!#@m+Q!#?ha6oQ5sQ6f!#;e&7>!#<zB!#>HcQ6nQ!#@Y'!#>8foQ6hO3S7?!t$$!#>$'7@!#>$H!#=rNQ3lQ6fO3S7A!#=]&qQ7?O3O3S7B!s9'h!#=pb!#=h$!#=`$!#=X$!#=P$!#=H$!#=@D3f2O3Q!#=4&6O2S7CQ4SQ6y!#=-,!#<}:=!sW%D!#=/'7f8O2S7EO!$8@$f8f9O2S7F!#='zf3f|Q5!#='s7<!#VW_!#V/4!#:'&!#V/%7G!#:'3H!#:'9G!#:'7I!#:'@73!#PU$7J!#9x+S7K!#9{GG!#9{8L!#41~!#41Kl!#411M!#3g`h!su$j!su+N!suc6nQ!#Kp'S7O!#4afl!#Ks$7P!#4a/!#4^o7A!#K7$7Q!#K7,h!#4E$jO3S7R!#4p,!%6I&!#4S~!#4S26f!$g|'f5f6O3S7SQ4Sf6!#Jm,9f6O2!#4bA7D!#JJ,8O2O2f9!s5%5Q1Hf:f7O2S7!$sI&!#4Ugf|!#4W%!#4Uu!uN,:!~N&U!#?X-V!#?XFG!#?X8W!#EJ~!#EJQ3!#;a&!#EJ\X!#EJ6=!#:0%!#E@<Y!#E@B7!#`>%7Z!#E5,1!#iX,S7[!xSb7V!sw+S7\!x8&S7]!#:0N!#P5H!sL2;fA!sL,212W!s+$!%^p$;!s+$W!u#$EQ4gQ6<O3S7!#9>&!$8816<O2Q!$8-87_!~G&!$A9'4R!ss$Q3_f1!$@E+S7`Q3_!%3l$!sO'U!tD&a!sI%Q7aQ3_f2f3!$@z,g3!$@zC@!s+$0S7b!tY&7!~#%@!s+$0S7cQ4kQ3_!$<O%S7dQ!$9V'4rQ!$7>'!$6o34{!yu%4}O2Q!$4e&!#<i,9f0Q54Q!$2B-5;Q!$0H'!#R|35F!sv%!#RfA!$+l-5QQ!$'['!#>j65Z!sy&!#QY@5_!#><G5vQ!#zQ,!|A75~!t>%61O2S7e!#NHt69!uG&`O2S7f!#5X<!#w<HQ6@Q!#t{;7e!~I0!u6b7f!#EJb!#s{1!#s\?6F!xgH!#s1HQ6HQ!#pSA6J!xg,!xdvK!xd/g!xd>M!#:vK!s%;!#mx1!#nN$!#oD$WO1S7hO1S7iO2S7j!#o387hO2O3Q6[O3S7kO3S7lQ6\O2S7m!#n~?!t>/UO2S7n!#o:%!#o<%S7o!sf&!s/+6NQ7k!#oY1S7p!s[%S7q!#Hf+!#o[$!#o7+6bf3!s1'cf8!#o8%8O2S7rO4O4O4S7s!#={Ag00gSS7t!sB:h7S7u!#>D7!$0U9:O6S7v!#WKF!#nc'6g!#N-$w!#F,&7Q!tB:!s|@7wQ3m!s|-k!s|%x!#I`'y!tdG!sV+!tV$!#Y2B!#qn`7w!#LI1z!#LI`oQ3mQ!ve+!u3Dr!#Kfi6u!#D#$6j!#Xl:!#KAfi2d4__x!#@i$d!s+$Y!~b@:Q4Qf8!#4?$f3f6!$<R,!#nY$7{!sC+7!$;&$!s6+5!#L8'8f7O3S7|!s]%9!#L8$6yf5!#L2+wQ!&'u$H!s%1Bf6Q7E!#L+&!#FF&!#YYJ!#L0O!s+$d!s+$Yf0!$>6%Df{O2S7}!s2&Q61!#p+14!#LR'>!#8/a7g!#;]^!#p-I6zQ!#o61!#nb<6~!#BdG!#mt1!#mU?74!#<{G!#lwHQ76Q!#jAA79!#<{~7;!#<{-~!#<{<!#iMH!}??!#:`,!#:+CQ!#:#8!#8^:!#9_ChQ5sQ!#9OE!#8jCh!#8jS!#k@D!#8=bh!#8=O!#j]k7B!#8=~!#8=&!s+$!#85S4!#85+!#8+'4!#8+14f3O3Q!#7x$7!#7x&7E!#7xE=f7O2S80!#8&$1H!#jX%81!t+%!#8+~!#8+,!#7x-!#jy1!#7xm~!#LWb!#jK1!#j+?7J!#6Z+S8!#6]?L!#4=m!$8T-6_f2!#Gr+6!#^a&O4S83O4!#HA6!sH&f8Q!#H<&!#53~!#535!$7Q-N!#Gl&84!#D|&85!#GoY84Q3m!#5C+!tTG!#H4+86O7S87!#xXa!#lc%!#mZ'88!su`84!su$!#lc'89!tlajQ3mQ!w0-:!#mZf!#y\$S8;!#mZv7Q!#7[%oO3S8<!#mA+8;!#mA7!#7i~!#7i:7S!#7`15!#7`15f3!#Hf,5!#b^$8!#7i&81!#7iA8!%<}%8!#g}$!$9L$!#7p%9f:O2S8!&:F'!#7b~1D!#{Z%!#H`$!#7bs!#6R%U!#Ch,8?!#Ch=!#m]GQ7XQ!#k1A7Z!#F0,1!#j~-8@!uIb8?!sw+S8A!#j~&8B!#:3N!#j~z!sX20f>!sX&W!s^-T!s^%Q2}Q4!$|D$g00h[S8CQ45O1O6!s@$O!$|^$8CQ4O!s;+K!s;,KO1O!$C,$<!uJ%!u&%!s+$T!vW$EQ4C!#ka$!ve%!%60-4E!#lS%!%5k=!%5Y-4H!sV&2!sV>!%5,,4J!sV&!%4k=6!#>Q$!sb%!%0y6!%420!sv%!%42M!sW;S8D!~7'!%2W,!t\C1HQ1=!%3Q$8E!%3Q2!sxX8E!|2%!%37;7bQ7cQ4YQ3_!%?'&Q!%0e'!%0K$4]Q!%/;'!%-l:=Q!%--$!t:$eO2Q!%,$$!#Ep+!z}$!%+I%4hQ!%'I&Q4kQ4lQ!%&z1!%&h06<O2S8FQ!%&F88G!#p|=!tl,!%b_$O2S8HQ4|O!#q7%!to0!$~p2!$~^1!tU%I!$Fd98JQ!$}-4!$|t'8FQ!$|R88K!#r:=1HQ6!$[k%8L!$F,,!#4I+M!u/-!$yg+!$b\'8I!$b\98NQ!$x^=8FQ!$x<88O!#s@:7K!td-P!td-!$v;58I!$in98Q!#s[OQ!#|5O!#{m'!#4~$!#4^56<!xR&R!tn;S!#s$O!tn`!$h=X8R!x_;T!#rh/8OQ6EQ!wo48Q!#r;O!wGa8S!#q0k!#p3MSQ6TO1O2Q6ZO3S8U!#p8+8V!sk&8VQ!#ou&!#Ny8!s+-7rf8!#Nz+f4!s2-2Q6`!#O0$d!#Ni~!#Ni7qQ5sQ7P!#\vC!#mE@P!#oG,QO2S8W!#NaH!tL$!sS+S8X!#]VG!$<eC!$<8D!$;ca6qQ3m!vU,!#Ly]7R!#]@~!#]@V1Q1Hf6f3O2S8Y!%&b,8Yf7!#L_'1!#Lo17f!|+$vQ7CQ3_f5Q7T!#L`<8=Q!$HbN!#n/dEQ5zO2S8Z!s3$!$;Z62!#LRW7\eS8[!#73T!$^vX8R!#?8:\!#n>/8KQ6|Q!#>038N!#ml/8OQ72!#8#7!#m?N!#8#c7=Q!v`WQ8T!#`V/8OQ7I!uD9L!t/2!tD$!$:^~!$:^L7^Q7_!#H#&kQ!$8%-!#F'?8H!#Gf%!#Ep=!#E=1!#Dm?8!$g+$!#Db2]!yX5!#D:-!#Cj<8!sl/^!wZ5!#CBO!#TQO!#T1'!xZ,!#BgO!t;_!zxM!#B?5!vD6!#B?O!vDd!#B?J!#9??!$4O?7iO1S8_!#B2$!$4I68_O2S8`O3Q7lO3S8a!${w'!#C9B7nQ!#C#$!#C%'b!#C%&b!sd38`!tL37jO3Q7kO3S8c!tA48c!s7/!s~88a!$}n3!s$/S8d!#DLC!$57$9O2f9!#DS8S8e!#DV,!$5{59!#l[y!$5d9;O6!#CbG;!#E0`8;Q3m!#DP+Q!#DP$S8f!#CgC!u[g<O6S8g!#m}G!#}`G86!#F^F!#mia!$6z%!%$@g!#mf$!#}`K!#GZE!y#+!#GZ]8<!#GZ2S8h!#G_ti2e4__x!#cK$!#6/$Yi2f4__p!%$X$f!#5eE:Q4Qf9!#H%'6x!#Gx,6x!#lX$!#Gx%8!#Gx&!sZ$;Q6v!sP'!$[u$!sO&6!sO,!s6&!%${+9f6!#n:$9f:O2Q3_f6Q8>!#HX+yQ!'Eq$!#^42!%$V,=!$7~,!#HgG!#HmZe!s+$Y!s+$fS8if0Q7}Q!#Hr%!#nK;2!#nM,AS8j!#;<PS8k!#;?-!#H|o!#HT8!#Az5!#HT5!#><5!#HTO!#><b7=Q!v8W!#HT9!uD7L!#?Eh!#<998ef2Q!$%EB!#;hL!#9Ur8gQ85O7Q8!#8Lg!#~bD!#~5,!#5ov!s+$!#5g%!s+$fQ8iQ!}BS!z,/Q8SQ!#v2~!#v2~Q6!'ZZ$i:S8l!#v206<O2Q8l!#v20!s;+!#v2?!tV48f7f5O4!tN-Ui2g2N0!s2$gi2h3PL!s3%!&9{$X!#8C%1HfeQ3GO2!s0%!#8J13J!&FJ%NO!&0@1!$hq%3RO2Q!&H95O2Q3>O2Q3V!#8v$eQ34g00iZQ30!ud$3?f0O6Q3=f!s4$<f2O6Q3:f3O6!%hw-!&XZ-R!&[39a!&[33L!&]?:!s]/`!&]2$@!#H[,!'^8$j<fRfLfFf@faf`O6O!%[G$<!s+$!$o}$:!s+$!wS%5fYf2f0O7!s4+3f8O7fXf0O6i2i2H!y9%ii2j2H!%_-$jfWf0!s~&ji2k2H!$fm$kf0O!&E&$!s0-!s@$8!s6%0128n2012!&nc$000101Q17!x<$7f0Q2d!#>,'RQ1HfYQ4G!#=?-0126Q2bO1f0Q1~Q17Q2dO2!t9&!'JP%!z4-1f!vT$!'$50QQ1HfIQ1DfP!&2D%8mO2Q8mQ1YfR!'$5&1F!'G[$8n!t`&!'LF6NfM!&a,,!'LC,2[!'LC,2\!'LC2!tq%!&qd&1!''1$>!{q$2!sP&!wv%6!sV-!}{%2!uI2UQ1DfJfBO2fBQ1=O4Q!u$@HfG!u$:T!u$/U!u$8;!u$@;!u$4!~S%3!u$42:Q29Q1YfF!';B&!u&@BfA!u&:I!u&/K!u&8:!u&@:!u&4!{|%4!yO5fQ1ef@!tzC<f;!tz:<!tz/=!tz89!tz@9!tz/!#6A11!{i&U!sD84!sD,212Vi2l2!&Hz%li2m2HF!s\$m!tX-H!s+$Gi2n4body!s4$ni2o6prefix!s6$o!s+$=i2p1w!s1$pi2q2fl!s2$qi2r3cnt!s3$ro").
Qed.

Lemma lnot_zp_c : forall fl, Z.land (Z.land fl (Z.lnot ZERO_PAD)) ZERO_PAD = 0.
Proof. intros fl. rewrite <- Z.land_assoc. change (Z.land (Z.lnot ZERO_PAD) ZERO_PAD) with 0. apply Z.land_0_r. Qed.

Lemma int_pieces_len_c : forall cnt fl w p xp argi prefix body ps r,
  int_pieces cnt fl w p xp argi prefix body = Some (ps, r) ->
  Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0 ->
  r = cnt + zlength (concat ps).
Proof.
  intros cnt fl w p xp argi prefix body ps r E HF. unfold int_pieces in E. cbv zeta in E.
  destruct (xp && (p <? 0)); [discriminate|].
  assert (HF' : Z.land (if xp then Z.land fl (Z.lnot ZERO_PAD) else fl) LEFT_ADJ = 0
                \/ Z.land (if xp then Z.land fl (Z.lnot ZERO_PAD) else fl) ZERO_PAD = 0)
    by (destruct xp; [right; apply lnot_zp_c | exact HF]).
  destruct ((argi =? 0) && (p =? 0)); eapply tail_pieces_len_c; eassumption.
Qed.

Section Count.
  Variable FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z).
  (** the fmt_fp pieces function counts its own output *)
  Hypothesis FPP_len : forall y w p fl t out r, FPP y w p fl t = Some (out, r) -> r = zlength out.

  Lemma conv_pieces_len_c : forall cnt d a ps r, conv_pieces_f FPP cnt d a = Some (ps, r) -> r = cnt + zlength (concat ps).
  Proof.
    intros cnt d a ps r E. unfold conv_pieces_f in E. cbv zeta in E.
    set (fl := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD)) in *.
    assert (HF : Z.land fl LEFT_ADJ = 0 \/ Z.land fl ZERO_PAD = 0).
    { unfold fl. destruct (Z.land (d_fl d) LEFT_ADJ =? 0) eqn:L; [left; apply Z.eqb_eq; exact L | right; apply lnot_zp_c]. }
    assert (HZ : forall x, Z.land (Z.land x (Z.lnot ZERO_PAD)) LEFT_ADJ = 0 \/ Z.land (Z.land x (Z.lnot ZERO_PAD)) ZERO_PAD = 0)
      by (intros x; right; apply lnot_zp_c).
    destruct a as [s| |i|u|u|dd].
    - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
      destruct ((d_p d <? 0) && (INT_MAX <=? zlength s)); [discriminate|].
      eapply tail_pieces_len_c; [exact E | apply HZ].
    - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
      destruct ((d_p d <? 0) && (INT_MAX <=? zlength NULLSTR)); [discriminate|].
      eapply tail_pieces_len_c; [exact E | apply HZ].
    - destruct (negb (d_ty d =? T_INT)); [discriminate|].
      destruct (d_t d =? 99); [eapply tail_pieces_len_c; [exact E | apply HZ]|].
      destruct (INTMAX_MAX <? i mod 2 ^ 64);
        [| destruct (negb (Z.land fl MARK_POS =? 0)); [| destruct (negb (Z.land fl PAD_POS =? 0))]];
        cbv beta iota in E; eapply int_pieces_len_c; eassumption.
    - destruct (negb (d_ty d =? T_UINT)); [discriminate|].
      destruct (d_t d =? 117); eapply int_pieces_len_c; eassumption.
    - destruct (negb (d_ty d =? T_SIZET)); [discriminate|].
      destruct (d_t d =? 117); [eapply int_pieces_len_c; eassumption | discriminate].
    - destruct (negb (d_ty d =? T_DBL)); [discriminate|].
      destruct (d_xp d && (d_p d <? 0)); [discriminate|].
      destruct ((1 <? d_w d) || (2 ^ 20 <=? d_p d)); [discriminate|].
      lazymatch type of E with context [FPP ?y ?w ?p ?f ?t] => destruct (FPP y w p f t) as [[out r0]|] eqn:EF end;
        [|discriminate].
      destruct ((r0 <? 0) || (INT_MAX - cnt <? r0)); [discriminate|].
      inversion E; subst ps r. apply FPP_len in EF. subst r0.
      rewrite zlength_concat_cons_c, zlength_concat_nil_c. lia.
  Qed.

  Lemma printf_pieces_loop_len_c : forall fuel s args cnt ps r,
    printf_pieces_loop_f FPP fuel s args cnt = Some (ps, r) -> r = cnt + zlength (concat ps).
  Proof.
    induction fuel as [|fuel IH]; intros s args cnt ps r E; [discriminate|].
    destruct s as [|c s']; cbn [printf_pieces_loop_f] in E; [discriminate|].
    destruct (c =? 0); cbn beta iota in E; [inversion E; subst; rewrite zlength_concat_nil_c; lia|].
    (* the literal run as a variable: inversion would unfold it on one side only *)
    remember (lit_run (c :: s')) as lit eqn:Elit.
    lazymatch type of E with context [skipn ?k (c :: s')] => destruct (skipn k (c :: s')) as [|c1 s2] eqn:S1 end;
      cbn beta iota in E; [discriminate|].
    lazymatch type of E with context [if ?b then None else _] => destruct b end; cbn beta iota in E; [discriminate|].
    destruct (0 <? zlength lit); cbn beta iota in E.
    - destruct (INT_MAX - cnt <? zlength lit); cbn beta iota in E; [discriminate|].
      destruct (printf_pieces_loop_f FPP fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R;
        cbn beta iota in E; [|discriminate].
      inversion E; subst ps r. apply IH in R. rewrite zlength_concat_cons_c. lia.
    - destruct (parse_dir s2) as [[d s3]|]; cbn beta iota in E; [|discriminate].
      destruct args as [|a args']; cbn beta iota in E; [discriminate|].
      destruct (conv_pieces_f FPP cnt d a) as [[ps1 cnt']|] eqn:C; cbn beta iota in E; [|discriminate].
      destruct (printf_pieces_loop_f FPP fuel s3 args' cnt') as [[ps' r']|] eqn:R; cbn beta iota in E; [|discriminate].
      inversion E; subst ps r. apply IH in R. apply conv_pieces_len_c in C.
      rewrite zlength_concat_cons_c, zlength_concat_app_c. change (zlength (@nil Z)) with 0. lia.
  Qed.

  Theorem printf_pieces_count : forall fmt args ps r,
    printf_pieces_f FPP fmt args = Some (ps, r) -> r = zlength (concat ps).
  Proof. intros fmt args ps r E. apply printf_pieces_loop_len_c in E. lia. Qed.
End Count.
