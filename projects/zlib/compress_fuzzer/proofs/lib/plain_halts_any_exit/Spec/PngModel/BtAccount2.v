(** * BtAccount2 — [gen_bitlen] computes [opt_len]/[static_len] as the
      frequency-weighted length sums of its OUTPUT tree.

    OWNER: an earlier development run.  Composition of BtAccount's two walks at [gen_bitlen]'s
    call shape, re-deriving the adjust-side conditions exactly as
    BtItem6.gen_bitlen_out does (kept additive: that theorem is landed and
    consumed, so it is not edited).

    The recombination is pointwise: the pass-1 term counts
    [freq * (len_p1 + xbits)] and the pass-2 correction adds
    [freq * (len_final - len_p1)]; their sum is the final term. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  BtWin BtCensus1 BtCensus2 BtCensus3 BtCensus4 BtCensus5
  BtPass1 BtLevels BtAdjust BtPass2 BtItem6 BtItem6b BtAccount BuildTree
  GenBitlen HuffGenCodes KraftAdjust.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_BtAccount2 () := KReplay.lz_vm "#$UTI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Trees3TSt!t%z4Tree00C!t&q4Base4zarr!u'r9BtCensus48BtParked00!wX,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!x7?2!sD=8positive03!sKG1!t6@1!u382eq!wZt!x^%=sd_max_length!t1x7ts_heap!t'x:!t'&max!t-x8ts_trees!u4|maxcode!xf9or!zr@t!td|blcount!tJ<3sub!{TG2!sh=mul!sC=pow!uRx9ts_optlen!t,x3u64!wZ|sta!u/v7BtPass1;pk_hmaxf_!ymz9HEAP_SIZEC!#8Sz7bp_rootC!|[78eq_ind_r!|y29Datatypes4prod!#6gy8gb_pass1!tj23Nat3add!{q<6to_natK!u';3nat!#:=-!sE71!#92{extra_base!vTy!t1'!t+|stree!#46<add!#9Ny_se!#45{8arr_zero!t+yMAX_BITS!|W=bool!#:X=3eqb!tix;set!#5~y!#7-%set!#97~!u7$!#<k&!{Zyet_!{Z$!#5<~2!#5<6mul!#9Oxgb_adjus!vPtBtWin4wsum!#:QtAc!xS$6olterm!|Y<6option!#:4s!tP-s!tP$C4!}c1:!s,%_dec;Z_le_gt_dec!tw26Specif7sum!~RB2g!wes!#@H'!#5D&_in!tM<>pow_pos_nonneg!#H=74True!u9>:pow!sf&!#<^;4list01I!vl'9micromega:ZM!s1';!t#%!uy$!#Qf3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE1K!urA!sF=!~@'2!utF5!t~I5!t~E3!x9<8B!t<&C!{&@CZ!sT$Checker_soundK!|d72eq!v<?bool01!t:A=!t:0C!{X<4find!vAI6!w4F!sJG3!#5'y<!#5''out!#8J{9acc_entryI!t1{8!uE$Acc!#:a}8acc_walk!#6%?3!sD@1!#N@<of!#N@$!|bC4!si34Znat5Z2Nat2id!sD9Nat2Z7inj_addK!#QQ@1I!z'y!wj%Inv!#R[y6t_freq!t&r8BtLevels;pass1_kraf!|9s;KraftAdjust5zk!#D8t!u;+3VIc!#6>73and!z\>8eqb_ref!#H&r:!|l+2:sl!#Mky!t3-9ol!#Mox!u?/o!u?+!#:/A2!#\173no!#dA<7eqb_neq!#DIA!#=}6!#DI:3!#:jC5Psatz!#:H7!sO84!#4t=3Pol!#n]A!t_L!u\O!sRO1!tOK5!sOK7!#>nH!#ErF7!#8qD5!#K?75Fals!#vut!#8,&6p1_rng!#8%w5t_!#hb|6p1_blc!t+y24his!#QJz7p1_zero!#G88or!#eis!#;S+lv_blc_high!tL<2!#Bit!#kI,h!#w4uBtWin3indC!#6];andb!#bQ<leb!tbx;wsum!#Ul%!t/x7ind_0_1!zhz!u6%ind_ub!#;;76!#pF$!#N45;ZifyClasses7rew_iff!#x>=ax!sjB5mkrel!#qs8iff!#@t$!siDapp!#W-;3nat!#Wl78ZifyInst@!#Ic$_!#q+$_eq!#BW<max_spec!#6Vzdad!xbz5p1_ov!viB;!x@&_rev!wZ87iff_sym!#LFB!y+6!sI-8inj_succ!t]B6!xH$!$#6+5!so$8PeanoNa!#vF+!#6Us!#Is$<!#h0$_facts!tyB9and_morph!uJCeq!v<$!#:~ylcnt!~1<sym!tFuItem69blc_total!uOz5bsumr!t'z=!t'$_is_wsum!#Uk<modulo!#J+<mod_mod!#<Wt!#L;%:acc2!#ZZ~!#ZZ&2!#ZZ~!#\q$2_walk!#3NBmul!$:|9x!$@\s!x|'!ux%!#Xhv!w+-corrterm!~f{q2_h!t&z6q2_b!~G}q2_lo!$1D;transC5!#Qf'!#Q^%6IntDef!$/a'!sH>3sub!sE?add!#;A8f_equal!#a#=!#`a&!v9z8wsum_app!#40;4succ!sD39!sD%!uT$!sG8!u8-!#=0,!uy69False_ind!#Ftw>!uV$one_point!#<7A:impl!#<aG3inj!#D->7Inj_Z_Z!uKx!w{%ext!#@4t!#Oc$9!t/$!$1pu!#4\+5xbits!u7{!{=&!$:n=9add_assoc!#:1|u64_add_!$--x:gen_bitlen".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma ol_statlen : forall v s, ts_optlen (set_statlen v s) = ts_optlen s.
Proof. reflexivity. Qed.
Lemma ol_optlen : forall v s, ts_optlen (set_optlen v s) = v.
Proof. reflexivity. Qed.
Lemma sl_statlen : forall v s, ts_statlen (set_statlen v s) = v.
Proof. reflexivity. Qed.

Theorem gen_bitlen_account :
  forall k s1 elems maxc1 M t1 tf hp3 hmaxf ndf hlen1,
  BtParked elems maxc1 t1 tf hp3 hmaxf ndf ->
  1 <= M <= 15 ->
  0 <= hmaxf ->
  sd_max_length k = M ->
  ts_heap s1 = hp3 ->
  ts_heapmax s1 = hmaxf ->
  ts_trees s1 k = tf ->
  ts_maxcode s1 k = maxc1 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount s1 b = 0) ->
  ndf - elems = hlen1 - 1 ->
  2 <= hlen1 ->
  4 * (hlen1 - 1) < 2 ^ M ->
  ts_optlen s1 = u64 (ts_optlen s1) ->
  ts_statlen s1 = u64 (ts_statlen s1) ->
  ts_optlen (gen_bitlen k s1)
  = u64 (ts_optlen s1
         + wsum (olterm maxc1 tf hp3 (sd_extra_base k) (sd_extra k)
                        (ts_trees (gen_bitlen k s1) k))
                (hmaxf + 1) (Z.to_nat (HEAP_SIZE - (hmaxf + 1))))
  /\ ts_statlen (gen_bitlen k s1)
     = match sd_stree k with
       | None => ts_statlen s1
       | Some st =>
           u64 (ts_statlen s1
                + wsum (slterm maxc1 tf hp3 (sd_extra_base k) (sd_extra k) st)
                       (hmaxf + 1) (Z.to_nat (HEAP_SIZE - (hmaxf + 1))))
       end.
Proof.
  ltac2:(KReplay.run1z (kr_t_BtAccount2 ()) [] "#2-up%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4g0000S10g000NS11Q10!s%%g001iS12Q12g003ES13!sB/4^f8f7f5f4f3f2f1O7g006BS14g006]S15g0079S16g007WS17O1f7O2S18Q15f7Q!s?$8<S19Q!s%&7O1O1S1:O1S1;O1S1<O2O2Q!sp$8aS1=f4O2g009?S1>!tT%9YS1?f=O1f9O3Q1>Q13g00;<S1@!s<$7!s<&0g00<YS1Af>!s<-2g00>9S1Bf?f@O2f:!sT-?WS1Cf@fAO2f>O3!s;%A7S1Dg00AQS1Ef0Q1=O2Q1EQ1<f0!tz%!sd&AmS1FfCf1O2Q1=O3pB1000i201bpB1120!sP+CMS1Gf:fAO2Q1Gf9Q16!v$%2S1HO3Q15!vH%CjS1I!vB+Jf:!tH$g00DOS1K!s\$IQ!sH-LO1S1MQ1Gf;!sy,!v]$DlS1NQ1JfA!u%0EIS1OfEO1g00FhS1PQ!s5%O1!v4-HAS1QfFO1Q1PQ!s0%O1O3g00IafFfEfCfBfAf@f?f=O8Q1Ef@g00KDS1R!tJ$LcfGfFfD!sN+>O8!t'%fBfAO1Q1Gf@!t~-3g00NDS1SQ10fF!z;$4!sV%Q1Og00NbS1TQ!s%,2Q13O2S1UQ10O2S1V!s-&W!sX$1g00OBS1Xg00P`S1Yg00Q7S1ZQ1R!un$QWS1[g00R6S1\!wJ%]fKQ1@fJO1Q1CfJfKO2S1^f0g00RUS1_fK!s`$T8S1`!s2&UVS1a!s2&W4S1bQ1A!sg%!xI,cg00WQS1dQ1B!s|'e!t7$!sS&!yO&g00XoS1fQ1YQ1Zg00ZMS1gO1Q1[Q!tq'hQ1=Q1F!s\$3S1iQ1O!t=%Q!s,%=O>!v;$V!u{%f1!s4$U!s402Q13!s4$g00[kS1j!vL%\KS1kf6!{O$S1lg00\hS1mf4g00^IS1nf2g00_iS1o!v1$aJS1pfSf1fRO3O2O2O2S1q!t0'!wI&bhS1r!uG$Yg00dF!uB$!uE&1S1sQ!wW&O2S1t!s3$g!s3%u!sP'sO1S1vO1S1wO2S1xQ1@fR!wh%RfSO2S1y!u@$d]S1z!vY%f6!vS1{f8f0f6O4f8Q1zQ!s6'f8O5Q1Rf2O9Q1mf6Q1nf0Q1oQ!sn+8!sn1|f:f2f8O4Q1pfUf1fTO3S1}!ur%i212r2i222t3i233ol2n2001121000120122123n010!s#$20001i242p1i252t2i264blc1!s\&4!s\$1125126i272p0i283ol!sG'7!sG'4128i291pi2:3s!sF+9!sF'712:i2;1ri2<2ov!sE&;!sE'912<S1~!~F&b!yh&g00f<S20g00gVS21fHfEfDQ!{k%Q!{f%Q1BQ1~fKO2O6Q1bfC!{\-22!x<$GQ1RQ22O2O1S23!y>$!#3j'Q1QQ1~!t9$i6S24!yN'!|^$!t['Q!s3$!tV$iXS25fIfFfEQ1_fL!tV%LO1f0!tN%D!tN/6!tN-6!tE%O2!|8+i2=1xi2>2stn10112=00021012>00S27O3O2i2?1zpB012?Q1SQ13fC!|H$!#4D+!{S$!#3v%Q1XQ1]fKf0Q1^fG!vH3!uK&cQ1dQ1ef0!~Y'!}j$3Q!~$bQ!}{$Q1lQ!}81Q1rQ1xf8Q1yf1!{b&O!{r%S28fO!s9/fOO5S29!{x<|fQ!{d'!{Y&S2:!{IE!{57!{$7!zt7!zi82;!zi2Q20Q!z_=2;!z_&22Q!z@7!su$!x_%!xZ-0fB!#9x1!xZ8D!xZ?bf0!zO/<!xi&Df0!xd~!xd-L!xd%!xV$!xF,!wz~!wz$S2=!w}9>!w}Q>!w}B>!w}72fD!u|$!w}^22Q1df0fDfC!wmA!u^;?!u^Q?!u^B?!u^+i2@1t!uc$@!zb&G!zbHf0!ubAE!ubE!zQlf8!zP~!zP:!wm9@!wmQ@!wmB@!#3L7Q1GfA!~c,!wuIH!wuC0!wq~!wq-P!wq~!wqPA!wqQA!wqBA!wq4fQ!#H#'I!sS%!#Ok%k8S2BQ1=f0O2S2Cg00k_S2DQ15!s;+Eg00l?S2F!s8+GO2S2HQ!sM+1O2S2IQ!sH%!s3$J!t\'!tG-MO1f2O4!xI$f0!sa&2O2S2KQ2Bf3Q1<O2S2L!s~%!s6&Q2F!s0&O2S2M!sB&4!sR&NQ2F!s3+O!tB6PO1f5!tB/f5!sT&Pg00l[!sP,QO1f6g00n>S2QQ1JfNO2S2RQ1E!sG$JO2S2S!u'&O!#S/%=Q!#Q2$PO2O2!#Rt$!s+%S2T!sQ%!s_&Ug00nfS2Vg00oBS2WQ1JfQf1O3pB0000i2A2Ha!ws$AS2XQ2UQ2V!sh'!t1$Q!t10!sM$Y!x0%ofS2Zg010FS2[O1g0112S2\Q!s3'RS2]Q10!w^%^g0120S2_Q10!sE$2NS2`g0132S2a!s;'3]S2bg014<S2cQ2cg014\S2dg015<S2eQ!sQ&Q2bQ!sG$Q!sB%`S2f!tc$16KS2g!wS$7O2S2hg016nS2ig017US2j!sA$!wN$kO4g0188S2lO7S2mg018XS2nQ2cO1Q2`!t:7Q!tQ9Q!tL$Q!t+&=O2S2oQ2iQ2hO4Q!t,%pQ!t$&g019:S2q!sn9p!t0Bhg019^S2rg01:ES2s!s<$o!tI'!#We'LO1S2tO1S2uO1S2vO2O3S2w!t]&O7O8O8g01:h!t;,dO2S2xg01;JS2yf0f2g01<<S2zQ1jg01<VS2{O2S2|!{U$jg01=6f0f2O2Q2{O3dg01=b!ux%f1O3S2}O4S2~i2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1!zR$E!su$5f!wz&30Q2IQ14Q2KQ1Ef2Q1bQ1=Q2vO2S31!{r3!zm$Ef0f9f3f6O3i2F7__arith!t9$Fi2G7__sat16!s7$Gi2H!s7&7!s7$HO5i2I4Hb15!t]$If!vH$F!~&'32!#:&&FfQf6!#9|%>Q10!#9?%!#5\$S33f?f6Q2RQ2TQ2XQ2Yp-0!x$$Z!|<$Q!|D&Q2^Q!|0&!z?Yhg01>AS34Q2k!z9'35!z9->hS36!|T:?LS37!sB7f3O6S38!tJBkQ2r!{X-39O7O8Q2xQ2~!xi%!x]%!xT%!xL%i2J4__p!xZ%J!v2'F!x]+:Q1Df!#aQ&1O2S3;!#4:/E!s+$Jf0Q1Ef9!}0$f9f3O3S3<!xQ%!xF%!x;&2!#7H/QO1f6!~b$@0S3=!s?2!wsh!wA,Q!w<9Q!vtDw!#3N/!vqE!vi0!v_+5Q31f!|/1!v\+Q!vJ85O6!{Y,i2K1si2L1li2M1g!#?1%K00021112L1112M!s_$Ki2N3Hb0!sb$N!|=&!#<]&3>!|=,Nf3O2Q33f<f3Q!#;>$KO2S3?Q!#;3'L!#;31M!#;333@!#:O%!#:v$N!#:v+!#:p%3A!#:p5N!#:p33B!}FzoQ34!{z/C!x~C!~=B!|q$o!su&Q38!x~KS3D!uX'GQ1DQ1Ef1!|=%!y%8S3E!|b$Q1<f6O2S3Ff6f3O3!y>%i2O6__sat4!s6$Oi2P!s6%5!s6$P!|v2NO1f3O4Q!|q/!s:$Q3?Q3@Q3AQ3BQ3DQ!tC%!zi$6O2!t@/!t6%!t+&!zX'!yt$!zI?!#70%1!#Uk'S3Ge!sa$!|'%G!#mZ$g01ATfJfIfHfGfF!#Nr$fA!#^F0Q1a!s,%O!#G2$QfKO1f5f4!t,$Bg01C7S3H!sk$!si&!sgFQ26Q1dfFQ1G!#`p-!#Dc$1!vJ$!sU/OAg01D[fK!t|2!#lr$MQ1_fM!t?%!s,$a!s,%O!tF%Q!s,%]Q1bfE!#Y3,3IQ1dfGQ1G!#`s-!vN&Jf2!sg3=!}d&IO2S3K!}d,J!}d2K!}d5L!}d0L!}d5M!}d6L!}d5NQ1!}d7g01F=S3O!sA$]Q10!#3{$Pf!s@$[S3Q!|g$O4S3R!#<Ua!}>$!#E=$I!vg+S!~E+T!~E+!#Cn:!t,@s!t3'!#C['!t0&UO3S3VQ2iQ3V!~c'!sq@!sS&!th,W!#='FQ4__x!#O$$Q!w1&1Ef!#I?$3XQ14!wg$bf!#qA-3YQ3YO!#9a$Y!w?%Z!#3a5Qf0Q1RfHf7!~:7!#8m&bg01G9S3[!#o&'1S3\Q3!#oG-3]!#BM%5!#hY%1bfF!t_/^O2S3_f0!#V52R!s\&3_!#a~$3]!yx%!sJ$3KQ3LQ3MQ!y{;Q!yRco!wX0!y?,!s[>g01GYS3`!y,'!y6$3SQ!x~%aO3S3b!y'0!#8cG!xI'2I!vb%f1Q1bf2!#{,-S3c!xD$!x57fHQ1RfC!x583\g01H<S3dQ1R!vr0!vl4!}J%!vq,!vZE!{|,9!}4$!$%/'9Q2tO1!s$/S3eO2S3f!w3+!v39!#3v%3eO2f0!uE%S3g!zW1!#4@$RO2S3heO2O6!zL$]O1g01HZS3i!zi'!#u++O6f0OK!#\x'p-0!#\x%MfFfJfI!#7V83IQ!#6u7!#\n,p-0!#\n,!s4,2Q13!s4%3HfRfQfOfNfMfLQ1_fU!t7%!s,$a!s,%OfT!t/%!s,$Rf1f0f6f2f4OAi2R4blc2!#\_/012512R!#\_/0124123i2S3s!#w<'9!sA'712Si2T3ov!sA'=!sA'912T!v,&NfGfKfJQ1_fN!tt%!s,$a!s,$3^Q1dfHQ1G!#:T-!#;h$3Q1O!vY%Q!s,%!vC'WQ10O2S3jQ2zQ3jf0!$'#$3j!t@&OfHfLfKQ1_fO!t@%!s,$a!s,%bfG!t8/dfIQ1G!#3b-!tL%4Q1O!tx%Q!s,%=O>f0O3!#bY,!tA-QfJfN!#=:$Q!tA%!s,$a!s,%bfI!tA1KQ1GfH!tA36Q1OfP!tA%P!tA7!xz,!y>LWfVfTfSfRfQQ1_fZ!tk%!s,$a!s,%OfY!tA%!s,$!y>0!y6K!y/7!y$9!#fA8f2!#eSWmf4Q1nf2Q1of0Q1pf[f1fZ!$&1&!#ep5TfXf!#ws&W!$$g%W!s6/fW!$$g=|fY!$$S+]f1f\O3S3k!t<%!#f\~!#f\93lO!#f\,RO!#f\&P!~s'S!x[%!s,$BQ3lfS!$#V&K!#<8-m!#~-+3m!#~-+!#fx-!t9$!$#N-S!tI,Q!s3$20Q25fQ!{k'T!tI%T!$#I+L!tA/n!tA-n!$#I0RO1!$#>4!#q{$U3Hw1pB112Ui2V2E!s2%Vf1!y_$!yW+!}P1UfN!{c'!#5{5bfM!}P1OQ1G!tz/!}P%:!#6M2=O>g01I=S3o!{+%f1f0O4!}b&!}T'2!}TCYfXfVfUfTfSQ1_f\!to%!s,$a!s,%Of[!tE%[!}T,7!}Te!}@4!}2'3!}2Gkf8Q!$=+$!}91!{s'!}16VfZ!}1&|fYf0f8O4fY!s6/fY!$2rB:O!#<l,f[f2f:!}B%_f1f^O3S3p!}B~!}B+S3q!{c,OfV!}-+TfQfPQ1_fW!x5%!s,$BQ3qfW!}-'O!{k/r!{k-r!}-:q!}-2W!tI,Q!s3$!}-%U!{I'X!tI%X!}-,P!tA/s!tA-s!}-1V!}-;!}#%!|y%!s+$?f0!yF$!y>+!}&4YfRfVfUQ1_!#9K$`!s,%a!s,%bfQ!}&1SQ1G!tv/!}&%>Q1O!uF%Q!s,%=O>Q!|}'!s/$VQ10f2f1O4!}2-!||'3!||5[fZfXfW!ti'^!ti%!s,$a!s,%Of]!t?%!s,$!||%5f2f6!||M!|h4!|Z'4!#:f=7!|S/p!|S<Xf\!#:^'[!#:^%[!s6/f[!|S09!#:^1]!#:^+af1f`O3S3t!|BsS3u!|-/Z!|-+XfUfTQ1_!#4y$`!s,%BQ3uf[!|-'S!zk/v!zk-v!|-:u!|-2[!|-/[!|-+Y!xb'!#6`+!|-'T!tA/w!tA-w!|-1Z!|-M!|4,U!xb-!|77]fVfZfYQ1_!z0%`!s,%a!s,%bfU!|71WQ1G!u#/!|7%BQ1O!uO%Q!s,%!|78!s/$UQ10f3f2O4!|D2!|6'4Q3Hf]f\fZfYfXfWQ1_f`!th%!s,$a!s,%Of_!t>%_!|6,3f5!#:4:!{z4!{l'5!#9H+4!#9H'5Q1nf6!{s&t!{s<Zf^!{s&YQ1Zf4O!$D`-3xf]f0f4O4f]Q1zQ!s6'f]!|/%6!|/%7!|/0{f_!~J$!|/$cf1fb!#Dz&!|+YS3y!zM,Of^!{p+\fYfXQ1_!v]%`!s,%BQ3yf_!{p'W!zU/z!zU-z!{p:y!{p2_!tI,!wm%!{p%]!z-'!xD,!{p'X!tA/{!tA-{!{p1^!{pS!{v,!{p=`fYf]f\!z-93{Q1dfZQ1G!v6/!{d%E!zL3!{dA!s/$2Q13f4f3O4!{q23Hf^f]f[!{e%Q1_fa!t[%!s,$a!s,%O!ti%Q!s,%R!#gM%3f2OAQ3Hf_f^f\!si%Q1_fb!sg%!s,$a!s,%O!sn%Q!s,%Rf6f5f2f4f!#921!|$'3!#BJ05Q1of6!za%7!za,!|06\f`f7!|0,3O!|00|f_f6!uz$_!|0$!s6&f_!|0%5!#Bf;5!sn/faf8!$/0$pfef1fd!|AMS3}O!|,-b!|,+`!xx'c!vZ%!s,$BQ3}fc!|,'[!zj/~!zj-~!|,:}!|,2c!tI,Q!s3$!|,%af^f]Q1_fd!tI%d!|,,\!tA-40!tA,40!|,1b!|,;f0g01I]fcfbf`!y=$]Q1Rf:f9f6O:!{w&10g01K?S41f<f0O2S42Q41fbf0O2O3!|X$=!sN%f:!vZ,g!vZ+efbfaQ1_fh!u7%hO1f<!u7%`!u7/3!u7-3!vR5f:!vL0i!vL/i!vL+gfdfcQ1_fj!t;%j!vL,b!t;/4!t;-4!vL1hO1i2W5stree!vU%W!vU0g01L[fhfgfffefd!v[$a!v[$>f=f:f3O>!|D+g01N?S45fff!|?$b!#mz%fO2g01O`S46fh!sh$>ffO5S47O2O!}',f:Q1KQ1JQ!s>3=ffO1!su$!sE%!sl+Q1Gff!u_,O5S48O2!sf/5Q1=Q!s;$!s1&7!|+%!}h%!~L'45fgf>!u%/gO2Q46fi!uh$?fgO5S49!td1;!t]'!s>2>!x|$!t|/!sl&Q1Gfg!t|1:O2!sf/!tq%:!t|,9!tz5!#4H-<!#4H'=Q1nf>Q1of?Q1pflf@fk!#4H=efif@!#3X+<!#4H/4;fhf?f<O4fhQ1zQ!s6'fh!#4H$>!#4H$?!#4H4>!#4H/jfAf>!#4H$nf1fm!#4HM4<!#4H-k!|l+ifffeQ1_fl!{W%!s,$BQ4<fl!#4H&d!{_/=!{_-=!#4H8!t9$!|z/!#Zt,Q!s3$!|z%jfgffQ1_fm!tI%m!|z,e!tA/>!tA->!|z1k!#4H<!zG,if@!zG/i!zG%k!}5$AfiO5!z+2!y},l!}[$BfjO5S4?!sM1A!#3%$b!sT4Q1Gfj!zS1@O2Q!sf-!zH%@!zS,?!zS4f?!s~,mfhfgfCfkO5S4A!tT1B!x9$!tT/!sT&Q1Gfk!tT1BO2Q!sf-!tI%B!tT,A!|#?@!|#+AQ1nfBQ1ofCQ1pfpfDfo!|#>ifmfD!{7,@!|#1CflfCf@O4fl!|#$!s6&fl!|#%B!|#%C!|#5B!|#0nfEfB!|#%rf1fq!|#OD!|#/o!|#+mfjfiQ1_fp!z\%p!|#&Dfp!|#'h!zd/E!zd-E!|#:D!|#2p!|#/p!|#+nfkfjQ1_fq!tI%q!|#,i!tA/F!tA-F!|#1o!|#CfA!yI,ofjfifEfm!{q3Efn!yt2pfkfj!$+-$n!yt1G!|e%!sG&fnO5S4H!z'2G!z',H!{W3F!wB$!t:/qflfk!$'o$o!t:1I!t:%!sG&foO5S4J!t:2I!t:,J!{==D!{=+EQ1nfFQ1ofGQ1pftfHfs!{=>mfqfH!zM,D!{=1KfpfGfDO4fp!{=$!s6&fp!{=%F!{=%G!{=5F!{=0rfIfF!{=%vf1fu!{=OL!{=/s!{=+qfnfmQ1_ft!yr%t!{=&Lft!{='l!yz/M!yz-M!{=:L!{=2t!{=/t!{=+rfofnQ1_fu!tI%u!{=,m!tA/N!tA-N!{=1s!{=DH!|C%!y]-sfnfm!#ui$q!y]/!yZ%!sD&fq!{b-!yL%6ftfofnfJQ1Gfr!s`2!sJ3fr!sf$2!sf0ufpfo!#up$s!sf;!sJ&fs!s=%!zb7H!zb+IQ1!t^$!s{$pfxfLfw!zb>qfufL!yr,H!zb1OftfKfHO4ft!zb$!s6&ft!zb%J!zb%K!zb5J!zb0vfMfJ!zb%zf1fy!zbOP!zb/w!zb+ufrfqQ1_fx!y?%x!zb&Pfx!zb'p!yG/Q!yG-Q!zb:P!zb2x!zb/x!zb+vfsfrQ1_fy!tI%y!zb,!yS-S4R!tA-R!zb1w!zb?!xe'wfrfqfMQ1Gfu!y1;xfsfrfNfv!zj'yftfsfOfwO5Q10Q46fzfuftfPQ1Gfx!sm/!u[$kfM!yP&jQ2zQ1j!#N<$S!v4$jQ1kfN!sF$!#}#$j!s=,P!s=-!zO3f1Q1mfRQ1nfSQ1ofTQ1pp+01BfUp+01A!xm'S4T!zP6zf~fU!y`,Q!zP1Uf}fTfQO4f}!zP$!s6&f}!zP%S!zP%T!zP5S!sn/p+01@fVfS!zS$p+01Df1p+01C!zYOV!zY-!uO%!z\'~f{fzQ1_!ul$!y<$!s0+BQ4V!s3%!ze&y!yJ/W!yJ-WO2O1S4X!zh6V!zh1!t'+!zk&!s6'!zn$!ub%|f{!t^&C!t^+C!zw,z!tS/Y!tS-Y!zw0!u\&!$za54ZO3O2i2X3EovpB112Xf1!yE,O!yE$S4[Q2{O3!$9l&OQ1nfRQ1ofS!wM&AfT!t~$O3O2S4\O2S4]O1S4^!sV$!#>F&0!w=XT!w=,4WQ!vv'S4_!vy0TO1Q!uC%!$;D$S4`!$od%RQ!s1+Q!t]0SQ!sj,f0!sd0!sV$jQ2{!u~$!sW,!u6TjQ12f0fUQ1B!sZ$!uB&!zQ00!uP1!ta+R!ta/0g01Q<S4a!sC+!tZ/@!tZ+}fzfy!tZ&A!tZ+AO1fT!yI%!#3S,S4b!yI-b!vu%c!tT2Q!zp3A!zp2!u~'5!u~=f!uY2!s`&@!#6M8S4dfG!#AS$k!vS+AO2g01QWS4e!tC&O6!w`,!v+TQ1BQ1mfQQ4]O2S4f!t1&O6Q4bQ!uz-4dO2e!yw$fO1g01R9S4g!s]&O6Q4^g01S^S4hfRQ4\!~z%O!sS'UBS4i!sS+!x5$X!|j&4[g01VgS4jO!#h2'4!}-,1f0O2Q4jO3g01WGS4k!u_&2f1O3O1!$KL%4lQ!s@+1f0O3O!}r-2f1!sj&S4m!sW%Q4m!sW,3f2!sq,g01W`!tE%f!#m5$!z^%1!z_$000i2Y1y!u9$Y!s+$=!u+&4lpB1!s;$112=f!|r$=f!vY$!t7'QQ1=!ti$2z!#:z$!w3$f{fzfVQ1Gf~!zP/nO5S4oO!%?'%f5Q4oO3S4peQ4p!sg0Bf|f{fW!x^%5S4q!sZ+7Q4qO3S4reQ4r!$OH$!xM&!$OH'!zV%!$OK/p+01CO!$ON1!$OK-p!#9e$!$ON0!$OK4!sM$O!$ON1!$WW%!s%'g01XAS4sQ2[g01XaS4tg01YMS4u!sD%Z6S4v!s1&_S4w!s1%[@S4x!%Bp+O2S4yg01[^S4!v7$1[Q1wO1S4{O2S4|O3S4}Q!sy$Q!sG&wO2S4~Q!t&$Q!s}$Q4x!wB'5!sM+sO2S51O3S52O3!zB$\GS53!sr1\O2S54!s:1[Q4{O1S55O2S56Q4~!se&]3S57O2O2Q!uk$Q4tQ!ua']_S58!s1%^H!sk$JO2S59Q4|O!t@+~Q51O3O3Q!tS+!tH,!uB$50Q56O3S5:!tY,!#?b%5;!s`%!tN%!$I'%!s9$!$I/'OQ10Q3Pf!s1+!$I@$f4!s6'!s<2!$T@$4O2S5<O4S5=!sP+!s@%3O2S5>f4!sY'O4!s$%!$j/d_1S5?!$T]&9!$JU,!y$$S5@O1S5A!un%B!$S0&5!$`9+!tG9g01_XS5D!tcV!tX/9!%JL,5EO1S5F!tX%GQ5?!$`z+O6S5H!t`BQ!$sk+!vKX!tA$g01`<S5I!tw$!$N$$!yr$JQ2hO3S5K!v?+L!t;D!$XJU3U!$WW05MQ!$nR96O6S5NO7S5O!$SKG!t%&!$ec+5PO8!s$'!$S5Fi2Z4__x!$r2$Zi2[4__x4!s4$[!s+$J!#4`1!#A\&f3O3S5Q!#99&Q1=O3S5Rg01`_S5S!#64&!$c6&5!#TZ$!{w%TO3S5U!#SM&!#8A$f5O2S5Vf8O2S5WQ5V!#6|-!s+8!$Te'!s+$Z!s+$[!s+$Jf0Q15p+01D!%%+$!#8w$Fp!#?&&@f[!#7D$5!#9-$Df;f3f5f<fEf{O:!$US4i2\5heq_V!s5$\i2]!s5$W!s5$]!u=/!$v-&!$\=&|!#:r+!$Np$Ef0!$Sy$5XO2S5Yg01a<p+01Cp+0!#DK$@f~f}f|Q1RfYfXfUfNf1f0O=i2^2Hp!w]$^!s+$9!{H$Y!vh1g01bZS5ZfYf~f!#8l$5[!#Q&$5[!#;6%!#:3/9!u#&2EQ30O2S5\g01d!v^%!tg+A!tg+Q1RfZfYfVfO!te'_2Hb!t_$_!#Ey$!te$\!xi&Yf1!tc$eSS5]!s{+@!$AP$b!#>3/5^!#E]+5^O2O1O6!%X/&!ty$!z@%D!vd&!s^,_Q1E!ty$!%Xz$S5`!$m#+!sL,a!sL&D!%Y2$!tl$[f2O!$jg$f0!$|m%!sW'g01foS5bp+01Gp!yW'D!wr1AQ1Rf]f\fYfRf3g01hNQ1Ef3!sm,!$n1%3!#St$O=!vG%!$l-$!t]$E!%#T$LQ!%0_$2NQ!%0K&f^!$$E$!tl%2Pg01hhp+01Kp+0!#?H$Ip+01H!tq1E!tv+!tq%f`f_f\fUf6Q4!uz'I!zh%5f6!|1$f3f0O4O@!tk$!$~P$32!#BE/K!t,,f`Q!t<%!$U6,S5cO5S5d!vw+?Q5dO3S5eeS5fQ5e!ss0L!u#,fap+01JO5S5g!sc+AQ5gO3S5heS5iQ5h!#CC+KO2S5j!#CF/L!#CF4MO2S5k!$kq15l!#CL2!$vZ45m!#CO8NO2S5n!$kz15oQ1!$|0b9!#7NBQ!${9$3;!#5O-f0f;f5O2!#4X,!${&%!#4O$!#4F%3FQ!z}%!yF,!yA3Q1Rfaf`f]fVf7g01jLQ1Ef7!z}47!z}'i2`5Hb15'!t2$`!yG,!#Yh%K!#O%&!$td-!{Z,!#Jq,2!s-$11000i2a1H!sK$a!#3H,`!x|&Zf!%Qn&!~i35\!#W1%!#3`$!uI$B!$D]$!un$!%AB,S5p!#3c,pO2O1S5qO6S5r!#5V+!%0d$KQ1J!{H&!%ag-2S5sO!$jt'g01jfS5tp!~|@!sj$f}!%bh&!tb&G!tU&!t80!so$!#ff&!tC+3!}i$!zK$2!#JP%lGS5ug01m`S5vg01n>S5w!tK$f0O1p+01HO2Q1kQ5Zf^!s>+O2f3!u;%xO!%,r$9S5y!vF&B!vF/!$<f,5zO2S5{O1S5|O3S5}!#9>%}Q5sO2g01n[Q5yQ5zQ5|!#;=-!u|$!sz/~!#;C,bQ5~Q!$om%!t4%~O2S60O1S61O1S6!#{o'j!#k1+5u!u;%S63!tP$!s5$!zd/!sL'1!#7a$20<f0O1!#Qz8!yz%S64Q1jQ6!$3f$0S65f0Q5vQ!vk%Ff2!vk%J!vk+`!s>+O2f5!ts$1!{F$ai2b2_!{#%bi2c1i!s1$cO4g021YS66!zb$x!#=K%!vM$O!u>$!{,&!#L8$!tI'E!x6'I!tI+_!s>+O2f4!x6$67!su%!s;$!x@%c!t%+3[Q5|O1S68!v'$3<S69Q10Q6!#@+$!tG-!ug-0!ug:0!ug1!t7$!xR%!%^@-6:!x@,6:O2S6;O1S6<O3!$t]+f0Q60Q3dQ60!#8^/Ip!|J+f^!{w&!$h~,O5S6=!#8k'=Q6=O3S6>eS6?Q6>!sp0Jp!#;G'!vS%HO5S6@!#:5,6@O3S6AeS6BQ6Ag023XS6C!wS<H!v5'L!v5+b!s>+O2f7!~q+!wP1!v?%!%#{-6D!v?-DO2S6EO1S6FO3S6GQ3[Q6FO1S6!}s$!wg7G!tX'K!tX+a!s>+O2f6!wg06DQ6FO3g024?S6IQ1=Q6EO2S6JO2S6Kg024\S6LQ!#IL%5Q10f!|#%=!s4%Q10g025AS6MQ15!#[Y$S6N!t/&!#[C%S6OQ6GQ6G!wK&6GO2Q6H!ss00Q!tM$!xt+=S6PQ!ur%QO1g025_S6Rg026DS6S!t_'0Q3[Q3[!sp1!s1+6S!t?&3[!ut%!t$'TQ6FQ6QQ6R!tG$!su+Z!sd/3[Q6Pg026cS6UQ6EQ6E!u6'EO2O<O<O<f2O4Q!vF$7PS6VQ1=!#7[&!xG$F!#8g/6WO2Q1DQ14!#?p%!s7%>!us+!s7$S6XQ6WO3O!#y9&6W!#qs%!sO%X!#^^$2O2!s[&!t?/!{u/2O!}}$!#AK'LO2S6Y!#AK/MO!#AK&!#@E/000S6Z!#A>2O!#A>36[!#A>8OO!%-726\!w%&!%#:q3S!%Aq06]!#RpH!%#r%b!s^+^!#RhHS6_!yB'E!{S'`!uu&3cO2S6a!#Q14S6bf0!}I$Q1Rfy!$~v/Pi2d!%8Q$!%Go$di2e2z!%8m$ei2f2H!s2%fi2g3HB!$}:$g!#CF-!#gl$!~i-67!#87+~Q61O3Q60O2!#5W<!#6I%!$vr,S6cO5S6!#Hv+>Q6dO3S6eeQ6e!#Ih<p+01IO5S6f!s`+@Q6fO3S6geQ6g!zK,JO2S6h!zK0KO!#Hp3!zq$i!zX3j!zX3M!zX5k!zX0!#I\/!sF$l!#WX3!s%4!#bZ$!#cN2[Q55O1S6mO2S6n!#b=&:!s/'8!s+$9Q51O3Q54O3!#b+'S6o!#cU1!#e/&y!t&,6mO1S6pO2S6q!#cV-!#c='!sP&vO2S6rO3S6sO3S6t!#cr8!s|+pO1S6uO2S6vQ56!#cgI!s+4!#c4$!uA$wf:!s5&9O2O4S6x!#cE-f2!sX06O2S6yf:!sG,S6zO4f1!t+65O2S6{f:!#ds1!t<':!t<%|O4f3!sI4!sn/8O2!t?/O4S6}!#e&c!#bx%!#cK'IQ1:O1S6~!|B$70!%4H3!%;hYiQ!%4`%!t8$2uO2S71!%:{&!tL%LO2S72Q3U!yx$!tFf72Q5?!tF&!s+%71Q!#d;$5J!t^019!%Xs$73O2!%=a+5EO1O2O3S7!{[$!th%!tff!#cB$5G!#7P&75!suC!#hg]I!u@$@O1S76!xB%7!#hZ278!w,a!sw$!vv+5GO3S79!uS+:!t'a4!x2-!%;'%7;!wLK!#i&[!y,,!#93$7<!uF+=!#i::<O6O7S7>!#=EI!{{$!vT+7;O3S7?!t4+@!#iE+O8O8S7A!#=dH!s+$Z!s+$[i2h4__x!%]D$hi2i4__x!#|t$ii2j4__x!#Ma$ji2k4__x8!s4$ki2l4__x9!s4$li2m5__x1!#9~$m!s+$J!#9aD!#;q$7f9O3S7BQ15f1Q1Gf7Q1bf4!#CY2!#jI&GQ1Gf8!#Uu'f6!#K+$O!#Uo0!#hD,:O2S7C!sg&<Q1=O3Q!#kK'!#ML&!#kH$<!sb%>!tk$Gf:f;O2!t`&!#>b'7D!$@t+!t0&9O2S7E!&>I$5!tj,HO!%b>4!s+G!#l'<h!s+$i!s+$j!s+$k!s+$!$#E$m!s+$JS7F!#lR'M!#lR-O!#A9'Ifd!sD$O5S7Gf`fDQ1R!sH+Hp!#Q'&Mp+01G!#N+5K!#N+&O!#N+'e!s>+O2f:!#N+,9!#Hr%!#d>-7H!#OT+7HO2O1S7IO3f3f5f7f=f>fNf|p+01EOC!#Dd,!#n/%!#D5-i2n2H!{P%n!s+%O4i2o3Hhm!s5$o!#Xt,r!#PK$5r!$FZ&nO2S7JO2O2ef[f1O1f3!#F\$!$,^%!#kx1!so&!sQ%!xZ%!s1$Q!sj%!x--0!#_`%!#S;+!vB$\g0282S7Kp!#^G'!vO%!$<c$E!vR4!#_H,S7L!vR-L!$3D&!%ic%7J!#OL%<Q!#_\$!#ib+!#_W3~f|!#_Y-@!#_Y4f~!si$!|e6!#ZK$!uD%]Q!u?%!#WA%!u?-F!#UK&Q5pQ5q!#Zl4!#_f%!sg&!#H_%!sg-GO2S7M!sj%!#Za0!sv&3[Q5q!wK$!#ZY%8!v%%!w83_!t1&!#Hx%!t1-H!#Ue,!#JN%!#Z%/5{Q3dQ5{!#Il/H!vo,f]!#J^%!%PQ-7NO5S7O!#4]'<Q7OO3S7PeS7QQ7P!#Zv<!ul%5S7R!#KC,7RO3S7SeS7TQ7SQ!#Z#4!#X7%!u[&!#i5$!u[/J!#Yt76:Q6<O3S7UQ3[Q6<O1S7VO2!v]6`!t$&!#nL%!t$-I!#YD-!sv%!#T{&;O2O2S7WQ!#Y7<6OQ7UQ7U!v-&7UO2Q7V!sK/6PQ6;O1S7XO1Q6RQ!#XJKTQ6<Q7X!#X2EQ6UQ6;Q6;!#X,&;!#X,/7WQ!#X$$6EO!#Wf1E!wj'Q6JQ6E!#W[-E!#W[/J!#W[,X!vx$jQ5lQ5mQ5oQ6_Q!#S$&JQ1Rfx!#S$0!s+$d!s+$e!s+$!%uf$!#Rc@7M!#ct35{O2Q!#aB$6BQ6A!#QC+I!$7R1J!#Q@4!%_z3!#Q:2L!$7R?!#Q{/!$7H4!s%6!#P9$!#PB'6o!#NiI6xf4Q6|O4f2Q!#M|5!#Mr$!#Ng'3Q!#M,rIQ!#L}&Y!#B~'Z!#Cl'!#BxV!s+$h!s+$!#jP$j!s+$k!s+$l!s+$!#BG%Q!#>/,L!#>/-Np!#{K'fc!sD$O5f_fC!#>+%N!~9+Hp!#yn&F!~a3d!~a&!#u|$!~a/M!#:M3!#YA-7!#o&,7[!#=y$\!#=y'<f=fMf{p+01D!#=yB!s+$n!s+-ofWg029Mp!#}e5p!#;%$Q1Rf[fZfWfPO;!|2$fW!#:}+}!#E21!#7<-G!sr,f\!#81%!#hw-7]O5S7^!#7L';Q7^O3S7_eQ7_!#8{<p+01FO5S7`!s`+=Q7`O3S7aeQ7a!}L,G!}L2H!}L5I!}LCJ!$AxHJO2S7b!}YD!#[X2|!s/&6s!#[?,4O3S7c!#YZ'!#[:;56O3S7dQ6tO3S7e!#Z^5!#\M'6rQ!$?=$!$??Y3!#3-0!s<&5Q6{O4S7ff5!s@&5<f5!$?'R!$>+C!#3BC2iQ!#O2'!#U2C!$=`C!$<KE!t^@J!$<407g!#S>Y!#RY<7!#RY$h!#RYN!#Tt'!#RF-!#6G]!#QJ7!}C$0f4O3!&<^%!#3,&!#Fy,S7iO2S7jO!#Q?,!#PV-S7!$NF&6Q5T!#Q6%Jf!$ha&8!#Q;$l!$2r$7D!#O}K!#OqB!$<|+J!#8G$5g!#3r$!~>$DfAf3f5f;fKfxp+01BO<!#6j@Q15f<Q4nO2Q!#F/$7TQ7Sg02:jQ1>Q6SQ1[Q1Zf[O1O1S7m!$av%[O!$bf-7n!#SK+b!#u6%[O2S7!$t4,S7pQ7pO3Q6L!#C'&>Q6SO1Q3[!sb%O1Q6SQ6Sg02;U!su&3!#N-$!#u-%!t3$6S!$TC$g02<2!#N|%!$BP$!#w+&7qQ7mQ7p!#Du%!#DA+[!#Dx'Q2<!sS%g02<U!uH'7o!#DtHf[f[!#8H$f[O2O<S7rO<Q7nQ7pg02=9S7s!tG&!#FD,g02=_S7t!tR&3[Q1bQ3i!tJ-7r!vr'!vU'!#9U%!#:[+BO<!#E{$f[!#Ez0!s6%!vR$7of[!#Ex+f[!#Ew-7o!#vT1f\O2!uh$hQ6jQ6kQ6lQ1!$7,@!#^g?VQ5?!%yq-!$73B!te%2<Q2<!%:9%Ef0f3!$+y%!#G@;O4!{'1!zh-YO1O1!ze&Y!ze/O3Q69!sN,Z!sN$6!%]]4!$kG/p!#?Y&If_Q1z!#I4$Hf^f[O4!s1$!s;1!#=V$5Q1Rf]!$kC$^!$kC,f!#Nb$f`f]!$k1'N!$k1$MO3S7uO!$k4;S7vO!$j~0KO!$_u%p!#Cz&!$9z&_p+01L!$_~'!s0$BQ7v!s3%2O6!#O#&O!$jh1!t2$!$bv1!${\,Q!s6'!$jh'!#@N$!tJ$!tE&M!tE+M!$c#%!$&Y%!$c#,K!$jR77wO3O2i2p1n!y5$p!$j6&KQ1J!%:x$0!wrP!xV&0!#4h$!sD$Hf^f0!x#,Q!s<-p!x$@!sr&2O1!$24%f`!#PB$!wy@y!wycyp!wyDyO1Q!vY%!vT$<!vN$M!#FF%!$=H,!v^&0Q2CQ!&R>$2IQ2J!#]{+a!$71$Q15!s1%Q1Gf3!wD&BO2S7z!ua%f0Q2K!$H/3!sl'df5!sl'!s1$Q1Gf6!sl&EO2S7{!sl,Pf;f6!#Gh/!yx%!vI$ff!u:&!%cv,O5S7|!#=$'EQ7|O3S7}eS7~Q7}!sp0Rp!#cU&Lfgp+01PO5S80!sc+GQ80O3S81eS82Q8!#6h'!v[-!%oG,O2S83!sb+9Q83O3S84eS85Q84!#IA+RO2S86!#ID/S!#ID4T!#ID2S87!#IG2U!#~%388!#IJ8UO2S89!#~618:Q1!&?RWm!#D5C!$\0,!&Pp<m!#CH$!$H[E!&N--5f2!&He$8;!#Ag3!#8g$<f6f9!#Y,/!$Hx%i2q5heq_K!s5$q!#8l-O!%,:+fef6!z]'!s1$!#D&%5c!#P#5!yY0!y&&!%j$-8<O5S8!$<8+FQ8=O3S8>eQ8!$<50Sp!#T'&Mfhp+01QO5S8?!s`+HQ8?O3S8@eQ8@!zH6!%uN-8AO2S8B!sb+:Q8BO3S8CeQ8C!zH,S!#Pc1T!zE+!yB0!#PY5V!#PYHVO2!#[1F!#PY156!#Pb64O3S8D!$+p+8E!s^&8E!#[TC5<!$&d'!#OW&6!s646y!#OK$f!$'{7!sM,{O4f6!#[}/!#P4,!#\&_7<!#\&/1;O1O2!#zPapQ7@!$&db!#zq&!#~F%8F!#Q]P!$#iU8F!$#Q28G!u:`!sw%!#{{+<O3S8H!u8J!#RV[!#~nE7!xO+!#S$98O6S8I!ts/!&`BZ!$/r+!$k^/MO2S8!$#-$Q8H!$-#'!#Se0!#c0e!#~9:>Q10f2f5!#|/$2I!#~0$7j!#?u$5!#>X&!#?Q%!#`1/!sb%7!#S|18!$iy&!#|b%f6!#~;'!s2$Q14Q7Ef<!#8B-7!t:%7Q1G!#6T'f8!#AP0!sr$9O2S8L!tN%!#T]I!#TcHi!#Ti1V!#f2-X!#8p'Rfm!#6X$5S8Mfi!#73$Mp+01Pflf=O1f4f6fAfG!$k-$Ep+01NO>!#;S4!#;J4!v+,ff7!#;H&!s1$!$&;,fGO2S8NO2S8OO2O!#N&%!$\2$!$cL'!#Hc%!%$7$!$[,+!sX%!sQ$?Q!#Bm$!#B6$!#AX$86Q87Q88Q8:!#bN;4tQ54!#8y+7c!#9&3!$=s'~O3S8P!#bk+6rO3O3S8Q!#aq-!s|+7e!t&$;!#9},;!#bb3q!st,!$|N$!sq-!$>>Q!#bW+5<O4!#bI-f2!s2-1!s[:7f!#9po3SQ5?Q!$<ch77!$3f/!&JN'3UO3S8R!#3g'S8S!#6wC!$8no3SO3S8T!tM+U!#dKe!$MD+8V!uDDh!#7jC!#7g?!&K=$!&_]'!sSF!#8<-8JQ8RO3S8WQ8T!#84,S8X!#dv~>Q10f1!#dv5!$s--8Y!|N$!#d],!#3r$4O2S8Z!#7b'4O2Q7l!#4U'!%@o$8[!s4'!#7`,6!#7`57O2S8\!#7`O!#e?LU!#7T-Wp!#J8&Qfl!sD$O5S8]!#IM$UfLp+01Of4f@fFfVp!#tY&MO<!#7LJ!uj-f7!uU&FO2S8^!uU%e!#L#$f<f6!#6fJ!#HR16r!#5\+!$N8$!#qw$!#59'S8_!$VvM35!#AxY5M!#4gC2i!&sl+O7S8`!t9+!&oS:!#BG84O6S8aQ6]!#QMF!{o-!{]-3:Q!$=Z02O2S8bQ8;O2S8cQ1Df4Q1Ef3f!zD7!z+1!&sU%<!{0,!yT%<f!yz$MO5!yDG!$9l'!$s741!$s75!&p9$!&p/+!#=X21G!%,-'DO2S8d!|]'012?!#R,/!$#L/Q8AO5S8e!#C9'BQ8eO3S8feS8gQ8f!$1i&G!sH+DQ7GO3S8heS8iQ8h!#RP/6cO2S8!#q-+6Q8jO3S8keS8lQ8k!#RA+OO2S8m!#RD/PO!#Yc3Q!wT3S8n!#RQ2R!#Yc4o!#RT8RO2S8p!#Yc2q!#5t2!#@_@4|Q!#@80!}0+!#?A=!%:l$!#?/95>!#>cD!#=%D!#;|D!#;OD!#xt<5N!#?c,!#:7+!#:3W!#:,45!#c2&Q1G!%-L/8rO!#Jm+!#:B%!}r%s!#9s'!sG$4Q5V!#JJ$!#7'/!#9o+4!#9o55O2S8t!#9oC!%5tFR!%+i$e!zO%!|m$Lf=fSp!$-d&JO9!~u-!#wr-!#9;?!uj'CO2S8!#h}%efbf3O1f9f3Q!}[%!}?%!|p%8mQ8nQ8oQ!{?+!%&tU!&y~f3U!#SG'8!'#~Q!&y{$5a!&yt8f0!%1/%Rf9O2f9f6O3!vzG!#6q'N!#6qG!zY%!#N8&_!$5b$Q15!s1%!#A`%!wc$@O2S8v!y^+!$J/+8v!sj-!#9p%!$PE%A!%6]$!#7G%!%25$!%1V%!#6N,7]O2S8w!{i+3Q8wO3S8xeS8yQ8xQ6YQ6ZQ6[Q!$n:$!xYU5P!~sD!#gZC5P!#X0F!%DI'!#h+J!vS-0O2S8z!#h;%8b!#h;$8s!#=B8f0fFf?fG!y+IQ!%&]$8vO1O1S8{Q3dQ8v!wX0!w14!#9$G54!%N,$!%Nc7Q!%PT'6rQ!%Ox$!$5r556!si$!$i?X!#QJ&4Q5>O4f4Q5=!#Qz4!s2'!%M\aQ5?Q!$AA+8|!yjC!z4E!#PphK!#S>I!%JBJ!#N|$!{0,8!#;Op5Q!{[/1O2S8}!#;C+=O3S8~!$]c+5UQ5W!#8y%8t!#MRE!#:gFO!#MF-!#wx/!#C<$5!%'y$OfFf4f?f@fPp+01G!%I`6!|z5!$L/$!#5e/!&1M$f@Q8{O2O2g02>?Q1Z!#6X%AO2S90O1S9!#}O%2f`f!%fo$!#FS/!%A;/!#q-%J!#yq/9!#?-+@Q92O3S93eS94Q93!sp0Mp!$Sa+!%>-$O5S95!#GG,95O3S96eS97Q96!#7U0NO2S98!#@@,98O3S99eS9:Q99Q6C!uu2DO2S9;Q15fD!#47&dO1S9<O1S9=O2S9>!#@c$!sK'!$S|$!#IV&S9?g02?dS9@Q9;Q9>!sN+!$Sc0!s{%AO1S9B!w'$@MS9C!sY$;Q2zp-0Q9;!u,$!s1%Q9;O3e!$7V$!#C&&Q!$U'2fDfD!$5_%DO2Q9=Q9B!$TkQ9<Q9A!$TkI8dQ8d!w5&!uv$<!s$$6f3O4S9DQ9?!$Tp%7{O2S9E!$Ts/7{!w['!v`&!sK%FQ7{!$T~,7{!$6,-9F!$6,'S9G!w@'^O2S9HQ1!%,J,PO2S9I!#L:/QO!#wX'p!#L019J!#L02S!#L039K!#L08SO2S9L!#L019Mp-0!s%+Q1!s%7!#:@:6r!#9S'S9N!$Ir3!#f2&6nO!#W#,!#Vv,S9O!s[&!s/,N!s/4O!#;D27d!#Md,P!st$4t!$}a,uO1O2S9P!#fs86q!#f]/S9Q!t7'Q!#;h-!s$/!#;tK7Q6yO4S9Rf7!s@5wO4S9S!#g0:!sN&!$KN&5<!si+6{f7!#g9-!#g=F!#HG:!#c#YrQ!$w#'!#Y^:9O6S9TO7!t2X79!#d30!t2::O6S9UO7!#{~[75!t%;;O6S9V!#|Ag5FO2S9WQ5?Q8W!#?%I!$[F,!#@a[!${`a9WQ2r!'8J6!sr9!#j7E>!#IqB!#AdE!v`-!sS?8!u31!#{+2O8!$_:kJi2r4__p!#N;$ri2s4__p!$Jd$si2t4__p!%f6$t!#6WD!#9[-8Z!%FC$!#9D%8ZQ1=O2f8O!#WI+:!#>Z'5!#>r&iO2O3Q7B!s>&9!$zQ7:Q8LO3Q1Ef9!#{Y%!#jX%Q14Q7CfBO2S9!'Aq'=!#XF&HO2S9Y!#:&$9Y!$wO$!#DUC!#DmT!$zG4J!s+$r!s+$s!s+$t!#E9'S!$85$9ZQ15f!%i>$9[Q5R!#RB'!#D&$JO2S9\O3S9]!#Bz%Up+01Pp+01Ofj!#;U$5S9^fffJf;!t$%9Lp+01Mf4f5f6f7fD!&/k$!#Da$!#CU$D!#F$,!$J{5i2u6Hfuel!%?+$u!#FD4Q!'aW,7b!#Z0$0fOQ!#D{$!#DD$!#Cu$!#?|$9EQ9GQ!#>r$9IQ9JQ9KQ!#=KO!#;{'8D!#P676n!#P60S9_!#;X&!s/4!$`24!#=s,4|!#QC&4tQ!#<m;vO!#|L:!#<YB!#<9'!#<4&!#<p8{O4!#;w0!$7a?7!#}@$!sW-!#<r'!#=]$!#<g-!#<e~!#<e7!#Q:+!#<J[5K!#<J0!#</_5PQ!#;lF!#TrD!#<6E1IQ!%|#%9`Q5?Q!%|,'!tLD!$8c`!#9o$9`!t<J!#twB5?!%?=%!$$@'9`O3Q2h!%=Sh!$:a%!#WRJ!%8]P!#<?+!#<={!#<5$!#<,$!#;}V!#8=$0O2S9a!#<//9a!#</18}!#</,2f8!$Rj&f7!s2$8K!#f'%9O!$99,!&QR%f:!%Zv%!&n_+8\O3Q9XQ15f9f:!#;`~!#;`C9ZQ!#;J$9]Q9^!#;66!#W|%!'-_,O5fI!#Z5$S!$8~$SO1fJf4f5f7f8fDfLfP!#;E$!#;;C!#;1:f7f1O<!wU$0!#?@&!$X]%Q7zO1O1S9!#Xt$faQ7zf0O5!#iy+!s[%DQ!%yI'Kf!+SE,!so,8u!so%!$zR$fbQ8uf1O5Q!%nd4!s^$2!sa'9!$Z,+Q90O!#r@'Q1Z!s=$!#w:$0!&te+!s?/!$d5%!uP2!tR0!uCAL!uC69<!t`%MfcQ8d!u;E!vZ/!u64K!u6'a!s?7!#W\'!tM%!$^O9I!t\'!uR2!$^D$L!s=3!s0$!$^E$a!$^E$b!$^E3Q7{!wu%dp+01NfdQ7{O4S9e!$cY%R!$cY$Q!w#%!$^[99f!$^[1OO!$^[,Mp!$b<&I!$^[%P!$^['!s0$BQ9!{^$PO2O6Q7[Q7\!$^[4!t2$!$cV1!&XP,Q!s6'!$cV'Np!%%/'!tE&Q!tE+Q!$cV%7HQ7I!$cV/O!&V~>!yq/!vN-!yqBO!|6:N!w?%!$]h$ffQ8N!yyB9e!yQ2N!yj'd!s?7!yj+!t]1P!t]9!#6T$HO2S9h!$dH&QfgQ9h!}tH1ZQ8^!s^'OfeQ8^!{i4O!t}'e!s?7O3!{gEM!td'1zQ!vW/!{g%P!s=3!s0$!{g%e!{g%f!{g5!uo%IO2S9i!u7'RfhQ9iO4S9j!{n&V!{n%U!{nAk!{n2S!{n/!yv$!$\$$!zO&T!zO+T!{n&k!s3%!&XO$p!$[u19l!%0d+9lO!&`97!tQ$!|52T!|52T!|5/!%Iq+N!td&U!td+U!&XU'!u+&!tY,!'U;,9!'U;,!t0&S!|TB!zM-R!zM99\!|+%n!su$fiQ9\!|+Cj!yl2R!z,'h!s?7O3!yD$!t--O4Q1!&Yw&20!$-7+!s\&TO1O3S9o!tu$>!$xS$A3S9!y5%!uA%l!vI&!'KW,S9q!vI-qO2O1S9rO5f0!${0%?S9s!tD,j!tD9tQ9sg02BOS9uQ10Q9tQ!tG%U!t=$fk!tG&!$cZ-9!'Fo,9!'Fo$5S9wg02Bk!sa+Tp!zX'Pfk!#T5$L!+S8+5Q9qf0O2Q5XO2!#UF&f!|3&WO2fF!&Rb$!u?$!&:G$!&<-&!#q<-V!t3/!#A0%!'GN-9xO5S9y!#Cm'JQ9yO3S9zeQ9z!#m:&]!sE+LQ8]O3S9{eQ9{!#qh/8<O2S9!$mm+>Q9|O3S9}eQ9}!#qe4NO2S9~Q15fN!#qe%!~k%NO2S:0O1S:1O1S:2O2S:!#6K%!sU'!#mU$:!zz$O2S:4Q9@Q9~Q:3!sI+!#qj0!sv%5O1S:6O2Q9CQ9~Q9~!#qe&~O!#qe'~Q9~!#qeENfN!#qe%NO2Q:2Q:6!#qeQ:1Q:5!#qeI:0Q:!&$$&!ul$!#qe&=O4Q:4!#qb%!v]%OO2S:7O!%G^0!s7%!}c$!vZ&7O2S:8Q:7!#qi,:7!#qi-:8!%$p1!t/&PO2S:9O2S:!$p%$!#qp&Z!$jG1[O!$?%3\O!%<+A]!$jQH]O2S:!+8m0A!v`&!%x=T!'~@,3W!#O0H!xP'XQ3Z!#L#4f0!%Cl%Yp+01HO3!#JNXO:O4Q9of1O6g02DLS:<f0!#4G+!}x+3S:=g02Ei!sD9O6!x>&9wQ:=O!&i['!#;o,X!#;o-Vp!$_+'!#:1%Y!#:1'YO1flO6Q9qQ9rO3O2S:>O1S:?Q!#7=&f0Q1P!%3%$!vI$8!t=%g02GNS:@Q:>!th$I!s%~!s%z2uO1!s$~!s$@S:AO2S:B!w,+Q:@!x,,Y!x,/Wp!#9N&S!x,&Z!x,+ZO1fm!#?8'R!#8R,:C!#:L+:C!#?8&Q:A!&AU$!#;q$!#4/&BO2Q:@Q:B!sF$g02GnQ:>Q:A!#9m/!$U6/!#9m%!'XP,O5S:D!#8y'KQ:DO3S:EeQ:!&-r&8M!sE+MQ8MO3S:FeQ:F!#9j/!s~%!#>0,O2S:!$M7+?Q:GO3S:HeQ:H!#9y4OO2S:IQ15fO!#9y%:7O1S:JO1S:KO2S:L!#5s$!sK':8!t0%MQ9@Q:IQ:L!sA+!#9g1!sn$NO1S:O!#9g$:IQ:I!#9g%:I!#9g'!s=$!#9gEOfO!#9g%OO2Q:KQ:O!#9gRJQ:N!#9gJ7Q:7!x^'7!#9g,>O4Q:M!#9g%:9!#9]2!#[s'Q::Q:9!#9R-9!#9R/:!#9R8Q!#Ed$!#9L,[!#9L1\!#9L':;!#9B@^!#9BH^O!$|m1!#994!#ij$!#9>'!%x=Wj!um$AO2!$wZ1!#9e:!vG'A!#tq0f0!#9CY!#8V+:?Q1PQ:?O1O3efjf_!s@'fjQ1PfjO1O3faQ!#3q'41fnf0O2Q4!#NC$f!'Qs,g02H!#42$p!$q7&!~V$Vp!#Fa/S!~j+!#_h%nf3f9flf1f0O@g02J3S:P!si1!sd-!sU$l!s@$f3!s,$O1Q1RfnflO=g02K!sW$Zp!tVI!#G1%of4f:f3fm!#R<%Xf4p!#;R%1Rfofm!+:?'!|d$uO1S:Q!s1$wO1S:RO!&EI&1b!s%$G!#>3%U!$\r$YO!%L2-:Sf!+::3!s~%tO1S:T!#G#&g!#8<$U!t'+:SQ1bf0Q:RO2!sg3K!s\$sO1S:VQ3\!sZ1!s]&UO2!sb8R!sR2Q1KQ:V!xU$!sZ<g!sZ8Q1R!&a:%!sZ0!#8Y-Z!wL,fo!#7Y%X!#8Y0!&?>'fNQ:WO3S:XeS:YQ:X!sp0[!xC,fp!w,%5S:Z!sc+PQ:ZO3S:[eS:\Q:[!#8z/9xO2S:!#L8+BQ:]O3S:^eS:_Q:^!#8n4RO2S:`Q15fR!#Ki/!s>$aO1S:bO1S:cO2S:d!#8x%!sU&!#H5%a!#Ki&eQ9@Q:`Q:d!sI+!#9$1!sv$fO1S:g!#9$%`Q:`!#9$&`!#9$+`Q:`!#9$ERfR!#9$%RO2Q:cQ:g!#9$RbQ:f!#9$JaQ:a!#9$&a!#9$,AO4S:hQ:e!#Kl/SO2S:iO2S:j!#980iO!#Ko1!sK$kQ:i!#9C-i!#9C/k!$>Z+:l!#9F/T!s;%mQ!#9I-^O2S:n!#9L/_O!#Kr3`!#Kr2S:o!#9Y2a!$>k3:p!#9\8a!#9\2S:q!vo&!$m:O!&s=D!$lI,!#:0@s!s+,!&17%fQ2hO3Q3S!&5d%Q2i!sM0!$xs+fO3Q2kO3Q8J!$u|+8!#MSO2EQ8c!#6>/3ef2!&Zm$!~z,!#3p+1JQ3eO!%?}$Q1!+[f3!#N?0!w9$p+01]p!#8^&Y!%Q`%!#<%S!#825T!#82$X!tx<1RO2Q1g!tx+eQ:UQ3dQ1gQ!#5'$!#4L$!#3}$!|+%:jQ:lQ!zi%:nQ:oQ:pQ:q!#?tC!#}SE!$rX'!#?S<!zl%<O2!#?GZ!si'gO2!+GY%\!ug$R!ugT!+H\%!tJO!+Hu&:Tg02M:Q!,@_-O6Q:QQ3iQ!,@g-!+II%xO1!s@$uQ1wO!+I:$G!#ir'p-0!#ir+U!yY$fo!#>c%!#>j/mO9g02M]S:!&eI$0Q!#@Z$\p!#:P&!#?|,frf7!'I9+Q1=f!'4c$=i2v2h'!|1$vO!+Gi32123!t\,Vp+01Zfpf5!te%!s,%!#AK%O9!u9+O2S:sQ2zQ:sf!%N0%:s!sm,W!to$fq!$v'$Z!s,&!#A7%O9!+ED'!#??$!sb1!uI$]fsf8!ua$!s,&!sb%q!sb2!+1&$!v<2!}U$`p+01^p!}_'\fwf<!'J4+!v<-!v6A!#nx8f2Q1mft!#n3&f<!#md%d!#md$c!#md?:!'Tx,O!t~$!#Sl-_p!xN+!#Sl%b!#Sl'!s0$BQ:t!s3%!#md+Z!#D?-u!#Sw,u!#md8!tQ$!#md1bO!#md0!'vf&5!vl+!vg%!td&c!td+c!#md/!'vp-:!#hx,:v!#md3a!+Ba<w3Hw!#vx$wi2x2E!s2%xf1!yI9!vN$`fv!$>^$_!s,&!yI%tO9!'}c&!+At+!yH2!u0$!u|$!uR$!yM%fxf=fv!yH13f2!yH,!sl3c!sq+`!sq,fyf>fw!sl14f!&zt&v!yx1mfvQ1nf3Q1of>!yj&f!~p%e!yj'S:w!yV2e!yV/c!tN,!wp&f!wp+f!yV&w!s3%!yV,^!w{/x!w{-x!yV:w!yV5f!yV2f!yV/dp!}N+!td&g!td+g!yV0_!tY/y!tY-y!yV4e!#t<@!w[%e!tM+!xS,`f{f@!'PU+!w[%6f5O=!s[&f!s`+!xB,af|fA!'O]+Q1=f1f7f6!x03zQ1nf7Q1ofB!x0&j!#4q$i!x0,z!x02i!x0/g!u$+c!vJ&j!vJ+j!x0&z!s3%!x0,!'|6-:!+0c,:{!x0:z!x05j!x02j!x0/hp!vk+!td&k!td+k!x00c!tY/|!tY-|!x04i!+%:>2N7!sJ$!tL2p+01@!+m{+Q1=f4f:!+%O,Q4!#VO&hf!+%D4;!uY%!sl$Q20g02OYS:}!u=$!t8+!wI$Bf<O5f!,Pt+f6!vi1S!xb'nf<!'iX&p+01of=p+01nO3O2S:~O2S;0O1S;!,ed$!'T@8o!xo/mp+01j!ur$!w1%20!w1'!s0%BQ!sJ%AQ1nf=Q1ofH!tJ%20f>!su%!z%';2!s\%!y@,!'pn-;!+'e,;!uO$S;4!uX%S;5!yF/;2!yF4!tZ%!yF,!s6$!yF+n!vp+j!u;&1!u;+1!yF0!'q4-;!,U',;6!yF4!'q77S;!,>%,S;!#m-%f<Q!s1'p!&FO$!wC-=Q!uT,f0Q;!,C]2!'V~3=!wt^!'W/%>!'W/%o!wW&!'W/3;3Q!wC'!tj'!xS%!tm-0Q!'W,'<!ta0n!ta/lp!|F+!}b&o!}b+oO1f=!wB+!+'n,S;9!wB-9!xr%:!t^5@!#3=2o!#3=1o!xu/!v<Bf!uo2!si&n!'WE9;;g02Q;!uZ+!}h2C!+eI+Q1=f7f=f2O;!#U0%;9!%U|,RO!$t4$RW!ts+!vS-p+01D!+df+Q1=f8f>f3O;!{w&!$'&$!s]$if>f8!#3&+8!vM$5Q1bQ:<f!&R0%!t,$!w0,O!'pY$!t''!wG,<O3Q!+f//1Q1=!~#$3g02T!|f,!vt-p+01E!+fv+Q1=f9f?f4O;!{X'!s]$!+i4%Ef!&g^$!#X/&5Z!$vf$l!&Qt%5Zp!$va&!s9&!$0e/9!%|L&Z!#Qk$f:!y^&!+&y,S;=O2S;>!v/&:O2S;?O2S;@!%|y%>!sh'!z$$!sf%!+&3,S;AO2S;BO1S;C!#s%'!'W$/2!zG$k!u{+F!w&&!'|',S;DO5S;!&Hc'fdQ;EO3S;FeS;GQ;F!sv0!|D,k!uv+oO5S;H!sf+fQ;HO3S;IeS;JQ;I!#s25!+,v-2S;K!sb+XQ;KO3S;LeS;MQ;L!#aE4hO2S;NQ15fh!#aE/!s>$OO1S;PO1S;QO2S;RO2Q14Q!sU'!#]'$;O!#8?&SQ9@Q;NQ;R!sI+!#aE0!sv%TO1S;U!#aE$;NQ;N!#aE%;NO!#aE&!s=$!#aEEhf!%4=%fhO2Q;QQ;U!#aEQ;PQ;T!#aEI;OQ;!#t_%!ul%!#aE&WO4S;VQ;S!#aE/iO2S;WO2S;X!#aE/;!'#V2!sK%YQ;!'#V-;!'#V/;Y!#aE+;Z!#aE/j!s;%!&3>$!#aE%24O2S;\!#aE-25O!#aE226O!#aE2;]!#aE127!#aE3;^!#aE727O!#aE2;_!wN,!#[93!$_I$P!%E6%S;`!&1zIb!$X}+!&p0%<Q3aO3!%[v+7<O!&qE-!$W'J!tz,!#?b%Gf0Q3YO2S;a!#3{%2!,+R%G!,Im$!#Ci'!$TL/f0fCp+023Q1R!$/NZ!tQ+Q1RQ!#5,$bQ;@!#AN';B!t`&;Q!#4c$c!#5K%;!#7['URS;d!&:O$V0S;eg02VRS;fQ1Rg02W1S;gp!#8l0S;!~S$iO1S;jQ;jQ;eQ;gQ;ff<Q;!|o$fQ1Rf!,Uh$;kO1g02WPS;lQ!|K$!ut$?!|T&!s5'f0!s\%Q!t<%!++G,O2O1i2y1f!wD$y!t;$!'$c&!ss+;eO2S;mO6Q!t4'!sN$iQ;kf0O6!%Af%af0!'=4&!&6Y$Q;>O1!s-$?!uO%ng02WmQ;>Q;?Q!#7+$!#6J$!#5l$!}s%;XQ;ZQ!|X%;\Q;]Q;^Q;_!$\R+!$6FT!%r=Wa!%aV/Q8a!$`B,!'/IJ!s+$JS;o!$^`,4Q!,4K$0!,A,$Q!'/L6!s+$JS;pf0Q15fCQ1RO2!{4$fCf;!#h=[!w9~!w9J8a!$e]C!,K/0!#n0I!%d],2hQ3S!#mQ,!%[OV14f2Q6NO2!#6\&Gf!%[S$;q!#6[/!%[73!'HY%2!%u@,S;rfCO2!x3$!x&]O4!$&&$!#Aq$;bO1Q;nO3fJ!#Eh-!#AN$lp+01GQ;AQ;CO5Q:<fK!$<l%o!#EE,3!&@y+!#Bi0!#49/sO2!#C<'!t4+2p!#E^&I!sZ&!+8x-;tf0!tE%M!tE%!#O_$!tE'S;u!#CY&f0!#3-%1Gf<Q!t:&!#Gp'<O2!sv%vf1!$>h+p!#C5'mp+01HQ;sQ;v!t>%L!t>&0!u]51!&q,,!&t\$of!&t\$23O!&]H'S;wQ;t!tc,=Q;tO2S;xO1S;!#\z+f=!#M3$zO2S;{O!&q#$>!#PY$:<fN!tU&2!um1|!$:K&f0Q1bQ20Q!t<%;yO3!s4&1bQ;tQ3[Q;yO1S;}O2S;~Q;zO3O2S<0g02XPS<1!s_+Q;z!y-'10Q<0Q;u!ue+!#Dt%Gf>!wj&!#GC-<2O2S<3O1S<4O1!u6+!tf&!vE-21!vE'5!vE-<!'Q$&!&Nz-<!#Ti%f?Q<6O2S<7O1S<8!uS%!sX$Q<6!#KL$!vf'?!vf$<!$73$:<fO!vX&3!x/1!vU+<3Q3dQ<!%Bi/24p!#S[%!zQ%!'U4%2!$/J-<:O5S<;!#H^'hQ<;O3S<<eQ<<!ss05!|T+!sx$K!t\%5S<!&7i+jQ<=O3S<>eQ<>!#I|/;DO2S<!&7Y+\Q<?O3S<@eQ<@Q6CQ!#Li62!#Oh-<AO2S<BO1S<C!zE,AQ!s>%DO1S<!+L@+f!s;$FO1S<GO2S<H!#?~'!#Eo$<BO2Q!&Sr&Q<D!$:o'<!&wk$3S<I!&Sp?7qQ<CQ6PQ<B!&p~$!#HlE<BQ<!%HC&<BO2O<Q<H!tT$PQ!u7%J!s1$!u,$KO2Q!&Re6Q!&R`4<EQ<J!tRKDQ<!%EI%!um$O<Q<GQ<K!seKFQ<!#P,&!vI$<OBO<f6O4Q<I!#Ny4mO2S<LQ15fm!#Ny/!s>$MO1S<NO1S<OO2S<P!#Jw$!sU'!wU&MO2S<QO!}J$RQ9@Q<LQ<P!sL+!#N|0!sy%SO1S<T!#N|$<LQ<L!#N|%<L!#N|'!s=$!#N|Emfm!#N|%mO2Q<OQ<T!#N|Q<NQ<S!v{KMQ<M!v{'M!#N|,\O4Q<R!#Ny/nO2S<UO!$CO0!s7%!{M/UO2S<VQ<U!#Nv,<U!#Nv-<V!$CZ8oO2S<WO2S<X!sv$!'Q&+fEO2S<Y!tJ3Y!tJ3YO2S<ZQ<Y!tJ/Y!tJ0Z!tJ4!t/$FO2S<[O2S<\!tJ/fG!~u&!'2|-<]O2S<^!t\3^!t\3^O2S<_Q<^!t\/^!t\0_!t\5fH!tA&!&5F,S<`O2S<aO2S<b!v:2!sT&!-Kc-<cO2S<d!to3d!to3dO2S<eQ<d!to/d!to0e!vM8!tB&:!tB/fO2S<gO2S<hQ!#S|-?!$Hf02@O!#Sy3AO2S<i!$Hs?2B!$HsG2BO2S<j!$Hv1;oQ!#I2&N!#I2'>fNfF!#D-&i2z!'Qa$8!s6$zi2{!s6%!%ln${i2|2z!,r]$|i2}2H!s2%}i2~2z!'R=$~i302H!s2$30i312z5!s2$1i322H!s2%2!#E24i337Hsplit0!sI$3!#EC52!#?;'!#>P40!#>P&4!#>P-kQ<2Q<4!#>+%kQ1b!s7$3O2S<!$n]+f>!#>0$m!xn$;|O3!#<l?!#=a%!#Gs-<nO5S<!+9\+iQ<oO3S<peS<qQ<!#a]0!#`j'!s{%L!u+%5S<r!sf+kQ<rO3S<seS<tQ<s!#`e5!+]}-2S<u!sb+]Q<uO3S<veS<wQ<v!#=y;!#?r/xO2S<yO1S<z!#=y+BQ!s>%{O1S<!#v2+f!yt$}O1S<~O2S=0!#=y2yO!#=y-{!#=y+!-B_$3S=1!#=yCzQ6PQ<y!#=yLyQ<y!#7i&yO2O<Q=0!#=y&{O1S=2!s1$}O1S=3!#=yM|Q=2!tRK{Q<!$lQ&<{!#=y$~Q=3!seK}Q<!&[R&!vI$!#=y$7O4S=4Q=1!#=|4nO2S=5Q15fn!#=|%<UO1S=6O1S=7O2S=8!#5$$!sK'<V!yE$=9Q9@Q=5Q=8!sA+!#=g1!sn$:O1S=;!#=g$=5Q=5!#=g%=!%b2$!s1%Q=5!#=gEnfn!#=g%nO2Q=7Q=;!#=gQ=6Q=:!viK!s%$!vi&U!#=g,]O4S=<Q=9!#92%<WO2S==!#8p0!#e[+<XQ<!#eP-<!#eP/<!'f$+S=>!#=[/pO2S=?O2S=@Q!#:G'<[O2S=A!t;1!&oe+<\Q<!&of,Q<!&og/<\!t;-B!#=L/GO2S=CO2S=D!t;-aO2S=!%b$0<a!su,bQ<a!t;/a!t;0b!t;-F!#='+IQ<cO2S=!t@$H!t;-gO2S=I!t;1!+'N'Q<hQ<g!t;/g!t;0h!t;-J!#<O5!-aU,S=K!sN%!z&$!#<L'@O2S=M!#<O/AO!#<O&!#;O/000S=N!#<E2C!#i@3=O!#<H8!+II0!sP$P!zJ&!#\~>!%@{A!#i,+aQ3b!#hoOS=!$J@&!#8N$!$Xx$YQ;a!#hQ2S=Rf0p+02?fOO!++b-z!s+${!s+$|!s+$}!s+$!tH$3!#=#$1p!#=P9p!#=E9!t]&?!#Si$Q<7!%@M$!}o%b!xH&!&/V-=SQ1Gf@Q=SO2S=TO2S=U!uM+!#>153!#>1&7O2O1S=V!#>4%=WQ<AQ<E!#>4$=Wf0Q<GO!#T{%Q!#T{%5!#XU/=X!#T~'1f@!$+4$!tD:2!tD'6!#?O,=YQ=SQ1ZQ=TO1S=Z!tI&Yf@!#;{+!za$[O1S=\!t['P!t[&4!#^@9g02Z0S=!'HM%25!vK/^O1S=_!#z[,!$t|&26O1!#z=77p!#^d%!%:G%Q=^O5S=`O2S=!$'E&kQ=`O3S=beS=cQ=b!sg08!w<$!sl'1N!t;%5S=dO2S=e!si&mQ=dO3S=feS=gQ=f!#@J4!#V[/=hO2S=iO2S=!+g}$0f_Q=iO3S=keS=lQ=k!#@P;!&5-,S=mO2S=nO1S=o!#@P+DQ!s>%pO1S=!%-Y+fDO2S=rO1S=sO2S=tO3S=u!xb&!#4-$=nO2S=v!#@V+=pO2S=w!s4'rO2S=xO2S=yO3S=z!#@_B=oQ6PQ=n!#@_K=nQ=!#;y%!t[$O<S={Q=t!#@b%!uI%|!s1$!u?$}!#@bL=qQ=|!tUKpQ=!y^'=p!tU%~Q=sQ=}!shKrQ=r!sh'r!sh$>0OBO<f9O4S>1Q=z!#@h4pO2S>2Q15fp!#@h%=?O1S>3O1S>4O2S>5O2S>6Q14Q!sN'=@O2S>7O2S>8Q9@Q>2Q>5!sD+!#@n0!st%9O1S>:!#@n$>2Q>2!#@n%>2O2S>;!#@q%!s@$!#@qEpf!vG&!u4%<Q>4Q>:!#@tQ>3Q>9!vxK?Q=!$g`&=?!vx%=!#@w%_O4S>>Q>8!#Wc/qO2S>?O2S>@!#=B/>!#aV'!{F&!sK%AQ>?!#=M,>?!#=M->A!#=M+>B!#A4/rO2S>CO2S>!#?w,!}0%HO2S>EO2S>F!tP1E!tP3!sK$GQ>!'Q'->E!tP0G!tP-H!#AI/IO2S>!s'$J!tP/fJQ<fO2S>KO2S>L!tP1K!tP3!sK$MQ>K!tP/K!tP0M!tP-N!#A^+KQ=!sc$OO2S>P!uz2!#4l%!&M[,S>QO2S>RO2S>S!tc1R!tc3!sK$TQ>R!tc/R!tc0T!tc-U!#B-5=!tH/VO2S>WO2S>XQ!#B1-BO2S>!++{/2CO!#WZ3!+bx0000S>!+,,22E!#B;3>!+,,82!xa$\!#B>1>]Q1!'7>\!#B5$8R!$ew$5?!#|',!&<sD!#>B&8!,'Z,!$7c$!&<Z$!u&%!'7X-!#B%}Q=_p+02!$F?+!#>W'!&\G,S>^!#@,&3Q;dQ6SQ;eg02ZNS>_Q;fp!#`S0O1S>`O1S>aQ>aQ;e!sE$O1Q!$'>B!sr+!&nL-!'_]&!$'6&!$&z3>`!t-$!$&|:!#85$^O1S>bO1S>cg02ZoQ=^Q!#?r$!#?5$!#>Q$!#9,$!#57$>@Q>BQ!#3q$>FQ>HQ!~S%>LQ>NQ!}5%>SQ>UQ!{I%>YQ>ZQ>[Q>]p!&JDZ!%ho<38!#~^P8R!#~SN!#~M'4Q8zf!+F0+8!-3P6!&:x'2EQ1<!#`~$E!~_$!$3B/!zrx!#`<&6SQ>c!#HC+!'?q0Q>!x\$dO1S>e!#FH%10Q:<fS!%KX+O3Q!,iS/1!sF$!#CR$!{52S>fO1Q;!'8|$!#G&01bfR!si1RQ>d!sR&S>!#Qb+!s@%!,J4+3Q>gO3e!#H'+f0O!#cq$!#G[%Q=XQ!,qM/!t+$QQ>b!tX+!#Gm?Q>^O5S>h!tP'flQ>hO3S>ieQ>i!sa09p!#yQ%!sf$1O!}e%5S>!&\d+nQ>jO3S>keQ>k!#HJ/<:O2S>l!sP+`Q>lO3S>meQ>m!#H2;!#K;->nO2S>oO1S>p!#H2+EQ!s>%qO1S>rQ1ZQ<YO1S>sO2S>t!#aR1>oO!#aR,>qO2Q<ZO2O3S>u!#GiB>pQ6PQ>o!#GiK>oQ>o!uz&>oO2O<Q>!#Gf&!t}%vQ6P!t}&w!#GfL>rQ>v!tRKqQ>q!tR'q!tR%sQ>w!#]_JYQ<Y!#]_&Y!#aJ':O4Q>u!#G]4qO2S>xQ15fq!#G]%>?O1S>yO1S>zO2S>{!#>s$!sK'>A!#>e$|Q9@Q>xQ>{!sA+!#GW0!sn%}O1S>~!#GW%xQ>x!#GW&x!ym$!s1%Q>x!#GTEqf!v5&fqO2Q>zQ>~!#GQRyQ>!#KKJ>?Q>!#GQ&>?!#aG,`O4Q>|!#B}%>CO!#s30!s7%!#B4$DQ>C!#BR-C!#BR/DQ!#ws7sO2S?0O2S?1Q!#D4'>I!t53I!so,JQ>I!t5/I!t50JQ!#w^7!,K=%!t/+O!t/3!'wO'Q>PQ>O!t//O!t/0P!t/5fLQ>Q!t/2!+Ko2>!#db+>XQ>!#db->!#db/>!+Kd>2>!#3t,?2O!%@'12C!#vC1DO!#Eg&!#Dd/!#v65F!#v6HF!#`l2p!%xS7!&DY18P!&-J&s!&,@&1!+Ca0!&E33~!&E$+!sX&2!sX2!&X=I!&+v%6!s<05<!'=c/6!&,e/2!sa@6y!sa=!'+%;!si2{!tL>6!sa;!s6+5>O!,$mg!+9j';!ye%3!#e<+!'?t+9Q73O1!sG%4!+C?/73O1S?5!sA%6!&%dh!-V|+!tO'!t/'7!#Kc$?!t5h?7!ua,?6!$Dp%?4Q2o!$Qs/!t0B!&{B;!'=O0!#iPEo!&'M1!&'Cc!'<d@Q1bf5f4!&%e+Q1bf1f4O2f3!$j>'5Q1bf6Q!'$:$!$bm%!#<;14O2f9O2Q8~!#3`-!s+2!&%uH!#HX+F!%2T$b!#D\0b!#FM+!+[X-!#FJ$!#hQ2!+kf&2!+1O+9S?8f!,P7+f!,P6%!t%'!#51$!#h3,!t7%20Q?8!#6x%!+l%-?!$jR%fRQ?9!sp%f@fAfIp+02>O;p!#JZ~12]i343Hbs!sE$4i352Ht!s2$!'#C$a!s2,35!xO&!$I94!$EZ$5Q1=O3e!sX<!$Jy11ZQ;cO!%q0&!yP$!y$$;t!$h7+!yB$S?:!$H@'1!$H@'S?;Q1jQ!,RU'!$,q&2!$,q'!,R^0!#mh&4!#mh'f!$&&&jf1Q4jO3i361!yw$36!,Lv'!$FB&3!$FB'S?<Q2{O3g02[!tK'2{!,C6%2\2Q10Q=Vi371qpB0137!#p0$f4O4!u[,<xf!+pk-<xQ3[Q<|!y$%!ul$!#;t&!zJ-5!zJ'9!zJ'37S?>!$k+$!|3-c!t3,!$ac$f5Q!s{,?>f6O1!zN$>Q;!-By%fCQ;rO2S??O1S?@O3S?A!#={169!v-,3f5!#rm'!w%$!uN'=m!uN0=mQ3[Q=q!uN%B!x<%C!uQ&!uN+6!xE':!$No$!uA6=mf7O2S?D!+{0$!sq%Q!+s[$2!uD%!vH/7!vH';!vH,Q>nQ>rO3!uM1!~0$0f0Q2{!$P3$!zE+r!u@0;rQ3[Q?@O1S?EO2S?F!wk-!wh-1!wh-!u@8;r!'J`$Ef6Q!sk,5uQ2{!u>56!u>':!u>-=mQ=q!u>3!%-/$?CQ64Q!+uk$!v#&2!v#0!'H8'!%vQ$c!#xr%?!%i[$4Q!w#'!x&$!%|-$O!%RT5!#R{3Q>fO5S?!%b{+mQ?GO3S?HeS?IQ?H!sd0:p!$7Q&!&&<$p+028O5S?J!sf+oQ?JO3S?KeS?LQ?K!#Sd0nO2S?!%dq+aQ?MO3S?NeS?OQ?NQ6C!|y-]!|y1!&w/&<^O1S?PO1S?QO2S?R!x?79!x?'=!x?5S?S!t1,:O2S?TQ1Ef:Q?RO2S?UO2S?!#Fs$!#8;$!xK3:!xK'>!xK-<`!tj$aO1S?WO3O2S?X!tC%S?Y!}@&!tF%!t<'!uJ%<_!wr%Q!sU'!s['Zg02]VS?[Q!t}+!#9{$!#cO-?\f9O2S?]Q!/,V$bQ?!-nd$!~z$FQ?\O2S?!vO$_O1S?`O2S?aO2S?bO2S?c!u\>9!u\'=!u\/]Q?P!uT%d!uK+!&CM$f1f1!}Q-!'|\&?e!uj$!to0!#S;0!tm%fO1S?gO2S?hO2S?iO2S?j!tm>8!tm'<!tm-?\Q?_!tm%kO2Q6MQ?SO1Q?[Q?cQ?kQ?jQ?kQ9@Q?]Q?b!s+$i!sL$]O1!#T7,E!#SU/!#i\$0Q6MQ6`!#?1%!uT+lf9f!&$h%f9O2Q?aQ?hQ7sQ1!#BW4b!#TT9!s1/!/9u$!%|E%g02^!%-<$!s1$c!#C%$0O2O4O2i381m!un$!+Y9$pS?m!uw$\!}%&?\O2Q?`Q?!%YXR?_Q?!%YXJ?^Q?^!t?'^!#V1%BO<O6Q9C!w9$k!#XL%!wX$!#XL$!s=$O3eO3O6!&qU%?nQ?Z!#_F5<]O2S?oO1S?pQ1YQ?PQ1ZQ=CO1S?qO2S?r!#^z1?!#^z%<_Q=DO2O3S?s!#^rB?p!zF$!#^rL?oQ?!#^r&?!#^r$?r!#^r%!#4M$tQ6P!tu&u!#^rL?PQ?t!#^3J^Q<!w@'<!w@$S?vQ?qQ?u!#{`JCQ=C!sh&=C!#^u'<O4S?wQ?s!#^x4sO2S?xQ15fs!#3l%?0O1S?yO1S?zO2S?!#^x%!sK'?!$G`$?|!}'$xQ?{!sA+!~c2!sn$}O1S?!#^x%?xQ?!#^x&?!#^x+!s=$!#^xEsf!$IG%fsO2Q?zQ?!#^xR?yQ?!#^xJ?0Q?!&/2&?!&/2-bO4S@0Q?|!$#H/tO2S@1O2S@!#[g0@!,Fj'!{4&!sK%3Q@1!#[r,@1!#[r-@3!#zg+@4!#_>/uO2S@5O2S@6Q1!$#H0KO2S@7O2S@8!tP1!&0b2!sK%9Q@!&0b-@!&0b/@9!tP-:!#_Y/LO2S@;O2S@<!tP/fMQ>VO2S@=O2S@>!tP1=!tP3!sK$?Q@=!tP/=!tP0?!tP-@!#_z+NQ?!s9$AO2S@B!uz2!#<=%?!#<=,@CO2S@DO2S@!$CZ0@D!tc3!sK$FQ@D!tc/D!tc0!&~\,@G!#`V5!,@>0@HO2S@!'ke$Q!#~%,@J!#`\/FO!$#E3GO!$#E2@K!#`i2H!$#E3@L!#`l8!tU$M!$#E1@!/,c&!#xV5!%+g-!#XtO3W!$x`DrQ!+om'O7S@!'6D,!sz_!$D5%V!%-?,V!#[<,O7S@P!#YxN!v;,!xw%2!/Ic$@QQ1E!$y5$!y:%3ZQ!/O\&3YQ1Gf3Q3Y!#D-$!#z85!%-M+TfGp+02D!$\3+!s+$!#VVei393HP!sQ%!$\n$!$&30?EQ3dQ??Q!#J'$!#II$!#Hz$!#=I$!#8x$!#59$@2Q@4Q!#3s$@8Q@:Q!~U%@>Q@@Q!}7%@EQ@GQ!{N%@JQ@KQ@LQ@N!$^v-T!$^v'DfTfL!uisp!ub:O2O!,Sm$!#EI'?A!+'z0!#Ln3!#\|%!$'f-5S@!+eI+nQ@RO3S@SeS@TQ@S!ss0;p!$]>&5p!%~@%29O5S@!$i]'fpQ@UO3S@VeS@WQ@V!#Mc/!tJ%!$B}-@XO2S@!$hx'fbQ@YO3S@ZeS@[Q@Z!#Mu0`!#Mu0`Q3[Q?W!so%\!#Mj6:!#Mj&>!#Mj5@]!s~,;O2S@^Q1Ef;Q!sq-!#I?8;!#I?&?!#K--cQ1ZQ=GO1O3O2S@_!#55-Q!t:%!t0'!u3%<b!#M^%!sR1S@`Q?[Q@]Q?Y!s+$!#KU$!#NA/!#=g,?tO1S@aO2S@bO2S@cO2S@dQ?d!#Jl$@]!#Jl%VQ?dQ!s?$Q9@Q?TQ?UQ?TQ@cQ6MQ?T!#Jl??lf:f:!#@'%:O2Q?RQ@b!#JR_?mQ<]Q<]!#D=&]O2Q?QQ@a!#A%RPQ?tQ?v!#I:/!u\$!#Bf%!$lE$!s1%Q?d!#I:+4O4Q@`!#I76`O2S@eO1S@fQ1YQ?WQ1ZQ>EO1S@gO2S@h!#I71@eO2S@i!wb$bQ>GO2O3S@j!#I:B@fQ6PQ@e!#I:K@eQ@!%:M&@eO2O<Q@h!#I:&aO1S@kQ6P!tx&l!#I:MWQ@k!#I:JaQ<!&$-&<a!tR%gQ@l!#}FJEQ>!&??&>E!#I7'=O4Q@j!#I44tO2S@mQ15ft!#I4%@1O1S@nO1S@oO2S@p!#:E$!sK'@!#@K%qQ9@Q@mQ@p!sA+!#I40!sn%rO1S@s!#I4$@mQ@m!yL&@m!yL+!s=$!#I4Etft!|/&tO2Q@oQ@s!{1R@nQ@r!xyK1Q@!+C%&@1!#I4,cO4Q@q!#Dc%@5O!#H|1!'I''Q@6Q@5!#D8-5!#D8/6Q!$%-7vO!#~n/@;!t/3!%-6'Q@<Q@;!t//;!t/0<!#~n7!/\_$!t/-A!t/3A!si,BQ@A!t//A!t/0B!t/5fOQ@C!t/2H!t/3!%Rd'Q@IQ@H!t//H!t/0IQ!$%$=!+K//O!$$}0F!$$}1GO!#GG&!#FD/!$$}5I!$$}H!+j<0!$$}+!%M#9!#}?/1!s6;!s+$2^!'Xp-!s2/!$#,&!s6'!#}{_!+8}$?4!#{|g4!#zK/!&Vc+!#zRJ!#z4&8z!#@3%!,pA%3!wp/!#G',Jf0Q5S!#>s2!,YU&2KO!+s;12!+pk-@!&&<$GfUQ@t!#wJ%AfI!#E$~!#E$-!s+$ai3:2HP!sJ$:!s+%!#k`$3!$d-$jQ?<Q4j!$@N%jQ4j!sE'n01!,d4$20100!$I;&3!$AN$!zq%!,yQ,?:!su';!su$!vh-9!&Xm-p!,6B&:}p!#x]&!%;J+IfCO5S@uf=Q;zO3S@vO2!%=},f!%n:/25O!%ga+!$BL$!$}Y$!%f-%6O!%f-&6O1fDO6S@wQ<!0CC,<2O2O1S@x!#Cl$yO1S@!tD${!uN$!&Zu524!tA/!u3-!tA&5!tA+!#u?$1IO6Q;t!tA,;!xv$S@|O3S@}O2S@~O1SA0!uY+!t<%f0!vA,!uO-p+01JfDO5SA1f>Q<mO3SA!u;$Q@z!$G3%8!u+0@~Q@vO2SA3!ve%!uQ&?!%BJ%!uN01bQ@}!sU&4O2!w</@y!$j[&Q!&ku$20Q@uQ;tQ!u@$A5Q@vQ1SQ6SQ;{Q6!$I[&20QA1Q<!#{y$A!$H}+!$m8'!sm+!%Dz&@uQ!%Dg'!tO/!sc+!&G`&;x!vQ-b!t8+Q<4O3SA6!s7&1b!tL%2Q!%+$%!sn-!#L{-3p!%ho/IQ=hO5SA!#\|'fgQA7O3SA8eSA9QA8!sd0!%CO2!y2$O5SA!'2'+iQA:O3SA;eSA<QA;!#Ma4!%X&0SA!#:;'f[QA=O3SA>eSA?QA>!#Fe5=SO2SA@O1SAAQ1YQ=ZQ=\O2SAB!#F]1A!-nz%!s4%=T!#;6'=[O!%'>$AC!#FjBAAQ6PQA@!#FjKA@QA!+UP&A@O2O<QAB!#Fj%=TO1SAD!s1$[O1SAE!$iZMZQAD!#h<JTQ=T!tR&=T!tR$=\QAE!seK[Q=!&Lh&!vI$!#Fj$5O4SAFQAC!#Fm4lO2SAGQ15fl!#Fm%!#BT$!s>$HO1SAIO1SAJO2SAK!#?}$!sU'!wq&!-iJ%SALQ9@QAGQAK!sI+!#G#0!sv%MO1SAN!#G#$AGQAG!#G#%A!#|M$!s1%QAG!#G#Elfl!#G#%lO2QAJQAN!#G#QAIQAM!y6KHQA!#~$&!ul$!#G#&[O4SAOQAL!#Cg%<MO2SAP!#Cj/<!#}f'Q<QQ<M!#Cj,<M!#Cj-<Q!#d?+AQQ<VQ!#Dg'=rO2SAR!s~0=!%6i'Q=xQ=r!s~-=r!s~/=x!s~-SQ<Z!s~,?^O2SAT!s~0?!%A32!sK%UQ?!%A3-?!%A3/AU!t1-VQ<_!t1,@eO2SAW!#Fu0!+4^'Q@iQ@e!#Fu-e!#Fu/i!s~-XQ<eQ!#FY->O2SA!$gD0?O!#f}3@O!#f}2A!$gD3A!#f}3A!$gD0<!,;`1SA\Q=QQ!%$[&=fMO!%$[~!%$[-=Q!%Ws$;xO!+vS%!-}[$!#9c0!#=1$4p!%==/KfEO5SA]Q<6Q<8O3SA^Q20QA]f0Q!%V&%!s5%?!s5%!#:$&;d!xS$6!#E=%1=!vI%!%@#'1=g02_GSA_QA1!sH5!s8$!{W%6f0O2SA`!#_>+6Q3[Q<8!#L&'!%YZ'=ZO1!s`-A!+3-$!#gE%<A!$1;0SAaf0Q=TQ3d!#6E+!%@98Q@XO5SAb!y{'fjQAbO3SAceSAdQAc!sd0!%$?2p+025O5SA!+<a+lQAeO3SAfeSAgQA!%#S60!#<%0!$_M+^QAhO3SAieSAjQAi!#7M+;rf4O2SAkQ1Ef4Q?FO2SAl!|6%!s;'!$6~$!}\&!/&3'SAmQ9@QAkQAl!sQ2!#7<0??O1SAnO1SAoO2SAp!#`T$AkO1SAq!#`1@4f4!#7#%!tt$rQ?FQAp!#`4b;rQ;!$}=&;rO2SAsQ?EQAo!#`7R@QAn!#z:J?Q?!#BK&??!$'%-f3O4QAm!$lVj!#l2-Q!#l2'AfQ!#N0ti3;3Hp!sQ%!$GP$!$j65!#8y$Sf1O2SAtQ1Ef1Q=U!};$!&6h$4j!$DU&!{4$!-3n&K!&=Z$!$;,%f3O1O2Q1GQ5ZfH!s9/!&-p$N!s9-!~A&1!0A/&0!$pc|!yA,!#w6>!#Ty>!+fI%o!s/'h!,i%+!%|o%3!#UB1!%|w[KQ1=Q1Kf0Q;q!v@-!#u@4!vr&]p+02BfB!w,&fW!s6/!wc%C!s9-!$pw~!$pw$!y;/Q4j!y</!$m{$!,$l&!y<$G!s9/!uH%M!s9-!y<-e!$Ke'!$C5%6O2SAuf4f2Q=a!yQ$e!yQ$j!%6a%=uQ!%4uG=vQ!%47$=y!%3wNwQ!%3>%xQ!%2]+!%2Z%>6Q!%1i1>7!%1J+>;!%10F!%0~$=@Q!%0~S=@Q!%0E-!|L~!|L,!#^^8@!+8i+@O!#^2%yf0f2Q2|Q2}!#5A%!#~pN!#~f%Q1bQ2<Q1Gf2Q2<!y>,!#~v'!-C[$!#~f=QfB!#6q$@!#]yv!%[0;!#Bj$!#Tv'!#Z5$MfGf2O6SAv!{P%!s\$!#]F$!#]L%O5g02`e!#BD%!su,A!#jM$!#WK&=Q!#3O+!#Z6/5p!#@I/LfFO5SAwf@Q=\O3SAxO2QAx!#Ck'!%['$!%ZI$!%Yk$!%T_$!%Px$==Q=>Q!%Oo$=AQ=BQ!%Nf$=EQ=FQ!%M]$=IQ=JQ!%LD$=MQ=NQ=OQ!%Jx$!%/``2o!&nc$!%/`Y!-<^$!%/Z-!vC,D!y#$p+02@p+01[fUO5fO!#W_'fO!#dE$!%0-~!%0-%A^f0O6i3<3Hz!sj%<Q<l!$~#,;}Q3dQ;xQ!#[#$!#ZE$!#Yg$!#U9$!#Q@$APQ!#PL'ARQ!#OX'ATQ!#NY'AWQ!#Me'AYQAZQA[QA\!#@0-M!#@0'=fMfE!|?~!|?/!#_V+{O3Q<1!#_d'!%}#&@|f2O6O!&Zw&@vQA5!{r+!#_K'@xO3SAy!xt0!#dD'!#M',!#dD%7!#dD'7!#dD$KO6SAzQ<!&RR,<6O2O1SA{!,n7$!suLfEO6SA|Q<6QA{O3SA}!}$+!&%t-1b!tlNf0O7!#OH;f0O6!#M,%cSA~!v,'!v&+f0Q!tR-A_QA~Q!#hF$@!#c9$4Q!#N^3A{!#N^4AAO1QAaf0QA@Q3dQA@Q!#MU$!#Ls$!#L=-!#KK0!#\[%!#h=$rO2SB0O1SB1O1SB2O2SB3O2SB4!#LY<B!#Oa%O2SB5!#LY%B4!#LY?!t1%6O1SB7O2SB8O2Q!#LQFArQB3QB8!#LGhAsQB2QB7!#=uQB1QB6!#L<IB0QB!$GP&B0!#L<3B5!#H/k!,ov+2A!&{i$20!#E@v!#L/>!#K}&1bQ=S!#f9$2O2QAu!$iy53!$hz&7!$iy85!$f:&9!$iy,!xR%K!-YC%!#FT+7p+026!,?u$SB9Q1b!#FG%Q!s?0:g02bGSB;!~%&=!~%+=!#FN%!sP$3SB!#@^%!t:1B9!#GX%K!s|0=QB:!#A5+!sW3bQB=Q!sv'O3i3=2ElpB113=!$l+14!$lc&8O2SB>!/:,$!$<7$!$;U$!$:t$!$?ij!|H/!#~[>!,>R$!#~5,5>O4SB?!#>pN!#Nr$3U!#N{+!0M''!#N{$SB@O3!sM6!$F0%2!&@8$3SBA!#OO&!sy;72!sy+B!&MlU!s+$[Q!#3]/!z7-!$=l&1Kf0!$]6$!#5O%C!xj%!sF1Gf3!0fD$SBD!y4'!sh3!+uy%SBEO!&N]7!s+$[f0Q5ZfZp+02EfEO1O2Q!{++!,RH'2L!yV%!sH%3!{i&`!s[/!|=%F!s9-O4SB!#3#$!#QG~!#QG%!}s&!$m[$!}t+!$DD$!,RJ$SBG!}t,P!s?0H!ui,<!ui+!'yX$!sK&3SBI!vk%J!}A'!t9+BG!}s&J!s{0KQBH!sY%L!}v,!s[0bQBKQ!s~'MO2O3epB013!&p6$jQB>!$%F$!}`~!}`>!}>W2oQ!|}-2oQ!|d32oQ!|Kx=Q!|6+=Q!{y-=Q!{dAQ!z`~!z`:4jO1Q!y]-!s6%!y:/!s8%!y#/!$/$%1020101!$/$'=!t0$!#Fy-!{\,!#Q7$!{<&9!{<+9!#E0$Mf2O7QAvO2!sZIfGf2O7!#Qt9Q!#HC-!$-|Ap+01JO6SBN!#I5'BOQAyO2g02cfQBN!#IP+4O6QA2!#MC$>4Hex!%&w$>!#R}&4Q!$/#JfC!$-|$@|O3SBP!%LR'!$14'O!#t7&!$1F+!sB,3!sB06!sB+6!sB/!uy-!#T>,!t[&8!t[+8!uy%LO6SBQQ=SQAAO3QAx!#K/-!sfBfFO6!s`'!%Y-$10Q;g!tc&8O1Q;g!ss,!x{GO6!&]+$!%oR/BRQ;e!&]J%BRO2O1SBS!$/B$!#X6:O5fA!s[+fA!#SX%2SBTO2SBUQBU!tv1!tsKfGO6QBRQBSO3SBVO2!%ZG%1!#[D$Y!~s+!s5%f0!ux07p!#i:'!t'&:!t'+:!ux%N!ux+!&3--BW!ux-W!uD%!uu,!s}-!si$fHO5fB!uu,B!uu'!%\W+!ur-O1SBXQB!'Qw&!u@+BXO2!%\w'10QBXQBTQBV!%\u$i3?2H0!~r$?!s{$!%]%,!%]3,A3g02eG!$5h,!$5e$!'[,+A3Q!$60/BP!%9w/Q!$:8/BO!$3v$2Q@y!z/+1PQ;g!uI,!%/x%Az!&cf%!&QM-BY!vf-Y!y`%Z!#y{/!vS+?!yJ,[O1SB\QB\!t9&!t61|QBYQ!sl%SB]!%a;'10i3@1vpB113@!y,03@!y,%!sp+!$Y9%BQ!xh&!%}t-B^!u$-^!tb'!tG$wf@!t},@!xR41PQ1P!xC03@Q!+5U%!xC+1PQB[QB]!%b::PQ1bQA0Q!$>s$g02ej!$;F&O6p+01Gf{O6fBf!y%$A7HnoleafpB213Ai3B5Hlow!#:M$Bi3C6!&?R$!s6$Ci3D4Hlo2!s4$Di3E5Hbal!s5%Ei3F3Hh'!s3$Fft!/VC'o!s'$O2Q!/V>$o!/V>0!'%=\!'/n+@Q;0O2SB!sJ&!vM$9Q!'%3,;;!/VJ%B_O1Q4g!s[,O6Q;1Q4hf<Q:~!#P?$O!sL&i!sL/i3G4Hol!$DC$Gi3H4Hfc3!s4$Hi3I5Hinv!sC%If!-$@$3i3J6qa_invi3K5qa_fci3L5qa_oln=0!s#/1!s'%13113J13K13Li3M5Hacc!s{%!-Le$v!%#_$!/'#'1!0D2$=!$,g&w!s+$!/%k$!#ZY$2!sX-129!sX'@12?!&q3$!yL$x!s+$!$Gb$wi3N3Hq!xo%Ni3O4Hfc!xP%Oi3P5Hol1!#@=$Pi3Q4Hto!y2%Q!sd$Ri3R5Hsum!u,%Ri3S3Hz!s3%S!u47!uv%!{+%i3T4Hnn!sT%T!sT+1!sT3i3U1!%AQ$Ui3V5Hfuel!s5$Vi3W4Hbnd!s4$Wi3X1K!s1$XfZfHO6!,~p%ZO!/py-!#di'i3Y4HVl!%Ay$Yi3Z5Hov!s5&Zi3[4Hb!s4&[i3\3Hz!#A~$\i3]5Hblc!s5%]i3^5Hrng!s5%^i3_3HV!s3%_!t7$X!t=%!uj$X!#B{8!sJ&0i3`1W!sa$`i3a1V!s1$ai3b3HV!#7p$bi3c3HW!s3%c!w$Ed3Hb!yc$3d!sSEe3Hov!sS$e!sSEf3Hzk!sS$f!x%=!w0'g4Hsl!$h6$gi3h4Ho!s4&hi3i3Hfc!s3$ii3j4Hfin!s4$j!1z:$f0O4i3k6p!|i&l5p!|i%m5pa_oli3n5pa_slnA0!s#3!t]'4113k13l13m13!-#q$U!s+$!&5p$!-2V$:!s+$!%1N$!#6f$5!|\=!sF$9!sF99!sFf!}d-!/M%$!}d%Ui3o5Hacc!}f%oi3p!zJ$!s5%pi3q4!s4+qfCf!/g8&1CfIfJO2f8O6Q1B!s3&9O6Q1AfIO1f:O6Q1@!s1$;O6Q1?fJ!0Ch&!'Fm+g02gMf!+A[$B`O!'FR+fI!#7n&fG!143&JO1Q1`!s,%BQB`fJ!'?{%f!%NO-Ba!#fu+Ba!#;h+!#?F+QQ!t9$!/ym-J!tI,Q!1V='5!1V=6!us$!1V5,Q1QfI!'E[:ei3r5Hro!#58%ri3s4Hwl!s4%si3t4Hslu!zZ$ti3u4Ho!s4&ui3v2HK!s2$vi3w3Hh!#5'$wi3x4Ece!{7%xi3y6Hblout!s6$yi3z3Em!{b%zi3{3Etf!s3${i3|3Eh!%8x$|i3}3Ehp!s3$}i3~2E!~0%~i404Hm!#fm$40i412H!s@$41i423Hp!}U$42i435hlen!}$$43i443nd!t7$44i455hmax!s5%5i463h!+pC$46i472!t_%47i482t!sg%8i491!t6%9i4:5maxc!s@%:i4;5elems!s5$;i4<2s!sA%<i4=1!t^%=o").
Qed.



(** ** [bt_force2]'s counters, and the [build_tree]-level composition *)

Definition f2_ol (r : Tree * zarr * zarr * Z * Z * Z * Z) : Z :=
  match r with (_, _, _, _, _, ol, _) => ol end.
Definition f2_sl (r : Tree * zarr * zarr * Z * Z * Z * Z) : Z :=
  match r with (_, _, _, _, _, _, sl) => sl end.

Lemma u64_sub_l : forall a b, u64 (u64 a - b) = u64 (a - b).
Proof.
  intros a b. unfold u64.
  rewrite Zminus_mod_idemp_l. reflexivity.
Qed.

(** The forced trips decrement [opt_len] once each; [static_len] loses the
    forced nodes' static lengths (untouched when there is no static tree). *)
Lemma bt_force2_account : forall stree t hp dep hlen maxc ol sl,
  0 <= hlen ->
  (hlen >= 2
   /\ f2_ol (bt_force2 3%nat stree t hp dep hlen maxc ol sl) = ol
   /\ f2_sl (bt_force2 3%nat stree t hp dep hlen maxc ol sl) = sl)
  \/ (hlen = 1
      /\ f2_ol (bt_force2 3%nat stree t hp dep hlen maxc ol sl)
         = u64 (ol - 1)
      /\ f2_sl (bt_force2 3%nat stree t hp dep hlen maxc ol sl)
         = match stree with
           | None => sl
           | Some st => u64 (sl - t_len st (if Z.ltb maxc 2
                                            then maxc + 1 else 0))
           end)
  \/ (hlen = 0
      /\ f2_ol (bt_force2 3%nat stree t hp dep hlen maxc ol sl)
         = u64 (ol - 2)).
Proof.
  intros stree t hp dep hlen maxc ol sl Hh.
  destruct (Z_le_gt_dec 2 hlen) as [H2|H2].
  { left. split; [lia|].
    cbn [bt_force2].
    replace (Z.leb 2 hlen) with true by (symmetry; apply Z.leb_le; lia).
    split; reflexivity. }
  destruct (Z.eq_dec hlen 1) as [->|H1].
  { right. left. split; [reflexivity|].
    cbn [bt_force2].
    replace (Z.leb 2 1) with false by reflexivity.
    replace (Z.leb 2 (1 + 1)) with true by reflexivity.
    split; [reflexivity|].
    destruct stree as [st|]; reflexivity. }
  assert (H0 : hlen = 0) by lia. subst hlen.
  right. right. split; [reflexivity|].
  cbn [bt_force2].
  replace (Z.leb 2 0) with false by reflexivity.
  replace (Z.leb 2 (0 + 1)) with false by reflexivity.
  replace (Z.leb 2 (0 + 1 + 1)) with true by reflexivity.
  cbn [f2_ol].
  rewrite u64_sub_l. f_equal. lia.
Qed.

Lemma s1_optlen : forall k maxc1 stf ol1 sl1 s,
  ts_optlen (s1_of k maxc1 stf ol1 sl1 s) = ol1.
Proof. reflexivity. Qed.
Lemma s1_statlen : forall k maxc1 stf ol1 sl1 s,
  ts_statlen (s1_of k maxc1 stf ol1 sl1 s) = sl1.
Proof. reflexivity. Qed.
Lemma ol_settree : forall k t s, ts_optlen (set_tree k t s) = ts_optlen s.
Proof. reflexivity. Qed.
Lemma sl_settree : forall k t s, ts_statlen (set_tree k t s) = ts_statlen s.
Proof. reflexivity. Qed.

(** The full [build_tree] accounting: the output counters are the entry
    counters plus the frequency-weighted length sums of the OUTPUT tree,
    minus one [opt_len] tick (and the static length) per forced code. *)
Theorem build_tree_account :
  forall k s t0 hp0 dep0 hlen0 maxc0 t1 hp1 dep1 hlen1 maxc1 ol1 sl1 stf,
  3 <= sd_elems k <= L_CODES ->
  1 <= sd_max_length k <= 15 ->
  4 * (hlen1 - 1) < 2 ^ sd_max_length k ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount s b = 0) ->
  ol1 = u64 ol1 -> sl1 = u64 sl1 ->
  bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems k) (ts_trees s k) (ts_heap s)
          (ts_depth s) 0 (-1) = (t0, hp0, dep0, hlen0, maxc0) ->
  bt_force2 3%nat (sd_stree k) t0 hp0 dep0 hlen0 maxc0
            (ts_optlen s) (ts_statlen s)
    = (t1, hp1, dep1, hlen1, maxc1, ol1, sl1) ->
  bt_loop (Z.to_nat HEAP_SIZE)
          {| b_tree := t1;
             b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1
                                  (hlen1 / 2);
             b_dep := dep1; b_hlen := hlen1; b_hmax := HEAP_SIZE;
             b_node := sd_elems k |}
    = Some stf ->
  ts_optlen (build_tree k s)
  = u64 (ol1
         + wsum (olterm maxc1 t1
                   (zset (b_heap stf) (b_hmax stf - 1) (b_heap stf 1))
                   (sd_extra_base k) (sd_extra k)
                   (ts_trees (build_tree k s) k))
                (b_hmax stf - 1 + 1)
                (Z.to_nat (HEAP_SIZE - (b_hmax stf - 1 + 1))))
  /\ ts_statlen (build_tree k s)
     = match sd_stree k with
       | None => sl1
       | Some st =>
           u64 (sl1
                + wsum (slterm maxc1 t1
                          (zset (b_heap stf) (b_hmax stf - 1) (b_heap stf 1))
                          (sd_extra_base k) (sd_extra k) st)
                       (b_hmax stf - 1 + 1)
                       (Z.to_nat (HEAP_SIZE - (b_hmax stf - 1 + 1))))
       end.
Proof.
  intros k s t0 hp0 dep0 hlen0 maxc0 t1 hp1 dep1 hlen1 maxc1 ol1 sl1 stf
         Hel HM HK Hbl0 Holu Hslu E0 E2 Eloop.
  destruct (build_tree_parked k s t0 hp0 dep0 hlen0 maxc0
              t1 hp1 dep1 hlen1 maxc1 ol1 sl1
              (bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1 (hlen1 / 2))
              stf Hel E0 E2 eq_refl Eloop)
    as [Hpk [Hout1 [Hsz [Hcen Hfr0]]]].
  set (hp3 := zset (b_heap stf) (b_hmax stf - 1) (b_heap stf 1)) in *.
  set (hmaxf := b_hmax stf - 1) in *.
  set (ndf := b_node stf) in *.
  set (M := sd_max_length k) in *.
  pose proof (bp_hmax _ _ _ _ _ _ _ Hpk) as Hhm.
  assert (Hmf0 : 0 <= hmaxf)
    by (unfold HEAP_SIZE in Hhm; unfold L_CODES in Hsz; lia).
  unfold build_tree. cbv zeta.
  rewrite E0. cbv beta match.
  rewrite E2. cbv beta match.
  rewrite Eloop. cbv beta match.
  fold (s1_of k maxc1 stf ol1 sl1 s).
  set (s2 := gen_bitlen k (s1_of k maxc1 stf ol1 sl1 s)) in *.
  rewrite ol_settree, sl_settree, set_tree_same.
  destruct (gen_bitlen_account k (s1_of k maxc1 stf ol1 sl1 s)
              (sd_elems k) maxc1 M t1 (b_tree stf) hp3 hmaxf ndf hlen1
              Hpk HM Hmf0 eq_refl
              (s1_heap k maxc1 stf ol1 sl1 s)
              (s1_heapmax k maxc1 stf ol1 sl1 s)
              (s1_trees k maxc1 stf ol1 sl1 s)
              (s1_maxcode k maxc1 stf ol1 sl1 s)
              ltac:(intros b Hb; rewrite s1_blcount; apply Hbl0; exact Hb)
              Hcen ltac:(lia) HK
              ltac:(rewrite s1_optlen; exact Holu)
              ltac:(rewrite s1_statlen; exact Hslu))
    as [Gol Gsl].
  fold s2 in Gol, Gsl.
  rewrite s1_optlen in Gol. rewrite s1_statlen in Gsl.
  (* the last line writes codes: lengths (hence the sums) are untouched *)
  assert (Hsum_eq : forall tX,
    tX = ts_trees s2 k ->
    wsum (olterm maxc1 t1 hp3 (sd_extra_base k) (sd_extra k)
            (gen_codes (ts_trees s2 k) maxc1 (ts_blcount s2)))
         (hmaxf + 1) (Z.to_nat (HEAP_SIZE - (hmaxf + 1)))
    = wsum (olterm maxc1 t1 hp3 (sd_extra_base k) (sd_extra k)
              (ts_trees s2 k))
           (hmaxf + 1) (Z.to_nat (HEAP_SIZE - (hmaxf + 1)))).
  { intros _ _. apply wsum_ext. intros p Hp.
    unfold olterm. rewrite gen_codes_len. reflexivity. }
  rewrite (Hsum_eq (ts_trees s2 k) eq_refl).
  pose proof (bp_maxc _ _ _ _ _ _ _ Hpk) as Hmcb.
  split.
  - (* Gol's terms read [tf]-frequencies, the statement reads [t1]'s; the
       leaf guard confines both to symbols below [elems], where they agree *)
    rewrite Gol.
    f_equal. f_equal.
    apply wsum_ext. intros p Hp.
    unfold olterm.
    destruct (Z.leb (hp3 p) maxc1) eqn:El; cbn [ind]; [|lia].
    apply Z.leb_le in El.
    rewrite (bp_frq _ _ _ _ _ _ _ Hpk (hp3 p)) by lia.
    reflexivity.
  - rewrite Gsl.
    destruct (sd_stree k) as [st|]; [|reflexivity].
    f_equal. f_equal.
    apply wsum_ext. intros p Hp.
    unfold slterm.
    destruct (Z.leb (hp3 p) maxc1) eqn:El; cbn [ind]; [|lia].
    apply Z.leb_le in El.
    rewrite (bp_frq _ _ _ _ _ _ _ Hpk (hp3 p)) by lia.
    reflexivity.
Qed.

Print Assumptions gen_bitlen_account.
Print Assumptions bt_force2_account.
Print Assumptions build_tree_account.

(** ** [build_bl_tree]'s own bill: the header-cost constant *)

Lemma bbl_optlen : forall s,
  ts_optlen (snd (build_bl_tree s))
  = u64 (ts_optlen (build_tree TK_BL
           (set_tree TK_BL
              (snd (scan_tree (ts_trees (set_tree TK_BL
                     (snd (scan_tree (ts_trees s TK_L) (ts_maxcode s TK_L)
                             (ts_trees s TK_BL)))
                     (set_tree TK_L
                        (fst (scan_tree (ts_trees s TK_L)
                                (ts_maxcode s TK_L) (ts_trees s TK_BL))) s))
                     TK_D)
                 (ts_maxcode s TK_D)
                 (ts_trees (set_tree TK_BL
                     (snd (scan_tree (ts_trees s TK_L) (ts_maxcode s TK_L)
                             (ts_trees s TK_BL)))
                     (set_tree TK_L
                        (fst (scan_tree (ts_trees s TK_L)
                                (ts_maxcode s TK_L) (ts_trees s TK_BL))) s))
                     TK_BL)))
              (set_tree TK_D
                 (fst (scan_tree (ts_trees (set_tree TK_BL
                        (snd (scan_tree (ts_trees s TK_L) (ts_maxcode s TK_L)
                                (ts_trees s TK_BL)))
                        (set_tree TK_L
                           (fst (scan_tree (ts_trees s TK_L)
                                   (ts_maxcode s TK_L) (ts_trees s TK_BL)))
                           s)) TK_D)
                         (ts_maxcode s TK_D)
                         (ts_trees (set_tree TK_BL
                        (snd (scan_tree (ts_trees s TK_L) (ts_maxcode s TK_L)
                                (ts_trees s TK_BL)))
                        (set_tree TK_L
                           (fst (scan_tree (ts_trees s TK_L)
                                   (ts_maxcode s TK_L) (ts_trees s TK_BL)))
                           s)) TK_BL)))
                 (set_tree TK_BL
                    (snd (scan_tree (ts_trees s TK_L) (ts_maxcode s TK_L)
                            (ts_trees s TK_BL)))
                    (set_tree TK_L
                       (fst (scan_tree (ts_trees s TK_L) (ts_maxcode s TK_L)
                               (ts_trees s TK_BL))) s)))))
         + 3 * (fst (build_bl_tree s) + 1) + 5 + 5 + 4).
Proof.
  intro s. unfold build_bl_tree. cbv zeta. cbn [snd fst].
  rewrite ol_optlen. reflexivity.
Qed.

Print Assumptions bbl_optlen.
