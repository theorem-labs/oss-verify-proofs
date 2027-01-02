(** * BtPass1 — [gb_pass1] computes dad-chain depths, clamped at [maxlen].

    OWNER: an earlier development run.

    The walk order is the whole trick (and [trees.c]'s own comment): heap
    positions ascend from [heap_max]+1, dads park strictly below their
    children (BtCensus4.bp_ord), and [tr_dl] is a union — so when position
    [h]'s node is visited, its own [dl] slot still holds its DAD (nobody
    visited it before: parked values are distinct), while its dad's [dl]
    slot already holds the dad's final LEN.  The pass therefore computes

        len x = min (len (dad x) + 1, maxlen)

    pointwise, keeps the root at 0, histograms the LEAF lengths into
    [bl_count], and counts in [overflow] exactly the nodes whose dad sits at
    level [maxlen].  Everything downstream (the level equations, the Kraft
    telescope) reads these four pointwise facts off the FINAL tree; no sums
    are carried through the walk except the histogram itself. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  BtWin BtCensus1 BtCensus2 BtCensus3 BtCensus4 GenBitlen.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_BtPass1 () := KReplay.lz_vm "##npI47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Trees4Tree00C!t&q4Base4zarr!uI,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3addK!vE?2!sD=8positive03!tJ>tC!w-w9HEAP_SIZEI;!t,p7BtPass15!s+$8!s+$Inv00!w@82eq!w?>3min!utx5t_le!t%|dad!uc9or!{@{set!t#w3u16!vDx8t_set!wJvBtWin3ind!yk=eqb!sC=sub!~,@1!~,G1!uLx4wsumC!yo19Datatypes4and!uN>le!sC=6to_na!yWs9BtCensus36pcoun!#4vx5tr_dlC!#4r~;pk_hmaxf_l!vB|46bp_or!#9A,!#5{11I!xg;3nat00C4!xK&9micromega;ZifyClasses7rew_iff!xr=of!xr$!#71<ax!t2B5mkrelC!u877iff_sym!t,34Znat5Nat2Z7inj!tp$!t3Dapp!sK68ZifyInst@!u@%_!{;%_eq!tC>9is_nonneg!uo<8max_spec!sH>in!sH$K!}R<list01I!u+5:ZM!u\,!s}$!yk$!#;t3!sr30K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!uC+7!sQ'!zW7!su%5eKind!u^=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!wF8!sI22!sIE1!tbD3Op203!#:0F2K!w-A!t:J5!sm<6option02!x^<8B!v`&!sH6!{m-CZ!sT$Checker_sou!y;?bool00K!sFA1!t@A=!t@0C!|'<4f!zn5!#7G&x!#FD=6eq_dec!s`26Specif7sum!u;%!#6773not!s?86eq_ind!sB88!sB%_r!{_F3!#:p{7bp_root!tSF7!z<I1!wC85False!#5hA1!#7BA!}E7!#7B:2!t|D5Psatz06!sOK4!~k>3Pol!#EL>1Z!#3u7!t68!~d=3nat!sEC1!vBN!#7>F6!#C<~1;pk_distinc!#@d<9mod_small!{msGenBitlenBt_len!#L\%_same'!t:|C!t:0other'!#IL{Bt_dad_setdad!t;%!#:rD4!wQ<4succ!#C18Z2Nat8inj_!sJ=Nat2Z!sJB!sn$2idK!#X@~!#X@+1!#7C8iff_refl!#FgA6mkapp2!sLB3inj!#G3>7Inj_Z_Z!#QGw8wsum_ext!tsB9and_morph!#:i;sym!#=[A2!#<N<leb_gt!sFAle!uyr!xd';!u{$ind_ub!w+x!t/%!#Kl%!t/w7ind_0_1!#LO<eqb!zq%!w%<modulo!#\qv9zset_sam!#eZ<7eqb_neq!yt8:not_!yx%!tmw:!tm$other!wcx?!xl$split_las!#ZC|=!#ZC$_memberK!#ZJv!#lJ$1!#[N{fc".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** Generic helpers *)

Lemma wsum_const1 : forall lo n, wsum (fun _ => 1) lo n = Z.of_nat n.
Proof.
  intros lo n; revert lo.
  induction n as [|k IH]; intro lo; cbn [wsum]; [reflexivity|].
  rewrite IH. lia.
Qed.

Lemma wsum_ind_ub : forall (f : Z -> bool) lo n,
  wsum (fun i => ind (f i)) lo n <= Z.of_nat n.
Proof.
  intros f lo n.
  rewrite <- (wsum_const1 lo n).
  apply wsum_le. intros i _. apply ind_0_1.
Qed.

Lemma if_ltb_min : forall b0 M,
  (if Z.ltb M b0 then M else b0) = Z.min b0 M.
Proof.
  intros b0 M. destruct (Z.ltb M b0) eqn:E.
  - apply Z.ltb_lt in E. rewrite Z.min_r by lia. reflexivity.
  - apply Z.ltb_ge in E. rewrite Z.min_l by lia. reflexivity.
Qed.

Lemma arr_zero_out : forall n i a j,
  (j < i \/ i + Z.of_nat n <= j) -> arr_zero n i a j = a j.
Proof.
  induction n as [|k IH]; intros i a j Hj.
  - reflexivity.
  - rewrite Nat2Z.inj_succ in Hj. cbn [arr_zero].
    rewrite IH by lia.
    apply zset_other. lia.
Qed.

Lemma arr_zero_in : forall n i a j,
  i <= j < i + Z.of_nat n -> arr_zero n i a j = 0.
Proof.
  induction n as [|k IH]; intros i a j Hj.
  - cbn [Z.of_nat] in Hj. lia.
  - rewrite Nat2Z.inj_succ in Hj. cbn [arr_zero].
    destruct (Z.eq_dec j i) as [->|Hne].
    + rewrite arr_zero_out by lia. apply zset_same.
    + apply IH. lia.
Qed.

(** ** The parked package, projected for the walk *)

Section Pass1.

Variables (elems maxc1 M : Z) (t1 tf : Tree) (hp3 : zarr) (hmaxf ndf : Z).
Hypothesis Hpk : BtParked elems maxc1 t1 tf hp3 hmaxf ndf.
Hypothesis HM : 1 <= M <= 15.
Hypothesis Hmf0 : 0 <= hmaxf.
Variables (k base : Z) (extra : zarr) (stree : option Tree).

Let W := Z.to_nat (HEAP_SIZE - hmaxf).

Lemma pk_hmaxf_lt : hmaxf < HEAP_SIZE.
Proof.
  pose proof (bp_hmax _ _ _ _ _ _ _ Hpk) as Hh.
  pose proof (bp_ndf _ _ _ _ _ _ _ Hpk) as Hn.
  unfold HEAP_SIZE in *. lia.
Qed.

Lemma pk_window_hi : hmaxf + Z.of_nat W <= HEAP_SIZE.
Proof.
  pose proof pk_hmaxf_lt as Hlt.
  unfold W. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma pk_distinct : forall p q,
  hmaxf <= p < HEAP_SIZE -> hmaxf <= q < HEAP_SIZE -> p <> q ->
  hp3 p <> hp3 q.
Proof.
  pose proof (bp_cnt _ _ _ _ _ _ _ Hpk) as Hcnt.
  pose proof (bp_maxc _ _ _ _ _ _ _ Hpk) as Hmc.
  intros p q Hp Hq Hne.
  apply (wcount_le1_distinct hp3 hmaxf W).
  - intro x. unfold W. fold (pcount hp3 hmaxf x). rewrite Hcnt.
    apply total_le_1. lia.
  - unfold W. rewrite Z2Nat.id by lia. lia.
  - unfold W. rewrite Z2Nat.id by lia. lia.
  - exact Hne.
Qed.

Lemma pk_member_class : forall p, hmaxf <= p < HEAP_SIZE ->
  (0 <= hp3 p <= maxc1 /\ t_freq t1 (hp3 p) <> 0) \/ (elems <= hp3 p < ndf).
Proof.
  pose proof (bp_cnt _ _ _ _ _ _ _ Hpk) as Hcnt.
  intros p Hp.
  pose proof (pcount_member hp3 hmaxf p Hp) as Hm.
  rewrite Hcnt in Hm.
  destruct (live_b t1 maxc1 (hp3 p)) eqn:El.
  - left. unfold live_b in El.
    apply andb_prop in El as [El1 El2].
    apply andb_prop in El1 as [El1 El3].
    apply Z.leb_le in El1. apply Z.leb_le in El3.
    apply negb_true_iff, Z.eqb_neq in El2.
    auto.
  - right. cbn [ind] in Hm.
    destruct ((elems <=? hp3 p) && (hp3 p <? ndf)) eqn:Ec; [|cbn in Hm; lia].
    apply andb_prop in Ec as [Ec1 Ec2].
    apply Z.leb_le in Ec1. apply Z.ltb_lt in Ec2. auto.
Qed.

(** ** The walk invariant *)

Record Pass1Inv (h : Z) (t : Tree) (blc : zarr) (ov : Z) : Prop :=
mkPass1Inv {
  p1_len  : forall p, hmaxf + 1 <= p < h ->
            t_len t (hp3 p) = Z.min (t_len t (t_dad tf (hp3 p)) + 1) M;
  p1_root : t_len t (ndf - 1) = 0;
  p1_dadk : forall p, h <= p < HEAP_SIZE ->
            t_dad t (hp3 p) = t_dad tf (hp3 p);
  p1_rng  : forall p, hmaxf + 1 <= p < h -> 1 <= t_len t (hp3 p) <= M;
  p1_blc  : forall b, 0 <= b <= 15 ->
            blc b = wsum (fun p => ind ((hp3 p <=? maxc1)
                                        && (Z.eqb (t_len t (hp3 p)) b)))
                         (hmaxf + 1) (Z.to_nat (h - (hmaxf + 1)));
  p1_ov   : ov = wsum (fun p => ind (Z.eqb (t_len t (t_dad tf (hp3 p))) M))
                      (hmaxf + 1) (Z.to_nat (h - (hmaxf + 1)));
  p1_out  : forall y, pcount hp3 hmaxf y = 0 ->
            tr_dl t y = tr_dl (t_setlen tf (ndf - 1) 0) y;
  p1_zero : forall b, b < 1 \/ 15 < b -> blc b = 0
}.

Lemma pass1_entry : forall blc0,
  (forall b, blc0 b = 0) ->
  Pass1Inv (hmaxf + 1) (t_setlen tf (ndf - 1) 0) blc0 0.
Proof.
  intros blc0 Hb0.
  pose proof (bp_root _ _ _ _ _ _ _ Hpk) as Hroot.
  pose proof pk_hmaxf_lt as Hlt.
  constructor.
  - intros p Hp. lia.
  - unfold t_len, t_setlen. cbn [tr_dl]. rewrite zset_same. reflexivity.
  - intros p Hp.
    unfold t_dad, t_setlen. cbn [tr_dl].
    rewrite zset_other; [reflexivity|].
    rewrite <- Hroot. apply pk_distinct; lia.
  - intros p Hp. lia.
  - intros b Hb.
    replace (hmaxf + 1 - (hmaxf + 1)) with 0 by lia.
    cbn [Z.to_nat wsum]. apply Hb0.
  - replace (hmaxf + 1 - (hmaxf + 1)) with 0 by lia.
    cbn [Z.to_nat wsum]. reflexivity.
  - intros y _. reflexivity.
  - intros b _. apply Hb0.
Qed.


(** ** One visit *)

Lemma pass1_step : forall h t blc ov blc' bits,
  hmaxf + 1 <= h < HEAP_SIZE ->
  Pass1Inv h t blc ov ->
  bits = Z.min (t_len t (t_dad tf (hp3 h)) + 1) M ->
  ((maxc1 < hp3 h /\ blc' = blc)
   \/ (hp3 h <= maxc1
       /\ blc' = zset blc bits (u16 (blc bits + 1)))) ->
  Pass1Inv (h + 1) (t_setlen t (hp3 h) bits) blc'
           (ov + ind (Z.eqb (t_len t (t_dad tf (hp3 h))) M)).
Proof.
  ltac2:(KReplay.run1z (kr_t_BtPass1 ()) [] "#-z{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000Ng001jS11Q10Q!s+$g003CS12g003^S13g004:S14p,5hmaxfg004WS15g0055S16O1O2S17f5O2S18g005ZS19f5g0066S1:O2O2g007US1;f6f5f4f3O4g009=S1<Q10f2g009WS1=Q14g00:4S1>f6g00;OS1?p,2tfp,3hp3f7!t;%@O2Q15Q!tJ%p,1MO2O3g00<jS1AQ12Q19p,5maxc1!s_&8O1O2Q1<Q11f4f6O3O2!sN$3!sF,!sX'!sN,g00=DS1Bf6f3g00>]S1CQ14f6f3O1!tO,O1O3O3O2O2Q1;f9f8f7f6Q1;Q14f:!sM,g00@5S1Df9!tB&:O1f5O3f6Q14f7g00ASS1Eg00BlS1FQ1>f9Q!uu1:!uu%G!uk+1O2O4f2!x&$2Q13Q17f0O2S1HQ19f0fB!td%<!sG$>fB!sn&1!v+%=Q14!s=$!t52!sE$S1I!w+7pB1000i201ppB1120!t+,Ag00CIS1Jp,3ndf!sb,S1K!uu$CfS1LO3!t|+fDf0O2!tx$Q1:O2S1M!t|,?fD!t|1I!tK'!tF'!sl%!u`&E!u`%!u{%!tG%Q1>fE!uI1NO!sG%N!uE&2!sx73Q1L!vd%OQ13f0Q!{R$DDS1PQ!s%&6O1O1O1S1QO1S1RO2O2S1S!u1%fEf1O1g00DiS1T!s{$Eg00FCS1Ug00FaS1V!td&0!z4/S1WQ!xe%G!sE,O2f2O2O2O1pB0!tr$7g00G>S1XQ1JfGQ17!z?'!w`'11b!uF$1!t]&CQ!tT'!t,&F!x]2!t5$S1Y!yl,!t:+Q!t5%F!t5-!sq$<!#3-$G^S1Z!sl%!~|'f0O3Q1LO3S1[!sN+I>S1\fHf!x6$\Q1D!tM$Q1K!sP&]f1!yr/21y!u8$!{>%A!y7&!yd'Q19Q1Rf0!w;%^!u\&Hf1O1!su$!xA-1g00JY!~l%!tl$!y}$!um&JO!#5J$!v&%!zH%0g00LBS1_p,5elems!#3M+2t1!vS-!sw'!{Q%p,3HpkfLg00MbS1`!s~/!vz$a!{>'f0Q1aO3S1beQ1bQ!sQ$!t^&M!#4Q'0f2!s:-3S1ceQ1cQ1`g00N<S1d!w]%Q1:!tU'O2S1eO1S1!s0$g!sl$dp,1WQ1fO3S1heS1iQ1hg00N[S1jQ1h!wc+OBS1kp,1W!zs$ObS1lQ1LQ1eO2S1mO3S1ng00P?S1oQ1d!xm'dO1Q1k!sk%O1!s?$dg00Pd!}v'k!wW%k!yu$3!sZ%f1f0O3g00QA!s1$!xb$0122i231x!s1$3S1p!u/%!tb&!vB%!s5+O2S1qQ1f!s:$l!}`&!s`'rQ1e!u<$QdS1s!sI$!u#%0!vP$0f0!sP%!u0$rg00RIS1tQ1e!s%$!t6%eO2O<S1uO<f0O4S1vQ!uv$S6S1w!t`'3!v?$!t`-xg00S[S1y!vX,zQ!#:%&!s:'!v8'mQ1e!#9w+!tI$L!sD0L!#9D$S1{!s5$0g00T=S1|!#7U%Rf7!#7@-S1}!}n%!t?-!s8+!sz%=!s8+S1~Q1}!#;E-1MQ1}!sQ,~!sN$!#:l%!#8o&Sf8O!#8Z3!vw'0!tp&_S20g00U?S2!#5V$UkS22Q!s3&VKS23!sP%ViS24!{L$O2S25f1Q!s5%3O2S26O4S27g00WGS28!ys$g00WeS29g00XIS2:!s;'Y4S2;g00YSS2<Q2<g00Z3S2=g00ZSS2>Q!sQ&Q2;Q!sG$Q!sB$[7S2?!sB;[S2@!tt%\FS2A!s1&iS2B!u_$6O2S2Cg00]LS2D!s9$!wM+2EO3S2Fg00]oS2GQ!sY$g00^VS2H!sK+IO4g00_;S2JO7S2KQ!tZ9Q!tU$Q2Ig00_[S2L!su%!#9s'2S2MO4Q!sk%NO7S2Og00`BS2PQ2<O1Q2OO8S2Qg00`d!t/,=O2S2Rg00aFS2Sf0f2!#3\$b8S2Tg00bXS2UO2S2VQ1<Q!s9$c8f!wp$Q2UO3dg00c!|a%Lf1O3S2WO4S2Xi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!#9^$7i284__x!}|%8i294__x!~w%9!y{-!|;%4!#8Y-S2Yf!s,$ZQ19f1!yg%[O2S2\!sV,!#C0,S2]!sJ%^Q19f2!z0%_!#>D/7!s+$8!s+$9S2`f0Q1:fV!#:}'PO4i2:7__arith!uE$:i2;2z5!s2$;i2<2H!s2%<i2=2z4!s2$=i2>2H!s2%>i2?4cstr!s4$?i2@6heq_W0!s6$@i2A5!s6$!s5$Ai2B!s5$x!s5$Bi2C!s5$d!s5$CO:!u_$!~%%!#:Q$!#=t1L!uo%a!#<#$2a!#:P$!#Hc%dCS2b!w#-!sn&!#=`&2S2c!#B=$M!#Dw+!#>t+!t82M!t8%dO3O2i2D2p'!x2$D!#Bx'!tt02d!t`&d!t`,Q!t[2!tL'N!tLFNO1O2O3!#8[%DO2!#HP%N!#>x-DfMf3fIO3fJQ14fK!#AK+Mf2!#G|10!vu@O!uc%e!u;&e!u;EQ!u;FQ!u;4!ss:R!ssFR!ss1!v-&R!v-1Qf7fMO3fNQ14fO!v-,Qf6!v-5!tT3T!tTFT!tT'!yw5!v`$f!}q%U!sq41!sq4U!sq%!u?&V!u?1Uf;fQO3fRQ14fS!u?,Uf:!xG<!tU%!~d$gQ19f3fW!tU44!tU4X!tU%g00d]S2hf5!#Bd+g00e=S2i!sh%!s@-3S2jg00e]S2kQ2j!u'$!sM+6!sM/lQ2kQ2lO1!tt%Q1LQ1>fZf?O2S2mO!s:$2m!#L-&f!#H[%f7!sj/ng00f6S2o!u=,8!#Fl%!sz-\!~@%p!sz&p!sz'S2qi2E1d!yM$Eg00fRS2r!sq$!#Gl&!so2!xk,O2S2s!sw&s!#M{+!z>$!sj$Q1KQ10Q2qi2F1z!s@$F!s@'L!t#'!#N6$!#@@%2t!sh&FQ!#H$0AO2S2u!wu'f@Q2uO3S2veS2wQ2v!#H'/]O!#H'+B!s:-3S2xeS2yQ2xQ1iQ1hQ1vQ1nQ!#Cr+xQ1zQ!#Bh&Q!#Bc'bfGO!#Bc-2z!t}'{!#Bf+!s;'!#Bf+!sM,|Q2z!#Bf12z!sQ+2|!#Bf+S2}!#Bi+cfHO2S2~!tI-3!vH'31Q10p-!}_$20Q21O1Q!#B`%!#BA%!sU$2Q!#B7%Q29!#?b8!#Aq7!#@8AEQ2GQ2C!#?{&33g00g0S34!s[7f3O6S35O7Q!#@>'!tBW!#B`$LO2S36Q2GQ36!tM&!s^A!sS%!tz-7O7O8Q2RQ2X!#@P$!#@D$!#@;$!#@3&G4__p!#@A$G!w'&!{k&!wP%!|\$38!#RC$!|++L!{s%1Lf1O2!#?P5Gf0!#HU'RO2S39p,1Mp,2HMO3!#?E$!#??$!#?9$!#?3$!#?,$!#>}$!#>s$!#>j$!#>a$!#>X$Q1>f[Q1KO2fIO6!{Y%!#3&'1g00gT!#RCVO8S3:O6f8f0O6f@f3O6i2H3Ehm!v8$Hf!w9$kQ2nO1fGf8Q!}B%!|pM2{Q2}Q!{1$!s%,!{447!{&Bg00i5S3;!ykVIg00iYS3<!y8,O6!zf,!|AnC!zE$I!zE+=Q2NO7S3>Q!#I<-!zXC!#G]$!#GU3<!~N$f0O3S3?g00j@S3@!z=%!z]%!#GV%3AQ2_O2S3B!zt'4f!#5/-3Cf3O2S3D!#;g$4O2S3EO2S3F!{2+!#Gb7f0fffB!#<S':f>O5!{6_O!#`l5[!#:{+O2S3G!|z%3G!#9o&Q!#;H-9!#;H4]!}j%H!s^&H!#:O/E!#9e1BO2S3I!#9<'AQ3IO3S3JeQ3J!#9b/^!#9b,C!s:-3S3KeQ3K!#9_J!#7~&!#9F+!s8,<Q10Q31Q30!#9:13!uH$L!sH+!#9=+!#9:+dfIO2S3M!xT/!#d@%S3O!#9:+!}5=3!s<$!s+54Q10!y9%Pf4g00j]S3Q!{f$O4S3Rf4Q!s5+f2!s2-1Q26O4!#:6Y33Q3=O7S3S!}\C!~nXB!s+$H!s%,!vQ$1S3TO1S3UO1S3VO2S3WQ3<Q!#TD'!#39yMQ2GQ3W!#;,&!#<L96O6S3X!#<LD37!vX$O8!#3lPi2I4__x4!s4$I!#;X0!s%+2Q38Q13f!#?[%Y!{y+4f3O3Q!#4:14f5O2S3Zf6!#<+,!#4#$[Q13!#4#&\!#<0,!#4&=!s+$I!#<N+9fCfgO2fC!#:p+1MQ1>f!#II&CO1O2f:f;f?O8!#4T^fAf4O6i2J1H!s7$Ji2K3Hne!vC$Kf0O1i2L1si2M1ei2N1nn200112L00021112M1112N!sb$L!#4Z/Xf=O2S3]!#4Z%]!#5:+!#Gc$!~;'Yf>O!#`:8!wX$2tO2S3^i2O4bits!tf$O!#5@1?O2S3_!ww+>Q3_O3S3`eQ3`!#5@/[!#5@,@!s:-3S3aeQ3a!#5@<!#Gm&^fC!t|/S3b!#5J3bp!#Gj1!s8'S3cQ3b!#5V2b!#5u+c!#5S6_fD!v>:!#6|+p-!s%&!{910g00k;S3dQ21g00k[S3eg00lGS3f!sD%m0S3g!s1&Y!s-%n:!uR+hg00nXS3i!s@%oAS3jQ!s%'g00o`S3k!#3b$lO1S3mO1S3nO2S3oO3S3pQ!t5$Q!sf$!s[$k!wF$!s6&kO2S3qO3S3rO3g010?S3sO2Q!t}$Q3e!sd'!sm2mO2S3tQ!s`%uO3Q!s[8!tA+nO1S3vO2S3w!sB'o!sc$!s`'!#8z%O3!s9$!#9$15f1!#9,;!~_$xf5!#8e+S3y!#9$/3!s2,!#8{Cg010kS3z!#6ylAQ!#8\'1PQ!#8G${O2S3|Q2EO3S3}Q2L!#CU-~!#D,C3<Q3}!#9#&7!#7L;!#8387O6S40!t2G!tb,41!t7%!#:8t!#N?%|!#:8A8O6S42!tQF!#;LB!#j/,!#=%+43O2S44!ud+5!#<rwE!#I,046!uc;9O6S4!w6/3S!#<Y$!#<[N!#<S$i2P4__x5!s4$P!#<a$i2Q4__p!#F+$Qi2R4__p!#jV$R!#4p:!#s&,4f4!#6w,4!#Qo%<Q10f0Q48!#6V%f5!s:'f1!#6I&!#=5&5O2S49!#t<$9!#=Y%4:!#Hu0f4O2S4;f:!s_%4;Q3Z!#=[9!#=aBP!#=g$!s+$Q!s+$Rf0Q39Q13Q2!#tf$2Q3LQ2~!#{`,p,1Mf3f4f:fJ!#S\$<!#=v_UfRO6!uY2UO2Q13fUp!#K=67!#K=$2k!vf+AO3!$&A%Eg011OS4<f7f[!#<s1@O2S4=!wY+?Q4=O3S4>eS4?Q4>!#<v/\!#<v,A!s:-3S4@eS4AQ4@!#]tPafF!#=,/4B!#<a%4C!yX,!s;'!#=0+!sM,DQ4B!#=014B!sQ+4D!#=0+S4EQ2|!#K;5!#9y2tQ3rO3S4F!#9^1S4G!#9]<3P!#9+0S4H!#K+Z!#V6CQ2LQ!#4',I!#5<bCQ2L!#Jo+S4J!#4|Y3X!t7A44!t72KO7S4L!#4d+>!#4bX!#4T$S4M!#J:6Y!#le$3O2S4NO2Q4NQ12f6Q19f5f4!y/%O!sP$\Q4:O2S4P!#IpRS4Qf0!}^$7feO2feQ1:fA!#W8'=fKf_!#Id`Q!}A%!|oM4CQ!{U'!s%,!#]sSQ2O!wc0!w_MS4R!tF-\Q3B!#{A;4S!#{A$e!vO+_O4!vK~!vK@!~zC!#Eu$lO2S4TQ3g!s4$h!#FR$4UO3S4V!#3;1!#Wq86!#W;-S4Wf1Q3R!#W>\X!~?H!#?/+X!#38bB!uo$TO2S4Y!#4</!yE,!#XP841O6S4ZO8S4[!~G]\!~G5f4!#xx$1O2S4]O2Q3E!#:F%2!#U]/!~4O^!#jQ%!zU&AO2!#>-,fefAf=fKO7!zj_O5f?f2O6!#=M+?f@O3!#ax'!#{G&]!#4W$_Q4<f1f^!#=Y1CO2S4`!#=0'BQ4`O3S4aeS4bQ4a!#=Y/_!#=Y,D!s:-3S4ceS4dQ4c!#anK!#`Z&4e!#SM,N!#=C/3OQ3N!#SA2N!sE-!#=7-f!#SD+efJO2S4g!#>Z-h!t='!}<$4MQ!#6v,hO2fhQ1:f;!#g0,Nfb!#6vb!v^$!v4M4eQ4fQ!to&RQ!#52&h!tc+b!#52b!t__\Q!{:3;!{:1hf;f:fN!{:ci2S2Hp!}d$S!s+$!}[$4_!{L+!z6&1O1fC!#E{$!}F+!#=O&!#m7$^!xn,!$Fw$!xn$j!{m%_!{m2DO2S4k!{D+CQ4kO3S4leS4mQ4l!{m0`!{m-E!s:-3S4neS4oQ4n!{mK!zV,p!#F2,h!{m04iQ4h!#E~2h!sE-!{m/q!{m,ffKO!#GF/r!t:'s!#:LEoQ3r!#X}3!#:0'!#Ex[!#WeE44Q2EO3!#Qw/Q2N!#9nD!#ES[!tcAFQ2G!#:D,!#i&/!#EM`!#EJ5!zy%3!w}/tf1O2Q2[!#EW&Q13Q3Cf5O2f6O2Q!#EJT!#h<$iQ1:O2!s,$!#5O/Ofc!#5Ob!|@$!{nM4pQ4qQ!zT$!#5O-i!tc+c!#5Ob!t_]!wi,!#sf95f1!#Bm-u!{~}2I!#`R$4v!$+H/!#Zw:4O6S4wO7S4x!zm+4Z!ziN!z]/!z3$2]f0!$ZJ$S4y!#5V%1f2!#AX,S4z!z?:!z3&;!z3&f;f:!xCaO5!#8r3j!#8r6D!#8r:!$_:%_!#66${Q!$X^Y1!#9?1EO2S4|!#A]+Q4|O3S4}eQ4}!#9</a!#9<,F!s:-3S4~eQ4~!#99K!#7}%!#96,r!#960sQ4r!#962r!sE-!#96+!#93+gfLO!#n@6!#4a2!#W~,!#8b\KQ!#W/F!#8,D!#Uf,!$,k$!#7?m2ZQ!#UZ&!#UJ$13Q4tf4O2Q4:!#x@X3Q17fjO2fj!#7&2Pfd!#7&`!$MI7IO!#e'$I!$I>D2O!$FsD2O1O2S50O!$IA,!y{&!tF05!$iv$Q50!tFE3!tFF3!tF%1!tF/!~X+Q51fGO3O1!$LIA4!sk%2!ti&2!tiE6!tiF!#=H$53O!$LLE7!sv9@!sb,!uK,1@fK!uK'!sn39!tfF9O!$Kf0!$KW&:!sb41O1Q1GO3!tJ-!sp0;O1O2fO!w$,!$Js&<!sq4!$Js4=!tU%!#hI/5O!#hI2S!#hI'FQ4<f5fm!#6a1RO2S54!t<'fQQ54O3S55eS56Q55!#6d/n!#6d,S!s:-3S57eS58Q57!#hDPsfX!#5o-S59!#G|%5:!#7$+!s;'!va'=!s8+S5;Q59!#74159!sQ+5;!#ID,5<!#77+tfY!tF1=!sw'>Q1!#pV9!#IJ44F!#IJ<!#hf8!s1&y!#{:/5?!#z|E!#hs`!$aA+PQ3TO1S5@!un%A!#z&,!#IdW!#z-B5A!#],/!#K>}42Q4K!#Jl5!#:UY!#vq%!s+$Q!#vX9!#iL+4!}g$4OQ19f2f!|]$2f9Q19f6f5!#7p&3Z!#ic$6O2!#ugf!#;<'wO!#LY$7fHO2S5BfHfwQ1:f?!#V\+fGf]fqO;!#;M^Q!~o%!~EM5:Q5<Q!|a$!#KQ-w!te+q!#KQa!t_^!~BItQ4V!~BC4W!~B/5Q!~,`!$'eE2LQ!}mf2!}mG!#V0'!t6-4[!|a~!$#e%9f0!|`&12f7!|C%!#A{$4:!#9u%3f4!#gs<!|US5B!#_q-?O2fH!#_s-wf?!|P%O:!zm_O5!#=X1>O!#_4$6i2T4Hqeq!v8$Ti2U2H!s2%U!${;$n20010!s#$12!s/&!sF$Ji2V1!sQ%V!sQ7123!sQ-W2_H!s2$W!s}=i2X1a!t~$X!sQ$!#Oy-{!#@V,IfE!#Or3!$?>%CfZ!#?m$!#?j&[!$}K%Fg0138S5CfZQ15!$GH/!s%;3V!%/^$!s$7S5D!#W3a!zB:!~f5!$:X&4T!$#y$5EO3S5F!$;@AvO1S5GO2S5HQ5!#>j4!$;3P6O2S5I!#>w-!$;0[Q!$;'P!$:5CBQ10Q5@O2S5J!$:@1S5K!#41[J!$:$05L!#5F]33Q4!#?cF!$8ND!#7DA3<Q5J!u%+M!t}[!#\t8:O6S5N!#CwDG!$co&RO2S5O!t]+P!ux/!tH:7!#zaG!t,$5DO2S5Q!x[+!#BN&!#8mZi2Y4__x!sL%Y!s+$!#8{&B!$:A@!$:D05!#IP-R!$:D,4Q5R!#JL%f6!s:'!$:D2!$7I%!sc$!%-E$!#9k,7O3Q12f<Q13f5!v~$!s_%49Q19f5!v1$!#Cb?!#:9HY!#:?-!s+$R!#Ct%!tl%!#Kt&TQ13fd!#M5&!$g;%4Q1>fhf!sG$U!v%/VO2S5WQ5Uf1!$;62df2f>fOfa!$;8$>!#;-_3!#8s&CfZO1fZO3eQ1>Q1Df^fDfZO3f!yO$Xg013[!s:'O!wW&Q5XfZ!%>3$!#Q},FO3O1S5Yg015GfafGf]f1f0O5i2Z2Hy!y6$Z!s+$2!sj$Y!tQ'!tE$!sV$O3!xx%>fa!%>;-!v|$2!t=2G!t=%Zg0174fbfHf^!t=%!t74Z!t7'?Q1D!sP%!t7'?fb!t77!#T+/GO2S5[!z_+FQ5[O3S5\eQ5\!#T%/c!#T%,H!s:-3S5]eQ5]!#S~J5V!#cg2!s8,!#Se'!s8&S5^Q5V!#Se&5W!wg'^!#cj6ifNO2S5_!z//`!sn'a!}_,!#lh2!#lS-!#k}Cg018`S5b!s7$CQ4vO3S5c!#u8$3<Q!s?&F!s?$!#uC'!#49D!tl'!uw%4Q1Jf0Q2]O!#Uy,Q1JQ2Y!s;$!x?$!}x+f!${''flO2!|F_!tN%g019CS5dQ1JfbQ17O2S5eO1Q1JQ14fb!t`/!sB$f!#[I&Q!sZ%c!s>&gO1S5h!uM'dQ1Xf0O1Q3j!%H0%d!%H0%S5iO1S5j!#C&&Q2rQ1d!sN&!sl%kO1S5l!sk$<Q1df0Q!sU+N!zc$dQ5lO2!sW$hO1g019aQ5g!{Q2HO2S5m!{'+GQ5mO3S5neS5oQ5n!{T0d!{T-I!s:-3S5peS5qQ5p!{WL`!{W4`!{W05aQ5`!#\22`!sE-!{T7jfOO!#l@@!{N?!#?c9!#sa+!{p@!$S?$5c!#<f&!#t3MS5r!tp,4y!$NT$Q1Jf1Q3CO!$yd6!#sw%S5s!#sz$m!%L?%!{Y&mfg!#t$a2O6!{B&c!{B2f0O6!sK$J!{%+Q5f!{&+5eO!#T=%r!wn$g!}y17f0O2fd!{=+!y{%!yQ6j!t+,!tV%g!|r4tO1S5u!|J,g!s>&vO1S5wO1S5x!#;;+lQ1LQ5tO2!tU$!s4%v!yC/O3S5yQ!%LJ?pQ5uQ1rQ5tO1Q!%JvDQ1tQ5!s%$!}%%5tO2O<Q5x!zG$!#B$$3S5z!sy$!u'${!s~&d!s~,3j!ss$kQ5zg01:ES5|Q5wQ5{!tOKvQ5!%/i%!ug$O<O<O<f4O4S5}Q5y!}[1!%K~$Jfi!vi&~O2S6!#CM-LQ5~!};+!ve&!sK$1Q5~!}e,Q5~!%L;-61!%L;+62!s^&1Jfj!t5%63O2S64!sy$!tP&Q14fk!x`365O2S66!t]065!t]2!sK%7Q65!t]-65!t]07!t]-8!t]+Q14fl!tB49O2S6:!t-$!#jJ6nfS!y\/S6!#iS$2S6<!tv,!s;'!tw'=!s8+S6=Q6;!#5>16;!ty,=!#5>+S6>!#5A+ofTO!#5A3S6?!x|'!#=iaQ2F!#=N&IQ2FO3S6@!#=d$!$3v,!#=YT2Y!#5,$2YO2S6AO2f1!#=N2fr!#4u&!#=N&i2[2z!$;y$[i2\2H!s2%\i2]2z!#4:$]i2^2H!s2%^!s+$!#5I;i2_5Hszs!%H4$_!s+$!#>57kQ5kO1S6Bg01:iS6CQ5g!#4^;!|Z560Q62Q!{<%66Q68Q!y\56<Q6>Q!w{%5rQ!#7t&r!#7t0rfl!#7t/[!uu%!uo%!uiG!u`A!#8:$!#7H+Q6BO2fcO3g01;GQ14fd!{F/DQ1DfcfIf_O3S6Ef`Q14fa!%BF%!$`M&!|N%!$,[-Q14fe!sn/F!{9%GQ2hf1ffO2S6H!%AA+1ffO3S6IQ2kQ6I!sX%J!sE,2fgO3S6K!sE$KO1S6!%%`&!#Jy$gfMfcO3S6M!#@5%!#|?$6N!|O+Q6MQ51!|Q5O3f!#^a&3fhO3S6O!#:i$fi!uG5j!#95,!uD$P!tT0jfP!u=%Q!#yp+O2S6R!tT-QQ!%j~;!#`u,!#m`&iO2Q!$:6$4fi!vl/S!tN%T!tz&e!}++f0!t;/!#AV6!#E9/0Q5_!sb,fQ1=Q2Y!#3c&U!sQ'fb!uX&ifOfeO3S6VfNO2f9fNf>!yf%>Q6VfOO2S6Wf:!yw+6W!t\-V!#E['!sN$X!ti7e!vo,6!%jL&j!ui%Y!sq7!sI/!sv8!u7$Sf4f0f3O!#4T$M!%:J&6OO1S6Z!#GH1NO2S6[O2S6\!v5&MQ6[O3S6]eS6^Q6]!#GK/!tl&_!sR&O!s=-3S6`eS6aQ6`!#@{6!}6'1k!#@_%m!#9y%bO1S6cO1S6dO2S6efmO3S6f!s[1!#;C$bO2S6gO2S6h!sL%iQ1oQ!#7+,O1!#>e/!s9+!#LR$<oS6jQ3?!$$'%!%e#&6kQ6e!t7'!sd-rQ!tj%lO1S6mO2g01=MS6n!t?'!s%/4!s`0!s194!sS'`!t]%>3!th+>VQ14!%gS%4O2i2`1!%?P$`!s+$NS6o!tl$7!x+'!vX$pQ6dQ6m!#B3&!t[+k!s%$!tS9d!sh'!%i%$!uz+qQ6cQ6l!#BVI6bQ6!%lF%!w\$O<S6rO<OBfm!$'s&fmO2S6sO<f9O4S6tQ6i!#Fv5n!#?x3uO1S6v!#Fv+n!s>&wO1S6xO1S6yO3S6z!y6'!y0%uO2S6{!#F|+6wO2S6|!#3K-}O3S6~!#G&B6v!xg$u!#G&K6uQ6u!v%'u!v%$70Q6yQ!#Fy$!u-$71!#Fy?Q5|Q6xQ7!tALwQ6w!tA'w!tA%2O<O<f;O4S73Q6~!#Fw8p!vj%74O2S75!#E@/7!$0]'!v`&!sK%6Q74!#E@,74!#E@-76!#E@+77!#Fw+q!t5&8O2S7!%C4$!#Fw,r!xa37:O2S7;!t]1:!t]3!sK$<Q7:!t]/:!t]0<!t]-=!#Fw/s!tB4>O2S7!#D~$!#Fw6ufZ!#6_-S7@!#8u%7A!tv,!s;'!tw'=!s8+S7BQ7@!#Fw17@!ty,B!#Fw,7C!#Fw+vf[!tF1D!sw'E!y&'!s%$!$kTT!%JDX!%>+1S7F!#mtY!%lrDQ2L!#Hl&M!$LV$7G!#r2+7H!$C`1!%JMV4zQ12Q!%j6%Q4t!wE%IQ!%I\EyfD!#F1'@fCO5S7J!t?$!#F4_i2a5Hpo!#H}%!#{J$!#FC5S7K!#A\+!}_$9f4fiO2!%;_+>fi!$<>+O!#Eu$<!#AX3Q53O!#AYB1>fi!#?W1!sy$S7L!s~-Q1>fj!sE&!|f%!#Aw,Xf5!$_W$>Q6VQ7LO2f9Q7Lf;!s>%!#Az+!t-/!&2P'5O1f=f!$=\%Q!#Ap$!uA$NQ6XO3!#?v/!%8j$!sE%P!s:-3Q1gQ1hQ!%~C%n!#8EAp!%|z0!%|i$mQ!%{f'7M!#@X86xO1S7NO2S7Ofn!#Z-+!#K0$|O2S7PfnO3S7Q!#@8G6kQ7OQ7PQ!#?L^!#>j'6pQ7NQ6|!#>_N6qQ6xQ6|Q72O<OBfnf!#dT%fnO2O<f:O4Q7Q!#=`5o!#6a3RO1S7S!#=`+o!s>&TO1S7UO1S7V!#]X17RO2S7W!#=]+7TO2S7X!#5g-YO3S7Z!#=]B7SQ7W!#<=I7RQ7R!z+&7RO2O<Q7VQ7Y!#=HA7UQ7X!t1KTQ7T!t1'T!#]>'<O4Q7Z!#=B578O2!#;V08!#92+9Q78!#;K-8!#;K/9!#;K'!#=#+r!w@&[O2S7\!tv$!t5%>!t53>!so,?Q7>!t5/>!t50?!t55Q14ft!xt4]O2S7^!tB$!#<W0!#:y&!#<>,D!#<>/7EQ7D!#<22D!sE-!#<2+!#</+wf\O!#jC6!s%,!#<%T!#;;D!#:<,!$CI$Q2RQ!&#a%2VQ2WO4S7!#WJ$!#:KAS7`!ty,4zQ7I!ut%!%}^$Q3E!#~$3!#:J1S7af0fzfE!#:M'AfD!%]'/!#YX^!#:A;!#7|$i2b3Hpw!s9$b!uG$Kf0O1!%Oe>!sL$!#Ua&!$O~,!#^f'!$P+2J!$P+/!u\+d!#R71IO2S7!%M='fHQ7bO3S7ceS7dQ7c!#9</e!#9<,J!s:-3S7eeS7fQ7e!#R1Gh!{Z&gO1S7hO1S7iO2S7jfh!#8i1!#54%gO2O2fhO3S7k!#8nKj!#Qa7!tB%lO1S7mO2!#96liQ7m!#96Q7hQ7!#PWJ7gQ7!#w[&!v,$<O<OBfhfh!#9l%hO2!#l?%7nQ7k!#9o26S!w9&oO1S7p!#q]&~O1S7qO1S7r!#9Y2oO2!u[$!&Ka-3S7s!#9HCp!w,$o!#P#K7oQ7o!uQ'o!#9M$r!#O|%!to%t!#O|C7qQ7t!#orJ~Q5~!t>&5~!#9Z'6O4S7uQ7s!#Oy8k!v^&vO2S7w!#8[0vO!#NB1!sK$xQ7v!#8f-v!#8f/x!#NB,y!#9x+l!t5&zO2S7{!sy$!#Oy,m!#9+3|O2S7}!t]1|!t]3!sK$~Q7|!t]/|!t]0~!t],80Q6!tH%!#OW6p!%F^$!#?N'8!$4^&8!#:?,!s;'!tU'=!s8+S83Q81!#:K18!#3\'Q83!#OW,84!#:N+qfV!#:N4S85!xZ'!#}kWX!$;xB!$;uC!$se-4X!#~/J!u$&4]!#:R%1!$zW'!#:L4f0!$Ku-Z!%xU/!#:@wQ!#8F$!#7t4!#3_$!|257wQ7yQ!zl%7}Q!yV882Q84Q!wu%!$V,,t!uO+n!#oCk!uO~!uOA!$@Q;!%+`5!$W%'U!%^j'S86!sP&86!$Jg=!$W9-!$J4$f5!s6;x!$Je-!s$%!$J]p!$/2CLQ6@!|-+0O7!$JOZ!$ck-43O!#pQ$87Q3<!&'m+!$JaG!#{:G87!#{+3!#ZkX!#3EE!uO%QO2S88!t<+!s^?88!$Z]:!$LEY2LQ4Y!u_bK!$NA04Z!$JNb!s+$!$J@I!$+7-AO2f5O2!$I|/!#NA,!#E2&2]f5O2f2O3!#JU'!s\$9f5!$vY&9f3f5O2S89!#;y%48!s6%:f!$&x'f5f6!$]AB!$J:N!$J439ftQ1:O!#]j$Jft!#>5$8;!#=S,f7Q8;O3f7fP!#6Q08f;fLfZfnO!#6%$!#LD~5Q1KQ3:!%GJ,Q1KfIO3O1!#^m+dQ1KO!#_Y0L!#^J&S8<fR!#yF%dfJf`O3S8=!&3x$4Q1Kf0!#MN$c3Hr!&L'$c!so$!v8$6F!%?^'!t<'?fe!#|]-!tC/50!#_g'R!%,l3KO2S8>O2S8?!sW&JQ8>O3S8@eQ8@!#L}/g!#44$A!sO&L!s=-3S8BeQ8B!#L}D63O1S8CO1S8DO2S8EfjO3S8F!sQ064O2S8G!sA%H!#LqJ8E!#Lq7!t@%IO1S8J!#Lqm8DQ8J!#LqQ8CQ8I!#r+J3Q6!#c[%Q63O2O<S8KO<OBfjfj!#Lt%jO2S8L!#ID$Q8H!#Lt/65O1S8M!#Li%7vO1S8NO1S8OO3S8!$':&67Q14Q7x!#Fa-QO3S8R!#LgB8M!v{$5!#LgK65Q6!#f<'5!uG%SQ8O!#Lj%!tp%T!#LjC8NQ8T!#N&JvQ7!$=^&7v!tA%UO<O<f8O4Q8R!#Lj56bO2S8V!#6d0!%|E+6gQ6!%|d,Q6b!#Jv-6g!#Jv,WQ6!%^%$!#_:$RO2S8X!#L%0R!s`+7WQ7R!#Kv-R!#Kv/W!s~-Y!#_@/p!#M:28ZO2S8[!tH$!#L@6rfWO!#L@/\!#J{&]!#L@,\!#L@3!sM+^Q8\!#L@2\!sQ+8!$SX,S8_Q5;Q!#G&0Afvf@O4S8`pB!#\j~!&;;$?Q1DfefKfaO3S8a!#5z-f4!s4,f8f1Q8?Q8@Q8AQ8B!#m=%!#lN'8FQ!#46O8G!#3nn64!#3nT64Q!#35$S8bfjfjQ!#3-18PQ!~BH67Q!}\%8Q!}OE7xQ!|n=8VQ!{z+8XQ8YQ!zd58]Q!yJ+!s%+!#ep>QQ2RQ!#dqHQ2`Q!z3~!z3+O2O!tL%!$sv,6GQ6HQ!$<{$6KQ6!&4L'!}=%Q6!&|J%6!&|J'f0Q!$<306P!sZ3R!sZ&R!sZ'pB!$;E,!$:u03^!s=$FS8cf?Q!$9U&!sv1Y!sv&!$:Y%O2!$8F<6Z!#@u+h!|U&4O1O2Q8cfTf4Q7KO2!#@m%hfNfdO3!sL/f8!s4,f<f4Q6\Q6]Q6_Q6`!}136fQ!$76I!$6o$6h!}1l6dQ6g!#u|RcQ6gQ!$4d,!$4Z'8d!$4Z%6zQ!$37G6{Q!$2Q$6}!}1B!#wA,!$1c$8e!$1c275Q77Q!$0E$7;Q7=Q!$-e47AQ7CQ!$,%$7`Q7aQ!$$[f!|>L!#m&P10Q1S!$`p/1JffQ1!$a@$8fO1S8g!vP$<Q10fcf2O1!''S,UQ!'+`&Q!$Fn'0!zZ$3O!'+a,S8h!$Yv$3!$a\'!{_&4!ss91DfffLfbO3S8i!s~0!',a%S8j!t%'kQ17Q8fO3S8l!sn'!$%2%!#GZ+8f!#==$mO1S8n!'5~-!t>$8aQ8nO2!&Xo$!#Iq0!ui$f0!$'N0ff!sG2!u@&!u^$Q5wO3S8oQ8j!$+-+g01?:S8pQ8k!uf5!&D3'!uZ0!uW'q!uW%!s]$!$Iz-!uQ&5wO!$I{%!#3T+g!#=9-S8r!t|+!v?2f2!'1u/8sQ1F!%09&O1!sS&!s<$!#4R-!v@$!sK'!v7+!#M%%!t-11!':30FQ8r!y1'!#51$!yM+!#?4$7!#?4,;!#M~3MO2S8tO2S8u!wC&LQ8tO3S8!&eA0i!um%w!sK&N!s=-3S8x!#5s212Q18!$wU$!#M{-7zO1S8yO1S8zO2S8{O2S8|!#C9%!sV07!sA$}O2S8~O2S90g01@XS91Q18Q8|!s+$~Q6jQ18O1S92!#7/,9!#5[/!$5e&6jQ19!$EI%!$G6093f5!$15&f5O2S94Q8{Q8}!#AalzQ7{!#AaRy!sZ'!#JmEzQ7z!#Jm&zO2O<S95O<OBO<O6f4O4Q90Q!#85$!#7#c!%1IM5H!#e7&!%~:'wO3Q3u!&E-5S96!%~<7!#dz&2!s<86Q5IO4S97f6!#e7-!%1Y7!sZ,3xO4S98!%1R~!%1R-!#e&H2H!&A+&!'?0&S99O1S9!'Ce$9;!$v{+7G!$`S$9<!#bZ,!#d$U9<!&j}047O7S9=!#cPa!tx%!&H#12HQ!uD%>!uD%?Q2E!$y5,!$BA~!$BA$FQ9?!t?+!#f&h!&8c'9@!#hfwFQ2G!$Ec+Q5NO7S9A!$1/1!#fZ+!#K3H!s+$!#fZ-!%1zV!#fQ'5Q1JQ3C!$g$$9!&>Z,Q9BQ1LO2!%[;$S9!$|g%f6Q5RO3S9DQ12Q!&hL%Q14Q3C!%N0$O2S9E!#fr$6O2S9F!#fr+6O2f<O2S9G!s:%!%Nc$Q19f6f7O2S9H!%23|9fy!#f}%!um'LO3S9I!#X~%!#X@$y!#X@29JO2S9Kf5f7Q1:fy!&jW,6f:f<f_fs!%1}/!#FG_i2d3Hp!$H$$!'2f$!#OlGO!&J%%Q8lQ1TQ!#AQ&!#uH$!#@t$!#D}5!#AE'!#Eq5!#C6'9!&~9$!vQ$d!'R|$4f!#@^3h!#@^2!#@Q-h!t,/!#D%+S9M!$6:$fef2O1Q9M!#Ds%b!t@6f!s/%!tD&fM!#B|,9N!#B|$!t/4!#\`'!sS'f!#^3&1fcfeO3O2S9!%j4%fL!'U{3cQ1BfefbQ!'Uq$efbO!'Uq5S9P!tz?!tk%c!tk/f^!td2MO2S9Q!tD&dffO3S9R!};&!sL,!&2a&1fefg!$3#&ff!%bi$4fh!s/%!v?'O!wU0fe!%Xk$!tO%S9S!{v$!t%+P!t%+hfj!yI&1fkQ1!'Pw&0!&qY$4fl!s/%!t4'S!wM/TQ1Ffif9O2S9U!t:'i2e4blc!'8~$eS9Vg01AAS9WQ2TQ1VfR!sh/Xg01A]S9Y!#4V&!te$!sO%!&}[$9ZQ9YO3Q2[!~l%Q4]!sI,2f!sl$[!sI$!sF%S9\Q2[!sI,3f2O2S9]!sI-g01B=!t,%f0!%Nh/0!%Og,!#E>%!tg&9\pB1!s;$1123f0!v#,!#Hh1SO2S9^O2S9!$hL&RQ9^O3S9`eS9aQ9!&f40o!#<G$b!sR&T!s=-3S9ceS9dQ9c!#onD7[O1S9eO1S9fO2S9gfrO3S9h!sQ07\O2S9i!sA%j!#XSJ9gQ!#on6!t@%kO1S9l!#onm9fQ9l!#HCQ9eQ9k!#HCJ[Q7!&U5&7[!#HC$mO<OBfrfr!#Jl%rO2S9nO<f>O4S9oQ9j!#oq/7>O1S9p!#U}+s!#9/%qO1S9rO1S9sO3S9t!wC&7?!v#$lQ1LQ9qO2S9u!#jO,9vO3S9w!#Z_B9!$=o$>O!$=oK>Q7!&W@%Q7>!u_%xQ9s!#p-%!t{%yO!#p-B9rQ9y!tAJ9qQ9q!tA&9q!tA%zO<O<f@O4S9{Q9w!$=u8u!v_&|O2S9!$<>09!$<>2!sK%~Q9!$<>-9!$<>/9!$<>,:0!$=u+v!t5%:1O2S:!#X$$!$=u,w!#>G2:3O2S:4!t]0!s:%5!t`0!s:%6Q:3!t`-:3!t`/:!$hR,:7!#q$/x!tE48O2S:!#R_$!#q$6zf_O!#q$-::!#pY%:!$hk,!s;'!tw'=!s8+S:<Q::!#q$1:!$i?+:<!#q$,:=!$>B+{f`O2S:>!tI/?!sz'@!y0'!$>Ha4X!$=ZR!#8g&!#DU-f0fc!#;2'B!$=K~!$=K$!t0&JO4Q!#9o$9YQ9X!%Dm$!s4%2T!#80%mf:!#<G$!s/&EQ1Uf0Q1Ffj!%{,$!vw%A!#@a%1Q!#9&$!#8U4!#4F$!|c59}Q:0Q!{E%:4Q:7Q!yb5:;Q:=Q!w{+!wx3!'?<-!#MhA!#PB+CQ36!%J9IS:!#Po$!#?P$!#E5%L!%Iu+S:Cf0f|fIO1O1!s_$!$?~~!tU%l!#A#69YQ!#@g+eQ9T!%Ao+fi!s2%!%f~$f4Hint!s4$f!%h#B!&%-$2Q13!#FS/:D!tX$1fdQ1Bfffc!#E\%ffcO!#E\3S:E!}v'fN!#FF3eQ1Bfgfd!sh&gfd!sh5Q!#DA$3fP!se4hQ1Bfjfg!se&jfg!se1S:FO3S:G!#Df&Q1Bfkfh!sU&kfh!t<3Q9VQ!#D-$9XQ2U!#31&!#Cr&9ZQ2UO3!$8V$!v%$H!#Cr%13!#D4%:I!sR'[!sR$!#Cr%:JQ:H!s@']!s@-g01B]!#CiC!%$E%!t^&:J!z<$`!s+$N!#Ci/!}:~!}:'!#67W3=!#VV+=!#67O3YQ3A!#676!#65'c!#67~!#67;2U!#67-2U!#67'Q1Bfmfj!y{&mfj!y{1f:O4Q!#64,!#Rb=n!#Rb/j!#;-$K!#Re-6x!%^d$!'y#%!#`p,!&'m${!%p:/:L!%,v%FS:Mg01C=!xM$K!sv33!t]-0!t`0o!t`0k!t`%N!sf%!s;$1i2g1i!s7$g!sw+7N!#oO'7TQ:M!#KO1TO2S:OO2S:!#Qe&SQ:OO3S:QeS:RQ:Q!#KO/p!#9n$!'{>&U!s=-3S:TeS:UQ:!$m3$!$]l&:L!%Cl+S:VO1S:W!#3K%!'t^$:WO3S:XeQ:XQ1j!s+$!x9%!$tq'!#Av$VO2S:YO3S:Z!$uXR:WQ1rQ:VO!#G=J:VQ:V!vI&:V!$\n$f0O4Q:ZQ1j!wl1!wi-s!wi0o!#Y/,!wW$9rO3S:[Q1kQ9rO1S:\O!#D4$[Q9uO2S:]!#N+,!#Lm0!#Pp&6jQ:I!#oJ1:^Q:[Q:!#Kv&:[O2Q:\!se/9yO1S:_!#MGRrQ9yQ9zO<S:`!$c?$Q:]!#Ph88;O1S:aO1S:bO2S:cft!$gM78;O2S:dO2ftO3S:e!#PmJ:c!#Pm7!tE%fO1S:g!#Pmm:bQ:!$&bR:aQ:f!yuJ8;Q8;!wu&8;O2O<S:hO<S:iOBftf!%VE%ftO2!#M+%:jQ:e!$zG5u!#J53kO1S:l!#Q+%9|O1S:mO1S:n!$gb1:kO2S:oQ14Q9!'\I,O3S:p!#PtB:l!|]$k!|]MkQ:k!z]'kO2O<Q:n!#Pq&!tr$qO!#PqB:mQ:q!#PqJ|Q9|!#Pq&|!v~%r!}z$BO4S:sQ:p!#Pq8w!vd&tO2S:u!#O:0tO!#Pq0!sK%vQ:t!#O7-t!#O7/v!#O7,w!#Pq+x!t5&xO2S:y!sy$!tP$9JO2S:!+#-&9K!t>0!sC%{Q9J!#R1-J!t>0{!t>-|!#PO/z!y@4}O2S:~!tK,:VO!$|/0!s7%!t#%YQ:V!u]/V!tE0Y!tE+!s2$!#Q=,|faO!#Q=-;!'c@&;1!t:,;0!#Q=2!sM,2Q;!'RO2;0!sQ+;2!#Q=,;3!#Q=+}fbO2S;!'5F-;5!sz'6!%gO/!#zw'5E!&f_;!&]_D!#t[ED!vJ$LO2S;7!#ut`4w!#tsF!t4+!#uia!'dk%!$_N4!s[?5cQ2G!tQ-!$\UP!&Vr-9f1!vT&8Q12f3Q;8O2Q3[Q!$Ye$3Q48O2!sH$!#rtE!&Vi'p+01A!%Yq+!s5$fffzp,4Hm!#O#'!#qqgh3HB!#qq$!'~|$!#Pm73Q7T!u;$eQ1kQ7UO1S;9Q6C!s=$RQ:QQ!#B9%!#fb1!#D^<t!#?s/p!|1%:!v}$!#D^%!s2$!#@$+;;Q:\O2Q!#?m?:^Q;;Q;!#:\&;;!#?S$:_Q!#>b-!#:N$!#6g4:uQ:wQ!#5I$:zQ:|Q!#40%!#La,;1Q;3Q!}[$!%^i,!wg$!%^l/!wy%z!$nRq!wi<!%=?$3Q;9!wm$!#Gn1UO2S;<!#4F&fTQ;<O3S;=eQ;=!#Gh/qO!#SI&0fV!s:-3S;>eQ;>!xO6:b!t@&3Q:d!{q&?!wiA!#@O$:iQ:LQ:L!#<h&L!%#f&Q;?!ySBv!yS0rO!'dQ&!yP4:mO3S;@Q1kQ:mO1S;A!tx%!#GF7u!s|/S;Bfq!#GI2:mO3Q9~O2S;C!zDB@Q;!$`y%Q;@O2Q;A!sK/!#?8-!#CHJmQ:qQ!#>g%6O4Q;C!#Fk8:1O1S;DO1S;EO2S;Ffv!#Fk1:2O2fvO3S;G!#F`J;F!#F`7!t:%HO1S;I!#F`m;EQ;I!v>R;DQ;H!#CxJ1Q:!#uK&:1!%'G%Bfvf!$>x%fv!zJ$BO4Q;G!#FW/:3O1S;J!#F@%:tO1S;KO1S;L!w&+:6Q14Q:v!#F5/;M!#F5B;J!vo$3!#F5L!#kg$!u;%3O2O<Q;L!#F5%!tg%N!#F5C;KQ;N!t>K!s%$!t>&t!vS&<fDO4Q;M!#F/8y!#CS$;O!#CB1!s7%!#Dl,;OO2S;PQ;O!#CM,;O!#CM-;PQ!%Ae4z!t/&QO2S;!'?1$!#ot,{!#E+2;S!tW3S!tW3SO2S;TQ;S!tW/S!tW0TQ!%B/7|!t<2O!'`T2!#EN+~fcO2S;!&<,-;!&683;!&683!s8'S;WQ;V!#EN2VO2S;!#WE&;W!#EQ+!#EN'p+01@fdO!%BT6!%#[Hu!&bqC!s+%6!&Jh/!&Wg,!$AC85Q3xO4!sZ/!&X3G!${bKPQ!$?r%;!$zDK!t&?;Y!#Dl/!srC!'[=x7GQ2G!$|e+S;Z!%%U%!#F~F!v<%!u8+S;[!$|Zg!$<f53!$PP$!&FP$:LO2Q!${T$8:!+NB$3f4!#GD<!$;@HG!#Ba'C!'$A$7Q1:!s5$!#Bk&!#>-7!sH&!#?/,~O!$8Z11XQ1J!t#&!+[w%f<f=fhf|!&ZK/!#C_ei2i2H!#HV$i!s+$!#Ck5!s+$Ji2j2H!s8%jflfiO1fXfiQ9_Q9`Q9bQ9c!$R129hQ!$/QO9i!$/1n7\!#`hReQ7\Q!$-P,!$-F&!$-C%9tQ!$,BG7?Q!$+\$9v!$+OEuQ!$'n+!#ora!$E\'!$E_9!$P}64FO3S;\!&[:@5GO1S;]O2S;^Q;\!&[:E!#6v+!#754!s+0!xI$7O2!$QE-!#7k/!$Puf!&ZM=7Q!&Yxb5N!#71f!&YK[;Z!&YN:;O6S;_!uQ]!s|9<O6S;`Q!&YljGQ!&Zh'!&Ya-!$N_`i2k4__x!sL%k!#8s%B!$Nm+i2l4__p!+'?$lS;a!|HE!#CD+4f6!#Av-b!&Z$,5Q;!%#8&f7!s:'!&Z$-5Sf9O2!%kc$6!s]+3f8!%74&Q;b!{t$=!sk%?Q13f6!&^0$;c!#BV&Q1L!sd$;c!$N~E!#:jH!$O+$k!#:v$!s+$!$O2%!s+$lS;df0Q5TQ19f~!%7=&fy!#CL&!#D8%5O2Q;4f1Q1:f~!#W7',1Mfyf2fSfdfvfx!&Z%$!#9V$!$nK~!#W?$!#:G$!#>?$!#zv1:N!$iT';eQ17Q7U!#zY%O!s=$Fg01D`Q!sB'!s@$!$ip51XQ74O1S;fO1S;gO2S;h!x]$2T!wt+Q1E!#U4&i!s8$!s5$!#I--!sL'1O1O2g01FAf0O1f1!$&^;1Q2TQ;i!we$1f0!$jA/q!#?D%!$jA$m!#?D&212J!sb$W!s+$gO!#~J%fYfjQ:PQ:QQ:SQ:T!$hh3!#I~$!#Tq$\O2S;jfs!#U119uO2S;kfsO3S;l!#U4KjQ;k!#tNl\Q9u!#wtU!#<p%Bfsfs!#T6%sO2O<f?O4Q;l!$EV0]O1S;mQ3jQ:aO1S;!#sH+7^Q14Q:!&>'-;oO3S;!#s@C;m!sc$!$E1H]Q7!&6/%Q7]!#T+$nQ;o!#s-BaQ:dQ:hO<O<fAO4Q;!#rJ6:!zJ$!#oS-!#52'Q:2Q:!%We,Q:1!#oS/2!#oS,v!tR$!sx%!%ne2:!%ne+:9Q:!%ne-:!%ne/:!%ne,:!%Z46!$A7&!$BW,?!#Qp/:@Q:?!#Qd1:?O2S;q!sH+!#Qd,;2Q10Q;aQ!#5B+p+01@!#5E'!+W'&;XQ;!&h;%+01@!#5?/zf2fTfefwfy!#5?~!#5?4Q1L!~+%O2Q2hf;fkO!+^X,;fkO3S;rQ2kQ;r!sK%!sB'<flO3S;s!sB$sO!$W+%Q1Bfpfm!$2R%pfmO!$2R0=O4!s?%=O!$=H$Ffmf=!$Yl'!$?H&=fmO3S;t!$\[%!~H%!$/O%!$|d;uf[fq!%,='!#M:$2!#M:2:mO!#d~6;B!sQ9!#4^+Bftfq!uN&tfq!uN/S;uO1f2!uQ%tf!$yt&Ffqf!$Zn'i2m5HtailpB112mi2n2H!,+W$n!#7?%!#=:'n!yN%n!&p`'!ul@tfZfp!ul2p!uA4a!ul/;:!sB3!$ba+!uV$sfp!uV1vO1S;w!sG$!wf$0!u|-!u`&qO!$ao0;x!sy&;vQ!s2%!$8l1;u!sk/!u0%!$8['!#m#0ZO2S;y!v%'fYQ;yO3S;zeS;{Q;z!#m&/vO!#B7+[!s:-3S;|eS;}Q;|!$Z:D;OO1S;~O1S<0O2S<1fy!#:X1;PO2fyO3S<2!#:UJ<1!#hc7!t:$<3O1S<4!#hcm<0Q<!%>4R;~Q<3!#9HI;OQ;!+F8&;OO2O<S<5O<OBfyfy!#;V%yO2O<fEO4S<6Q<2!#hi0}O1S<7!#hi%;QO1S<8O1S<9!#hi+~Q14Q;R!#hi/<:!#;^B<7Q1r!t-$!#gQJ}Q:!'XP%Q:}O2O<Q<9!#hi%!tg%;O!#hiB<8Q<;!vYKQQ;!$=a%Q;Q!#hi'GO4S<<Q<:!#hl8|!#g;$<=O2S<>!#;d/<!+4W'!#fa%!sK%?Q<=!#;o,<=!#;o-<!&&G+S<@!#hr+}!#g4%S<A!sv$!#ho,~!#ho2<BO2S<C!tZ1B!tZ3!sK$DQ<!$td-<B!tZ0D!tZ-E!#hu-!#<9%!#hx1S<F!t-$!#h{5p+01BffO!$/N-<!+]$%S<H!ty,!s;'!tz'=!s8+S<IQ<G!#>@1<G!t|,I!#>=+S<J!#h~/CfgO!%q+4<K!y#&!$Te[FQ3<Q2F!$TZGQ!|$&0Q2YQ2Y!$TQ&f0p+01D!$'2$!$TT~!$TT/Q;v!#9H,EQ2!+y<%eQ1FfpfpO2S<Lg01G^fpO1O6g01H@Q;vQ5DO2Q5C!s1%Q!#86$!#7d4!#3^$!|D5<>Q<@Q!{%%<CQ<EQ!yI5<HQ<JQ!wbH9!#WO;!#Xr@;[!#X;B!$2KF!xe,!%$UBLQ!'3H1!y@FOQ13!$24%!#Q0+3CO!|4$3C!'1<8!yf4fEfF!$Q3~!$Q3&!&]j';w!yn0<L!yn+BfsfpQ;wfpO4g01H`!s6&O3!$[D%!&Wh$nf>f0f=f<O!#[W$!&\~';tO!$QD%fqf>O!'B\-Q14frf?!#A,'of?O2S<M!#A0-!$Y-%1Ffnf>O2S<NQ!$v'5F!$X9$!$v$%!&3K&2f1O3O1S<O!w0%Q2kQ3!t=$!s\'2f1!s\&!sH%S<PQ<O!sF,3f2!sF0g01J>!$v8Q<!#Z{$!$v8+of?g01J_Q10f?fof1O4!$dn6<N!$dn7sf@O1!ws%@!#CrDYO2S<Q!#CI'XQ<QO3S<ReQ<R!#Co/u!#Co,Z!s:-3S<SeQ<S!#ClD:xO1S<TO1S<UO2S<Vfx!$,Q2yO2fxO3S<W!#ClKV!#Cl7!t:%XO1S<Y!#ClnUQ<Y!#ClQ<TQ<!&DNJ:xQ:x!#AQ&x!$,Q'xf!s;&f!s:$fDO4Q<W!#Cf/9JO1S<ZQ3jQ!#Go$[!#C^+{Q14Q;P!#C^0\!#C^CZQ1r!s~$!u3J9JQ9!+rz%Q9J!#C^$[Q5zQ<3!#CVC!#G1$<5O<O<fFO4Q<\!#Bu8{!#AA%]O!#WX0!s7%!yb%l!s7'S<^Q<]!#A>-]!#A>/^!#Wc+<!%Cb$!#B],}!#B]3_!tB3_!tB3_O2S<`Q<_!tB/_!tB0`!tB-!'Fg$!#B59Afe!#@j-S<a!#Y@2!s8,!tR%=!s8+S<bQ<a!#B22!,S^'Q<b!#YI,<IQ10Q:BQ:C!#9[$CfO!$mn~!$mn1!#8/%!#88,9Y!#9S&<M!'0W-Bfqfn!#S:%qfnO!$k:0<cf>O4g01K?S<d!sQ$<cf>f0O5!%WVJi2o3Hlb!s3$oi2p3Hu!s3%p!w%'Bflfi!tQ&!#i'$!#Ye-9!#W:$!$p/-2U!$p/Iq5Hleaf!s5$q!$p0F!sD-211000!s'$Q1>Q8if!%?I$!%?u&!%V6&!%8d%1!%9_0g!%9_5!%XY'gO!#Zv,!u:&LfQ!#;_$O6Q8o!uG+mQ8mf2O6Q1TQ!%Xy%gO3g01L^S<eQ!%Y4+O6Q!$Zd'f!#K421f!#>v&!#ZH&!%[y$5jQ1!,X}'4fb!#>Q$Q3M!{X%!|1%!$'R-!%Yd&!,`94S<g!%[jE!sf%=!sf0S<h!si'iQ17Q5iO3S<j!sV,6E!&^q0!#;G+5!%V$$<k!ve$!sx+O!&_1,<f!%[C3d!sD/!tn&!u4$!v`%fe!vS&S<lO3S<mQ<h!#AQ,8pQ<i!uF/fd!v,8n!uB%!sP$!#pK5<l!u&%!%[=-eQ1IO2S<o!to,!#C&$0!vJ,p!tF,fQ50!uk-!%Zg4FQ<o!v2/!x%%IO2f5Q1If7!%rM@1!%Xu+8EO2S<q!#5P%!s;'GO2S<rO2S<sQ!%Xz$<q!s+$rQ!%Xr?!%XR%94!%s'%8b!%V9'<s!#@u58NO1S<tO2S<ufk!#@m17xO2S<vfkO3S<w!#@pKuQ<v!#@PltQ7x!#@PQ!%s/,Bfkf!$cT%fkO2O<f7O4Q<w!#?r/69O1S<xQ3jQ8yO1S<!#`\+6:Q14Q7!$Ar,S<zO3S<{!#?uCx!sc$!#?pG69Q69!ys&69!#?p$yQ<z!#?kA!%\I$9!#?k$9O4Q<{!&#W6w!#>E1!s7%!uU%|Q6w!#>:,6w!#>:-6|!#>:+7X!tR$!sx$8Z!sx2!s7%!sZ$8[Q8Z!sx-8Z!sx/8[!$D\8q!#@J3|O2S<}!tB$!#?V,!'s[3!$&88!%\r9!s+%98!$24/!$2j<97!%\H~!%\HN9?Q3<Q!%[m-!%Z|d?!%Z|22HQ!%Zt%<~!%Zt~!%Zt8<~!%ZtM!%ZGD!%YV,!+;W&!%YV~!%YV49CQ9DQ9EQ9FQ!%X8&Q5Rf6O2Q!%X0~9fw!#yQ$9IQ:5!%WY&w!%WY3]fq!%WYl!s+$!%WRV<jQ1TQ!#=f&!%WR7F!#=T%!,z_7<lO3S=!w:%!#BH&c!s]&4g!#BH,=!%WZ,!#BG'!&xz/f!#@v2!#tY'=!+y%%fbQ=!#?8&3M!tB,!t&%cQ<p!#@Y,!#7s$<f!#>Z%=fIO2f4fIf9!'Bx,<f!#DI-!#CE%!td0e!td5eQ=0fNO6Q<!$ir+mQ<kf0!#FI$!#Cp%jO3Q<eQ!#C~+!#FD'6D!#F8&1O6!u=$!,}b%f1fKO3S=!wK&f!%[=$[!&Gu$!'ea,!w0%!,~Y2LO3Q1LO3g01NC!sB2hQ8uQ8veQ8vQ8wQ8xeQ8x!#Yx88{fl!#<m'8}f!xP$4!#?cJ8{!#YU77zO1S=5O1S=6!&BAnzQ=6!#@'RyQ=5!#=K$Bflf!+_G%flO2!&4D%=4!$2:0|O1S=7Q3jQ6cO1S=8!$2:+~!t_$g!#Xw/=9!#@$B=7!v1$|O!%PGK|Q7!$}9&7|O2O<Q=8Q5zQ6lO!#XwB!'<L$6!$f#$:O4Q=9!#@257T!#?81!s7%!u\%XQ7T!#?8,7T!#?8-7X!#@2,!{4%!sx$<|!sx2<!%PE+<}Q<!%P:-<!%P:/<}!sx-!{Q%!#X@0!+?g&!t,,!s8,!sV$5>Q5=!#Ws15!#w&+5>!#Ws,7BQ!&?e0x!|C+r!&_i~!&_i$O4Q1!,Sz,!~12!#42%hO!$6`$!'G<$!'Fg4!'@r$!'<m4!%z/TQ1!+\\:!$^Z&!s6;!s<&2!+]&-!s2/!$_$dEQ2G!+7s+!#BZ_5A!&^f/!sr+35!$\bI!$\J&38!#7_&!zq$f3!#?&9Gf0Q3@!#7Y4^O3f@fA!y~~!y~&i2r2Hm!s2$r!u8$Zf2f0f1O7i2s2H!&=^$sQ2kQ=3O1S=:eQ=:!#>I&\fff2O!&WN0BQ1\p,2tfO1Q1KQ1CQ1LO1f3!#n8$012FfO!#os%!sR$ffO1fLQ1Cfb!$6J%<d!s=5!#_b$!}]&1\g01OjS=;g01QFS=<f!t<$!su4O3!#\`$Q1\Q=;Q=<!tg+!tt9!sV'!'Rf,\Q8i!si'1]!sC&i2t3Hy!&YS$!%PX$!'{S,1^!#4,'!%Ho'K!#3i%1fbfd!#4-+fK!%O73bQ1Bfdfa!#aP%dfaO!%o>5!w5&!#_t%LO3f]Q!%p;$9QQ9R!sE&e!+RN$LO3S==f!%mk/!$o?&1fgfi!%mk'j!%mk-8!sb&!uP$eS=>fSf7f6O2S=?fh!#bO+!s+$!%SP60!#bF2Q9PQ12Q:DQ:EQ!t`%3!%or0!t`%Q1Bfiff!uy&i!xK%!uy1!u#%Q:GQ=>!#AJ%jf7O1Q8<Q=?!%Rs&:F!#VS$d!s4+!#tb1QO2S=!'G''fPQ=@O3S=AeQ=A!#tb/mO!#tb+R!s:-3S=BeQ=!&]T9;hfp!#ZX26O2fpO3S=C!$LdKh!#Ap84O1S=DO1S=E!$zrngQ=E!$95RfQ=D!#@AJ4Q74!#@A&4!#tG'pfp!#BN%pO2!':#%=C!#BN/<|O1S=F!$9/%78O1S=GO1S=H!w&+<}Q14Q79!#BV0I!#BVCFQ1r!t-$!u;J<|Q<!#BV&<!#BV%H!$9/%!tg%!#uC&!#B^<=GQ=J!vSK8Q78!vS'8!$9/'>O4Q=I!#C<59qO!#BB0!s7%!vB$9uQ9q!#BB,9q!#BB-9u!#BB+:!td%!$NW$k!sx2:!,$$'Q:oQ:k!sx-:k!sx/:o!#\H8v!$8+3!t<$!$y~6xf!+,\/S=K!#Cn2!s8,!|z%=!s8+S=LQ=K!#Cz1=!#77&0Q=L!#Cz,!%@H'yf^O!$yu9!$a2E!,;o:jQ;]O1S=MO2!s?&;^Q4FO3O3S=N!$jr7;^!$kB,!&{I,=O!sP&!s/+!t;5=!-Ka$=N!$kG5!$kK@!s7/!$k9$8O2f7!#CH,!&=d83x!#_s~!#D5@!#^o0!+`%%=P!'Tg$=QQ!,H:-!sqB!sk'4!'o,$=RQ3<Q=!$6_+!to;!+E+B!so%!'Wd+!#_7E!v@;!$jFBLQ2E!ucH5O!sS$C!#`qK!#dX:6Q!$mS]!$;TE=P!uF';`!#I]a!,C+$!xU%99O2!#JYf!']0$=R!#era!{IE4Y!,3R'!,1x,!$q38=O6O!$r-q>O6!ttBM!$q\1!tN+!'$z-O!%'Lb!#ft$ki2u4__x!sL%u!s+$!#g00B012li2v4__p!+EO$v!#7kJ!#;5+4f7!#9u-S!#J0$<Q10f6Q=!%6B&f!#O[&6f2!#9G&A!%MQ$!#;1,9Q1R!&Yj$!#;u%!sB&f3O2!'%f$!$Bj%f:!$r7&9f7f!+qF'f6f;O!$r]&14f!#@{,!sX$A!tZ%CQ13f9!$\9/f8f9!'&bN!#iqZ!$ru$u!#i}4!s+$!$^G$v!$r~'|!''=':>!#<V&3fw!s1&;qQ:>!$s%$|!$dh/wfGf2fFfQfRfbftfv!$dn$E!yW$!#Z7~5O6!#Lm3!$05]!sF$!$,w%O<i2w4Hpos!t:$wi2x4Hsz!s4%xi2y:Wdad_othe!-Q;$yi2z:Wlen!s:-zi2{9!s:$same!s9${i2|7Hdadvi!sr%|i2}7Hxaft!s[&}i2~5Hx!sF'~i303HdxpB2130i315H!,zT$2131i323Hdl!s3$2i335Hp'!+eL$33i343H!-PO$34!v3C!s+$D!sL7!+eH/353Hdr!sy$5!sy?!+eD$212!xr%3i364Hwlt!tw$6i375Hzero!so$7i384Hout!s4$8i393Hov!s3$9i3:4Hblc!s4$:i3;4Hrng!s4$;i3<5Hdadk!s5$<i3=5Hroo!sm%=i3>4Hle!x<$3>f7!-v5&f2!u-$8i3?6p1_leni3@7p1_rooti3A7p1_dadki3B6p1_rngi3C6p1_blci3D5p1_ovi3E6p1_outi3F7p1_zeron4!u{$!v&&8113?13@13A13B13C13D13E13Fi3G5Hcase!ti$Gi3H5E!-#n&3Hi3I4Hin!uv%Ii3J2Hh!s2$!wi%!$z~$ei3K2!vB&Ki3L3!vA'Li3M1!ux%Mi3N1!sa%No").
Qed.


Lemma pass1_dad_len : forall h t blc ov,
  hmaxf + 1 <= h < HEAP_SIZE ->
  Pass1Inv h t blc ov ->
  0 <= t_len t (t_dad tf (hp3 h)) <= M.
Proof.
  intros h t blc ov Hh Hinv.
  pose proof pk_hmaxf_lt as Hwlt.
  destruct Hinv as [Hlen Hroot Hdadk Hrng Hblc Hov Hout Hzero].
  destruct (bp_ord _ _ _ _ _ _ _ Hpk h ltac:(lia)) as [Hdr [p' [Hp' Hp'eq]]].
  destruct (Z.eq_dec p' hmaxf) as [Ehm|Hne].
  - rewrite <- Hp'eq, Ehm, (bp_root _ _ _ _ _ _ _ Hpk), Hroot. lia.
  - assert (1 <= t_len t (hp3 p') <= M) by (apply Hrng; lia).
    rewrite <- Hp'eq. lia.
Qed.

(** ** The walk *)

Lemma pass1_walk : forall fuel h t blc ol sl ov,
  hmaxf + 1 <= h <= HEAP_SIZE ->
  HEAP_SIZE - h <= Z.of_nat fuel ->
  Pass1Inv h t blc ov ->
  match gb_pass1 fuel k hp3 maxc1 M base extra stree h t blc ol sl ov with
  | (t2, blc2, ol2, sl2, ov2) => Pass1Inv HEAP_SIZE t2 blc2 ov2
  end.
Proof.
  induction fuel as [|f IH]; intros h t blc ol sl ov Hh Hf Hinv.
  - cbn [gb_pass1]. cbn [Z.of_nat] in Hf.
    replace HEAP_SIZE with h by lia. exact Hinv.
  - cbn [gb_pass1].
    destruct (Z.leb HEAP_SIZE h) eqn:Eg.
    + apply Z.leb_le in Eg. replace HEAP_SIZE with h by lia. exact Hinv.
    + apply Z.leb_gt in Eg.
      rewrite Nat2Z.inj_succ in Hf.
      assert (Hdx : t_dad t (hp3 h) = t_dad tf (hp3 h))
        by (apply (p1_dadk h t blc ov Hinv); lia).
      rewrite Hdx.
      rewrite !if_ltb_min.
      pose proof (pass1_dad_len h t blc ov ltac:(lia) Hinv) as Hdl.
      assert (Eov : (if Z.ltb M (t_len t (t_dad tf (hp3 h)) + 1)
                     then ov + 1 else ov)
                    = ov + ind (Z.eqb (t_len t (t_dad tf (hp3 h))) M)).
      { destruct (Z.ltb M (t_len t (t_dad tf (hp3 h)) + 1)) eqn:E.
        - apply Z.ltb_lt in E.
          replace (Z.eqb (t_len t (t_dad tf (hp3 h))) M) with true
            by (symmetry; apply Z.eqb_eq; lia).
          cbn [ind]. reflexivity.
        - apply Z.ltb_ge in E.
          replace (Z.eqb (t_len t (t_dad tf (hp3 h))) M) with false
            by (symmetry; apply Z.eqb_neq; lia).
          cbn [ind]. lia. }
      rewrite Eov.
      destruct (Z.ltb maxc1 (hp3 h)) eqn:El.
      * apply Z.ltb_lt in El.
        apply IH; [lia | lia |].
        eapply pass1_step; [lia | exact Hinv | reflexivity |].
        left. auto.
      * apply Z.ltb_ge in El.
        apply IH; [lia | lia |].
        eapply pass1_step; [lia | exact Hinv | reflexivity |].
        right. auto.
Qed.

End Pass1.

Print Assumptions pass1_entry.
Print Assumptions pass1_step.
Print Assumptions pass1_walk.
