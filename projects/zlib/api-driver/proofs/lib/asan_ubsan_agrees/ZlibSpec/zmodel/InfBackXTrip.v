(** * spec/zmodel/InfBackXTrip — BK_EXTRA: inflateBack's fast trip keeps the output buffer's bytes (g-residue,
              ;        's        piece)

    [PF N f]: the output buffer is [N] long and holds a byte at EVERY index.  Every write of inflateBack's fast trip
    is [wrap8 _] or a value read from that buffer, so the trip keeps [PF] ([PS_trip]); a break carries a message only
    with mode BAD ([MS_trip]).  One structural pass over [dolen_bk] / [dodist_bk] and the copy loops. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateInv InflateInvTbl InfBack.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InfBackXTrip () := KReplay.lz_vm "##xtI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffs00C!t%k<InfBackXTrip2PF!t#{S!t#l7!t#&9dodist_bkC;!u&w1P5PS_if!xs<4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4land!w1plateState7code_opK!zY?2!sD=8positive!sKI3!t6@1!|o<4bool!|1z5fstep00!wb=ltb!wDl6ZIface6wrap32!tB=su!tBm!ud1_out!t%zdrop!t%x9fset_dis!u0y6f_bits!|qy9!|q$!t-}8!t-$val!}7G1!xhzpull!{3=add!w~{!y&~_hol!u-y5zmask!t%yx_beg!#9|<and!#3_x7x_whave!wSyx_saneK!#8N}2!v4yfset_!#5lm!~Y03BADK!xY;6option!~Qn!#:Z%QMSG_invalid!}6$ance_too_far_back!wn~!uEn!#DI&<copy_tail_bk!t+t>!t+$while3!t-o!}23nex!#5_x4f_!#=l~_from!yGx7fromptr!#;;y7x_wsiz!#5Gx5f_len!zKt:!zK$op!zG{8!x@$len!x?~tr!#7Rm!v7';!v7$do!}Yp!#N$5at!t+y;is_distcode!#8>rI!#8>7!t8$!#SQy8PS_brea!#TZ}F_op!u5}F_!#Lz$!t/z7PF!#Fw$!v=~if!u4~_pull!t-}S_con!v<|<PF_!#>q'!t3{>!t3'!#>x$!wR~_from!t-{:!u='!{s}6PF_len!t,{;!u8'do3K!#g#?2!#8%o!tQ+2MS!tF25Logic4True01!~b|MS_if!tH82or02I!s@8eq00I!#KXB0!#KzC2K!t+;!#Iut8dolen!#AH~t!#_Y{!#Pm%!#b}s7arr_se!#Jo|!u$t5wrap8!}WA!#I~x9fpull2_if!#K,zd!#[to!#Df/:is_len!#Deo!t/04TYPE!x[sO!#Eh-literal_length!#En~P9MS_!#sN$!#5n;1".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition WB (a : arr) : Prop := forall j, 0 <= arr_get a j < 256.

Lemma WB_set : forall a i v, WB a -> 0 <= v < 256 -> WB (arr_set a i v).
Proof.
  intros a i v H Hv j. rewrite arr_get_set. destruct ((i =? j) && arr_inb a i); [exact Hv | apply H].
Qed.

Definition PF (N : Z) (f : ffs) : Prop := arr_len (f_ob f) = N /\ WB (f_ob f).
Definition ffs_of (st : fstep) : ffs := match st with FCont f => f | FBreak f _ _ => f end.
Definition PS (N : Z) (st : fstep) : Prop := PF N (ffs_of st).
Definition MS (st : fstep) : Prop := match st with FBreak _ m g => g = None \/ m = BAD | FCont _ => True end.

Section P.
  Variables (N : Z) (x : ffx) (s : inflate_state).

  Lemma PF_fdrop : forall f n, PF N f -> PF N (fdrop f n). Proof. intros [] n H; exact H. Qed.
  Lemma PF_len : forall f v, PF N f -> PF N (fset_len f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_dist : forall f v, PF N f -> PF N (fset_dist f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_op : forall f v, PF N f -> PF N (fset_op f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_from : forall f v, PF N f -> PF N (fset_from f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_out : forall f v, PF N f -> PF N (fset_out f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_in : forall f v, PF N f -> PF N (fset_in f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_hold : forall f v, PF N f -> PF N (fset_hold f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_bits : forall f v, PF N f -> PF N (fset_bits f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_pull : forall f, PF N f -> PF N (fpull x f). Proof. intros [] H; exact H. Qed.
  Lemma PF_pull2 : forall f, PF N f -> PF N (fpull2_if x f).
  Proof. intros [] H. unfold fpull2_if. cbn. destruct (_ <? 15); exact H. Qed.
  Lemma PF_if : forall (c : bool) f g, PF N f -> PF N g -> PF N (if c then f else g).
  Proof. intros [] f g A B; assumption. Qed.
  Lemma PF_lit : forall f v, PF N f -> PF N (fset_ob f (arr_set (f_ob f) (f_out f) (wrap8 v))).
  Proof.
    intros [] v (L & B). unfold PF. cbn. split; [rewrite arr_len_set; exact L|]. apply WB_set; [exact B|].
    apply wrap8_range.
  Qed.

  Lemma PF_cp1 : forall f, PF N f -> PF N (cp1_bk x f).
  Proof.
    intros [i o h b l d op fr ob] (L & B). unfold cp1_bk, PF. cbn. split; [rewrite arr_len_set; exact L|].
    apply WB_set; [exact B|]. destruct fr; apply B.
  Qed.

  Lemma PF_copy_op : forall f, PF N f -> PF N (copy_op_bk x f).
  Proof.
    intros f H. unfold copy_op_bk. apply (loopZ_inv (PF N)); [exact H|].
    intros g Hg. cbn [snd]. apply PF_op. apply PF_cp1. exact Hg.
  Qed.
  Lemma PF_copy_while3 : forall f, PF N f -> PF N (copy_while3_bk x f).
  Proof.
    intros f H. unfold copy_while3_bk. apply (loopZ_inv (PF N)); [exact H|].
    intros g Hg. destruct (2 <? f_len g); cbn [snd]; [| exact Hg].
    apply PF_len. apply PF_cp1. apply PF_cp1. apply PF_cp1. exact Hg.
  Qed.
  Lemma PF_copy_do3 : forall f, PF N f -> PF N (copy_do3_bk x f).
  Proof.
    intros f H. unfold copy_do3_bk. apply (loopZ_inv (PF N)); [exact H|].
    intros g Hg. cbn [snd]. apply PF_len. apply PF_cp1. apply PF_cp1. apply PF_cp1. exact Hg.
  Qed.
  Lemma PF_copy_tail : forall f, PF N f -> PF N (copy_tail_bk x f).
  Proof.
    intros f H. unfold copy_tail_bk. destruct (negb (f_len f =? 0)); [| exact H].
    destruct (1 <? f_len (cp1_bk x f)); [apply PF_cp1 |]; apply PF_cp1; exact H.
  Qed.

  Lemma PS_if : forall (c : bool) a b, PS N a -> PS N b -> PS N (if c then a else b).
  Proof. intros [] a b A B; assumption. Qed.
  Lemma PS_cont : forall f, PF N f -> PS N (FCont f). Proof. intros f H; exact H. Qed.
  Lemma PS_break : forall f m g, PF N f -> PS N (FBreak f m g). Proof. intros f m g H; exact H. Qed.
  Lemma MS_if : forall (c : bool) a b, MS a -> MS b -> MS (if c then a else b).
  Proof. intros [] a b A B; assumption. Qed.

  Ltac pf_step :=
    match goal with
    | |- PF _ (copy_tail_bk _ _) => apply PF_copy_tail
    | |- PF _ (copy_while3_bk _ _) => apply PF_copy_while3
    | |- PF _ (copy_do3_bk _ _) => apply PF_copy_do3
    | |- PF _ (copy_op_bk _ _) => apply PF_copy_op
    | |- PF _ (fdrop _ _) => apply PF_fdrop
    | |- PF _ (fset_len _ _) => apply PF_len
    | |- PF _ (fset_dist _ _) => apply PF_dist
    | |- PF _ (fset_op _ _) => apply PF_op
    | |- PF _ (fset_from _ _) => apply PF_from
    | |- PF _ (fset_out _ _) => apply PF_out
    | |- PF _ (fpull _ _) => apply PF_pull
    | |- PF _ (fpull2_if _ _) => apply PF_pull2
    | |- PF _ (fset_ob _ (arr_set _ _ (wrap8 _))) => apply PF_lit
    | |- PF _ (if _ then _ else _) => apply PF_if
    end.
  Ltac ps_step :=
    match goal with
    | |- PS _ (if _ then _ else _) => apply PS_if
    | |- PS _ (FCont _) => apply PS_cont
    | |- PS _ (FBreak _ _ _) => apply PS_break
    end.

  Lemma PS_dodist : forall k here f, PF N f -> PS N (dodist_bk k x s here f).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InfBackXTrip ()) [] "##ERp%1p%2p'2g0000S10g000OQ!s-$10S11g001NS12g002ip,1Nf0O2S13g004BS14p,1Ng005[S15f3p,1xp,1sf2f1O5O2pB1000i201fpB1120i214here!s4$1S16i221kpB0122Q11Q12Q13f0i231H!s<$3!s+$0!s+$1Q10Q16!sN+g0076S17g008TS18g0092S19g009OS1:g009mS1;f2O1g00;KS1<g00;iS1=Q!s%'g00<NS1>O1!s$%S1?O1O2g00=3S1@O!sb%=QS1Ag00>1S1Bg00?NS1Cg00?kS1Dg00ABS1Eg00A_S1Fg00C:S1Gg00DUS1HQ1A!u#$Cg00F4S1IQ1HQ1Gf1g00GPS1Jf2O1O2S1Kg00I0S1L!s7'MO1Q1:Q!u9%Q!u4$JOS1NQ!s%&!u++O2S1OO2S1P!t;+Q1Ig00K4S1Qp,1xQ1MO2S1RO1Q!sP%SQ!s?'RO2S1TQ1Rn010!s#$2!x|%UQ1M!s:-100S1VQ!ug$LOS1Wg00LlS1XQ1V!tw&Dg00NHS1Y!s9$!vY$OdS1ZQ1OO1O2O2O1S1[O2S1\!tU&]O1S1^g00Q?p,1x!sL$1S1_Q1XQ!sC%`O2S1a!uN$Bg00RZ!vh%S8!sV%Q1DQ1EQ1`Q1_!sb%bO2Q18Q!xw$TU!sL'!x9$O2S1cg00V1S1dg00WNS1eQ1]Q1bO2S1fg00XkS1gg00ZES1hQ!{h$ZgO2S1iO3S1jg00\YS1kg00^6S1lp,1xg00_T!vj%!wC%9g00a4S1m!tK-S1n!xw/bQS1og00ckS1pQ!tH$eJS1qQ!y^$fiS1r!sc'oQ1fO1S1s!uU%tO2S1uO1S1vg00hFS1wQ!s6%xO2S1yQ1pg00iaS1z!tk&k=S1{Q1u!vI'xQ1v!sr%|O2S1}O2S1~g00l[S20!sH$FQ1~O1!wJ$~!wY&21O2S22Q1u!y%01S23!z2-!uh+sO2S24!s@-oQ1eQ!ua$Q!u\$Q1WQ!uZ,!s^&O2Q!u]&25O2S26!u%'oQ26!sN0O1S27O2S28O1S29Q1wQ!s1%:O2S2;!ta7w!tM$!v3$Q1{Q28!t'&2:Q29!sx%<O2S2=O2S2>!tt$@!yI$2!~q$S2@!sg11eQ2?!ta-S2A!t}'wQ2A!x%%2A!t|'BO2S2CO2S2DQ!w,+2D!w,%2D!sM'EO2S2FQ2?!w,3GQ28!s:3H!w#1!v|/!wP/O1S2IO2S2JO1S2K!tn$!s1$LO2S2M!v62J!v6'LQ2K!sc%NO2S2OO2S2P!u2-P!u2&P!u2'QO2S2RQ2J!tv3S!s73T!s73UO2S2VO2S2WO1S2X!sF3YQ1kQ!|}+n:!t|%pQ1]!t_'^Q1`!tU%ZO2S2[O2S2\O2S2]O1S2^!sw1!#3U$Q19!#6^/!#8d&?!#6T&!}p%2_Q15f4p!#:|%g00oW!s/%115p,1sO1!{4$L!sm%:Q1YQ1KO1Q1Z!t&&!#5S%3S2`Q1KO5S2aQ1dQ1KQ1gQ!#3m%12WO2S2bO3S2c!#710Q17Q1aQ2YQ2^!s2$cQ1jQ2Xg014AS2d!xe$gQ1ig015bS2!#5%%g017@S2fQ1\Q1Og018aS2gQ1VQ1[g01:AS2hQ1PQ1UQ1MQ2hQ1SQ1TQ1Rg01;_S2iQ1RQ2i!sC$g!t{$!uX%2ff1Q!#:U$f0O3S2jO3S2kO2S2lO2Q2lO5Q2kO5O3O3S2mO3S2nO4g01=?S2oQ2Wg01>_S2pQ2Vg01@DQ2U!tM$nQ23Q2T!s2$yQ22Q1ug01AkS2qQ1~Q21g01CKS2rQ1}g01DnS2sQ1uQ1|Q2q!u{$tQ2nO3S2tO3O2O3Q2tO5Q2hQ24Q2HQ2S!s2$;Q!|[$!s2$@Q!|{$Q2qQ2DQ2EQ2rQ2CQ2sQ2AQ2BQ2!~C0!sM$!~y+!sR$=!sR$8Q2<!sR$6Q27!t[&25!t[$O3S2u!t]%S2vO3!th'vO5Q2u!tm&MQ!|F$!t-$PQ2Q!t%$O!t%$JQ2N!sx'I!uU&w!sk'wO5!s$$2!s$$5Q2oQ2]Q2pQ2\g01FMQ2[!sb$]Q2ZQ2m!s]$!sP%17Q2_Q2aQ2cf3Q!zV$Q2jO3Q2!zV'2bQ2jO4O5O5Q!#Cp$Q15g01H1f4O1p!#Cr1e!#C64i242I!#CN$4!#Cj$f0O!s0&o").
Qed.

  Lemma MS_dodist : forall k here f, MS (dodist_bk k x s here f).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InfBackXTrip ()) [] "##>7p%1p%2p'2g0000S10g000OQ!s-$10S11g001NS12g01HPS13g005[S14f2p,1xp,1sf1f0O5O1i201fpB1120i214here!s4$1S15i221kpB0122Q11Q!su$IiS16!s:$0!s+$1Q10Q15!sF+JES17g008TS18g0092S19g009OS1:g009mS1;f1O1g00;KS1<g00;iS1=Q!s%'g00<NS1>O1!s$%S1?O1O2g00=3S1@O2!sb$=QS1Ag00>1S1Bg00?NS1Cg00?kS1Dg00ABS1Eg00A_S1Fg00C:S1Gg00DUS1HQ1AQ12Q!sW$F4S1IQ1HQ1Gf0g00GPf1O1O2S1Jg00I0S1K!s7'LO1Q1:Q!u6%Q!u1$JOS1MQ!s%&!u%+O2S1NO2!t5+Q1Ig00K4S1Op,1xQ1LO2S1PO1Q!sM%!s<&PO2Q1Pn010!s#$20000Q1L!s7-100S1QQ!uX$LOS1Rg00LlS1SQ1Q!tk&Dg00NHS1T!s9$!vJ$OdS1UQ1NO1O2O2O1O2!tF$S1VO1S1Wg00Q?p,1x!sF$1S1XQ1SQ!sC%YO2S1Z!u?$Bg00RZ!vS%S8!sV%Q1DQ1EQ1YQ1X!sb%[O2Q18Q!xb$TU!sL'!w|$O2S1\g00V1S1]g00WNS1^Q1VQ1[O2S1_g00XkS1`g00ZES1aQ!{-$ZgO2S1bO3S1cg00\YS1dg00^6S1ep,1xg00_T!v^%!w4%9g00a4S1f!tK-!x_/bQS1gg00ckS1hQ!tE$eJS1iQ!yF$fiS1j!s`'gQ1_O1S1k!u5'lO1S1mg00hFS1nQ!s6%oO2Q1hg00iaS1p!tb&k=S1qQ1l!v@'oQ1m!sl%O2S1rg00l[S1s!sB$FQ1rO1!w;$r!wJ%O2Q1l!xf01!yc-!uP+k!yz0gQ1^Q!uI$Q!uD$Q1RQ!uB,!s[&O2Q!uE,t!tl'gQ1t!sK0!sF%uO1S1vQ1nQ!s1%w!t>0!tU+n!tD$!up$Q1qQ1u!s}'wQ1v!uk'!tb$@!s~%!tV&!s[0^Q1x!tO-S1y!sl'nQ1y!wT&y!tj'O2S1zQ!v^,z!v^&z!v^,x!v^3u!vo<g!vU1!v~/!tZ%{O1S1|!tY$!s1$}!u54{!t|'}Q1|!tr,~!tr-~!tr&~!tr,{!ta1!s4?!}q%S20!s=1S21Q1dQ!{r+n:!ta%h!|g$!tJ%WQ1Y!ta'!sk%2!v%6BQ19!#55/!#78&?!#5'&!|Y$S23Q14f3p!#9?%g00oW!s/%115p,1sO1!z8$K!sm%:Q1TQ1JO1Q1U!t&&!tX&3S24Q1JO5S25Q1]Q1JQ1`Q!~V&12WO2S26O3S27!#5i27Q1ZQ21Q22!s2$\Q1cQ20g01KcS28g01L=S29g01LWS2:Q1!tW$bg01M9S2;!s6$O3Q29Q11!tA$`O3S2<g01M[!s9%O2S2=O3Q16O5!s'&7Q23Q25Q27f2Q!u/%2Q28Q29Q!t1'26Q!t+-<Q2=O3O5O5Q13Q14g01H1f3O1p!#<q1e!#<=-i232IH!s2$3!#<i$f0O4!s0%o").
Qed.

  Lemma PS_dolen : forall k here f, PF N f -> PS N (dolen_bk k x s here f).
  Proof.
    induction k as [|k IH]; intros here f H; [exact H|].
    cbn [dolen_bk]. repeat (first [ps_step | apply IH | apply PS_dodist]);
      repeat pf_step; exact H.
  Qed.

  Lemma MS_dolen : forall k here f, MS (dolen_bk k x s here f).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InfBackXTrip ()) [] "##6?p%1p'2g0000S10g000OQ!s-$10S11g001NS12g01HPS13g01N5S14f2p,1xp,1sf1f0O5O1i201fpB1120i214here!s4$1S15i221kpB0122Q11Q!su$IiS16!s:$0!s+$1Q10Q15!sF+JES17g0092S18g009mS19f1O1g00=3S1:O2g00\Yg01OOg01Pmg00C:S1;f0g00GPf1O1O2S1<g01RJQ11g01SbQ1<!si$A_S1=!s3&1U<g00I0S1>!s[$1O4O2S1?g00LOS1@Q1=Q1?!s]$;KS1Ag00<NS1BO1O2O2!t`%QS1Cg00>1S1Dg008TS1EQ!u/%OS1FQ!u2%Q!sc$;iS1GQ!s%,B!tB$1O1S1HO1O2Q1:O2O1S1Ig005[g01H1S1JQ!s%'g01VR!sZ,K!wQ'g00oWS1L!s2%115p,1sO1Q1Fg00NHS1Mg01W1p,1xQ1CQ12Q!tr$Q!tm2JOS1NQ!s%&!tj+O2S1O!th&Q1;g00k=S1P!so%g00?Ng00F4Q1PQ1<Q!vh&2S1QO1Q1O!ws$K4!tI%QO2Q1Qn010!s#$2!z:%Rg00?kS1SQ1@g00hFQ1R!u3$Q1SQ1M!s4$!w2$OdS1TQ1O!wE'O2!t/$!sy1100O2S1U!xN$XPp,1x!sV$3S1VQ1UO5S1W!u2$D!ux3!w\'HO1S1X!uq%!un$S1YQ14f3!w5'Q!w0+Ym!w0'@!up&!sx$M!yv$Q1T!t'&!u#&3S1ZQ1<O5S1[!tQ'!wN4Q!tI$!xy,\g00V1S1]Q!{7$[NS1^g01M9S1_Q11O1O3S1`Q!sF&0XkS1ag00ZE!{_%\iO2S1bO3S1c!w?3d!s73e!vf01Q16Q17Q1IQ1WQ1eg01^YQ1KQ!vg%3!sB$YQ1[Q1df2Q!uR%2!s<$\Q1`Q1cg01`;g01L=S1fg01LWS1g!u'$Q!u3&!s-'O3Q1f!~a$^Q1aO3g01M[S1hQ!sV2O2!sB$Kc!sU$!sB'b!sm5a!sm$Q1h!s4%O2O3O5!s$%Q13Q14Q1Jf3O1!#4|2e!#4H-i232IH!s2$3!#4t$f0O4!s0%o").
Qed.

  Lemma PS_trip : forall f, PF N f -> PS N (fast_trip_bk x s f).
  Proof. intros f H. unfold fast_trip_bk. apply PS_dolen. apply PF_pull2. exact H. Qed.
  Lemma MS_trip : forall f, MS (fast_trip_bk x s f).
  Proof. intros f. unfold fast_trip_bk. apply MS_dolen. Qed.
End P.

