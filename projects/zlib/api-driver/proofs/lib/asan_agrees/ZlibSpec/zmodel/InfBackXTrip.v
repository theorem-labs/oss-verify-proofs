(** * spec/zmodel/InfBackXTrip — BK_EXTRA: inflateBack's fast trip keeps the output buffer's bytes (g-residue,
              ;        's        piece)

    [PF N f]: the output buffer is [N] long and holds a byte at EVERY index.  Every write of inflateBack's fast trip
    is [wrap8 _] or a value read from that buffer, so the trip keeps [PF] ([PS_trip]); a break carries a message only
    with mode BAD ([MS_trip]).  One structural pass over [dolen_bk] / [dodist_bk] and the copy loops. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateInv InflateInvTbl InfBack.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InfBackXTrip () := KReplay.lz_vm "##t<I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel;InflateFast3ffs00C!s{e<InfBackXTrip2PF!syuS!syf7!sy&9dodist_bkC;!tvq1P5PS_if!xU<4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4land!vwjlateState7code_opK!z5?2!sD=8positive!sKI3!t6@1!|K<4bool!{et5fstep00!wV=ltb!w8f6ZIface6wrap32!t<=su!t<g!uX1_out!s{tdrop!s{r9fset_dis!t|s6f_bits!|Gs9!|G$!t$w8!t$$val!|_G1!xJtpull!za=add!wfu!xdyhol!tzs5zmask!s{sx_beg!#9$<and!~us7x_whave!w;sx_saneK!#7Lw2!uzsfset_!#4vg!}u03BADK!x;;6option!}mh!#9L%QMSG_invalid!|X$ance_too_far_back!wVy!u9g!#Bo&<copy_tail_bk!s~n>!s~$while3!t$i!|T3nex!#4ir4f_!#<Lyfrom!x{r7fromptr!#:#s7x_wsiz!#4Qr5f_len!yyn:!yy$op!yuu8!wz$len!wy{2!u}n;!u}$do!|uj!#Kj5at!s~s;is_distcode!#76lI!#767!t2$!#P{s8PS_brea!#Q~wF_op!u%wF_!#J^$!t%t7PF!#Dy$!v'xif!u$ypull!t$wS_con!v&v<PF_!#=E'!t,u>!t,'!#=L$!w:yfrom!t$u:!u1'!{Cw6PF_len!t#u;!u+'do3K!#cC?2!#7#i!tK+2MS!t@25Logic4True01!}~vMS_if!tB82or02I!s@8eq00I!#IHB0!#IjC2K!t+;!#Gqn8dolen!#?tz!#\;t!#NE%!#_Mm7arr_se!#Hev!ttn5wrap8!}#A!#Gzr9fpull2_if!#H{td!#Xhi!#C$/:is_len!#C#i!t%04TYPE!x=mO!#C|-literal_length!#D&y9MS_!#o-$!#4~;1".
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
    ltac2:(KReplay.run1z (kr_t_InfBackXTrip ()) [] "##ERp%1p%2p'2g0000S10g000OQ!s-$10S11g001NS12g002cp,1Nf0O2S13g0046S14p,1Ng005IS15f3p,1xp,1sf2f1O5O2pB1000i201fpB1120i214here!s4$1S16i221kpB0122Q11Q12Q13f0i231H!s<$3!s+$0!s+$1Q10Q16!sN+g006^S17g0086S18g008TS19g0091S1:g009OS1;f2O1g00:gS1<g00;ES1=Q!s%'g00;jS1>O1!s$%S1?O1O2g00<OS1@O!sb%<mS1Ag00=MS1Bg00>dS1Cg00?AS1Dg00@RS1Eg00@oS1Fg00BDS1Gg00CYS1HQ1A!u#$Cg00E2S1IQ1HQ1Gf1g00FHS1Jf2O1O2S1Kg00GbS1L!s7'MO1Q1:Q!u9%Q!u4$I;S1NQ!s%&!u++O2S1OO2S1P!t;+Q1Ig00I`S1Qp,1xQ1MO2S1RO1Q!sP%SQ!s?'RO2S1TQ1Rn010!s#$2!x|%UQ1M!s:-100S1VQ!ug$K5S1Wg00KRS1XQ1V!tw&Dg00LhS1Y!s9$!vY$N>S1ZQ1OO1O2O2O1S1[O2S1\!tU&]O1S1^g00OSp,1x!sL$1S1_Q1XQ!sC%`O2S1a!uN$Bg00Ph!vh%QF!sV%Q1DQ1EQ1`Q1_!sb%bO2Q18Q!xw$R]!sL'!x9$O2S1cg00T3S1dg00UJS1eQ1]Q1bO2S1fg00VaS1gg00X5S1hQ!{h$XWO2S1iO3S1jg00ZCS1kg00[ZS1lp,1xg00]2!vj%!wC%9g00^LS1m!tK-S1n!xw/_cS1og00a7S1pQ!tH$bPS1qQ!y^$ciS1r!sc'oQ1fO1S1s!uU%tO2S1uO1S1vg00e@S1wQ!s6%xO2S1yQ1pg00fUS1z!tk&gkS1{Q1u!vI'xQ1v!sr%|O2S1}O2S1~g00iCS20!sH$FQ1~O1!wJ$~!wY&21O2S22Q1u!y%01S23!z2-!uh+sO2S24!s@-oQ1eQ!ua$Q!u\$Q1WQ!uZ,!s^&O2Q!u]&25O2S26!u%'oQ26!sN0O1S27O2S28O1S29Q1wQ!s1%:O2S2;!ta7w!tM$!v3$Q1{Q28!t'&2:Q29!sx%<O2S2=O2S2>!tt$@!yI$2!~q$S2@!sg11eQ2?!ta-S2A!t}'wQ2A!x%%2A!t|'BO2S2CO2S2DQ!w,+2D!w,%2D!sM'EO2S2FQ2?!w,3GQ28!s:3H!w#1!v|/!wP/O1S2IO2S2JO1S2K!tn$!s1$LO2S2M!v62J!v6'LQ2K!sc%NO2S2OO2S2P!u2-P!u2&P!u2'QO2S2RQ2J!tv3S!s73T!s73UO2S2VO2S2WO1S2X!sF3YQ1kQ!|}+j\!t|%pQ1]!t_'^Q1`!tU%ZO2S2[O2S2\O2S2]O1S2^!sw1!#3U$Q19!#6^/!#8d&?!#6T&!}p%2_Q15f4p!#:|%g00l3!s/&mKp,1sO1!{4$L!sm%:Q1YQ1KO1Q1Z!t&&!#5S%3S2`Q1KO5S2aQ1dQ1KQ1gQ!#3m&ngO2S2bO3S2c!#710Q17Q1aQ2YQ2^!s2$cQ1jQ2Xg010KS2d!xe$gQ1ig011fS2!#5%%g013>S2fQ1\Q1Og014YS2gQ1VQ1[g0163S2hQ1PQ1UQ1MQ2hQ1SQ1TQ1Rg017KS2iQ1RQ2i!sC$g!t{$!uX%2ff1Q!#:U$f0O3S2jO3S2kO2S2lO2Q2lO5Q2kO5O3O3S2mO3S2nO4g018eS2oQ2Wg01:?S2pQ2Vg01;^Q2U!tM$nQ23Q2T!s2$yQ22Q1ug01=?S2qQ1~Q21g01>YS2rQ1}g01@6S2sQ1uQ1|Q2q!u{$tQ2nO3S2tO3O2O3Q2tO5Q2hQ24Q2HQ2S!s2$;Q!|[$!s2$@Q!|{$Q2qQ2DQ2EQ2rQ2CQ2sQ2AQ2BQ2!~C0!sM$!~y+!sR$=!sR$8Q2<!sR$6Q27!t[&25!t[$O3S2u!t]%S2vO3!th'vO5Q2u!tm&MQ!|F$!t-$PQ2Q!t%$O!t%$JQ2N!sx'I!uU&w!sk'wO5!s$$2!s$$5Q2oQ2]Q2pQ2\g01AOQ2[!sb$]Q2ZQ2m!s]$!sP%17Q2_Q2aQ2cf3Q!zV$Q2jO3Q2!zV'2bQ2jO4O5O5Q!#Cp$Q15g01Bmf4O1p!#Cr1e!#C64i242I!#CN$4!#Cj$f0O!s0&o").
Qed.

  Lemma MS_dodist : forall k here f, MS (dodist_bk k x s here f).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InfBackXTrip ()) [] "##>7p%1p%2p'2g0000S10g000OQ!s-$10S11g001NS12g01CLS13g005IS14f2p,1xp,1sf1f0O5O1i201fpB1120i214here!s4$1S15i221kpB0122Q11Q!su$D_S16!s:$0!s+$1Q10Q15!sF+E;S17g0086S18g008TS19g0091S1:g009OS1;f1O1g00:gS1<g00;ES1=Q!s%'g00;jS1>O1!s$%S1?O1O2g00<OS1@O2!sb$<mS1Ag00=MS1Bg00>dS1Cg00?AS1Dg00@RS1Eg00@oS1Fg00BDS1Gg00CYS1HQ1AQ12Q!sW$E2S1IQ1HQ1Gf0g00FHf1O1O2S1Jg00GbS1K!s7'LO1Q1:Q!u6%Q!u1$I;S1MQ!s%&!u%+O2S1NO2!t5+Q1Ig00I`S1Op,1xQ1LO2S1PO1Q!sM%!s<&PO2Q1Pn010!s#$20000Q1L!s7-100S1QQ!uX$K5S1Rg00KRS1SQ1Q!tk&Dg00LhS1T!s9$!vJ$N>S1UQ1NO1O2O2O1O2!tF$S1VO1S1Wg00OSp,1x!sF$1S1XQ1SQ!sC%YO2S1Z!u?$Bg00Ph!vS%QF!sV%Q1DQ1EQ1YQ1X!sb%[O2Q18Q!xb$R]!sL'!w|$O2S1\g00T3S1]g00UJS1^Q1VQ1[O2S1_g00VaS1`g00X5S1aQ!{-$XWO2S1bO3S1cg00ZCS1dg00[ZS1ep,1xg00]!{<$!w4'9g00^LS1f!tK-!x_/_cS1gg00a7S1hQ!tE$bPS1iQ!yF$ciS1j!s`'gQ1_O1S1k!u5'lO1S1mg00e@S1nQ!s6%oO2Q1hg00fUS1p!tb&gkS1qQ1l!v@'oQ1m!sl%O2S1rg00iCS1s!sB$FQ1rO1!w;$r!wJ%O2Q1l!xf01!yc-!uP+k!yz0gQ1^Q!uI$Q!uD$Q1RQ!uB,!s[&O2Q!uE,t!tl'gQ1t!sK0!sF%uO1S1vQ1nQ!s1%w!t>0!tU+n!tD$!up$Q1qQ1u!s}'wQ1v!uk'!tb$@!s~%!tV&!s[0^Q1x!tO-S1y!sl'nQ1y!wT&y!tj'O2S1zQ!v^,z!v^&z!v^,x!v^3u!vo<g!vU1!v~/!tZ%{O1S1|!tY$!s1$}!u54{!t|'}Q1|!tr,~!tr-~!tr&~!tr,{!ta1!s4?!}q%S20!s=1S21Q1dQ!{r+j\!ta%h!|g$!tJ%WQ1Y!ta'!sk%2!v%6BQ19!#55/!#78&?!#5'&!|Y$S23Q14f3p!#9?%g00l3!s/&mKp,1sO1!z8$K!sm%:Q1TQ1JO1Q1U!t&&!tX&3S24Q1JO5S25Q1]Q1JQ1`Q!~V'ngO2S26O3S27!#5i27Q1ZQ21Q22!s2$\Q1cQ20g01FSS28g01FmS29g01GGS2:Q1!tW$bg01GiS2;!s6$O3Q29Q11!tA$`O3S2<g01HK!s9%O2S2=O3Q16O5!s'&7Q23Q25Q27f2Q!u/%2Q28Q29Q!t1'26Q!t+-<Q2=O3O5O5Q13Q14g01Bmf3O1p!#<q1e!#<=-i232IH!s2$3!#<i$f0O4!s0%o").
Qed.

  Lemma PS_dolen : forall k here f, PF N f -> PS N (dolen_bk k x s here f).
  Proof.
    induction k as [|k IH]; intros here f H; [exact H|].
    cbn [dolen_bk]. repeat (first [ps_step | apply IH | apply PS_dodist]);
      repeat pf_step; exact H.
  Qed.

  Lemma MS_dolen : forall k here f, MS (dolen_bk k x s here f).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InfBackXTrip ()) [] "##6?p%1p'2g0000S10g000OQ!s-$10S11g001NS12g01CLS13g01HeS14f2p,1xp,1sf1f0O5O1i201fpB1120i214here!s4$1S15i221kpB0122Q11Q!su$D_S16!s:$0!s+$1Q10Q15!sF+E;S17g008TS18g009OS19f1O1g00<OS1:O2g00ZCg01J9g01KQg00BDS1;f0g00FHf1O1O2S1<g01LhQ11g01N:Q1<!si$@oS1=!s3&1ONg00GbS1>!s[$1O4O2S1?g00K5S1@Q1=Q1?!s]$:gS1Ag00;jS1BO1O2O2!t`%mS1Cg00=MS1Dg0086S1EQ!u/%1S1FQ!u2%Q!sc%ES1GQ!s%,B!tB$1O1S1HO1O2Q1:O2O1S1Ig005Ig01BmS1JQ!s%'g01P^!sZ,K!wQ'g00l3S1L!s2&mKp,1sO1Q1Fg00LhS1Mg01Q=p,1xQ1CQ12Q!tr$Q!tm2I;S1NQ!s%&!tj+O2S1O!th&Q1;g00gkS1P!so%g00>dg00E2Q1PQ1<Q!vh&2S1QO1Q1O!ws$I`!tI%QO2Q1Qn010!s#$2!z:%Rg00?AS1SQ1@g00e@Q1R!u3$Q1SQ1M!s4$!w2$N>S1TQ1O!wE'O2!t/$!sy1100O2S1U!xN$RVp,1x!sV$3S1VQ1UO5S1W!u2$D!ux3!w\'HO1S1X!uq%!un$S1YQ14f3!w5'Q!w0'1Sm!w0'@!up&!sx$M!yv$Q1T!t'&!u#&3S1ZQ1<O5S1[!tQ'!wN4Q!tI$!xy,\g00T3S1]Q!{7$UHS1^g01GiS1_Q11O1O3S1`Q!sF&0VaS1ag00X5!{_%V]O2S1bO3S1c!w?3d!s73e!vf01Q16Q17Q1IQ1WQ1eg01XGQ1KQ!vg%3!sB$YQ1[Q1df2Q!uR%2!s<$\Q1`Q1cg01Ycg01FmS1fg01GGS1g!u'$Q!u3&!s-'O3Q1f!~a$^Q1aO3g01HKS1hQ!sV2O2!sB$FS!sU$!sB'b!sm5a!sm$Q1h!s4%O2O3O5!s$%Q13Q14Q1Jf3O1!#4|2e!#4H-i232IH!s2$3!#4t$f0O4!s0%o").
Qed.

  Lemma PS_trip : forall f, PF N f -> PS N (fast_trip_bk x s f).
  Proof. intros f H. unfold fast_trip_bk. apply PS_dolen. apply PF_pull2. exact H. Qed.
  Lemma MS_trip : forall f, MS (fast_trip_bk x s f).
  Proof. intros f. unfold fast_trip_bk. apply MS_dolen. Qed.
End P.

