(** * Spec.PngModel.InflateThy14 — [InflateThy]'s per-arm obligations for 1.4's six twin arms, the 1.4 step
    obligation, "[inflate_model14] never declines", and the 32/32 coverage at 1.4

    (option (A)).  Every arm that 1.4 leaves alone keeps its
    [InflateThy] lemma; the six twins ([Inflate14]) get theirs here, as copies of 1.3.1's proofs with the twin
    names:
    - LEN / LEN_: the fast branch is guarded by [have >= 6 && left >= 258 && bits < 8]; the fast-path call contract
      is owed only under that guard; the slow branch's proof never read the guard;
    - CODELENS: its in-call tail is 1.4's LEN_;
    - LENLENS: distcode is set with lencode (nothing the obligation reads); its tail is 1.4's CODELENS;
    - TABLE: its tail is 1.4's LENLENS;
    - HEAD: the window-size check before the [wbits] store. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import GtItTotal.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Inflate14.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_InflateThy14 () := KReplay.lz_vm "#&1qI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate5InfSt00C!t,q:!t,&Thy5q_posI47Corelib4Init5Logic2eq00!uOz4Mode!uNt!t+'6q_modeK!u2~0E!vR29Datatypes4bool!uRt<!wz,14:len_gate14K!tUA1!xI83and!yl~y9if_wf_lax!t2}8len_args!u=~!u=%tblC56Stdlib6ZArith6BinInt1Z2le!{'sZBitsIn7br_have!|2z4q_br!yS,7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!~k{o_left!ve}ob!z@}6LcSid!xr{6tbl_of!v9}s!w={9t_lenco!v9|5s_ta!xG~7Tbl!xH~:t_distcode!~B@1!tNz7w_wnext!wd}win!#6w}bit!#9N}6arm_ok!t/r9!t/&149inf_LEN14!#3?zh_m!}2~s_hdrC!#@G68eq_ind_r!#Eny7InfStep!#CE~14:!wf+'C!#CE;andb!#?];3le!sC?tbK!#IH:1!#F6;6option!#Ijs;!uq&Fast5IfOu!#L?t!t1/8if!z[$lK!y9~tep!#6:s!#FZ2post!u:~!u:$5!|Vz3Dec!#OE{!|M$de!#><}7sub_len!#@L~nbits!}z=eq!#?dr4Base4c_op!#7^zq!#8c}7qset_br!t,~t!#F-|8!u3$ack!{y{se!yj$gth!yi=add!yiw5c_val!#Yc~0J!#;m<neg!#;P<4land!#G#?3!u-~e0<!x]z4qbad!#<2}@MSG_LIT_LEN_CODE!#7p~LENEXT!#6izset_extra!xW~e0F!#=?~tep02!#?S|B!#Ag&_total_lax!#g69x00K!#DlB!#AL}<!tw+bud!#5=<mul!|%~:y_avail_!#Q6s!t4/6y!#Q9v!t0/;!u>'out!vj=sub!vj~:a!vj~!vj,a!vj~!vj%a!vj-!y'~y_hold!t0~6!sG%!#Og}6IfExit!#rY~lo!#;bs!#DT0!#fos!#:K'q_restor!#Gkz!#E]$!{su!t-0hold!#;Ur!#`%%2BR!#c9t!t&&5br!#46~st4y_!#c:~!w>x!u5&2OB!w>t!#[]/y_buf!t/~5y_ou!#YDr!#5-61!#YGy6IState!#B_3!#}f,1!#d`2Peano2l!#:1r!#{g/nf_rank2I!#M{>!#8;{s_bitsI!#3s|!$-~z2OB!#Gr=4list01I4!#Bu%9micromega:ZM!s1';!#C2$!tb$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!#N<C2!v{<8B!uI&C!yl@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#49|>sbits_!#@oy!#Q<-q_st_!#aex!t59!#c{s!t59!$-F~<q_ob!t5~!t5,br!vS~!vS,!t5'!uD~y;!#L:$!$4,v!t46!|D~!t4-!$:0u!#?v-rank2_lt'!u@~hdr!#Ney!yy/hdr_!#Md&!t5~!t5'!xl~Thy>!$Gw$!#64~!#64$!t70!~a~!t71!~c~y=!t7'!#W~v!|I/q_pos!#e0?!#Ji~!#Ji$mrank!#G=A2K!#G=L2!#ByC5Psatz06!sOK5!sOK7!sOK!#C{<3nat!sEC1!v+N1!#I{?!#EvE!sIF5!sIE4!#GVH5!z&r!#sz/budge!#<C~!#B5$!}j$!#Vt~!#Vt%2!vJz8set!$=@v!#6G-!#I-+!t7~Thy:!wY%!t3~!t3%ob!t3~!t3$!#Gs,!#<:~:!#Fd$!uB~!uB%!#Gq&!#Md~!#@v'!uD~!#B,/ack!#7@M3!#7@?!#|A~!#?D&m!$cvt!#4W6!$0=~e0N!#AU~_st_!$0Eu!t21ob!t2~!t2&br!t2~!#;C%!yk%bad!$h,A!#:Wr4Base6c!#L=$!#jH7no!#z}r!$AN$Code00!{Ez3Dec!~e~yC!$G8+_ok_fac!#Ot~>!t<-bu!zG~F!t7/its_nonneg!#EVH1!#cQ'4Bool!s'$=negb_true_iff!#M?;7eqb_neq!uP}B!uP-eob_po!{U96!$X>$!uA6>!uA$fals!uBA6eqb_!uA~!uA0val!uA$!#;6|land15_rang!#>F};!$`/$_mono!#7r}!#^+%e!#^+}:arm!$B@%!|E6!#pg2!#Nrz7u!$Bb$!t,z5s_cu!$P$z8u!$Mo%!#8j~2!#~U74True01!tG~03!#3}79F!#3^$!#rO~!#3>-no_fue!$C=r!$eJ/<!$eJ'_eq!$'k{nfCtx!#?,{!#GL$I!#34}match_side!$Iy8or!uS~ode02!t+~e!#L,~de04!t+~e05!t+~e0G!t+~e0H!#7B|offse!$L0<6shift!$]4~e0D!t+~e0A!t+~e0B!t+~e0C!#4Y|7lens!$|3t!#7q'b_lens!#@?|b!#xes!$~>+>inf_CODELENS!$~C|b!%9V~6b_n!$q8|7b_ndi!#c8s!wI,!$c`&_!wEt!#@d/9step_ok1!#9r~e!#Was!vF2HEAD!ze|9inf_FLAGS!#9{zinf_TIM!$jCz6inf_OS!v=~_EXLEN!t/~_EXTRA!wF~_NA!wF|;!#6L$MMENT!u9~_HCRC!t-z!|t$DICTID!u8~!t0$!|s~_TYP!$t8~!t-$DO!t0~_STORED!|x~_COPY_!wK~!t/$!#8]{!|z$TABLE!#8^s!t3,=i!#=2$!#AT~!{w'ST!#4D~DIST!$|&}inf_MATC!#N}z7!wO$I!u6~f_CHECK!~1~_LENGTH!y\~_DONE!wH~_BAD!t,~_MEM!v<~_SYNCI!#dl<0!sB85False!%Ht~14:arm!#FY~!uv&ste!%=#r!#Sm,?!#K#%_covere!$vWz<i!#Qh,!vL~!%4?$!#9Oz:!wV'!#:[}?!t2,_sam!%nc~e06!t+~e07!t+~e08!t+~e09!t+~e0:!t+~e0;!t+~e0=!t+~e0>!t+~e0?!t+~e0@!#9d~;arm!#G`&K!#qr:1!tP~4=!$#Q%!#G}$!tR<2!tR~4>arm!#d$|!#=u4!#`p~!#`p%!t5&!#`p~de0K!t+~e0L!t+~e0M!t+~e0O!t+~e0P".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** ** HEAD at 1.4 *)
Lemma arm_HEAD14 :
  forall c q, q_pos q -> q_mode q = M_HEAD -> arm_ok q (inf_HEAD14 c q).
Proof.
  intros c q Hp Hm. pose proof Hp as (Hh & Hb & Hl).
  unfold inf_HEAD14. cbv zeta.
  dif.
  { apply arm_ok_mono with (q1 := qmode q M_TYPEDO).
    - apply rank2_le' with (m := M_HEAD) (m' := M_TYPEDO);
        [exact Hm | reflexivity |].
      cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
    - apply arm_TYPEDO with (m := M_TYPEDO);
        [unfold q_pos; bsimp; exact Hp | reflexivity | cbn [inf_mrank]; lia]. }
  destruct (inf_nb 16 (q_br q)) as [b|b] eqn:Enb; [|exact I].
  pose proof Enb as Enb'. apply inf_nb_bud in Enb' as (E1 & E2 & E3).
  pose proof (inf_nb_ok _ _ _ Enb) as E16.
  dif; [contsplit M_HEAD M_FLAGS Hm Hp|].
  dif; [contsplit M_HEAD M_BAD Hm Hp|].
  dif; [contsplit M_HEAD M_BAD Hm Hp|].
  dif; [contsplit M_HEAD M_BAD Hm Hp|].
  match goal with
  | |- context[if ?B then M_TYPE else M_DICTID] => destruct B
  end.
  - contsplit M_HEAD M_TYPE Hm Hp.
  - contsplit M_HEAD M_DICTID Hm Hp.
Qed.

(** ** LEN / LEN_ at 1.4 *)
Definition inf_LEN14' (q : InfSt) : InfStep :=
  let st := q_st q in
  let tb := s_tab st in
  let b  := q_br q in
  let o  := q_ob q in
  if Z.leb 6 (br_have b) && Z.leb 258 (o_left o) && Z.ltb (br_bits b) 8 then
    match if_model (len_args q) with
    | None => InfFuel
    | Some y => InfCont (len_post q y)
    end
  else
    let q0 := qset_st q (set_back st 0) in
    match inf_decode sub_len (tbl_of st (t_lencode tb)) (t_lenbits tb) b with
    | DecFuel      => InfFuel
    | DecLeave b'  => InfLeave (qset_br q0 b')
    | DecOk h b' nb =>
        let st1 := set_length (set_back (q_st q0) (0 + nb)) (c_val h) in
        let q1  := qset_br (qset_st q0 st1) b' in
        if Z.eqb (c_op h) 0 then
          InfCont (qmode q1 M_LIT)
        else if negb (Z.eqb (Z.land (c_op h) 32) 0) then
          InfCont (qmode (qset_st q1 (set_back (q_st q1) (-1))) M_TYPE)
        else if negb (Z.eqb (Z.land (c_op h) 64) 0) then
          InfCont (qbad q1 MSG_LIT_LEN_CODE)
        else
          let st2 := set_extra (q_st q1) (Z.land (c_op h) 15) in
          inf_LENEXT (qmode (qset_st q1 st2) M_LENEXT)
    end.

Lemma inf_LEN14_eq : forall q, inf_LEN14 q = inf_LEN14' q.
Proof. reflexivity. Qed.

(** The 1.4 fast-path gate. *)
Definition len_gate14 (q : InfSt) : bool :=
  Z.leb 6 (br_have (q_br q)) && Z.leb 258 (o_left (q_ob q)) && Z.ltb (br_bits (q_br q)) 8.

Lemma arm_LEN14 :
  forall q, q_pos q -> q_mode q = M_LEN ->
    (len_gate14 q = true ->
       if_wf_lax (len_args q) /\ if_wf_tbl (len_args q)
       /\ br_have (q_br q) <= 4294967290
       /\ o_left (q_ob q) <= 4294967295) ->
    LcSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) ->
    TblSide (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) ->
    0 <= w_wnext (s_win (q_st q)) ->
    arm_ok q (inf_LEN14 q).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateThy14 ()) [] "#'IVp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g001OS11f0O1g002oS12g003IS13g004gS14f1!sB$6ES15O3Q!sG$7cS16g008Cf2!sD$9jS17O3g00:JS18g00:eS19g00<IS1:f3O1O1Q!s?$=lS1;Q!s:1?PS1<g00?lS1=g00AKS1>!sG%g00BgS1?g00CES1@g00CjS1AQ1@Q1A!s%tg00DOS1BO1O1S1CO1S1D!s2%EO1!s$OS1F!s1,GO2Q!uW$E4S1Hg00FRS1I!ux'?!tO-!s[-JO2!s$%pB1000g00Gng00IOS1Kg00JmS1Lf3!v@$LIS1Mg00MjS1NQ!s=%!s$$!wd%OGS1OQ1KQ1Lf4!s8$PiS1PQ!sR%4!sR,!ts%RKS1Qg00RiS1Rg00THS1SQ1Lf5!sP'f5Q11f6!x,$Q1<Q1QQ1=Q1>f7!sF%!s=+g00UeS1T!sB0!sV%HQ1I!s:'O2g00WDS1Uf8g00XeS1Vf8!t8$0!t-09!t-2Q!t%%:!t%6!s:&!sS5;!sS6!s:+Uf<Q1Vf<!tJ1!s^$=!s^6>!v-&=Q12Q!|B$ZHS1Wg00[fS1XQ1Lf?!vS%Q15!|-$]CS1Yg00]aS1Zg00_BS1[f@O1Q1ZQ1UfAf0O2i201ipB0120g00`iS1\Q1\g00aGS1]!yH$!{d%!zf&^O1S1_!vB&@!tv'!sO/@!s%4!sa&`O1S1aO1S1bO1S1cO1S1d!u%%S1e!u]&@!wm-adS1f!v1&!s>$!t4$!sh$gO2O2S1hQ!~{$bAS1iQ16f0O2S1j!v@$6Q!u@$!tj$!t~'A!t~-!t?'A!x',!t:'!s9$Q!t2%f0O3!ss$!sy:C!sy6C!sy5C!sy42Q16f1Q17O3S1k!yP$9Q1:f!~[$S1l!s8$;!s8+!yq'!tC$!s8&!~J%!tC&!s:&!~%&S1m!~+'Q1UfE!u3$Zf2g00b[S1ng00c=S1oQ!y0$d`S1p!t9+g00fDS1qg00geS1rfFf0!~=&iHS1si211xi221yn10112100021012200g00jiS1t!s~%lFS1ug00mhS1v!~t&EO1Q1M!~o&!uc&wO1S1x!xb$oGS1yQ1wO1!u_'4!u2%g010hS1zg011ES1{f2O1Q1QO2S1|Q1qg012^S1}g014;S1~g015ZS20Q20fHg0179S21Q1LfH!s]&O2S22g018YS23Q!sB$Q2!u\$1:;S24Q1Q!ye$25O2g01:XS26f2!xF%f1O2S27g01<2S28!#4~$!ts&=PS29Q!tv$=nS2:Q!ty'?Q!{Y$2;O2!tO%1S2<Q1qQ1}Q20Q27!tS'7O1S2=g01>LS2>!|M%!{w$1>jS2?!t<,Q!t7$Q!t21dO1S2@!t2-A!v<%@HS2BQ!u'$AdS2C!x@%1CPS2D!tQ+g01E2S2EQ2=!s}2DO1S2FO2S2G!t[&FSS2HO2O1n010!s#$2000!s4/10!sB2g01H1S2IQ1~Q20fF!uh%fF!wY+!z#%Q1si231hi242b'i252nbn!z$'3311231241251012400S2J!t61O2i265HfastpB1126i275Egate!s5$7f1!~-<B!~-6B!~-5B!~--S2K!}}$!sz'7!s4&!~0'D!}v+;!s51!~,'D!~,6D!~,0O2S2L!~,%f0Q1i!t6%O2S2MO1Q2L!su$lQ1mQ1UfFQ1nQ!~9$Q!~4%F!sr%qQ1rfG!w%+!}s5!#9~$!u&$G!u&1H!u&4H!u&6H!u&0!sd,I!sd4I!sd6I!sd-Q1UfJ!u=3J!u=-K!u=D!tH$K!tH4L!tH6L!tH0!sS-M!sS6M!sS+Q1UfN!ts3N!ts-O!tsD!t7'O!t76P!t7+g01IRQ1:fQO1f9!s6$K?S2N!tG$o!z5$nQ1oO1!tR&RO1!~:$KYS2OQ1o!#4v$PO3pB0122O2Q!sb=SO1O1S2QQ!sV,Q1UfS!u^,2Q!uU&T!uUD!t-6U!uL$2PO3Q1Y!sB+!tu%!}-$!sT'UfW!tB+f0!tA&X!tA@i281o!u&$8g01L!xp$VO1f1f>f:f6f5f0O7!xO&24Q24g01MbS2RQ1gg01N?S2Sf!~I$g01OeS2T!s4+QGS2U!s4+RnS2V!si%Q!sd'SKS2W!t@&!sM&U1S2X!s91VSS2Y!s9-Q1?!#8/'!#Dl+!tU'!s8-T!s84!t]&!s5%g01X:S2Z!s:%!s$'!ub/!tw%Q2S!#:c$Q2T!s/'U!s/'!uI0Q!uD%W!tv&!u?%!s4+Y!s4/!u:;2!u:4!s83!tI'!s5&Z!#<O&!~b'X!xf+3O!sA$!|C%!uG24!uG'!s/&U!s/'!uG7Y!uG0Y!uG0Y!uGB5!uG4!s83U!s8'!uG'5!uG/!sq-6!sq4!s83U!s8'!sq'6!sq'Q1Uf\!v8&\f7!v8/!t'%8!t'49!t'49!t'19!t',!s]-:!s]4:!s]1:!vD'Uf`!t`&`f;!t`3T!#LT$!so0=!so1=O!w53Uf>!sI1!s5&Ufd!t8&df?!t83Uf@!s[1AO!}/%Y\S2[fBO1g01[>S2\Q1iQ2\f0O2Q12Q2\Q2[fCO1f0O3Q2\!s:,E!s:&1Ufk!tF$3Q10Q14g01\bS2]!sS$0f1g01^@S2^!#@j$g01__S2_fk!t@$a@S2`g01b`S2aQ1LQ!s@%O1Q2ZfF!u$$2T!s/%S2b!u#$d@S2cg01e\S2dQ1>!sV'SfF!sy$g9S2e!s2&hYS2f!sJ,!#@1$!s2$S2gO5S2h!sy$j8S2ig01kTS2j!sa&m5S2kfFO1Q2U!tO$3S2lO2S2mQ1}Q2mQ2?O2S2nQ2BQ!uS'Q2_flO1Q2`Q!uD+l!uD'G!u;%oQ2T!s2'pO2S2qQ2cQ!u@%!sR&SfGO1Q2e!s,%f!s@,!u6%!s2$S2rO5S2sO2S2tQ2iQ2j!sU%k!s,%U!t2$3S2uO2S2v!#R0$91m!#D]+000010129O1S2wO1Q2w!s%C0!s+$!#H[$!sX$!#HS+!sdF!s%<!tb+P01!s$aO1O2i2:3EexpB112:!#FO$!zo%D!xF$nV!#<P%3Q14!x$0j!x$2j!w-%xQ2ZfE!ww%yQ2T!s2'zO2S2{!x',j!x''E!x'%E!x'+j!x'-!s{&|O5S2}O2S2~!x'&!sU$k!s,%U!t2$3S30O2S31O1S32!u#$!|y/f0Q2]Q2mO1S33Q!s%A20!s+$!x$$33!x$2!sdD!s%=!x$-!s#910!s#JO1O2pB0129Q1Yg020:S34!t}$!uu$5Q34!#3p3!us$!tuE!us'f0!um,S36!up~!upY0S37Q1Y!u`$LQ2~O1S38Q!s:0{O1S39!s:,2z!s2&!{4&!sZ$:!yA7!uID!y9+2b!y4~!y4dS3;!uf-!v-$<Q!s:,WQ1XQ2z!|s$3=!s?4y!s?%>!s?4x!s?%?!s?-4!~o$!s6,5Q3;g021ZS3@Q11Q2]!zZ&AO1S3Bg0225S3Cg022MS3DQ3AO1Q3D!~P$2!{;%41S3E!#LH$!sb&FO1S3GQ3E!#=v'f!~R$H!#>-+1T!sU$3!tp%I!#=Z'1HQ1I!s>+JO2S3KO2O2i2;1z!vK$!u1$3Eg024OS3LQ35O1S3M!t</!t[&2m!sl%NO2S3OQ18Q3HQ!su%!sp/!tB'!sR$PO1S3Q!ss&!s[%!sy%3L!zj$!sy&RO2S3SQ3H!ss0g025mS3!uQ$!zt%UQ3T!te/f!xc$S3V!t,$S!uk0!t&'W!#Bx$i2<1b!t%$<S3X!ty$TQ2}Q!s2$g027IS3YQ30Q3Y!uo02hO1S3ZO2S3[!t42!tL'\!u++8!}%&38!}C$8Q!sZ%!ui'!sW']!tw,2lO1S3^O2S3_!sm+0S3`!sp'9Q!s2+2z!s2'E!#9Y%!vw'[!wT'!sj,;S3aQ3@!#CR&S!#:0$!#DP,!#:B&3b!#D,+!s8&cO2!y%%8eS3dg029ES3eO1g02:1S3fQ!s3'QS3gQ3Ef!s\$hg02:oS3iQ3E!sE$;MS3jg02<1S3k!s;'<\S3lg02=;S3mQ3mg02=[S3ng02>;S3oQ!sQ&Q3lQ!sG$Q!sB%_S3p!tc%?JS3q!up$QO2S3rg02?mS3sg02@TS3t!sA$BO2S3uO4g02A7S3vO7S3wg02AWS3xQ3mO1Q3wO8g02B9!tA,nO2S3yg02B[f0f2Q2M!#],$g02CMf0f2O2Q17O!v2$D9!tR%f1O3O4S3zi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x1!wt$@S3{Q3EQ3H!~?&!vp$|!#]K$pB1!sH$}f0!#F@%f=O2i2A7__arith!sw$AQ3@Q3bQ3cQ3{Q!sS%T!sS$9O2!sH'!s?'U!s?$5!s?'O4O4!{\1}O1S3~!yG%!y8+1HQ30O1S40!|b%eQ3LQ2zO1S41g02DXS42Q!#A6-43O6S44Q39g02FAS45!#Az'zO2S46O6Q38g02GhS47Q2{Q2}O2S48O6Q35g02IOS49Q2~Q30O2S4:O6Q3Pg02K6S4;!s>,<O6Q3Ug02L]S4=!sn,>O6Q3Fg02NDS4?!sV,@O6!#4U&AO1O1S4Ag02OkS4B!#4g$4CO6!#6S&AO1S4DO1S4Eg02QQS4F!sK&GO6Q1=Q!sC%Hg02S7S4!#5Q%4JO6Q3Beg02T]S4KfjQ3AQ15Q15fh!#8}%!#C7%2Q13f0Q15!#[z%9S4L!sH':Q!s2,<!s2-=!s2->!s2-?!s2,!#:;%4Lfh!t2%!s8'15O3eQ3?g02VAS4MfjO1O6Q3>g02WgQ!#FK-4NO6Q3=g02YN!xH1OO6Q3<g02[5S4P!xE1QO6Q3:g02\^!wR,RO6Q32g02^G!wO,SO6Q14!w&&Tg02`0S4U!v`&VO6g02aXS4WfjfiO2S4!#7_$EQ3G!~j%c<S4Y!#WK&!#}6$b!x?%Z!#Wd-f!t;$[Q3IO2Q3!#c1$2V!#vu&!#vx'!s+/EO1!so%\!s,%]!s6%O1S4^g02cXS4_Q15!v'%`O2!t:&!tF1!#c#%!#P[$4aO2Q2gO2!#c%%!s<&bO2O2S4cQ4`O2S4d!#<<1!#<y$!u[+!t-23NO2S4ef0!uN,!t[$!sm5Q!sm94eQ3R!#mQ%!sb9TQ!#<e$!tQ;!#<t'4f!sq$Q!#<`$!sr2<S4g!#<c+!s2&!#<^&!uT<ZO2S4h!s}%!#<^&!t%4!#<c0!uY6h!#<i'Q3^!w4%i!sj20S4j!sm'9Q!s2+2z!s2'!#<`-!t17!wH%!t+&k!vg43E!s%5g02e<S4lQ3eg02e\S4mg02fHS4n!sD%g1!s-&Z!tD$ZO2g02hCS4o!s>%hlS4pg02iKS4q!v9$3Q!sB$Q4qO2S4rO3g02ijS4sO2Q3dQ3eO1O3Q!#=W+jVS4t!sW$!s+$!#=c$4O2S4uf2!s5&6O2S4vO4S4wf1!sO05O2S4xf3!s5&7O2O4O4Q!#>?%Q3j!#=b6Q!#=y8Q!#=t&k4S4y!ta$y!s7&WS4z!tC$!#>3$gO2S4{Q3uO3Q!#>'%!$%\%2O3S4|!s;'!$&T%2S4}O3S4~Q3sg02l:S50!t,+!s+'!t-$4{!sa-!$&W&O2S51!t8,^O2S52!s6,CO2S53O3S54!tn'!#d+&S55O3O4Q3vO7Q!#?Z'!us>!t[0!ss%4ZO2S56Q4~O3S57Q!u1%!sB&!tZ$8!tX'`O2S59O3S5:!xe$l]S5;!sy056Q54O3Q5:!tf+O8Q3yQ3z!#@A$!#@5$!#@+$!#?|$i2B4__x!{+%Bi2C4__x!#:C$Ci2D4__x4!s4$Di2E4__x5!s4$Ei2F4__x6!s4$Fi2G4__x7!s4$GQ!{r7Q!#hf'4[f!v[$<f2O2S5=!#hV1f4O2!z7$5>!zX$5?!#h>/!#3P9f1O2!sv%@f3!}Z$5AQ2VQ4^!{T$5B!#7f9f5O2!t5%C!{E$2Q5BO!$7P'!#Bv$!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf0Q4bQ2gQ4aQ!#9,%!#Bb%!#C&%!#C^&AO8!#C1%!#5j;~!#cu$!#IE$!#Bh$S5DQ!#9zBj!{4%Q2|!#9w'!s9&O2S5E!sf$O2eQ41Q43O6Q39Q!#B}%Q!#Bm%Q!#B]%Q!#BM%Q!#B=%Q4@O6Q4AQ4CO6Q4EQ4GO6Q4HQ4JO6!u>/g02mDS5F!#BS$2!u%25F!#Rd$S5G!#;Q$5HO2eO8O4Q1UfjQ1q!s^&S5IeQ5Ie!#@]%fhO6!sH+!#[<&!#TE$A!s%B20!s+$1Q2z!#Wu0A!s%\!#WupeQ3?Q!#C#,Q!#Bn%Q!#B]%Q!#BI%Q!#B<%Q4S!x%>1L!#BG$5Jg02nfS5KQ31!t$$4TQ4V!ve44T!uhE!va+5J!va~!va_pB012:!#f`130L!#f`-1}Q31!#ks$5LO1S5MQ1!#dx8nO1S5NQ!s%A20!s+$1Q1LQ5N!#dx1!sdD!s%=!#dxy!#ao%!up%O!#ds8!un$P!tsE!uq%36!u_~!u_Y0S5Q!ub%g0320S5RQ35!xa&SQ!sB'!#ZX&!uv0!unM21Q5Rf0!s}&T!xf~!xfc0S5U!#Fo+!s2+2z!s2&13Q2?!{k7!t}D!v$-Q2b!v%$!u~/S5V!sjE!s%=!{ix!#f&%!~@$!{l%W!u7'z!x:&X!#m,,5YO2S5ZO1S5[Q3CQ3DQ5Z!#fF0Q!#c<$5WO1S5\!#c<%!#c,$!#f/&!#KX%!#c9-5VO1O1S5]O2S5^O!#`Y&<!#KH%!#e]$!to%_O1S5`Q!#a6%!#g035N!sp%aO2Q!sp-!#Ot'LQ5OO1S5b!sh&!#[?'1>!~J$O1S5c!#[D%H!sh5TQ3F!uK6!#fS%!sf&dO2S5e!sc/<S5f!sf'UQ!s2+2}!s2'Y!u|$!vS$g!#e_%!#cb$5eQ!#e=-S5h!v2'!vW%!v2$iO1S5j!v2'!s^+!#g{0Q3YQ3PQ!sg&YQ30!s2'4Q5S!#eC+!#fA9Q5TO1S5kO2!#eC-0S5l!|\-l!|\-!s2%EQ41Q3aQ44!sj$XO1S5mg033PS5n!y|,o!#=T=5Og0359!#:G+p!#Bl,5ig036^!sC,q!#]x$5gO1S5rQ4B!vB&sO6!vO$!z|$tg038CQ5WQ!{9%u!#C^55_g039j!t$,v!#^X$5\O1S5wQ4F!t$&x!#^K$!s>%yQ4!w\'zO6!zP$!t@${g03;O!t@,|O6Q5[eQ4KfjQ5ZQ15Q2?!#^^'!#q-$5Y!yf%}Q!#^k,2?!#^k'5~!sU1X!sU$60Q!s?+2?!s2$i!s2%O2S6!$EY$!s@$2?O3eQ60g03=6!wQ'O6Q5}g03>]Q!~Y/!#]D$!~K$4P!u<'O6Q!#]-%TQ!~J%!#Uw5f!~P,5]O!#\n%4^!#]K&!$T_,4\O1S62!#\]&O1S63O2S64!#GS$4c!s`-!s]+AQ62O1S65!sW%6!s,%7O2S68O2S69!#3Q1!#3A$!tv6[Q!#3:$!tr%!tC$!sc+!#3D&!#3<$!#Kg:5c!#\=$!sj?!#3F&!vG85d!sc;<S6:!sf'UQ!s2+2}!s2'YQ!#3>$!#[K75dO2S6;!#\7-!t,18S6!v>+j!uY66;!#^e%!uI7YQ3PQ!sf&YQ30!s2'!#3\$!#]-&4i!sc20Q1!#]SB!#3s$^!tH60S6=!sf'9Q!s2+2z!s2'!#3}$!u?'4k!u03S6>!sN&!#]t%6>Q!#TJ4!#]9%3@DS6?Q4rQ4mQ4n!s@$r!#\_&p!s%$q!z6%@O2S6AO3Q4s!u+$!#\i'S6B!#\l&!#\8%!#\C,4xf3g03A0S6CQ3EO1O4O4S6D!#\?^Q4~Q3sQ!#[9=59O3Q5!tj$EQ52O3S6FQ!#ZY,S6G!#Z\N!#ZC'58!#ZF%63O2O3O3S6HQ!#Z046FO3!sX47O!tV$IO3S6J!#ZII!s+$B!s+$C!s+$D!s+$E!s+$FQ!#Yh7!#YT43O2f4O2S6Kf5O!$Bi/S6L!y]&5AQ!#4;&!#Th%?O2Q!#3n$MO!#XjM!#Xd-!#X\97!#X\/5D!tH+5E!t@$!#WX-5mQ!#</AQ!#;z1Q5qO6Q5rQ5sO6Q5tQ!#;H9Q5vO6Q5wQ5xO6Q5yQ5zO6Q5{Q5|!#X00Q5FQ5ZO1O2S6N!tz,G!tz,!sR$6N!#7j%4_Q2?!sU%OO2Q!#X@4!ss'PeQ!s&'5Mg03AN!#=#&!ugF1L!#B2$6QQ5KQ5LO1!#:f%!s;$RQ4U!s;+!#UV/6RQ5W!s%B20!s+$1Q6Q!#L\0W!s%\!#UVx3E!#UY+FO1g03C5f0O1!$=?/BQ2vf!w7$SO1S6T!#Lo%m!#U\2!$Bl0m!$=j1mO!$Bl%HO!$E2%H!v4&!$=^'!sI&SfH!$=^$H!$=^'!s@%!$=^$!$-@$6UO5S6VO2!$=[%!sR$k!s,%U!t%$3S6W!#cg%6XO1S6YQ!s%A20!s+$1Q1LQ6Y!#WG1!sdD!s%=!#WG~LQ!w[%Z!#TO%m!#WG/6XO1!tpE!un%36!u\~!u\Y0!zC%g03DYS6[!z67!tgD!xC0!xu$\!xF~!xFe!$;$'!xF%]O1S6^!#SV%6]!#SV$lO!#SV&!#R]&!sS%_O1S6!#R]<6!#JQ$6a!#Sg1!s>'bO2S6cO!#Ru56ZO1S6dQ!#Ru46!#Jv%eO2S6f!tF&!sk6!t8&!tu$gO1S6h!ss&!s[%!#PW'6\O1S6iO2S6j!#Q[4!$:S$vO1S6k!#Sp/6j!uH1!td&lO2!sh+<S6m!sk-tO1S6nQ!s:+2s!s2'YQ1I!t3&o!$:V26VO1S6pO2S6q!tF&!#T0/6r!si&2uQ!s2&4Q5RQ1L!sx&sQ6[O2S6t!#SN%!sm%!$:Z-6WO1S6uO2S6v!t$+0!~N,!u0%w!sf0!#T6+Rf0!t0$O1S6xO2Q!sj/S6y!sm-qO1S6zQ!s:+2p!s2'!xa$2pO1S6{!wl'q!xI'!sv,;S6|Q!#GN'GO1Q6|!$;b/GO!$;b2!$T'$6}!s8'U!s8'~O2!$6E+SfHO1f?O!$6^'@Q6}Q6~!$7$-HO1f;O!$7$5HO1f7O!$7$;sO1S70!te%!tV+1HQ2uO1S7!~q$O2eQ6{Q42Q!$V0-72O6!w$%!vH$!w%%73Q5n!s6'S74O6Q6zQ!$76$lO1Q2pO2S75O6Q6wQ47Q2qQ2sO2S76O6Q6sQ49Q2tQ2uO2S77O6Q6Zg03F7!#<^&78O6Q6oQ4;!sM,9O6Q6gg03G[!sM+:O6Q6nQ4=!t/,;O6Q6kQ4?!s`,<O6Q6_g03I?!s`+=!$7Y'6]!|A$7>Q4B!}^%7?!$7T'6]O1S7@O1S7AQ4F!sF&B!#X&$!s>%CQ4!~>&7DO6Q6^eQ4KflQ6]Q15Q6[fj!#7s$Q!#>~%!#WX%6[!#WX'7E!sH'[Q7E!#W?%!vw%F!#W?%6[!sW$eQ6Tg03Jc!u>+G!#CB$!tv%HQ4U!tY&IO6Q4Wflfk!#6/'6!#U;<6aO2Q6bO!#W/8!$4[,7JO2S7K!#yR@!#@6$7LO2Q6U!#yU'!s<&M!#9s$8O2S7N!#6&1!#6g$!#VH:6eO2S7Of0!tz,!tX$!sm5h!sm97OQ6i!$4K'!sb7TQ!#6]$!#W/76iO2Q!#6X$!sc2<S7P!sf'nQ!s2+2s!s2'YQ!#6P$!uQ<!|=$Q!t1%!#W7,!t518S7R!#6d+!s2&4Q!#6Q$!ue6!$JB+Q6u!sv6!#6Z&!#6R$!sg8!#6I$!sc8S7S!sf'zQ!s2+2p!s2'EQ!#6C$!s~7!x2%!s}7;S7T!#6Z07TQ!#Qd4!#V7,!#UhD!#Tab7J!#Ta%7UQ5;Q!#T2|!#SZ-!v5$!#SGS7MQ6UQ7L!#8_%!#9#%!#9P&C!#SG1!zG570!#Kh$!#:`$7!zD-2!~N=lO!$+z%r!~K+!s9&!~H&!#9O%72O6Q73Q!#8}&!#8n&!#8c&!#8X%Q!#8L&!#8A%Q!#85&!#8&&!#7w%Q7=O6Q7>Q7?O6Q7AQ7BO6Q7CQ7D!#T546]!#:k$V!uD25F!#E'$S7W!#TD17V!#TD+6[!sJ%X!sa%7W!$/F&!#TL&lQ1q!t2+YeQ!s&'6TQ!#7I$L!#7I%ZQ5KQ6SO1O6Q7HQ7I!#Sm$l!#L++7HQ6]!s%B20!s+$1Q7Z!#IJ0]!s%\!#Smw!#;#$f0O1!t,$00103010111!s=&!zM$:!s+$0Q1Ufg!$#M0!$r/%Q!$s4$!#Sl/g!#Sl1g!#Sl&!v&$Q2Tf!v3'!#Sl'!sI&S!sr%e!s,%f!s@,!#Sl$!s2$O5!#Sf'!sL$k!s,%U!s{$3O2S7[Q1}Q7[!#zo%!#UX0h!tj2h!tj'C!tj'C!tj3!sI&SfC!tj%C!tj+h!tj-!s2$S7\!tm-!sO$k!s,%U!s~$3!#;%$!x?+!$q+/7]O1Q7]!s%B20!s+$1Q1LQ!sX$!y{/!sdD!s%=!y{-1!s$a!y{$!yH,rfgfB!$yv$ei2H2Yh!z9$Hi2I3Ya!%,^$If1!v6$2!{2+!tZ%000i2J1H!sK$Ji2K2Y!$`h$K!sW=!sR'L3Ya!%H@$L!sSEM3Bud!s3$M!sS?212JQ1UfV!uP&Vf1!uP&!%1,%VO1O1f0O6i2N2EM!sx$N!s+$2!s~7!t%%i2O1e!t'$Oi2P5Haout!sZ$Pi2Q4Hain!s4$Q!sh'11!u=;R4Htbl!s4$R!t>+!sT<S3Hwf!s3$S!sS=i2T1a!tk$T!sQ$!$Cp$7!%<s%2Kg03LIS7^!%=-'7^!%=-$!%<7&Q18Q!#i;$1Qg03LiS7_!%Ez-xf0O3S7`O1O2pB112!sX&g03NDS7aQ12Q3E!%A]$Q7`O1S7bQ!%Cd&3O1!t$$!#it$Q!t$+FO!%F|,!%T0%f1O3S7c!t6&!#=O&0Q3EQ!t4+7b!s|+!tD/cO1!tA,!sA0!t=%G!t=/G!t=%S7df2!sq$!%DU&3!ty/26!sb&H!sb/H!sb'ef3O3!ty0!s+/120O2Q1UfEQ2JO2f@!w$+!uy,GO1Q7df0!sm+!vx+Q!vs2!tV,7e!sV%S7f!w%DI!u-/I!u+%gO1S7h!w/%i!w/Af!w/8i!w/BJ!tC/J!vK'j!w/HK!sb/K!sb'k!w/G!vT=IO1Q7h!vT'l!vTDJO1Q7j!v@%m!v@Al!v@8m!v@BKO1Q7k!v/HL!v//L!v,%nO1S7o!v2CQ1UfIQ1tQ1ZQ1uQ!%Q''!v+%O2Q1yQ7gO1Q!%EZ%!%Pj%Q1|Q1qQ1}!#<~&0fL!%Kb%!tZ$!%P=$7pQ!%P8'7pO1Q25O2Q!%O|17qQ!%Ow-Q!%OI-7q!sd'qO1S7r!%,o0!%O?/AQ1qQ2B!sY$C!s?$!%Nd'7qQ2EQ7rQ!%NH$Q!%NCRQ!%N>'J!uZ&JO!%N>3!#>H+!%N,4O2f0!z6<!xU&!z6$!z3DLO1Q7of1!xC2!z03!t'+!sV&!t'%!zC6!sL%M!yU/M!yU%sO1S7t!t8%!ze@N!sc/!$:a$7uO1S7v!zyHO!se/O!se%wO1S7x!zyE!zn-!u_%!zn&n!zn%L!zn%tQ1iQ1tf!%:W%1t!s_0MO1Q7t!s_&s!s_%MO1O4!%:b$t!sY6OO1Q7xO2S7y!s\$!t}$zQ!%K\%!s_&UfP!|e%f1!|A<S!ye&S!|A-{!|A-{!|A;|!|A>|!sd'|O1S7}!|AG|!|A5|!|A$}!|AeQ!uZ&Q!|ASi2U4Edec!x[$Uf1g03N]S7~Q3T!{I$!w]4T!y`/T!y`$8!$C6%yQ80!xI%TO1O4g03P8f!#CN$3O3g03QU!sn,U!sn/U!sn%1!sn+1!sn%UO1f3!si$>f0O9Q18Q2NQ!$'l%2Q7~f4!su&V!su/!%L3$!tF&pB0!#:4$3|!#:9$!sh25!sh&W!sh/W!sh81<Q1Q!${1$UfW!z/'zQ1{f5!w?&!z;3W!w_&W!z;,82!z;,8!x~$4Q1Q!$_d$Q26!%Hi&f4O2S83!zB2!%_@,5!#39,!sH$!z['8!t++3O1S84!z[>!su3@!su02B!sr$!zt283Q2EQ84!s^/FO2!{$XO2f0!wW37!wW&Y!wW/Y!wW8!s`28!s`&Z!s`/Z!s`5!x7&6O2S85Q1Uf[!x:09!x::[!x:&[!x:-6!x:-6!x:+7!x:'!%L,%f8O2S87!x:=9!x:<!%eU&87O1S88!x:I9!x:97!x:57!x:$8!s^/!x:]!#9-$!#<t$!wX%:!wX&\!wX/\!wX/!wR&9O2g03SC!#3#+^!sY/^!#3#$9!#3#'!wj$>f^O1f<f;f:f9O8Q18!#<$&!#`d+f;!sZ%T!s/&!$7}%!#a&,!t&&:!sL$!s7+O2f:O2!tn'Q!sE%!#t1%!%PE$!ud%!#3Z$!tE5!%Ph%!%Pq&!tE5_!tE%;!tE+_!tE&;!tE/;!tE/=!tE,Q!%R8$!zt->!zt:`!zt&`!zt-<!zt-<!zt+<!zt'>!zt&=O2S8=!zt=>!zt<=!t+'=O1S8>!ztI>!zt9=!zt5=!zt$>!s^/!#40_!x,5!%U'%T!s/&!x,5a!wt%!x&&!s4&f=!x&-!sN%b!sN'!x3'@O1O2S8?!|;'fYO1Q8?g03Tl!{d,d!{d/d!yA%!%VA%yQ8@!{d%dO1fBfAf@f?O!$Y5,!$mZ$!y+%C!xd&S8A!w8$!%y{'!sD$D!sD&f!%yD0!sB$F!sB0Uf!%lK$Zf1!yw3i!yw&i!yw-B!yw-B!yw+E!yw'G!yw&FO2S8C!yw=G!yw1S8D!yz-C!t/'CO1S8E!yzIG!yz9C!yz5C!yz$E!s^/!yz]i2V2E!#Gx$V!%rD+!w-$E!wh+F!#[O$!$2\$!w$/h!w$&h!w$-G!w$-G!w$+D!w$'F!w$&EO2!v}$S8HO1S8I!$3L%8H!$3L$h!yA$!$'w'1=!%@[21!%4E&8J!s8'HQ1I!#f=%8KO2S8L!$+#,1=!%;F0Q3@Q8JQ8L!sH,!%<%$4O!$+#2!t#%i!t#%MfZO!$+/:1>!u6$S8NO1S8O!t}1Q!s<%PO!$5608H!s~%!v\$O2eQ8IeQ4KfhQ8HQ15Q28ff!$XV&8O!#L1$3Q14!vH%28O3eQ4WfhfgO2Q!#uE44lQ3eQ!$Oj5!s/%!$Op&6!}y%6AO3!$Oj68R!$Oj2!s+%uf2Q!$O`'!$O|/Q4vO4O4S8S!$Or`|g03V]!#x|%6EQ53!$OM+8T!#yj+!t&V3rQ3sQ5!su,U!#za`!$'U+AQ6!&6N&1S8V!#zx$!$PX5!s5%6EQ4}!sH$6IO3S8W!#{A'!$POt!y9$5<Q2VQ!$P>$O3S8XQ85!#zL:f2O2!$Pq&O2S8Y!#wW%8VO2S8ZO!#zS05C!sN%!$,R$8[!#Tl3!#|NEfE!#:Y%!}#$!#:K%!s2%8M!}[&!~+'7f;!%&\C!}>$!},$!|r%Q!u+4!#</1h!#;_%7\O2Q8K!uF+!#zU+!#{8'!}s$2S8\!s{25F!#4o$S8]!sa28\!$PV,8!#8c&4Q8]!#{52hQ1q!t/&!#x8$V!#7D%8FQ7^O3!#94/F!#A#2!#<@,8D!#<40!s^/I!s^1!#<A&l!#<A120!#8B+l!#8B%l!#8B,^!#8B,^!#8B'H!#8B&J!#8B%IO2S8_!sO'_O1S8`!#;dHJ!#;d0S8a!#;g&_!#;g4_Q2EQ8`!sa/!#;gLO2i2W3E3!#k/$W!#;Z'!t\/H!#><2b!&-@%6!#HA%!sV$f0O1!&-f,f1!w}$!{q%S8c!s<&0Q!#q%,29f1!s[&S8d!#Gw%8d!sQ&2!sg-g03WDf0O1f1!#t8/!s-%!#rx$<!xl$!#Y8$<f0!vl2!u6'S8e!&#/$!yC%e!t^%!#36%!uD'1z!#s_$S8f!sF%!#bJ&f2f1O3S8gO1!uP'h!sC,!yg$S8iO!#?@+!sW$2S8j!sn$S8k!u\'k!s],3f2O3S8l!sz'g03We!tO%!ue>!$4K$1S8m!u4&8h!uq$!x8%1S8nf0!uw&L!uw&S8o!%T}%!#dk+!s9$O3O1g03XF!#Fw+oO!#Fw,o!#8%$pO1S8q!#Fz%pO1Q1>foO1fMfLfKfXfTfJQ1YQ7~!sj-8qfCO3S8rQ7~!#g91!yH$!#eC'S8sO!%V%$3S8tg03Z3S8uQ7~fMQ8tf0Q8rfBO6!#g}28r!sk/O1f!#{5$WfMfBO6O;Q1!#e]'fK!#BB%1!~C3p!~C&p!~C-v!~C-v!~C+L!~C'N!~C&MO2S8!%rm&8!%rm3?O2S8xO1S8y!#Cy&x!#Cy$p!#Cy3M!#Cy3!s8$S8z!#Cy/p!wS%{O2S8|!#Cy0N!%Y/$!#Cy,zQ8|!#Cy-NO1f<!#Cy9!$j:$8}fb!#Cy?!uD$~O1S90!#Cy2!s<$1!#Cy2!%g|$9!&$u%eQ8yeQ4KfpQ8x!$vM%nQ!$uF'14!v@%!$uK$4Wfpfo!#Cq7!#C',!#BTa55!#AP/!#BDB!#Bf-!s}?!$jl$!#@n~!{A-5!#5%$3EQ5@Q2VQ!%Dk$O3!#<v&Y!$fj$!#@2YM!#@2%q!#@2,!s2%8}!yl&!z='1f?!#@2C!yO$!y>$!y'%!$kt1!#@24pO!#U;-!s4'8{O!#@;>x!|K$93!$lz2F!}1%S94!sa293Q6O!sQ%94!#@-2pQ1q!sz&ei2X4Hnb!$8y$X!#3v$!s+$J!s21012W!#9_&b!#@T4I!#=|0!#@T0a!#@T<L!s^1!#@T&o!#@T-2B!#54+o!#54%o!#54+95!#54+95!#54'K!#54&M!#54%LO2S96!#?Z396Q2E!sb$6O1!td&M!#?_BO2i2Y3E64!ym$Y!#?Q7K!uQ1S97!#T:-!uK/n!uK&n!uK-8!uK-8!uK+!%^K%6fL!uK&KO2!uH$S99O1S9:!#7?%99!#7?$n!#7?3K!#7?3!s8$S9;!#7?/!%2t$9<O2S9=!#7?0L!$Xq0@Q9;Q9=!#7?-LO1f:!#7?9!#<m$9>f`!#7?>!uD%?O1S9@!#7?1!s<%A!#7?199!s~%B!#7?&9:eQ4KfnQ99!$V#%lQ!$UF'14!v@%!$UK$4Wfnfm!#7?d!#R3D!#Q^J!$Lx$!#6m~!#PH-8Y!$I+$!#6OYK!#4y%o!#6O,!s2%9>!x|&!yM'=!%S9E!x_$!xN$!x;%!$M6Cn!#6O/!s4'9<!#6O>!yE$2S9C!$Kv4!|A$S9D!#6O2CQ!$Kf&9D!#6O2nQ1q!sz&!#OW$Y!~n&97!#JB%!#J}4!s>%!#Gj%S9!#{^$6f0!&R~-!#Js%7^O3S9F!#H=%9!{+%6f!%u4$!#H6'ZO!#JsBS9G!tc$!x&%<S9H!#Jy-M!#4^-S9I!#Jy,9I!#4i%!#=A$!u@'8f!s=%8g!u<'JQ8i!sC'j!#L{$9K!u-'KQ8l!t|+[1!#J4C9i2Z1!$An$ZS9L!tL&9J!u4$9!s+$ZS9M!#J9'O!u7&S9N!#J9&!#?,$!s6$O3Q9GQ!ui1Q!#H>,2S9Of8!ui,O!uR%9LQ!t1-S!sW&S9P!t12P!t1%8mQ8nf0Q1{!$#t$Qf?!#Kh-!s=+!#Kl%[Q!#Kl+x!#Kl-!#E>%QO1S9RO2Q1yQ9Q!#Kl$xO1fVfUfTf\fS!#Kj/xO1Q9RfLO3S9S!#Kj/!#Kg%!tF%!vp$3S9TQ!#KZ$VQ9Tf0Q9SfKO6S9U!$3T/9S!s^+S9V!sX&WQ7~Q8s!so'Wf3!tP&y!u:/y!}A$1fMO3S9XfLO6S9YQ!#L_-9X!#L_-S9Z!t-&X!uJ$!#Mt2!$3T&!tE'[!#}3'z!tE/z!tE&NO3S9\fMO6S9]!tE1\!su/S9^f!#:%$Y!#A%,VfVfKO6!v~&9SQ9WQ9UQ9VQ9YQ9ZQ9]Q9^f1!s^F[!s^60!s^;O<!#G0,Q26fVO1O2g03]>Q1{!$+r$!#;U+!v;%W!#@<%S9_!#;\$9_!#@L%g03^e!#P/2z!#?T%z!#?T,`!#?T,`!#?T'V!#?T&X!#?T%WO2S9a!#Af&a!#Af'X!#Af2S9bfzQ2DQ9b!{N$`KfzQ9bQ15Q2Hfx!#j4&!sP$cQ!#<f~!#<fO!#gF@!%C/%9d!#g<%3s!#=9~!#=9%!%k1$!#f;'9dO2S9e!#=D\W!#;n%{!#=D,!s2&HQ1I!s2%S9fQ1T!xE$1=fXO1fIfM!#=P'!%ll%!#<}8!x`$S9gO1S9h!#=+$!s3%!$kB$Q1I!sH$O1S9j!yE$!uC$!#=u=z!#=u/!s4+!t{$!&=l$9k!#>%/!tm/5F!t<%2S9l!t825F!se$2S9m!sa29l!#fg,!%2k'4Q9m!#>6'7g03aoQ9b!#H&/W!#H&3!s8$S9n!s8&9kO2S9o!#Gv0XO1fG!#Gv/nQ9o!#Gv-XO1fF!#Gv39ffl!#Gj8!w?%!s4+!w@$!s1%!w9$!u`$1!v7$eQ!}5&!#s6$!}'+3h!}'Bg03cT!|X9w!#qrAuQ3s!|f&2FO2!|O'7S9p!}\+9p!|]C!}M$!%,d$<f0!#4+%!s8$|Q1<f!#4>&!|&/!#=\'Y!#4]%f1!vs+!vL'g03d8g03eWQ1L!{2&qO1S9rO1S9s!#6^%s!t+&e!vZX!#Z`F3u!#u2&9t!v4,t!v4H!#Y@+!$>_&!s5&1!v-56fYO1f2!u~,!sT+g03g4Q9rO!%o@$!zL'RQ!',L${!#<T%u!sa0Q!sG&9q!}^%efuQ!'-c$9qQ!'-Z$!sA'O1eO7O5i2[4He15!sk$[i2\4Hval!s4$\!s+$V!s+$!#W41!s22Y!s27012!%5a$<01!#m7$!$j1'!sJ%<!sJ$W!sJ:W!sJ-V!sJ:!tj%<Q1Ufe!#WX$Q8A!$-J2e!#<^%e!#<^,u!#<^,u!#<^'A!#<^&!$i6%fBO2S9v!$-J<CO!$5C99v!t+'vO1S9w!#qaHCO!$-G69v!#Y&4vQ2EQ9w!s^/!$-G\ei2]5Ebits!vm$]i2^5Ehav!$d~$^!wH$^i2_4Eb!$f_%_!$e_11!$f_2i2`3Hn!$h6$`i2a3Hh!#NW$ai2b2i!#J~$b!sl7!so%!sF$J!t4B!$d{$U!s+$!&&%$!&&=$3!$K#&Q3TQ1!$Kt3P!#F'-P!#:`$x!#90$yQ9x!#I[$P!$Kt%h!%\v$3g03j1!t>-4!#IF$!t'4NO1Q7v!sr%7u!sr%N!sr&jM!sn$kjQ1UfOQ1sO2g03lIQ1vQ7yQ!$R#'fEf0O6O!#qK$Ui2c1d!{f$c01!$No'<!$No%<00!{t+U!s+$ci2d4L!}z$012di2e4Leo!wQ%e!$hr11!$iG4f3Lb!s3%f!sSB!$i<%!}Q3!%7G'7!}S,@!{S&1h!&yz2!'5B%qQ1r!'7K$O!&v08!$^g5@!x6/!sn$S9y!x6+y!wB%@!$^x?!$8}%!$;X'O2S9z!~y-zO!$U]89{!$U]<9{!sd'{O1S9|!$U]E9{!~@5{!~@$|!$U]dA!uZ&A!uZ+!$U]G!#3'3!x6&[!$@;$eQ1Vf@O1g03n6!s9$6i2g3Hm'!xd$gi2h2H!zA%hi2i2H!z?%i!$rx>!z?%j2H!$u4$j!sR?!#3k$k3Hw!#WG$ki2l3Ht!#4M$li2m3Hlc!s3$m!zk%i2n2H!s2%ni2o2Hp!s2$oi2p1q!s1$po").
Qed.

Lemma arm_LEN_14 :
  forall q, q_pos q -> q_mode q = M_LEN_ ->
    (len_gate14 q = true ->
       if_wf_lax (len_args q) /\ if_wf_tbl (len_args q)
       /\ br_have (q_br q) <= 4294967290
       /\ o_left (q_ob q) <= 4294967295) ->
    LcSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) ->
    TblSide (tbl_of (q_st q) (t_distcode (s_tab (q_st q)))) ->
    0 <= w_wnext (s_win (q_st q)) ->
    arm_ok q (inf_LEN_14 q).
Proof.
  intros q Hp Hm Hfast Hlc Htd Hwn.
  unfold inf_LEN_14.
  eapply (arm_ok_mono _ q).
  2:{ apply arm_LEN14.
      - unfold q_pos. bsimp. exact Hp.
      - reflexivity.
      - exact Hfast.
      - exact Hlc.
      - exact Htd.
      - bsimp. exact Hwn. }
  apply rank2_le' with (m := M_LEN_) (m' := M_LEN);
    [exact Hm | reflexivity |].
  cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
Qed.

(** ** TABLE / LENLENS / CODELENS at 1.4 *)
Lemma arm_CODELENS14 :
  forall c q, q_pos q -> q_mode q = M_CODELENS ->
    TblSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q)))) ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    0 <= b_have (s_bld (q_st q)) ->
    0 <= b_nlen (s_bld (q_st q)) -> 0 <= b_ndist (s_bld (q_st q)) ->
    (forall q', q_mode q' = M_LEN_ -> q_pos q' ->
       arm_ok q' (inf_LEN_14 q')) ->
    arm_ok q (inf_CODELENS14 c q).
Proof.
  intros c q Hp Hm Htl Hlens Hhave Hnlen Hndist HLEN.
  pose proof Hp as (Hh & Hb & Hl).
  unfold inf_CODELENS14. cbv zeta beta.
  destruct (cl_loop_at_codelens_fuel
              (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
              (t_lenbits (s_tab (q_st q)))
              (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
              {| cl_have := b_have (s_bld (q_st q));
                 cl_lens := b_lens (s_bld (q_st q));
                 cl_br := q_br q |}
              ltac:(cbn [cl_br]; lia) ltac:(cbn [cl_have]; lia))
    as (r & Hr & Hexit).
  rewrite Hr. cbv beta iota.
  pose proof (cl_loop_walk
                (S (Z.to_nat (b_nlen (s_bld (q_st q))
                              + b_ndist (s_bld (q_st q)))))
                (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
                (t_lenbits (s_tab (q_st q)))
                (b_nlen (s_bld (q_st q)) + b_ndist (s_bld (q_st q)))
                {| cl_have := b_have (s_bld (q_st q));
                   cl_lens := b_lens (s_bld (q_st q));
                   cl_br := q_br q |} r Htl Hh Hb Hlens Hr) as HW.
  cbn [cl_br cl_lens cl_have] in HW.
  destruct r as [s1|s1|s1 m1|s1|]; cbn [cl_exit] in Hexit;
    try contradiction; [| |exact I].
  - destruct HW as (W1 & W2 & W3 & W4).
    destruct (Z.eqb (cl_lens s1 256) 0).
    { cbn [arm_ok]. split.
      - unfold q_pos. bsimp. repeat split; lia.
      - apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
          [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
        cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
    unfold inf_table.
    assert (HLB1 : LensBounded (cl_lens s1) (b_nlen (s_bld (q_st q))))
      by (intros i _; apply W4).
    match goal with
    | |- context [it_model CT_LENS ?l ?cs ?rt ?t0] =>
        remember (it_model CT_LENS l cs rt t0) as R1 eqn:EI1
    end.
    destruct R1 as [o1|].
    2:{ exfalso.
        exact (it_model_total _ _ _ _ _ Hnlen HLB1 (eq_sym EI1)). }
    cbv beta iota zeta.
    destruct (negb (Z.eqb (o_ret o1) 0)).
    { cbn [arm_ok]. split.
      - unfold q_pos. bsimp. repeat split; lia.
      - apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
          [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
        cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
    assert (HLB2 : LensBounded (fun i => cl_lens s1 (i + b_nlen (s_bld (q_st q))))
                     (b_ndist (s_bld (q_st q))))
      by (intros i _; cbv beta; apply W4).
    match goal with
    | |- context [it_model CT_DISTS ?l ?cs ?rt ?t0] =>
        remember (it_model CT_DISTS l cs rt t0) as R2 eqn:EI2
    end.
    destruct R2 as [o2|].
    2:{ exfalso.
        exact (it_model_total _ _ _ _ _ Hndist HLB2 (eq_sym EI2)). }
    cbv beta iota zeta.
    destruct (negb (Z.eqb (o_ret o2) 0)).
    { cbn [arm_ok]. split.
      - unfold q_pos. bsimp. repeat split; lia.
      - apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
          [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
        cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
    destruct (Z.eqb (n_flush c) Z_TREES); [exact I|].
    eapply (arm_ok_mono _ q).
    2:{ apply HLEN; [bsimp; reflexivity |].
        unfold q_pos. bsimp. repeat split; lia. }
    apply rank2_le' with (m := M_CODELENS) (m' := M_LEN_);
      [exact Hm | bsimp; reflexivity |].
    cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
  - destruct HW as (W1 & W2 & W3 & W4).
    cbn [arm_ok]. split.
    + unfold q_pos. bsimp. repeat split; lia.
    + apply rank2_lt' with (m := M_CODELENS) (m' := M_BAD);
        [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
      cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
Qed.

Lemma arm_LENLENS14 :
  forall c q, q_pos q -> q_mode q = M_LENLENS ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    (forall q', q_mode q' = M_CODELENS -> q_pos q' ->
       arm_ok q' (inf_CODELENS14 c q')) ->
    arm_ok q (inf_LENLENS14 c q).
Proof.
  intros c q Hp Hm Hlens HCL. pose proof Hp as (Hh & Hb & Hl).
  unfold inf_LENLENS14. cbv zeta.
  pose proof (ll_go_walk 19 (b_ncode (s_bld (q_st q)))
                (b_have (s_bld (q_st q))) (b_lens (s_bld (q_st q)))
                (q_br q) Hh Hb Hlens) as HW.
  match goal with
  | |- context [ll_go ?f ?nc ?hv0 ?ls0 ?b0] =>
      remember (ll_go f nc hv0 ls0 b0) as LG eqn:ELG
  end.
  destruct LG as [hv ls b|hv ls b]; [|exact I].
  destruct HW as (W1 & W2 & W3 & W4).
  remember (ll_zero 19 hv ls) as LZ eqn:EZ.
  destruct LZ as [hv1 ls1]. cbv beta iota.
  assert (Hls1 : lens_ok ls1).
  { pose proof (ll_zero_walk 19 hv ls W4) as HZ. rewrite <- EZ in HZ.
    exact HZ. }
  unfold inf_table.
  assert (HLB : LensBounded ls1 19) by (intros i _; apply Hls1).
  match goal with
  | |- context [it_model CT_CODES ?l ?cs ?rt ?t0] =>
      remember (it_model CT_CODES l cs rt t0) as R1 eqn:EI1
  end.
  destruct R1 as [o1|].
  2:{ exfalso.
      assert (Hc19 : 0 <= 19) by lia.
      exact (it_model_total _ _ _ _ _ Hc19 HLB (eq_sym EI1)). }
  cbv beta iota zeta.
  destruct (negb (Z.eqb (o_ret o1) 0)).
  { cbn [arm_ok]. split.
    - unfold q_pos. bsimp. repeat split; lia.
    - apply rank2_lt' with (m := M_LENLENS) (m' := M_BAD);
        [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
      cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
  eapply (arm_ok_mono _ q).
  2:{ apply HCL; [bsimp; reflexivity |].
      unfold q_pos. bsimp. repeat split; lia. }
  apply rank2_le' with (m := M_LENLENS) (m' := M_CODELENS);
    [exact Hm | bsimp; reflexivity |].
  cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
Qed.

Lemma arm_TABLE14 :
  forall c q, q_pos q -> q_mode q = M_TABLE ->
    lens_ok (b_lens (s_bld (q_st q))) ->
    (forall q', q_mode q' = M_CODELENS -> q_pos q' ->
       arm_ok q' (inf_CODELENS14 c q')) ->
    arm_ok q (inf_TABLE14 c q).
Proof.
  intros c q Hp Hm Hlens HCL. pose proof Hp as (Hh & Hb & Hl).
  unfold inf_TABLE14.
  destruct (inf_nb 14 (q_br q)) as [b|b] eqn:Enb; [|exact I].
  pose proof (inf_nb_ok _ _ _ Enb) as E14.
  apply inf_nb_bud in Enb as (E1 & E2 & E3). specialize (E3 Hh).
  cbv zeta.
  destruct (Z.ltb 286 (br_bits_of 5 b + 257)
            || Z.ltb 30 (br_bits_of 5 (br_dropbits 5 b) + 1)).
  { cbn [arm_ok]. split.
    - unfold q_pos. bsimp. repeat split; lia.
    - apply rank2_lt' with (m := M_TABLE) (m' := M_BAD);
        [exact Hm | bsimp; reflexivity | apply q_pos_bud, Hp |].
      cbn [inf_mrank]. unfold inf_budget. bsimp. lia. }
  eapply (arm_ok_mono _ q).
  2:{ apply arm_LENLENS14.
      - unfold q_pos. bsimp. repeat split; lia.
      - bsimp. reflexivity.
      - cbn [qmode qset_st q_st set_mode set_have set_ncode set_ndist
             set_nlen s_bld b_lens]. exact Hlens.
      - exact HCL. }
  apply rank2_le' with (m := M_TABLE) (m' := M_LENLENS);
    [exact Hm | bsimp; reflexivity |].
  cbn [inf_mrank]. unfold inf_budget. bsimp. lia.
Qed.

(** ** The 1.4 step obligation and "[inflate_model14] never declines" *)
Definition step_ok14 (c : InfCtx) (q : InfSt) : Prop :=
  match inf_step14 c q with
  | InfCont q'  => q_pos q' /\ (inf_rank2 q' < inf_rank2 q)%nat
  | InfLeave _  => True
  | InfRet _ _  => True
  | InfDead _   => False
  | InfFuel     => False
  end.

Section InflateTermination14.

  Variable c : InfCtx.
  Variable Hstep : forall q, q_pos q -> step_ok14 c q.

  Lemma inf_loop14_reaches_exit :
    forall n q, q_pos q -> (inf_rank2 q <= n)%nat ->
      exists r, inf_loop14 (S n) c q = Some r /\ exit_step r.
  Proof.
    induction n as [|n IH]; intros q Hp Hr;
      rewrite inf_loop14_S;
      pose proof (Hstep q Hp) as HS; unfold step_ok14 in HS;
      destruct (inf_step14 c q) as [q'|q'|q' r0|m0|] eqn:E.
    - destruct HS as [Hp' Hlt]. lia.
    - exists (InfLeave q'). split; [reflexivity | exact I].
    - exists (InfRet q' r0). split; [reflexivity | exact I].
    - contradiction.
    - contradiction.
    - destruct HS as [Hp' Hlt]. apply IH; [exact Hp' | lia].
    - exists (InfLeave q'). split; [reflexivity | exact I].
    - exists (InfRet q' r0). split; [reflexivity | exact I].
    - contradiction.
    - contradiction.
  Qed.

  Theorem inflate_model14_total :
    forall a, inf_ctx a = c ->
      0 <= g_avail_in a -> 0 <= g_avail_out a -> 0 <= s_bits (g_st a) ->
      exists r, inflate_model14 a = Some r.
  Proof.
    intros a Hc Hin Hout Hbits. unfold inflate_model14.
    destruct (g_state_null a || g_out_null a
              || (g_in_null a && negb (Z.eqb (g_avail_in a) 0)));
      [eexists; reflexivity|].
    rewrite Hc.
    assert (Hb0 : br_bits (q_br (inf_st0 a)) = s_bits (g_st a)).
    { unfold inf_st0. destruct (h_mode (s_hdr (g_st a))); reflexivity. }
    assert (Hp0 : q_pos (inf_st0 a)).
    { unfold q_pos. rewrite Hb0. cbn [inf_st0 q_br q_ob br_have o_left].
      repeat split; lia. }
    set (n := Z.to_nat (33 * (8 * br_have (q_br (inf_st0 a))
                              + br_bits (q_br (inf_st0 a))
                              + o_left (q_ob (inf_st0 a)) + 1))).
    assert (Hfuel : inf_fuel (inf_st0 a) = S n) by reflexivity.
    assert (Hle : (inf_rank2 (inf_st0 a) <= n)%nat).
    { pose proof (inf_fuel_dominates_rank2 (inf_st0 a) (q_pos_bud _ Hp0)) as HD.
      rewrite Hfuel in HD. lia. }
    destruct (inf_loop14_reaches_exit n (inf_st0 a) Hp0 Hle) as [r [Heq Hr]].
    rewrite Hfuel, Heq.
    destruct r as [q'|q'|q' r0|m0|]; cbn [exit_step] in Hr; try contradiction.
    - destruct (inf_leave c q') as [q'' rr]. eexists; reflexivity.
    - eexists; reflexivity.
  Qed.

End InflateTermination14.

(** ** [step_ok14_covered], 32/32 at 1.4: [step_ok_covered]'s premises, with the LEN / LEN_ fast-path contract
    owed under the 1.4 gate and the in-call tails at their 1.4 twins. *)
Theorem step_ok14_covered :
  forall c q,
    q_pos q ->
    0 <= u_length (s_cur (q_st q)) ->
    (q_mode q = M_MATCH -> match_side q) ->
    (q_mode q = M_FLAGS \/ q_mode q = M_TIME \/ q_mode q = M_OS
       \/ q_mode q = M_EXLEN ->
     (forall j, 0 <= br_in (q_br q) j) /\ 0 <= br_hold (q_br q)) ->
    (q_mode q = M_LENEXT \/ q_mode q = M_DIST \/ q_mode q = M_DISTEXT ->
       1 <= u_length (s_cur (q_st q)) /\ 0 <= w_wnext (s_win (q_st q))) ->
    (q_mode q = M_LENEXT \/ q_mode q = M_DISTEXT ->
       0 <= u_extra (s_cur (q_st q)) <= 15) ->
    (q_mode q = M_LENEXT \/ q_mode q = M_DIST ->
       TblSide (tbl_of (q_st q) (t_distcode (s_tab (q_st q))))) ->
    (q_mode q = M_DISTEXT ->
       0 <= u_offset (s_cur (q_st q))
       /\ u_offset (s_cur (q_st q)) + Z.shiftl 1 (u_extra (s_cur (q_st q)))
          <= 4294967296) ->
    (q_mode q = M_LEN \/ q_mode q = M_LEN_ ->
       (len_gate14 q = true ->
          if_wf_lax (len_args q) /\ if_wf_tbl (len_args q)
          /\ br_have (q_br q) <= 4294967290
          /\ o_left (q_ob q) <= 4294967295)
       /\ LcSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
       /\ TblSide (tbl_of (q_st q) (t_distcode (s_tab (q_st q))))
       /\ 0 <= w_wnext (s_win (q_st q))) ->
    (q_mode q = M_TABLE \/ q_mode q = M_LENLENS \/ q_mode q = M_CODELENS ->
       lens_ok (b_lens (s_bld (q_st q)))) ->
    (q_mode q = M_TABLE \/ q_mode q = M_LENLENS ->
       forall q', q_mode q' = M_CODELENS -> q_pos q' ->
         arm_ok q' (inf_CODELENS14 c q')) ->
    (q_mode q = M_CODELENS ->
       TblSide (tbl_of (q_st q) (t_lencode (s_tab (q_st q))))
       /\ 0 <= b_have (s_bld (q_st q))
       /\ 0 <= b_nlen (s_bld (q_st q)) /\ 0 <= b_ndist (s_bld (q_st q))
       /\ (forall q', q_mode q' = M_LEN_ -> q_pos q' ->
             arm_ok q' (inf_LEN_14 q'))) ->
    step_ok14 c q.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateThy14 ()) [] "#-3pp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g03o_g0000S10g001OS11f0O1g00?PS12g00RKS13g03g4S14g03eWS15g00JmS16f1O!s$%2g002oS17g003IS18g004gS19f2O1g041?S1:O3g042]S1;f3O1pB1000g044BS1<Q17Q18Q19f3!sW$4\S1=O3Q!s@56:S1>!s@87XS1?O3!s=396S1@O3O2O2!tv$:JS1Ag0241S1BQ12Q13g01e\S1Cg00AKS1Df5O1f0O2O2i201jpB1120!sQ+hYS1EQ1Df4!ur%O2!uB%!ta04O1g01FSS1F!t{2!s@$4:TS1G!t{/!s=%<2S1H!t{%Q1AQ!wI$BgS1Ig00DOS1JO1Q14Q15Q16f5!wD'!ti'0RiS1Kg00THS1L!sI0!ts85O1Q!tn%!s80!tO$!tM%!s}$3d8S1M!tC&6!sx%S1N!tF&NQ!tl$CjS1OQ!s%&J!sK'PO1S1Q!tM:6!tM4!s8$GO3!wo$OGS1Rg00IOS1SQ16f7!zX$PiS1Tg00MjS1U!s=&!uZ&!yk&!sv,7!uE&!uC-4=PS1V!uC&8!tt%WO1S1X!uF$g01:;S1YQ1Xg04?0S1ZQ1I!uH$Q1MQ1W!vk%!uj&ES1[Q!s%~[!vi+!vo'\!s5/!s$MS1]!wK:8!vs$6ES1^!wP/!s=$4?PS1_!x|+7g007cS1`g008CS1af9!sc$9jS1b!w'$g00:eS1cg00<IS1df:O1O1!s?%=lS1eQ!s:-!{D%?lS1fQ1D!s='I!ul$O!s+'!s%kPO1!s$SS1g!s1,h!y4&0E4S1ig00FRS1j!u'-!t8+!s[-k!#3{$!w>,Ag00GnS1lQ!{8%!v^%LIS1mQ!{3%9!s`%n!{6%!vD$R!sS,Q1TQ!sB,2Q13Q1KQ!~I%9!tF&!tA2!xY-!t<$4@nS1o!#4B1!s@%BLS1p!xs/!s=%CjS1q!#4B$g04EHS1rg04FjS1sg04HHS1tQ16!v%%O1!};,!t--:O1Q!tC%!s80p!yq%!}g-0O1Q1qO3S1uQ11f1!v>$WDS1vf2g04IeS1wf?f!uX-!s+%i212q'pB112!~c4;!sz&!vk0<O1Q!w;+<!vY+1!#30-KMS1xQ!uT%!sI$S1y!#6m$!sJ,LkS1zQ!s>5NIS1{!s>+!uX3_O3S1|!uX&Q!uS&OhS1}f2O1!uQ1!uK%S1~!xH39!u;%8g00bAS20Q18f0O2!t9,=O1f0O3!s4$!s:'?!s:'7Q18f1Q1:O3Q1;fA!w~4f2Q!#<q/f2Q!#<g/f2Q!#<]+f2Q!#<S+!u~$!#<I%Q1CQ1DfC!#<?&!#<:-Q!#<5$B!zu'!tO33Q!#<'/f3Q!#;y+f3Q!#;o0!#7L+!#;e&C!wy$21!#;h+!|;,C!|;,!tD34!#:2,f4!#;T2Q!#;O'D!~D&2!tQ$2Q22Q!#;07f5!sw/5!#:~%!zH,E!~5&U!s3&!zH'!{,/f6!#:e0Q!#:`'F!tR%3O1S24!u^&YQ24Q!#:V023!#:V&!#8V6f7Q!#8L+f7Q!#8B-Q1`Q1afGO1Q!#83%Q1cQ1dfHO!#7m&e!s512Q!#7w$!s8&!#68$Q1iQ1j!s:'!#5o4Q!#5j'G!}P/G!uU%5!#5e5!sN$TQ!sB,!xP1GO!#5e>f8Q!#5[/f8Q!#5Q+f8Q!#5G&Q1rQ1s!~b&HO!#588f9!#53,f9!#5--u!~B/Q1wfM!#4j4!#4d4f:!#4_4J!v5/J!v5%6O1O2S27O1S28!y3-!#4c&!sM&9!#4K/Q1zQ!s94{!s9+!#3m%S2:!tt'g04QLS2;fKfJO2i224Hcod!u+$2i233Hcl!s3$3i246Hlens3!s6$4i253Hln!s3$5i263Hco!s3$6i273Hct!s3$7i283Hce!s3$8i293Hcs!s3$9i2:3Hgz!s3$:i2;3Hm!s@%;i2<2Hm!s2$<f1!vT%Q19f>O1g04S2S2<!wW'Q2<!#5<'@!#:<42<!#5=0!s7$>!s73?!st0!#5@>B!#5@=A!zP'S2=!tV7FO3S2>!s:1GO3S2?!s7-HO3S2@O!#5O=B!{a'!{z3!s?+O2S2A!tP,2>Q2@!#5;12!yQ$B!#52%B!#52%S2C!s]1?!#4y-D!#4y-D!t;+1S2D!s\&2@!#4r5E!ze%EO1S2F!#4r+F!#4r2E!#4r/S2G!vb7^!wp0!#4w4F!#4w3GO!#4w/!s5,!#4w&!s8&!#4w/!s:&!#4w>F!}h/!#7N%H!#4w5F!#4w%H!#4w8FO!#4w/S2I!um7oO3S2J!s:1pO3S2K!s7-qO3S2LO!#5-2!#6%&1S2M!xL-JQ2K!#4u:L!#4u:S2N!xY'L!u\0I!v+/I!t<%O!#4n$P!w6,!#4k,!sJ&Q!#4k4Q!#4k4Q!#4k/O2S2R!#4k&0]CS2S!uy'8g00]aS2Tp-0!s:$Tf0g04TP!#54$g04V4fJO1g04WU!s/&Y5!s/&ZS!s/&\!sJ']!sJ'_!sJ'`X!s/&b8!sy+cZ!s1+e:!s1+f!s<,h<!s1+i^!sf&k?!s/&l_!sC+nD!s1%Q1w!s/'}!sL%0XeS2!t[&1CP!sa&ok!s/%51K!s/&2n!s/&4O!s/&5!s8'7!s8'91!s/&:Q!s/&<0!s/&=!sJ$i2=1xn0112=000P0!s#b!x9$!#\g%225S2Vg022MS2Wf0O1Q2WfK!#4c&Xg05>oS2YQ2Yg05?KS2ZQ2Zi2>2q0i2?1ri2@1m!tj+5101211012>2012>12?1012@00pB012@S2[g05?hfJfIfHf:O4Q19fIO1f:O6Q2;fJfIO2S2\e!sV$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!#:D/!#9k%!s8%=!#:?>1=!#:?11=!#:?11=!#:?-1=!#:?-!#9_41=!#9_%]!s:1GO3S2^!s7-HO3S2_!sl%!#8{-]Q2_O2Q!#8X/]Q2^O2Q!#86+_Q!#7E41=Q1^O3S2`!s7-_O3S2aO2S2bQ!#5141=!#51%c!s:1pO3S2d!s7-qO3S2e!t{%!#4s-cQ2dO2S2fQ!#4G+eQ!~|'Q2SQ2Tg05AO!xX'gQ2TQ!~}$f0Q2XQ!z%$Q!y|$!ylFi2A1i!x]$AS2hg05BoS2i!yt&GQ!#46$1=!s+$7Q18f0!xi+K!xi'!zX'jf9!zK0!sb/<!se,!#Nb/0!#Nb10!#Nb-0!#@H@L!#@H=K!#9y&!tq1kf8!tqG!z,$l!s90!z+$m!s6,!z'$nO!#@d=!tQ$S2o!#@g6K!#;j&S2p!tr3qf7!tr>2lQ2nO!#A11oO1S2r!t5%2r!#O=/!s|'sf6!s|BmO!#AP,K!#AP-!u@&t!#AS&u!t%1vf5!t%;2n!#Au/!tw%wO!#Ai'w!#Ai-2rO!#OX2!t1'xf4!w~G!}c$y!s6,!}b$zO!#B/+g00`iS2{g00aGS2|!#`M,!#g%&2}!#A|%!ul&~O2Q!sO0!#cX%S30!#B9%!sO%3!#Cr%!#C1/LO!#C1/!s5,!#C1&!s8&!#C1/!s:&!#C1>!we$mQ!wY%S3!#C$%2uQ2p!sZ%S33!v`034Q2b!xX$`Q2aQ33f0Q2`g03Z3S35!vl-8!#3O%Z!#3L'!s%wn0112@!#<zfi2B1!#;2$BS36g03j1S37Q1^f0O6S38Q2Zg03kjS39!xt+Q2{Q2|Q!xX+M!x/%:!xX%!xF+!s=&;!xF6N!xF1N!xF4N!xF6N!xFEM!#EK-!tN&<!#HQ5!sN$TQ!sB,!#3e0!s`$!#HQ&S3=O2f0O2S3>i2C1HpB212Ci2D2Hx!vX$D!#@E$aQ!xx+36Q37Q1_!vc%?Q2ZQ3>!s^%!sX,n20010000102110001!z/+D!}dGoO3S3@!s90pO3S3A!s6,qO3S3BO!#Iw2!}$&CO1!#9z13Df2!tI>3@Q3AO!#JA5g05DYS3EfO!#JF;3F!t81GQ2f!#=H'Q3Ff0Q2c!v`4o!v`%H!v`$9!#Kb53EfQ!tB;!w{%I!w>3!t>$!t62p!t6%J!t6$I!wp<0!wpM3B!z0&3!#h4-Q1xQ!w>$!#LQ0!s94{!s9+0Q!#g_25F=!#g\:!|%'S3K!w41LQ2e!uk4q!uk%M!v{&3K!vO%N!uu/!uU-O>!#A^$Q2g!tx$1!vk%VQ!#I-+J!|C%!#A{QS3Oeg05G]!#Br%3Pg05IAS3QfJfI!vt/g03NDS3R!{H+2<O3O1!u\'S!s>%Q1=!s?$S3T!uj32<f0O6!ug&2Z!ug%Ui2E2H0!um$E!sr$CQ3RQ3TO1e!xM<RQ3@!tH,V!z{$!ze%U!so32c!soBA!so,W!z\$J!so:d!soBB!so,X!x`$M!so:e!soA2z!so,YQ2aQ!#4r%!so5a!soBy!so,ZQ2`Q38!so:`!so1O8O6Q!#NEv>!#MO+>!#NE?>!#NE2>!#NE2>!#NE/>!#NEA>!#G>$3[!s:1GO3S3\!s7-HO3S3]O!#NE23[Q3]!#NE13[Q3\!#NE-3]!#NE6>!#C`$3^!s7-_O3S3_O2S3`!#NE6>!#9U%a!s:1pO3S3b!s7-qO3S3cO!#NE23aQ3bO2S3d!#NE+3c!#NE1Q2gQ2hQ!#ME4>Q!#Lz9>Q!#KH9>Q!#Im9>Q!#I09>Q!#HF9>Q!#GT9>Q34Q3`!uU$^Q3_!#D3$3^!#3i&>!s+$!#D-,!#D1}!#D-l!|2$BS3eQ!#C|,fQ!#@?7!uk$!uc'!sX&!#@q%gQ!#@qf>Q!#?g9>Q3GQ3d!yq+!#>n$3a!t]4!#>n%hQ!#=^7!s`$!sX2!#>8%iQ!#>8f>Q3LQ3c!t34!#<X%j!t3$!#<N=3OeQ3PQ!#;?0>Q!#:w+>!#:w%k!t13!#:w,!#6Z33k!#7K8>Q3V!vc$h!s^:a!s^<W!vi$i!s^:b!s^<X!v<$j!s^:c!s^<Y!z:$g!s^:_!s^<Z!}W$f!s^:^!#9j~!#9j,!#8t,?!#9j??!#9j2?!#9j2?!st3!#9j??!#9j%l!s:1GO3S3m!s7-HO3S3n!#9j4lQ3n!#9j2lQ3m!#9j/n!#9j6?!#9j%o!s7-_O3S3pO2S3q!#9j6?!#9j%r!s:1pO3S3s!s7-qO3S3t!#9j4rQ3sO2S3u!#9j,t!#9jJ?!#9j:?!#9j:?!#9j:?!#9j:?!#9j:?!#9j:?Q34Q3q!uU$oQ3p!#9j%o!~\'?!s+$!#9j0!#9mz!#9jtv!#9j-wQ!#9j9p!uc,!sX&!#9j%xQ!#9jf?!#9j:?Q3GQ3u!yq+!#9j%r!t]4!#9j%yQ!#9j9s!sX4!#9j%zQ!#9jf?Q3LQ3t!t34!#9j%{Q!#9jV?!#9j,?!#9j%|!t13!#9j?|!#7:8?Q3V!vc$y!s^:r!s^<W!vi$z!s^:s!s^<X!v<${!s^:t!s^<Y!z:$x!s^:p!s^<Z!}W$w!s^:o!#9j~!#9j,@!#8t+@!#9j?@!#9j2@!#9j2@!#9j/@!#9jA@!#9j%}!s:1GO3S3~!s7-HO3S40!#9j4}Q40!#9j2}Q3~!#9j-40!#9j6@!#9j$41!s7-_O3S42O2S43!#9j6@!#9j$44!s:1pO3S45!s7-qO3S46!#9j344Q45O2S47!#9j+46!#9jJ@!#9j:@!#9j:@!#9j:@!#9j:@!#9j:@!#9j:@Q34Q4!xn$41Q42!#9j$41!~\'@!s+$!#9j3!#9mw!#9js48!#9j,49Q!#9j842!uc,!sX&!#9j$4:Q!#9jf@!#9j:@Q3GQ47!yq+!#9j$44!t]4!#9j$4;Q!#9j845!sX4!#9j$4<Q!#9jf@Q3LQ46!t34!#9j$4=Q!#9jV@!#9j,@!#9j$4>!t13!#9j>4>!#7:8@Q3V!vn$;!s^:4!s^<WQ45Q!vS&!s^55!s^<XQ46Q!u~&!s^56!s^<YQ42Q!y|&!s^52!s^<Z!}b$9!s^:1!#9j~!#9j'g05JjS4!#8y+4!#L[?4!#L[24!#L[24!#L[/4!#L[A4!#L[%4@!s:1GO3S4A!s7-HO3S4B!#9o34@Q4B!#9o14@Q4A!#9o/B!#9o54!#L[%4C!s7-_O3S4DO2S4E!#9o54!#L[%4F!s:1pO3S4G!s7-qO3S4H!#9o4FQ4GO2S4I!#9o,H!#9oI4!#L[:4!#L[:4!#L[:4!#L[:4!#L[:4!#L[:4?Q34Q4E!uU$CQ4D!#9o%C!~a&4!#L[9!s%%!#9rq!#9otJ!#9o-KQ!#9o9D!uc,!sX&!#9o%LQ!#9oe4!#L[:4?Q3GQ4I!yq+!#9o%F!t]4!#9o%!#mn$!#9o5G!sX4!#9o%NQ!#9oe4?Q3LQ4H!t34!#9o%OQ!#9oU4!#L[,4!#L[%4P!t13!#9o?P!#7?74?Q3V!vn$!#q=94F!s^<WQ4GQ!vS&!s^5G!s^<XQ4HQ!u~&!s^5H!s^<YQ4DQ!y|&!s^5D!s^<Z!}b$K!s^:C!#9o~!#9o-LHS4Q!#8y+Q!#9o?Q!#9o2Q!#9o2Q!#9o/Q!#9oAQ!#9o%R!s:1GO3S4S!s7-HO3S4T!#9o4RQ4T!#9o2RQ4S!#9o/T!#9o6Q!#9o%U!s7-_O3S4VO2S4W!#9o6Q!#9o%X!s:1pO3S4Y!s7-qO3S4Z!#9o4XQ4YO2S4[!#9o,Z!#9oJQ!#9o:Q!#9o:Q!#9o:Q!#9o:Q!#9o:Q!#9o:QQ34Q4W!uU$UQ4V!#9o%U!~a'QQ!#9o=!#9rq!#9ot\!#9o-]Q!#9o9V!uc,!sX&!#9o%^Q!#9ofQ!#9o:QQ3GQ4[!yq+!#9o%X!t]4!#9o%_Q!#9o9Y!sX4!#9o%`Q!#9ofQQ3LQ4Z!t34!#9o%aQ!#9oVQ!#9o,Q!#9o%b!t13!#9o?!#px84QQ3V!vn$_!s^:X!s^<WQ4YQ!vS&!s^5Y!s^<XQ4ZQ!u~&!s^5Z!s^<YQ4VQ!y|&!s^5V!s^<Z!}b$]!s^:U!#9o~!#9o-MfS4c!#8y+c!#9o?c!#9o2c!#9o2c!#9o/c!#9oAc!#9o%d!s:1GO3S4e!s7-HO3S4f!#9o4dQ4f!#9o2dQ4e!#9o/f!#9o6c!#9o%g!s7-_O3S4hO2S4i!#9o6c!#9o%j!s:1pO3S4k!s7-qO3S4l!#9o4jQ4kO2S4m!#9o,l!#9oJc!#9o:c!#9o:c!#9o:c!#9o:c!#9o:c!#9o:cQ34Q4i!uU$gQ4h!#9o%g!~a'cQ!#9o@!#9rn!#9otn!#9o-oQ!#9o9h!uc,!sX&!#9o%pQ!#9ofc!#9o:cQ3GQ4m!yq+!#9o%j!t]4!#9o%qQ!#9o9k!sX4!#9o%rQ!#9ofcQ3LQ4l!t34!#9o%sQ!#9oVc!#9o,c!#9o%t!t13!#9o?!#pE84cQ3V!vn$q!s^:j!s^<WQ4kQ!vS&!s^5k!s^<XQ4lQ!u~&!s^5l!s^<YQ4hQ!y|&!s^5h!s^<Z!}b$o!s^:g!#9o~!#9o-ODS4u!#8y+u!#9o?u!#9o2u!#9o2u!#9o/u!#9oAu!#9o%v!s:1GO3S4w!s7-HO3S4x!#9o4vQ4x!#9o2vQ4w!#9o/x!#9o6u!#9o%y!s7-_O3S4zO2S4{!#9o6u!#9o%|!s:1pO3S4}!s7-qO3S4~!#9o4|Q4}O2S50!#9o,~!#9oJu!#9o:u!#9o:u!#9o:u!#9o:u!#9o:u!#9o:uQ34Q4{!uU$yQ4z!#9o%y!~a'uQ!#9oC!#9rk!#9os51!#9o,52Q!#9o9z!uc,!sX&!#9o$53Q!#9ofu!#9o:uQ3GQ5!yq,!#9o%|!t]4!#9o$54Q!#9o9}!sX4!#9o$55Q!#9ofuQ3LQ4~!t34!#9o$5!#8g$!#9oRu!#9o,u!#9o$57!t13!#9o>57!#7?8uQ3VQ4|Q!vM&!#7?4|!s^<WQ4}Q!vS&!s^5}!s^<XQ4~Q5!#;g:~!s^<YQ4zQ!y|&!s^5z!s^<ZQ4yQ!{6&!s^5y!#9o~!#9o-PbS58!#8y'58!#9o>58!#9o158!#9o158!#9o-58!#9o@58!#9o$59!s:1GO3S5:!s7-HO3S5;!#9o359Q5;!#9o159Q5:!#9o-5;!#9o558!#9o$5!s7/_O3S5=O2S5>!#9o55!%>2$S5?!s:1pO3S5@!s7-qO3S5A!#9o35?Q5@O2S5B!#9o+5A!#9oI58!#9o958!#9o958!#9o958!#9o958!#9o958!#9o958Q34Q5>!uU$<Q5=!#9o$5<!~a&58Q!#9oF!#9rh!#9otC!#9o-DQ!#9o85=!uc,!sX&!#9o%EQ!#9oe58!#9o958Q3GQ5B!yq+!#9o$5?!t]4!#9o%FQ!#9o85@!sX4!#9o%GQ!#9oe58Q3LQ5A!t34!#9o%!$dS$!#9oQ58!#9o+58!#9o%I!t13!#9o?I!#7?758Q3V!vn$F!s^:?!s^<WQ5@Q!vS&!s^5@!s^<XQ5AQ5!$gS95A!s^<YQ5=Q!y|&!s^5=!s^<Z!}b$D!s^:<!#9o~!#9o-R@S5J!#8y+J!#9o?J!#9o2J!#9o2J!#9o/J!#9oAJ!#9o%K!s:1GO3S5L!s7-HO3S5M!#9o4KQ5M!#9o2KQ5L!#9o/M!#9o6J!#9o%N!s7-_O3S5OO2S5P!#9o6J!#9o%Q!s:1pO3S5R!s7-qO3S5S!#9o4QQ5RO2S5T!#9o,S!#9oJJ!#9o:J!#9o:J!#9o:J!#9o:J!#9o:J!#9o:JQ34Q5P!uU$NQ5O!#9o%N!~a'JQ!#9oI!#9re!#9otU!#9o-VQ!#9o9O!uc,!sX&!#9o%WQ!#9ofJ!#9o:JQ3GQ5T!yq+!#9o%Q!t]4!#9o%XQ!#9o9R!sX4!#9o%YQ!#9ofJQ3LQ5S!t34!#9o%!x+$!#9oSJ!#9o,J!#9o%[!t13!#9o?[!#7?8JQ3V!vn$X!s^:Q!s^<WQ5RQ!vS&!s^5R!s^<XQ5SQ!u~&!s^5S!s^<YQ5OQ!y|&!s^5O!s^<Z!}b$V!s^:N!#9o~!#9o,1>jS5\!#8y+\!#9o?\!#9o2\!#9o2\!#9o/\!#9oA\!#9o%]!s:1GO3S5^!s7-HO3S5!%Gd45]Q5!%Gd25]Q5!%Gd/5!%Gd65\!#9o%`!s7-_O3S5aO2S5!%Gd65\!#9o%c!s:1pO3S5d!s7-qO3S5!%Gd45cQ5dO2S5!%Gd,5e!#9oJ\!#9o:\!#9o:\!#9o:\!#9o:\!#9o:\!#9o:\Q34Q5b!uU$`Q5!%=R%5`!~a'\Q!#9oL!#9rb!#9otg!#9o-!$re$!#9o5a!uc,!sX&!#9o%iQ!#9of\!#9o:\Q3GQ5f!yq+!#9o%c!t]4!#9o%!$s^$!#9o5d!sX4!#9o%kQ!#9of\Q3LQ5e!t34!#9o%lQ!#9oV\!#9o,\!#9o%m!t13!#9o?m!#7?8\Q3V!vn$!$w,95c!s^<WQ5dQ!vS&!s^5d!s^<XQ5eQ!u~&!s^5e!s^<YQ5aQ5!$y]95a!s^<Z!}b$!$zu95`!#L`~!#L`-S^S5n!#8y+n!#9o?n!#9o2n!#9o2n!#9o/n!#9oAn!#9o%o!s:1GO3S5p!s7-HO3S5q!#9o4oQ5q!#9o2oQ5p!#9o/q!#9o6n!#9o%r!s7-_O3S5sO2S5t!#9o6n!#9o%u!s:1pO3S5v!s7-qO3S5w!#9o4uQ5vO2S5x!#9o,w!#9oJn!#9o:n!#9o:n!#9o:n!#9o:n!#9o:n!#9o:nQ34Q5t!uU$rQ5s!#9o%!$t-&5nQ!#9oO!#9r_!#9oty!#9o-!$r2$!#9o5s!uc,!sX&!#9o%{Q!#9ofn!#9o:nQ3GQ5x!yq+!#9o%u!t]4!#9o%|Q!#9o9v!sX4!#9o%}Q!#9ofnQ3LQ5w!t34!#9o%~Q!#9oVn!#9o,n!#9o$60!t13!#9o>60!#7?8nQ3V!vn$|!s^95u!s^<WQ5vQ!vS&!s^5v!s^<XQ5wQ!u~&!s^5w!s^<YQ5sQ5!$y&95s!s^<Z!}b$!$zB95r!#9o~!#9o-U<S61!#8y'61!#9o>61!#9o161!#9o16!%41/61!#9o@6!&H3$S62!s:1GO3S6!sk/HO3S64!#9o362Q64!#9o162Q63!#9o-64!#9o561!#9o$65!s7-_O3S66O2S67!#9o56!&>f$S68!s:1pO3S69!s7-qO3S6:!#9o368Q69O2S6;!#9o+6:!#9oI61!#9o961!#9o961!#9o961!#9o961!#9o961!#9o961Q34Q67!uU$5Q66!#9o$6!$sY&61Q!#9oR!#9r\!#9os6<!#9o,6!$qW$!#9o466!uc,!sX&!#9o$6>Q!#9oe61!#9o961Q3GQ6;!yq+!#9o$68!t]4!#9o$6!%S]$!#9o469!sX4!#9o$6@Q!#9oe61Q3LQ6:!t34!#9o$6AQ!#9oU61!#9o+61!#9o%B!t13!#9o?B!#7?761Q3V!vn$!%W+968!s^<WQ69Q!vS&!s^59!s^<XQ6:Q!u~&!s^5:!s^<YQ66Q!y|&!s^56!s^<Z!}b$!$yg965!#9o~!#9o-VZS6C!#8y+C!#9o?C!#9o2C!#9o2C!#9o/C!#9oAC!#9o%D!s:1GO3S6E!s7-HO3S6F!#9o4DQ6F!#9o2DQ6E!#9o/F!#9o6C!#9o%G!s7-_O3S6HO2S6I!#9o6C!#9o%J!s:1pO3S6K!s7-qO3S6L!#9o4JQ6KO2S6M!#9o,L!#9oJC!#9o:C!#9o:C!#9o:C!#9o:C!#9o:C!#9o:CQ34Q6I!uU$GQ6H!#9o%!$sY&6CQ!#9oU!#9rY!#9otN!#9o-!$qW$!#9o5H!uc,!sX&!#9o%PQ!#9ofC!#9o:CQ3GQ6M!yq+!#9o%J!t]4!#9o%QQ!#9o9K!sX4!#9o%RQ!#9ofCQ3LQ6L!t34!#9o%SQ!#9oVC!#9o,C!#9o%T!t13!#9o?!%lY86CQ3V!vn$Q!s^:J!s^<WQ6KQ!vS&!s^5K!s^<XQ6LQ!u~&!s^5L!s^<YQ6HQ!y|&!s^5H!s^<Z!}b$!$yg96G!#9o~!#9o-X8S6U!#8y+U!#9o?U!#9o2U!#9o2U!#9o/U!#9oAU!#9o%V!s:1GO3S6W!s7-HO3S6X!#9o4VQ6X!#9o2VQ6W!#9o/X!#9o6U!#9o%Y!s7-_O3S6ZO2S6[!#9o6U!#9o%\!s:1pO3S6]!s7-qO3S6^!#9o4\Q6]O2S6_!#9o,^!#9oJU!#9o:U!#9o:U!#9o:U!#9o:U!#9o:U!#9o:UQ34Q6[!uU$YQ6Z!#9o%!$sY&6UQ!#9oX!#9rV!#9ot`!#9o-!$qW$!#9o5Z!uc,!sX&!#9o%bQ!#9ofU!#9o:UQ3GQ6_!yq+!#9o%\!t]4!#9o%cQ!#9o9]!sX4!#9o%dQ!#9ofUQ3LQ6^!t34!#9o%eQ!#9oVU!#9o,U!#9o%f!t13!#9o?f!#7?8UQ3V!vn$c!s^:\!s^<WQ6]Q!vS&!s^5]!s^<XQ6^Q!u~&!s^5^!s^<!}#$!y|&!s^5Z!s^<Z!}b$!$yg96Y!#9o~!#9o'Q1!&sk,o!%Xu?o!%Xu2o!%Xu2o!%Xu/o!%XuAo!#9j%g!s:1GO3S6h!s7-HO3S6i!#9j4gQ6i!#9j2gQ6h!#9j/i!%Xu6oQ1^!tv0!&^3$!%Xl5o!#9a%j!s:1pO3S6k!s7-qO3S6lO2S6m!#9d2jQ6kO2!#9a,!$xA0!sg%2[g05YV!#9c%:f2g05[>S6n!sf$mQ20!sO%O2S6oO3O1f1Q!sC&kQ!s8%O!#9@0!y@v!&{0,p!y@@p!y@3p!y@3p!y@0p!y@Bp!y@&p!s:1!y@$q!s7-!y@$r!y@5pQ6r!y@3pQ6q!y@0r!y@7p!y@0p!y@>p!y@&s!s:1!y@$t!s7-!y@$uO2S6v!y@3sQ6t!y@0u!y@4p!y@%[X!y@0]BS6w!sf$v!y+$t!sa$!yI%pO2S6xO3!yK'!sN%tQ!s:$!yK~!yK'q!v],q!yK@q!yK3q!yK3q!yK0q!yKBq!yK&y!s:1!yK$z!s7-!yK${!yK5yQ6{!yK3yQ6z!yK0{!yK7q!yK0q!yK>q!yK&|!s:1!yK$}!s7-!yK$~O2S70!yK3|Q6}!yK0~!yK4qQ2[f0!y#'qO2S71O1Q2RQ1AQ28Q2:!&?}%1wfLfK!&A}%!&@'5L!&b3%7!&@-Rf0!&JX+L!&K$-L!&JF'!&iG6!&KF$73!&Ct3!s94{!s9+!&iG%!st6N!st%4!st54!st54!st-!v<,PfO!v<=P!v<'5!v<V!ty1!'6:&!tv1!sB%Q!u=%6!u&56!u&/!s_5R!s_%7!s_57!s_+!ua,TfS!ua=T!ua'8!ua\!td'T!ua6{!sB&U!sB,~!sG8V!sG-!u1,XfW!u1=XO!&H/V!u-,!tI'X!tI-g05]\f[fZfYfKf=fCQ6wQ6|Q70!s/$}Q6~Q71!#7&%9f5f1f0O:i2F2C!#6W$Fi2G2C!#6i$G!sD$2!#IS,121!#L~,Ci2H2C!#7C$H!sREI2C!#7u$I!sREJ2C!&EB$J!sR=i2K1apB212K!#91~O!#{?$!s8'_!#91?_!#912_!#912_!#91/_!#91A_!#91$79!s:1GO3S7:!s7-HO3S7!$qZ479Q7!$qZ279Q7!$qZ/7!$qZ61_!#X\$7!s7/_O3S7=!#978_!#97$7>!s:1pO3S7?!s7-qO3S7!'%9$!#94-7>Q7?!#94-7@!#943_Q2[f3Q6wQ7<Q7=!#9=&_O2O3!#7\%!&~h&IO!&~h2JO!&]=/!s5,!&]=&!s8&!&]=/!s:&!&]=8!&{B'!&{m/TQ!&{a$O!&\x3IO!&\x,O2S7A!u%0J!u%4K!u%1!s5,2Q2~!tx+3!to5S7B!tr'7!tr2J!tr&6!tr9J!tr/S7C!#4y&}fKO1Q!#<\W!uV'L!uV4M!uV1!s5,2Q3:!uV,;!uV6DQ3=!uY&!uN%NO!#=b,!#<N%!',J$1S7F!uy0!sQ$TQ!sE'!uy3N!uy,S7G!uw,OO1Q!#<?W!tq'P!tq/!#<F'O1S7H!tn0QO!&n-,Q!sN,!tw3Q!tw/I!si0R!si/R!t9/J!sl3!sD+S7K!uc,SO1Q!#<AW!tP'T!tP/T!tP/L!tP3!#<J'S7Mg05_GfVfUfG!#:='7i2L2L!#7i$Li2M2L!#7{$M!#8i50!#9=0N2L!#8U$N!#9iDO2L!#9i$O!sR'1!sR6!#9d~!#9d&!#I%,^!#9d?^!#9d2^!#9d2^!#9d/^!#9dA^!#9d%N!s:1GO3S7O!s7-HO3S7PO!#9d3NQ7P!#9d2NQ7O!#9d/P!#9d6^!#9d%Q!s7-_O3S7R!#9d8^!#9d%S!s:1pO3S7T!s7-qO3S7UO!#9d3SQ7T!#9d/U!#9d3^!#9d%nQ7QQ7R!#9d&^!#9d%!#7d$7BQ!#5{'2U!#5{[!#4~'7FQ!#3z'2U!#3z[7HQ!~p%7JQ!~5+2U!~5\7LQ!}R$`n!}R3!{#$L!s+$!}FD!s+$!}@D!s+$!}:~!}:I!'by,F!}:@F!}:3F!}:3F!}:0F!}:BF!}:&V!s:1!}:$W!s7-!}:$!#uV47VQ7!#uV27VQ7!#uV/7!#uV61F!}:&Y!s7-!}:$ZO2S7!#uV61F!}=&\!s:1!}=$]!s7-!}=$!#uV47\Q7]O2S7!#uV,7!#uVJ1F!&<a:F!&<a:F!&<a:F!&<a:F!&<a:F!&<a:FQ34Q7[!uU$YQ7!#uV%7!#uV&1F!s+$!#uVW!s%5!#uhA!#uVs7!#uV-7!#uV:7Z!uc,7!#uV-7!#uVg1F!&<a:FQ3GQ7_!yq+!#uV$7\!t]4!#uV$7!#uV:7]!sX4!#uV$7!#uVg1FQ3LQ7^!t34!#uV$7!#uVW1F!&<a,F!#uV$7f!t13!#uV>7!#uV81FQ3V!vn$!#uV97\!s^<WQ7]Q7!#uV97]!s^<XQ7^Q7!#uV97^!s^<!}#$7!#uV97Z!s^<Z!}b$!#uV97!#uV~!#uV-!'xb,G!#9j?G!#9j2G!#9j2G!#9j/G!#9jAG!#9j%g!s:1GO3S7h!s7-HO3S7!#uV47gQ7!#uV27gQ7!#uV/7!#uV7G!#9j%j!s7-_O3S7kO2S7l!#9j6G!#9j%m!s:1pO3S7n!s7-qO3S7o!#9j4mQ7nO2S7p!#9j,o!#9jJG!#9j:G!#9j:G!#9j:G!#9j:G!#9j:G!#9j:GQ34Q7l!uU$jQ7k!#9j%!%j^&1G!s+$!#9ji!#9mA!#9jtq!#9j-!%hb$!#9j5!&pT'GQ!sX&!#9j%sQ!#9jfG!#9j:GQ3GQ7p!yq+!#9j%m!t]4!#9j%tQ!#9j9n!sX4!#9j%uQ!#9jfGQ3LQ7o!t34!#9j%vQ!#9jVG!#9j,G!#9j%w!t13!#9j?!$fu81GQ3V!vn$t!s^:m!s^<WQ7nQ!vS&!s^5n!s^<XQ7oQ!u~&!s^5o!s^<YQ7kQ7!%oZ97k!s^<Z!}b$!%pr97j!#9j~!#9j,H!#8t+H!#9j?H!#9j2H!#9j2H!#9j/H!#9jAH!#9j%x!s:1GO3S7y!s7-HO3S7z!#9j4xQ7z!#9j2xQ7y!#9j/z!#9j6H!#9j%{!s7-_O3S7|O2S7}!#9j6H!#9j%~!s:1pO3S80!s7-qO3S81!#9j4~Q80O2S8!#Vp,81!#9jJH!#9j:H!#9j:H!#9j:H!#9j:H!#9j:H!#9j:HQ34Q7}!uU${Q7|!#9j%{!~\'H!s+$!#9jl!#9m>!#9js83!#9j,8!%i=$!#9j5!&pT'HQ!sX&!#9j$85Q!#9jfH!#9j:HQ3GQ82!yq+!#9j%~!t]4!#9j$8!#6{$!#9j480!sX4!#9j$87Q!#9jfHQ3LQ81!t34!#9j$8!'>=$!#9jRH!#9j,H!#9j$89!t13!#9j>8!$gP81HQ3V!vn$!#:J:~!s^<WQ80Q!vS&!t>50!s^<XQ81Q8!'A=981!s^<YQ7|Q8!%p597|!s^<ZQ7{Q8!%qM97{!#9j~!#9j,:!#8t+:!#9j?:!#9j2:!#9j2:!#9j/:!#9jA:!#9j$8:!s:1GO3S8;!s7-HO3S8<!#9j38:Q8<!#9j18:Q8;!#9j-8<!#9j6:!#9j$8=!s7-_O3S8>O2S8?!#9j6:!#9j$8@!s:1pO3S8A!s7-qO3S8B!#9j38@Q8AO2S8C!#9j,B!#9jJ:!#9j::!#9j::!#9j::!#9j::!#9j::!#9j::Q34Q8?!uU$=Q8>!#9j$8!%l3&1:!s+$!#9jo!#9m;!#9jtD!#9j-!%n>9!uk$!uc'!sX&!#9j%FQ!#9jf:!#9j::Q3GQ8C!yq+!#9j$8@!t]4!#9j%!%n>9!s`$!sX2!#9j%HQ!#9jf:Q3LQ8B!t34!#9j%IQ!#9jV:!#9j,:!#9j%J!t13!#9j?!$h'81:Q3V!vn$!%n898@!s^<WQ8AQ8!%n898A!s^<XQ8BQ!u~&!s^5B!s^<YQ8>Q8!%ph98>!s^<Z!}b$!%oP98=!#9j~!#9j'g01<2S8K!#8y'8K!#9o>8K!#9o18K!#9o18K!#9o-8K!#9o@8K!#9o%L!s:1GO3S8M!s7-HO3S8N!#9o4LQ8N!#9o2LQ8M!#9o/N!#9o58K!#9o%O!s7-_O3S8PO2S8Q!#9o58K!#9o%R!s:1pO3S8S!s7-qO3S8T!#9o4RQ8SO2S8U!#9o,T!#9oI8K!#9o98K!#9o98K!#9o98K!#9o98K!#9o98K!#9o98KQ34Q8Q!uU$OQ8P!#9o%!%l3&8KQ1!#9ou!#9r8!#9otV!#9o-!%n>9!uk$!uc'!sX&!#9o%XQ!#9oe8K!#9o98KQ3GQ8U!yq+!#9o%R!t]4!#9o%!vQ$!#9o6S!sX4!#9o%ZQ!#9oe8KQ3LQ8T!t34!#9o%[Q!#9oU8K!#9o+8K!#9o%\!t13!#9o?!#qS88KQ3V!vn$Y!s^:R!s^<WQ8SQ!vS&!s^5S!s^<XQ8TQ!u~&!s^5T!s^<YQ8PQ8!%ph98P!s^<Z!}b$!%oP98O!#9o~!#9o,5bTS8]!#8y+]!#9o?]!#9o2]!#9o2]!#9o/]!#9oA]!#9o%^!s:1GO3S8_!s7-HO3S8`!#9o4^Q8`!#9o2^Q8_!#9o/`!#9o6]!#9o%a!s7-_O3S8bO2S8c!#9o6]!#9o%d!s:1pO3S8e!s7-qO3S8f!#9o4dQ8eO2S8g!#9o,f!#9oJ]!#9o:]!#9o:]!#9o:]!#9o:]!#9o:]!#9o:]Q34Q8c!uU$aQ8b!#9o%!%l3&8]Q!#9oy!#9r5!#9oth!#9o-!%n>9!uk$!uc'!sX&!#9o%jQ!#9of]!#9o:]Q3GQ8g!yq+!#9o%d!t]4!#9o%!%n>9!s`$!sX2!#9o%lQ!#9of]Q3LQ8f!t34!#9o%mQ!#9oV]!#9o,]!#9o%n!t13!#9o?!#px88]Q3V!vn$!%n898d!s^<WQ8eQ8!%n898e!s^<XQ8fQ!u~&!s^5f!s^<YQ8bQ8!%ph98b!s^<Z!}b$!%oP98a!#9o~!#9o-d2S8!${Y+8!${Y?8!${Y28!${Y28!${Y/8!${YA8!${Y%8p!s:1GO3S8q!s7-HO3S8!$u?48pQ8!$u?28pQ8!$u?/8!$u?68!${Y$S8s!s7-_O3S8tO2S8u!#9o6!${b%8v!s:1pO3S8w!s7-qO3S8x!#9o4vQ8wO2S8y!#9o,x!#9oJo!#9o:o!#9o:o!#9o:o!#9o:o!#9o:o!#9o:oQ34Q8u!uU$sQ8t!#9o%!%l3&8oQ!#9o|!#9r2!#9otz!#9o-!%n>9!uk$!uc'!sX&!#9o%|Q!#9ofo!#9o:oQ3GQ8y!yq+!#9o%v!t]4!#9o%!%n>9!s`$!sX2!#9o%~Q!#9ofoQ3LQ8x!t34!#9o$9!y-$!#9oSo!#9o,o!#9o$91!t13!#9o>9!#pE88oQ3V!vn$!%n898v!s^<WQ8wQ8!%n898w!s^<XQ8xQ!u~&!s^5x!s^<YQ8tQ8!%ph98t!s^<Z!}b$!%oP98s!#9o~!#9o-ePS92!#8y'92!#9o>9!+~h1!s7$>!s73?!st0!#9o>92!#9o$9!sh2GO3S94!s7-HO3S95!#9o393Q95!#9o193Q94!#9o-95!#9o592!#9o$96!s7-_O3S97O2S98!#9o592!#9o$99!s:1pO3S9:!s7-qO3S9;!#9o399Q9:O2S9<!#9o+9;!#9oI92!#9o992!#9o992!#9o992!#9o992!#9o992!#9o992Q34Q98!uU$6Q97!#9o$9!%l3&92Q!#9o~2!#9r/!#9os9=!#9o,9!%n>9!uk$!uc'!sX&!#9o$9!+Odg92!#9o992Q3GQ9<!yq+!#9o$99!t]4!#9o$9!%n>9!s`$!sX2!#9o$9AQ!#9oe92Q3LQ9;!t34!#9o%BQ!#9oU92!#9o+92!#9o%C!t13!#9o?C!#7?792Q3V!vn$!%n8999!s^<WQ9:Q9!%n899:!s^<XQ9;Q!u~&!s^5;!s^<YQ97Q9!%ph997!s^<Z!}b$!%oP996!#9o~!#9o,3DYS9D!#8y+D!#9o?D!#9o2D!#9o2D!#9o/D!#9oAD!#9o%E!s:1GO3S9F!s7-HO3S9G!#9o4EQ9G!#9o2EQ9F!#9o/G!#9o6D!#9o%H!s7-_O3S9IO2S9J!#9o6D!#9o%K!s:1pO3S9L!s7-qO3S9M!#9o4KQ9LO2S9N!#9o,M!#9oJD!#9o:D!#9o:D!#9o:D!#9o:D!#9o:D!#9o:DQ34Q9J!uU$HQ9I!#9o%!%l3&9DQ!#9o~!s%&!$pd-!#9ooO!#9o-!%n>9!uk$!uc'!sX&!#9o%QQ!#9ofD!#9o:DQ3GQ9N!yq+!#9o%K!t]4!#9o%!%n>9!s`$!sX2!#9o%SQ!#9ofDQ3LQ9M!t34!#9o%TQ!#9oVD!#9o,D!#9o%U!t13!#9o?U!#7?8DQ3V!vn$!%n899K!s^<WQ9LQ9!%n899L!s^<XQ9MQ!u~&!s^5M!s^<YQ9IQ9!%ph99I!s^<Z!}b$!%oP99H!#L`~!#L`-fnS9V!#8y+V!#9o?V!#9o2V!#9o2V!#9o/V!#9oAV!#9o%W!s:1GO3S9X!s7-HO3S9Y!#9o4WQ9Y!#9o2WQ9X!#9o/Y!#9o6V!#9o%Z!s7-_O3S9[O2S9\!#9o6V!#9o%]!s:1pO3S9^!s7-qO3S9_!#9o4]Q9^O2S9`!#9o,_!#9oJV!#9o:V!#9o:V!#9o:V!#9o:V!#9o:V!#9o:VQ34Q9\!uU$ZQ9[!#9o%!$u[&9VQ!#9o~!#9o%!#9r%!#9ota!#9o-!$wf9!uk$!uc'!sX&!#9o%cQ!#9ofV!#9o:VQ3GQ9`!yq+!#9o%]!t]4!#9o%!$wf9!s`$!sX2!#9o%eQ!#9ofVQ3LQ9_!t34!#9o%!+W;$!#9oRV!#9o,V!#9o%g!t13!#9o?g!#7?8VQ3V!vn$!$w`99]!s^<WQ9^Q9!$w`99^!s^<XQ9_Q9!+Z;99_!s^<YQ9[Q9!$z899[!s^<Z!}b$!$xx99Z!#9o~!#9o-hLS9h!#8y+h!#9o?h!#9o2h!#9o2h!#9o/h!#9oAh!#9o%i!s:1GO3S9j!s7-HO3S9k!#9o4iQ9k!#9o2iQ9j!#9o/k!#9o6h!#9o%l!s7-_O3S9mO2S9n!#9o6h!#9o%o!s:1pO3S9p!s7-qO3S9q!#9o4oQ9pO2S9r!#9o,q!#9oJh!#9o:h!#9o:h!#9o:h!#9o:h!#9o:h!#9o:hQ34Q9n!uU$lQ9m!#9o%!'b>&9hQ!#9o~!#9o+ZQ2Y!#9ots!#9o-!$re$!#9o5m!uc,!sX&!#9o%uQ!#9ofh!#9o:hQ3GQ9r!yq+!#9o%o!t]4!#9o%!$s^$!#9o5p!sX4!#9o%wQ!#9ofhQ3LQ9q!t34!#9o%!+Wx$!#9oRh!#9o,h!#9o%y!t13!#9o?y!#7?8hQ3V!vn$!$w,99o!s^<WQ9pQ9!+Y`99p!s^<XQ9qQ9!+Zx99q!s^<YQ9mQ9!$y]99m!s^<Z!}b$!$zu99l!#9oz!}V&10P01!s$af0f;f:f9f8f7f6f5f4f3f2O;!uB$<!s+$@!t~_i2P4Hlen!s4$Pi2Q2Hp!s2$Qi2R1q!s1$Ri2S1c!s1$So").
Qed.
