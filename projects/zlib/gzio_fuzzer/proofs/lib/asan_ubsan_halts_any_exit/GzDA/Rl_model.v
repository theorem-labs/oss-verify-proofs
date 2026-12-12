(* SPDX-License-Identifier: MIT *)
(** * GzDA.Rl_model: deflate_rle's model, unrolled the way the machine runs it (row 6)

    As [Hf_model] does for deflate_huff: the loop's result [rle_res] (its tail is [Hf_model.huff_tailres],
    insert = 0 then [deflate_tail], which deflate_rle shares), the body split at the fill test ([rle_body_eq],
    over [DA_Model.rl_fill], [rl_scan] and [rl_tally], from the source's [DeflateSafe.rl_body_eq]), and the
    frame facts ([SCFGg], output growth) along the loop. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_slow_model Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Import DA_Model Hf_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Rl_model () := KReplay.lz_vm "##iXI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!u3g:!u3&Blk8loop_out00C!t$f;!v5'afe7rl_bodyI!uf72eq!vF/!ub26option!vJ4!sH,3snd!u#e4GzDA8DA_Model7rl_fillK!wIA1!tc=fst!vdg<RefDeflFast69st_bflush!y1=bool!x/g!v-18rl_tally!w/wscan!z0s!u#n!t#16rl_ru!t~t:!xI+0K!|3;1K!|3C!sHE2C!#3;p@!#5F&rle!~A$!v7t!#3A%_eqC56Stdlib6ZArith6BinInt1Z3lebC!#7pr9MIN_MATCH!t%t?ds_match_length!t/g5Trees=tr!{]%_distK!#9s>2!sD=8positive03!w:=su!w:u@set!v8t!t00<set_strstart!t+t=set_lookahead!u3uds!t+-!w`<ad!tIu;ds!vU+!ym@1!#;<s6st_lit!uf=eqb!ufyym_next!|7G1!tPt:!tP&end!#?l<list01I4!v9&9micromega:ZM!s1';!vN%!tb$!#BG=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#=}=!uq%1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!zC?bool!tB8!sx-=!sx0C!y]<4find!#M,;transC5!}E+!}=&6IntDef!~i&!sE>ad!t&97f_equal!#:oxdyn_dtree_fc!t0}l!t0{!#;y$!#5b%!#ABtset_pending_buf!t/g6ZIface7arr_se!u&u>ds!u%s!t-4lit_bufsize!v1n5wrap8!swn6wrap16!#=3;6shiftr!#<1F2!yruds!|%t!yr/g!yrv=!#Fw$_code_a!t,t8LITERALS!w3|!#5@{6d!v3$!s~t;set_!u'&K!t's7!t#$id!#DOu7!u&~!u&%!}Hu8set_Freq!x4vym_buf!#8?w4!u%l!#LG,35tlit!#MFt<!#UW$lit_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition rle_res (flush : Z) (f : nat) (X : deflate_state) : deflate_state * block_state :=
  match snd (deflate_rle_loop f X flush) with
  | Some bs => (fst (deflate_rle_loop f X flush), bs)
  | None => huff_tailres (fst (deflate_rle_loop f X flush)) flush
  end.

Lemma deflate_rle_res : forall s flush, deflate_rle s flush = rle_res flush (lz_fuel s) s.
Proof.
  intros s flush. unfold deflate_rle, rle_res, huff_tailres.
  destruct (deflate_rle_loop (lz_fuel s) s flush) as [s' [bs|]]; reflexivity.
Qed.

Lemma rl_loop_step : forall f s flush,
  deflate_rle_loop (S f) s flush
  = match snd (deflate_rle_body s flush) with
    | LCont => deflate_rle_loop f (fst (deflate_rle_body s flush)) flush
    | LBreak => (fst (deflate_rle_body s flush), None)
    | LRet bs => (fst (deflate_rle_body s flush), Some bs)
    end.
Proof.
  intros f s flush. cbn [deflate_rle_loop].
  destruct (deflate_rle_body s flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Lemma rle_res_S : forall flush f X,
  rle_res flush (S f) X = match snd (deflate_rle_body X flush) with
                          | LCont => rle_res flush f (fst (deflate_rle_body X flush))
                          | LBreak => huff_tailres (fst (deflate_rle_body X flush)) flush
                          | LRet bs => (fst (deflate_rle_body X flush), bs)
                          end.
Proof. intros flush f X. unfold rle_res. rewrite rl_loop_step. destruct (snd (deflate_rle_body X flush)); reflexivity. Qed.

Definition rtail_safe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_rle_loop f X flush) with Some _ => True | None => hr_tail_ok 32768 (fst (deflate_rle_loop f X flush)) flush end.

Lemma rtail_safe_S : forall flush f X,
  rtail_safe flush (S f) X = match snd (deflate_rle_body X flush) with
                             | LCont => rtail_safe flush f (fst (deflate_rle_body X flush))
                             | LBreak => hr_tail_ok 32768 (fst (deflate_rle_body X flush)) flush
                             | LRet bs => True
                             end.
Proof. intros flush f X. unfold rtail_safe. rewrite rl_loop_step. destruct (snd (deflate_rle_body X flush)); reflexivity. Qed.

Lemma rle_loop_ok_S : forall ws hs f s flush,
  rle_loop_ok ws hs (S f) s flush
  = (rle_trip_ok ws hs s flush /\ match snd (deflate_rle_body s flush) with LCont => rle_loop_ok ws hs f (fst (deflate_rle_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Lemma rle_safe_open : forall d flush, rle_safe d flush -> ds_w_size d = 32768 -> ds_hash_size d = 32768 ->
  RefDeflFast1.DWF d /\ rle_loop_ok 32768 32768 (lz_fuel d) d flush /\ rtail_safe flush (lz_fuel d) d.
Proof. intros d flush (W & LK & T) E1 E2. rewrite E1, E2 in LK. rewrite E1 in T. split; [exact W|]. split; [exact LK| exact T]. Qed.

(** the body, split at the fill test as the machine runs it *)
Lemma rle_body_eq : forall s flush,
  deflate_rle_body s flush =
  match snd (rl_fill s flush) with
  | Some o => (fst (rl_fill s flush), o)
  | None => st_bflush (fst (rl_tally (rl_scan (fst (rl_fill s flush))))) (snd (rl_tally (rl_scan (fst (rl_fill s flush)))))
  end.
Proof.
  ltac2:(KReplay.run1z (kr_t_Rl_model ()) [] "##<Tp%1p'2g0000S10g001Qg001og002MS11Q!s;$2mS12O2S13g004Gf1f0O2S14Q!s7$5_S15Q13f0g0069S16Q12!sA%6[S17Q10Q!s:$O1g0078S18f2f1O2S19O3g008PS1:!sL$2g0090S1;!sZ-Q18f3f2O2O3f0O4g009MS1<Q!sK$g00:hS1=g00;HS1>g00<aS1?Q!si29O3S1@O1O1S1AO3Q!td&=Q1AO3O2i201xi211on10112000021012100O3i221ppB0122Q18!ut'BQ!v=$!t2'O2!s61Q!v2$!s:33f!s3&!s1&!um&f2f0O4!sS'=!v[%>9S1Cg00?RS1Df1O1!v^$@i!tO'Ei232s3i241bn20!u-'120123124S1Fi251e!uI%5!uI-i262s1!sZ36125!tk+Q!w~0f0O3!t{+!vz1f1!w^%Q!wY'!u6$>Q!wJ3f0O3!wF%G!wF0GO3O2!w<7f0!vX0!tf%!vr%!v_6!tR$S1H!vb/Q1CQ1Df2O1O1Q1E!vB7!v:5!ux:!t8'!uC&!wv$S1I!v5<!sV23f1O4!vGIQ1I!vH'J!vH0J!vH?2g00BDS1K!u0$HO!vJ+H!uGI3g00B^S1LQ12f0O2O4S1M!uTK4Q!s^%1O2!u\MM!u\'N!u\0N!u\;e!}8$1f0O1!sw%!{y%!x_+!}7,=!}21=!yA&!xo8!tv/!{L%7!s3,!#3z$!sk'!vy%!uM/!u{%=!}G$4S1O!u?0O!sf$2!u+$4!s+$3!}p%i271d!tZ&2!tZ'7!sK$212!x#+F!x#I1g00C@S1P!s5$O4S1Q!w}K2Q!s\+!w{KQ!w{'R!ub0R!w{<i281l!s@%101021112801i292o0!v4$9!s+$6!v:%!v5+!sh$!v5$1!v514!v5<B!un0@!uGIB!uG'S!uG0S!uG<g00Cb!t{%g00EB!s1%O6i2:5flush!uE$:i2;1s!s1$;o").
Qed.

Lemma SF_rl_scan : forall s, SF (rl_scan s) = SF s.
Proof.
  intros s. unfold rl_scan. cbv zeta.
  destruct (_ && _); [|reflexivity].
  destruct (rle_cmpk _ _ _ _) as [scan ok]. destruct ok; [|reflexivity].
  destruct (_ <? _); reflexivity.
Qed.

Lemma SF_rl_tally : forall s, SF (fst (rl_tally s)) = SF s.
Proof.
  intros s. unfold rl_tally. destruct (MIN_MATCH <=? ds_match_length s); [|apply SF_st_lit].
  unfold tr_tally_dist. cbv zeta. reflexivity.
Qed.

Lemma rl_tally_snd : forall s, snd (rl_tally s) = (ds_sym_next s + 3 =? ds_sym_end s).
Proof.
  ltac2:(KReplay.run1z (kr_t_Rl_model ()) [] "##Idp%1p%2p'2g0000S10g00F]g00G:S11g00HUS12f0O1O2g00:hS13Q13g005_S14!s1%6[S15Q10Q!sB'2MS16!s7%O2S17f0Q!s6'Q17g00J6S18f2g00KNS19g00KlS1:O1g00LQS1;Q12f2O1Q11O2O3g008PS1<!si%g00LnS1=g00NPS1>g00OnS1?f1Q1;g00QMS1@f1O1Q12f1O1O2O2S1Ag00RkS1Bg00SHS1CQ1A!sI$!s-$O2!uV$TeS1DO2f0O4S1Ei201xi211si226bflushn2001120000120121122g00UCS1Ff2O1n010!s#$20100!u1$V[S1GQ!tG$W8S1H!uO%9g00XUQ1:O1O1S1IO2S1Jg00Y:S1Kf2O1O2S1LO3f0g00BDS1Mg001QS1NQ1K!uM%Q14Q!s5+!s<'3Q1Ng00ZVg00[6S1O!vs$[bQ!s0&\BQ1Nf!x=%\`Q1N!s<$]>g00]bS1P!s8'^Mg00^lS1QQ1Qg00_LS1Rg00_l!t/%`WS1S!tM$!s+,g00a:!s4$:O2S1Tg00a]S1U!s9$9!ub%2S1VO3Q!s'+g00b@!sk'TQ!sS&IO2O3O4g00bgO7g00cGQ!tj&Q1R!u3$cif0f2Q1M!y%%d[S1W!v2&3g00e;f0f2O2Q1WO3dg00eg!t$$Df1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126!so$!wB%B!s%%f0!uW,!s09!sI$!uM$pB1126f0Q1Hf3O1O1i277__arith!t<$7!t'2Q!yJ+!t0@JO3!s_63!s_E!sN,!tn$!ym,4!ym%4O1!wn$fFS1X!v|%fdS1Yg00gCS1ZQ!s%&Hf5!t;CS1[Q1Kf5!s<%Y!s]/!{h$\!sD+S1]Q1]g00gbS1^!t_$3i281y!v]$8Q13!s:%!s5%f0Q1Kf6!vl%91f!wn$9!t0$[O1S1_!s1$\O1S1`Q1X!sa/Q1_!s%$`Q!t5&!sA,!s+$0S1a!sV1af0Q!ul/6!ulCO1!t^-Y!zq$aQ1YO2O6!tC5!u'%Q1\f1O6O6!sI,3!tr$!v=$!s,+M!wp&!vQ$O6O6i2:2H0!t=$:i2;1H!s1$;f0O1!yr$!s0-!|9%Q1GQ1Hg00h?g00iag00kCS1bg00laS1cQ1bQ!s+'f1g00nBS1d!~K%oUS1e!#4'$Bg0115S1f!s5%H!#4P$g012US1gg013fS1h!v1+1S1iO1O4O2S1j!z@%Q1j!vf/O2S1kQ!t8$Q1eQ1k!t4$Q1f!s1&H!s-$O2Q!t+$58Q1iQ19g015XS1lQ!s%&!t:$!s$$2S1m!t@'n!t@'n!t@3o!t@-o!t@,o!t@&o!t@&!s%$;!#9V%Q1!t+$pO1S1q!t1'r!t1'r!t13s!t1%g016=Q1sO1S1t!}e%g017^S1u!sD%91Q1qO3g01:P!|Q1vQ1h!sX$u!ty$tQ1vO3!z+/!tQ%w!t7+;jQ1wO1S1xg01=K!se$;!vO%!sZ,1S1y!t#1xQ1y!t#7z!z?$Q1z!v+%G!#3H%1!}|&!#:>'S1{O3e!y}'!#>`'!#=]%Q1=Q1>Q1?g01>cS1|Q1|Q1sg01@@S1}!u3+A[S1~Q1sQ1}O2S20Q!uv2!s8$!tu43S21g01C4S22!xB'~Q21Q22O2S23Q!uc2!s8$!sl74!vI$@Q24O1Q12!s-$!x7$25!sd$CQ25!s@&!};%2Q1D!v5&H!s\&K!s\'4O3Q!v3LDOS26Q26Q1bg01EiS27Q1bQ!s+'f!|u'Q1iO3S28!z0&28!z0229!s=$9O1Q1mO3S2:!sP':!sP3;!s=$;O!z9%S2<!sP'<!sP3=Q1}!wP$Bg01GFS2>Q!s:'!vd04S2?Q22!w5$BQ2>Q!s5'!sL3@!w-'@!vl&@!t9'A!w-'!#C6%2A!w-6@!w-&@!w-0S2BeQ2B!w55!#Ed+Q18f!uR+Q1pO3Q1E!#Cl6!x%'g001o!s_$!#Ef'1H\!wO%{O4!s@$!t<0f0O3Q1LO3i2<1ppB012<!#@E$Q1{O2Q1Ff1O1g01J3!|F$6i2=1bn0112=0102010!#7X$=!t#2g00;Hf0!#C{$!}<'0!}<-0!v'$3e!tB$1o").
Qed.

Lemma rl_fill_frameg : forall inp X flush, SCFGg inp X -> (ds_lookahead X <= MAX_MATCH -> fw_wf 32768 32768 X) ->
  SCFGg inp (fst (rl_fill X flush)) /\ OUT (fst (rl_fill X flush)) = OUT X.
Proof.
  intros inp X flush C FW. unfold rl_fill.
  destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [|split; [exact C| reflexivity]].
  destruct (SCFGg_fill inp X C (proj1 (wf_ai _ _ _ (FW E)))) as [C' O']. cbv zeta.
  destruct (_ && _); [|destruct (_ =? 0)]; split; assumption.
Qed.

Lemma rbody_frameg : forall inp X flush, SCFGg inp X -> rle_trip_ok 32768 32768 X flush ->
  SCFGg inp (fst (deflate_rle_body X flush)) /\ (OUT X <= OUT (fst (deflate_rle_body X flush)))%nat.
Proof.
  intros inp X flush C (_ & FW & _ & HOK). destruct (rl_fill_frameg inp X flush C FW) as [C1 O1]. rewrite rle_body_eq.
  destruct (snd (rl_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (rl_fill X flush)) in *. clearbody X1.
  cbv zeta in HOK. destruct HOK as (_ & _ & _ & _ & _ & FOK).
  pose proof (SF_rl_scan X1) as E2. pose proof (SF_rl_tally (rl_scan X1)) as E7.
  set (X7 := fst (rl_tally (rl_scan X1))) in *. clearbody X7.
  assert (E71 : SF X7 = SF X1) by (rewrite E7; exact E2).
  pose proof (SCFGg_SF _ _ _ E71 C1) as C7. pose proof (OUT_SF _ _ E71) as O7.
  rewrite st_bflush_fst. destruct (snd (rl_tally (rl_scan X1))).
  - split; [apply SCFGg_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7; apply le_n].
Qed.

Lemma OUT_rres : forall inp flush f X, SCFGg inp X -> rle_loop_ok 32768 32768 f X flush ->
  (OUT X <= OUT (fst (rle_res flush f X)))%nat.
Proof.
  intros inp flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rle_res_S.
  destruct (rbody_frameg inp X flush C TOK) as [C' O'].
  destruct (snd (deflate_rle_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_htailres].
  - exact O'.
Qed.
