(* SPDX-License-Identifier: MIT *)
(** * GzDA.Rl_model: deflate_rle's model, unrolled the way the machine runs it (row 6)

    As [Hf_model] does for deflate_huff: the loop's result [rle_res] (its tail is [Hf_model.huff_tailres],
    insert = 0 then [deflate_tail], which deflate_rle shares), the body split at the fill test ([rle_body_eq],
    over [DA_Model.rl_fill], [rl_scan] and [rl_tally], from the source's [DeflateSafe.rl_body_eq]), and the
    frame facts ([SCFGg], output growth) along the loop. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_slow_model Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Import DA_Model Hf_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Rl_model () := KReplay.lz_vm "##l;I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!u8l:!u8&Blk8loop_out00C!t,k;!v?'afe7rl_bodyI!up72eq!vP/!ul26option!vT4!sH,3snd!u+j4GzDA8DA_Model7rl_fillK!wXA1!th=fst!vnl<RefDeflFast69st_bflush!yE=bool!x>l!v818rl_tally!w>|scan!zIx!u1s!t+16rl_ru!u0y:!xb+0K!|V;1K!|VC!sHE2C!#3hu@!#5x&rle!~i$!vAy!#3n%_eqC56Stdlib6ZArith6BinInt1Z3lebC!#8Tw9MIN_MATCH!t-y?ds_match_length!t4l5Trees=tr!|$%_distK!#:a>2!sD=8positive03!wI=su!wIz@set!vBy!t50<set_strstart!t1y=set_lookahead!u=zds!t1-!wt<ad!tNz;ds!vd+!z-@1!#<4x6st_lit!up=eqb!up~ym_next!|ZG1!tUy:!tU&end!#@s<list01I4!vC&9micromega:ZM!s1';!vX%!tg$!#CS=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#>f=!uq%1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!zC?bool!tB8!sx-=!sx0C!y]<4find!#NC;transC5!}J+!}B&6IntDef!~s&!sE>ad!t&97f_equal!#;?}dyn_dtree_fc!t5~dyn_l!t5~!#<N&!#5v%!#B'yset_pending_buf!t4l6ZIface7arr_se!u4z>ds!u3x!t34lit_bufsize!v@s5wrap8!s|s6wrap16!#=j;6shiftr!#<cF2!z8zds!|Qy!z8/g!z8{=!#G~$_code_a!t2y8LITERALS!wG~!#6%~!t4$6d!vB$!t'y;set_!u5&K!t0x7!t+$id!#EQz7!u4~!u4-!}zz8set_Freq!xM{ym_buf!#97|4!u3q!#Ml,35tlit!#Npy<!#WG$lit_eq".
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
  ltac2:(KReplay.run1z (kr_t_Rl_model ()) [] "##<Tp%1p'2g0000S10g001Vg0024g002RS11Q!s;$32S12O2S13g004Qf1f0O2S14Q!s7$5nS15Q13f0g006HS16Q12!sA%6jS17Q10Q!s:$O1g007GS18f2f1O2S19O3g008dS1:!sL$2g009DS1;!sZ-Q18f3f2O2O3f0O4g009aS1<Q!sK$g00;AS1=g00;aS1>g00=?S1?Q!si29O3S1@O1O1S1AO3Q!td&=Q1AO3O2i201xi211on10112000021012100O3i221ppB0122Q18!ut'BQ!v=$!t2'O2!s61Q!v2$!s:33f!s3&!s1&!um&f2f0O4!sS'=!v[%>\S1Cg00@:S1Df1O1!v^$AV!tO'Ei232s3i241bn20!u-'120123124S1Fi251e!uI%5!uI-i262s1!sZ36125!tk+Q!w~0f0O3!t{+!vz1f1!w^%Q!wY'!u6$>Q!wJ3f0O3!wF%G!wF0GO3O2!w<7f0!vX0!tf%!vr%!v_6!tR$S1H!vb/Q1CQ1Df2O1O1Q1E!vB7!v:5!ux:!t8'!uC&!wv$S1I!v5<!sV23f1O4!vGIQ1I!vH'J!vH0J!vH?2g00C6S1K!u0$HO!vJ+H!uGI3g00CPS1LQ12f0O2O4S1M!uTK4Q!s^%1O2!u\MM!u\'N!u\0N!u\;e!}8$1f0O1!sw%!{y%!x_+!}7,=!}21=!yA&!xo8!tv/!{L%7!s3,!#3z$!sk'!vy%!uM/!u{%=!}G$4S1O!u?0O!sf$2!u+$4!s+$3!}p%i271d!tZ&2!tZ'7!sK$212!x#+F!x#I1g00D2S1P!s5$O4S1Q!w}K2Q!s\+!w{KQ!w{'R!ub0R!w{<i281l!s@%101021112801i292o0!v4$9!s+$6!v:%!v5+!sh$!v5$1!v514!v5<B!un0@!uGIB!uG'S!uG0S!uG<g00DT!t{%g00F9!s1%O6i2:5flush!uE$:i2;1s!s1$;o").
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
  ltac2:(KReplay.run1z (kr_t_Rl_model ()) [] "##Idp%1p%2p'2g0000S10g00GYg00H6S11g00IVS12f0O1O2g00;AS13Q13g005nS14!s1%6jS15Q10Q!sB'2RS16!s7%O2S17f0Q!s6'Q17g00K<S18f2g00LYS19g00M7S1:O1g00M\S1;Q12f2O1Q11O2O3g008dS1<!si%g00N9S1=g00O`S1>g00QCS1?f1Q1;g00RgS1@f1O1Q12f1O1O2O2S1Ag00TJS1Bg00TgS1CQ1A!sI$!s-$O2!uV$VIS1DO2f0O4S1Ei201xi211si226bflushn200112000012012112!s_$gS1Ff2O1n010!s#$20100!u1$XDS1GQ!tG$XaS1H!uO%9g00ZCQ1:O1O1S1IO2S1Jg00ZhS1Kf2O1O2S1LO3f0g00C6S1Mg001VS1NQ1K!uM%Q14Q!s5+!s<'3Q1Ng00\Ig00\iS1O!vs$]UQ!s0&^5Q1Nf!x=%^SQ1N!s<$_!s'$US1P!s8'`@g00`_S1QQ1Qg00a?S1Rg00a_!t/%bJS1S!tM$!s+,g00bm!s4$:O2S1Tg00cPS1U!s9$9!ub%2S1VO3Q!s'+g00d3!sk'TQ!sS&IO2O3O4g00dZO7g00e:Q!tj&Q1R!u3$e\f0f2Q1M!y%%fNS1W!v2&!s6$nf0f2O2Q1WO3dg00gZ!t$$Df1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126!so$!wB%B!s%%f0!uW,!s09!sI$!uM$pB1126f0Q1Hf3O1O1i277__arith!t<$7!t'2Q!yJ+!t0@JO3!s_63!s_E!sN,!tn$!ym,4!ym%4O1!wn$h9S1X!v|%hWS1Yg00i6S1ZQ!s%&Hf5!t;CS1[Q1Kf5!s<%Y!s]/!{h$\!sD+S1]Q1]g00iUS1^!t_$3i281y!v]$8Q13!s:%!s5%f0Q1Kf6!vl%91f!wn$9!t0$[O1S1_!s1$\O1S1`Q1X!sa/Q1_!s%$`Q!t5&!sA,!s+$0S1a!sV1af0Q!ul/6!ulCO1!t^-Y!zq$aQ1YO2O6!tC5!u'%Q1\f1O6O6!sI,3!tr$!v=$!s,+M!wp&!vQ$O6O6i2:2H0!t=$:i2;1H!s1$;f0O1!yr$!s0-!|9%Q1GQ1Hg00j2g00kYg00m@S1bg00ncS1cQ1bQ!s+'f1g010IS1d!~K$11aS1e!#4'$Bg013FS1f!s5%H!#4P$g014kS1gg016AS1h!v1+1S1iO1O4O2S1j!z@%Q1j!vf/O2S1kQ!t8$Q1eQ1k!t4$Q1f!s1&H!s-$O2Q!t+$7XQ1iQ19g0188S1lQ!s%&!t:$!s$$2S1m!t@'n!t@'n!t@3o!t@-o!t@,o!t@&o!t@&!s%$;!#9V%Q1!t+$pO1S1q!t1'r!t1'r!t13sQ!v]'8]Q1sO1S1t!}e%g01:CS1u!sD%;[Q1qO3g01=?!|Q1vQ1h!sX$u!ty$tQ1vO3!z+/!tQ%w!t7+>^Q1wO1S1xg01@D!se$;!vO%!sZ,1S1y!t#1xQ1y!t#7z!z?$Q1z!v+%G!#3H%1!}|&!#:>'S1{O3e!y}'!#>`'!#=]%Q1=Q1>Q1?g01AaS1|Q1|Q1sg01CCS1}!u3+DcS1~Q1sQ1}O2S20Q!uv2!s8$!tu43S21g01FAS22!xB'~Q21Q22O2S23Q!uc2!s8$!sl74!vI$@Q24O1Q12!s-$!x7$25!sd$CQ25!s@&!};%2Q1D!v5&H!s\&K!s\'4O3Q!v3LGaS26Q26Q1bg01I@S27Q1bQ!s+'f!|u'Q1iO3S28!z0&28!z0229!s=$9O1Q1mO3S2:!sP':!sP3;!s=$;O1!z9$S2<!sP'<!sP3=Q1}!wP$Bg01JbS2>Q!s:'!vd04S2?Q22!w5$BQ2>Q!s5'!sL3@!w-'@!vl&@!t9'A!w-'!#C6%2A!w-6@!w-&@!w-0S2BeQ2B!w55!#Ed+Q18f!uR+Q1pO3Q1E!#Cl6!x%'g0024!s_$!#Ef'1L=!wO%{O!s@%!t<0f0O3Q1LO3i2<1ppB012<!#@E$Q1{O2Q1Ff1O1g01MY!|F$6i2=1bn0112=0102010!#7X$=!t#2g00;af0!#C{$!}<'0!}<-0!v'$3e!tB$1o").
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
