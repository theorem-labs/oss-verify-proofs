(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_sto_ole.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_dkit Zg_sto_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
     RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_sto_ole () := KReplay.lz_vm "##idI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqb!sa,4Init9Datatypes4bool!sc?ltbC!uY};cs_avail_in!t5~7ds_strmK!v`?1!vC25Peano2le00C!v];6length!u1~:cs_out_rev!tT<3fst!xP=prod00K!sFA1!u9~8set!wE$!t2~=cset_tota!ya~tate<!t7$next_in!~[~5cstrm00!{|~7ds_wrap!{|@2!sD=8positive03!{g~:!w7$adler!v&~7cs_emit!za~!za%!#5D'!#6p;su!#6pq6ZIface9arr_slice!~J~8cs_input!#5i~cs!}7'!t4q9!t4&Lz;!z-$32_upd!vL~8cs!{@%!|sG2!uc{9crc!ua&!zS<add!zSx6wrap64!w&~;cs!#8f+!#=x1Logic8eq_ind_rC4!ut&9micromega;ZifyClasses;rew_iff_rev!vG<2le!sB<6of_nat!t5B5mkrel!#=e;3nat!#C644Znat5Nat2Z6inj_leK!ua72eq01!sb>9is_nonneg!#>m<list01I!u;5:ZM!uF,!t$$!x7$!#F6-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!tB=bool!#H94!z\+0!t:A=!t:0C!y1<4fin!#4_pP:Zg_sto_ole6fst_pr!#3T13Nat3add!~>B6mkapp2!}<+5!|9$8PeanoNa!sl,!}\=7inj_add!|F@3!sD@1!|FF8!zAE1!xV<6option!zc8!sk2!#DkpP<!wn&model<olen_!#Cbw!#<-+8read_bufK!t/z6rb_dst02!#Oh;4neg!#TV~?set_block_start!#V-=e!tV~e9ds_w_siz!#FB~:set_inser!#FD~<!#Rt%!vn%!uD~set_window!#BD~set_matches!#DWw7arr!#H\~!ys'!vG~!vG%!#\y$!xd~!xd$>!uB+!|<~!|<%ds!xg~ce8arr_bl!#TI~!xh$!~Ow:!t3&Blk3MIN!v>x6wrap3!#P'q>RefDeflStored67st_wupd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation OL s := (length (cs_out_rev (ds_strm s))).

Lemma fst_pr : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma snd_pr : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma ole_fp_tail : forall s len, (OL s <= OL (fp_tail s len))%nat.
Proof.
  intros s len. unfold fp_tail. cbv zeta.
  destruct (ds_pending s - len =? 0); dsred; rewrite olen_cs_emit; dsred; lia.
Qed.

Lemma ole_fp : forall s, (OL s <= OL (flush_pending s))%nat.
Proof.
  intros s. rewrite flush_pending_eq. cbv zeta. destruct (bits_keep s) as (E & _).
  destruct (fp_len (tr_flush_bits s) =? 0).
  - rewrite E. lia.
  - eapply Nat.le_trans; [| apply ole_fp_tail]. rewrite E. lia.
Qed.

Lemma ole_emit1 : forall s flush, (OL s <= OL (st_emit1 s flush))%nat.
Proof.
  intros s flush. unfold st_emit1.
  eapply Nat.le_trans; [| apply ole_fp].
  destruct (sb_patch_keep (tr_stored_block s None 0 (sb_lastv s flush)) (sb_len s)) as (E2 & _). rewrite E2.
  destruct (sb_keep s None 0 (sb_lastv s flush)) as (E1 & _). rewrite E1. lia.
Qed.

Lemma ole_lcopy : forall s len, (OL s <= OL (st_lcopy s len))%nat.
Proof. intros s len. unfold st_lcopy. dsred. rewrite olen_cs_emit. dsred. lia. Qed.

Lemma ole_copy : forall s left len, (OL s <= OL (fst (st_copy s left len)))%nat.
Proof. intros s left len. unfold st_copy. destruct (negb (left =? 0)); [rewrite ?fst_pr; apply ole_lcopy| rewrite ?fst_pr; lia]. Qed.

Lemma ole_read_buf_out : forall s n, (OL s <= OL (fst (read_buf s RB_next_out n)))%nat.
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_sto_ole ()) [] "##Y@p%1p%2p'2g0000S10g001[S11g0029S12g002VS13Q!s9$36S14f0g003SS15g005:S16f1O1O1S17O2f0Q17n010!s#$2!s|%8g006]S19O2S1:Q13Q13g007;S1;g007US1<!t/%85S1=Q16f3O1O1O2S1>Q!sB$Q!s=$g009[S1?Q10!s:$3g00:8!s4%O2S1@!tj$:XS1A!s;%f3Q19O4Q!s6'g00;8S1Bf3g00<\S1Cg00>ES1D!ss%?mS1EQ!um$APS1Ff3O1g00C3S1Gg00CQS1HO1O2g00D6S1Ig00E\S1Jg00G?S1K!u1&g00HhS1LQ15!uC+S1M!up$1Q14f2Q1MO2!s,$!vK3NO2O2S1Og00IES1P!u+%JdS1QQ1O!t&$LHS1R!s3$Q1NO4S1SO2S1Tg00MnS1Ug00ORS1VQ1TO1S1WQ1S!sz%X!tO$EQ12Q!uQ%Q!uL$Q6S1YQ!uO$1S1ZO2S1[Q1IQ!sx$Q[S1\Q!sk+Q1T!u#-101!s41S1]g00S=S1^Q1RQ1]!tq%!tL$_g00SZS1`Q1^g00U6S1aQ1_!sH'1!t,%NO4!v001O!xy&O2!xK$V]S1bQ10f2!x@$;Q!y81f0!yO'cO2i201dpB0120g00W;S1d!sX$!sU-2!sU'eQ1e!xF$WfS1fg00XBS1gQ1eO1S1hQ1h!sC$XbS1ig00YGS1j!sl$;Q1gQ!sW$YfS1kQ1eQ1hg00ZHS1l!sH$hO2S1m!s?%Q1mO<g00ZbS1n!t'$Q1fQ19!sL$!xX%[GS1og00[gS1p!x]$\SS1qQ!s3&]3S1rQ11f!zD%]QS1sQ11!sB%oS1tg00^SS1u!s;'_>S1vg00_]S1wQ1wg00`=S1xg00`]S1y!tD%aHS1z!t}$HO2S1{g00akS1|Q1{O4g00bRS1}O7g00c2Q!t'&Q1xO2S1~g00cTf!wX$l!|U%dFS20!tn$df!s8%e@f0f2O2Q20O3dg00e!v;%9f1O3O4S21i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xM$4!sr$ff0f0O2pB1124f0!w_$!xY-4!xY&22O1S23O1i257__arith!sz$5i264cstr!s4$6O4Q!#3p+!#3V&2Q19O4O3g00fKS24!s=16!|i&2!|i$!|a%2!#5F$Q1;Q22!t_/!t+5Q1Bf4Q1CQ1D!}`%f0!}>$JQ!#3`$4O1Q!#3['!uE$S25!#3[+3Q25O2!s,$!#3[126!}9$27Q1P!sS$QQ27O1Q1R!s-%26O4S28O2S29Q1UQ1VQ29O1S2:Q28!}N%!#3?,!tU$ZO2Q1IQ29Q1\Q!sN+S2;Q29!#3$?2<Q!~{%2<!tH%!s]$=Q!~v$Q1aQ2=!s>'!~q%26O4!~c/Q!~^$Q1Bf3!vJ'X!sy&1X!#3v+2>!sy->!#3l/S2!w@%!wX%cO2!#3&$!t#$jg00gkS2@!wq-O!x5%!s6%!v_'!#7~&!tF$!s2+NO4S2AO2S2BO2S2CQ1j!t6%f0O2i271n!t:$7Q!#49%>Q2@!s+$!sU$DO2!~n$gQ1>O1S2EQ1^Q2EQ1gQ2BO1S2FO2S2GO2Q1iQ!#4/0Q1k!sn$E!};$1Q2EO2S2HQ2DQ2Gg00hBS2I!sZ$j!s`'1!~Y%hhS2J!sk$!s%%^g00iHS2K!sv&2HQ2BQ2F!t#'FO2OBO<Q1n!tt$!#4o%2EO2!s9$!vD44!vD-!s2%!z,%LO2S2M!#5X+gQ2MO1S2NO2!tm'oQ1pO1Q!#5T+ik!s>$r!}&$O2f1g00jIQ11O1O4Q!#5`+jg!#4S+vQ1w!s%$xQ1t!s=9!#5[%kK!t+$9O2Q1|Q!#5f%!#;`%2S2OO4Q!#5[%knQ1wO1!sw@Q1{Q1|g00l!v'%{Q2OO3!sj&O8Q1~Q21!#5D$!#58$!#5/$!#5#$i284__x!zX%8S2P!v1'f!#62$2Q1ff1Q1^f!v#$O2pB1000!#5R$!s+$8S2Q!#5[/!wY-6!wY-!s2&!#3K&5!#3e%!s=$S2RO2f5Q2R!#3W0O4O2O1!#6_26!}Z&1f1O3!#6P&95cstr0!s5$9!#6W+!{a%CO2e!si-JQ1OQ2A!}]%g00m3S2S!s:+6!#>+4Q2?!~v'e!#6M52?!}G$O3Q!#7O&!s9+6Q1[!#7?+!u</5!#8u&T!#7SD5!#7S=5O!#7S,!s{$S2U!w-,4Q2UO2!s,$!#7S2V!#4R$W!#7S,W!wu%!s-$2VO4S2XO2S2YQ1\Q1VQ2YO1Q2X!#6,$Y!#6o2Z!#6o&Z!sd%!t+$[!#5t,[!s>'!#6o%V!#6o:!#:;&2;!sy';!#7j,\!sy-\!#7j/S2]!#6o&T!#6o,S2^!#6r$Q!#6m-27O1O2Q2MO2S2_!#6?&T!#=q$!#6:,22Q2@!s+$!sP$`!#6:$23Q1^Q23Q2NO2S2a!#6&:22!sQ$!#5%$3O2S2bQ2`Q2aQ!#5}6Q!#5x0Q2K!sg&2bQ2MQ2N!sp'N!#5s+22!#5s+3!#5s:5!}@-!s2%!wD$2S2c!#5p/c!v2%PQ!~3=7!sq-7!~316!zE&!s=$S2dO2f6Q2d!~3G7!~35!~&522Q2_!~&327Q2L!xp%Q2S!s5+6S2e!#AC52]!~$@]!#>E%!~$-!s9&6!z]69!z]'9!z]-f!z]-f!z]2gQ2^Q!tf9g!tf@g!tf5!s9&6i2:1bn0112:01!}B%!vR$:!s:K!#4H21!#4H&h!#4H93Q1@Q1:!#F++1!#R\0Q1Bf1!#4a-!#CW%!yB$!#F,+!#4s,1!#4s%7Q1!#Cf%i!#4D,i!#4D%!s-$8O4S2jO2S2k!#Dq&kO1S2lQ2jO!#Dq2!s~$!#Dq&kQ1\Q!sN,2k!#Dn@m!xK'm!tE%!te$n!xK-n!s>'!#Pa%8!#Pa<!x`%!vn9g00n[f1g010<f0O3!s\-!#46$i2;1s!s1$;o").
Qed.

Lemma ole_read_buf_win : forall s off n, OL (fst (read_buf s (RB_window off) n)) = OL s.
Proof.
  intros s off n. unfold read_buf. cbv beta iota zeta.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [rewrite ?fst_pr; reflexivity|].
  dsred. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; rewrite ?fst_pr; dsred; reflexivity.
Qed.

Lemma ole_rdo : forall s n, (OL s <= OL (st_rdo s n))%nat.
Proof.
  intros s n. unfold st_rdo. destruct (negb (n =? 0)); [| lia].
  destruct (read_buf s RB_next_out n) as [s1 k] eqn:E.
  pose proof (ole_read_buf_out s n) as H. rewrite E, ?fst_pr in H. dsred. exact H.
Qed.

Lemma ole_trip : forall s flush, (OL s <= OL (st_trip s flush))%nat.
Proof.
  intros s flush. unfold st_trip. cbv zeta.
  eapply Nat.le_trans; [apply (ole_emit1 s flush)|].
  eapply Nat.le_trans; [apply (ole_copy _ (sb_left s) (sb_len s))|]. apply ole_rdo.
Qed.

Lemma ole_loop : forall f s flush mb, (OL s <= OL (fst (deflate_stored_loop f s flush mb)))%nat.
Proof.
  induction f as [|f IH]; intros s flush mb; [cbn [deflate_stored_loop]; rewrite ?fst_pr; lia|].
  rewrite sloop_S'. destruct (sb_broke s flush mb); [rewrite ?fst_pr; lia|].
  destruct (sb_lastv s flush =? 0); [| rewrite ?fst_pr; apply ole_trip].
  eapply Nat.le_trans; [apply (ole_trip s flush)| apply IH].
Qed.

Lemma ole_wupd : forall s used, OL (st_wupd s used) = OL s.
Proof.
  ltac2:(KReplay.run1z (kr_t_Zg_sto_ole ()) [] "##PKp%1p%2p'2g0000S10g001[S11g011]g0029f0g006]S12O2O1g002VS13Q13g00dfS14g00YGS15g007US16Q11g0085S17g005:S18Q13Q10f0g012;S19!s6%g013fS1:g014CS1;f3O1f2O2g015hS1<g017NS1=g0196S1>g01:\S1?f3g00C3S1@g00Q6g00CQS1AO1O1S1BO2S1Cg01<CS1D!tZ$1=`S1EQ1CO1Q12g00IES1F!tu%JdS1GQ18!sD$S1H!uX$HhS1Ig00LHS1JQ1HO1Q1;!sH&KO2Q1KO4O4O2S1L!s?$LO1O2S1Mg01?ES1NQ1M!s8%OQ1<Q1=Q1>!uh%Q1:Q1Ig01@lS1Pf3O1Q1Nf3O1O2f2O2S1Q!v8'036S1RQ1N!s_'Rg01BVS1S!ss$=f3Q1I!sc&Q!vY%O!sh$Tg01D<S1UQ11Q1EQ1TO1S1VQ12Q1V!t|$T!tD$!s-$O6O2S1WO1S1XQ1BO2Q1?Q1Wg00S=S1YQ1XQ1@Q!vy$2O2Q1Wn010!s#$20101S1ZO1S1[g01EZS1\Q1ZO1O2!uk$ZQ1[O2Q1Z!sY1f3!s600S1]Q!wm$!tz$]!ti&!s-$F!s<$!wc%]O1S1^O1!uk$JQ1^!y@%f2!wO'_Q1Y!sa$_!s@%O2S1`!s:$\Q1`O1S1ag01G?S1bf2g01H\S1c!st$;!sF$Q1aO2!u]%O2S1d!u_3e!t'$e!wp$!u92O1!uk%6!t~$7Q18!wT$!xo$fO3f!xd%;f2O1f!sO$3!s%$4Q15!s[/Q!{}'f0!yL-?f4!w_$S1g!vF-g!{0$!vA1gO1S1h!vA,h!zt&!s>$iO2Q1i!vK'j!s?$j!tq%k!uP$k!x#+!zl3Q1Pf4!zg%4!uu%!u:&0Q!z_1Q!zZ+4!zZ&!s]$;!s]%O2S1lQ!zU,lO1S1m!u<$m!t]$l!xj&l!zU'nO1S1o!zU,n!x=$o!zP1n!wo3pO1S1q!xe$p!uJ+pQ1qO2Q1p!sT3rf4!zN3s!w--s!tb&s!zN3sO1S1t!w3,tO1f3!v:$!w%&u!zN'u!s@%O2S1v!zN'vO1S1wQ1bf3Q!zD,vO1Q1w!zD,!tz3x!sv$x!sE$!z154!z1'yO3f0g00ZHS1z!yz$fO2!z,:O!sy$O!sy/fO3eQ!#46%!zd;!y<0f0!x|B5!x|&5!x|%5!tu%{O2S1|!y#-|O1S1}!y#$}!v-$|!wC&|!y#'~O1S20!y#,~Q1YQ20!y#1~!vU221O1S22Q1\Q2!uY&<Q21Q22O2Q21!#4L15!x|223!x|,2!#7U$!s-&!x|-23O1S24!x|+24O1f4O2f4!x|&25!x|&25!s@%O2S26!x|&26O1S27Q1bf4!x|,26O1Q27!#4B,28!sh$8!xn:5!xn&29!#3y$RQ1S!}7%B!#3z>!x$3f0!vy$!x#$6!x#&6!x#%6!t-%:O2!w|+!sA%2!s0+!sK$Q2:!wv$2;!uX$S!sA%!wj,S2<Q2;!w/-000S2=O1S2>!v/$=!wm+=Q2>O2Q2=!wm1!uu66!uu'?!uu+{Q1\!z+&2@!uxA!#6q%!uo'7!uo&7!uJ%7!sj%A!uo/7!uo+!sK,Q2A!uo%B!uo&7!uo3CQ!sl$2C!ut1!uF67!uF'D!uF%!~$$2?O2S2E!u<7<Q2<Q2:!y1+2?O3eQ!sR82<!sJ/i201bn0112001!v}%pB2120!yDC!vK%!}x,!~>%2!s0+!~H$Q1{!v1%F!v1&5!v13GO1S2H!xf$G!xf+GQ2HO2Q2G!#<X729!uR$!xBH2B!w9&B!w98!v}&!vr<;!vrK;!sJ/!vmV2FO1S2I!u~$F!u~+FQ2IO2Q2F!u~=!t:K!#7]-r!#;%,r!#5'$!s-%!#;%-rO1S2J!#5'+J!#;%12K!#5'&K!#;%'2L!#5'&LO1S2M!#;%12LO1Q2M!#5'-N!sh$NO!#5',yO3e!{W&1y!#:Y;!uC&f4!uB+!#@4,!u@/!#;`$!#=?&!s5&!u@1O!u@'O!u@,P!u@'PO1S2Q!u@3PO1Q2Q!u@/!x5%R!u@3!wfNd!wO$dO!#<|1!sh9z!sh2f!sZ&O2!sV00!t@;g01J8f1f0!#9D71!ss&3ei214usedpB0121i221s!s1$2o").
Qed.

Lemma ole_hw : forall s, OL (hw_st s) = OL s.
Proof. intros s. unfold hw_st. destruct (_ <? _); dsred; reflexivity. Qed.

Lemma ole_slide3 : forall s have, OL (fst (st_slide3 s have)) = OL s.
Proof.
  intros s have. unfold st_slide3. destruct (_ && _); [|rewrite ?fst_pr; reflexivity]. cbv zeta.
  destruct (ds_matches _ <? 2); dsred; destruct (_ <? ds_insert _); rewrite ?fst_pr; dsred; reflexivity.
Qed.

Lemma ole_fillw : forall s have, OL (st_fillw s have) = OL s.
Proof.
  intros s have. unfold st_fillw. destruct (negb (have =? 0)); [|reflexivity].
  destruct (read_buf s (RB_window (ds_strstart s)) have) as [s1 k] eqn:E.
  pose proof (ole_read_buf_win s (ds_strstart s) have) as H. rewrite E, ?fst_pr in H. dsred. exact H.
Qed.

Lemma ole_final : forall s flush, (OL s <= OL (fst (st_final s flush)))%nat.
Proof.
  intros s flush. unfold st_final. cbv zeta. destruct (_ || _); rewrite ?fst_pr; [|lia].
  eapply Nat.le_trans; [| apply ole_fp]. dsred.
  match goal with |- (_ <= length (cs_out_rev (ds_strm (tr_stored_block ?a ?b ?c ?d))))%nat => destruct (sb_keep a b c d) as (E & _); rewrite E end.
  lia.
Qed.
