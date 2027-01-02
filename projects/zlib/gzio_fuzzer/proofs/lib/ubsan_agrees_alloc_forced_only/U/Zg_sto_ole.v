(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_sto_ole.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 90 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Zg_sto_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
     RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_sto_ole () := KReplay.lz_vm "##DII99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbK!t#?1I!t#<bool!te/!sF$5Logic2eq!s@4!s`,3nat!u$>6lengthC!vtx:cs_out_rev!t/y7ds_strm!t+y?set_block_start!xG=leb!tQy9ds_w_size!whzset_insert!t/y<set_str!v_%!u:}window!t/y;set_matches!}v@2!sD=8positive!sKI3!u@l6ZIface7arr_upd!ze~!wHq!u-&9arr_slic!{gz8cs_inpu!~;>sub!#5u|next_in!zwz!#5u$!}2~>!xg+!#4S$!#5x<t!vc{ds!}R'!z:s8arr_bli!y2>ad!|`~!#7>q:!t-&Blk3MIN!vLs6wrap3!#54,!#@111!t?l>RefDeflStored67st_wupd".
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
  intros s n. unfold read_buf. cbv beta iota zeta.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0); [rewrite ?fst_pr; lia|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; rewrite ?fst_pr; dsred; rewrite ?olen_cs_emit; dsred; lia.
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
  ltac2:(KReplay.run1z (kr_t_Zg_sto_ole ()) [] "##PKp%1p%2p'2g0000S10g001VS11g0024g002Rf0g002oS12O2O1g003MS13Q13g003mS14g004GS15g004fS16Q!sd$5FS17g006gS18Q13Q10!sp$8ES19!s6%g009kS1:g00:HS1;f3O1f2O2g00;hS1<g00=IS1=g00>lS1>g00@MS1?f3g00AoS1@g00BMg00C2S1AO1O1S1BO2S1Cg00CWS1D!tZ%DoS1EQ1CO1Q12g00FOS1F!sA%GiS1GQ18!sD$S1H!uX$IHS1Ig00IeS1JQ1HO1Q1;!sH&KO2Q1KO4O4O2S1L!s?$LO1O2S1Mg00KFS1NQ1M!s8%OQ1<Q1=Q1>!uh%Q1:Q!t$$LhS1Pf3O1Q1Nf3O1O2f2O2S1Q!v8+NMS1RQ1N!s_'Rg00NjS1S!ss$=f3Q1I!sc&Q!vY%O!sh$Tg00PKS1UQ11Q1EQ1TO1S1VQ12Q1V!t|$T!tD$!s-$O6O2S1WO1S1XQ1BO2Q1?Q1Wg00QdS1YQ1XQ1@Q!vy$2O2Q1Wn010!s#$20101S1ZO1S1[g00RAS1\Q1ZO1O2!uk$ZQ1[O2Q1Z!sY1f3!s600S1]Q!wm$!tz$]!ti&!s-$F!s<$!wc%]O1S1^O1!uk$JQ1^!y@%f2!wO'_Q1Y!sa$_!s@%O2S1`!s:$\Q1`O1S1ag00SaS1bf2g00U9S1c!st$;!sF$Q1aO2!u]%O2S1d!u_3e!t'$e!wp$!u92O1!uk%6!t~$7Q18!wT$!xo$fO3f!xd%;f2O1f!sO$3!s%$4Q15!s[/Q!{}'f0!yL-?f4!w_$S1g!vF-g!{0$!vA1gO1S1h!vA,h!zt&!s>$iO2Q1i!vK'j!s?$j!tq%k!uP$k!x#+!zl3Q1Pf4!zg%4!uu%!u:&0Q!z_1Q!zZ+4!zZ&!s]$;!s]%O2S1lQ!zU,lO1S1m!u<$m!t]$l!xj&l!zU'nO1S1o!zU,n!x=$o!zP1n!wo3pO1S1q!xe$p!uJ+pQ1qO2Q1p!sT3rf4!zN3s!w--s!tb&s!zN3sO1S1t!w3,tO1f3!v:$!w%&u!zN'u!s@%O2S1v!zN'vO1S1wQ1bf3Q!zD,vO1Q1w!zD,!tz3x!sv$x!sE$!z154!z1'yO3f0g00VPS1z!yz$fO2!z,:O!sy$O!sy/fO3eQ!#46%!zd;!y<0f0!x|B5!x|&5!x|%5!tu%{O2S1|!y#-|O1S1}!y#$}!v-$|!wC&|!y#'~O1S20!y#,~Q1YQ20!y#1~!vU221O1S22Q1\Q2!uY&<Q21Q22O2Q21!#4L15!x|223!x|,2!#7U$!s-&!x|-23O1S24!x|+24O1f4O2f4!x|&25!x|&25!s@%O2S26!x|&26O1S27Q1bf4!x|,26O1Q27!#4B,28!sh$8!xn:5!xn&29!#3y$RQ1S!}7%B!#3z>!x$3f0!vy$!x#$6!x#&6!x#%6!t-%:O2!w|+!sA%2!s0+!sK$Q2:!wv$2;!uX$S!sA%!wj,S2<Q2;!w/-000S2=O1S2>!v/$=!wm+=Q2>O2Q2=!wm1!uu66!uu'?!uu+{Q1\!z+&2@!uxA!#6q%!uo'7!uo&7!uJ%7!sj%A!uo/7!uo+!sK,Q2A!uo%B!uo&7!uo3CQ!sl$2C!ut1!uF67!uF'D!uF%!~$$2?O2S2E!u<7<Q2<Q2:!y1+2?O3eQ!sR82<!sJ/i201bn0112001!v}%pB2120!yDC!vK%!}x,!~>%2!s0+!~H$Q1{!v1%F!v1&5!v13GO1S2H!xf$G!xf+GQ2HO2Q2G!#<X729!uR$!xBH2B!w9&B!w98!v}&!vr<;!vrK;!sJ/!vmV2FO1S2I!u~$F!u~+FQ2IO2Q2F!u~=!t:K!#7]-r!#;%,r!#5'$!s-%!#;%-rO1S2J!#5'+J!#;%12K!#5'&K!#;%'2L!#5'&LO1S2M!#;%12LO1Q2M!#5'-N!sh$NO!#5',yO3e!{W&1y!#:Y;!uC&f4!uB+!#@4,!u@/!#;`$!#=?&!s5&!u@1O!u@'O!u@,P!u@'PO1S2Q!u@3PO1Q2Q!u@/!x5%R!u@3!wfNd!wO$dO!#<|1!sh9z!sh2f!sZ&O2!sV00!t@;g00Vjf1f0!#9D71!ss&3ei214usedpB0121i221s!s1$2o").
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
