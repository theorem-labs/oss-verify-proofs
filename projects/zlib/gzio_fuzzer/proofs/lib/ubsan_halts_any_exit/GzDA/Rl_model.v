(* SPDX-License-Identifier: MIT *)
(** * GzDA.Rl_model: deflate_rle's model, unrolled the way the machine runs it (row 6)

    As [Hf_model] does for deflate_huff: the loop's result [rle_res] (its tail is [Hf_model.huff_tailres],
    insert = 0 then [deflate_tail], which deflate_rle shares), the body split at the fill test ([rle_body_eq],
    over [DA_Model.rl_fill], [rl_scan] and [rl_tally], from the source's [DeflateSafe.rl_body_eq]), and the
    frame facts ([SCFGg], output growth) along the loop. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_slow_model Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import DA_Model Hf_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Rl_model () := KReplay.lz_vm "##6pI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!u-b:!u-&Blk8loop_out00C!s{a;!v''afe7rl_bodyI!u\72eq!v</!uX26option!v@4!sH,3snd!tz`4GzDA8DA_Model7rl_fillK!w:A1!t^=fst!vZb<RefDeflFast69st_bflush!xu=bool!wxb!u|18rl_tally!vxrscan!yon!tui!sz16rl_ru!tto:!x0+0K!{h;1K!{hC!sHE2C!~fl@!#4l&rle!}q$!v,o!~l&_eq".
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
  ltac2:(KReplay.run1z (kr_t_Rl_model ()) [] "##<Tp%1p'2g0000S10g001Lg001jg002HS11Q!s;$2hS12O2S13g004=f1f0O2S14Q!s7$5PS15Q13f0g005jS16Q12!sA%6LS17Q10Q!s:$O1g006iS18f2f1O2S19O3g008<S1:!sL$2g008\S1;!sZ-Q18f3f2O2O3f0O4g0099S1<Q!sK$g00:OS1=g00:oS1>g00<CS1?Q!si29O3S1@O1O1S1AO3Q!td&=Q1AO3O2i201xi211on10112000021012100O3i221ppB0122Q18!ut'BQ!v=$!t2'O2!s61Q!v2$!s:33f!s3&!s1&!um&f2f0O4!sS'=!v[%=VS1Cg00>jS1Df1O1!v^$@<!tO'Ei232s3i241bn20!u-'120123124S1Fi251e!uI%5!uI-i262s1!sZ36125!tk+Q!w~0f0O3!t{+!vz1f1!w^%Q!wY'!u6$>Q!wJ3f0O3!wF%G!wF0GO3O2!w<7f0!vX0!tf%!vr%!v_6!tR$S1H!vb/Q1CQ1Df2O1O1Q1E!vB7!v:5!ux:!t8'!uC&!wv$S1I!v5<!sV23f1O4!vGIQ1I!vH'J!vH0J!vH?2g00ARS1K!u0$HO!vJ+H!uGI3g00AlS1LQ12f0O2O4S1M!uTK4Q!s^%1O2!u\MM!u\'N!u\0N!u\;e!}8$1f0O1!sw%!{y%!x_+!}7,=!}21=!yA&!xo8!tv/!{L%7!s3,!#3z$!sk'!vy%!uM/!u{%!#5f$4S1O!u?0O!sf$2!u+$4!s+$3!}p%i271d!tZ&2!tZ'7!sK$212!x#+F!x#I1g00BNS1P!s5$O4S1Q!w}K2Q!s\+!w{KQ!w{'R!ub0R!w{<i281l!s@%101021112801i292o0!v4$9!s+$6!v:%!v5+!sh$!v5$1!v514!v5<B!un0@!uGIB!uG'S!uG0S!uG<g00C0!t{%g00DK!s1%O6i2:5flush!uE$:i2;1s!s1$;o").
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
  intros s. unfold rl_tally. destruct (MIN_MATCH <=? ds_match_length s); [|rewrite tally_lit_eq; reflexivity].
  unfold tr_tally_dist. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd]. dsred. f_equal. lia.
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
