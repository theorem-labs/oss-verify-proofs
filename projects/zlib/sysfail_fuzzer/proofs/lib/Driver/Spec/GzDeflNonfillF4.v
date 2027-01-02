(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr4 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvCore DeflInvMain DeflateInv RefFlushPend1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvFast DeflInvHuff DeflInvRle DeflInvSlow2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvStored RefDeflStored2 RefDeflStored3 RefDeflStored4
  RefDeflStored5 RefDeflStored6 RefDeflStored8 RefDeflStored9.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflNonfillF.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Definition FQ (x : deflate_state) : Prop :=
  ds_pending x = 0 /\ ds_status x = FINISH_STATE /\ (cs_avail_in (ds_strm x) = 0 -> ds_lookahead x = 0 /\ ds_wrap x <= 0).

 
Lemma dsc_fin : forall x, ds_status x = FINISH_STATE -> deflateStateCheck x = false.
Proof. intros x H. unfold deflateStateCheck. rewrite H. reflexivity. Qed.

Lemma f1_fin_none : forall x, ds_status x = FINISH_STATE -> cs_avail_out (ds_strm x) <> 0 -> f1_spec x Z_FINISH = None.
Proof.
  intros x SF A. unfold f1_spec. rewrite (dsc_fin x SF), SF, !Z.eqb_refl.
  assert (B1 : (Z_BLOCK <? Z_FINISH) = false) by reflexivity. assert (B2 : (Z_FINISH <? 0) = false) by reflexivity.
  rewrite B1, B2. cbn [orb andb negb].
  destruct (Z.eqb_spec (cs_avail_out (ds_strm x)) 0) as [Z0|Z0]; [exfalso; exact (A Z0) | reflexivity].
Qed.

Lemma f2_fin_quiet : forall x, ds_pending x = 0 -> ds_status x = FINISH_STATE ->
  (cs_avail_in (ds_strm x) = 0 -> f2_spec x Z_FINISH = F2Fin (set_last_flush x Z_FINISH))
  /\ (cs_avail_in (ds_strm x) <> 0 ->
      f2_spec x Z_FINISH
      = F2Ret (set_strm (set_last_flush x Z_FINISH) (cset_msg (ds_strm (set_last_flush x Z_FINISH)) (MSG_ERR Z_BUF_ERROR)))
          Z_BUF_ERROR).
Proof.
  intros x P SF. unfold f2_spec. cbv zeta.
  change (ds_pending (set_last_flush x Z_FINISH)) with (ds_pending x).
  rewrite P, !Z.eqb_refl. cbn [negb andb]. rewrite !andb_false_r. cbv beta iota.
  change (ds_status (set_last_flush x Z_FINISH)) with (ds_status x).
  change (cs_avail_in (ds_strm (set_last_flush x Z_FINISH))) with (cs_avail_in (ds_strm x)).
  rewrite SF, Z.eqb_refl. cbn [andb].
  split.
  - intros I0. rewrite I0. reflexivity.
  - intros I1. rewrite (proj2 (Z.eqb_neq _ _) I1). reflexivity.
Qed.

Lemma next_quiet_fin : forall s1 st, ds_pending s1 = 0 -> ds_status s1 = FINISH_STATE ->
  (cs_avail_in st = 0 -> ds_lookahead s1 = 0 /\ ds_wrap s1 <= 0) -> cs_out_rev st = [] -> 0 < cs_avail_out st ->
  snd (deflate_core (set_strm s1 st) Z_FINISH) = Z_STREAM_ERROR
  \/ cs_out_rev (ds_strm (fst (deflate_core (set_strm s1 st) Z_FINISH))) = [].
Proof.
  intros s1 st P SF LW OR AO. right.
  set (x := set_strm s1 st).
  assert (Px : ds_pending x = 0) by exact P. assert (Sx : ds_status x = FINISH_STATE) by exact SF.
  assert (Ax : cs_avail_out (ds_strm x) <> 0) by (change (cs_avail_out st <> 0); lia).
  rewrite deflate_core_front. unfold front_spec. rewrite (f1_fin_none x Sx Ax).
  destruct (f2_fin_quiet x Px Sx) as [FF FB].
  destruct (Z.eqb_spec (cs_avail_in st) 0) as [I0|I1].
  - rewrite (FF I0). destruct (LW I0) as [LK WR].
    set (y := set_last_flush x Z_FINISH).
    assert (BC : blocks_cond y Z_FINISH = false).
    { unfold blocks_cond. change (cs_avail_in (ds_strm y)) with (cs_avail_in st). change (ds_lookahead y) with (ds_lookahead s1).
      change (ds_status y) with (ds_status s1). rewrite I0, LK, SF, !Z.eqb_refl. reflexivity. }
    assert (B3 : (Z_FINISH =? Z_NO_FLUSH) = false) by reflexivity.
    unfold blocks_or_idle. rewrite BC, B3. cbv beta iota.
    unfold core_tail. rewrite Z.eqb_refl. cbn [negb].
    change (ds_wrap y) with (ds_wrap s1).
    destruct (Z.leb_spec (ds_wrap s1) 0) as [W|W]; [| lia].
    exact OR.
  - rewrite (FB I1). cbv beta iota. exact OR.
Qed.

 
Lemma fp_room_pend0 : forall x, 0 <= ds_pending (tr_flush_bits x) < 2 ^ 32 ->
  cs_avail_out (ds_strm (flush_pending x)) <> 0 -> ds_pending (flush_pending x) = 0.
Proof.
  intros x P A. revert A. rewrite RefFlushPend1.flush_pending_eq by exact P. cbv zeta.
  set (y := tr_flush_bits x) in *. clearbody y.
  assert (FP : forall len, ds_pending (RefFlushPend1.fp_post y len) = ds_pending y - len
                 /\ cs_avail_out (ds_strm (RefFlushPend1.fp_post y len)) = cs_avail_out (ds_strm y) - len).
  { intros len. unfold RefFlushPend1.fp_post. cbv zeta. destruct (_ =? 0); split; reflexivity. }
  unfold RefFlushPend1.fp_len.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm y)) (ds_pending y)) as [LT|GE].
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm y)) 0) as [Z0|Z0]; intros A; [exfalso; exact (A Z0)|].
    exfalso. destruct (FP (cs_avail_out (ds_strm y))) as [_ FA]. rewrite FA in A. lia.
  - destruct (Z.eqb_spec (ds_pending y) 0) as [Z0|Z0]; intros A; [exact Z0|].
    destruct (FP (ds_pending y)) as [FPd _]. rewrite FPd. lia.
Qed.

Lemma f2_buf_fin : forall s s',
  (ds_pending s <> 0 -> 0 <= ds_pending (tr_flush_bits (set_last_flush s Z_FINISH)) < 2 ^ 32) ->
  f2_spec s Z_FINISH = F2Ret s' Z_BUF_ERROR -> FQ s'.
Proof.
  intros s s' FPB E. unfold f2_spec in E. cbv zeta in E.
  change (ds_pending (set_last_flush s Z_FINISH)) with (ds_pending s) in E.
  rewrite Z.eqb_refl in E. cbn [negb] in E. rewrite andb_false_r in E.
  destruct (Z.eqb_spec (ds_pending s) 0) as [P0|P0]; cbn [negb] in E; cbv beta iota in E.
  - destruct ((ds_status (set_last_flush s Z_FINISH) =? FINISH_STATE)
              && negb (cs_avail_in (ds_strm (set_last_flush s Z_FINISH)) =? 0)) eqn:C; cbv beta iota in E.
    + unfold err_return in E. injection E as E. subst s'.
      apply andb_true_iff in C as [C1 C2]. apply Z.eqb_eq in C1. apply negb_true_iff, Z.eqb_neq in C2.
      split; [exact P0|]. split; [exact C1|]. intros X. exfalso. exact (C2 X).
    + destruct (ds_status (set_last_flush s Z_FINISH) =? FINISH_STATE); discriminate E.
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s Z_FINISH)))) 0) as [A|A];
      cbv beta iota in E.
    + injection E as _ X. discriminate X.
    + pose proof (fp_room_pend0 (set_last_flush s Z_FINISH) (FPB P0) A) as PP.
      destruct ((ds_status (flush_pending (set_last_flush s Z_FINISH)) =? FINISH_STATE)
                && negb (cs_avail_in (ds_strm (flush_pending (set_last_flush s Z_FINISH))) =? 0)) eqn:C; cbv beta iota in E.
      * unfold err_return in E. injection E as E. subst s'.
        apply andb_true_iff in C as [C1 C2]. apply Z.eqb_eq in C1. apply negb_true_iff, Z.eqb_neq in C2.
        split; [exact PP|]. split; [exact C1|]. intros X. exfalso. exact (C2 X).
      * destruct (ds_status (flush_pending (set_last_flush s Z_FINISH)) =? FINISH_STATE); discriminate E.
Qed.

 
Lemma trailer_FQ : forall x, ds_status x = FINISH_STATE -> ds_lookahead x = 0 ->
  snd (deflate_trailer x) <> Z_OK -> FQ (fst (deflate_trailer x)).
Proof.
  intros x SF LK NO. revert NO. unfold deflate_trailer, FQ. cbv zeta.
  lazymatch goal with |- context [flush_pending ?X] =>
    assert (K0 : ds_status X = ds_status x /\ ds_lookahead X = ds_lookahead x)
      by (destruct (ds_wrap x =? 2); split; reflexivity);
    set (s0 := X) in *; clearbody s0 end.
  destruct K0 as (S0 & L0).
  destruct (flush_pending_keeps s0) as (S1 & _ & L1 & _).
  set (s1 := flush_pending s0) in *. clearbody s1.
  destruct (Z.ltb_spec 0 (ds_wrap s1)) as [WP|WP]; cbv beta iota; cbn [fst snd]; intros NO.
  - change (ds_pending (set_wrap s1 (- ds_wrap s1))) with (ds_pending s1) in NO |- *.
    destruct (Z.eqb_spec (ds_pending s1) 0) as [E|E]; cbn [negb] in NO; [| exfalso; exact (NO eq_refl)].
    change (ds_status (set_wrap s1 (- ds_wrap s1))) with (ds_status s1).
    change (ds_lookahead (set_wrap s1 (- ds_wrap s1))) with (ds_lookahead s1).
    change (ds_wrap (set_wrap s1 (- ds_wrap s1))) with (- ds_wrap s1).
    split; [exact E|]. split; [rewrite S1, S0; exact SF|]. intros _. split; [rewrite L1, L0; exact LK | lia].
  - destruct (Z.eqb_spec (ds_pending s1) 0) as [E|E]; cbn [negb] in NO; [| exfalso; exact (NO eq_refl)].
    split; [exact E|]. split; [rewrite S1, S0; exact SF|]. intros _. split; [rewrite L1, L0; exact LK | lia].
Qed.

Lemma core_tail_FQ : forall x, ds_status x = FINISH_STATE -> ds_lookahead x = 0 -> ds_pending x = 0 ->
  snd (core_tail x Z_FINISH) <> Z_OK -> FQ (fst (core_tail x Z_FINISH)).
Proof.
  intros x SF LK P NO. revert NO. unfold core_tail. rewrite Z.eqb_refl. cbn [negb].
  destruct (Z.leb_spec (ds_wrap x) 0) as [W0|W0]; cbn [fst snd]; intros NO.
  - split; [exact P|]. split; [exact SF|]. intros _. split; [exact LK | exact W0].
  - exact (trailer_FQ x SF LK NO).
Qed.

 
Lemma bb_nm : forall s flush s1, run_compress_func s flush = (s1, need_more) ->
  blocks_body s flush = (if cs_avail_out (ds_strm s1) =? 0 then set_last_flush s1 (-1) else s1, Some Z_OK).
Proof. intros s flush s1 E. unfold blocks_body. rewrite E. reflexivity. Qed.

Lemma bb_fs : forall s flush s1, run_compress_func s flush = (s1, finish_started) ->
  blocks_body s flush
  = (if cs_avail_out (ds_strm (set_status s1 FINISH_STATE)) =? 0 then set_last_flush (set_status s1 FINISH_STATE) (-1)
     else set_status s1 FINISH_STATE, Some Z_OK).
Proof. intros s flush s1 E. unfold blocks_body. rewrite E. reflexivity. Qed.

Lemma bb_fd : forall s flush s1, run_compress_func s flush = (s1, finish_done) ->
  blocks_body s flush = (set_status s1 FINISH_STATE, None).
Proof. intros s flush s1 E. unfold blocks_body. rewrite E. reflexivity. Qed.

Section Fin.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  #[local] Notation dcore := (DeflInvCore.dcore ws hs PBL ILEN OCAP tot0).
  #[local] Notation ZB := (DeflInvCore.ZB ws hs PBL ILEN OCAP tot0).

   
  Hypothesis STORED_FIN_ROOM : forall s s1 bs, ZB s -> ds_status s = BUSY_STATE -> ds_level s = 0 ->
    ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    deflate_stored s Z_FINISH = (s1, bs) -> (bs = need_more \/ bs = finish_started) -> cs_avail_out (ds_strm s1) = 0.

  Lemma bpost_room : forall s0 s1 bs, DeflInvFast.BPOST ws hs PBL ILEN OCAP tot0 Z_FINISH s0 s1 bs ->
    (bs = need_more \/ bs = finish_started) -> cs_avail_out (ds_strm s1) = 0.
  Proof using.
    intros s0 s1 bs BP H. unfold DeflInvFast.BPOST in BP. cbv zeta beta in BP.
    destruct H as [-> | ->]; cbv iota in BP.
    - destruct BP as (_ & _ & _ & [A | [_ F]]); [exact A | discriminate F].
    - destruct BP as (_ & _ & _ & _ & _ & _ & A). exact A.
  Qed.

   
  Lemma fin_room_lz : forall s s1 bs, ZB s -> ds_status s = BUSY_STATE -> ds_level s <> 0 ->
    run_compress_func s Z_FINISH = (s1, bs) -> (bs = need_more \/ bs = finish_started) -> cs_avail_out (ds_strm s1) = 0.
  Proof using HPBL.
    intros s s1 bs ZBs SB L0 RC H. pose proof ZBs as (D & P0 & PO0).
    pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s D) as BB.
    pose proof (DeflInvCore.dcore_drun ws hs PBL ILEN OCAP tot0 s D P0 PO0 SB L0) as DR.
    unfold run_compress_func in RC. rewrite (proj2 (Z.eqb_neq _ _) L0) in RC.
    destruct (Z.eqb_spec (ds_strategy s) Z_HUFFMAN_ONLY) as [SG2|SG2].
    { destruct (DeflInvHuff.huff_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  Z_FINISH s DR SG2) as [_ BP].
      rewrite RC in BP. cbv beta iota in BP. exact (bpost_room _ _ _ BP H). }
    destruct (Z.eqb_spec (ds_strategy s) Z_RLE) as [SG3|SG3].
    { destruct (DeflInvRle.rle_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  Z_FINISH s DR SG3) as [_ BP].
      rewrite RC in BP. cbv beta iota in BP. exact (bpost_room _ _ _ BP H). }
    assert (LZS : DeflateInv.lz_strat s) by (split; assumption).
    destruct (Z.leb_spec (ds_level s) 3) as [L3|L3].
    { destruct (DeflInvFast.fast_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  Z_FINISH s DR ltac:(lia) LZS) as [_ BP].
      rewrite RC in BP. cbv beta iota in BP. exact (bpost_room _ _ _ BP H). }
    { destruct (DeflInvSlow2.slow_run ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                  Z_FINISH s DR ltac:(lia) LZS) as [_ BP].
      rewrite RC in BP. cbv beta iota in BP. exact (bpost_room _ _ _ BP H). }
  Qed.

  Lemma fin_room : forall s s1 bs, ZB s -> ds_status s = BUSY_STATE -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    run_compress_func s Z_FINISH = (s1, bs) -> (bs = need_more \/ bs = finish_started) -> cs_avail_out (ds_strm s1) = 0.
  Proof using HPBL STORED_FIN_ROOM.
    intros s s1 bs ZBs SB W LB RC H. destruct (Z.eq_dec (ds_level s) 0) as [L0|L0].
    - unfold run_compress_func in RC. rewrite L0 in RC. cbn [Z.eqb] in RC.
      exact (STORED_FIN_ROOM s s1 bs ZBs SB L0 W LB RC H).
    - exact (fin_room_lz s s1 bs ZBs SB L0 RC H).
  Qed.

   
  Lemma blocks_fin_none : forall s, ZB s -> ds_status s = BUSY_STATE -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    0 < cs_avail_out (ds_strm (fst (blocks_body s Z_FINISH))) -> snd (blocks_body s Z_FINISH) = None.
  Proof using HPBL STORED_FIN_ROOM.
    intros s ZBs SB W LB R.
    assert (F16 : 0 <= Z_FINISH < 16) by (unfold Z_FINISH; lia).
    assert (F5 : Z_FINISH <= 5) by (unfold Z_FINISH; lia).
    destruct (DeflInvCore.cfunc_inv ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                Z_FINISH F16 s ZBs SB F5) as [_ CP].
    destruct (run_compress_func s Z_FINISH) as [s1 bs] eqn:RC.
    destruct bs.
    - exfalso. rewrite (bb_nm s Z_FINISH s1 RC) in R. cbn [fst] in R.
      pose proof (fin_room s s1 need_more ZBs SB W LB RC (or_introl eq_refl)) as A0.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s1)) 0) as [A|A]; [| exact (A A0)].
      change (cs_avail_out (ds_strm (set_last_flush s1 (-1)))) with (cs_avail_out (ds_strm s1)) in R. lia.
    - exfalso. cbv beta iota in CP. unfold DeflInvCore.CPOST in CP. cbv beta iota in CP.
      destruct CP as (_ & _ & _ & _ & _ & _ & _ & _ & NF & _). exact (NF eq_refl).
    - exfalso. rewrite (bb_fs s Z_FINISH s1 RC) in R. cbn [fst] in R.
      pose proof (fin_room s s1 finish_started ZBs SB W LB RC (or_intror eq_refl)) as A0.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (set_status s1 FINISH_STATE))) 0) as [A|A].
      + change (cs_avail_out (ds_strm (set_last_flush (set_status s1 FINISH_STATE) (-1)))) with (cs_avail_out (ds_strm s1)) in R.
        lia.
      + change (cs_avail_out (ds_strm (set_status s1 FINISH_STATE))) with (cs_avail_out (ds_strm s1)) in R. lia.
    - rewrite (bb_fd s Z_FINISH s1 RC). reflexivity.
  Qed.

   
  Lemma core_tail_fin : forall x, dcore x -> ds_pending x = 0 -> ds_pending_out x = 0 -> ds_sym_next x = 0 ->
    ds_status x = FINISH_STATE -> 0 < cs_avail_out (ds_strm (fst (core_tail x Z_FINISH))) -> FQ (fst (core_tail x Z_FINISH)).
  Proof using HPBL.
    intros x D P PO SN SF R.
    destruct (DeflInvCore.tail_inv ws hs PBL ILEN OCAP tot0 HPBL Z_FINISH x (conj D (conj P PO)) SN (fun _ => SF))
      as (_ & _ & _ & OK0).
    pose proof (DeflateInv.di_finlook _ _ _ _ (DeflInvCore.co_inv _ _ _ _ _ _ _ D) SF) as [LK _].
    apply core_tail_FQ; [exact SF | exact LK | exact P |].
    intros E. pose proof (OK0 E eq_refl). lia.
  Qed.

   
  Lemma fin_first : forall s, dcore s -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 -> 0 < cs_avail_out (ds_strm s) ->
    snd (deflate_core s Z_FINISH) <> Z_STREAM_ERROR -> 0 < cs_avail_out (ds_strm (fst (deflate_core s Z_FINISH))) ->
    FQ (fst (deflate_core s Z_FINISH)).
  Proof using HPBL STORED_FIN_ROOM.
    intros s D W LB A0 NE A1.
    assert (F16 : 0 <= Z_FINISH < 16) by (unfold Z_FINISH; lia).
    assert (F5 : Z_FINISH <= 5) by (unfold Z_FINISH; lia).
    pose proof (DeflInvCore.dcore_basics ws hs PBL ILEN OCAP tot0 HPBL s D) as BB.
    rewrite deflate_core_front in NE, A1 |- *. unfold front_spec in NE, A1 |- *.
    pose proof (DeflInvCore.f1_inv ws hs PBL ILEN OCAP tot0 Z_FINISH F16 s D) as F1I.
    destruct (f1_spec s Z_FINISH) as [[s' rc]|] eqn:F1; cbv beta iota in NE, A1 |- *.
    - exfalso. cbn [fst snd] in NE, A1. destruct F1I as [_ [R|R]]; [exact (NE R)|].
      unfold f1_spec in F1.
      destruct (deflateStateCheck s || (Z_BLOCK <? Z_FINISH) || (Z_FINISH <? 0)).
      { injection F1 as _ X. rewrite <- X in R. discriminate R. }
      destruct ((ds_status s =? FINISH_STATE) && negb (Z_FINISH =? Z_FINISH)).
      { unfold err_return in F1. injection F1 as _ X. rewrite <- X in R. discriminate R. }
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s)) 0) as [Z0|Z0]; [lia | discriminate F1].
    - destruct F1I as (_ & AO0 & SFIN).
      pose proof (DeflInvCore.f2_inv ws hs PBL ILEN OCAP tot0 HPBL Z_FINISH F16 s D F5 AO0) as [F2OK F2I].
      destruct (f2_spec s Z_FINISH) as [s' rc | s' | s'] eqn:F2; cbv beta iota in NE, A1 |- *.
      + cbn [fst snd] in NE, A1 |- *. destruct F2I as (_ & [RO|RB] & AZ).
        * exfalso. pose proof (AZ RO). lia.
        * subst rc. apply (f2_buf_fin s s'); [| exact F2].
          intros P0. unfold f2_ok in F2OK. cbv zeta in F2OK.
          destruct F2OK as (_ & _ & _ & _ & _ & FPK). destruct (FPK P0) as (FO & _).
          unfold RefFlushPend1.fp_ok in FO. cbv zeta in FO. destruct FO as (_ & PB & _). lia.
      + destruct F2I as (Z' & NFS' & AO' & K').
        pose proof (DeflInvCore.f3_inv ws hs PBL ILEN OCAP tot0 HPBL s' Z' NFS') as (_ & _ & F3I).
        destruct (f3_spec s') as [s'' [rc|]] eqn:F3; cbv beta iota in F3I, NE, A1 |- *.
        * exfalso. cbn [fst] in A1. destruct F3I as (_ & _ & AZ). lia.
        * destruct F3I as (Z'' & SB'' & K'').
          unfold blocks_or_idle in NE, A1 |- *.
          assert (BC : blocks_cond s'' Z_FINISH = true).
          { unfold blocks_cond. rewrite SB''. apply orb_true_iff. right. apply andb_true_iff.
            split; apply negb_true_iff; apply Z.eqb_neq; discriminate. }
          rewrite BC in NE, A1 |- *.
          pose proof D as [_ _ _ Ews _ Epbl]. pose proof Z'' as (D'' & _ & _). pose proof D'' as [_ _ _ Ews'' _ Epbl''].
          assert (W'' : ds_w_size s'' = 32768) by (rewrite Ews'', <- Ews; exact W).
          assert (LB'' : ds_lit_bufsize s'' = 16384) by lia.
          pose proof (blocks_fin_none s'' Z'' SB'' W'' LB'') as BN.
          destruct (DeflInvCore.blocks_inv ws hs PBL ILEN OCAP tot0 DeflInvMain.tfb_safe_holds DeflInvMain.tfb_room_holds HPBL
                      Z_FINISH F16 s'' Z'' SB'' F5) as [_ BI].
          destruct (blocks_body s'' Z_FINISH) as [s2 r] eqn:BB2. cbn [fst snd] in BN.
          destruct r as [rc|]; cbv beta iota in BI, NE, A1 |- *.
          -- exfalso. cbn [fst] in A1. discriminate (BN A1).
          -- destruct BI as (D2 & P2 & PO2 & SN2 & SF2 & _ & _).
             exact (core_tail_fin s2 D2 P2 PO2 SN2 (SF2 eq_refl) A1).
      + destruct F2I as (Z' & SF' & AI' & AO' & K').
        pose proof Z' as (D' & P' & PO').
        pose proof (DeflateInv.di_finlook _ _ _ _ (DeflInvCore.co_inv _ _ _ _ _ _ _ D') SF') as [LK' SN'].
        unfold blocks_or_idle in NE, A1 |- *.
        assert (BC : blocks_cond s' Z_FINISH = false).
        { unfold blocks_cond. rewrite AI', LK', SF', !Z.eqb_refl. reflexivity. }
        assert (B3 : (Z_FINISH =? Z_NO_FLUSH) = false) by reflexivity.
        rewrite BC, B3 in NE, A1 |- *. cbv beta iota in NE, A1 |- *.
        exact (core_tail_fin s' D' P' PO' SN' SF' A1).
  Qed.

   
  Lemma core_quiet_fin_S : forall s, dcore s -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    0 < cs_avail_out (ds_strm s) ->
    snd (deflate_core s Z_FINISH) <> Z_STREAM_ERROR ->
    0 < cs_avail_out (ds_strm (fst (deflate_core s Z_FINISH))) ->
    forall st, cs_avail_in st = cs_avail_in (ds_strm (fst (deflate_core s Z_FINISH))) -> cs_out_rev st = [] ->
      0 < cs_avail_out st ->
      snd (deflate_core (set_strm (fst (deflate_core s Z_FINISH)) st) Z_FINISH) = Z_STREAM_ERROR
      \/ cs_out_rev (ds_strm (fst (deflate_core (set_strm (fst (deflate_core s Z_FINISH)) st) Z_FINISH))) = [].
  Proof using HPBL STORED_FIN_ROOM.
    intros s D W LB A0 NE A1 st AIst OR AOst.
    destruct (fin_first s D W LB A0 NE A1) as (P & SF & LW).
    apply next_quiet_fin; [exact P | exact SF | | exact OR | exact AOst].
    intros I0. apply LW. rewrite <- AIst. exact I0.
  Qed.
End Fin.

 
 
Lemma pair_eq_l : forall (A B : Type) (a a' : A) (b b' : B), (a, b) = (a', b') -> a = a'.
Proof. intros A B a a' b b' E. injection E as E _. exact E. Qed.

Lemma pair_eq_r : forall (A B : Type) (a a' : A) (b b' : B), (a, b) = (a', b') -> b = b'.
Proof. intros A B a a' b b' E. injection E as _ E. exact E. Qed.

 
Lemma if_negb_true : forall (A : Type) (p m : A), (if negb true then p else m) = m.
Proof. reflexivity. Qed.

Lemma if_negb_false : forall (A : Type) (p m : A), (if negb false then p else m) = p.
Proof. reflexivity. Qed.

Lemma if_fin_bd : forall (A : Type) (c d : bool) (p m : A),
  (if negb (Z_FINISH =? Z_NO_FLUSH) && negb (Z_FINISH =? Z_FINISH) && c && d then p else m) = m.
Proof. reflexivity. Qed.

Lemma sbrkB_prop : forall s, RefDeflStored4.sbrkB 32768 s = true ->
  RefDeflStored2.slen s < 32768
  /\ ~ (RefDeflStored2.sleft s <= RefDeflStored2.slen s
        /\ RefDeflStored2.slen s - RefDeflStored2.sleft s = cs_avail_in (ds_strm s)).
Proof.
  intros s H. unfold RefDeflStored4.sbrkB, RefDeflStored2.sall in H.
  apply andb_true_iff in H as [H1 H2]. apply Z.ltb_lt in H1. split; [exact H1|].
  apply negb_true_iff in H2. intros [A B].
  apply andb_false_iff in H2 as [H2|H2]; [apply Z.leb_gt in H2; lia | apply Z.eqb_neq in H2; lia].
Qed.



Lemma crux_fin : forall a d L A n S bv,
  0 <= L -> 0 <= A -> 0 <= n <= A -> 0 <= bv <= 16 -> 8 * d <= bv + 42 < 8 * d + 8 -> S = L ->
  (0 < A - n -> 32768 <= S + n) ->
  (a < d \/ (Z.min (a - d) (Z.min (L + A) 65535) < 32768
             /\ ~ (L <= Z.min (a - d) (Z.min (L + A) 65535) /\ Z.min (a - d) (Z.min (L + A) 65535) - L = A))) ->
  bv + 43 + 8 * Z.min (S + n) (65536 - d) <= 8 * a -> False.
Proof.
  intros a d L A n S bv HL HA Hn Hbv Hd ES MF EX EM. subst S.
  destruct (Z.min_spec (L + n) (65536 - d)) as [[T1 T2]|[T1 T2]]; rewrite T2 in EM.
  - destruct EX as [EX|(E1 & E2)]; [lia|].
    destruct (Z.min_spec (L + A) 65535) as [[U1 U2]|[U1 U2]]; rewrite U2 in E1, E2.
    + destruct (Z.min_spec (a - d) (L + A)) as [[V1 V2]|[V1 V2]]; rewrite V2 in E1, E2.
      * destruct (Z.eq_dec (A - n) 0) as [N0|N0]; [lia|]. pose proof (MF ltac:(lia)). lia.
      * exfalso. apply E2. split; lia.
    + destruct (Z.min_spec (a - d) 65535) as [[V1 V2]|[V1 V2]]; rewrite V2 in E1, E2; [| lia].
      destruct (Z.eq_dec (A - n) 0) as [N0|N0]; [lia|]. pose proof (MF ltac:(lia)). lia.
  - destruct EX as [EX|(E1 & _)]; [lia|].
    destruct (Z.min_spec (L + A) 65535) as [[U1 U2]|[U1 U2]]; rewrite U2 in E1;
      match type of E1 with Z.min ?x ?y < _ => destruct (Z.min_spec x y) as [[V1 V2]|[V1 V2]]; rewrite V2 in E1 end; lia.
Qed.

Section StoredFin.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  #[local] Notation DSR0 := (DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0).

   
  Lemma sloopB_exit : forall mb fuel s, DSR0 s -> cs_avail_out (ds_strm s) < Z.of_nat fuel ->
    snd (deflate_stored_loop fuel s Z_FINISH mb) = 0 ->
    cs_avail_out (ds_strm (fst (deflate_stored_loop fuel s Z_FINISH mb)))
      < RefDeflStored2.hdrb (fst (deflate_stored_loop fuel s Z_FINISH mb))
    \/ RefDeflStored4.sbrkB mb (fst (deflate_stored_loop fuel s Z_FINISH mb)) = true.
  Proof using.
    intros mb fuel. induction fuel as [|f IH]; intros s D AF L0.
    - destruct (GzDeflNonfillF.dsr0_facts ws hs PBL ILEN OCAP tot0 s D) as (_ & _ & A0 & _). cbn [Z.of_nat] in AF. lia.
    - destruct (GzDeflNonfillF.dsr0_facts ws hs PBL ILEN OCAP tot0 s D) as (BS & SS & A0 & _).
      rewrite (RefDeflStored5.loopB_model mb f s BS SS) in L0 |- *.
      destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (RefDeflStored2.hdrb s)) as [H|H]; cbv beta iota in L0 |- *;
        [left; exact H|].
      destruct (RefDeflStored4.sbrkB mb s) eqn:SB; cbv beta iota in L0 |- *; [right; exact SB|].
      destruct (Z.eqb_spec (RefDeflStored4.slast s) 0) as [SL0|SL1]; cbv beta iota in L0 |- *.
      + rewrite DeflInvStored.tripB_eqG, SL0 in L0 |- *.
        destruct (DeflInvStored.strip_run ws hs PBL ILEN OCAP tot0 s 0 D H ltac:(lia)) as (_ & D' & A' & _).
        apply IH; [exact D' | rewrite Nat2Z.inj_succ in AF; lia | exact L0].
      + exfalso. cbn [snd] in L0. exact (SL1 L0).
  Qed.

   
  Lemma sloopB_sinv : forall mb fuel ain0 s, DSR0 s -> cs_avail_out (ds_strm s) < Z.of_nat fuel ->
    snd (deflate_stored_loop fuel s Z_FINISH mb) = 0 ->
    GzDeflNonfillF.SINV ain0 s -> GzDeflNonfillF.SINV ain0 (fst (deflate_stored_loop fuel s Z_FINISH mb)).
  Proof using.
    intros mb fuel. induction fuel as [|f IH]; intros ain0 s D AF L0 I.
    - destruct (GzDeflNonfillF.dsr0_facts ws hs PBL ILEN OCAP tot0 s D) as (_ & _ & A0 & _). cbn [Z.of_nat] in AF. lia.
    - destruct (GzDeflNonfillF.dsr0_facts ws hs PBL ILEN OCAP tot0 s D) as (BS & SS & A0 & AI0 & _).
      rewrite (RefDeflStored5.loopB_model mb f s BS SS) in L0 |- *.
      destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (RefDeflStored2.hdrb s)) as [H|H]; cbv beta iota in L0 |- *;
        [exact I|].
      destruct (RefDeflStored4.sbrkB mb s) eqn:SB; cbv beta iota in L0 |- *; [exact I|].
      destruct (Z.eqb_spec (RefDeflStored4.slast s) 0) as [SL0|SL1]; cbv beta iota in L0 |- *.
      + assert (SLn : 0 <= RefDeflStored2.sleft s) by (unfold RefDeflStored2.sleft; lia).
        destruct (GzDeflNonfillF.tripA_fields s H SLn AI0) as (TS & TB & TA). cbv zeta in TB, TA.
        assert (I' : GzDeflNonfillF.SINV ain0 (RefDeflStored3.tripA s)).
        { unfold GzDeflNonfillF.SINV in *. unfold RefDeflStored2.sleft in *.
          destruct (Z.eqb_spec (ds_strstart s - ds_block_start s) 0) as [Z0|NZ]; cbn [negb] in TB, TA.
          - right. rewrite TS, TB. lia.
          - destruct (Z.eqb_spec (RefDeflStored2.slen s - RefDeflStored3.sL s) 0) as [E0|E0].
            + left. destruct I as [I|I]; [rewrite (TA E0); exact I | exfalso; lia].
            + right. rewrite TS, TB. unfold RefDeflStored3.sL, RefDeflStored2.sleft in *.
              destruct (Z.ltb_spec (RefDeflStored2.slen s) (ds_strstart s - ds_block_start s)); lia. }
        rewrite DeflInvStored.tripA_eqG in I'.
        rewrite DeflInvStored.tripB_eqG, SL0 in L0 |- *.
        destruct (DeflInvStored.strip_run ws hs PBL ILEN OCAP tot0 s 0 D H ltac:(lia)) as (_ & D' & A' & _).
        apply IH; [exact D' | rewrite Nat2Z.inj_succ in AF; lia | exact L0 | exact I'].
      + exfalso. cbn [snd] in L0. exact (SL1 L0).
  Qed.

  Lemma stored_fin_room : forall s s1 bs, DSR0 s -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    deflate_stored s Z_FINISH = (s1, bs) -> (bs = need_more \/ bs = finish_started) -> cs_avail_out (ds_strm s1) = 0.
  Proof using.
    assert (F05 : 0 <= Z_FINISH <= 5) by (unfold Z_FINISH; lia).
    intros s s1 bs D W LB E H.
    pose proof (DeflInvStored.sr_dst _ _ _ _ _ _ _ D) as DS.
    pose proof (DeflInvStored.st_ws _ _ _ _ _ _ _ DS) as WS. pose proof (DeflInvStored.st_pbl _ _ _ _ _ _ _ DS) as PB.
    destruct (DeflInvStored.dst_basics _ _ _ _ _ _ _ DS)
      as (_ & _ & PBS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AIn & NIn & NIA & IL & _).
    destruct (GzDeflNonfillF.dsr0_facts ws hs PBL ILEN OCAP tot0 s D) as (_ & _ & AO0 & _).
    unfold deflate_stored in E. cbv zeta in E.
    lazymatch type of E with context [deflate_stored_loop ?F s Z_FINISH ?MB] =>
      set (fuel := F) in E; set (mb := MB) in E end.
    assert (MB32 : mb = 32768).
    { unfold mb. rewrite PBS, W. replace PBL with 65536 by (clear - PB LB; lia). reflexivity. }
    assert (AF : cs_avail_out (ds_strm s) < Z.of_nat fuel)
      by (unfold fuel; rewrite Z2Nat.id by (clear - AO0; lia); clear - AO0; lia).
    set (ain0 := cs_avail_in (ds_strm s)) in E.
    destruct (DeflInvStored.sloopB_run ws hs PBL ILEN OCAP tot0 mb fuel s D AF) as [_ LR].
    pose proof (sloopB_exit mb fuel s D AF) as EX.
    pose proof (sloopB_sinv mb fuel ain0 s D AF) as SI.
    destruct (deflate_stored_loop fuel s Z_FINISH mb) as [sL last] eqn:LP.
    cbn [fst snd] in EX, SI. cbv beta iota in LR, E.
    destruct LR as (DL & _ & AIL & AOL & _).
    destruct (Z.eqb_spec last 0) as [L0|L1].
    2:{ exfalso. rewrite if_negb_false in E. pose proof (pair_eq_r _ _ _ _ _ _ E) as EB. subst bs.
        destruct H as [X|X]; discriminate X. }
    rewrite if_negb_true, if_fin_bd in E.
    pose proof (EX L0) as EXL. pose proof (SI L0 (or_introl eq_refl)) as SIL. clear EX SI.
    rewrite RefDeflStored9.ds_used_eq in E.
     
    destruct (GzDeflNonfillF.dsr0_facts ws hs PBL ILEN OCAP tot0 sL DL) as (BSL & SSL & AOL0 & AIL0 & BVL & _).
    destruct (DeflInvStored.dst_basics _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ DL))
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AInL & NInL & NIAL & _).
    destruct (DeflInvStored.sused_run ws hs PBL ILEN OCAP tot0 ain0 sL DL ltac:(unfold ain0; clear - AIn NIn NIA IL; lia) AIL
                ltac:(unfold ain0; clear - NIn NIA NIAL; lia)) as (_ & DU & _).
    destruct (GzDeflNonfillF.used_fields ain0 sL) as (UBV & UST & USL).
    set (su := RefDeflStored9.used_post ain0 sL) in *.
     
    destruct (DeflInvStored.smid_run ws hs PBL ILEN OCAP tot0 su DU) as (_ & DM & HV1 & HV2 & AIu & AOM & AIM & NR & _).
    pose proof (GzDeflNonfillF.mid_full_l ws hs PBL ILEN OCAP tot0 su DU) as MF.
    destruct (GzDeflNonfillF.mid_fields su) as (MBV & MSL).
    rewrite (RefDeflStored9.mid_eq Z_FINISH su HV1 HV2 AIu) in E.
    set (x := RefDeflStored9.mid_post su) in *.
    destruct (GzDeflNonfillF.dsr0_facts ws hs PBL ILEN OCAP tot0 x DM) as (BSx & SSx & AOx & AIx & BVx & BBx & Px).
    destruct (DeflInvStored.dst_basics _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ DM)) as (_ & _ & PBSx & _).
    pose proof (DeflInvStored.st_ws _ _ _ _ _ _ _ (DeflInvStored.sr_dst _ _ _ _ _ _ _ DM)) as WSx.
     
    destruct (DeflInvStored.sfin_run ws hs PBL ILEN OCAP tot0 Z_FINISH x DM F05) as (_ & SP & _).
    rewrite E in SP. cbv beta iota in SP. destruct SP as (DS1 & _).
    destruct (DeflInvStored.dst_basics _ _ _ _ _ _ _ DS1)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AO1 & _).
    destruct (Z.eq_dec (cs_avail_out (ds_strm s1)) 0) as [Z0|NZ]; [exact Z0|]. exfalso.
    assert (R1 : 0 < cs_avail_out (ds_strm s1)) by (clear - NZ AO1; lia). clear NZ AO1 DS1.
     
    destruct (GzDeflNonfillF.hw_fields x) as (HS & HB & HM & HV & HBB & HP & HPB & HW).
    rewrite (RefDeflStored9.ds_fin_eq Z_FINISH x ltac:(rewrite HS, HB; clear - BSx; lia)
               ltac:(rewrite HS; clear - SSx; lia)) in E.
    set (h := RefDeflStored6.hwpost x) in *.
    assert (PBh : ds_pending_buf_size h = 65536) by (rewrite HPB; clear - PBSx PB LB; lia).
    assert (Wh : ds_w_size h = 32768) by (rewrite HW; clear - WSx WS W; lia).
    assert (BVh : 0 <= ds_bi_valid h <= 16) by (rewrite HV; exact BVx).
    assert (TLh : RefDeflStored8.tleft h = RefDeflStored2.sleft su + RefDeflStored9.mid_n su)
      by (unfold RefDeflStored8.tleft; rewrite HS, HB; exact MSL).
    assert (AIh0 : 0 <= cs_avail_in (ds_strm h)) by (rewrite HM; exact AIx).
    assert (AIh : cs_avail_in (ds_strm h) = cs_avail_in (ds_strm sL) - RefDeflStored9.mid_n su)
      by (rewrite HM, AIM, UST; reflexivity).
    assert (MFh : 0 < cs_avail_in (ds_strm h) -> 32768 <= RefDeflStored2.sleft su + RefDeflStored9.mid_n su).
    { intros P. rewrite HM in P. pose proof (MF P) as Q. clear - Q WS W. lia. }
    pose proof (GzDeflNonfillF.hdrb_b h) as HD.
    destruct (RefDeflStored8.tcond1 h || RefDeflStored8.tcond2 Z_FINISH h) eqn:TC; cbv beta iota in E.
    2:{  
        destruct (GzDeflNonfillF.tc_false Z_FINISH h PBh Wh BVh TC) as (T1 & T2).
        assert (P : 0 < cs_avail_in (ds_strm h)).
        { destruct (Z_lt_le_dec 0 (cs_avail_in (ds_strm h))) as [Q|Q]; [exact Q|]. exfalso. apply T2.
          split; [right; reflexivity|]. split; [unfold Z_FINISH; discriminate|].
          split; [clear - Q AIh0; lia | clear - T1 HD BVh; lia]. }
        pose proof (MFh P) as Q2. clear - Q2 T1 TLh. lia. }
     
    pose proof (pair_eq_l _ _ _ _ _ _ E) as E1. rewrite <- E1 in R1. clear E1.
    assert (TL0 : 0 <= RefDeflStored8.tleft h) by (unfold RefDeflStored8.tleft; rewrite HS, HB; clear - BSx; lia).
    assert (TLb : 0 <= RefDeflStored8.tlen h <= 65535).
    { rewrite (GzDeflNonfillF.tlen_eq h PBh BVh).
      destruct (Z.min_spec (RefDeflStored8.tleft h) (65536 - RefDeflStored2.hdrb h)) as [[Q1 Q2]|[Q1 Q2]]; rewrite Q2;
        clear - Q1 TL0 HD BVh; lia. }
    pose proof (GzDeflNonfillF.emit_ao Z_FINISH h BVh ltac:(rewrite HBB; exact BBx) ltac:(rewrite HP; exact Px) TLb R1) as EA.
    rewrite (GzDeflNonfillF.tlen_eq h PBh BVh), TLh in EA.
    assert (BVe : ds_bi_valid h = ds_bi_valid sL) by (rewrite HV, MBV, UBV; reflexivity).
    assert (De : RefDeflStored2.hdrb h = RefDeflStored2.hdrb sL) by (unfold RefDeflStored2.hdrb; rewrite BVe; reflexivity).
    assert (AOe : cs_avail_out (ds_strm h) = cs_avail_out (ds_strm sL)) by (rewrite HM, AOM, UST; reflexivity).
    rewrite BVe, De, AOe in EA.
    assert (Se : RefDeflStored2.sleft su = RefDeflStored2.sleft sL).
    { rewrite USL. unfold RefDeflStored6.sused.
      destruct (Z.eqb_spec (wrap32 (ain0 - cs_avail_in (ds_strm sL))) 0) as [U0|U1]; [reflexivity|].
      destruct SIL as [S1|S1]; [| symmetry; exact S1].
      exfalso. apply U1. rewrite S1, Z.sub_diag. reflexivity. }
    assert (L0' : 0 <= RefDeflStored2.sleft sL) by (unfold RefDeflStored2.sleft; clear - BSL; lia).
    assert (NRL : 0 <= RefDeflStored9.mid_n su <= cs_avail_in (ds_strm sL)) by (rewrite <- UST; exact NR).
    pose proof (GzDeflNonfillF.hdrb_b sL) as HDL.
    apply (crux_fin (cs_avail_out (ds_strm sL)) (RefDeflStored2.hdrb sL) (RefDeflStored2.sleft sL)
             (cs_avail_in (ds_strm sL)) (RefDeflStored9.mid_n su) (RefDeflStored2.sleft su) (ds_bi_valid sL)
             L0' AInL NRL BVL HDL Se).
    - intros P. apply MFh. rewrite AIh. exact P.
    - destruct EXL as [XA|XB]; [left; exact XA | right].
      rewrite MB32 in XB. destruct (sbrkB_prop sL XB) as (Y1 & Y2).
      rewrite (GzDeflNonfillF.slen_eq sL L0' AInL) in Y1, Y2. split; [exact Y1 | exact Y2].
    - exact EA.
  Qed.

  Lemma stored_fin_room_ZB : forall s s1 bs, DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 s -> ds_status s = BUSY_STATE ->
    ds_level s = 0 -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
    deflate_stored s Z_FINISH = (s1, bs) -> (bs = need_more \/ bs = finish_started) -> cs_avail_out (ds_strm s1) = 0.
  Proof using.
    intros s s1 bs (D & P0 & PO0) SB L0 W LB E H.
    exact (stored_fin_room s s1 bs (DeflInvCore.dcore_dsr0 _ _ _ _ _ _ s D P0 PO0 SB L0) W LB E H).
  Qed.
End StoredFin.



Lemma core_quiet_fin : forall ws hs PBL ILEN OCAP tot0 s,
  DeflInvCore.dcore ws hs PBL ILEN OCAP tot0 s -> 512 <= PBL -> ds_w_size s = 32768 -> ds_lit_bufsize s = 16384 ->
  0 < cs_avail_out (ds_strm s) ->
  snd (deflate_core s Z_FINISH) <> Z_STREAM_ERROR ->
  0 < cs_avail_out (ds_strm (fst (deflate_core s Z_FINISH))) ->
  forall st, cs_avail_in st = cs_avail_in (ds_strm (fst (deflate_core s Z_FINISH))) -> cs_out_rev st = [] ->
    0 < cs_avail_out st ->
    snd (deflate_core (set_strm (fst (deflate_core s Z_FINISH)) st) Z_FINISH) = Z_STREAM_ERROR
    \/ cs_out_rev (ds_strm (fst (deflate_core (set_strm (fst (deflate_core s Z_FINISH)) st) Z_FINISH))) = [].
Proof.
  intros ws hs PBL ILEN OCAP tot0 s D HPBL.
  exact (core_quiet_fin_S ws hs PBL ILEN OCAP tot0 HPBL (stored_fin_room_ZB ws hs PBL ILEN OCAP tot0) s D).
Qed.
