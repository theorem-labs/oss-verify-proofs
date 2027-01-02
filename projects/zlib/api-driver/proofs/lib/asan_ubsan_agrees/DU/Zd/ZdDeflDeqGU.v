(*         (Part D, FG,           ): DEQ_DEFLATE at gzhead <> 0, part 1:        's front twin (                   ,
   r16 rider e5c2fe53) over LFw, LF with the bit-room conjunct weakened to (fit \/ bi_valid < 8): a header call can
   return in BUSY_STATE with pending_buf full and deflatePrime's bits held (                      ). Only f2_twin and
   front_twin are copied (as f2_twin_w / front_twin_w;                            ); the rest is        's. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateParams DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  RefDeflateEnd1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqSend DeflateDeqCore DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqEarlyU.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqDeflateU.

Local Ltac on_hyp E tac := revert E; tac; intros E.
(*        's local tactics, as in ZdDeqDeflateU *)
Local Ltac ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] => lazymatch b with true => fail | false => fail | _ => destruct b end
  end.
Local Ltac sne := unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE,
  FINISH_STATE in *; lia.

Definition LFw (s : deflate_state) : Prop :=
  0 <= ds_pending_out s /\ 0 <= ds_pending s /\ ds_pending_out s + ds_pending s <= ds_pending_buf_size s
  /\ ds_pending_buf_size s = arr_len (ds_pending_buf s) /\ 16 <= ds_pending_buf_size s /\ ds_pending_buf_size s + 4 < 2 ^ 32
  /\ 0 <= ds_bi_valid s <= 16
  /\ (8 * (ds_pending_out s + ds_pending s) + ds_bi_valid s <= 8 * ds_pending_buf_size s
      \/ ds_bi_valid s < 8)
  /\ (ds_pending_out s <> 0 -> ds_bi_valid s < 8)
  /\ (ds_pending s = 0 -> ds_pending_out s = 0)
  /\ 0 <= cs_avail_out (ds_strm s)
  /\ (ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE \/ ds_status s = EXTRA_STATE \/ ds_status s = NAME_STATE
      \/ ds_status s = COMMENT_STATE \/ ds_status s = HCRC_STATE -> ds_bi_valid s < 8).

Lemma f2_twin_w : forall hb s1 s2 f, DRELh hb s1 s2 -> LFw s1 -> F2R hb s1 (f2_spec s1 f) (f2_spec s2 f).
Proof.
  intros hb s1 s2 f DR L. destruct L as (Lpo & Lp & Lpp & Lz & Lz16 & Lzw & Lb & Lpop & Lpob & Lpo0 & Lo & _).
  pose proof (dr_ctl _ _ _ DR) as (Es & Ep & Epo & Elf & Eb & Em & _).
  unfold f2_spec. cbv zeta. rewrite Elf.
  pose proof (set_last_flush_relh hb s1 s2 f DR) as DT.
  pose proof (slf_proj s1 f) as (Tp & Tpo & Tb & Tm & Ts & Tl & Tg & Tt & Th & Tw & Tz & Tlen).
  pose proof (dr_ctl _ _ _ DT) as (Es2 & Ep2 & _ & _ & _ & Em2 & _).
  set (t1 := set_last_flush s1 f) in *. set (t2 := set_last_flush s2 f) in *. clearbody t1 t2.
  rewrite Ep2, Em2.
  destruct (Z.eqb_spec (ds_pending t1) 0) as [P0 | P0]; cbn [negb].
  - (* nothing pending *)
    destruct ((cs_avail_in (ds_strm t1) =? 0) && (RANK f <=? RANK (ds_last_flush s1)) && negb (f =? Z_FINISH)) eqn:C5.
    + unfold err_return. cbv beta iota. split; [reflexivity|]. split; [rewrite <- Em2; apply set_strm_relh; exact DT|].
      cbn. rewrite Tp, Tpo. intros _. apply Lpo0. lia.
    + cbv beta iota. rewrite ?Es2, ?Em2.
      destruct ((ds_status t1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm t1) =? 0)) eqn:C4.
      * unfold err_return. cbv beta iota. split; [reflexivity|]. split; [rewrite <- Em2; apply set_strm_relh; exact DT|].
        cbn. rewrite Tp, Tpo. intros _. apply Lpo0. lia.
      * assert (FO : F2O s1 t1).
        { unfold F2O. rewrite Tp, Tpo, Tb, Tm, Ts, Tl, Tg, Tt, Th, Tw, Tz, Tlen. rewrite Tp in P0.
          repeat split; try lia; try reflexivity; try (right; reflexivity). }
        destruct (Z.eqb_spec (ds_status t1) FINISH_STATE) as [FI | FI]; cbn; (split; [exact DT | split; [exact FO | exact FI]]).
  - (* pending bytes: flush them *)
    rewrite Tp in P0.
    assert (Hb : 0 <= ds_bi_valid t1 <= 16) by (rewrite Tb; exact Lb).
    pose proof (flush_pending_counts t1 Hb ltac:(lia) ltac:(rewrite Tm; exact Lo) ltac:(lia)) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    cbv zeta in Q1, Q2. rewrite Tp, Tm, Tb in Q1, Q2. rewrite Tm in Q3. rewrite Ts in Q4. rewrite Tl in Q5.
    pose proof (fp_keep t1) as (Kg & Kz & Kt & Kh & Kw). rewrite Tg in Kg. rewrite Tz in Kz. rewrite Tt in Kt.
    rewrite Th in Kh. rewrite Tw in Kw.
    pose proof (fp_len t1) as Klen. rewrite Tlen in Klen.
    assert (DU : DRELh hb (flush_pending t1) (flush_pending t2)).
    { destruct Lpop as [X | X].
      - apply flush_pending_relG; [exact DT | rewrite Tpo; exact Lpo | lia | exact Hb | rewrite Tpo, Tp, Tlen, <- Lz; lia
                                   | rewrite Tm; exact Lo | unfold POB; rewrite Tpo, Tb; exact Lpob].
      - (* fewer than 8 bits held: the bit flush writes nothing (       's header-state lemma) *)
        apply flush_pending_relh; [exact DT | rewrite Tpo; exact Lpo | lia | rewrite Tb; lia | rewrite Tm; exact Lo]. }
    pose proof (dr_ctl _ _ _ DU) as (Es3 & Ep3 & _ & _ & _ & Em3 & _).
    pose proof (fp_po0 t1 Hb ltac:(lia) ltac:(rewrite Tp, Tpo; intros; lia)) as PZ.
    set (u1 := flush_pending t1) in *. set (u2 := flush_pending t2) in *. clearbody u1 u2.
    assert (BB : 0 <= dslp_bit_bytes (ds_bi_valid s1) <= 2) by (unfold dslp_bit_bytes; repeat destruct (_ <=? _); lia).
    rewrite ?Em3, ?Es3.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm u1)) 0) as [O0 | O0]; cbv beta iota; rewrite ?Es3, ?Em3.
    + split; [reflexivity|]. split; [apply set_last_flush_relh; exact DU|].
      pose proof (slf_proj u1 (-1)) as (Up & Upo & _). rewrite Up, Upo. exact PZ.
    + assert (U0 : ds_pending u1 = 0) by lia.
      destruct ((ds_status u1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm u1) =? 0)) eqn:C4.
      * unfold err_return. cbv beta iota. split; [reflexivity|]. split; [rewrite <- Em3; apply set_strm_relh; exact DU|].
        cbn. intros _. exact (PZ U0).
      * assert (FO : F2O s1 u1).
        { pose proof (PZ U0). unfold F2O. repeat split; try lia; try congruence. }
        destruct (Z.eqb_spec (ds_status u1) FINISH_STATE) as [FI | FI]; cbn; (split; [exact DU | split; [exact FO | exact FI]]).
Qed.

Theorem front_twin_w : forall gzh hb s1 s2 f, DRELh hb s1 s2 -> GZE s1 s2 -> gzp gzh s1 -> LFw s1 ->
  FR hb (front_spec_g gzh s1 f) (front_spec_g gzh s2 f).
Proof.
  intros gzh hb s1 s2 f DR GE G L. unfold front_spec_g.
  pose proof (f1_twin hb s1 s2 f DR) as T1.
  pose proof L as (Lpo & Lp & Lpp & Lz & Lz16 & Lzw & Lb & Lpop & Lpob & Lpo0 & Lo & Lib).
  destruct (f1_spec s1 f) as [[a1 c1]|] eqn:F1; destruct (f1_spec s2 f) as [[a2 c2]|] eqn:F2; try contradiction.
  - destruct T1 as [-> DA]. cbn [FR]. split; [reflexivity|]. split; [exact DA|].
    pose proof (f1_ret_keep _ _ _ _ F1) as (K1s & K1g). pose proof (f1_ret_keep _ _ _ _ F2) as (_ & K2g).
    split; [| exact (gze_keep s1 s2 a1 a2 K1s K1g K2g GE)].
    revert F1. unfold f1_spec, err_return. ifs; intros F1; first [discriminate | injection F1 as <- <-; cbn; exact Lpo0].
  - assert (CK : deflateStateCheck s1 = false).
    { revert F1. unfold f1_spec. destruct (deflateStateCheck s1); [discriminate | reflexivity]. }
    apply RefDeflateEnd1.deflateStateCheck_ok in CK.
    pose proof (f2_twin_w hb s1 s2 f DR L) as T2.
    pose proof (f2_gzindex s1 f) as X1. pose proof (f2_gzindex s2 f) as X2. pose proof (f2_ret_status s1 f) as RS.
    destruct (f2_spec s1 f) as [b1 d1 | b1 | b1]; destruct (f2_spec s2 f) as [b2 d2 | b2 | b2]; cbn [F2R f2_st] in T2, X1, X2;
      try contradiction.
    + destruct T2 as (-> & DB & PB). cbn [FR]. split; [reflexivity|]. split; [exact DB|].
      split; [exact PB | exact (gze_keep s1 s2 b1 b2 (RS b1 d1 eq_refl) X1 X2 GE)].
    + destruct T2 as (DB & (Bp & Bpo & Bb & Bb8 & Bs & Bi & Bl & Bg & Bt & Bh & Bw & Bz & Blen & Bo) & NF).
      assert (GB : GZE b1 b2).
      { unfold GZE in *. rewrite Bs, X2, Bg. exact GE. }
      assert (PB : gzp gzh b1) by (unfold gzp in *; rewrite Bs, Bg; exact G).
      (*      speed (         ): f3g_twin's side premises as separate sentences (was one 2.4 s pose proof) *)
      assert (S1 : ds_pending_buf_size b1 = arr_len (ds_pending_buf b1)) by lia.
      assert (S2 : 16 <= ds_pending_buf_size b1) by lia.
      assert (S3 : ds_pending_buf_size b1 + 4 < 2 ^ 32) by lia.
      assert (S5 : ds_status b1 <> BUSY_STATE -> ds_bi_valid b1 < 8).
      { intros X. destruct Bb8 as [Y | Y]; [exact Y|].
        rewrite Y.
        apply Lib.
        unfold RefDeflateEnd1.dstatus_ok in CK.
        unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in *.
        clear - X Bs CK NF.
        intuition congruence. }
      assert (S6 : RefDeflateEnd1.dstatus_ok (ds_status b1)) by (rewrite Bs; exact CK).
      pose proof (f3g_twin gzh hb b1 b2 DB GB PB Bp Bpo Bb S1 S2 S3 Bo S5 S6 NF) as T3.
      destruct (f3g_spec gzh b1) as [e1 [g1|]]; destruct (f3g_spec gzh b2) as [e2 [g2|]]; cbn [F3R] in T3;
        try contradiction.
      * destruct T3 as (-> & DE & PE & GE3). cbn [FR]. split; [reflexivity|]. split; [exact DE|]. split; [exact PE | exact GE3].
      * destruct T3 as (DE & FE). apply boi_twin; assumption.
    + destruct T2 as (DB & (Bp & Bpo & Bb & Bb8 & Bs & Bi & Bl & Bg & Bt & Bh & Bw & Bz & Blen & Bo) & FI).
      apply boi_twin; [exact DB|]. unfold FO. repeat split; try lia; try (right; exact FI).
Qed.
