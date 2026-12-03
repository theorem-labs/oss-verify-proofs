(*         (Part D, FG (C),           ): SAFEG6x's header-case pieces at gzhead <> 0, part 2: at a run state with
   FG's in-call invariant (DIGc) in the header case (Defl6x_T0.hcase), Defl6x_G.dsafe6x and Defl6x_T0.hpre
   (hcase_DIGc), given bsafe_f at the state the header pass leaves (the block part's precondition: the compressor's
   CSAFE and the stages after it, F0b's) and the call facts deflate's early returns and RANK test exclude (avail_out
   <> 0, flush <= 5, the 2^31 bounds, no RANK error), plus finding 4's `status 57 -> pending 0`. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflateHpk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG8U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_M_free DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M.
Import ListNotations.
Local Open Scope Z_scope.

Lemma hstat_cases : forall st, Defl6x_G.hstat st -> st = GZIP_STATE \/ hdr4 st = true.
Proof.
  intros st [E|[E|[E|[E|E]]]]; [left; exact E | right; rewrite E; reflexivity ..].
Qed.

Section HC.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  (** the call's run state facts dsafe6x reads, from DIGc *)
  Lemma run_facts : forall s, DIGc s ->
    PBL = ds_lit_bufsize s * 4 /\ 0 <= ds_pending s <= PBL /\ 0 <= ds_pending_out s
    /\ ds_pending_out s + ds_pending s <= PBL /\ 0 <= ds_level s <= 9 /\ 0 <= ds_strategy s <= 4
    /\ 9 <= ds_w_bits s <= 15 /\ -2 <= ds_wrap s <= 2 /\ -2 <= ds_last_flush s <= 5
    /\ 0 <= cs_adler (ds_strm s) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm s) < 2 ^ 64
    /\ 0 <= arr_len (cs_input (ds_strm s)) /\ 0 <= cs_avail_out (ds_strm s) < 2 ^ 32
    /\ arr_len (ds_window s) = 2 * ds_w_size s /\ arr_len (ds_prev s) = ds_w_size s
    /\ arr_len (ds_head s) = ds_hash_size s /\ arr_len (ds_pending_buf s) = ds_lit_bufsize s * 4
    /\ 1 <= ds_lit_bufsize s < 2 ^ 16 /\ 512 <= ds_w_size s <= 32768 /\ 1 <= ds_hash_size s <= 65536.
  Proof.
    intros s Hs. pose proof Hs as (D & B & BB & _).
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D)
      as (qWs & qPB & qPbs & qLb & qPp & qPo & qPop & qBv & _ & _ & _ & _ & _ & qAo & qOut & qOc & qOl & _ & qAd & qWr
          & qLf & _ & _ & qLv & qSt).
    pose proof (co_cfg _ _ _ _ _ _ _ D) as C.
    pose proof (cf_pbs _ C) as PZ. pose proof (cf_wbits _ C) as WB. pose proof (cf_wl _ C) as WL.
    pose proof (cf_pl _ C) as PL. pose proof (cf_hl _ C) as HL. pose proof (cf_bl _ C) as BL.
    pose proof (cf_lbs _ C) as LB. pose proof (cf_hbits _ C) as HB. pose proof (cf_wsize _ C) as WS.
    pose proof (cf_hsize _ C) as HZ.
    pose proof (dcall_hn _ _ _ s (co_call _ _ _ _ _ _ _ D)) as CL.
    pose proof (dc_to _ _ _ _ CL) as TO. pose proof (dc_ilen _ _ _ _ CL) as IL. pose proof (dc_ilen32 _ _ _ _ CL) as IL32.
    pose proof (hn_keep s) as (Ep & Epo & Ewr & _ & Ewb & Ehb & Elv & Epbs & _ & _ & _ & _ & Est & Elf & _ & _ & _ & _ & _
                               & Elb & _ & _ & Epb).
    pose proof (hn_fields s) as (_ & _ & _ & Fm & _).
    assert (Ew : ds_w_size (hn s) = ds_w_size s /\ ds_hash_size (hn s) = ds_hash_size s
                 /\ ds_window (hn s) = ds_window s /\ ds_prev (hn s) = ds_prev s /\ ds_head (hn s) = ds_head s)
      by (unfold hn, ZdDeflInvGU.hs; destruct (hz s); unfold zb, sg; destruct s; repeat split).
    destruct Ew as (Ews & Ehs & Ewin & Epv & Ehd).
    rewrite Epbs, Elb in PZ. rewrite Epbs in qPbs. rewrite Ewb in WB. rewrite Ewin, Ews in WL. rewrite Epv, Ews in PL.
    rewrite Ehd, Ehs in HL. rewrite Epb, Elb in BL. rewrite Elb, Ehb in LB. rewrite Ehb in HB. rewrite Ews, Ewb in WS.
    rewrite Ehs, Ehb in HZ.
    rewrite Ep in qPp. rewrite Epo in qPo. rewrite Ep, Epo in qPop. rewrite Fm in qAo, qOut, qOl, qAd.
    rewrite Ewr in qWr. rewrite Elf in qLf. rewrite Elv in qLv. rewrite Est in qSt.
    pose proof (wrap64_range (tot0 + zlength (cs_out_rev (ds_strm s)))) as W64.
    assert (LBb : 1 <= ds_lit_bufsize s < 2 ^ 16).
    { rewrite LB. split; [apply (Z.pow_le_mono_r 2 0); lia | apply Z.pow_lt_mono_r; lia]. }
    assert (WSb : 512 <= ds_w_size s <= 32768).
    { rewrite WS. split; [apply (Z.pow_le_mono_r 2 9); lia | apply (Z.pow_le_mono_r 2 _ 15); lia]. }
    assert (HSb : 1 <= ds_hash_size s <= 65536).
    { rewrite HZ. split; [apply (Z.pow_le_mono_r 2 0); lia | apply (Z.pow_le_mono_r 2 _ 16); lia]. }
    split; [lia|]. split; [lia|]. split; [exact qPo|]. split; [lia|]. split; [exact qLv|]. split; [exact qSt|].
    split; [exact WB|]. split; [exact qWr|]. split; [exact qLf|]. split; [exact qAd|].
    split; [rewrite TO; exact W64|]. split; [lia|]. split; [lia|].
    split; [exact WL|]. split; [exact PL|]. split; [exact HL|]. split; [exact BL|].
    split; [exact LBb|]. split; [exact WSb | exact HSb].
  Qed.

  (** D6U's DWF at a run state *)
  Lemma DWF_DIGc : forall s, DIGc s -> DeflSlow6_1_free.DWF s.
  Proof.
    intros s Hs.
    destruct (run_facts s Hs) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AO & WL & PL & HL & BL & LB & WS & HS).
    constructor; assumption.
  Qed.

  (** the header case: dsafe6x and hpre, given bsafe_f at the state after the header pass *)
  Lemma hcase_DIGc : forall CS gzh s f, DIGc s -> 0 <= f <= 5 -> Defl6x_T0.hcase s ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 -> ds_wrap s = 2 ->
    (ds_status s = GZIP_STATE -> ds_pending s = 0) -> cs_next_in (ds_strm s) = 0 ->
    Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
    (forall Y, Defl6x_G.HX gzh s f = (Y, None) -> Defl6x_G.bsafe_f CS s f Y) ->
    Defl6x_G.dsafe6x CS gzh s f /\ Defl6x_T0.hpre gzh s f.
  Proof.
    intros CS gzh s f Hs F (HS & HG) AO AI W NP NI RK HD BS.
    pose proof Hs as (D & B & BB & HH & GZ).
    destruct (run_facts s Hs)
      as (EP & qPp & qPo & qPop & qLv & qSt & WB & qWr & qLf & qAd & qTo & qIl & qAo & _ & _ & _ & _ & LBb & _).
    pose proof (hstat_cases _ HS) as HS'.
    assert (G : ds_gzhead s <> 0).
    { destruct HS' as [E|E]; [exact (HG E)|].
      destruct HD as (_ & HB & _). apply HB. unfold hdr4 in E.
      destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; [left; exact X|].
      destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X'|X']; [right; left; exact X'|].
      destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X''|X'']; [right; right; left; exact X''|].
      destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [X3|X3]; [right; right; right; exact X3|].
      cbn in E. discriminate E. }
    assert (N666 : ds_status s <> 666).
    { destruct HS as [E|[E|[E|[E|E]]]]; rewrite E; discriminate. }
    split; [| exact (hpre_DIGc ws hs PBL ILEN OCAP tot0 HPBL gzh s f Hs ltac:(lia) HS' HD)].
    unfold Defl6x_G.dsafe6x. cbv zeta. rewrite <- EP.
    split.
    { unfold Defl6x_G.dlivex.
      split; [exact F|]. split; [exact HS|]. split; [exact AO|]. split; [exact AI|].
      split; [intros E; contradiction|]. split; [intros E; contradiction|].
      split; [split; [exact W | exact G]|].
      split; [exact qLv|]. split; [exact qSt|]. split; [exact WB|]. split; [exact qWr|].
      split; [lia|]. split; [exact NI | exact qAd]. }
    split.
    { intros P. assert (B8 : ds_bi_valid s < 8).
      { destruct HS' as [E|E]; [exfalso; exact (P (NP E)) | exact (proj1 (HH E))]. }
      pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) Hs) as H1.
      destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (set_last_flush s f) H1 ltac:(destruct s; exact P))
        as (Hx & _ & _ & Hst & Hai & Hao).
      pose proof (run_facts _ Hx) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AOx & _).
      unfold Defl6_M_free.X2, Defl6_M_free.X1. unfold Defl6_M_free.fp_pre6. cbv zeta.
      rewrite (Defl6x_2.tfb_id (set_last_flush s f))
        by (change (ds_bi_valid (set_last_flush s f)) with (ds_bi_valid s); lia).
      assert (E1 : ds_pending (set_last_flush s f) = ds_pending s /\ ds_pending_out (set_last_flush s f) = ds_pending_out s
                   /\ ds_strm (set_last_flush s f) = ds_strm s /\ ds_bi_valid (set_last_flush s f) = ds_bi_valid s
                   /\ ds_bi_buf (set_last_flush s f) = ds_bi_buf s /\ ds_status (set_last_flush s f) = ds_status s)
        by (destruct s; repeat split).
      destruct E1 as (E1p & E1o & E1m & E1b & E1bb & E1s).
      rewrite E1s in Hst. rewrite E1m in Hai, Hao.
      unfold SendModel.BINV. rewrite E1p, E1o, E1m, E1b, E1bb.
      split.
      - split; [split; [lia|]; split; [exact BB | lia]|].
        split; [lia|]. split; [lia|]. split; [exact qPo|]. split; [lia|]. split; [lia | exact qTo].
      - split; [lia|].
        split; [rewrite Hst; destruct HS as [E|[E|[E|[E|E]]]]; rewrite E;
                 unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia|].
        split; [exact Hst | exact Hai]. }
    split; [exact BS|].
    split; [lia|]. split; [exact RK | exact qIl].
  Qed.
End HC.
