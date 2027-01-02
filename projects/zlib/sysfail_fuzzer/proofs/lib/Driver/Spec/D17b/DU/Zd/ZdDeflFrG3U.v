(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflateDeq DeflInvCore DeflateHpk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef DeflateDeqLz SendModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG8U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG12U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflResGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeG2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeG4U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflSafeG5U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeG6U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflFactsGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflFactsG2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflNhU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Defl6_M_free DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6x_2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6x_G.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6x_T0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6g_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6u_E8M.
Import ListNotations.

Local Open Scope Z_scope.

Section FR.

  Variables (ws hs PBL ILEN OCAP tot0 : Z).

  Hypothesis HPBL : 512 <= PBL.

  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  Lemma hcase_DIGc3 : forall CS gzh s f, DIGc s -> 0 <= f <= 5 -> Defl6x_T0.hcase s ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 -> ds_wrap s = 2 ->
    cs_next_in (ds_strm s) = 0 ->
    Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
    (forall Y, Defl6x_G.HX gzh s f = (Y, None) -> Defl6x_G.bsafe_f CS s f Y) ->
    Defl6x_G.dsafe6x CS gzh s f /\ Defl6x_T0.hpre gzh s f.
  Proof.
    intros CS gzh s f Hs F (HS & HG) AO AI W NI RK HD BS.
    pose proof Hs as (D & B & BB & HH & GZ).
    destruct (run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs)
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
      { destruct HS' as [E|E]; [exact (GZ E) | exact (proj1 (HH E))]. }
      pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) Hs) as H1.
      destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (set_last_flush s f) H1 ltac:(destruct s; exact P))
        as (Hx & _ & _ & Hst & Hai & Hao).
      pose proof (run_facts ws hs PBL ILEN OCAP tot0 HPBL _ Hx) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AOx & _).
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

  Lemma HX_cases3 : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> -2 <= f <= 5 -> Defl6x_T0.hcase s -> ds_wrap s = 2 -> ds_gzhead s <> 0 ->
    (ds_status s = GZIP_STATE -> Defl6_M_free.G3 s f) ->
    forall Y, Defl6x_G.HX gzh s f = (Y, None) ->
    DIGc Y /\ ds_status Y = BUSY_STATE /\ ds_pending Y = 0 /\ ds_pending_out Y = 0
    /\ dcore ws hs PBL ILEN OCAP tot0 (set_gzhead Y 0).
  Proof.
    intros gzh s f BY Hs F Hc W G NG Y E.
    destruct (Z.eq_dec (ds_pending (Defl6_M_free.X3 s f)) 0) as [P|P].
    - exact (HX_entry ws hs PBL ILEN OCAP tot0 HPBL gzh s f BY Hs F Hc W G P Y E).
    - exfalso. pose proof Hc as (HS & _).
      destruct (hstat_cases _ HS) as [Gz|H4].
      + apply P.
        assert (H4 : hdr4 (ds_status s) = false) by (rewrite Gz; reflexivity).
        exact (proj1 (proj2 (ZdDeflNhU.X3_dc ws hs PBL ILEN OCAP tot0 HPBL s f Hs F (NG Gz) H4))).
      + destruct (X3_NR ws hs PBL ILEN OCAP tot0 HPBL s f Hs H4 P) as (N & Sx).
        assert (S5 : ds_status (Defl6_M_free.X3 s f) = EXTRA_STATE \/ hstat3 (ds_status (Defl6_M_free.X3 s f))).
        { rewrite Sx. unfold hdr4 in H4. unfold hstat3.
          destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; [left; exact X|].
          destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X'|X']; [right; left; exact X'|].
          destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X''|X'']; [right; right; left; exact X''|].
          destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [X3|X3]; [right; right; right; exact X3|].
          cbn in H4. discriminate H4. }
        apply (hdr_some gzh _ N S5). unfold Defl6x_G.HX in E. rewrite E. reflexivity.
  Qed.

  Lemma G3_room : forall s f, DIGc s -> ds_status s = GZIP_STATE ->
    (ds_pending s <> 0 -> ds_pending s < cs_avail_out (ds_strm s)) -> Defl6_M_free.G3 s f.
  Proof.
    intros s f Hs Gz R P. pose proof Hs as (D & B & BB & HH & GZ).
    destruct (run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs)
      as (EP & qPp & qPo & qPop & _ & _ & _ & _ & _ & _ & _ & _ & qAo & _ & _ & _ & _ & qLb & _).
    unfold Defl6_M_free.X3, Defl6_M_free.X2, Defl6_M_free.X1.
    rewrite (proj2 (Z.eqb_neq _ _) P). cbv beta iota.
    assert (E1 : ds_pending (set_last_flush s f) = ds_pending s /\ ds_bi_valid (set_last_flush s f) = ds_bi_valid s
                 /\ ds_strm (set_last_flush s f) = ds_strm s) by (destruct s; repeat split).
    destruct E1 as (Ep & Eb & Em).
    pose proof (ZdDeqEarlyU.flush_pending_counts (set_last_flush s f) ltac:(rewrite Eb; lia) ltac:(rewrite Ep; lia)
                  ltac:(rewrite Em; lia) ltac:(rewrite Ep; lia)) as (_ & F2 & _).
    assert (BB0 : ZArmsD.dslp_bit_bytes (ds_bi_valid (set_last_flush s f)) = 0).
    { rewrite Eb. pose proof (GZ Gz) as B8. unfold ZArmsD.dslp_bit_bytes.
      destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia|].
      destruct (Z.leb_spec 8 (ds_bi_valid s)); [lia | reflexivity]. }
    rewrite BB0, Ep, Em in F2. specialize (R P). lia.
  Qed.

End FR.
