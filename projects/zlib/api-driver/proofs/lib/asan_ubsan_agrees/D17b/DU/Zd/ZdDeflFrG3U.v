(*              (Part D, Z1b,           ): finding 4's GZIP clause in FG, cut from the state premise
   `status = GZIP -> pending = 0` (false after a deflatePrime at GZIP_STATE) to the call premise
   `status = GZIP -> G3 s f` (the entry flush leaves nothing pending), with        's word (                      item 3).
   NEW variants of        's ZdDeflSafeG2U.hcase_DIGc (the clause is not needed there: DIGc carries
   `GZIP -> bi_valid < 8`), ZdDeflSafeG3U.SAFEG6x_of, ZdDeflSafeG6U.HX_cases (past G3, X3 has nothing pending: unit-d's
   X3_dc), ZdDeflSafeG7U.SAFEG6x_of_bse and ZdDeflFactsG2U.dfactsG_of (the call premise read at the model state: at
   GZIP_STATE the output room exceeds the pending bytes, G3_room). The calls G3 leaves out (GZIP_STATE with a record,
   pending bytes, less output room than them) take the front's Z_OK return; SAFEG6x still asks bsafe_f at every HX
   result there (Defl6x_G.dsafe6x has no G3 guard), so they need their own run (                   item 3). *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflateDeq DeflInvCore DeflateHpk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqLz SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG8U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG4U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflSafeG5U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeG6U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflFactsGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflSafeG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflNhU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_M_free DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflInst6x.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation CS6x := (Defl6g_M.strat_safe DeflInst6x.STS6x DeflInst6x.FAS6x DeflInst6x.SLS6x DeflInst6x.HUS6x
                                            DeflInst6x.RLS6x).

Section FR.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation DIGc := (DIGc ws hs PBL ILEN OCAP tot0).

  (**        's hcase_DIGc with no finding-4 premise: at GZIP_STATE the held bits are DIGc's own *)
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

  (**        's SAFEG6x_of with no finding-4 premise, generic in the block SAFE's slots as the instance fixes them *)
  Theorem SAFEG6x_of3 : forall gzh s f, DIGc s -> 0 <= f <= 5 ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 ->
    (ds_status s <> FINISH_STATE -> ds_wrap s = 2) ->
    cs_next_in (ds_strm s) = 0 -> Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
    (Defl6x_T0.hcase s -> forall Y, Defl6x_G.HX gzh s f = (Y, None) -> Defl6x_G.bsafe_f CS6x s f Y) ->
    (~ Defl6x_T0.hcase s -> Defl6u_E8M.dsafe6uh CS6x s f) ->
    DeflInst6x.SAFEG6x gzh s f.
  Proof.
    intros gzh s f Hs F AO AI W NI RK HD BS NH.
    unfold DeflInst6x.SAFEG6x, Defl6x_T.SAFEGx.
    split; [exact (DWF_DIGc ws hs PBL ILEN OCAP tot0 HPBL s Hs)|].
    split; [| exact NH].
    intros Hc. pose proof Hc as (HS & _).
    assert (W2 : ds_wrap s = 2).
    { apply W. destruct HS as [E|[E|[E|[E|E]]]]; rewrite E; discriminate. }
    exact (hcase_DIGc3 CS6x gzh s f Hs F Hc AO AI W2 NI RK HD (BS Hc)).
  Qed.

  (**        's HX_cases with G3 at GZIP_STATE in place of `pending = 0` *)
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

  (** G3 at GZIP_STATE from the call's output room: the held bits are fewer than 8, so the flush writes min(room,
      pending) bytes *)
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

  (**        's SAFEG6x_of_bse with G3 at GZIP_STATE in place of `pending = 0` *)
  Theorem SAFEG6x_of_bse3 : forall gzh s f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    DIGc s -> 0 <= f <= 5 -> ILEN < 2 ^ 31 -> OCAP < 2 ^ 31 ->
    0 < cs_avail_out (ds_strm s) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 31 ->
    (ds_status s <> FINISH_STATE -> ds_wrap s = 2) -> (ds_status s = GZIP_STATE -> Defl6_M_free.G3 s f) ->
    cs_next_in (ds_strm s) = 0 -> Defl6h_M.rank_err s f = false -> DeflateHdrpDef.HDRP gzh s ->
    ZdDeflSafeG7U.BSE s f -> (~ Defl6x_T0.hcase s -> Defl6u_E8M.dsafe6uh CS6x s f) ->
    DeflInst6x.SAFEG6x gzh s f.
  Proof.
    intros gzh s f BY Hs F IL OC AO AI W NG NI RK HD BS NH.
    destruct (run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (EP & _).
    apply (SAFEG6x_of3 gzh s f Hs F AO AI W NI RK HD); [| exact NH].
    intros Hc Y E. pose proof Hc as (HS & HG).
    assert (W2 : ds_wrap s = 2).
    { apply W. destruct HS as [E'|[E'|[E'|[E'|E']]]]; rewrite E'; discriminate. }
    assert (G : ds_gzhead s <> 0).
    { destruct (hstat_cases _ HS) as [Gz|H4]; [exact (HG Gz)|].
      destruct HD as (_ & HB & _). apply HB. unfold hdr4 in H4.
      destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; [left; exact X|].
      destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X'|X']; [right; left; exact X'|].
      destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X''|X'']; [right; right; left; exact X''|].
      destruct (Z.eqb_spec (ds_status s) HCRC_STATE) as [X3|X3]; [right; right; right; exact X3|].
      cbn in H4. discriminate H4. }
    destruct (HX_cases3 gzh s f BY Hs ltac:(lia) Hc W2 G NG Y E) as (HY & SY & PY & PoY & DY).
    exact (BS ws hs PBL ILEN OCAP tot0 Y HPBL EP IL OC HY SY PY PoY DY).
  Qed.
End FR.

(**        's dfactsG_of with the GZIP clause as a call premise: at GZIP_STATE the output room exceeds the pending bytes *)
Theorem dfactsG_of3 : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh gzh (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  cty (zin ds') -> 0 <= ds_match_start ds' < 2 ^ 32 -> 0 <= ds_prev_match ds' < 2 ^ 32 ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  (* MIG *)
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  (* the D6U walk's call exclusions (early returns, RANK) and the front's return at GZIP_STATE *)
  flush <= Z_BLOCK -> out_cap <> 0 ->
  Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = false ->
  (ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap) ->
  (* BSE / NH at the twin's run state *)
  ZdDeflSafeG7U.BSE (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ->
  (~ Defl6x_T0.hcase (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) ->
     Defl6u_E8M.dsafe6uh CS6x (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush) ->
  ZdDeflTopU.dfacts DeflInst6x.SAFEG6x gzh ds ds' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA CT MS PM BYR IL OC FL HD G DG W HW HP AD BY
    F5 O0 RK NG BS NH.
  apply (dfactsG_of_s _ m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR ltac:(lia) ltac:(lia) FL HD G
           DG W HW HP AD BY).
  pose proof DQ as (DR & _).
  pose proof DR as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status ds' = ds_status ds) by (injection CORE; intros; congruence).
  assert (Ew : ds_wrap ds' = ds_wrap ds) by (injection CORE; intros; congruence).
  assert (Ep : ds_pending ds' = ds_pending ds) by (injection CORE; intros; congruence).
  assert (Eg : ds_gzhead ds' = ds_gzhead ds) by (injection CORE; intros; congruence).
  assert (El : ds_lit_bufsize ds' = ds_lit_bufsize ds) by (injection CORE; intros; congruence).
  pose proof SA as (ZS & _ & _ & _ & _ & GA & _).
  assert (Ggh : gh <> 0).
  { unfold gzh_addr in GA. rewrite Eg in GA. rewrite (proj2 (Z.eqb_neq _ _) G) in GA. lia. }
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [lia|]. split; [lia | exact BYR]. }
  pose proof (DIG_gz ds' gh (DIG_twin ds ds' DG DR CT MS PM)) as DG2.
  assert (AD2 : DADLER2 (ds_wrap (set_gzhead ds' gh)) (zs_adler (zc_strm (mkZCall inb out_cap z)))).
  { change (ds_wrap (set_gzhead ds' gh)) with (ds_wrap ds'). rewrite Ew. exact AD. }
  pose proof (DIG_entry (set_gzhead ds' gh) (mkZCall inb out_cap z) DG2 ZC AD2) as Hc.
  assert (HP2 : 512 <= ds_lit_bufsize (set_gzhead ds' gh) * 4).
  { change (ds_lit_bufsize (set_gzhead ds' gh)) with (ds_lit_bufsize ds'). rewrite El. exact HP. }
  assert (Xao : cs_avail_out (ds_strm (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) = out_cap)
    by (unfold cstrm_of_call; destruct ds'; reflexivity).
  apply (SAFEG6x_of_bse3 _ _ _ _ _ _ HP2 gzh _ flush BY Hc).
  - unfold Z_NO_FLUSH, Z_TREES, Z_BLOCK in FL, F5. lia.
  - cbn [zc_input]. exact IL.
  - cbn [zc_avail_out]. lia.
  - cbn. lia.
  - cbn. unfold zlength in *. lia.
  - change (ds_status (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_status ds').
    change (ds_wrap (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_wrap ds').
    rewrite Es, Ew. exact W.
  - intros Gz. apply (G3_room _ _ _ _ _ _ HP2 _ flush Hc Gz).
    change (ds_status (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_status ds') in Gz.
    change (ds_pending (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_pending ds').
    rewrite Xao, Ep. rewrite Es in Gz. exact (NG Gz).
  - reflexivity.
  - rewrite (ZdDeflFactsG2U.rank_twin ds ds' gh _ flush DR). exact RK.
  - exact (ZdDeflFactsG2U.HDRP_twin gzh ds ds' gh _ DQ HD Ggh).
  - exact BS.
  - exact NH.
Qed.
