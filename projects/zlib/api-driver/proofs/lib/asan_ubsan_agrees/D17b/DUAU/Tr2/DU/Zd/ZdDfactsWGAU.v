(*            (shared C5               , rules                ):                                   ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  10 border Require(s) re-pointed at the twin's D17b/ texts, 22 line(s) changed; nothing else differs *)
(*                    the BOTH edition of                      (the      tree's bytes): the path twin, and by hand
   the HOME of one name: `CSAFEA` is Both.D6A.DeflSafeDefsA's (            's        of         re-homed out of
   DeflInstA; written by its whole path). Every laid both statement it cites is the template's words.
   The template's header follows. *)
(*              (W4b part c on SAFEW,           ): the header form's per-call model facts (ZdDeflW4A.dfactsGA) at
   SAFEG := DeflTopWA.SAFEW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Both.D6A.DeflSafeDefsA.CSAFEA, with a header record (gzhead <> 0), for EVERY call with output room.
   - [livew_DIGc]: LIVEW (the facts deflate()'s front reads) from        's run-state invariant DIGc, with no
     live-call premise: the entry flush's fp_pre6 as unit-d's NH_core (non-header states: through hn, the bits cleared
     in the overhang) and        's hcase_DIGc3 (header states: fewer than 8 bits) derive it;
   - [dfactsGA_WG]: ZdDfactsAGU.dfactsGA_liveG at SAFEW (generated from it by                 ): SAFEGA is needed only
     when deflate()'s front goes on, and then ZdSafeWAU.front_live gives the live facts SAFEGA_of_bse3 / NHA take
     (FINISH only at Z_FINISH with no input, no RANK error, G3); DWF from DIGc (ZdDeflSafeG2U.DWF_DIGc). Stored's SAFE
     is ZdSafeStoredAU.sta, its gzhead transfer ZdGzkStoredAU.dstored_safeA_gz. Model level. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflOblA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflSafeDefsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeGU.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflSplitGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFrG3U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdSafeGAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdNormTA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdSafeStoredAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdGzkStoredAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.DU.Zd Require ZdSafeWAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflSafeG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflNhU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG9U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdSafe0aU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG2U ZdDeflInvG8U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateEnd1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflTopWA.
Import ListNotations.
Local Open Scope Z_scope.

(** * LIVEW from DIGc *)
Section FR.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Hypothesis HOCAP : OCAP < 2 ^ 31.
  Local Notation DIGc := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeflInvG7U.DIGc ws hs PBL ILEN OCAP tot0).

  Lemma livew_DIGc : forall s f, DIGc s -> 0 <= f <= 5 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_next_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflTopWA.LIVEW s f.
  Proof using HOCAP HPBL.
    intros s f Hs F AO AI NI.
    pose proof Hs as (D & B & BB & HH & GZ).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflSafeG2U.run_facts ws hs PBL ILEN OCAP tot0 HPBL s Hs)
      as (EP & qPp & qPo & qPop & qLv & qSt & WB & qWr & qLf & qAd & qTo & qIl & qAo & _ & _ & _ & _ & LBb & _).
    pose proof (proj1 (deflateStateCheck_ok s) (ZdDeflInvG9U.DIGc_check ws hs PBL ILEN OCAP tot0 s Hs)) as ST.
    unfold dstatus_ok in ST.
    pose proof (dcore_basics _ _ _ _ _ _ HPBL _ D) as (_ & P17 & _).
    unfold DeflTopWA.LIVEW.
    split; [unfold DflA6a_2.dstat_anyA; lia|].
    split; [exact AO|]. split; [lia|]. split; [lia|]. split; [exact NI|]. split; [lia|]. split; [exact qIl|].
    intros P.
    pose proof (DIGc_last_flush ws hs PBL ILEN OCAP tot0 s f ltac:(lia) Hs) as H1.
    pose proof (ZdSafe0aU.slf_keeps s f) as (K1s & K1p & K1po & K1st & _).
    assert (P1 : ds_pending (set_last_flush s f) <> 0) by (rewrite K1p; exact P).
    destruct (DIGc_flush ws hs PBL ILEN OCAP tot0 HPBL (set_last_flush s f) H1 P1) as (H2 & _ & _ & S2 & A2 & O2).
    cbv zeta in H2, S2, A2, O2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflSafeG2U.run_facts ws hs PBL ILEN OCAP tot0 HPBL _ H2)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AOx & _).
    rewrite K1st in A2, O2. rewrite K1s in S2.
    rewrite <- EP.
    split.
    { destruct (hdr4 (ds_status s)) eqn:H4.
      - (* a header state: fewer than 8 bits held, so the flush of bits is the identity (hcase_DIGc3) *)
        assert (B8 : ds_bi_valid s < 8) by exact (proj1 (HH eq_refl)).
        unfold Defl6_M_free.fp_pre6. cbv zeta.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6x_2.tfb_id (set_last_flush s f))
          by (change (ds_bi_valid (set_last_flush s f)) with (ds_bi_valid s); lia).
        assert (E1 : ds_pending (set_last_flush s f) = ds_pending s
                     /\ ds_pending_out (set_last_flush s f) = ds_pending_out s
                     /\ ds_strm (set_last_flush s f) = ds_strm s /\ ds_bi_valid (set_last_flush s f) = ds_bi_valid s
                     /\ ds_bi_buf (set_last_flush s f) = ds_bi_buf s)
          by (destruct s; repeat split).
        destruct E1 as (E1p & E1o & E1m & E1b & E1bb).
        unfold SendModel.BINV. rewrite E1p, E1o, E1m, E1b, E1bb.
        split; [split; [lia|]; split; [exact BB | lia]|].
        split; [lia|]. split; [lia|]. split; [exact qPo|]. split; [lia|]. split; [lia | exact qTo].
      - (* not a header state: through hn, the bits cleared in the overhang (NH_core) *)
        change (set_last_flush s f) with (X1 s f) in H1 |- *.
        assert (H41 : hdr4 (ds_status (X1 s f)) = false) by (unfold X1; rewrite K1s; exact H4).
        pose proof H1 as (D1 & B1 & BB1 & _). rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflNhU.hn_nh _ H41) in D1.
        assert (FPh : forall Y, dcore ws hs PBL ILEN OCAP tot0 Y -> Defl6_M_free.fp_pre6 PBL Y)
          by (intros Y DYc; exact (ZdSafe0aU.fp_pre6_of_ok PBL OCAP Y HOCAP ltac:(lia)
                                     (dcore_fp_ok _ _ _ _ _ _ HPBL Y DYc))).
        destruct (hz (X1 s f)) eqn:Z1.
        + pose proof (hz_bits ws hs PBL ILEN OCAP tot0 _ H1 Z1) as B8.
          apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflNhU.fp_pre6_unzb PBL (X1 s f) ltac:(lia) BB1).
          apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflNhU.fp_pre6_gz PBL (zb (X1 s f)) 0). rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflNhU.zb_gz. exact (FPh _ D1).
        + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflNhU.fp_pre6_gz PBL (X1 s f) 0 (FPh _ D1)). }
    split; [lia|]. split; [rewrite S2; lia|]. exact A2.
  Qed.
End FR.

  Theorem dfactsGA_WG : forall za zf hdr (m : word -> option byte) L HA pv (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) ds ds0 S p gh
      (gzh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) (inb : list Z) out_cap flush,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqU.DEQs ds ds0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds0 S p gh ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateHdrpDef.HDRP gzh ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeflInvG3U.bytes (match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_extra gzh with Some l => l | None => [] end) ->
    Forall (fun b => 0 <= b < 256) inb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_NO_FLUSH <= flush <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BLOCK ->
    (* the live call *)
    out_cap <> 0 ->
    exists ds' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdDeqU.DEQs ds ds' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds' S p gh
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflW4A.dfactsGA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflTopWA.SAFEW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA) gzh gh ds ds' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall inb out_cap z) flush.
  Proof.
    intros za zf hdr m L HA pv z ds ds0 S p gh gzh inb out_cap flush SR DQ SA HD G BY BYR IL OC FL OA.
    pose proof SR as (_ & _ & _ & _ & _ & _ & RD).
    pose proof RD as (_ & _ & DGc & HW & AD & _).
    destruct (DGc G) as (DG & W & _).
    assert (HP : 512 <= ds_lit_bufsize ds * 4).
    { pose proof (ZdRdiDefl0U.pbl_DI _ (proj1 DG)) as P. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiDeflU.lbs_hn in P. exact P. }
    pose proof DG as (DIh & _).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflF0U.DI_fc_ranges (hn ds) DIh) as (WS & RL & RDr & RB & RMS & RPM).
    destruct (ZdDeflSplitGU.hn_fields ds) as (Ew & El & Ed & Eb & Em & Ep).
    rewrite Ew in WS. rewrite El in RL. rewrite Ed in RDr. rewrite Eb in RB. rewrite Em in RMS. rewrite Ep in RPM.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdNormT.DEQs_normT ds ds0 DQ WS RL RDr RB RMS RPM) as DQ2.
    pose proof (ZdNormTA.srep_defA_at_normT za zf hdr m L HA pv z ds0 S p gh SA) as SA2.
    assert (CT2 : cty (zin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdNormT.normT ds0))).
    { pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BYs & _). exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdNormT.cty_normT ds0 BYs). }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdNormT.normT_ms_range ds0) as MS2. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdNormT.normT_pm_range ds0) as PM2.
    revert DQ2 SA2 CT2 MS2 PM2. generalize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdNormT.normT ds0). intros ds2 DQ2 SA2 CT2 MS2 PM2.
    exists ds2. split; [exact DQ2|]. split; [exact SA2|].
    pose proof SA2 as (ZS & _ & _ & _ & _ & GA & _).
    destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
    assert (ZC : zcall_ok (mkZCall inb out_cap z)).
    { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
      split; [lia|]. split; [lia | exact BYR]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflFactsGU.dfactsG_nosafe gzh ds ds2 (mkZCall inb out_cap z) flush DQ2 HW HP DG G W ZC AD
                  ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK in *; lia) BY HD) as NOS.
    pose proof DQ2 as (DR2 & _).
    pose proof DR2 as (CORE & _). unfold dcoreq in CORE.
    assert (ECORE : ds_status ds2 = ds_status ds /\ ds_wrap ds2 = ds_wrap ds /\ ds_pending ds2 = ds_pending ds /\ ds_gzhead ds2 = ds_gzhead ds /\ ds_lit_bufsize ds2 = ds_lit_bufsize ds)
      by (injection CORE; intros; repeat split; congruence).
    destruct ECORE as (Es & Ewr & Epd & Eg & Elb).
    assert (Ggh : gh <> 0).
    { unfold ZRepA.gzh_addrA in GA. rewrite Eg in GA. rewrite (proj2 (Z.eqb_neq _ _) G) in GA.
      destruct GA as (_ & _ & GR). lia. }
    pose proof (DIG_gz ds2 gh (DIG_twin ds ds2 DG DR2 CT2 MS2 PM2)) as DG2.
    assert (AD2 : DADLER2 (ds_wrap (set_gzhead ds2 gh)) (zs_adler (zc_strm (mkZCall inb out_cap z)))).
    { change (ds_wrap (set_gzhead ds2 gh)) with (ds_wrap ds2). rewrite Ewr. exact AD. }
    pose proof (DIG_entry (set_gzhead ds2 gh) (mkZCall inb out_cap z) DG2 ZC AD2) as Hc.
    assert (HP2 : 512 <= ds_lit_bufsize (set_gzhead ds2 gh) * 4).
    { change (ds_lit_bufsize (set_gzhead ds2 gh)) with (ds_lit_bufsize ds2). rewrite Elb. exact HP. }
    assert (OC31 : zc_avail_out (mkZCall inb out_cap z) < 2 ^ 31) by (cbn [zc_avail_out]; lia).
    assert (Xao : cs_avail_out (ds_strm (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z)))) = out_cap)
      by (unfold cstrm_of_call; destruct ds2; reflexivity).
    assert (F5 : 0 <= flush <= 5) by (clear - FL; unfold Z_NO_FLUSH, Z_BLOCK in *; lia).
    assert (WR : ds_status (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) <> FINISH_STATE ->
                 ds_wrap (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) = 2).
    { change (ds_status (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_status ds2).
      change (ds_wrap (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_wrap ds2).
      rewrite Es, Ewr. exact W. }
    pose proof (ZdSafeGAU.BSEA_of ZdSafeStoredAU.sta (ZdGzkStoredAU.dstored_safeA_gz 0)
                  (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) flush F5) as BSA.
    (* r (SAFEW): LIVEW at the run state, any call with output room; SAFEGA only when the front goes on *)
    assert (LW : DeflTopWA.LIVEW (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) flush).
    { apply (livew_DIGc _ _ _ _ _ _ HP2 OC31 _ flush Hc F5).
      - cbn. lia.
      - cbn. unfold zlength in *. lia.
      - reflexivity. }
    assert (SG : DeflTopWA.SAFEW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflSafeDefsA.CSAFEA gzh
                   (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) flush).
    { split; [exact LW|].
      intros X EF. destruct (ZdSafeWAU.front_live _ flush X LW EF) as (F666 & RK2 & G3Y).
      apply (ZdSafeGAU.SAFEGA_of_bse3 _ _ _ _ _ _ HP2 OC31 gzh _ flush BY Hc F5).
      - cbn [zc_input]. exact IL.
      - cbn. lia.
      - cbn. unfold zlength in *. lia.
      - exact WR.
      - intros _. exact G3Y.
      - reflexivity.
      - exact RK2.
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflFactsG2U.HDRP_twin gzh ds ds2 gh _ DQ2 HD Ggh).
      - exact BSA.
      - intros NHC.
        apply (ZdSafeGAU.NHA ZdSafeStoredAU.sta _ _ _ _ _ _ HP2 OC31 _ flush Hc F5).
        + cbn [zc_input]. exact IL.
        + cbn. lia.
        + cbn. unfold zlength in *. lia.
        + reflexivity.
        + exact WR.
        + exact F666.
        + exact RK2.
        + exact BSA.
        + exact NHC. }
    unfold ZdDeflW4A.dfactsGA. split; [exact SG|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeflSafeG2U.DWF_DIGc _ _ _ _ _ _ HP2 _ Hc)|]. exact NOS.
  Qed.
