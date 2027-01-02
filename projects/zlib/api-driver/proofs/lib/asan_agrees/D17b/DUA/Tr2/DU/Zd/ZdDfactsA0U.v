(*              (W4b part b,           ): DFACTS_GA's facts (ZdDeflW4A.dfactsGA) at SAFEG := DeflOblA.SAFEGA CSAFEA for a
   live call at gzhead 0, from the ASan representation r1 (srep_defA_hz with dsk_rdi). ZdDeflF0U.dfacts0_cov's road:
   - the twin is the normal twin ZdNormT.normT ds0; its ASan representation is ZdNormTA.srep_defA_at_normT, its DEQs
     ZdNormT.DEQs_normT;
   - MI (dwf, DI, HWI, DADLER2) is the input's dsk_rdi at gzhead 0, PBL from DI, BSL / IBV ZdRdiBsU.bslibv0_model;
   - every dfacts conjunct but SAFEG and DWF is ZdDeflFacts0U.dfacts0_nosafe (U's names are ZdRepA's by conversion);
   - SAFEGA CSAFEA at the run state is ZdSafeA0U.safegA_Y (safeA0_of, safe0_of's form), whose first conjunct is DWF.
   A live call: flush <= Z_BLOCK, out_cap <> 0, FINISH only at Z_FINISH with no input, no RANK error. Stored's SAFE is
   the Section hypothesis STA (ZdSafeA0U). Model level, image free. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflInvCore DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflOblA DeflInstA DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdDeflFacts0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdTwinDI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRdiBsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.DU.Zd Require ZdSafeA0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.DU.Zd Require ZdNormTA.
Import ListNotations.
Local Open Scope Z_scope.

Section L0.
  (** stored's SAFE at a level-0 drained BUSY state (ZdSafeStoredAU) *)
  Hypothesis STA : forall ws hs PBL ILEN OCAP tot0 f, 0 <= f <= 5 -> ILEN < 2 ^ 31 -> forall X,
    ZB ws hs PBL ILEN OCAP tot0 X -> ds_status X = BUSY_STATE -> ds_level X = 0 -> DStA6a_Y.DSTORED_SAFEA X f.

  (** ZdSafe0bU.safe0_of at SAFEGA CSAFEA: the run state of a DI state at gzhead 0 and a live call *)
  Theorem safeA0_of : forall (s0 : deflate_state) (zc : ZCall) (f : Z) (gzh : gz_header),
    DI s0 -> zcall_ok zc -> DeflInvCore.DADLER2 (ds_wrap s0) (zs_adler (zc_strm zc)) -> 512 <= ds_lit_bufsize s0 * 4 ->
    0 <= f <= 5 -> 0 < zc_avail_out zc < 2 ^ 31 -> zlength (zc_input zc) < 2 ^ 31 ->
    (ds_status s0 = FINISH_STATE -> f = Z_FINISH /\ zc_input zc = []) ->
    Defl6h_M.rank_err (set_strm s0 (cstrm_of_call zc)) f = false ->
    DeflOblA.SAFEGA DeflInstA.CSAFEA gzh (set_strm s0 (cstrm_of_call zc)) f.
  Proof.
    intros s0 zc f gzh DI0 ZC AD HP Hf AOc ILc F6 RK.
    pose proof (dcore_entry (ds_w_size s0) (ds_hash_size s0) (ds_lit_bufsize s0 * 4) (zlength (zc_input zc))
                  (zc_avail_out zc) (zs_total_out (zc_strm zc)) s0 zc DI0 ZC AD eq_refl eq_refl eq_refl eq_refl eq_refl
                  eq_refl) as D.
    apply (ZdSafeA0U.safegA_Y _ _ _ _ _ _ HP (proj2 AOc) f Hf (STA _ _ _ _ _ _ f Hf ILc) _ D); unfold cstrm_of_call;
      cbn [ds_strm ds_status ds_pending set_strm cs_avail_out cs_avail_in cs_next_in].
    - lia.
    - exact ILc.
    - reflexivity.
    - intros E. destruct (F6 E) as [F4 EI]. split; [exact F4|]. rewrite EI. reflexivity.
    - exact RK.
  Qed.

  Theorem dfactsGA_live0 : forall za zf hdr (m : word -> option byte) L HA pv (z : zstrm) ds ds0 S p gh
      (gzh : gz_header) (inb : list Z) out_cap flush,
    ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> ZdDeqU.DEQs ds ds0 ->
    ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds0 S p gh ->
    DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_BLOCK ->
    (* the live call *)
    out_cap <> 0 -> (ds_status ds = FINISH_STATE -> flush = Z_FINISH /\ inb = []) ->
    Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = false ->
    exists ds' : deflate_state, ZdDeqU.DEQs ds ds' /\ ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds' S p gh
      /\ ZdDeflW4A.dfactsGA (DeflOblA.SAFEGA DeflInstA.CSAFEA) gzh gh ds ds' (mkZCall inb out_cap z) flush.
  Proof.
    intros za zf hdr m L HA pv z ds ds0 S p gh gzh inb out_cap flush SR DQ SA HD G BYR IL OC FL OA F6 RK.
    pose proof SR as (_ & _ & _ & _ & LG & _ & RD).
    pose proof RD as (DW & D0 & _ & HW & AD & _).
    pose proof (D0 G) as DI0.
    pose proof (ZdRdiDefl0U.pbl_DI ds DI0) as HP.
    pose proof SA as (ZS & _). destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
    destruct LG as (_ & _ & _ & _ & HB).
    destruct (ZdRdiBsU.bslibv0_model gzh ds z inb out_cap flush RD
                (fun X => HB ltac:(destruct X as [X|X]; [left | right; left]; exact X)) TI TO DT G BYR IL OC
                ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *; lia)) as (BSL & IBV).
    destruct (ZdDeflF0U.DI_fc_ranges ds DI0) as (WS & RL & RDr & RB & RMS & RPM).
    pose proof (ZdNormT.DEQs_normT ds ds0 DQ WS RL RDr RB RMS RPM) as DQ2.
    pose proof (ZdNormTA.srep_defA_at_normT za zf hdr m L HA pv z ds0 S p gh SA) as SA2.
    set (ds2 := ZdNormT.normT ds0) in DQ2, SA2 |- *.
    exists ds2. split; [exact DQ2|]. split; [exact SA2|].
    pose proof (ZdTwinU.DEQs_core ds ds2 DQ2) as CORE.
    destruct (ZdDeflF0U.core_fields ds ds2 CORE) as (Est & Ewr & Epd & Elb & Egz).
    assert (G2 : ds_gzhead ds2 = 0) by (rewrite Egz; exact G).
    assert (GH : gh = 0).
    { pose proof SA2 as (_ & _ & _ & _ & _ & GZ & _). unfold ZRepA.gzh_addrA in GZ.
      rewrite G2 in GZ. cbn in GZ. exact GZ. }
    assert (ZC : zcall_ok (mkZCall inb out_cap z)).
    { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
      split; [lia|]. split; [lia | exact BYR]. }
    destruct HD as (_ & HR & _).
    assert (NS : forall st, (st = EXTRA_STATE \/ st = NAME_STATE \/ st = COMMENT_STATE \/ st = HCRC_STATE) ->
                   ds_status ds <> st).
    { intros st Hst E. subst st. exact (HR Hst G). }
    pose proof (ZdDeflFacts0U.dfacts0_nosafe gzh ds ds2 (mkZCall inb out_cap z) flush G
                  (NS _ (or_introl eq_refl)) (NS _ (or_intror (or_introl eq_refl)))
                  (NS _ (or_intror (or_intror (or_introl eq_refl)))) (NS _ (or_intror (or_intror (or_intror eq_refl))))
                  DQ2 (DW G) DI0 HW HP ZC ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK in *; lia) AD BSL IBV) as NOS.
    assert (SG : DeflOblA.SAFEGA DeflInstA.CSAFEA gzh
                   (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) flush).
    { replace (set_gzhead ds2 gh) with ds2 by (rewrite GH, <- G2; symmetry; apply ZdDeflF0U.set_gzhead_same).
      apply safeA0_of.
      - apply (ZdTwinDI.DI_twin ds ds2 DI0 (proj1 DQ2)).
        + pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BY & _). exact (ZdNormT.cty_normT ds0 BY).
        + exact (ZdNormT.normT_ms_range ds0).
        + exact (ZdNormT.normT_pm_range ds0).
      - exact ZC.
      - rewrite Ewr. exact AD.
      - rewrite Elb. exact HP.
      - unfold Z_NO_FLUSH, Z_BLOCK in *. lia.
      - cbn [zc_avail_out]. lia.
      - cbn [zc_input]. exact IL.
      - cbn [zc_input]. rewrite Est. exact F6.
      - rewrite (ZdDeflF0U.rank_err_core ds ds2 _ flush CORE). exact RK. }
    unfold ZdDeflW4A.dfactsGA. split; [exact SG|]. split; [exact (proj1 SG)|]. exact NOS.
  Qed.
End L0.
