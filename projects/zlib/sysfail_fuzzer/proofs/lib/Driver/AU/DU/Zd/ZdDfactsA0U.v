(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflateDeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflOblA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflSafeDefsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_YW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflFacts0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinDI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DU.Zd Require ZdSafeA0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DU.Zd Require ZdNormTA.
Import ListNotations.
Local Open Scope Z_scope.

Section L0.
   
  Hypothesis STA : forall ws hs PBL ILEN OCAP tot0 f, 0 <= f <= 5 -> ILEN < 2 ^ 31 -> forall X,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status X = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.BUSY_STATE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_level X = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA X f.

   
  Theorem safeA0_of : forall (s0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state) (zc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.ZCall) (f : Z) (gzh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateInv.DI s0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflateRel.zcall_ok zc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInvCore.DADLER2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap s0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zs_adler (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm zc)) -> 512 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_lit_bufsize s0 * 4 ->
    0 <= f <= 5 -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_avail_out zc < 2 ^ 31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_input zc) < 2 ^ 31 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status s0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.FINISH_STATE -> f = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_FINISH /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_input zc = []) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U.Defl6h_M.rank_err (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_strm s0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cstrm_of_call zc)) f = false ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflOblA.SAFEGA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA gzh (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_strm s0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cstrm_of_call zc)) f.
  Proof using STA.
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

  Theorem dfactsGA_live0 : forall za zf hdr (m : word -> option byte) L HA pv (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) ds ds0 S p gh
      (gzh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header) (inb : list Z) out_cap flush,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds0 S p gh ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateHdrpDef.HDRP gzh ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds = 0 ->
    Forall (fun b => 0 <= b < 256) inb -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_NO_FLUSH <= flush <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BLOCK ->
     
    out_cap <> 0 -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status ds = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.FINISH_STATE -> flush = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_FINISH /\ inb = []) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U.Defl6h_M.rank_err (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.set_strm ds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb out_cap z))) flush = false ->
    exists ds' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds' S p gh
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflW4A.dfactsGA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflOblA.SAFEGA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA) gzh gh ds ds' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb out_cap z) flush.
  Proof using STA.
    intros za zf hdr m L HA pv z ds ds0 S p gh gzh inb out_cap flush SR DQ SA HD G BYR IL OC FL OA F6 RK.
    pose proof SR as (_ & _ & _ & _ & LG & _ & RD).
    pose proof RD as (DW & D0 & _ & HW & AD & _).
    pose proof (D0 G) as DI0.
    pose proof (ZdRdiDefl0U.pbl_DI ds DI0) as HP.
    pose proof SA as (ZS & _). destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
    destruct LG as (_ & _ & _ & _ & HB).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiBsU.bslibv0_model gzh ds z inb out_cap flush RD
                (fun X => HB ltac:(destruct X as [X|X]; [left | right; left]; exact X)) TI TO DT G BYR IL OC
                ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *; lia)) as (BSL & IBV).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflF0U.DI_fc_ranges ds DI0) as (WS & RL & RDr & RB & RMS & RPM).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.DEQs_normT ds ds0 DQ WS RL RDr RB RMS RPM) as DQ2.
    pose proof (ZdNormTA.srep_defA_at_normT za zf hdr m L HA pv z ds0 S p gh SA) as SA2.
    set (ds2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.normT ds0) in DQ2, SA2 |- *.
    exists ds2. split; [exact DQ2|]. split; [exact SA2|].
    pose proof (ZdTwinU.DEQs_core ds ds2 DQ2) as CORE.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflF0U.core_fields ds ds2 CORE) as (Est & Ewr & Epd & Elb & Egz).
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
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflFacts0U.dfacts0_nosafe gzh ds ds2 (mkZCall inb out_cap z) flush G
                  (NS _ (or_introl eq_refl)) (NS _ (or_intror (or_introl eq_refl)))
                  (NS _ (or_intror (or_intror (or_introl eq_refl)))) (NS _ (or_intror (or_intror (or_intror eq_refl))))
                  DQ2 (DW G) DI0 HW HP ZC ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK in *; lia) AD BSL IBV) as NOS.
    assert (SG : DeflOblA.SAFEGA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA gzh
                   (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) flush).
    { replace (set_gzhead ds2 gh) with ds2 by (rewrite GH, <- G2; symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflF0U.set_gzhead_same).
      apply safeA0_of.
      - apply (ZdTwinDI.DI_twin ds ds2 DI0 (proj1 DQ2)).
        + pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BY & _). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.cty_normT ds0 BY).
        + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.normT_ms_range ds0).
        + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.normT_pm_range ds0).
      - exact ZC.
      - rewrite Ewr. exact AD.
      - rewrite Elb. exact HP.
      - unfold Z_NO_FLUSH, Z_BLOCK in *. lia.
      - cbn [zc_avail_out]. lia.
      - cbn [zc_input]. exact IL.
      - cbn [zc_input]. rewrite Est. exact F6.
      - rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflF0U.rank_err_core ds ds2 _ flush CORE). exact RK. }
    unfold ZdDeflW4A.dfactsGA. split; [exact SG|]. split; [exact (proj1 SG)|]. exact NOS.
  Qed.
End L0.
