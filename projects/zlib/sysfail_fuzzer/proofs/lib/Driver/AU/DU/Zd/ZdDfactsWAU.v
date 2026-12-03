(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflateDeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflSafeDefsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflTopWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflFacts0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinDI. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DU.Zd Require ZdNormTA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqDeflate2U ZdDeflGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DU.Zd Require ZdSafeWAU.
Import ListNotations.
Local Open Scope Z_scope.

 
Theorem dfactsGA_W0 : forall za zf hdr (m : word -> option byte) L HA pv (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) ds ds0 S p gh
    (gzh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header) (inb : list Z) out_cap flush,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds0 S p gh ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateHdrpDef.HDRP gzh ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds = 0 ->
  Forall (fun b => 0 <= b < 256) inb -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_NO_FLUSH <= flush <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BLOCK ->
  out_cap <> 0 ->
  exists ds' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds' S p gh
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflW4A.dfactsGA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflTopWA.SAFEW OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA) gzh gh ds ds' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb out_cap z) flush.
Proof.
  intros za zf hdr m L HA pv z ds ds0 S p gh gzh inb out_cap flush SR DQ SA HD G BYR IL OC FL OA.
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
   
  assert (SW : DeflSlow6_1_free.DWF (set_strm ds2 (cstrm_of_call (mkZCall inb out_cap z)))
               /\ DeflTopWA.SAFEW OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA gzh (set_strm ds2 (cstrm_of_call (mkZCall inb out_cap z))) flush).
  { apply ZdSafeWAU.safeW0_of.
    - apply (ZdTwinDI.DI_twin ds ds2 DI0 (proj1 DQ2)).
      + pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BY & _). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.cty_normT ds0 BY).
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.normT_ms_range ds0).
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.normT_pm_range ds0).
    - exact ZC.
    - rewrite Ewr. exact AD.
    - rewrite Elb. exact HP.
    - unfold Z_NO_FLUSH, Z_BLOCK in *. lia.
    - cbn [zc_avail_out]. lia.
    - cbn [zc_input]. exact IL. }
  unfold ZdDeflW4A.dfactsGA.
  replace (set_gzhead ds2 gh) with ds2 by (rewrite GH, <- G2; symmetry; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflF0U.set_gzhead_same).
  split; [exact (proj2 SW)|]. split; [exact (proj1 SW)|]. exact NOS.
Qed.

 
Theorem dfactsA_W0 : forall za zf hdr (m : word -> option byte) L HA pv (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) ds ds0 S p
    (inb : list Z) out_cap flush,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds0 S p 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_gzhead ds = 0 ->
  Forall (fun b => 0 <= b < 256) inb -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_NO_FLUSH <= flush <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BLOCK ->
  out_cap <> 0 ->
  exists (gzh : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header) (ds' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdDeqU.DEQs ds ds'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds' S p 0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdDeflW4A.dfactsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflTopWA.SAFEW OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA) gzh ds ds' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb out_cap z) flush.
Proof.
  intros za zf hdr m L HA pv z ds ds0 S p inb out_cap flush SR DQ SA G BYR IL OC FL OA.
  pose proof SR as (_ & _ & _ & _ & LG & _ & RD).
  pose proof RD as (DW & D0 & _ & HW & AD & _).
  pose proof (D0 G) as DI0.
  pose proof (ZdRdiDefl0U.pbl_DI ds DI0) as HP.
  pose proof SA as (ZS & _). destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  destruct LG as (_ & _ & _ & _ & HB).
   
  pose proof DI0 as (_ & I0).
  pose proof (di_live _ _ _ _ I0) as (N1 & N2 & N3 & N4).
  assert (Ez : ds_status (zin ds) = ds_status ds) by (destruct ds; reflexivity). rewrite Ez in N1, N2, N3, N4.
  set (gzh := gz_header_zero).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiBsU.bslibv0_model gzh ds z inb out_cap flush RD
              (fun X => HB ltac:(destruct X as [X|X]; [left | right; left]; exact X)) TI TO DT G BYR IL OC
              ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES in *; lia)) as (BSL & IBV).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflF0U.DI_fc_ranges ds DI0) as (WS & RL & RDr & RB & RMS & RPM).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.DEQs_normT ds ds0 DQ WS RL RDr RB RMS RPM) as DQ2.
  pose proof (ZdNormTA.srep_defA_at_normT za zf hdr m L HA pv z ds0 S p 0 SA) as SA2.
  set (ds2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.normT ds0) in DQ2, SA2 |- *.
  exists gzh, ds2. split; [exact DQ2|]. split; [exact SA2|].
  pose proof (ZdTwinU.DEQs_core ds ds2 DQ2) as CORE.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflF0U.core_fields ds ds2 CORE) as (Est & Ewr & Epd & Elb & Egz).
  assert (G2 : ds_gzhead ds2 = 0) by (rewrite Egz; exact G).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [lia|]. split; [lia | exact BYR]. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdDeflFacts0U.dfacts0_nosafe gzh ds ds2 (mkZCall inb out_cap z) flush G N1 N2 N3 N4
                DQ2 (DW G) DI0 HW HP ZC ltac:(clear - FL; unfold Z_NO_FLUSH, Z_BLOCK in *; lia) AD BSL IBV) as NOS.
   
  assert (SW : DeflSlow6_1_free.DWF (set_strm ds2 (cstrm_of_call (mkZCall inb out_cap z)))
               /\ DeflTopWA.SAFEW OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflSafeDefsA.CSAFEA gzh (set_strm ds2 (cstrm_of_call (mkZCall inb out_cap z))) flush).
  { apply ZdSafeWAU.safeW0_of.
    - apply (ZdTwinDI.DI_twin ds ds2 DI0 (proj1 DQ2)).
      + pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BY & _). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.cty_normT ds0 BY).
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.normT_ms_range ds0).
      + exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdNormT.normT_pm_range ds0).
    - exact ZC.
    - rewrite Ewr. exact AD.
    - rewrite Elb. exact HP.
    - unfold Z_NO_FLUSH, Z_BLOCK in *. lia.
    - cbn [zc_avail_out]. lia.
    - cbn [zc_input]. exact IL. }
   
  assert (M1 : forall zc, DeflateGz.deflate_gm gzh ds zc flush = Deflate.deflate_m ds zc flush)
    by (intros zc; exact (ZdDeqDeflate2U.deflate_gm_m gzh ds zc flush G N1 N2 N3 N4)).
  assert (M2 : forall zc, DeflateGz.deflate_gm gzh ds2 zc flush = Deflate.deflate_m ds2 zc flush).
  { intros zc. apply ZdDeqDeflate2U.deflate_gm_m;
      [exact G2 | rewrite Est; exact N1 | rewrite Est; exact N2 | rewrite Est; exact N3 | rewrite Est; exact N4]. }
  assert (C2 : forall st, DeflateGz.deflate_core_g gzh (set_strm ds2 st) flush = Deflate.deflate_core (set_strm ds2 st) flush).
  { intros st. pose proof (ZdDeqDeflate2U.strm_proj ds2 st) as (Pg & Ps & _).
    apply ZdDeflGzU.deflate_core_g_null;
      [rewrite Pg; exact G2 | rewrite Ps, Est; exact N1 | rewrite Ps, Est; exact N2 | rewrite Ps, Est; exact N3
      | rewrite Ps, Est; exact N4]. }
  rewrite !M1, !M2, !C2 in NOS.
  destruct NOS as (ER & ED & ZP & RG & BW & BP & BS & IV & R4 & LG2 & SY & _).
  unfold ZdDeflW4A.dfactsA. split; [exact (proj2 SW)|]. split; [exact (proj1 SW)|].
  split; [rewrite Est; split; [exact N1 | split; [exact N2 | split; [exact N3 | exact N4]]]|].
  exact (conj ER (conj ED (conj ZP (conj RG (conj BW (conj BP (conj BS (conj IV (conj R4 (conj LG2 SY)))))))))).
Qed.
