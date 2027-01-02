(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                  , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D, ZD2_P, F0 on P,           ): ZdDeflTopP's DFACTS at gzhead 0 for a covered call, the P twin of
                                The twin the run uses is the normal twin ZdNormT.normT ds': its DEQs from ZdNormT, its
   srep_at from ZdNormTP, its DI from the model state's (ZdTwinDI.DI_twin); F0a's ZdDeflFacts0ZcP.dfacts0_ofP gives every
   dfacts conjunct but SAFEG, and F0b's ZdSafe0bP.safe0_ofP gives SAFEG6pB at the twin's run state. The named premises
   are U's (MI, BSL / IBV, the covered call). NEW. unit-d (         ,           ): the covered call's INIT / GZIP
   clause is gone, as on U. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinDI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflF0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdDeflTopP ZdDeflFacts0ZcP ZdNormTP ZdSafe0bP ZdNormTPZc.
Import ListNotations.
Local Open Scope Z_scope.

Theorem dfacts0_covP : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds' -> (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
  (* MI *)
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
  (* BSL / IBV *)
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
  (* the covered call *)
  flush <= Z_BLOCK -> out_cap <> 0 -> (ds_status ds = FINISH_STATE -> flush = Z_FINISH /\ inb = []) ->
  Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = false ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts ZdSafe0bP.SAFEG6pB gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV
         FB OA F6 RK.
  destruct (ZdDeflF0U.DI_fc_ranges ds DI0) as (WS & RL & RD & RB & RMS & RPM).
  pose proof (ZdNormT.DEQs_normT ds ds' DQ WS RL RD RB RMS RPM) as DQ2.
  pose proof (ZdNormTPZc.srep_at_normTP m L HA pv z ds' S p gh SA) as SA2.
  set (ds2 := ZdNormT.normT ds') in DQ2, SA2 |- *.
  exists ds2. split; [exact DQ2|]. split; [exact SA2|].
  pose proof (ZdTwinU.DEQs_core ds ds2 DQ2) as CORE. pose proof CORE as CORE0.
  apply (ZdDeflFacts0ZcP.dfacts0_ofP ZdSafe0bP.SAFEG6pB m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 BYR
           ltac:(lia) ltac:(lia) FL HD G DW DI0 HW HP AD BSL IBV).
  (* SAFEG6pB at the twin's run state, from F0b *)
  destruct (ZdDeflF0U.core_fields ds ds2 CORE) as (Est & Ewr & Epd & Elb & Egz).
  assert (G2 : ds_gzhead ds2 = 0) by (rewrite Egz; exact G).
  assert (GH : gh = 0).
  { pose proof SA2 as (_ & _ & _ & _ & _ & GZ & _). unfold ZRepP.gzh_addr in GZ.
    rewrite G2 in GZ. cbn in GZ. exact GZ. }
  replace (set_gzhead ds2 gh) with ds2 by (rewrite GH, <- G2; symmetry; apply ZdDeflF0U.set_gzhead_same).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { pose proof SA as (ZS & _). destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
    unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [lia|]. split; [lia | exact BYR]. }
  apply ZdSafe0bP.safe0_ofP.
  - apply (ZdTwinDI.DI_twin ds ds2 DI0 (proj1 DQ2)).
    + pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BY & _). exact (ZdNormT.cty_normT ds' BY).
    + exact (ZdNormT.normT_ms_range ds').
    + exact (ZdNormT.normT_pm_range ds').
  - exact ZC.
  - rewrite Ewr. exact AD.
  - rewrite Elb. exact HP.
  - unfold Z_NO_FLUSH, Z_BLOCK in *. lia.
  - cbn [zc_avail_out]. lia.
  - cbn [zc_input]. exact IL.
  - cbn [zc_input]. rewrite Est. exact F6.
  - rewrite (ZdDeflF0U.rank_err_core ds ds2 _ flush CORE0). exact RK.
Qed.
