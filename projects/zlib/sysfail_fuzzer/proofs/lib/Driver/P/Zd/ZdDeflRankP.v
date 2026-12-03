(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflateDeq DeflInvCore Deflate RefDeflateEnd1 SendModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require DeflEarly6p DeflRank6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdDeflInvG12U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflFactsG2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflSplitGU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflSafeG2U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflRankU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdNormTP ZdDeflTopP ZdDeflFacts0P ZdDeflFactsG2P ZdDeflSafeG7P.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 


Local Ltac r30_pget H :=
  lazymatch goal with
  | |- ?l = ?r =>
    lazymatch type of H with
    | l = r => exact H
    | r = l => exact (eq_sym H)
    | (_, l) = (_, r) => exact (f_equal snd H)
    | (_, r) = (_, l) => exact (eq_sym (f_equal snd H))
    | (_, _) = (_, _) =>
        let H' := fresh "R30P" in
        pose proof (f_equal fst H) as H'; cbn [fst] in H'; clear H; r30_pget H'
    end
  end.

Theorem SAFER_runP : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds2 S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds2 -> ZdRepP.srep_at m L HA pv z ds2 S p gh ->
  cty (zin ds2) -> 0 <= ds_match_start ds2 < 2 ^ 32 -> 0 <= ds_prev_match ds2 < 2 ^ 32 ->
  DIG ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) -> ZdRepP.dsk_legal ds ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 < out_cap < 2^31 -> 0 <= flush <= Z_BLOCK ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflRankU.rcls ds inb out_cap z flush ->
  DeflRank6p.SAFER gzh (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) flush.
Proof.
  intros m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 CT2 MS2 PM2 DG HP AD LG BYR IL OC FL CL.
  pose proof DQ2 as (DR2 & _).
  pose proof DR2 as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status ds2 = ds_status ds) by (r30_pget CORE).
  assert (Ewr : ds_wrap ds2 = ds_wrap ds) by (r30_pget CORE).
  assert (Elb : ds_lit_bufsize ds2 = ds_lit_bufsize ds) by (r30_pget CORE).
  assert (Elf : ds_last_flush ds2 = ds_last_flush ds) by (r30_pget CORE).
  pose proof SA2 as (ZS & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [lia|]. split; [lia | exact BYR]. }
  pose proof (DIG_gz ds2 gh (DIG_twin ds ds2 DG DR2 CT2 MS2 PM2)) as DG2.
  assert (AD2 : DADLER2 (ds_wrap (set_gzhead ds2 gh)) (zs_adler (zc_strm (mkZCall inb out_cap z)))).
  { change (ds_wrap (set_gzhead ds2 gh)) with (ds_wrap ds2). rewrite Ewr. exact AD. }
  pose proof (DIG_entry (set_gzhead ds2 gh) (mkZCall inb out_cap z) DG2 ZC AD2) as Hc.
  assert (HP2 : 512 <= ds_lit_bufsize (set_gzhead ds2 gh) * 4).
  { change (ds_lit_bufsize (set_gzhead ds2 gh)) with (ds_lit_bufsize ds2). rewrite Elb. exact HP. }
  assert (OC31 : zc_avail_out (mkZCall inb out_cap z) < 2 ^ 31) by (cbn [zc_avail_out]; lia).
  set (X := set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z))) in Hc |- *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflSafeG2U.run_facts _ _ _ _ _ _ HP2 X Hc)
    as (EP & qPp & qPo & qPop & qLv & qSt & qWb & qWr & qLf & qAd & qTo & qIl & qAo & _ & _ & _ & _ & qLb & _).
  assert (Xs : ds_status X = ds_status ds) by (unfold X; rewrite <- Es; destruct ds2; reflexivity).
  assert (Xlf : ds_last_flush X = ds_last_flush ds) by (unfold X; rewrite <- Elf; destruct ds2; reflexivity).
  assert (Xai : cs_avail_in (ds_strm X) = zlength inb) by (unfold X, cstrm_of_call; destruct ds2; reflexivity).
  assert (Xao : cs_avail_out (ds_strm X) = out_cap) by (unfold X, cstrm_of_call; destruct ds2; reflexivity).
  assert (Xni : cs_next_in (ds_strm X) = 0) by (unfold X, cstrm_of_call; destruct ds2; reflexivity).
  assert (Xil : 0 <= arr_len (cs_input (ds_strm X)))
    by (unfold X, cstrm_of_call; destruct ds2; cbn; rewrite arr_len_of_list; unfold zlength in *; lia).
  pose proof LG as (CK & _ & LFR & _).
  pose proof (proj1 (RefDeflateEnd1.deflateStateCheck_ok ds) CK) as SO. unfold RefDeflateEnd1.dstatus_ok in SO.
  assert (L0 : 0 <= zlength inb) by (unfold zlength; lia).
  split.
  {  
    exact (ZdDeflSafeG7P.DWFp_of_free X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflSafeG2U.DWF_DIGc _ _ _ _ _ _ HP2 X Hc)). }
  destruct CL as [(NF & F4 & RK) | (EF & F4 & NE)].
  -  
    left. unfold DeflRank6p.rank_case.
    split; [unfold DeflEarly6p.dstat_any; rewrite Xs; exact SO|].
    split; [rewrite Xs; exact NF|].
    split; [unfold Z_BLOCK in FL; lia|]. split; [exact F4|].
    split; [rewrite Xao; lia|]. split; [rewrite Xai; lia|].
    split; [lia|]. split; [exact Xni|]. split; [exact Xil|].
    split; [rewrite Xlf; lia|].
    unfold X. rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflFactsG2U.rank_twin ds ds2 gh _ flush DR2). exact RK.
  -  
    right. unfold DeflRank6p.finin_case.
    split; [rewrite Xs; exact EF|]. split; [exact F4|].
    split; [rewrite Xao; lia|].
    split; [rewrite Xai; destruct inb as [|b inb']; [exfalso; exact (NE eq_refl)|];
            unfold zlength in *; cbn [length] in *; lia|].
    split; [lia|]. split; [exact Xni|]. split; [exact Xil|].
    split; [rewrite Xlf; lia|].
    intros P. rewrite <- EP.
    assert (H4 : hdr4 (ds_status X) = false) by (rewrite Xs, EF; reflexivity).
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflRankU.front_X _ _ _ _ _ _ HP2 OC31 X flush Hc ltac:(unfold Z_FINISH in F4; lia) H4
             ltac:(rewrite Xs, EF; unfold FINISH_STATE; lia) P).
Qed.

 
Theorem dfactsR_cov0P : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepP.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds = 0 ->
   
  dwf ds -> DI ds -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DADLER2 (ds_wrap ds) (zs_adler z) ->
   
  -2^63 <= ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  (ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = INIT_STATE
   \/ ds_status (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) = GZIP_STATE ->
     ds_bi_valid (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) < 8) ->
   
  flush <= Z_BLOCK -> out_cap <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflRankU.rcls ds inb out_cap z flush ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts DeflRank6p.SAFER gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DW DI0 HW HP AD BSL IBV FB OA CL.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflF0U.DI_fc_ranges ds DI0) as (WS & RL & RD & RB & RMS & RPM).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.DEQs_normT ds ds' DQ WS RL RD RB RMS RPM) as DQ2.
  pose proof (ZdNormTP.srep_at_normTP m L HA pv z ds' S p gh SA) as SA2.
  assert (CT2 : cty (zin (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.normT ds'))).
  { pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BYs & _). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.cty_normT ds' BYs). }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.normT_ms_range ds') as MS2. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.normT_pm_range ds') as PM2.
  revert DQ2 SA2 CT2 MS2 PM2. generalize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.normT ds'). intros ds2 DQ2 SA2 CT2 MS2 PM2.
  exists ds2. split; [exact DQ2|]. split; [exact SA2|].
  apply (ZdDeflFacts0P.dfacts0_ofP DeflRank6p.SAFER m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 BYR
           ltac:(lia) ltac:(lia) FL HD G DW DI0 HW HP AD BSL IBV).
  pose proof SR as (ds0 & _ & _ & _ & LG & _).
  assert (DG : DIG ds).
  { apply (DI_DIG ds G DI0). intros EG. pose proof LG as (_ & _ & _ & _ & HB). apply HB. right; left; exact EG. }
  exact (SAFER_runP m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 CT2 MS2 PM2 DG HP AD LG BYR IL
           ltac:(lia) ltac:(unfold Z_NO_FLUSH in FL; lia) CL).
Qed.

 
Theorem dfactsR_covGP : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepP.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
   
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
   
  flush <= Z_BLOCK -> out_cap <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflRankU.rcls ds inb out_cap z flush ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts DeflRank6p.SAFER gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD G DG W HW HP AD BY FB OA CL.
  pose proof DG as (DIh & _).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdDeflF0U.DI_fc_ranges (hn ds) DIh) as (WS & RL & RD & RB & RMS & RPM).
  destruct (ZdDeflSplitGU.hn_fields ds) as (Ew & El & Ed & Eb & Em & Ep).
  rewrite Ew in WS. rewrite El in RL. rewrite Ed in RD. rewrite Eb in RB. rewrite Em in RMS. rewrite Ep in RPM.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.DEQs_normT ds ds' DQ WS RL RD RB RMS RPM) as DQ2.
  pose proof (ZdNormTP.srep_at_normTP m L HA pv z ds' S p gh SA) as SA2.
  assert (CT2 : cty (zin (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.normT ds'))).
  { pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BYs & _). exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.cty_normT ds' BYs). }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.normT_ms_range ds') as MS2. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.normT_pm_range ds') as PM2.
  revert DQ2 SA2 CT2 MS2 PM2. generalize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdNormT.normT ds'). intros ds2 DQ2 SA2 CT2 MS2 PM2.
  exists ds2. split; [exact DQ2|]. split; [exact SA2|].
  apply (ZdDeflFactsG2P.dfactsG_of_sP DeflRank6p.SAFER m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 BYR
           ltac:(lia) ltac:(lia) FL HD G DG W HW HP AD BY).
  pose proof SR as (ds0 & _ & _ & _ & LG & _).
  exact (SAFER_runP m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 CT2 MS2 PM2 DG HP AD LG BYR IL
           ltac:(lia) ltac:(unfold Z_NO_FLUSH in FL; lia) CL).
Qed.
