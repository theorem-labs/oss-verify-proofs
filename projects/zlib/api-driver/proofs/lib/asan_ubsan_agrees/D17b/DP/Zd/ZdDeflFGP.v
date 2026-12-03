(*              (Part D, FG P assembly): dfacts at SAFEG6pB for a call the P instance runs at gzhead <> 0, at the
   normal twin, with BSE and NH discharged, the P twin of                 (                  ):
   ZdDeflFactsG2P.dfactsG_ofP with BSE closed by ZdDeflBse2P.BSEP_of and NH by ZdDeflNh2P.NH_ofP at the twin's run
   state. ZdDeflSplitRP splits the calls. Left named as on U: FB6gz, FG's MIG and the call class the instance runs
   (Z1b: at GZIP_STATE output room above the pending bytes). dfacts_gn2P (the split at SAFEP) is removed. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflateDeq DeflInvCore FB6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdNormT. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflF0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflSplitGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdNormTP ZdDeflTopP ZdSafe0bP ZdDeflFactsG2P
  ZdDeflBse2P ZdDeflNh2P.
Import ListNotations.
Local Open Scope Z_scope.

(** BSE and NH at the run state of the normal twin, from the model state's DIG *)
(*     speed (             , PROOF-ONLY): read one field equation out of a tuple equation (dcoreq's 45 fields) by
   f_equal fst / snd, not by `injection` (1.4-2.1 s per use on this tuple) *)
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

Theorem dfactsG_cov2P : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  (forall g s b l t, FB6 (set_gzhead s g) b l t <-> FB6 s b l t) ->
  ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  (* MIG *)
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  (* a call the instance runs *)
  flush <= Z_BLOCK -> out_cap <> 0 ->
  Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = false ->
  (ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap) ->
  (ds_status ds = FINISH_STATE -> flush = Z_FINISH /\ inb = []) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts ZdSafe0bP.SAFEG6pB gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush FB6gz DQ SA BYR IL OC FL HD G DG W HW HP AD BY F5 O0 RK NG
    FI.
  pose proof DG as (DIh & _).
  destruct (ZdDeflF0U.DI_fc_ranges (hn ds) DIh) as (WS & RL & RD & RB & RMS & RPM).
  destruct (ZdDeflSplitGU.hn_fields ds) as (Ew & El & Ed & Eb & Em & Ep).
  rewrite Ew in WS. rewrite El in RL. rewrite Ed in RD. rewrite Eb in RB. rewrite Em in RMS. rewrite Ep in RPM.
  pose proof (ZdNormT.DEQs_normT ds ds' DQ WS RL RD RB RMS RPM) as DQ2.
  pose proof (ZdNormTP.srep_at_normTP m L HA pv z ds' S p gh SA) as SA2.
  assert (CT2 : cty (zin (ZdNormT.normT ds'))).
  { pose proof SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BYs & _). exact (ZdNormT.cty_normT ds' BYs). }
  pose proof (ZdNormT.normT_ms_range ds') as MS2. pose proof (ZdNormT.normT_pm_range ds') as PM2.
  (* the normal twin abstracted: a `set` left its body visible, and conversions on the twin's run state unfolded normT
     (the build did not end in 400 s) *)
  revert DQ2 SA2 CT2 MS2 PM2. generalize (ZdNormT.normT ds'). intros ds2 DQ2 SA2 CT2 MS2 PM2.
  exists ds2. split; [exact DQ2|]. split; [exact SA2|].
  apply (ZdDeflFactsG2P.dfactsG_ofP m L HA pv z ds ds2 S p gh gzh inb out_cap flush DQ2 SA2 CT2 MS2 PM2); try assumption.
  - (* BSE *)
    exact (ZdDeflBse2P.BSEP_of FB6gz _ flush ltac:(unfold Z_NO_FLUSH, Z_BLOCK in *; lia)).
  - (* NH, at the twin's run state *)
    intros NHC.
    pose proof DQ2 as (DR2 & _).
    pose proof DR2 as (CORE & _). unfold dcoreq in CORE.
    assert (Es : ds_status ds2 = ds_status ds) by (r30_pget CORE).
    assert (Ewr : ds_wrap ds2 = ds_wrap ds) by (r30_pget CORE).
    assert (Elb : ds_lit_bufsize ds2 = ds_lit_bufsize ds) by (r30_pget CORE).
    assert (Eg : ds_gzhead ds2 = ds_gzhead ds) by (r30_pget CORE).
    pose proof SA2 as (ZS & _ & _ & _ & _ & GA & _).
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
    apply (ZdDeflNh2P.NH_ofP (ds_w_size (set_gzhead ds2 gh)) (ds_hash_size (set_gzhead ds2 gh))
             (ds_lit_bufsize (set_gzhead ds2 gh) * 4) (zlength (zc_input (mkZCall inb out_cap z)))
             (zc_avail_out (mkZCall inb out_cap z)) (zs_total_out (zc_strm (mkZCall inb out_cap z))) HP2 OC31 _ flush Hc).
    + unfold Z_NO_FLUSH, Z_BLOCK in *. lia.
    + cbn [zc_input]. exact IL.
    + cbn. lia.
    + cbn. unfold zlength in *. lia.
    + reflexivity.
    + change (ds_status (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_status ds2).
      change (ds_wrap (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_wrap ds2).
      rewrite Es, Ewr. exact W.
    + change (ds_status (set_strm (set_gzhead ds2 gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_status ds2).
      rewrite Es. intros EF. destruct (FI EF) as [F4 E0]. split; [exact F4|]. subst inb. reflexivity.
    + rewrite (ZdDeflFactsG2U.rank_twin ds ds2 gh _ flush DR2). exact RK.
    + exact (ZdDeflBse2P.BSEP_of FB6gz _ flush ltac:(unfold Z_NO_FLUSH, Z_BLOCK in *; lia)).
    + exact NHC.
Qed.
