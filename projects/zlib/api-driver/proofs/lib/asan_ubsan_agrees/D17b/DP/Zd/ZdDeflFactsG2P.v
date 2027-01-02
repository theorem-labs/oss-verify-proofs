(*              (Part D, FG P,          ): ZdDeflTopP.dfacts at gzhead <> 0 (FG on P), the P twin of        's
   DU/Zd/ZdDeflFactsGU.dfactsG_of_s and DU/Zd/ZdDeflFactsG2U.dfactsG_of. The model half is shared:
   ZdDeflFactsGU.dfactsG_nosafe is model-level, and ZdRepP's dsk_ranges / dsk_ranges4 / dsk_legal / dsk_sym (r16: the
   twin of ZdRepU r16) and ZdDeflPostP.dinv_m have ZdRepU's / ZdDeflPostU's bodies, so its conclusion converts, as in
   ZdDeflFacts0P. Only the stream's field ranges and the gzhead cell come from P's srep_at. The SAFEG conjunct is
   ZdDeflSafeG7P.SAFEG6pB_of_bse at the twin's run state (       's DIG_twin, DIG_gz, DIG_entry; the HDRP and RANK twins
   are ZdDeflFactsG2U's, model-level). Premises as U's ZdDeflFrG3U.dfactsG_of3 (Z1b,             finding 4's GZIP
   clause as the call premise `GZIP -> pending <> 0 -> pending < out_cap`). NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflateDeq DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFactsG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflFrG3U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdDeflTopP ZdSafe0bP ZdDeflSafeG7P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6g_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8M.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation CS6pB := (Defl6g_M.strat_safe ZdSafe0bP.STS6pB ZdSafe0bP.FAS6pB ZdSafe0bP.SLS6pB ZdSafe0bP.HUS6pB
                                             ZdSafe0bP.RLS6pB).

(** ZdDeflFactsGU.dfactsG_of_s on P: from P's srep_at (the stream's field ranges), FG's MIG and the run state's SAFEG *)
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

Theorem dfactsG_of_sP : forall (SAFEG : gz_header -> deflate_state -> Z -> Prop) (m : word -> option byte) L HA pv
    (z : zstrm) ds ds' S p gh gzh (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 -> 0 <= out_cap < 2^32 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  (* MIG *)
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  (* the run state's SAFEG *)
  SAFEG gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ->
  ZdDeflTopP.dfacts SAFEG gzh ds ds' gh (mkZCall inb out_cap z) flush.
Proof.
  intros SAFEG m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DG W HW HP AD BY HS.
  destruct SA as (ZS & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [exact OC|]. split; [exact IL| exact BYR]. }
  unfold ZdDeflTopP.dfacts. split; [exact HS|].
  exact (ZdDeflFactsGU.dfactsG_nosafe gzh ds ds' (mkZCall inb out_cap z) flush DQ HW HP DG G W ZC AD
           ltac:(unfold Z_NO_FLUSH, Z_TREES in FL; lia) BY HD).
Qed.

(** ZdDeflFactsG2U.dfactsG_of on P *)
Theorem dfactsG_ofP : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh gzh (inb : list Z) out_cap
    flush,
  ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  (* the twin (F0b finding 3; normT gives these) *)
  cty (zin ds') -> 0 <= ds_match_start ds' < 2 ^ 32 -> 0 <= ds_prev_match ds' < 2 ^ 32 ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  (* MIG *)
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  (* the P walk's call exclusions (early returns, RANK) and the front's return at GZIP_STATE (finding 4, Z1b) *)
  flush <= Z_BLOCK -> out_cap <> 0 ->
  Defl6h_M.rank_err (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) flush = false ->
  (ds_status ds = GZIP_STATE -> ds_pending ds <> 0 -> ds_pending ds < out_cap) ->
  (* BSE / NH at the twin's run state *)
  ZdDeflSafeG7P.BSEP (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ->
  (~ Defl6x_T0.hcase (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) ->
     Defl6p_E8M.dsafe6ph CS6pB (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush) ->
  ZdDeflTopP.dfacts ZdSafe0bP.SAFEG6pB gzh ds ds' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA CT MS PM BYR IL OC FL HD G DG W HW HP AD BY
    F5 O0 RK NG BS NH.
  apply (dfactsG_of_sP _ m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR ltac:(lia) ltac:(lia) FL HD G
           DG W HW HP AD BY).
  pose proof DQ as (DR & _).
  pose proof DR as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status ds' = ds_status ds) by (r30_pget CORE).
  assert (Ew : ds_wrap ds' = ds_wrap ds) by (r30_pget CORE).
  assert (Ep : ds_pending ds' = ds_pending ds) by (r30_pget CORE).
  assert (Eg : ds_gzhead ds' = ds_gzhead ds) by (r30_pget CORE).
  assert (El : ds_lit_bufsize ds' = ds_lit_bufsize ds) by (r30_pget CORE).
  pose proof SA as (ZS & _ & _ & _ & _ & GA & _).
  assert (Ggh : gh <> 0).
  { unfold ZRepP.gzh_addr in GA. rewrite Eg in GA. rewrite (proj2 (Z.eqb_neq _ _) G) in GA. lia. }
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
  apply (ZdDeflSafeG7P.SAFEG6pB_of_bse _ _ _ _ _ _ HP2 gzh _ flush BY Hc).
  - unfold Z_NO_FLUSH, Z_TREES, Z_BLOCK in FL, F5. lia.
  - cbn [zc_input]. exact IL.
  - cbn [zc_avail_out]. lia.
  - cbn. lia.
  - cbn. unfold zlength in *. lia.
  - change (ds_status (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_status ds').
    change (ds_wrap (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_wrap ds').
    rewrite Es, Ew. exact W.
  - intros Gz. apply (ZdDeflFrG3U.G3_room _ _ _ _ _ _ HP2 _ flush Hc Gz).
    change (ds_status (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_status ds') in Gz.
    change (ds_pending (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z)))) with (ds_pending ds').
    rewrite Xao, Ep. rewrite Es in Gz. exact (NG Gz).
  - reflexivity.
  - rewrite (ZdDeflFactsG2U.rank_twin ds ds' gh _ flush DR). exact RK.
  - exact (ZdDeflFactsG2U.HDRP_twin gzh ds ds' gh _ DQ HD Ggh).
  - exact BS.
  - exact NH.
Qed.
