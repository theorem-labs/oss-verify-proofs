(*         (Part D, FG,           ): ZdDeflTopU.dfacts at gzhead <> 0 (FG; statement agreed with             ,
                           ), every conjunct but the run state's SAFEG in dfactsG_nosafe, from
   - FG's state premise DIG (ZdDeflInvGU: DI of the normalized state [hn s] plus the held-bit and header facts) and
     FG's wrap premise (a stream not yet finished is a gzip stream: wrap = 2);
   - F0a's MI otherwise (HWI, PBL >= 2048, DADLER2 of the stream's adler), the record's extra bytes, HDRP.
   The pieces: ZdDeflDeqG2U.deq_deflate_gz (the twins across the call, its LF premise from LFw_of_DIGc and its gzp from
   HDRP), ZdDeflInvG11U.DIGc_core_g (the result's DIGc), ZdDeflResGU (the result facts from it), ZdHdrpU's HDRP across
   deflate(). No BSL / IBV premise: block_start's floor comes from DI, the held bits from DIG and core_g_ni.
   dfactsG_of_s is F0a's dfacts0_of bridge at gzhead <> 0, the SAFEG conjunct a premise. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvCore DeflInvMain DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflatePost DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG3U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG7U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG11U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflResGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflPostU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflDeqG2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Import ListNotations.
Local Open Scope Z_scope.

(** every conjunct of ZdDeflTopU.dfacts but SAFEG, at gzhead <> 0 *)
Theorem dfactsG_nosafe : forall gzh ds ds' zc f,
  ZdDeqU.DEQs ds ds' -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 -> DIG ds -> ds_gzhead ds <> 0 ->
  (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> zcall_ok zc -> DADLER2 (ds_wrap ds) (zs_adler (zc_strm zc)) ->
  0 <= f < 16 -> bytes (match gzh_extra gzh with Some l => l | None => [] end) -> DeflateHdrpDef.HDRP gzh ds ->
  snd (deflate_gm gzh ds zc f) = snd (deflate_gm gzh ds' zc f)
  /\ ZdDeqU.DEQs (fst (deflate_gm gzh ds zc f)) (fst (deflate_gm gzh ds' zc f))
  /\ RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f)))
                                (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f))
  /\ ZdRepU.dsk_ranges (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f))
  /\ (forall i, 0 <= i < ds_high_water (fst (deflate_gm gzh ds zc f)) ->
        0 <= arr_get (ds_window (fst (deflate_gm gzh ds zc f))) i < 256)
  /\ (forall i, ds_pending_out (fst (deflate_gm gzh ds zc f)) <= i <
                ds_pending_out (fst (deflate_gm gzh ds zc f)) + ds_pending (fst (deflate_gm gzh ds zc f)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc f))) i < 256)
  /\ (forall i, ds_lit_bufsize (fst (deflate_gm gzh ds zc f)) <= i <
                ds_lit_bufsize (fst (deflate_gm gzh ds zc f)) + ds_sym_next (fst (deflate_gm gzh ds zc f)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc f))) i < 256)
  /\ ZdDeflPostU.dinv_m (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) f))
  /\ ZdRepU.dsk_ranges4 (fst (deflate_gm gzh ds zc f))
  /\ ZdRepU.dsk_legal (fst (deflate_gm gzh ds zc f))
  /\ ZdRepU.dsk_sym (fst (deflate_gm gzh ds zc f))
  /\ DeflateHdrpDef.HDRP gzh (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds ds' zc f DQ HW HP DG G W ZC AD HF BY HD.
  pose proof (DIG_entry ds zc DG ZC AD) as Hc.
  assert (Gc : ds_gzhead (set_strm ds (cstrm_of_call zc)) <> 0) by (destruct ds; exact G).
  assert (Wc : ds_status (set_strm ds (cstrm_of_call zc)) <> FINISH_STATE ->
               ds_wrap (set_strm ds (cstrm_of_call zc)) = 2) by (destruct ds; exact W).
  pose proof (ZdDeflDeqG2U.LFw_of_DIGc _ _ _ _ _ _ _ HP Hc Wc) as LF.
  destruct (ZdDeflDeqG2U.deq_deflate_gz gzh ds ds' zc f DQ HW HP DG G W ZC AD HF BY LF (ZdHdrpU.HDRP_gzp gzh ds HD))
    as (ER & ED).
  pose proof (DIGc_core_g _ _ _ _ _ _ tfb_safe_holds tfb_room_holds HP f gzh _ BY Hc Gc Wc) as (RD & RC).
  pose proof (core_g_ni _ _ _ _ _ _ HP gzh _ f BY Hc Gc Wc) as NI.
  pose proof (ZdHdrpU.HDRP_deflate_gm gzh ds zc f HD (HIN_DIGc _ _ _ _ _ _ _ HP Hc)) as HG.
  pose proof (zpost_DIGc _ _ _ zc _ _ RD RC) as ZPm.
  pose proof (twin_zpost gzh ds ds' zc f ZPm ER ED) as ZP.
  pose proof (DIG_exit _ _ _ _ _ _ _ RD) as DR.
  pose proof ED as (DR1 & _). rewrite (gm_fstG gzh ds zc f), (gm_fstG gzh ds' zc f) in DR1.
  destruct (scal_DIG _ DR) as (Rm & Mm).
  destruct (scal_twin _ _ DR1 Rm Mm) as (RG & IV).
  destruct (post_DIG _ DR NI) as (R4 & LG & SY).
  destruct (mbytes_DIG _ DR) as (BW & BP & BS).
  rewrite <- (gm_fstG gzh ds zc f) in R4, LG, SY, BW, BP, BS.
  split; [exact ER|]. split; [exact ED|]. split; [exact ZP|]. split; [exact RG|].
  split; [exact BW|]. split; [exact BP|]. split; [exact BS|].
  split; [exact IV|]. split; [exact R4|]. split; [exact LG|]. split; [exact SY | exact HG].
Qed.

(** F0a's dfacts0_of bridge at gzhead <> 0: ZdDeflTopU.dfacts for a call deflate_stmtU accepts, from the twin's
    representation (srep_at: the stream's field ranges), FG's MIG (DIG, the wrap premise, HWI, PBL >= 2048, DADLER2 of
    the stream's adler, the record's extra bytes) and the run state's SAFEG *)
Theorem dfactsG_of_s : forall (SAFEG : gz_header -> deflate_state -> Z -> Prop) (m : word -> option byte) L HA pv
    (z : zstrm) ds ds' S p gh gzh (inb : list Z) out_cap flush,
  ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 -> 0 <= out_cap < 2^32 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds -> ds_gzhead ds <> 0 ->
  (* MIG *)
  DIG ds -> (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) -> DeflateDeqLz.HWI ds -> 512 <= ds_lit_bufsize ds * 4 ->
  DADLER2 (ds_wrap ds) (zs_adler z) -> bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  (* the run state's SAFEG *)
  SAFEG gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ->
  ZdDeflTopU.dfacts SAFEG gzh ds ds' gh (mkZCall inb out_cap z) flush.
Proof.
  intros SAFEG m L HA pv z ds ds' S p gh gzh inb out_cap flush DQ SA BYR IL OC FL HD G DG W HW HP AD BY HS.
  destruct SA as (ZS & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. split; [repeat split; lia|].
    split; [exact OC|]. split; [exact IL| exact BYR]. }
  unfold ZdDeflTopU.dfacts. split; [exact HS|].
  exact (dfactsG_nosafe gzh ds ds' (mkZCall inb out_cap z) flush DQ HW HP DG G W ZC AD
           ltac:(unfold Z_NO_FLUSH, Z_TREES in FL; lia) BY HD).
Qed.
