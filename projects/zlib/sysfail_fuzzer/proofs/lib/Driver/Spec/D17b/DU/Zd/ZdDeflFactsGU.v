(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflInvCore DeflInvMain DeflateDeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require RefDeflatePost DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG11U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG12U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflResGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdHdrpU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflDeqG2U.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Import ListNotations.

Local Open Scope Z_scope.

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
