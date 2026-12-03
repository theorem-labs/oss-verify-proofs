(*              (W4b part d,           ): deflate() at gzhead 0 in efl's form (Deflate.deflate_m, compress2's call) keeps
   ZdRdiDefU.dsk_rdi, from the input's dsk_rdi and the stream's counters. ZdRdiDeflU.rdi_deflate_ok's gzhead-0 branch,
   with the "no record status" premise read off DI's di_live in place of HDRP, and deflate_gm turned into deflate_m by
   ZdDeqDeflate2U.deflate_gm_m. Model level, image free. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState DeflateInv DeflateGz RefDeflateRel DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiLz0eU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDeflate2U.
Import ListNotations.
Local Open Scope Z_scope.

Theorem rdi_deflate_m0 : forall (ds : deflate_state) (z : zstrm) (inb : list Z) (out_cap f : Z),
  ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z -> ds_gzhead ds = 0 ->
  0 <= zs_total_in z < 2^64 -> 0 <= zs_total_out z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= f <= Z_TREES ->
  ZdRdiDefU.dsk_rdi (fst (Deflate.deflate_m ds (mkZCall inb out_cap z) f))
    (zr_strm (snd (Deflate.deflate_m ds (mkZCall inb out_cap z) f))).
Proof.
  intros ds z inb out_cap f R4 RD G TI TO DT BYR IL OC FL.
  pose proof RD as (DW & D0 & _ & HW & AD & LF).
  pose proof (D0 G) as DI0. pose proof DI0 as (_ & I0).
  pose proof (di_live _ _ _ _ I0) as (N1 & N2 & N3 & N4).
  assert (Ez : ds_status (zin ds) = ds_status ds) by (destruct ds; reflexivity). rewrite Ez in N1, N2, N3, N4.
  set (zc := mkZCall inb out_cap z).
  rewrite <- (ZdDeqDeflate2U.deflate_gm_m gz_header_zero ds zc f G N1 N2 N3 N4).
  assert (ZC : zcall_ok zc).
  { unfold zc, zcall_ok. cbn [zc_strm zc_avail_out zc_input]. destruct AD as (A0 & _).
    split; [repeat split; lia |]. split; [lia |]. split; [lia | exact BYR]. }
  assert (HF : 0 <= f < 16) by (unfold Z_NO_FLUSH, Z_TREES in FL; lia).
  pose proof (ZdRdiDeflAU.gzhead_gm gz_header_zero ds zc f) as GH.
  pose proof (ZdRdiDefl0U.rdi0_deflate gz_header_zero ds zc f G N1 N2 N3 N4 (DW G) DI0 HW ZC HF AD)
    as (DW1 & DI1 & HW1 & AD1).
  pose proof (ZdRdiDeflU.dlazy_DI ds DI0) as (B & M & _).
  pose proof (ZdRdiDeflU.dlazy_DI _ DI1) as (_ & _ & DS).
  pose proof (ZdRdiLz0eU.lz0s_deflate_gm gz_header_zero ds zc f LF B M DS) as LZ1.
  unfold ZdRdiDefU.dsk_rdi.
  refine (conj (fun _ => DW1) (conj (fun _ => DI1) (conj _ (conj HW1 (conj AD1 LZ1))))).
  intros G1. exfalso. apply G1. rewrite GH. exact G.
Qed.
