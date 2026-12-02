(*              (ZBLK0,          ,           , speculative for guard C' / C): deflateParams' inner deflate(Z_BLOCK).
   Its result keeps strstart / block_start / lookahead / sym_next, or has no symbols, or has block_start < strstart.
   Params refuses the third: its BUF_ERROR check needs `strstart - block_start + lookahead = 0` before the switch.
   So at a switch the result keeps the four fields of the input, or has sym_next = 0.
   - Level 0: deflate_stored writes no symbols, and the result's DI (RDI_DEFLATE, ZdRdiDeflU.rdi_deflate_ok) has
     di_sn0 at level 0.
   - A nonzero level: ZdZbCoreU.zblk0_model, from the input's block_start <= strstart (di_bs, read through dsk_rdi as
     ZdRdiDeflU.dlazy does).
   The premises are RDI_DEFLATE's, word for word, at flush = Z_BLOCK. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState DeflateInv DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdCpTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdZbCoreU.
Import ListNotations.
Local Open Scope Z_scope.

Definition ZBLK0 : Prop :=
  forall (gzh : gz_header) (ds : deflate_state) (z : zstrm) (inb : list Z) (out_cap : Z),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    0 <= zs_total_in z < 2^64 -> 0 <= zs_total_out z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 ->
    ZArmsD.dslp_deflate_bad gzh ds (zlength inb) out_cap Z_BLOCK = false -> DeflateHdrpDef.HDRP gzh ds ->
    (ds_gzhead ds <> 0 ->
       (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
       /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l)) ->
    (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
    (ds_strstart (fst (deflate_gm gzh ds (mkZCall inb out_cap z) Z_BLOCK)) = ds_strstart ds
     /\ ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) Z_BLOCK)) = ds_block_start ds
     /\ ds_lookahead (fst (deflate_gm gzh ds (mkZCall inb out_cap z) Z_BLOCK)) = ds_lookahead ds
     /\ ds_sym_next (fst (deflate_gm gzh ds (mkZCall inb out_cap z) Z_BLOCK)) = ds_sym_next ds)
    \/ ds_sym_next (fst (deflate_gm gzh ds (mkZCall inb out_cap z) Z_BLOCK)) = 0
    \/ ds_block_start (fst (deflate_gm gzh ds (mkZCall inb out_cap z) Z_BLOCK))
       < ds_strstart (fst (deflate_gm gzh ds (mkZCall inb out_cap z) Z_BLOCK)).

(** a represented state at level 0 has no symbols: DI's di_sn0, or DIG's normalized copy's (same level / sym_next) *)
Lemma sn0_rdi : forall r z, ZdRdiDefU.dsk_rdi r z -> ds_level r = 0 -> ds_sym_next r = 0.
Proof.
  intros r z (_ & D0 & DG & _) L0.
  destruct (Z.eq_dec (ds_gzhead r) 0) as [G | G].
  - destruct (D0 G) as (_ & I).
    assert (E : ds_level (zin r) = ds_level r /\ ds_sym_next (zin r) = ds_sym_next r) by (destruct r; split; reflexivity).
    destruct E as (E1 & E2). rewrite <- E2. apply (di_sn0 _ _ _ _ I). rewrite E1. exact L0.
  - destruct (DG G) as ((DI1 & _) & _). destruct DI1 as (_ & I).
    assert (E : ds_level (zin (ZdRdiDefU.r_hn r)) = ds_level r
                /\ ds_sym_next (zin (ZdRdiDefU.r_hn r)) = ds_sym_next r)
      by (unfold zin, ZdRdiDefU.r_hn, ZdRdiDefU.r_zb, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg;
          destruct (ZdRdiDefU.r_hz r); destruct r; split; reflexivity).
    destruct E as (E1 & E2). rewrite <- E2. apply (di_sn0 _ _ _ _ I). rewrite E1. exact L0.
Qed.

(** a represented state has block_start <= strstart (ZdRdiDeflU.dlazy's first part) *)
Lemma bs_rdi : forall ds z, ZdRdiDefU.dsk_rdi ds z -> ds_block_start ds <= ds_strstart ds.
Proof.
  intros ds z (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G | G].
  - exact (proj1 (ZdRdiDeflU.dlazy_DI ds (D0 G))).
  - destruct (DG G) as ((DI1 & _) & _). exact (proj1 (ZdRdiDeflU.dlazy_hn ds (ZdRdiDeflU.dlazy_DI _ DI1))).
Qed.

Theorem zblk0_ok : ZBLK0.
Proof.
  unfold ZBLK0. intros gzh ds z inb out_cap R4 RD TI TO DT BYR IL OC BAD HP NUL BYX.
  destruct (Z.eq_dec (ds_level ds) 0) as [L0 | L0].
  - (* level 0: the result's DI empties the symbols *)
    right; left.
    pose proof (ZdRdiDeflU.rdi_deflate_ok gzh ds z inb out_cap Z_BLOCK R4 RD TI TO DT BYR IL OC
                  ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia) BAD HP NUL BYX) as RR.
    assert (LR : ds_level (fst (deflate_gm gzh ds (mkZCall inb out_cap z) Z_BLOCK)) = 0)
      by (rewrite ZdDeflResGU.gm_fstG, ZdCpTopU.level_core_g; destruct ds; exact L0).
    exact (sn0_rdi _ _ RR LR).
  - (* a nonzero level *)
    apply ZdZbCoreU.zblk0_model; [unfold Z_BLOCK, Z_NO_FLUSH; lia | exact L0 | exact (bs_rdi ds z RD)].
Qed.
