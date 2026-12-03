(*         (ASan arm 12's DCOPY, r0           ;            two seats,         +        ): THE INTERFACE between
   deflateCopy's machine walks (layer A,          DUA/Zd/A_dcStmt + walks) and the copy's representation (layer D,
          ): unit-d's U record shapes (DU/Zd/ZdCopyRawU, ZdCopySrcU, ZdCopyRep2U; DU/Zi/ZiCopyWalkU.zs_cells) restated
   word for word without the U image, so the ASan files import no DU image module.
   - [dcs] / [dc_cells]: the deflate_state's 5968 bytes as deflateCopy reads and writes them, source and copy alike;
   - [dc_set] and the per-store updates; [dc_copy]: the copy's record when deflateCopy returns Z_OK;
   - [dc_src]: the source's record read off its model state, its pointers and its struct's address;
   - [zs_cellsA]: the z_stream's 112 bytes as the copy reads them (state, zalloc, zfree, opaque, the two byte runs).
   Definitions only.
   zlib 1.4 (                 ; the 1.4 ASan link's deflateCopy,                   ): the state is 5968 bytes and
   deflateCopy reads more of it, because it copies each buffer only as far as it is in use. The record names, beside
   the 1.3.1 fields (strm 0, status 8, pending_buf 16, pending_out 32, w_size 80, window 96, prev 112, head 120,
   hash_size 132, the three dyn_tree 2904 / 2928 / 2952, sym_buf 5888, lit_bufsize 5896): pending (40, 8 bytes),
   strstart (172), sym_next (5900), insert (5932), high_water (5952, 8 bytes) and slid (5960). The byte runs between
   them are renumbered c_b1 .. c_b15. (The U twin                      is still the 1.3.1 record;        owns it.) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
Import ListNotations.
Open Scope Z_scope.

(** the z_stream's 112 bytes: 56 bytes, state, zalloc, zfree, opaque, 24 bytes (U's ZiCopyWalkU.zs_cells) *)
Definition zs_cellsA (z0 : list byte) (state za zf opq : Z) (z1 : list byte) : list cell :=
  [CB 56 z0; C8 (Z_to_bv 64 state); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 opq); CB 24 z1].

(** the deflate_state's record as the 1.4 deflateCopy reads and writes it *)
Record dcs : Type := DCS {
  c_strm : Z; c_st : Z; c_b1 : list byte; c_pb : Z; c_b2 : list byte; c_po : Z; c_pn : Z; c_b3 : list byte; c_ws : Z;
  c_b4 : list byte; c_win : Z; c_b5 : list byte; c_prv : Z; c_hd : Z; c_b6 : list byte; c_hs : Z; c_b7 : list byte;
  c_ss : Z; c_b8 : list byte; c_ld : Z; c_b9 : list byte; c_dd : Z; c_b10 : list byte; c_bd : Z; c_b11 : list byte;
  c_b12 : list byte; c_sb : Z; c_lb : Z; c_sn : Z; c_b13 : list byte; c_ins : Z; c_b14 : list byte; c_hw : Z;
  c_sld : Z; c_b15 : list byte }.

Definition dc_cells (c : dcs) : list cell :=
  [C8 (Z_to_bv 64 (c_strm c)); C4 (Z_to_bv 64 (c_st c)); CB 4 (c_b1 c); C8 (Z_to_bv 64 (c_pb c)); CB 8 (c_b2 c);
   C8 (Z_to_bv 64 (c_po c)); C8 (Z_to_bv 64 (c_pn c)); CB 32 (c_b3 c); C4 (Z_to_bv 64 (c_ws c)); CB 12 (c_b4 c);
   C8 (Z_to_bv 64 (c_win c)); CB 8 (c_b5 c); C8 (Z_to_bv 64 (c_prv c)); C8 (Z_to_bv 64 (c_hd c)); CB 4 (c_b6 c);
   C4 (Z_to_bv 64 (c_hs c)); CB 36 (c_b7 c); C4 (Z_to_bv 64 (c_ss c)); CB 2728 (c_b8 c);
   C8 (Z_to_bv 64 (c_ld c)); CB 16 (c_b9 c); C8 (Z_to_bv 64 (c_dd c)); CB 16 (c_b10 c);
   C8 (Z_to_bv 64 (c_bd c)); CB 48 (c_b11 c); CB 2880 (c_b12 c); C8 (Z_to_bv 64 (c_sb c)); C4 (Z_to_bv 64 (c_lb c));
   C4 (Z_to_bv 64 (c_sn c)); CB 28 (c_b13 c); C4 (Z_to_bv 64 (c_ins c)); CB 16 (c_b14 c); C8 (Z_to_bv 64 (c_hw c));
   C4 (Z_to_bv 64 (c_sld c)); CB 4 (c_b15 c)].

Lemma dc_cells_sizeA : forall c, cells_size (dc_cells c) = 5968%nat.
Proof. intros c. reflexivity. Qed.

(** the record after deflateCopy's stores: strm, the four arrays, pending_out, the three dyn_tree, sym_buf *)
Definition dc_set (c : dcs) (strm pb po win prv hd ld dd bd sb : Z) : dcs :=
  DCS strm (c_st c) (c_b1 c) pb (c_b2 c) po (c_pn c) (c_b3 c) (c_ws c) (c_b4 c) win (c_b5 c) prv hd (c_b6 c) (c_hs c)
      (c_b7 c) (c_ss c) (c_b8 c) ld (c_b9 c) dd (c_b10 c) bd (c_b11 c) (c_b12 c) sb (c_lb c) (c_sn c) (c_b13 c)
      (c_ins c) (c_b14 c) (c_hw c) (c_sld c) (c_b15 c).
(** the stores one at a time *)
Definition dc_strm (c : dcs) (strm : Z) : dcs :=
  dc_set c strm (c_pb c) (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_win (c : dcs) (W : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) W (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_prv (c : dcs) (P : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) P (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_hd (c : dcs) (H : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po c) (c_win c) (c_prv c) H (c_ld c) (c_dd c) (c_bd c) (c_sb c).
Definition dc_pbuf (c : dcs) (B : Z) : dcs :=
  dc_set c (c_strm c) B (c_po c) (c_win c) (c_prv c) (c_hd c) (c_ld c) (c_dd c) (c_bd c) (c_sb c).
(** the success tail: pending_out rebased from the source's [src], sym_buf, the three dyn_tree at the copy's NS *)
Definition dc_fin (c src : dcs) (NS B : Z) : dcs :=
  dc_set c (c_strm c) (c_pb c) (c_po src + - c_pb src + B) (c_win c) (c_prv c) (c_hd c) (NS + 212) (NS + 2504)
         (NS + 2748) (c_lb c + B).

(** the copy's record when deflateCopy returns Z_OK, from the source's *)
Definition dc_copy (cs : dcs) (pd NS W P H B : Z) : dcs :=
  dc_set cs pd B (c_po cs + - c_pb cs + B) W P H (NS + 212) (NS + 2504) (NS + 2748) (c_lb cs + B).

Lemma dc_chainA : forall cs pd NS W P H B,
  dc_fin (dc_pbuf (dc_hd (dc_prv (dc_win (dc_strm cs pd) W) P) H) B) cs NS B = dc_copy cs pd NS W P H B.
Proof. intros. reflexivity. Qed.

(** the source's record, read off its model state ds, its pointers p and its struct's address S. zlib 1.4: [sld] is
    the struct's slid word (S + 5960); the model state has no slid field yet (the lead's manifest brings it) *)
Definition dc_src (ds : deflate_state) (p : DSLayout.ds_ptrs) (S sld : Z)
    (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : list byte) : dcs :=
  DCS (DSLayout.p_strm p) (ds_status ds) b1 (DSLayout.p_pending_buf p) b2
      (DSLayout.p_pending_buf p + ds_pending_out ds) (ds_pending ds) b3 (ds_w_size ds) b4 (DSLayout.p_window p) b5
      (DSLayout.p_prev p) (DSLayout.p_head p) b6 (ds_hash_size ds) b7 (ds_strstart ds) b8 (S + 212) b9 (S + 2504) b10
      (S + 2748) b11 b12 (DSLayout.p_pending_buf p + ds_lit_bufsize ds) (ds_lit_bufsize ds) (ds_sym_next ds) b13
      (ds_insert ds) b14 (ds_high_water ds) sld b15.

(** zlib 1.4: a byte run written into a buffer's bytes at the offset [o] (deflateCopy copies each buffer only as far
    as the source uses it; the rest of the copy's buffer keeps the bytes the allocator left there) *)
Definition bblit (X : list byte) (o : Z) (src : list byte) : list byte :=
  firstn (Z.to_nat o) X ++ src ++ skipn (Z.to_nat o + length src) X.

Lemma bblit_len : forall (X : list byte) o src, (Z.to_nat o + length src <= length X)%nat ->
  length (bblit X o src) = length X.
Proof.
  intros X o src LE. unfold bblit. rewrite !app_length, firstn_length, skipn_length. lia.
Qed.
