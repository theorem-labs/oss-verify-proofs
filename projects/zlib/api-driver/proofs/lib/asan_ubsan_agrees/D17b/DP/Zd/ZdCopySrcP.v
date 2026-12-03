(* NOT THE ROW OWNER's EDITION; for        's /             's YES.        (                ),           , by
               's word (after          ), in trial tree tfb only: the owners' text          with TWO lines changed
   and nothing else: `Require PA_keepC` -> `Require PA_wviewP` (          's Orig/DP/Sp/PA_wviewP.v           the
   same lemma rw_cb_of_wviewP, moved byte for byte out of the keep closed form) and the one name at its one use.
   WHY: PA_keepC (the keep site's closed form in the patched shape) has no product on the no-patch image, and this
   Require alone put the plain records ZD2 and ZC and deflateCopy's closed form behind it. UNREAD. *)
(*         (zlib 1.4,           , HAND-OFF ZdCopy-P): the P twin of             's 1.4                  (        ) by
   the image's module renames only (                 DPImg, ZRepP, AddrP, DS6p, PA_keepC, ZdRepP / ZdFrameP /
   ZdInitRepP, ZdCopyRawP, ZiCopyWalkP); the record is P's own 1.4 dcs (ZdCopyRawP, D3). The U text's comment follows. *)
(* (U) unit-d (Part D, deflateCopy U,           ): deflateCopy LAYER D, part 2: the source as Layer A reads it. From the
   source stream's representation (ZdRepP.srep_at at pv, struct S, pointers p): its struct as ZdCopyRawP.dc_cells (the
   DS6u cells deflateCopy reads, the byte runs between them read from memory: the struct is writable, outside the
   image).
   zlib 1.4 (                       , the deflateCopy re-walk on U): dc_src / src_dc rebuilt for D35's 35-cell
   record (the six cells 1.4 reads that 1.3.1 did not). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require PA_wviewP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdFrameP ZdInitRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdCopyRawP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** a byte run inside a writable range outside the image *)
Lemma cb_of_wr : forall (m : mem) A n a (k : nat), wr_at psegs m A n -> A <= a -> a + Z.of_nat k <= A + n ->
  (A + n <= AddrP.img_lo \/ AddrP.img_hi <= A) -> exists bs, rw_cells psegs m a [CB k bs].
Proof.
  intros m A n a k (W0 & W1 & W) L1 L2 IM.
  apply PA_wviewP.rw_cb_of_wviewP; [lia | lia | lia |].
  intros x Hx. replace x with (A + (x - A)) by lia. apply W. lia.
Qed.

(** one cell in front of a cell list *)
Lemma cons2_at : forall (m : mem) A c cs A', rw_cells psegs m A [c] -> rw_cells psegs m A' cs ->
  A' = A + Z.of_nat (csize c) -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A c cs A' H1 H2 E. change (c :: cs) with ([c] ++ cs). apply Startup_kit.rw_cells_app. split; [exact H1|].
  cbn [cells_size]. rewrite Nat.add_0_r. rewrite <- E. exact H2.
Qed.

(** the source's dcs: the cells deflateCopy reads, at the representation's values (zlib 1.4,                         
    D35's 35-cell record: pending (40), strstart (172), sym_next (5900), insert (5932), high_water (5952) and slid
    (5960) are cells too; DSLayout's fields 5, 27, 50, 55, 58, 59) *)
Definition dc_src (ds : deflate_state) (p : DSLayout.ds_ptrs) (S : Z)
    (b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14 : list byte) : dcs :=
  DCS (DSLayout.p_strm p) (ds_status ds) b1 (DSLayout.p_pending_buf p) b2
      (DSLayout.p_pending_buf p + ds_pending_out ds) (ds_pending ds) b3 (ds_w_size ds) b4 (DSLayout.p_window p) b5
      (DSLayout.p_prev p) (DSLayout.p_head p) b6 (ds_hash_size ds) b6a (ds_strstart ds) b7 (S + 212) b8 (S + 2504) b9
      (S + 2748) b10 b11 (DSLayout.p_pending_buf p + ds_lit_bufsize ds) (ds_lit_bufsize ds) (ds_sym_next ds) b12
      (ds_insert ds) b13 (ds_high_water ds) (ds_slid ds) b14.

Lemma src_dc : forall (m : mem) L HA pv z ds S p gh, ZdRepP.srep_at m L HA pv z ds S p gh ->
  exists b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14,
    rw_cells psegs m S (dc_cells (dc_src ds p S b1 b2 b3 b4 b5 b6 b6a b7 b8 b9 b10 b11 b12 b13 b14)).
Proof.
  intros m L HA pv z ds S p gh H.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB & BLK & WR & AP & INV).
  destruct WR as (WS & _). unfold DS6p.ds6p_SIZE in WS.
  assert (IMS : S + 5968 <= AddrP.img_lo \/ AddrP.img_hi <= S).
  { unfold ZdRepP.dsk_inv in INV. destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & _).
    unfold DS6p.ds6p_SIZE in IS. lia. }
  unfold DS6p.ds6p_scalars, DS6p.ds6p_vals, DSLayout.dsl_vals, DS6p.ds6p_layout, DSLayout.dsl_layout in SC.
  cbn [MemRel.fields] in SC. unfold DPImg.psegs in SC.
  destruct SC as (F0 & F1 & F2 & _ & F4 & F5 & _ & _ & _ & _ & _ & F11 & _ & _ & F14 & _ & F16 & F17 & _ & F19
                  & _ & _ & _ & _ & _ & _ & _ & F27 & _ & _ & _ & _ & _ & _ & _ & _ & _ & F37 & _ & _ & F40 & _ & _ & F43
                  & _ & _ & _ & _ & F48 & F49 & F50 & _ & _ & _ & _ & F55 & _ & _ & F58 & F59 & _).
  cbn [ds_status ds_pending_out ds_pending ds_w_size ds_hash_size ds_strstart ds_lit_bufsize ds_sym_next ds_insert
       ds_high_water ds_slid set_gzhead] in F1, F4, F5, F11, F19, F27, F48, F49, F50, F55, F58, F59.
  assert (W8 : forall o, 0 <= o -> o + 8 <= 5968 -> wr_at psegs m (S + o) 8)
    by (intros o O1 O2; eapply ZdFrameP.wr_at_sub; [exact WS | lia | lia | lia]).
  assert (W4 : forall o, 0 <= o -> o + 4 <= 5968 -> wr_at psegs m (S + o) 4)
    by (intros o O1 O2; eapply ZdFrameP.wr_at_sub; [exact WS | lia | lia | lia]).
  pose proof (ZdInitRepP.cell_rw8 m _ _ F0 (W8 0 ltac:(lia) ltac:(lia))) as P0.
  pose proof (ZdInitRepP.cell_rw4 m _ _ F1 (W4 8 ltac:(lia) ltac:(lia))) as P1.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F2 (W8 16 ltac:(lia) ltac:(lia))) as P2.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F4 (W8 32 ltac:(lia) ltac:(lia))) as P4.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F5 (W8 40 ltac:(lia) ltac:(lia))) as P5.
  pose proof (ZdInitRepP.cell_rw4 m _ _ F11 (W4 80 ltac:(lia) ltac:(lia))) as P11.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F14 (W8 96 ltac:(lia) ltac:(lia))) as P14.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F16 (W8 112 ltac:(lia) ltac:(lia))) as P16.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F17 (W8 120 ltac:(lia) ltac:(lia))) as P17.
  pose proof (ZdInitRepP.cell_rw4 m _ _ F19 (W4 132 ltac:(lia) ltac:(lia))) as P19.
  pose proof (ZdInitRepP.cell_rw4 m _ _ F27 (W4 172 ltac:(lia) ltac:(lia))) as P27.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F37 (W8 2904 ltac:(lia) ltac:(lia))) as P37.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F40 (W8 2928 ltac:(lia) ltac:(lia))) as P40.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F43 (W8 2952 ltac:(lia) ltac:(lia))) as P43.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F48 (W8 5888 ltac:(lia) ltac:(lia))) as P48.
  pose proof (ZdInitRepP.cell_rw4 m _ _ F49 (W4 5896 ltac:(lia) ltac:(lia))) as P49.
  pose proof (ZdInitRepP.cell_rw4 m _ _ F50 (W4 5900 ltac:(lia) ltac:(lia))) as P50.
  pose proof (ZdInitRepP.cell_rw4 m _ _ F55 (W4 5932 ltac:(lia) ltac:(lia))) as P55.
  pose proof (ZdInitRepP.cell_rw8 m _ _ F58 (W8 5952 ltac:(lia) ltac:(lia))) as P58.
  pose proof (ZdInitRepP.cell_rw4 m _ _ F59 (W4 5960 ltac:(lia) ltac:(lia))) as P59.
  clear F0 F1 F2 F4 F5 F11 F14 F16 F17 F19 F27 F37 F40 F43 F48 F49 F50 F55 F58 F59.
  rewrite Z.add_0_r in P0.
  destruct (cb_of_wr m S 5968 (S + 12) 4 WS ltac:(lia) ltac:(lia) IMS) as (b1 & B1).
  destruct (cb_of_wr m S 5968 (S + 24) 8 WS ltac:(lia) ltac:(lia) IMS) as (b2 & B2).
  destruct (cb_of_wr m S 5968 (S + 48) 32 WS ltac:(lia) ltac:(lia) IMS) as (b3 & B3).
  destruct (cb_of_wr m S 5968 (S + 84) 12 WS ltac:(lia) ltac:(lia) IMS) as (b4 & B4).
  destruct (cb_of_wr m S 5968 (S + 104) 8 WS ltac:(lia) ltac:(lia) IMS) as (b5 & B5).
  destruct (cb_of_wr m S 5968 (S + 128) 4 WS ltac:(lia) ltac:(lia) IMS) as (b6 & B6).
  destruct (cb_of_wr m S 5968 (S + 136) 36 WS ltac:(lia) ltac:(lia) IMS) as (b6a & B6a).
  destruct (cb_of_wr m S 5968 (S + 176) 2728 WS ltac:(lia) ltac:(cbn; lia) IMS) as (b7 & B7).
  destruct (cb_of_wr m S 5968 (S + 2912) 16 WS ltac:(lia) ltac:(lia) IMS) as (b8 & B8).
  destruct (cb_of_wr m S 5968 (S + 2936) 16 WS ltac:(lia) ltac:(lia) IMS) as (b9 & B9).
  destruct (cb_of_wr m S 5968 (S + 2960) 48 WS ltac:(lia) ltac:(lia) IMS) as (b10 & B10).
  destruct (cb_of_wr m S 5968 (S + 3008) 2880 WS ltac:(lia) ltac:(cbn; lia) IMS) as (b11 & B11).
  destruct (cb_of_wr m S 5968 (S + 5904) 28 WS ltac:(lia) ltac:(lia) IMS) as (b12 & B12).
  destruct (cb_of_wr m S 5968 (S + 5936) 16 WS ltac:(lia) ltac:(lia) IMS) as (b13 & B13).
  destruct (cb_of_wr m S 5968 (S + 5964) 4 WS ltac:(lia) ltac:(lia) IMS) as (b14 & B14).
  exists b1, b2, b3, b4, b5, b6, b6a, b7, b8, b9, b10, b11, b12, b13, b14.
  unfold dc_cells, dc_src. cbn [c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b6a
                                c_ss c_b7 c_ld c_b8 c_dd c_b9 c_bd c_b10 c_b11 c_sb c_lb c_sn c_b12 c_ins c_b13 c_hw c_sl
                                c_b14].
  eapply (cons2_at m S _ _ (S + 8)); [exact P0 | | reflexivity].
  eapply (cons2_at m (S + 8) _ _ (S + 12)); [exact P1 | | cbn; lia].
  eapply (cons2_at m (S + 12) _ _ (S + 16)); [exact B1 | | cbn; lia].
  eapply (cons2_at m (S + 16) _ _ (S + 24)); [exact P2 | | cbn; lia].
  eapply (cons2_at m (S + 24) _ _ (S + 32)); [exact B2 | | cbn; lia].
  eapply (cons2_at m (S + 32) _ _ (S + 40)); [exact P4 | | cbn; lia].
  eapply (cons2_at m (S + 40) _ _ (S + 48)); [exact P5 | | cbn; lia].
  eapply (cons2_at m (S + 48) _ _ (S + 80)); [exact B3 | | cbn; lia].
  eapply (cons2_at m (S + 80) _ _ (S + 84)); [exact P11 | | cbn; lia].
  eapply (cons2_at m (S + 84) _ _ (S + 96)); [exact B4 | | cbn; lia].
  eapply (cons2_at m (S + 96) _ _ (S + 104)); [exact P14 | | cbn; lia].
  eapply (cons2_at m (S + 104) _ _ (S + 112)); [exact B5 | | cbn; lia].
  eapply (cons2_at m (S + 112) _ _ (S + 120)); [exact P16 | | cbn; lia].
  eapply (cons2_at m (S + 120) _ _ (S + 128)); [exact P17 | | cbn; lia].
  eapply (cons2_at m (S + 128) _ _ (S + 132)); [exact B6 | | cbn; lia].
  eapply (cons2_at m (S + 132) _ _ (S + 136)); [exact P19 | | cbn; lia].
  eapply (cons2_at m (S + 136) _ _ (S + 172)); [exact B6a | | cbn; lia].
  eapply (cons2_at m (S + 172) _ _ (S + 176)); [exact P27 | | cbn; lia].
  eapply (cons2_at m (S + 176) _ _ (S + 2904)); [exact B7 | | cbn; lia].
  eapply (cons2_at m (S + 2904) _ _ (S + 2912)); [exact P37 | | cbn; lia].
  eapply (cons2_at m (S + 2912) _ _ (S + 2928)); [exact B8 | | cbn; lia].
  eapply (cons2_at m (S + 2928) _ _ (S + 2936)); [exact P40 | | cbn; lia].
  eapply (cons2_at m (S + 2936) _ _ (S + 2952)); [exact B9 | | cbn; lia].
  eapply (cons2_at m (S + 2952) _ _ (S + 2960)); [exact P43 | | cbn; lia].
  eapply (cons2_at m (S + 2960) _ _ (S + 3008)); [exact B10 | | cbn; lia].
  eapply (cons2_at m (S + 3008) _ _ (S + 5888)); [exact B11 | | cbn; lia].
  eapply (cons2_at m (S + 5888) _ _ (S + 5896)); [exact P48 | | cbn; lia].
  eapply (cons2_at m (S + 5896) _ _ (S + 5900)); [exact P49 | | cbn; lia].
  eapply (cons2_at m (S + 5900) _ _ (S + 5904)); [exact P50 | | cbn; lia].
  eapply (cons2_at m (S + 5904) _ _ (S + 5932)); [exact B12 | | cbn; lia].
  eapply (cons2_at m (S + 5932) _ _ (S + 5936)); [exact P55 | | cbn; lia].
  eapply (cons2_at m (S + 5936) _ _ (S + 5952)); [exact B13 | | cbn; lia].
  eapply (cons2_at m (S + 5952) _ _ (S + 5960)); [exact P58 | | cbn; lia].
  eapply (cons2_at m (S + 5960) _ _ (S + 5964)); [exact P59 | exact B14 | cbn; lia].
Qed.

(** the source z_stream as the walks read it (ZiCopyWalkP.zs_cells: state, zalloc, zfree, opaque, the rest as bytes) *)
Lemma src_zs : forall (m : mem) pv S z, zsrep m pv S z -> wr_at psegs m pv 112 ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  exists z0 z1, rw_cells psegs m pv (ZiCopyWalkP.zs_cells z0 S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0 z1).
Proof.
  intros m pv S z ZS W IM.
  unfold zsrep, zsrep_hz in ZS. destruct ZS as (C1 & C2 & C3 & C4 & _).
  destruct (cb_of_wr m pv 112 pv 56 W ltac:(lia) ltac:(lia) IM) as (z0 & Z0).
  destruct (cb_of_wr m pv 112 (pv + 88) 24 W ltac:(lia) ltac:(lia) IM) as (z1 & Z1).
  exists z0, z1. unfold ZiCopyWalkP.zs_cells.
  eapply (cons2_at m pv _ _ (pv + 56)); [exact Z0 | | cbn; lia].
  eapply (cons2_at m (pv + 56) _ _ (pv + 64)); [exact C1 | | cbn; lia].
  eapply (cons2_at m (pv + 64) _ _ (pv + 72)); [exact C2 | | cbn; lia].
  eapply (cons2_at m (pv + 72) _ _ (pv + 80)); [exact C3 | | cbn; lia].
  eapply (cons2_at m (pv + 80) _ _ (pv + 88)); [exact C4 | exact Z1 | cbn; lia].
Qed.

(** the source's four arrays as bytes (each writable, outside the image), at the sizes deflateCopy copies *)
Lemma src_arrs : forall (m : mem) L HA pv z ds S p gh, ZdRepP.srep_at m L HA pv z ds S p gh ->
  exists wsrc psrc hsrc bsrc,
    rw_cells psegs m (DSLayout.p_window p) [CB (Z.to_nat (2 * ds_w_size ds)) wsrc]
    /\ rw_cells psegs m (DSLayout.p_prev p) [CB (Z.to_nat (2 * ds_w_size ds)) psrc]
    /\ rw_cells psegs m (DSLayout.p_head p) [CB (Z.to_nat (2 * ds_hash_size ds)) hsrc]
    /\ rw_cells psegs m (DSLayout.p_pending_buf p) [CB (Z.to_nat (4 * ds_lit_bufsize ds)) bsrc].
Proof.
  intros m L HA pv z ds S p gh H.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB & BLK & WR & AP & INV).
  unfold ZdRepP.dsizesP in DSZ.
  destruct DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
  destruct WR as (_ & WW & WP & WH & WB & _).
  unfold ZdRepP.dsk_inv in INV.
  destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IW & _ & IP & _ & IH & _ & IB & _).
  assert (WS2 : 0 < 2 ^ ds_w_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (HS2 : 0 < 2 ^ ds_hash_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (LB2 : 0 < 2 ^ (ds_hash_bits ds - 1)) by (apply Z.pow_pos_nonneg; lia).
  destruct (cb_of_wr m _ _ (DSLayout.p_window p) (Z.to_nat (2 * ds_w_size ds)) WW ltac:(lia)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia)) as (wsrc & W1).
  destruct (cb_of_wr m _ _ (DSLayout.p_prev p) (Z.to_nat (2 * ds_w_size ds)) WP ltac:(lia)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia)) as (psrc & P1).
  destruct (cb_of_wr m _ _ (DSLayout.p_head p) (Z.to_nat (2 * ds_hash_size ds)) WH ltac:(lia)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia)) as (hsrc & H1).
  destruct (cb_of_wr m _ _ (DSLayout.p_pending_buf p) (Z.to_nat (4 * ds_lit_bufsize ds)) WB ltac:(lia)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia)) as (bsrc & B1).
  exists wsrc, psrc, hsrc, bsrc. exact (conj W1 (conj P1 (conj H1 B1))).
Qed.
