(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan arm 12's DCOPY, layer D, r0           ;        's        split, D1 - D3): the source as layer A reads
   it, at ZdRepA's representation (srep_defA_at_hz, the hooks ZA0 / ZF0, header 32): the ASan twins of unit-d's
   DU/Zd/ZdCopySrcU src_dc / src_zs / src_arrs.
   - (D1) [src_dcA]: the struct at S as A_dcCells.dc_cells of [dc_src] (the byte runs between the read fields come
     from memory: the struct is writable, above the image);
   - (D2) [src_zsA]: the z_stream at pv as A_dcCells.zs_cellsA (state, zalloc, zfree, opaque 0, the rest as bytes);
     beside        's premises it asks the stream above the image (srep_defA_at_hz's dsk_invA gives it);
   - (D3) [src_arrsA]: the four arrays as bytes, at the sizes deflateCopy copies. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

(** (D1) the source's struct as the walks read it.
                     , zlib 1.4: A_dcCells.dc_cells is the 1.4 record (pending at 40, strstart at 172, sym_next at
    5900, insert at 5932, high_water at 5952, slid at 5960; fifteen byte runs), and the slid word is the model's
    ds_slid now (the 67-field record, E1/DSLayout's cell 59), so dc_src's [sld] is ds_slid ds. Each field's cell is
    read off the scalars by its index (MemRel.fields_nth), not by one pattern over the whole list. *)
Lemma src_dcA : forall (m : mem) L HA pv z ds S p gh, ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m L HA pv z ds S p gh ->
  exists b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
    rw_cells psegs m S (dc_cells (dc_src ds p S (ds_slid ds) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)).
Proof.
  intros m L HA pv z ds S p gh H.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB & BLK & WR & AP & INV
                 & SHA).
  destruct WR as (WS & _). unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in WS.
  assert (IMS : S + 5968 <= AddrAU.img_lo \/ AddrAU.img_hi <= S).
  { unfold ZdRepA.dsk_invA in INV. destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & _). lia. }
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 0 0 8%nat _ SC eq_refl eq_refl) as F0.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 1 8 4%nat _ SC eq_refl eq_refl) as F1.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 2 16 8%nat _ SC eq_refl eq_refl) as F2.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 4 32 8%nat _ SC eq_refl eq_refl) as F4.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 5 40 8%nat _ SC eq_refl eq_refl) as F5.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 11 80 4%nat _ SC eq_refl eq_refl) as F11.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 14 96 8%nat _ SC eq_refl eq_refl) as F14.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 16 112 8%nat _ SC eq_refl eq_refl) as F16.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 17 120 8%nat _ SC eq_refl eq_refl) as F17.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 19 132 4%nat _ SC eq_refl eq_refl) as F19.
  pose proof (DS6a.ds6a_strstart _ _ _ _ SC) as F27.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 37 2904 8%nat _ SC eq_refl eq_refl) as F37.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 40 2928 8%nat _ SC eq_refl eq_refl) as F40.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 43 2952 8%nat _ SC eq_refl eq_refl) as F43.
  pose proof (DS6a.ds6a_sym_buf _ _ _ _ SC) as F48.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 49 5896 4%nat _ SC eq_refl eq_refl) as F49.
  pose proof (DS6a.ds6a_sym_next _ _ _ _ SC) as F50.
  pose proof (DS6a.ds6a_insert _ _ _ _ SC) as F55.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 58 5952 8%nat _ SC eq_refl eq_refl) as F58.
  pose proof (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 59 5960 4%nat _ SC eq_refl eq_refl) as F59.
  cbn [ds_status ds_pending_out ds_pending ds_w_size ds_hash_size ds_strstart ds_lit_bufsize ds_sym_next ds_insert
       ds_high_water ds_slid set_gzhead] in F1, F4, F5, F11, F19, F27, F48, F49, F50, F55, F58, F59.
  unfold Segs6a.s6a_segs in F0, F1, F2, F4, F5, F11, F14, F16, F17, F19, F27, F37, F40, F43, F48, F49, F50, F55, F58,
    F59.
  assert (W8 : forall o, 0 <= o -> o + 8 <= 5968 -> wr_at psegs m (S + o) 8)
    by (intros o O1 O2; eapply wr_at_subA; [exact WS | lia | lia | lia]).
  assert (W4 : forall o, 0 <= o -> o + 4 <= 5968 -> wr_at psegs m (S + o) 4)
    by (intros o O1 O2; eapply wr_at_subA; [exact WS | lia | lia | lia]).
  pose proof (cell_rw8A m _ _ F0 (W8 0 ltac:(lia) ltac:(lia))) as P0.
  pose proof (cell_rw4A m _ _ F1 (W4 8 ltac:(lia) ltac:(lia))) as P1.
  pose proof (cell_rw8A m _ _ F2 (W8 16 ltac:(lia) ltac:(lia))) as P2.
  pose proof (cell_rw8A m _ _ F4 (W8 32 ltac:(lia) ltac:(lia))) as P4.
  pose proof (cell_rw8A m _ _ F5 (W8 40 ltac:(lia) ltac:(lia))) as P5.
  pose proof (cell_rw4A m _ _ F11 (W4 80 ltac:(lia) ltac:(lia))) as P11.
  pose proof (cell_rw8A m _ _ F14 (W8 96 ltac:(lia) ltac:(lia))) as P14.
  pose proof (cell_rw8A m _ _ F16 (W8 112 ltac:(lia) ltac:(lia))) as P16.
  pose proof (cell_rw8A m _ _ F17 (W8 120 ltac:(lia) ltac:(lia))) as P17.
  pose proof (cell_rw4A m _ _ F19 (W4 132 ltac:(lia) ltac:(lia))) as P19.
  pose proof (cell_rw4A m _ _ F27 (W4 172 ltac:(lia) ltac:(lia))) as P27.
  pose proof (cell_rw8A m _ _ F37 (W8 2904 ltac:(lia) ltac:(lia))) as P37.
  pose proof (cell_rw8A m _ _ F40 (W8 2928 ltac:(lia) ltac:(lia))) as P40.
  pose proof (cell_rw8A m _ _ F43 (W8 2952 ltac:(lia) ltac:(lia))) as P43.
  pose proof (cell_rw8A m _ _ F48 (W8 5888 ltac:(lia) ltac:(lia))) as P48.
  pose proof (cell_rw4A m _ _ F49 (W4 5896 ltac:(lia) ltac:(lia))) as P49.
  pose proof (cell_rw4A m _ _ F50 (W4 5900 ltac:(lia) ltac:(lia))) as P50.
  pose proof (cell_rw4A m _ _ F55 (W4 5932 ltac:(lia) ltac:(lia))) as P55.
  pose proof (cell_rw8A m _ _ F58 (W8 5952 ltac:(lia) ltac:(lia))) as P58.
  pose proof (cell_rw4A m _ _ F59 (W4 5960 ltac:(lia) ltac:(lia))) as P59.
  clear F0 F1 F2 F4 F5 F11 F14 F16 F17 F19 F27 F37 F40 F43 F48 F49 F50 F55 F58 F59.
  rewrite Z.add_0_r in P0.
  destruct (cb_of_wrA m S 5968 (S + 12) 4 WS ltac:(lia) ltac:(lia) IMS) as (b1 & B1).
  destruct (cb_of_wrA m S 5968 (S + 24) 8 WS ltac:(lia) ltac:(lia) IMS) as (b2 & B2).
  destruct (cb_of_wrA m S 5968 (S + 48) 32 WS ltac:(lia) ltac:(lia) IMS) as (b3 & B3).
  destruct (cb_of_wrA m S 5968 (S + 84) 12 WS ltac:(lia) ltac:(lia) IMS) as (b4 & B4).
  destruct (cb_of_wrA m S 5968 (S + 104) 8 WS ltac:(lia) ltac:(lia) IMS) as (b5 & B5).
  destruct (cb_of_wrA m S 5968 (S + 128) 4 WS ltac:(lia) ltac:(lia) IMS) as (b6 & B6).
  destruct (cb_of_wrA m S 5968 (S + 136) 36 WS ltac:(lia) ltac:(lia) IMS) as (b7 & B7).
  destruct (cb_of_wrA m S 5968 (S + 176) 2728 WS ltac:(lia) ltac:(cbn; lia) IMS) as (b8 & B8).
  destruct (cb_of_wrA m S 5968 (S + 2912) 16 WS ltac:(lia) ltac:(lia) IMS) as (b9 & B9).
  destruct (cb_of_wrA m S 5968 (S + 2936) 16 WS ltac:(lia) ltac:(lia) IMS) as (b10 & B10).
  destruct (cb_of_wrA m S 5968 (S + 2960) 48 WS ltac:(lia) ltac:(lia) IMS) as (b11 & B11).
  destruct (cb_of_wrA m S 5968 (S + 3008) 2880 WS ltac:(lia) ltac:(cbn; lia) IMS) as (b12 & B12).
  destruct (cb_of_wrA m S 5968 (S + 5904) 28 WS ltac:(lia) ltac:(lia) IMS) as (b13 & B13).
  destruct (cb_of_wrA m S 5968 (S + 5936) 16 WS ltac:(lia) ltac:(lia) IMS) as (b14 & B14).
  destruct (cb_of_wrA m S 5968 (S + 5964) 4 WS ltac:(lia) ltac:(lia) IMS) as (b15 & B15).
  exists b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15.
  unfold dc_cells, dc_src.
  cbn [c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b7 c_ss c_b8 c_ld c_b9
       c_dd c_b10 c_bd c_b11 c_b12 c_sb c_lb c_sn c_b13 c_ins c_b14 c_hw c_sld c_b15].
  eapply (cons2_atA m S _ _ (S + 8)); [exact P0 | | reflexivity].
  eapply (cons2_atA m (S + 8) _ _ (S + 12)); [exact P1 | | cbn; lia].
  eapply (cons2_atA m (S + 12) _ _ (S + 16)); [exact B1 | | cbn; lia].
  eapply (cons2_atA m (S + 16) _ _ (S + 24)); [exact P2 | | cbn; lia].
  eapply (cons2_atA m (S + 24) _ _ (S + 32)); [exact B2 | | cbn; lia].
  eapply (cons2_atA m (S + 32) _ _ (S + 40)); [exact P4 | | cbn; lia].
  eapply (cons2_atA m (S + 40) _ _ (S + 48)); [exact P5 | | cbn; lia].
  eapply (cons2_atA m (S + 48) _ _ (S + 80)); [exact B3 | | cbn; lia].
  eapply (cons2_atA m (S + 80) _ _ (S + 84)); [exact P11 | | cbn; lia].
  eapply (cons2_atA m (S + 84) _ _ (S + 96)); [exact B4 | | cbn; lia].
  eapply (cons2_atA m (S + 96) _ _ (S + 104)); [exact P14 | | cbn; lia].
  eapply (cons2_atA m (S + 104) _ _ (S + 112)); [exact B5 | | cbn; lia].
  eapply (cons2_atA m (S + 112) _ _ (S + 120)); [exact P16 | | cbn; lia].
  eapply (cons2_atA m (S + 120) _ _ (S + 128)); [exact P17 | | cbn; lia].
  eapply (cons2_atA m (S + 128) _ _ (S + 132)); [exact B6 | | cbn; lia].
  eapply (cons2_atA m (S + 132) _ _ (S + 136)); [exact P19 | | cbn; lia].
  eapply (cons2_atA m (S + 136) _ _ (S + 172)); [exact B7 | | cbn; lia].
  eapply (cons2_atA m (S + 172) _ _ (S + 176)); [exact P27 | | cbn; lia].
  eapply (cons2_atA m (S + 176) _ _ (S + 2904)); [exact B8 | | cbn; lia].
  eapply (cons2_atA m (S + 2904) _ _ (S + 2912)); [exact P37 | | cbn; lia].
  eapply (cons2_atA m (S + 2912) _ _ (S + 2928)); [exact B9 | | cbn; lia].
  eapply (cons2_atA m (S + 2928) _ _ (S + 2936)); [exact P40 | | cbn; lia].
  eapply (cons2_atA m (S + 2936) _ _ (S + 2952)); [exact B10 | | cbn; lia].
  eapply (cons2_atA m (S + 2952) _ _ (S + 2960)); [exact P43 | | cbn; lia].
  eapply (cons2_atA m (S + 2960) _ _ (S + 3008)); [exact B11 | | cbn; lia].
  eapply (cons2_atA m (S + 3008) _ _ (S + 5888)); [exact B12 | | cbn; lia].
  eapply (cons2_atA m (S + 5888) _ _ (S + 5896)); [exact P48 | | cbn; lia].
  eapply (cons2_atA m (S + 5896) _ _ (S + 5900)); [exact P49 | | cbn; lia].
  eapply (cons2_atA m (S + 5900) _ _ (S + 5904)); [exact P50 | | cbn; lia].
  eapply (cons2_atA m (S + 5904) _ _ (S + 5932)); [exact B13 | | cbn; lia].
  eapply (cons2_atA m (S + 5932) _ _ (S + 5936)); [exact P55 | | cbn; lia].
  eapply (cons2_atA m (S + 5936) _ _ (S + 5952)); [exact B14 | | cbn; lia].
  eapply (cons2_atA m (S + 5952) _ _ (S + 5960)); [exact P58 | | cbn; lia].
  eapply (cons2_atA m (S + 5960) _ _ (S + 5964)); [exact P59 | exact B15 | cbn; lia].
Qed.

(** (D2) the source z_stream as the walks read it *)
Lemma src_zsA : forall (m : mem) pv S z, ZRepA.zsrepA ZdRepA.zmsg_defA ZA0 ZF0 m pv S z -> Mem.wr_at psegs m pv 112 ->
  AddrAU.img_hi <= pv ->
  exists z0 z1, rw_cells psegs m pv (zs_cellsA z0 S ZA0 ZF0 0 z1).
Proof.
  intros m pv S z ZS W IM.
  destruct ZS as (C1 & C2 & C3 & C4 & _).
  destruct (cb_of_wrA m pv 112 pv 56 W ltac:(lia) ltac:(lia) ltac:(right; exact IM)) as (z0 & Z0).
  destruct (cb_of_wrA m pv 112 (pv + 88) 24 W ltac:(lia) ltac:(lia) ltac:(right; exact IM)) as (z1 & Z1).
  exists z0, z1. unfold zs_cellsA.
  eapply (cons2_atA m pv _ _ (pv + 56)); [exact Z0 | | cbn; lia].
  eapply (cons2_atA m (pv + 56) _ _ (pv + 64)); [exact C1 | | cbn; lia].
  eapply (cons2_atA m (pv + 64) _ _ (pv + 72)); [exact C2 | | cbn; lia].
  eapply (cons2_atA m (pv + 72) _ _ (pv + 80)); [exact C3 | | cbn; lia].
  eapply (cons2_atA m (pv + 80) _ _ (pv + 88)); [exact C4 | exact Z1 | cbn; lia].
Qed.

(** (D3) the source's four arrays as bytes, at the sizes deflateCopy copies *)
Lemma src_arrsA : forall (m : mem) L HA pv z ds S p gh, ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m L HA pv z ds S p gh ->
  exists wsrc psrc hsrc bsrc,
    rw_cells psegs m (DSLayout.p_window p) [CB (Z.to_nat (2 * ds_w_size ds)) wsrc]
    /\ rw_cells psegs m (DSLayout.p_prev p) [CB (Z.to_nat (2 * ds_w_size ds)) psrc]
    /\ rw_cells psegs m (DSLayout.p_head p) [CB (Z.to_nat (2 * ds_hash_size ds)) hsrc]
    /\ rw_cells psegs m (DSLayout.p_pending_buf p) [CB (Z.to_nat (4 * ds_lit_bufsize ds)) bsrc].
Proof.
  intros m L HA pv z ds S p gh H.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB & BLK & WR & AP & INV
                 & SHA).
  unfold ZdRepA.dsizesA in DSZ.
  destruct DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
  destruct WR as (_ & WW & WP & WH & WB & _).
  unfold ZdRepA.dsk_invA in INV.
  destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IW & _ & _ & _ & IP & _ & _ & _ & IH & _ & _
                   & _ & IB & _).
  assert (WS2 : 0 < 2 ^ ds_w_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (HS2 : 0 < 2 ^ ds_hash_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (LB2 : 0 < 2 ^ (ds_hash_bits ds - 1)) by (apply Z.pow_pos_nonneg; lia).
  destruct (cb_of_wrA m _ _ (DSLayout.p_window p) (Z.to_nat (2 * ds_w_size ds)) WW ltac:(lia)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia)) as (wsrc & W1).
  destruct (cb_of_wrA m _ _ (DSLayout.p_prev p) (Z.to_nat (2 * ds_w_size ds)) WP ltac:(lia)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia)) as (psrc & P1).
  destruct (cb_of_wrA m _ _ (DSLayout.p_head p) (Z.to_nat (2 * ds_hash_size ds)) WH ltac:(lia)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia)) as (hsrc & H1).
  destruct (cb_of_wrA m _ _ (DSLayout.p_pending_buf p) (Z.to_nat (4 * ds_lit_bufsize ds)) WB ltac:(lia)
              ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia)) as (bsrc & B1).
  exists wsrc, psrc, hsrc, bsrc. exact (conj W1 (conj P1 (conj H1 B1))).
Qed.
