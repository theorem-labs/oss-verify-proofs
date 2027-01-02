(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.DA_TrAlignG - the U twin (UBSan round-trip image RtImageU) of plain live                     (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D3.DA_TrAlignG — geometry unit (mmap-port's template r2) of live ZL2D3.DA_TrAlign (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live DA_TrAlign unchanged. *)
(*              D3 port (                     ) of live GzDA/DA_TrAlign.v md5                                  onto rt292 *)
(** * GzDA.DA_TrAlign: _tr_align on gzio_fuzzer's image (row 3)

    trees.c's _tr_align, at        : send_bits(STATIC_TREES << 1, 3), send_code(END_BLOCK, static_ltree) (code 0,
    length 7), bi_flush.  A leaf.  [tr_align_eq4G] adds bi_valid 14..16 to the model's [TrSmallModel.tr_align_eq1-3];
    [tr_align_specG] is [Fl_stmt.tr_align_stmt], walked in the kit's emit view ([P.Z_tr_emit.EM]).  The machine's
    four paths: bi_valid 0..5 (one byte out), 6 (two), 7..13 (two), 14..16 (three). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Fl_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bitsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateTaintBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma tr_align_eq4G : forall s, 0 <= ds_bi_buf s < 2 ^ 16 -> 14 <= ds_bi_valid s <= 16 ->
  tr_align s = upd4 s (arr_set (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                         (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                                (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))))
                      (ds_pending s + 1 + 1 + 1) (Z.shiftr (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) 8) (ds_bi_valid s - 14).
Proof.
  intros s Hbb H. rewrite tr_align_unfold.
  rewrite (send_bits_flush_eq s 2 3) by (unfold Buf_size; lia).
  rewrite send_bits_keep_eq by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite sb_nb_0 by (rewrite upd4_bi_buf; apply shiftr_wrap16_range; unfold Buf_size; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  rewrite bi_flush_eq8 by (rewrite upd4_bi_valid; unfold Buf_size; lia).
  rewrite upd4_pending_buf, upd4_pending, upd4_bi_buf, upd4_bi_valid, upd4_upd4.
  unfold Buf_size. f_equal. lia.
Qed.

(** the high byte of a 16-bit cell, read back (lbu 1(p)) *)
Lemma hi8_16G : forall (w : word) y, bv_unsigned w mod 2^16 = y mod 2^16 -> 0 <= y < 2^16 ->
  bv_unsigned (wz (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8)))) mod 2^16 = Z.shiftr y 8 mod 2^16.
Proof.
  intros w y H Hy.
  pose proof (hi8_lo16 w y H) as E.
  assert (Rb : 0 <= bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8)) < 2^8).
  { pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8))) as R. unfold bv_modulus in R. cbn in R. cbn. lia. }
  assert (Rs : 0 <= Z.shiftr y 8 < 2^8).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  rewrite unsigned_lit in E by lia. rewrite unsigned_lit by lia.
  rewrite (Z.mod_small (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8))) (2^8)) in E by lia.
  rewrite (Z.mod_small (bv_unsigned (Z_to_bv 8 (Z.shiftr (bv_unsigned w) 8))) (2^16)) by lia.
  rewrite E. rewrite wrap8_mod, wrap16_mod, (Z.mod_small y) by lia.
  rewrite !(Z.mod_small (Z.shiftr y 8)) by lia. reflexivity.
Qed.

(** the same, the cell holding a literal (its read normalises [bv_unsigned (wz X)] to [X mod 2^64]) *)
Lemma hi8_16zG : forall X, 0 <= X < 2^16 ->
  bv_unsigned (wz (bv_unsigned (Z_to_bv 8 (Z.shiftr (X mod 18446744073709551616) 8)))) mod 2^16 = Z.shiftr X 8 mod 2^16.
Proof.
  intros X HX. rewrite (Z.mod_small X 18446744073709551616) by lia.
  replace X with (bv_unsigned (wz X)) at 1 by (apply unsigned_lit; lia).
  apply hi8_16G; [apply lo16_unsigned_wz| exact HX].
Qed.

(** ** The model *)

Lemma sbF_keep : forall PB PD BB BV V l, BV <= 16 - l ->
  sbF_PB PB PD BB BV V l = PB /\ sbF_PD PD BV l = PD /\ sbF_BB BB BV V l = nbv BB BV V /\ sbF_BV BV l = BV + l.
Proof.
  intros. unfold sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite (proj2 (Z.ltb_ge (16 - l) BV)) by lia. repeat split.
Qed.

Lemma sbF_flush : forall PB PD BB BV V l, 16 - l < BV ->
  sbF_PB PB PD BB BV V l
  = arr_set (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8))
  /\ sbF_PD PD BV l = PD + 1 + 1 /\ sbF_BB BB BV V l = Z.shiftr (wrap16 V) (16 - BV) /\ sbF_BV BV l = BV + l - 16.
Proof.
  intros. unfold sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite (proj2 (Z.ltb_lt (16 - l) BV)) by lia. repeat split.
Qed.

Lemma ta_model : forall s,
  let PB1 := sbF_PB (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 2 3 in
  let PD1 := sbF_PD (ds_pending s) (ds_bi_valid s) 3 in
  let BB1 := sbF_BB (ds_bi_buf s) (ds_bi_valid s) 2 3 in
  let BV1 := sbF_BV (ds_bi_valid s) 3 in
  tr_align s = tr_flush_bits (upd4 s (sbF_PB PB1 PD1 BB1 BV1 0 7) (sbF_PD PD1 BV1 7) (sbF_BB BB1 BV1 0 7) (sbF_BV BV1 7)).
Proof.
  intros s. cbv zeta. rewrite tr_align_unfold. unfold tr_flush_bits. f_equal.
  pose proof (send_bits_sbF s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 2 3) as E1.
  rewrite upd4_self in E1. rewrite E1, send_bits_sbF. reflexivity.
Qed.

Lemma nbv_zero_lo16 : forall X k, nbv X k 0 mod 2^16 = X mod 2^16.
Proof.
  intros X k. unfold nbv. change (wrap16 0) with 0. rewrite Z.shiftl_0_l, Z.lor_0_r, wrap16_mod. apply Z.mod_mod. lia.
Qed.

(** srlw of the literal 2 (the first send's new bi_buf, [2 >> (16 - bi_valid)]) *)
Lemma srlw2 : forall k, 0 <= k < 32 -> bv_swrap 32 (Z.shiftr 2 (k mod 32)) = Z.shiftr (wrap16 2) k.
Proof.
  intros k Hk. rewrite (Z.mod_small k 32) by lia. change (wrap16 2) with 2.
  assert (R : 0 <= Z.shiftr 2 k <= 2).
  { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)).
    split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]. }
  apply bv_swrap_small. assert (HM : bv_half_modulus 32 = 2147483648) by reflexivity. rewrite HM. lia.
Qed.

Lemma nbv_range : forall X k V, 0 <= nbv X k V < 2^16.
Proof. intros. unfold nbv. rewrite wrap16_mod. apply Z.mod_pos_bound. lia. Qed.

Lemma bi_flush_specG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L s -> dszG s WS HS LB -> mem_inv usegs m ->
  BINV (4 * LB) s -> ds_pending (tr_flush_bits s) <= 4 * LB ->
  a0 = wz (dl_As L) ->
  evt usegs (tr_flush_bits_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L WS HS LB s m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_BI_FLUSH) fc None m (seg_rom usegs)).
Proof.
  intros L WS HS LB s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m. intros ST SZ MI BI ROOM ->. unfold Z_BI_FLUSH.
  destruct BI as (RBV & RBB & RPD). unfold tr_flush_bits in ROOM.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rgw & Rgh & Rgl).
  pose proof (munch_refl [(dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + (4 * LB))] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + (4 * LB))] m) as MUf.
  open_DSTG ST. lay_openG LAY. pose proof (lng_pend _ LENS) as LNP.
  pose proof (lgo_s _ _ _ _ LAY) as LSA. unfold blk_ok in LSA. destruct LSA as (_ & LSM & _ & _).
  assert (Hm8 : dl_As L mod 8 = 0) by lia.
  assert (Hal7 : Z.land (dl_As L) 7 = 0).
  { first [ (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact Hm8)
          | (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; vm_compute; vm_compute in Hm8; exact Hm8) ]. }
  assert (E1 : (0 <? dl_Ab L) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (dl_Ab L + ds_pending s <? 1) = false) by (apply Z.ltb_ge; lia).
  assert (E3 : (dl_Ab L + ds_pending s + 1 <? 1) = false) by (apply Z.ltb_ge; lia).
  assert (E3b : (dl_Ab L + (ds_pending s + 1) <? 1) = false) by (apply Z.ltb_ge; lia).
  open_D GD.
  zstep. if_cases K0; [ exfalso; first [ (zify_cond K0; lia) | (unfold bv_eqb in K0; rewrite ?unsigned_lit_wrap in K0; apply Z.eqb_eq in K0; lia) | (unfold bv_eqb in K0; rewrite ?unsigned_lit_wrap in K0; zify_bool K0; lia) ] | ].
  zstep.
  zstep. if_cases K1; [ exfalso; rewrite Hal7 in K1; vm_compute in K1; discriminate K1 | ].
  do 3 zstep. zs. do 2 zstep.
  if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    do 2 zstep.
    if_cases K2; zify_cond K2; rewrite ?signed_wz in K2 by lia.
    +
      zstep. apply evt_done. unfold tr_flush_bits_postG. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      unfold tr_flush_bits. rewrite bi_flush_eq0 by lia. rewrite upd4_self.
      split; [|exact SZ].
      constructor; [exact GA| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY| exact GEO].
    +
      rewrite bi_flush_eq8, upd4_pending in ROOM by lia.
      open_A GA. open_pendG Gpend.
      do 2 zstep. rd_c2 GD 55%nat 0. zstep. do 3 zstep. zstep. try chk_wG.
      do 3 zstep. zstep. (let KX := fresh "KX" in if_cases KX; [ exfalso; rewrite ?E1, ?E2, ?E3, ?E3b in KX; vm_compute in KX; discriminate KX | ]). zstep. try chk_wG.
      pb_store Gpend (ds_pending_buf s) (4 * ds_lit_bufsize s) (dl_Ab L) (ds_pending s) (wrap8 (ds_bi_buf s)) ltac:(apply zb0_wG; lia).
      rd_w4G GD 59%nat. zstep.
      rd_c2 GD 55%nat 1. zstep. zstep. zs.
      try rewrite (bv8_small (Z.shiftr (ds_bi_buf s) 8)) by (apply shr8_small; lia).
      zstep. if_cases KB; [ exfalso; first [ (unfold bv_lts in KB; rewrite ?bv_swrap32_id in KB by lia; rewrite ?signed_wz in KB by lia; apply Bool.negb_true_iff in KB; apply Z.ltb_ge in KB; lia) | (zify_cond KB; rewrite ?bv_swrap32_id in KB by lia; rewrite ?signed_wz in KB by lia; lia) ] | ].
      zs. zstep.
      apply evt_done. unfold tr_flush_bits_postG. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      unfold tr_flush_bits. rewrite bi_flush_eq8 by lia. tr_groupsG MUf WM.
      split; [| unfold dszG, upd4; dsred; exact SZ].
      constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                   | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| unfold dpendG, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
      rewrite (bv8_small (Z.shiftr (ds_bi_buf s) 8)) by (apply shr8_small; lia). reflexivity.
      rewrite bv_swrap32_id by lia. replace (ds_bi_valid s + -8) with (ds_bi_valid s - 8) by lia. reflexivity.
  -
    rewrite bi_flush_eq16, upd4_pending in ROOM by lia.
    open_A GA. open_pendG Gpend.
    do 2 zstep. rd_c2 GD 55%nat 0. zstep. do 3 zstep. zstep. try chk_wG.
    do 3 zstep. zstep. (let KX := fresh "KX" in if_cases KX; [ exfalso; rewrite ?E1, ?E2, ?E3, ?E3b in KX; vm_compute in KX; discriminate KX | ]). zstep. try chk_wG.
    pb_store Gpend (ds_pending_buf s) (4 * ds_lit_bufsize s) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (ds_bi_buf s) 255)) ltac:(apply zb0_landG; lia).
    do 2 zstep. rd_c2 GD 55%nat 1. zstep. do 3 zstep. zstep. try chk_wG.
    do 3 zstep. zstep. (let KX := fresh "KX" in if_cases KX; [ exfalso; rewrite ?E1, ?E2, ?E3, ?E3b in KX; vm_compute in KX; discriminate KX | ]). zstep. try chk_wG.
    zstep.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (ds_bi_buf s) 255))) (4 * ds_lit_bufsize s) (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (ds_bi_buf s)) 8)) ltac:(apply b1_val; lia).
    do 4 zstep.
    apply evt_done. unfold tr_flush_bits_postG. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    unfold tr_flush_bits. rewrite bi_flush_eq16 by lia. tr_groupsG MUf WM.
    split; [| unfold dszG, upd4; dsred; exact SZ].
    constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                 | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpendG, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
Qed.

Lemma ta_tailG : forall (L : dlay) (WS HS LB : Z) (s X2 : deflate_state) (m mC : mem)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  DSTG mC L X2 -> dszG X2 WS HS LB -> mem_inv usegs mC -> BINV (4 * LB) X2 -> ds_pending (tr_flush_bits X2) <= 4 * LB ->
  tr_align s = tr_flush_bits X2 ->
  munch [(dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + 4 * LB)] m mC -> wmono usegs m mC ->
  evt usegs (tr_align_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L LB s m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_BI_FLUSH) fc None mC (seg_rom usegs)).
Proof.
  intros until fc. intros ST SZ MI BI ROOM EQ MU WM.
  eapply evt_mono; [apply (bi_flush_specG L WS HS LB X2); [exact ST| exact SZ| exact MI| exact BI| exact ROOM| reflexivity]|].
  intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & MI' & DS' & SZ').
  unfold tr_align_postG. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|]. split; [eapply munch_trans; [exact MU| exact MU']|]. split; [eapply wmono_trans; [exact WM| exact WM']|].
  split; [exact MI'| rewrite EQ; exact DS'].
Qed.

Lemma room_before : forall LB X, ds_pending (tr_flush_bits X) <= 4 * LB -> ds_pending X <= 4 * LB.
Proof. intros LB X H. unfold tr_flush_bits in H. pose proof (bi_flush_pending_le X). lia. Qed.

Lemma tr_align_specG : tr_align_stmtG.
Proof.
  unfold tr_align_stmtG. intros until m. intros ST SZ MI BI ROOM ->. pose proof SZ as (SZw & SZh & SZl). unfold Z_TR_ALIGN.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (ta_model s) as EQ. cbv zeta in EQ. rewrite EQ in ROOM.
  pose proof (munch_refl [(dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MUf.
  open_DSTG ST. pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). lay_openG LAY. pose proof (lng_pend _ LENS) as LNP.
  pose proof (lgo_s _ _ _ _ LAY) as BK. unfold blk_ok in BK.
  pose proof (EMG_of_groups LB _ _ _ GA GD Gpend LNP SZl) as EMH. clear GA GD Gpend.
  open_EM EMH.
  gF. zs2. al8 (dl_As L). gF.
  do 3 zstep. zs2. zstep.
  zstep. br_cases K.
  - (* bi_valid <= 13: the first send keeps *)
    destruct (sbF_keep (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 2 3 ltac:(lia)) as (P1 & D1 & B1 & V1).
    rewrite P1, D1, B1, V1 in EQ, ROOM.
    zstep. gF.
    zs. zs. zs. zs.
      sb_or w LO (ds_bi_buf s) ltac:(rewrite lo16_sx16; apply lo16_unsigned_wz).
    zstep. zs2.
    zstep. zstep. zstep. zs. gF.
    zstep. zstep. br_cases K2.
    + (* bi_valid + 3 < 10: the second send keeps *)
      destruct (sbF_keep (ds_pending_buf s) (ds_pending s) (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0 7 ltac:(lia))
        as (P2 & D2 & B2 & V2).
      rewrite P2, D2, B2, V2 in EQ, ROOM.
      zstep. gF. zs2. zs. zstep.
      tr_groupsG MUf WM.
      lazymatch type of GD with rw_cells _ ?mc _ ?cs =>
        lazymatch cs with context [C4 ?wv :: CB 4 _ :: C4 (wz 0) :: C8 (wz (ds_high_water s)) :: _] =>  (* [14] the 1.4 D group: bi_valid; h3; 0; high_water; h4; 0 *)
          assert (EMF : EMG LB mc L s (ds_pending_buf s) (ds_pending s) w wv) by close_EMG GA GD Gpend;
          assert (E4 : le4 wv = le4 (wz (ds_bi_valid s + 3 + 7))) by (do 2 f_equal; lia)
        end end.
      destruct (EMG_to_groups _ _ _ _ _ _ _ _ (nbv (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0) _ EMF
                  (le2_wz_mod _ _ ltac:(rewrite nbv_zero_lo16; exact LO)) E4 SZl) as (HA & HD & HP).
      apply (ta_tailG L WS HS LB s (upd4 s (ds_pending_buf s) (ds_pending s) (nbv (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0)
                               (ds_bi_valid s + 3 + 7))).
      * constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
      * (unfold dszG, upd4; dsred; exact SZ).
      * assumption.
      * unfold BINV. rewrite upd4_bi_valid, upd4_bi_buf, upd4_pending.
        pose proof (nbv_range (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0). lia.
      * exact ROOM.
      * exact EQ.
      * exact MU.
      * exact WM.
    + (* bi_valid + 3 >= 10: the second send puts a short *)
      destruct (sbF_flush (ds_pending_buf s) (ds_pending s) (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0 7 ltac:(lia))
        as (P2 & D2 & B2 & V2).
      rewrite P2, D2, B2, V2 in EQ, ROOM.
      remember (nbv (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0) as N1 eqn:EN1.
      assert (LO1 : bv_unsigned w mod 2^16 = N1 mod 2^16) by (rewrite EN1, nbv_zero_lo16; exact LO).
      pose proof (room_before _ _ ROOM) as ROOM2. rewrite upd4_pending in ROOM2.
      zstep. gF.
      zs. zs. zs. zs. zs.
        gF. zs2. zs2. zs2. gX. gF.
      pb_store Gpend (ds_pending_buf s) (4 * LB) (dl_Ab L) (ds_pending s) (wrap8 (Z.land N1 255)) ltac:(apply lo8_wrap8_land; exact LO1).
      zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
        gF. zs2. zs2. zs2. gX. gF.
      pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land N1 255))) (4 * LB) (dl_Ab L) (ds_pending s + 1)
               (wrap8 (Z.shiftr (wrap16 N1) 8)) ltac:(apply hi8_lo16; exact LO1).
      zs2. zstep. zs2. zs2.
        gF. zs2. zstep. gF.
      zs2. zstep. gF. zs. zstep.
      tr_groupsG MUf WM.
      lazymatch type of Gpend with u8arr _ ?mc _ (av8 ?PB2 _) =>
        assert (EMF : EMG LB mc L s PB2 (ds_pending s + 1 + 1) (wz 0) (wz (ds_bi_valid s + -6))) by close_EMG GA GD Gpend end.
      assert (E2 : le2 (wz 0) = le2 (wz (Z.shiftr (wrap16 0) (16 - (ds_bi_valid s + 3))))).
      { change (wrap16 0) with 0. rewrite Z.shiftr_0_l. reflexivity. }
      assert (E4 : le4 (wz (ds_bi_valid s + -6)) = le4 (wz (ds_bi_valid s + 3 + 7 - 16))) by (do 2 f_equal; lia).
      destruct (EMG_to_groups _ _ _ _ _ _ _ _ _ _ EMF E2 E4 SZl) as (HA & HD & HP).
      lazymatch type of HA with dsA _ _ ?X2 => apply (ta_tailG L WS HS LB s X2) end.
      * constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
      * (unfold dszG, upd4; dsred; exact SZ).
      * assumption.
      * unfold BINV. rewrite upd4_bi_valid, upd4_bi_buf, upd4_pending. change (wrap16 0) with 0. rewrite Z.shiftr_0_l. lia.
      * exact ROOM.
      * exact EQ.
      * exact MU.
      * exact WM.
  - (* bi_valid >= 14: the first send puts a short *)
    destruct (sbF_flush (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 2 3 ltac:(lia)) as (P1 & D1 & B1 & V1).
    rewrite P1, D1, B1, V1 in EQ, ROOM.
    destruct (sbF_keep (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (nbv (ds_bi_buf s) (ds_bi_valid s) 2) 255)))
                                (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (nbv (ds_bi_buf s) (ds_bi_valid s) 2)) 8)))
                       (ds_pending s + 1 + 1) (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) (ds_bi_valid s + 3 - 16) 0 7 ltac:(lia))
      as (P2 & D2 & B2 & V2).
    rewrite P2, D2, B2, V2 in EQ, ROOM.
    pose proof (room_before _ _ ROOM) as ROOM2. rewrite upd4_pending in ROOM2.
    zstep. gF.
    zs. zs. zs. zs. zs. zs.
      sb_or w LO (ds_bi_buf s) ltac:(rewrite lo16_sx16; apply lo16_unsigned_wz).
    zs. zs. zstep. zs.
      gF. zs2. zs2. zs2. gX. gF.
    pb_store Gpend (ds_pending_buf s) (4 * LB) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (nbv (ds_bi_buf s) (ds_bi_valid s) 2) 255))
             ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
      gF. zs2. zs2. zs2. gX. gF.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (nbv (ds_bi_buf s) (ds_bi_valid s) 2) 255))) (4 * LB)
             (dl_Ab L) (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (nbv (ds_bi_buf s) (ds_bi_valid s) 2)) 8))
             ltac:(apply hi8_lo16; exact LO).
    zs2. zstep. zs2. zs2.
      gF. zs2. zstep. gF.
    zstep. zs2. rewrite srlw2 by lia.
    zs2. zstep.
      zstep. br_true.
    zstep. zstep. zstep. zs. gF.
    zstep. zstep. br_true.
    zstep. gF. zs2. zs. zstep.
    tr_groupsG MUf WM.
    lazymatch type of Gpend with u8arr _ ?mc _ (av8 ?PB2 _) =>
      assert (EMF : EMG LB mc L s PB2 (ds_pending s + 1 + 1) (wz (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))) (wz (ds_bi_valid s + -6)))
        by close_EMG GA GD Gpend end.
    assert (E2 : le2 (wz (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)))
                 = le2 (wz (nbv (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) (ds_bi_valid s + 3 - 16) 0))).
    { apply le2_wz_mod. rewrite lo16_unsigned_wz, nbv_zero_lo16. reflexivity. }
    assert (E4 : le4 (wz (ds_bi_valid s + -6)) = le4 (wz (ds_bi_valid s + 3 - 16 + 7))) by (do 2 f_equal; lia).
    destruct (EMG_to_groups _ _ _ _ _ _ _ _ _ _ EMF E2 E4 SZl) as (HA & HD & HP).
    lazymatch type of HA with dsA _ _ ?X2 => apply (ta_tailG L WS HS LB s X2) end.
    + constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
    + (unfold dszG, upd4; dsred; exact SZ).
    + assumption.
    + unfold BINV. rewrite upd4_bi_valid, upd4_bi_buf, upd4_pending.
      pose proof (nbv_range (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) (ds_bi_valid s + 3 - 16) 0). lia.
    + exact ROOM.
    + exact EQ.
    + exact MU.
    + exact WM.
Qed.

Lemma tr_align_gG : tr_align_stmtG.
Proof. exact tr_align_specG. Qed.
