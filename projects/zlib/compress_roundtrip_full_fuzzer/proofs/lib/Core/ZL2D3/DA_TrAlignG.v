(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Fl_stmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Fl_stmtG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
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

Lemma tr_align_specG : tr_align_stmtG.
Proof.
  unfold tr_align_stmtG. intros until m. intros ST SZ MI BI ROOM ->. pose proof SZ as (SZw & SZh & SZl). unfold Z_TR_ALIGN.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (sb_nb_range s 2) as RNB.
  pose proof (munch_refl [(dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MUf.
  open_DSTG ST. pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). lay_openG LAY. pose proof (lng_pend _ LENS) as LNP.
  pose proof (EMG_of_groups LB _ _ _ GA GD Gpend LNP SZl) as EMH. clear GA GD Gpend.
  open_EM EMH.
  do 3 zstep. zs.
  zstep. zstep. zstep. zstep. zstep.
  match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
  assert (LO : bv_unsigned w mod 2^16 = sb_nb s 2 mod 2^16) by (rewrite Ew, sb_nb_canon by lia; apply or_lh_sllw; lia).
  clear Ew.
  zstep.
  zstep. br_cases K.
  - (* bi_valid < 14: send_bits(2, 3) keeps *)
    zs. zstep. zs. zstep. br_cases K2.
    + (* bi_valid + 3 < 10: send_code(0, 7) keeps *)
      zs. zstep. zs. zstep. br_cases K3.
      * (* bi_valid = 6: bi_flush puts a short *)
        assert (E6 : ds_bi_valid s = 6) by lia.
        rewrite (tr_align_eq2 s RBB E6) in ROOM. rewrite upd4_pending in ROOM.
        zstep. zstep. zstep. zstep. zstep. zstep.
        pb_store Gpend (ds_pending_buf s) (4 * LB) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)) ltac:(apply lo8_wrap8_land; exact LO).
        zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zstep.
        pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (4 * LB) (dl_Ab L) (ds_pending s + 1)
                 (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LO).
        zs. zs. zstep.
        apply evt_done. unfold tr_align_postG. do 15 eexists. eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
        rewrite (tr_align_eq2 s RBB E6). tr_groupsG MUf WM.
        lazymatch type of GA with rw_cells _ ?mc _ _ =>
          assert (EMF : EMG LB mc L s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                          (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                              (ds_pending s + 1 + 1) (wz 0) (wz 0)) by close_EMG GA GD Gpend end.
        destruct (EMG_to_groups _ _ _ _ _ _ _ _ 0 0 EMF eq_refl eq_refl SZl) as (HA & HD & HP).
        constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
      * (* bi_valid 0..5: bi_flush puts a byte *)
        rewrite (tr_align_eq1 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
        zstep. zstep. br_cases K4; [exfalso; lia|].
        zstep. zstep. zstep. zstep. zstep.
        pb_store Gpend (ds_pending_buf s) (4 * LB) (dl_Ab L) (ds_pending s) (wrap8 (sb_nb s 2)) ltac:(apply lo8_wrap8; exact LO).
        rd_c2 GD 55%nat 1. zstep. zs. zstep. zstep. zstep. zstep. zstep.
        apply evt_done. unfold tr_align_postG. do 15 eexists. eexists.
        split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
        rewrite (tr_align_eq1 s RBB ltac:(lia)). tr_groupsG MUf WM.
        lazymatch type of GD with rw_cells _ ?mc _ ?cs =>
          lazymatch cs with context [C2 ?wb] => lazymatch cs with context [C4 ?wv :: CB 4 _ :: C4 (wz 0) :: C8 (wz (ds_high_water s)) :: _] =>
            assert (EMF : EMG LB mc L s (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (sb_nb s 2))) (ds_pending s + 1) wb wv)
              by close_EMG GA GD Gpend;
            assert (E2 : le2 wb = le2 (wz (Z.shiftr (sb_nb s 2) 8))) by (apply le2_wz_mod; apply hi8_16G; [exact LO| exact RNB]);
            assert (E4 : le4 wv = le4 (wz (ds_bi_valid s + 2))) by (do 2 f_equal; lia)
          end end end.
        destruct (EMG_to_groups _ _ _ _ _ _ _ _ _ _ EMF E2 E4 SZl) as (HA & HD & HP).
        constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
    + (* bi_valid 7..13: send_code(0, 7) puts a short *)
      rewrite (tr_align_eq3 s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
      zstep. zstep. zstep. zstep. zstep.
      pb_store Gpend (ds_pending_buf s) (4 * LB) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)) ltac:(apply lo8_wrap8_land; exact LO).
      zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zstep.
      pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (4 * LB) (dl_Ab L) (ds_pending s + 1)
               (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LO).
      zs. zs. zs. zstep. zstep. zs. zstep. br_cases K3; [|exfalso; lia].
      zstep. zstep. br_cases K4; [|exfalso; lia].
      zstep.
      apply evt_done. unfold tr_align_postG. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      rewrite (tr_align_eq3 s RBB ltac:(lia)). tr_groupsG MUf WM.
      lazymatch type of GD with rw_cells _ ?mc _ ?cs =>
        lazymatch cs with context [C4 ?wv :: CB 4 _ :: C4 (wz 0) :: C8 (wz (ds_high_water s)) :: _] =>
          assert (EMF : EMG LB mc L s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                          (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                              (ds_pending s + 1 + 1) (wz 0) wv) by close_EMG GA GD Gpend;
          assert (E4 : le4 wv = le4 (wz (ds_bi_valid s - 6))) by (do 2 f_equal; lia)
        end end.
      destruct (EMG_to_groups _ _ _ _ _ _ _ _ 0 _ EMF eq_refl E4 SZl) as (HA & HD & HP).
      constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
  - (* bi_valid 14..16: send_bits(2, 3) puts a short *)
    rewrite (tr_align_eq4G s RBB ltac:(lia)) in ROOM. rewrite upd4_pending in ROOM.
    zstep. zstep. zstep. zstep. zstep.
    pb_store Gpend (ds_pending_buf s) (4 * LB) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zstep.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (4 * LB) (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)) ltac:(apply hi8_lo16; exact LO).
    zs. zstep. zs. zstep.
    assert (R2 : 0 <= Z.shiftr (wrap16 2) (16 - ds_bi_valid s) <= 2).
    { change (wrap16 2) with 2. rewrite Z.shiftr_div_pow2 by lia.
      pose proof (Z.pow_pos_nonneg 2 (16 - ds_bi_valid s) ltac:(lia) ltac:(lia)) as P.
      split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]. }
    replace (bv_swrap 32 (Z.shiftr 2 ((16 - ds_bi_valid s) mod 32))) with (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)).
    2:{ rewrite (Z.mod_small (16 - ds_bi_valid s) 32) by lia. change (wrap16 2) with 2 in *. symmetry. apply bv_swrap_small.
        assert (HM : bv_half_modulus 32 = 2147483648) by reflexivity. rewrite HM. lia. }
    zstep. zs. zstep. zs. zstep. br_cases K2; [exfalso; lia|].
    zs. zstep. zs. zstep. br_cases K3; [exfalso; lia|].
    zstep. zstep. br_cases K4; [exfalso; lia|].
    zstep. zstep. zstep. zstep. zstep.
    pb_store Gpend (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255))) (ds_pending s + 1)
                            (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
             (4 * LB) (dl_Ab L) (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))) ltac:(apply lo8_wz_wrap8; lia).
    rd_c2 GD 55%nat 1. zstep. zs. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. unfold tr_align_postG. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    rewrite (tr_align_eq4G s RBB ltac:(lia)). tr_groupsG MUf WM.
    lazymatch type of GD with rw_cells _ ?mc _ ?cs =>
      lazymatch cs with context [C2 ?wb] => lazymatch cs with context [C4 ?wv :: CB 4 _ :: C4 (wz 0) :: C8 (wz (ds_high_water s)) :: _] =>
        assert (EMF : EMG LB mc L s (arr_set (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s 2) 255)))
                                                  (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s 2)) 8)))
                                         (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))))
                            (ds_pending s + 1 + 1 + 1) wb wv) by close_EMG GA GD Gpend;
        assert (E2 : le2 wb = le2 (wz (Z.shiftr (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) 8)))
          by (apply le2_wz_mod; apply hi8_16zG; lia);
        assert (E4 : le4 wv = le4 (wz (ds_bi_valid s - 14))) by (do 2 f_equal; lia)
      end end end.
    destruct (EMG_to_groups _ _ _ _ _ _ _ _ _ _ EMF E2 E4 SZl) as (HA & HD & HP).
    constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
Qed.

Lemma tr_align_gG : tr_align_stmtG.
Proof. exact tr_align_specG. Qed.
