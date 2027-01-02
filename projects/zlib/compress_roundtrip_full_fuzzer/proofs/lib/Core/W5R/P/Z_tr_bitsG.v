(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_bitsG — _tr_flush_bits at every deflateInit2 geometry: Z_trees_ifaceG's [tr_flush_bits_stmtG]
      (mmap-port,           ; geometry pin, the trees family by hand; beside Z_tr_bits, which is unchanged)

    Z_tr_bits's walk over [DSTG] + [dszG]: the pending buffer is [4 * LB] bytes (old: 65536).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                   md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_bits.v, source md5                                  *)
(* [comment removed for export] *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (
  applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma tr_flush_bits_specG : tr_flush_bits_stmtG.
Proof.
  unfold tr_flush_bits_stmtG. intros until m. intros ST SZ MI BI ROOM ->. unfold Z_TR_FLUSH_BITS.
  destruct BI as (RBV & RBB & RPD). unfold tr_flush_bits in ROOM.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rgw & Rgh & Rgl).
  pose proof (munch_refl [(dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MUf.
  open_DSTG ST. lay_openG LAY. pose proof (lng_pend _ LENS) as LNP.
  open_D GD.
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
      do 2 zstep. rd_c2 GD 55%nat 0. zstep. do 3 zstep.
      pb_store Gpend (ds_pending_buf s) (4 * ds_lit_bufsize s) (dl_Ab L) (ds_pending s) (wrap8 (ds_bi_buf s)) ltac:(apply b0_val_w; lia).
      rd_c2 GD 55%nat 1. zstep. zs. rewrite (bv8_small (Z.shiftr (ds_bi_buf s) 8)) by (apply shr8_small; lia).
      do 4 zstep.
      apply evt_done. unfold tr_flush_bits_postG. do 15 eexists. eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      unfold tr_flush_bits. rewrite bi_flush_eq8 by lia. tr_groupsG MUf WM.
      split; [| unfold dszG, upd4; dsred; exact SZ].
      constructor; [eexists _, _, _, _, _; unfold dsA_cells, upd4; dsred; close_cells GA| exact GB| exact GC
                   | eexists _, _, _, _, _; unfold dsD_cells, upd4; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| unfold dpendG, upd4; dsred; exact Gpend| close_lens_with LENS ltac:(unfold upd4)| exact LAY| exact GEO].
  -
    rewrite bi_flush_eq16, upd4_pending in ROOM by lia.
    open_A GA. open_pendG Gpend.
    do 3 zstep. rd_c2 GD 55%nat 0. zstep. do 3 zstep.
    pb_store Gpend (ds_pending_buf s) (4 * ds_lit_bufsize s) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (ds_bi_buf s) 255)) ltac:(apply b0_val_land; lia).
    do 2 zstep. rd_c2 GD 55%nat 1. zstep. do 3 zstep.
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
