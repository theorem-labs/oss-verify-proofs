(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_bitsG — U G copy of                   at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)

(* gp-stage (                  ): 1.4 UBSan donor                                                   md5                                  at the RtImageU image, imports from W5V/U base Z_tr_bitsG.v *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_BI_FLUSH : Z := (symaddr Symbols.Ubsan.s_bi_flush).



Lemma rw_cells_read_c2_2G : forall m A cs k v a,
  rw_cells usegs m A cs -> cell_at cs k = Some (C2 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes usegs m a 2 = Some (le2 v).
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C2 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  rewrite (bytes_at_ov_read usegs m A _ k 2 Hb).
  2:{ rewrite !length_app, length_le2, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite firstn_app, length_le2. change (2 - 2)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Lemma rw_cells_read_c4_4G : forall m A cs k v a,
  rw_cells usegs m A cs -> cell_at cs k = Some (C4 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes usegs m a 4 = Some (le4 v).
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C4 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  rewrite (bytes_at_ov_read usegs m A _ k 4 Hb).
  2:{ rewrite !length_app, length_le4, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite firstn_app, length_le4. change (4 - 4)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Ltac rd_h2G H kn :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C2 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          pose proof (rw_cells_read_c2_2G m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
      end
  end.

Ltac rd_w4G H kn :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C4 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          pose proof (rw_cells_read_c4_4G m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
      end
  end.

Ltac refute_cG K := exfalso; zify_cond K; rewrite ?unsigned_lit in K by lia; lia.
Ltac chk_tG := let KC := fresh "KC" in if_cases KC; [ refute_cG KC | ].

Ltac refute_wG K := exfalso; first [ (unfold bv_ltu in K; apply Z.ltb_lt in K; rewrite ?unsigned_lit_wrap in K; rewrite ?Z.mod_small in K by lia; lia) | (unfold bv_eqb in K; apply Z.eqb_eq in K; rewrite ?unsigned_lit_wrap in K; rewrite ?Z.mod_small in K by lia; lia) | (unfold bv_ltu, bv_eqb, bv_lts, bv_leu in K; rewrite ?unsigned_lit_wrap in K; zify_bool K; lia) | (zify_cond K; lia) ].
Ltac chk_wG := let KC := fresh "KC" in if_cases KC; [ refute_wG KC | ].
Lemma b0_valG : forall X, 0 <= X < 2^16 -> bv_unsigned (wz (bv_unsigned (Z_to_bv 8 X))) mod 2^8 = X mod 2^8.
Proof.
  intros X HX.
  assert (E : bv_unsigned (Z_to_bv 8 X) = X mod 2^8) by (rewrite Z_to_bv_unsigned; reflexivity).
  rewrite E. rewrite unsigned_lit by (pose proof (Z.mod_pos_bound X (2^8) ltac:(lia)); lia). apply Z.mod_mod. lia.
Qed.

Lemma b0_val_wG : forall X, 0 <= X < 2^16 -> bv_unsigned (wz (bv_unsigned (Z_to_bv 8 X))) mod 2^8 = wrap8 X mod 2^8.
Proof. intros X HX. rewrite b0_valG, wrap8_mod, Z.mod_mod by lia. reflexivity. Qed.
Lemma b0_val_landG : forall X, 0 <= X < 2^16 -> bv_unsigned (wz (bv_unsigned (Z_to_bv 8 X))) mod 2^8 = wrap8 (Z.land X 255) mod 2^8.
Proof.
  intros X HX. rewrite b0_valG, !wrap8_mod by lia. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.mod_mod by lia. reflexivity.
Qed.
Lemma zx16_b0G : forall X, 0 <= X < 2^16 -> bv_unsigned (zx16 (wz X)) mod 2^8 = X mod 2^8.
Proof. intros X HX. unfold zx16. rewrite ?unsigned_lit_wrap.
  assert (A : X mod 2^64 = X) by (apply Z.mod_small; lia). assert (B : X mod 2^16 = X) by (apply Z.mod_small; lia).
  rewrite A, B, A. try reflexivity. Qed.
Lemma zb0_wG : forall X, 0 <= X < 2^16 -> bv_unsigned (zx16 (wz X)) mod 2^8 = wrap8 X mod 2^8.
Proof. intros X HX. rewrite zx16_b0G by lia. rewrite wrap8_mod. rewrite Z.mod_mod by lia. try reflexivity. Qed.
Lemma zb0_landG : forall X, 0 <= X < 2^16 -> bv_unsigned (zx16 (wz X)) mod 2^8 = wrap8 (Z.land X 255) mod 2^8.
Proof. intros X HX. rewrite zx16_b0G by lia. rewrite wrap8_mod.
  assert (C : Z.land X 255 = X mod 2^8) by (change 255 with (Z.ones 8); apply Z.land_ones; lia).
  rewrite C. pose proof (Z.mod_mod X (2^8) ltac:(lia)). lia. Qed.
Lemma tr_flush_bits_specG : tr_flush_bits_stmtG.
Proof.
  unfold tr_flush_bits_stmtG. intros until m. intros ST SZ MI BI ROOM ->. unfold Z_TR_FLUSH_BITS.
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
  zstep.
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
