(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Rl_fbG — deflate_rle's three FLUSH_BLOCK sites at every deflateInit2 geometry, on the UBSan
      round-trip image (                  , roots DRAFT; the U twins of plain ZL2D3/Rl_fbAG / Rl_fbBG /
      Rl_fbCG, stated as their U siblings W5V/U/Zg_fast_fbAG / fbBG / fbCG are).

    UBSan code (w5u/startup-dis/all.dis); each site: block_start (s->window + block_start, UBSan checks; NULL when
    block_start < 0), stored_len = strstart - block_start (overflow checks), _tr_flush_block (       ) with last,
    block_start = strstart, then flush_pending (a CALL,        ):
      FBA         ..         (last 0; a0 = the new strstart, zero-extended), then AOUT        ;
      FBB         ..         (last 1, FINISH), then FINB        ;
      FBC         ..         (last 0, the end-of-input block), then FINC        .
    The sequences are deflate_fast's (FBA = fast's         ..) with permuted registers, so each proof is a PORT of
    the fast sibling once         accepts it.  Premises as the fast siblings' (flush_ok / fb_entry / avail_out / the
    output room); the entry registers are the loop's ([RKG]) except FBA's a0.  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_fbAG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_gpureG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceGE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6
  ubsan_halts.Z.RefDeflSafeFB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Rl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma rlA_dsz_sbs : forall s v WS HS LB, dszG s WS HS LB -> dszG (set_block_start s v) WS HS LB.
Proof. intros s v WS HS LB (A & B & C). unfold dszG, set_block_start. cbn [ds_w_size ds_hash_size ds_lit_bufsize]. repeat split; assumption. Qed.

Lemma rlA_fbo_fp : forall X last, flush_block_only X last = flush_pending (fbo2 X last).
Proof. intros X last. unfold flush_block_only, fbo2, fbo1, fb_buf, fb_len. reflexivity. Qed.

Section RSITE.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtEG.
Hypothesis HTFB : tr_flush_bits_stmtG.

Local Notation RKq := (RKG L WS HS LB flush rest0 lo r fj F fc me).

Lemma rle_fbAG : forall (Q : machine_state -> Prop) (X : deflate_state),
  flush_ok X 0 -> fb_entry X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  RKq Q Z_RLE_AOUT (flush_block_only X 0) ->
  RKAG L WS HS LB flush rest0 lo r fj F fc me Q X.
Proof using All.
  intros Q X FOK FE RAO ROOM HK. unfold RKAG. intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI).
  rename m' into m.
  pose proof CTX as CTXc.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 0); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  pose proof DR as DR0. destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS0 LAY0 GEO0].
  pose proof (geoG_ranges _ GEO0) as (Rgw & Rgh & Rgl).
  pose proof SZ as SZc. destruct SZ as (SZw & SZh & LBS).
  destruct (fbo_buf_okG X 0 WS FOK SZw ltac:(lia)) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fboG X 0 LB FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite SZw in Rss, Rla.
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold rleR. unfold rle_frame in FR. unfold slow_WG in MU. unfold Z_RLE_FBA.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  zs. zstep.
  eapply (evt_cut usegs (fun ms' => exists v5 v6 v7 v10 v13 v14 v15 v16 v17 v28 v29 v30 v31, ms' = MS (rleR L flush r y1 v5 v6 v7 v10
             (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end)) (wz (fb_len X))
             v13 v14 v15 v16 v17 v28 v29 v30 v31) F (wz (symaddr (Symbols.Ubsan.s_deflate_rle + 0x458)%Z)) fc None m (seg_rom usegs))).
  { if_cases KB; zify_cond KB.
    - assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      zstep. zstep. zstep. rewrite ?Z.mod_small by lia. zstep. zstep. zstep.
      rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia. gF.
      apply evt_done. do 13 eexists. unfold rleR. rewrite (EBN NEG).
      replace (wz (ds_strstart X - ds_block_start X mod 18446744073709551616)) with (wz (fb_len X))
        by (apply Z_to_bv_eqm; rewrite ELEN; Z.div_mod_to_equations; lia).
      reflexivity.
    - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      zs. zs. zstep. rewrite ?Z.mod_small by lia.
      replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
        by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
      uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x458)%Z) (symaddr (Symbols.Ubsan.s_deflate_rle + 0x624)%Z).
      try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
      first [rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. rewrite bv_eqb_refl; cbv iota.
      apply evt_done. do 13 eexists. unfold rleR. rewrite (EBP POS).
      replace (wz (ds_strstart X - ds_block_start X)) with (wz (fb_len X)) by (f_equal; rewrite ELEN; reflexivity).
      reflexivity. }
  intros ms' (v5 & v6 & v7 & v10 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & ->). unfold rleR.
  assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
  clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  unfold dout in DOUT.
  zstep. zstep. zstep.
  call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 0 lo).
  1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
  1:{ rewrite ESP. clear - SP16 RSP LOsp. pose proof (unbox _ (box _ SP16)) as SP. Z.div_mod_to_equations. lia. }
  1:{ unfold dlay_belowG. lia. }
  1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  name_mem mA. rewrite ESP in PC.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
  destruct (tfb_keep X 0) as (E1 & _ & EO & EAO).
  destruct (fbo2_factsG X 0 FOK RAO) as (FP2 & LB2 & RAO2 & ES2 & _ & _).
  remember (fbo1 X 0) as X1 eqn:EX1.
  assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
  assert (DA1 : dout mA L rest0 (ds_strm X1)) by (unfold dout; exact DOUT1).
  clear DOUT OL DOUT1.
  rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ST. rewrite <- EX1 in ST.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1].
  open_A GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. rewrite ?Z.mod_small by lia. zs. zs. name_mem mB.
  pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF.
  tr_groupsG MUf WMf.
  remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
  assert (EF2 : fbo2 X 0 = X2) by (rewrite EX2, EX1; reflexivity). rewrite EF2 in FP2, LB2, RAO2, ES2.
  assert (ST2 : DSTG mB L X2).
  { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
  assert (DR2 : DREPG mB L X2).
  { split; [|exact ST2]. rewrite ES2. do 4 eexists. exact ZS. }
  assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply rlA_dsz_sbs; exact SZ1c).
  assert (DOUT2 : dout mB L rest0 (ds_strm X2)).
  { assert (DA : dout mA L rest0 (ds_strm X2)) by (rewrite ES2; exact DA1).
    assert (OLX : (length (cs_out_rev (ds_strm X2)) <= length rest0)%nat)
      by (rewrite ES2, EO; pose proof (fbo_out_mono X 0); pose proof (unbox _ ROOM); lia).
    exact (dout_munch _ mA mB L rest0 _ DA (box _ OLX) MUf WMf ltac:(cbn [disjoint_from]; slia)). }
  assert (RM2 : (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat) by (rewrite <- EF2, <- rlA_fbo_fp; exact (unbox _ ROOM)).
  clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend ZS DA1.
  zstep.
  call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
  1:{ exact DR2. } 1:{ exact SZ2. } 1:{ exact DOUT2. } 1:{ exact MI0. } 1:{ rewrite ESP. exact PC. } 1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ exact IO. }
  1:{ exact FP2. } 1:{ exact RAO2. } 1:{ exact RM2. } 1:{ reflexivity. }
  name_mem mC.
  lazymatch goal with H : stk usegs mC lo _ |- _ => rewrite ?ESP in H; rename H into STKF end.
  lazymatch goal with H : DREPG mC L _ |- _ => rewrite <- EF2, <- rlA_fbo_fp in H; rename H into DRF end.
  lazymatch goal with H : dszG (flush_pending X2) _ _ _ |- _ => rewrite <- EF2, <- rlA_fbo_fp in H; rename H into SZF end.
  lazymatch goal with H : dout mC L rest0 _ |- _ => rewrite <- EF2, <- rlA_fbo_fp in H; rename H into DOUTF end.
  lazymatch goal with H : mem_inv usegs mC |- _ => rename H into MIF end.
  unfold RKG, rleR in HK. eapply HK.
  split; [exact DRF|]. split; [exact SZF|]. split; [exact DOUTF|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| exact MIF].
Qed.

Lemma rle_fbBG : forall (Q : machine_state -> Prop) (X : deflate_state),
  flush_ok X 1 -> fb_entry X 1 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 1))) <= length rest0)%nat ->
  RKq Q Z_RLE_FINB (flush_block_only X 1) ->
  RKq Q Z_RLE_FBB X.
Proof using All.
  intros Q X FOK FE RAO ROOM HK. unfold RKG. intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI).
  rename m' into m.
  pose proof CTX as CTXc.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 1); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  pose proof DR as DR0. destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS0 LAY0 GEO0].
  pose proof (geoG_ranges _ GEO0) as (Rgw & Rgh & Rgl).
  pose proof SZ as SZc. destruct SZ as (SZw & SZh & LBS).
  destruct (fbo_buf_okG X 1 WS FOK SZw ltac:(lia)) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fboG X 1 LB FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite SZw in Rss, Rla.
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold rleR. unfold rle_frame in FR. unfold slow_WG in MU. unfold Z_RLE_FBB.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  zs. zstep.
  eapply (evt_cut usegs (fun ms' => exists v5 v6 v7 v10 v13 v14 v15 v16 v17 v28 v29 v30 v31, ms' = MS (rleR L flush r y1 v5 v6 v7 v10
             (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end)) (wz (fb_len X))
             v13 v14 v15 v16 v17 v28 v29 v30 v31) F (wz (symaddr (Symbols.Ubsan.s_deflate_rle + 0x544)%Z)) fc None m (seg_rom usegs))).
  { if_cases KB; zify_cond KB.
    - assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      zstep. zs. zstep. zstep. zstep. rewrite ?Z.mod_small by lia.
      rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia. gF.
      apply evt_done. do 13 eexists. unfold rleR. rewrite (EBN NEG).
      replace (wz (ds_strstart X - ds_block_start X mod 18446744073709551616)) with (wz (fb_len X))
        by (apply Z_to_bv_eqm; rewrite ELEN; Z.div_mod_to_equations; lia).
      reflexivity.
    - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      zs. zs. zstep. rewrite ?Z.mod_small by lia.
      replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
        by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
      uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x544)%Z) (symaddr (Symbols.Ubsan.s_deflate_rle + 0x624)%Z).
      try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
      first [rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. rewrite bv_eqb_refl; cbv iota.
      apply evt_done. do 13 eexists. unfold rleR. rewrite (EBP POS).
      replace (wz (ds_strstart X - ds_block_start X)) with (wz (fb_len X)) by (f_equal; rewrite ELEN; reflexivity).
      reflexivity. }
  intros ms' (v5 & v6 & v7 & v10 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & ->). unfold rleR.
  assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
  clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  unfold dout in DOUT.
  zstep. zstep. zstep.
  call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 1 lo).
  1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
  1:{ rewrite ESP. clear - SP16 RSP LOsp. pose proof (unbox _ (box _ SP16)) as SP. Z.div_mod_to_equations. lia. }
  1:{ unfold dlay_belowG. lia. }
  1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  name_mem mA. rewrite ESP in PC.
  change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in POST.
  destruct (tfb_keep X 1) as (E1 & _ & EO & EAO).
  destruct (fbo2_factsG X 1 FOK RAO) as (FP2 & LB2 & RAO2 & ES2 & _ & _).
  remember (fbo1 X 1) as X1 eqn:EX1.
  assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
  assert (DA1 : dout mA L rest0 (ds_strm X1)) by (unfold dout; exact DOUT1).
  clear DOUT OL DOUT1.
  rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
  change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
  change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in ST. rewrite <- EX1 in ST.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1].
  open_A GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. rewrite ?Z.mod_small by lia. zs. zs. name_mem mB.
  pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF.
  tr_groupsG MUf WMf.
  remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
  assert (EF2 : fbo2 X 1 = X2) by (rewrite EX2, EX1; reflexivity). rewrite EF2 in FP2, LB2, RAO2, ES2.
  assert (ST2 : DSTG mB L X2).
  { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
  assert (DR2 : DREPG mB L X2).
  { split; [|exact ST2]. rewrite ES2. do 4 eexists. exact ZS. }
  assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply rlA_dsz_sbs; exact SZ1c).
  assert (DOUT2 : dout mB L rest0 (ds_strm X2)).
  { assert (DA : dout mA L rest0 (ds_strm X2)) by (rewrite ES2; exact DA1).
    assert (OLX : (length (cs_out_rev (ds_strm X2)) <= length rest0)%nat)
      by (rewrite ES2, EO; pose proof (fbo_out_mono X 1); pose proof (unbox _ ROOM); lia).
    exact (dout_munch _ mA mB L rest0 _ DA (box _ OLX) MUf WMf ltac:(cbn [disjoint_from]; slia)). }
  assert (RM2 : (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat) by (rewrite <- EF2, <- rlA_fbo_fp; exact (unbox _ ROOM)).
  clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend ZS DA1.
  zstep.
  call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
  1:{ exact DR2. } 1:{ exact SZ2. } 1:{ exact DOUT2. } 1:{ exact MI0. } 1:{ rewrite ESP. exact PC. } 1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ exact IO. }
  1:{ exact FP2. } 1:{ exact RAO2. } 1:{ exact RM2. } 1:{ reflexivity. }
  name_mem mC.
  lazymatch goal with H : stk usegs mC lo _ |- _ => rewrite ?ESP in H; rename H into STKF end.
  lazymatch goal with H : DREPG mC L _ |- _ => rewrite <- EF2, <- rlA_fbo_fp in H; rename H into DRF end.
  lazymatch goal with H : dszG (flush_pending X2) _ _ _ |- _ => rewrite <- EF2, <- rlA_fbo_fp in H; rename H into SZF end.
  lazymatch goal with H : dout mC L rest0 _ |- _ => rewrite <- EF2, <- rlA_fbo_fp in H; rename H into DOUTF end.
  lazymatch goal with H : mem_inv usegs mC |- _ => rename H into MIF end.
  unfold RKG, rleR in HK. eapply HK.
  split; [exact DRF|]. split; [exact SZF|]. split; [exact DOUTF|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| exact MIF].
Qed.

Lemma rle_fbCG : forall (Q : machine_state -> Prop) (X : deflate_state),
  flush_ok X 0 -> fb_entry X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  RKq Q Z_RLE_FINC (flush_block_only X 0) ->
  RKq Q Z_RLE_FBC X.
Proof using All.
  intros Q X FOK FE RAO ROOM HK. unfold RKG. intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI).
  rename m' into m.
  pose proof CTX as CTXc.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 0); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  pose proof DR as DR0. destruct DR as [ZS ST].
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS0 LAY0 GEO0].
  pose proof (geoG_ranges _ GEO0) as (Rgw & Rgh & Rgl).
  pose proof SZ as SZc. destruct SZ as (SZw & SZh & LBS).
  destruct (fbo_buf_okG X 0 WS FOK SZw ltac:(lia)) as (BOK & ELEN & EBP & EBN).
  destruct (flush_ok_fboG X 0 LB FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite SZw in Rss, Rla.
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold rleR. unfold rle_frame in FR. unfold slow_WG in MU. unfold Z_RLE_FBC.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  zs. zstep.
  eapply (evt_cut usegs (fun ms' => exists v5 v6 v7 v10 v13 v14 v15 v16 v17 v28 v29 v30 v31, ms' = MS (rleR L flush r y1 v5 v6 v7 v10
             (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end)) (wz (fb_len X))
             v13 v14 v15 v16 v17 v28 v29 v30 v31) F (wz (symaddr (Symbols.Ubsan.s_deflate_rle + 0x5b0)%Z)) fc None m (seg_rom usegs))).
  { if_cases KB; zify_cond KB.
    - assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      zstep. zs. zstep. zstep. zstep. rewrite ?Z.mod_small by lia.
      rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia. gF.
      apply evt_done. do 13 eexists. unfold rleR. rewrite (EBN NEG).
      replace (wz (ds_strstart X - ds_block_start X mod 18446744073709551616)) with (wz (fb_len X))
        by (apply Z_to_bv_eqm; rewrite ELEN; Z.div_mod_to_equations; lia).
      reflexivity.
    - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      zs. zs. zstep. rewrite ?Z.mod_small by lia.
      replace (Z.land (ds_block_start X) 4294967295) with (ds_block_start X)
        by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
      uwalk (symaddr (Symbols.Ubsan.s_deflate_rle + 0x5b0)%Z) (symaddr (Symbols.Ubsan.s_deflate_rle + 0x624)%Z).
      try rewrite (Z.mod_small (ds_strstart X) 4294967296) by lia.
      first [rewrite (sub_guard_pos (ds_strstart X) (ds_block_start X)) by lia | rewrite (sub_guard (ds_strstart X) (ds_block_start X)) by lia]. rewrite bv_eqb_refl; cbv iota.
      apply evt_done. do 13 eexists. unfold rleR. rewrite (EBP POS).
      replace (wz (ds_strstart X - ds_block_start X)) with (wz (fb_len X)) by (f_equal; rewrite ELEN; reflexivity).
      reflexivity. }
  intros ms' (v5 & v6 & v7 & v10 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & ->). unfold rleR.
  assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
  clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  unfold dout in DOUT.
  zstep. zstep. zstep.
  call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 0 lo).
  1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
  1:{ rewrite ESP. clear - SP16 RSP LOsp. pose proof (unbox _ (box _ SP16)) as SP. Z.div_mod_to_equations. lia. }
  1:{ unfold dlay_belowG. lia. }
  1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact FE. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  name_mem mA. rewrite ESP in PC.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
  destruct (tfb_keep X 0) as (E1 & _ & EO & EAO).
  destruct (fbo2_factsG X 0 FOK RAO) as (FP2 & LB2 & RAO2 & ES2 & _ & _).
  remember (fbo1 X 0) as X1 eqn:EX1.
  assert (DOUT1 : u8arr usegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
  assert (DA1 : dout mA L rest0 (ds_strm X1)) by (unfold dout; exact DOUT1).
  clear DOUT OL DOUT1.
  rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ST. rewrite <- EX1 in ST.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1].
  open_A GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. rewrite ?Z.mod_small by lia. zs. zs. name_mem mB.
  pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF.
  tr_groupsG MUf WMf.
  remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
  assert (EF2 : fbo2 X 0 = X2) by (rewrite EX2, EX1; reflexivity). rewrite EF2 in FP2, LB2, RAO2, ES2.
  assert (ST2 : DSTG mB L X2).
  { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
  assert (DR2 : DREPG mB L X2).
  { split; [|exact ST2]. rewrite ES2. do 4 eexists. exact ZS. }
  assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply rlA_dsz_sbs; exact SZ1c).
  assert (DOUT2 : dout mB L rest0 (ds_strm X2)).
  { assert (DA : dout mA L rest0 (ds_strm X2)) by (rewrite ES2; exact DA1).
    assert (OLX : (length (cs_out_rev (ds_strm X2)) <= length rest0)%nat)
      by (rewrite ES2, EO; pose proof (fbo_out_mono X 0); pose proof (unbox _ ROOM); lia).
    exact (dout_munch _ mA mB L rest0 _ DA (box _ OLX) MUf WMf ltac:(cbn [disjoint_from]; slia)). }
  assert (RM2 : (length (cs_out_rev (ds_strm (flush_pending X2))) <= length rest0)%nat) by (rewrite <- EF2, <- rlA_fbo_fp; exact (unbox _ ROOM)).
  clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend ZS DA1.
  zstep.
  call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
  1:{ exact DR2. } 1:{ exact SZ2. } 1:{ exact DOUT2. } 1:{ exact MI0. } 1:{ rewrite ESP. exact PC. } 1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. unfold dlay_belowG. lia. } 1:{ exact IO. }
  1:{ exact FP2. } 1:{ exact RAO2. } 1:{ exact RM2. } 1:{ reflexivity. }
  name_mem mC.
  lazymatch goal with H : stk usegs mC lo _ |- _ => rewrite ?ESP in H; rename H into STKF end.
  lazymatch goal with H : DREPG mC L _ |- _ => rewrite <- EF2, <- rlA_fbo_fp in H; rename H into DRF end.
  lazymatch goal with H : dszG (flush_pending X2) _ _ _ |- _ => rewrite <- EF2, <- rlA_fbo_fp in H; rename H into SZF end.
  lazymatch goal with H : dout mC L rest0 _ |- _ => rewrite <- EF2, <- rlA_fbo_fp in H; rename H into DOUTF end.
  lazymatch goal with H : mem_inv usegs mC |- _ => rename H into MIF end.
  unfold RKG, rleR in HK. eapply HK.
  split; [exact DRF|]. split; [exact SZF|]. split; [exact DOUTF|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STKF|]. split; [exact MU|]. split; [exact WM| exact MIF].
Qed.
End RSITE.
