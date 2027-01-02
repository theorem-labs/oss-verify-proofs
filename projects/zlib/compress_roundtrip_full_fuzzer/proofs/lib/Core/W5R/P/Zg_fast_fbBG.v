(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         geometry unit g-Zg_fast_fbBG: prove each frozen W5R/P/ZGS_fast.v statement below (mmap-port template r2; the old
   script of W5R/P/Zg_fast_fbB.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_fast_fbB.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt bfb3b46e6ec1587fe40b5b1b767bd705 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_lmatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast2
  ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.LmatchModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_fast.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateOverlay
  ubsan_halts.Z.SendModel ubsan_halts.Z.RefFlushBlk13 ubsan_halts.Z.ZCorollaries.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (
  applier): winner W5R/P/Z_dkitG.v *)

Lemma fast_fbBG : fast_fbB_stmtG.
Proof.
  unfold fast_fbB_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB Q X
    x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 m FINV FOK RAO ROOM HK.
  unfold tr_flush_block_stmtG in HTFBLK. unfold tr_flush_bits_stmtG in HTFB.
  destruct FINV as (DR & DSZ & DOUT & _ & (j0 & FR) & STK & MU & WM & MI).
  pose proof CTX as CTX1. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  apply box in SP16.
  assert (OL0 : (length (cs_out_rev (ds_strm X)) <= length rest0)%nat) by (pose proof (fbo_out_mono X 1); lia).
  pose proof (outv_length rest0 (ds_strm X) OL0) as OL. clear OL0.
  apply box in ROOM.
  pose proof DR as DR0. pose proof DSZ as DSZ0. destruct DR as [ZS ST]. open_DSTG ST.
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  destruct DSZ as (SZw & SZh & SZl).
  destruct (flush_ok_fboG X 1 LB FOK SZl) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (fbo_buf_okG X 1 WS FOK SZw ltac:(lia)) as (BOK & ELEN & EBP & EBN).
  rewrite SZw in Rss, Rla.
  open_A GA. lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR. unfold fast_frame in FR. unfold slow_WG in MU.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  unfold FKsG in HK. unfold Z_FAST_FBB.
  zs. zs.
  eapply (evt_cut psegs (fun ms' => ms' = _)).
  { if_cases KB; zify_cond KB.
    -
      assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      do 4 zs. rewrite ?Z.mod_small by lia.
      replace (wz 0) with (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end)) at 1 by (rewrite (EBN NEG); reflexivity).
      apply evt_done. reflexivity.
    - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      do 8 zs. rewrite ?Z.mod_small by lia.
      replace (wz (dl_Aw L + Z.land (ds_block_start X) 4294967295)) with (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end))
        by (rewrite (EBP POS); fold (wrap32 (ds_block_start X)); rewrite wrap32_id by lia; reflexivity).
      apply evt_done. reflexivity. }
  intros ms' ->.
  replace (wz (ds_strstart X - ds_block_start X mod 18446744073709551616)) with (wz (fb_len X))
    by (apply Z_to_bv_eqm; rewrite ELEN; Z.div_mod_to_equations; lia).
  zs.
  assert (RL : relro_clean m) by (apply (slow_relroG L WS HS LB inp rest0 lo r me CTX1); exact MU).
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
  clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  unfold dout in DOUT.
  zh_drop_defs.
  eapply evt_cut; [ eapply (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 1 lo) | ].
  1:{ exact DR0. } 1:{ exact DSZ0. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
  1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
  1:{ unfold dlay_belowG. lia. }
  1:{ rewrite Z.mul_comm. exact BI. } 1:{ exact FBS. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  intros ms' PO.
  destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & mA & PC & MUc & WMc & MIc & STKc & DRc & POST).
  transport_after_call psegs m mA MUc WMc. clear MUc WMc.
  try match goal with H : mem_inv psegs m |- _ => clear H end.
  try clear m.
  try rewrite ESP in PC. subst ms'.
  try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity) end).
  change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in POST.
  change (tr_flush_block X (fb_buf X) (fb_len X) 1) with (fbo1 X 1) in DRc.
  unfold DREPG in DRc. destruct DRc as [ZS ST].
  pose proof (fbo_eq X 1) as EFB.
  destruct (tfb_keep X 1) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 1) as ES.
  unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
  remember (fbo1 X 1) as X1 eqn:EX1.
  assert (DOUT1 : u8arr psegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
  assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
  assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
  clear DOUT OL.
  open_zs ZS.
  unfold dszG in POST. destruct POST as (SZ1w & SZ1h & SZ1l).
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1]. open_A GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
  do 4 zs. name_mem mB.
  tr_groupsG MUf WMf.
  remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
  assert (ST2 : DSTG mB L X2).
  { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
  clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  zs. zs.
  zh_drop_defs.
  eapply evt_cut; [ eapply (HTFB L WS HS LB X2) | ].
  1:{ exact ST2. } 1:{ rewrite EX2. unfold dszG in *. cbn [ds_w_size ds_hash_size ds_lit_bufsize set_block_start]. repeat split; assumption. } 1:{ eassumption. } 1:{ rewrite Z.mul_comm. exact BI9. } 1:{ rewrite Z.mul_comm. exact PB10. } 1:{ reflexivity. }
  intros ms' PO.
  destruct PO as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & mC & PC2 & MUc2 & WMc2 & MIc2 & DSTc & DSZc).
  transport_after_call psegs mB mC MUc2 WMc2. clear MUc2 WMc2.
  try clear mB.
  subst ms'.
  try (lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) => replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (apply bv_eq; vm_compute; reflexivity) end).
  unfold DSTG in DSTc. destruct DSTc as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSd LAYd GEOd].
  unfold dszG in DSZc. destruct DSZc as (SZ2w & SZ2h & SZ2l).
  remember (tr_flush_bits X2) as d1 eqn:Ed1.
  assert (E2 : tr_flush_bits (set_block_start (fbo1 X 1) (ds_strstart (fbo1 X 1))) = tr_flush_bits X2) by (rewrite EX2, <- EX1; reflexivity).
  assert (DZd1 : dszG d1 WS HS LB) by (unfold dszG; exact (conj SZ2w (conj SZ2h SZ2l))).
  assert (EL : fp_len d1 = if cs_avail_out (ds_strm X1) <? ds_pending d1 then cs_avail_out (ds_strm X1) else ds_pending d1).
  { unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  remember (fp_len d1) as flen eqn:Eflen. clear Eflen.
  clear FOK RAO BOK ELEN EBP EBN FBS BI Rdiff Rbs Rss Rla Rwb DR0 DSZ0 RBS RL E1 EO EAO ST2 I0 BI9 PB10 EX1 EX2 Ed1.
  open_A GA.
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] mC) as MUf.
  pose proof (wmono_refl psegs mC) as WMf.
  zs. zs. zstep. (* 1.4: ld pending whole, lwu avail_out *)
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
  eapply (evt_cut psegs (fun ms' => ms' = _)).
  { if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm X1) <? ds_pending d1) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending d1)) with (wz flen) by (f_equal; lia). apply evt_done. reflexivity.
    - assert (EA : flen = cs_avail_out (ds_strm X1)) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
      zstep. apply evt_done. rewrite EA. reflexivity. }
  intros ms' ->. clear EL.
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  -
    assert (SI : FINVG L WS HS LB flush rest0 lo r me (flush_block_only X 1) mC).
    { replace (flen =? 0) with true in EFB by (symmetry; apply Z.eqb_eq; lia).
      split; [rewrite EFB; split|split; [ (rewrite EFB; exact DZd1) | split; [rewrite EFB|split; [exact ROOM|]]]].
      - rewrite ES. do 4 eexists. exact ZS.
      - constructor; [do 5 eexists; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENSd| exact LAYd | exact GEOd].
      - rewrite ES; exact DOUT1.
      - split; [exists j0; exact FR|]. split; [rewrite ESP in STKc; exact STKc|]. split; [exact MU|]. split; [exact WM| eassumption]. }
    eapply HK. exact SI.
  -
    replace (flen =? 0) with false in EFB by (symmetry; apply Z.eqb_neq; lia).
    do 4 zstep. rewrite ?Z.mod_small by lia.
    remember (length (cs_out_rev (ds_strm X1))) as k eqn:Ek.
    assert (KL : (k + Z.to_nat flen <= length rest0)%nat).
    { apply unbox in ROOM. rewrite EFB, fp_tail_out, cs_emit_out_len', ES, <- Ek, arr_slice_length' in ROOM. lia. }
    pose proof (u8arr_sub_bytes _ (dl_Ab L) _ (Z.to_nat (ds_pending_out d1)) (Z.to_nat flen) Gpend ltac:(rewrite av8_length; lia)) as SRC.
    rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
    assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen)) = Z.to_nat flen)
      by (rewrite length_map; apply arr_slice_length').
    destruct (u8arr_split3 _ (dl_NO L) _ k (Z.to_nat flen) DOUT1 ltac:(rewrite OL1; lia)) as (O1 & O2 & O3). clear DOUT1.
    assert (LO1 : length (firstn k (outv rest0 (ds_strm X1))) = k) by (rewrite length_firstn, OL1; lia).
    assert (LO3 : length (skipn (k + Z.to_nat flen) (outv rest0 (ds_strm X1))) = (length rest0 - (k + Z.to_nat flen))%nat) by (rewrite length_skipn, OL1; lia).
    call (memcpy_Z (dl_NO L + Z.of_nat k) (dl_Ab L + ds_pending_out d1) flen).
    1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ zsepG. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    match goal with HPC0 : rw_cells psegs _ (dl_NO L + Z.of_nat k) _ |- _ => pose proof (u8arr_join3k _ (dl_NO L) _ _ _ k (Z.to_nat flen) LO1 O1 HPC0 O3) as OUT end.
    fold (zb8 (arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen)) in OUT.
    rewrite <- (arr_slice_length' (ds_pending_buf d1) (ds_pending_out d1) flen) in OUT. rewrite Ek in OUT.
    rewrite <- outv_emit in OUT by (rewrite <- Ek, arr_slice_length'; exact KL).
    assert (OL' : length (outv rest0 (cs_emit (ds_strm X1) (arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen))) = length rest0).
    { apply outv_length. rewrite cs_emit_out_len, arr_slice_length', <- Ek. lia. }
    clear O1 O3 POST SRC LSRC LO1 LO3.
    do 16 zs.
    if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    +
      unfold fp_tail in EFB. cbv zeta in EFB. replace (ds_pending d1 - flen =? 0) with false in EFB by (symmetry; apply Z.eqb_neq; lia).
      tr_groupsG MUf WMf.
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (SI : FINVG L WS HS LB flush rest0 lo r me (flush_block_only X 1) mm) end.
      { split; [rewrite EFB; split|split; [ (rewrite EFB; unfold fp_tail; cbv zeta; unfold dszG; dsred; exact (conj SZ2w (conj SZ2h SZ2l))) | split; [rewrite EFB|split; [exact ROOM|]]]].
        - rewrite ES. eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
          rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek; close_cells ZS.
        - constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENSd | exact LAYd | exact GEOd].
        - rewrite ES; dsred; exact OUT.
        - split; [exists j0; exact FR|]. split; [rewrite ESP in STKc; exact STKc|]. split; [exact MU|]. split; [exact WM| eassumption]. }
      eapply HK. exact SI.
    +
      do 2 zs.
      unfold fp_tail in EFB. cbv zeta in EFB. replace (ds_pending d1 - flen =? 0) with true in EFB by (symmetry; apply Z.eqb_eq; lia).
      tr_groupsG MUf WMf.
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (SI : FINVG L WS HS LB flush rest0 lo r me (flush_block_only X 1) mm) end.
      { split; [rewrite EFB; split|split; [ (rewrite EFB; unfold fp_tail; cbv zeta; unfold dszG; dsred; exact (conj SZ2w (conj SZ2h SZ2l))) | split; [rewrite EFB|split; [exact ROOM|]]]].
        - rewrite ES. eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
          rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek; close_cells ZS.
        - constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENSd | exact LAYd | exact GEOd].
        - rewrite ES; dsred; exact OUT.
        - split; [exists j0; exact FR|]. split; [rewrite ESP in STKc; exact STKc|]. split; [exact MU|]. split; [exact WM| eassumption]. }
      eapply HK. exact SI.
Qed.
