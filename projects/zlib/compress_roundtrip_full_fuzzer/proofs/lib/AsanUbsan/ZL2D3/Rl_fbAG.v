(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2D3.Rl_fbAG: derived by                from Hf_fbAG_v2.v (md5                                 ), the deflate_huff twin, by the renames
   live Rl_fb* differs from Hf_fb* by (                       ). *)
(* ZL2D3.Hf_fbAG: geometry unit of live ZL2D3/Hf_fbA (                       ,           s4; mmap-port template r2):
          's accepted unit W5R/P/Z_slow_fbAG (its deflate_slow sibling) carried onto Hf_fbA by a 3-way merge
   (                        ), the twelve conflicts resolved by hand to huff's names and its 80-byte frame. NEW. *)
(*              D3 port (                   ) of live GzDA/Hf_fbA.v md5                                  onto rt292 *)
(** * GzDA.Hf_fbA: deflate_huff's in-loop FLUSH_BLOCK(s, 0) (        ..        )

    As the kit's [P.Zg_fast_fbA], on deflate_huff's code: _tr_flush_block (at sp - 80) on the window from
    block_start (masked with s4), block_start = strstart, then the inlined flush_pending (_tr_flush_bits, the
    memcpy to next_out and the pending bookkeeping, scratch s7/s2/s8/s3), and on to the avail_out test at        . *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.F_memcpy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefFlushBlk13
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2
  ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow5 ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeW
  ubsan_halts.Z.LmatchModel ubsan_halts.Z.ZCorollaries.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2D3.Rl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateOverlay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.

(**        's two size-carriage helpers (Z_slow_fbAG's), renamed for this file *)
Lemma rlA_dsz_sbs : forall s v WS HS LB, dszG s WS HS LB -> dszG (set_block_start s v) WS HS LB.
Proof. intros s v WS HS LB (A & B & C). unfold dszG, set_block_start. cbn [ds_w_size ds_hash_size ds_lit_bufsize]. repeat split; assumption. Qed.

Lemma rlA_dsz_fpt : forall s n WS HS LB, dszG s WS HS LB -> dszG (fp_tail s n) WS HS LB.
Proof.
  intros s n WS HS LB (A & B & C). unfold fp_tail. cbv zeta. unfold dszG.
  destruct (ds_pending s - n =? 0); cbn [ds_w_size ds_hash_size ds_lit_bufsize set_strm set_pending_out set_pending]; repeat split; assumption.
Qed.

Section RFBAG.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFBLK : tr_flush_block_stmtG.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma rle_fbAG : forall (Q : machine_state -> Prop) (X : deflate_state),
  flush_ok X 0 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat ->
  RKG L WS HS LB flush rest0 lo r F fc me Q Z_RLE_AOUT (flush_block_only X 0) ->
  RKAG L WS HS LB flush rest0 lo r F fc me Q X.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX HTFBLK HTFB.
  intros Q X FOK RAO ROOM KA. unfold RKAG. intros until m'. intros (DR & SZ & DOUT & _ & (j0 & FR) & STK & MU & WM & MI). rename m' into m.
  pose proof CTX as CTXc.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  pose proof BEL as BELc.
  apply box in SP16.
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
  unfold rleRG. unfold rle_frameG in FR. unfold slow_WG in MU.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.

  unfold Z_RLE_AOUT, RKG, rleRG in KA. unfold Z_RLE_FBA.
  zs. zs.
  eapply (evt_cut psegs (fun ms' => ms' = _)).
  { if_cases KB; zify_cond KB.
    -
      assert (NEG : ds_block_start X < 0) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      do 6 zs. rewrite ?Z.mod_small by lia.
      replace (wz 0) with (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end)) at 1 by (rewrite (EBN NEG); reflexivity).
      apply evt_done. reflexivity.
    - assert (POS : 0 <= ds_block_start X) by (change (2^63) with 9223372036854775808 in RBS; Z.div_mod_to_equations; lia).
      do 9 zs. rewrite ?Z.mod_small by lia.
      replace (wz (dl_Aw L + Z.land (ds_block_start X) 4294967295)) with (wz (match fb_buf X with Some off => dl_Aw L + off | None => 0 end))
        by (rewrite (EBP POS); fold (wrap32 (ds_block_start X)); rewrite wrap32_id by lia; reflexivity).
      apply evt_done. reflexivity. }
  intros ms' ->.
  replace (wz (ds_strstart X - ds_block_start X mod 18446744073709551616)) with (wz (fb_len X))
    by (rewrite ELEN; apply Z_to_bv_eqm; Z.div_mod_to_equations; lia).
  zs.

  assert (RL : relro_clean m) by exact (slow_relroG _ _ _ _ _ _ _ _ _ CTXc _ MU).
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
  clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  unfold dout in DOUT.

  call (HTFBLK L WS HS LB X (fb_buf X) (fb_len X) 0 lo).
  1:{ exact DR0. } 1:{ exact SZc. } 1:{ exact MI. } 1:{ exact RL. } 1:{ rewrite ESP. exact STK. } 1:{ unfold Z_TRFB_STACK in *. lia. }
  1:{ rewrite ESP. pose proof (unbox _ SP16). Z.div_mod_to_equations. lia. }
  1:{ unfold dlay_belowG. lia. }
  1:{ replace (4 * LB) with (LB * 4) by lia. exact BI. } 1:{ exact FBS. } 1:{ exact BOK. } 1:{ unfold fb_len. apply wrap64_range. } 1:{ lia. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  name_mem mA. rewrite ESP in PC.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in POST.
  pose proof (fbo_eq X 0) as EFB.
  destruct (tfb_keep X 0) as (E1 & _ & EO & EAO). pose proof (fbo3_strm X 0) as ES.
  unfold fbo3, fbo2 in EFB, ES, BI9, PB10, RP10, RPO10, RPOL, RTO.
  remember (fbo1 X 0) as X1 eqn:EX1.
  assert (DOUT1 : u8arr psegs mA (dl_NO L) (outv rest0 (ds_strm X1))) by (unfold outv; rewrite EO; exact DOUT).
  assert (OL1 : length (outv rest0 (ds_strm X1)) = length rest0) by (unfold outv; rewrite EO; exact OL).
  assert (RAO1 : 0 <= cs_avail_out (ds_strm X1) < 2^31) by (rewrite EAO; exact RAO).
  clear DOUT OL.
  rename POST into SZ1. match goal with H : DREPG _ _ _ |- _ => destruct H as [ZS ST] end.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ZS. rewrite <- EX1 in ZS. open_zs ZS.
  change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0) in ST. rewrite <- EX1 in ST.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS1 LAY1 GEO1].
  open_A GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.

  do 4 zs. name_mem mB.
  pose proof SZ1 as SZ1c. destruct SZ1 as (S1w & S1h & S1l). pose proof (lgo_sw _ _ _ _ LAY) as SWF. pose proof (lgo_wp _ _ _ _ LAY) as WPF.
  tr_groupsG MUf WMf.
  remember (set_block_start X1 (ds_strstart X1)) as X2 eqn:EX2.
  assert (ST2 : DSTG mB L X2).
  { rewrite EX2. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS1 | exact LAY1 | exact GEO1]. }
  assert (SZ2 : dszG X2 WS HS LB) by (rewrite EX2; apply rlA_dsz_sbs; exact SZ1c).
  clear MUf WMf GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.

  zs. zs.
  call (HTFB L WS HS LB X2).
  1:{ exact ST2. } 1:{ exact SZ2. } 1:{ eassumption. } 1:{ replace (4 * LB) with (LB * 4) by lia. exact BI9. } 1:{ replace (4 * LB) with (LB * 4) by lia. exact PB10. } 1:{ reflexivity. }
  name_mem mC.
  rename POST into SZd. match goal with H : DSTG _ _ _ |- _ => destruct H as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSd LAYd GEOd] end.
  assert (SZf : dszG (flush_block_only X 0) WS HS LB).
  { rewrite fbo_eq. unfold fbo3, fbo2. rewrite <- EX1, <- EX2. destruct (fp_len (tr_flush_bits X2) =? 0) eqn:E0; [exact SZd | apply rlA_dsz_fpt; exact SZd]. }
  remember (tr_flush_bits X2) as d1 eqn:Ed1.
  assert (EL : fp_len d1 = if cs_avail_out (ds_strm X1) <? ds_pending d1 then cs_avail_out (ds_strm X1) else ds_pending d1).
  { unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  remember (fp_len d1) as flen eqn:Eflen.
  clear FOK LBS RAO BOK ELEN EBP EBN FBS BI Rdiff Rbs Rss Rla Rwb DR0 RBS RL E1 EO EAO  ST2 LENS0 I0 BI9 PB10 EX2 Ed1.
  open_A GA.
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] mC) as MUf.
  pose proof (wmono_refl psegs mC) as WMf.

  zs. zs. zstep. (* 1.4: ld pending whole, lwu avail_out *)
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
  try (change (tr_flush_block X (fb_buf X) (fb_len X) 0) with (fbo1 X 0)). try rewrite <- EX1.
  try rewrite zx32_wz by lia. (* 1.4: lwu avail_out *)
  eapply (evt_cut psegs (fun ms' => ms' = _)).
  { if_cases K; try rewrite sx32_wz in K by lia; zify_cond K; rewrite ?unsigned_lit in K by lia.
    (* 1.4: bltu pending, avail_out (taken = pending < avail_out), else mv len, avail_out; Z_slow_fbAG's 1.4 form *)
    - replace (cs_avail_out (ds_strm X1) <? ds_pending d1) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending d1)) with (wz flen) by (f_equal; lia). apply evt_done. reflexivity.
    - assert (EA : flen = cs_avail_out (ds_strm X1)) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
      zstep. apply evt_done. rewrite EA. reflexivity. }
  intros ms' ->. clear EL.
  zstep. if_cases K0; try rewrite sx32_wz in K0 by lia; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  -
    assert (SI : RINVG L WS HS LB rest0 lo r me (flush_block_only X 0) mC).
    { assert (F0 : (flen =? 0) = true) by (rewrite Z.eqb_eq; lia). rewrite F0 in EFB.

      split; [rewrite EFB; split|split; [exact SZf|split; [rewrite EFB|split; [exact ROOM|]]]].
      - rewrite ES. do 4 eexists. exact ZS.
      - constructor; [do 5 eexists; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENSd| exact LAYd | exact GEOd].
      - rewrite ES; exact DOUT1.
      - split; [exists j0; exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }

    eapply KA. exact SI.

  -
    replace (flen =? 0) with false in EFB by (symmetry; apply Z.eqb_neq; lia).
    (* 1.4: no sll/srl zero-extension of len *) do 4 zstep. rewrite ?Z.mod_small by lia.
    remember (length (cs_out_rev (ds_strm X1))) as k eqn:Ek.
    pose proof SZd as SZd0. destruct SZd0 as (SDW & SDH & SDL). try rewrite <- Ed1 in SDW, SDL.
    pose proof RPOL as RPOL1. try rewrite <- EX1 in RPOL1. try rewrite <- EX2 in RPOL1. try rewrite <- Ed1 in RPOL1.
    assert (KL : (k + Z.to_nat flen <= length rest0)%nat).
    { apply unbox in ROOM. rewrite EFB, fp_tail_out, cs_emit_out_len', ES, <- Ek, arr_slice_length' in ROOM. lia. }
    pose proof (u8arr_sub_bytes _ (dl_Ab L) _ (Z.to_nat (ds_pending_out d1)) (Z.to_nat flen) Gpend ltac:(rewrite av8_length; rewrite SDL; lia)) as SRC.
    rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
    assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen)) = Z.to_nat flen)
      by (rewrite length_map; apply arr_slice_length').
    destruct (u8arr_split3 _ (dl_NO L) _ k (Z.to_nat flen) DOUT1 ltac:(rewrite OL1; lia)) as (O1 & O2 & O3). clear DOUT1.
    assert (LO1 : length (firstn k (outv rest0 (ds_strm X1))) = k) by (rewrite length_firstn, OL1; lia).
    assert (LO3 : length (skipn (k + Z.to_nat flen) (outv rest0 (ds_strm X1))) = (length rest0 - (k + Z.to_nat flen))%nat) by (rewrite length_skipn, OL1; lia).
    call (memcpy_Z (dl_NO L + Z.of_nat k) (dl_Ab L + ds_pending_out d1) flen).
    1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ zsepG. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    pose proof (u8arr_join3k _ (dl_NO L) _ _ _ k (Z.to_nat flen) LO1 O1 PC0 O3) as OUT.
    fold (zb8 (arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen)) in OUT.
    rewrite <- (arr_slice_length' (ds_pending_buf d1) (ds_pending_out d1) flen) in OUT. rewrite Ek in OUT.
    rewrite <- outv_emit in OUT by (rewrite <- Ek, arr_slice_length'; exact KL).
    assert (OL' : length (outv rest0 (cs_emit (ds_strm X1) (arr_slice (ds_pending_buf d1) (ds_pending_out d1) flen))) = length rest0).
    { apply outv_length. rewrite cs_emit_out_len, arr_slice_length', <- Ek. lia. }
    clear O1 O3 PC0 POST SRC LSRC LO1 LO3.
    do 16 zs.
    if_cases K1; try rewrite sx32_wz in K1 by lia; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
    +
      unfold fp_tail in EFB. cbv zeta in EFB. replace (ds_pending d1 - flen =? 0) with false in EFB by (symmetry; apply Z.eqb_neq; lia).
      tr_groupsG MUf WMf.
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (SI : RINVG L WS HS LB rest0 lo r me (flush_block_only X 0) mm) end.
      { split; [rewrite EFB; split|split; [exact SZf|split; [rewrite EFB|split; [exact ROOM|]]]].
        - rewrite ES. eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
          rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek; close_cells ZS.
        - constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENSd | exact LAYd | exact GEOd].
        - rewrite ES; dsred; exact OUT.
        - split; [exists j0; exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }

      eapply KA. exact SI.

    +

      do 3 zs.

      unfold fp_tail in EFB. cbv zeta in EFB. replace (ds_pending d1 - flen =? 0) with true in EFB by (symmetry; apply Z.eqb_eq; lia).
      tr_groupsG MUf WMf.
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (SI : RINVG L WS HS LB rest0 lo r me (flush_block_only X 0) mm) end.
      { split; [rewrite EFB; split|split; [exact SZf|split; [rewrite EFB|split; [exact ROOM|]]]].
        - rewrite ES. eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; unfold cs_emit; dsred;
          rewrite ?rev_append_rev, ?length_app, ?length_rev, ?arr_slice_length', <- ?Ek; close_cells ZS.
        - constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                       | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENSd | exact LAYd | exact GEOd].
        - rewrite ES; dsred; exact OUT.
        - split; [exists j0; exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }

      eapply KA. exact SI.

Qed.
End RFBAG.
