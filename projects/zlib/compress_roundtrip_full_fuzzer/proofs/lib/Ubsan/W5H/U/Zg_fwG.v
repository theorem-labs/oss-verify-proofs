(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5H.U.Zg_fwG — the wrap-2 (W5G) twin of W5V.U.Zg_fwG on the UBSan round-trip image, zlib 1.4 (                  ,           s1).  REPLACE of        's 11-09 1.3.1 G edition: the prologue walk is the 1.4 base's (             ,             's hand walk: the 96-byte frame with the 8-byte junk slot fj at sp - 96, the dl_As alignment check) at the G geometry; the slide and read calls take the 1.4 fwg_slide_stageG / fwg_readG (       , fj).  The theorem statement (                    's fill_window_stmtgG) is unchanged. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_readbuf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_fw_highG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_insertG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fw_tailG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fw_readG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fw_slideG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fwG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5H.U.Zg_fw_readG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_readbuf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Z_defl_ifaceGw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Local Notation psegs := RtImageU.rtu_psegs.

Ltac zu := zs; try (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => gdecide_false end).

Theorem fill_window_specgG : adler32_stmt -> fill_window_stmtgG.
Proof.
  intros HADL. unfold fill_window_stmtgG. intros until m. intros DR SZ DIN TIE MI STK LOG SP16 BEL IO FW AI BSR ->. unfold Z_FILL_WINDOW.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  enough (G : evt psegs (fw_post_genG r F fc L WS HS LB (fill_window d) inp lo m)
                (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz Z_FILL_WINDOW) fc None m (seg_rom psegs))) by exact G.
  pose proof (stg_lay _ _ _ _ (proj2 DR)) as LAYs. pose proof SZ as (SZw & SZh & SZl).
  pose proof LAYs as LAY. rewrite SZw, SZh, SZl in LAY. clear LAYs.
  pose proof (stg_geo _ _ _ _ (proj2 DR)) as GEO. pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  assert (LO : lo <= bv_unsigned sp - Z_FILLWIN_STACK) by (unfold Z_FILLWIN_STACK; unfold Z_FILLWIN_STACKG, Z_FILLWIN_STACK in LOG; lia).
  assert (CTX : fw_ctxG L WS HS LB inp nout lo r m) by (constructor; assumption).
  assert (LOG' : lo <= bv_unsigned (r_sp r) - Z_FILLWIN_STACKG) by exact LOG.
  rewrite (fill_window_eqgG WS HS d FW).
  pose proof (fwA_factsgG WS HS d FW) as FA. pose proof (proj1 (fw_more_eqgG WS HS d FW)) as EMQ.
  lay_openG LAY. destruct (lgo_s _ _ _ _ LAY) as (_ & ASM16 & _). pose proof BEL as BEL0. below_openG BEL0. pose proof IO as I0. io_openG I0. unfold Z_FILLWIN_STACK in LO.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz _ _ Whs Whsr _ _ _ Wins Wlook Wsl _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  pose proof DR as DR0. destruct DR0 as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
  pose proof (munch_refl (fw_WG L WS HS lo r) m) as MU. unfold fw_WG in MU. cbn [r_sp r] in MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl psegs m) as WMf.

  (* the 1.4 prologue (base): the 96-byte frame (the 8-byte junk slot at sp - 96, then s9 .. s0, ra), the dl_As
     alignment check, the register roles s7 = 261, s8 = w_size - 262, s9 = 1 *)
  carve_frame 96%nat STK.
  do 14 zs.
  assert (AL2 : Z.land (dl_As L) 7 = 0).
  { replace 7 with (Z.ones 3) by reflexivity. rewrite Z.land_ones by lia. change (2^3) with 8. lia. }
  assert (AB2 : bv_eqb (wz (Z.land (dl_As L) 7)) (wz 0) = true) by (rewrite AL2; reflexivity).
  zstep. rewrite AB2. cbn [negb].
  repeat (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail | _ => zs; rewrite ?Wws end).
  name_mem mH. clear GA.
  lazymatch type of FR with rw_cells _ _ _ (CB 8 ?x :: _) => set (fj := x) in FR end.
  assert (INV : FWINVG L WS HS LB inp lo r fj m d mH).
  { split.
    { apply (DREPG_agree m mH L d DR).
      - eapply ag_blocksG_munch; [exact (stg_lay _ _ _ _ (proj2 DR))| lia| lia| lia| exact MUf| exact WMf| | | | |];
          cbn [disjoint_from]; slia.
      - apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia]. }
    split; [exact SZ|]. split; [exact (fw_dinG L WS HS LB inp nout lo r m CTX mH MU)|]. split; [unfold fw_frame; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption]. }
  clear MUf WMf FR STK MU WM.
  rewrite ?(Z.mod_small (ds_lookahead d) 4294967296) by lia.
  rewrite ?Wws.
  replace (wz (ds_window_size d - (ds_lookahead d + ds_strstart d))) with (wz (fw_more0 d)) by (unfold fw_more0; f_equal; lia).
  if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  -
    unfold fwAG, moreAG, slide_condG. replace (WS + (WS - 262) <=? ds_strstart d) with false by (symmetry; apply Z.leb_gt; lia).
    unfold fwAG, moreAG, slide_condG in FA. replace (WS + (WS - 262) <=? ds_strstart d) with false in FA by (symmetry; apply Z.leb_gt; lia).
    destruct FA as (_ & _ & _ & _ & _ & _ & ZL0 & FULL0).
    apply (fwg_readG L WS HS LB inp nout lo r fj F fc m CTX HADL d (fw_more0 d)).
    all: try first [exact (wz 0) | exact INV | exact FW0 | exact AI | exact TIE | (unfold fw_more0; lia) | exact ZL0 | exact FULL0].
  -
    unfold fwAG, moreAG, slide_condG in FA |- *. replace (WS + (WS - 262) <=? ds_strstart d) with true in FA |- * by (symmetry; apply Z.leb_le; lia).
    rewrite EMQ in FA |- *. destruct FA as (FW1 & WR1 & ZS1 & _ & EM1 & _ & ZL1 & FULL1).
    destruct (fw_slide_wf WS HS d (fw_more0 d) FW0 ltac:(lia) ltac:(unfold fw_more0; lia)) as (_ & _ & _ & ES1).
    eapply (fwg_slide_stageG L WS HS LB inp nout lo r fj F fc m CTX d (fw_more0 d)).
    all: try first [exact INV | exact FW0 | exact BSR | (unfold fw_more0; lia) | lia | solve [exact (wz 0)]].
    intros mA v1 v5 v6 v7 v10 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 INV1.
    replace (wz (WS + fw_more0 d)) with (wz (fw_more0 d + WS)) by (f_equal; lia).
    replace (wz (ds_strstart d - WS)) with (wz (ds_strstart (fw_slide d WS (fw_more0 d)))) by (f_equal; exact ES1).
    apply (fwg_readG L WS HS LB inp nout lo r fj F fc m CTX HADL (fw_slide d WS (fw_more0 d)) (fw_more0 d + WS)).
    all: try first [exact (wz 0) | exact INV1 | exact FW1 | (rewrite ZS1; exact AI) | (unfold din_tie; rewrite ZS1; exact TIE) | exact EM1 | exact ZL1 | exact FULL1].
Qed.
