(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5H.U.Zg_fw_readG — the wrap-2 (W5G) twin of W5V.U.Zg_fw_readG on the UBSan round-trip image, zlib 1.4 (                  ,           s1).  REPLACE of        's 11-09 1.3.1 G edition: the walk is the 1.4 base's (                           ,             's hand walk) at the G geometry, the same walk as                   at 1.4, over read_buf_win_specGw,       's 1.4 fw_highG (pkg-g2-r1) and fwg_tailG (pkg-g3-r1).  The statement takes the 1.4 forms where the base's do (fj, the frame at sp - 96, s7 = 261, s8 = WS - 262, s9 = 1); like the 1.3.1 W5H edition it has no ds_wrap <> 2 premise. *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_readbuf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_readbuf.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_fw_readG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_defl_iface2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_fast_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_fw_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_readbuf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5H.U.Z_defl_ifaceGw.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* the W5H twin of                   at 1.4: the same walk, without the ds_wrap <> 2 premise (read_buf_win_specGw covers every wrap) *)
(* the base's brc (W5U/U/Zg_fw_tail, which the base read Requires and this text does not) *)
Local Ltac brc := let K := fresh "K" in zstep; if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia |].

Section READ.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (nout lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctxG L WS HS LB inp nout lo r me.
Hypothesis HADL : adler32_stmt.

Lemma fwg_readG : forall (X : deflate_state) (more : Z)
    (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y19 y23 y28 y29 y30 y31 : word) (m : mem),
  FWINVG L WS HS LB inp lo r fj me X m -> fw_wf WS HS X -> cs_avail_in (ds_strm X) < 2^31 ->
  din_tie inp X ->
  more = ds_window_size X - ds_lookahead X - ds_strstart X -> (more = 0 -> 262 < ds_lookahead X) ->
  (cs_avail_in (ds_strm X) <> 0 -> 262 <= ds_lookahead X + more) ->
  evt usegs (fw_post_genG r F fc L WS HS LB (fill_window_high (fwB X more)) inp lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz more) y10 (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17
             (wz (dl_As L + 5932)) y19 (wz 3) (wz 32) (wz 2) (wz 261) (wz (WS - 262)) (wz 1) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_FW_READ) fc None m (seg_rom usegs)).
(*                    (1.4): the 1.4 UBSan register roles (            's base note, prologue `li s7,261`,
   `add s8,s3,-262`, `li s9,1`): s7 = 261, s8 = w_size - 262 (here WS - 262), s9 = 1; none is written again before the
   epilogue.  y23 is unused; it stays a binder so the binder positions do not move. *)
Proof using All.
  intros until m. intros INV FW AI TIE EM ZM FULL. unfold Z_FW_READ.
  pose proof INV as INV0. destruct INV as (DR & SZ & DIN & FR & STK & MU & WM & MI). unfold fw_WG in MU. unfold fw_frame in FR.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY0 BEL IO DIN0]. unfold Z_FILLWIN_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof DR as DR0. destruct DR0 as [ZS ST]. lay_openG LAY0. pose proof BEL as BEL'. below_openG BEL'. pose proof IO as IO'. io_openG IO'.
  pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz _ _ Whs Whsr _ _ _ Wins Wlook Wsl _ _ _ Wni Wai Winl Wti Wwr Wad1 Wad2 _ _ _ Wib].
  pose proof TIE as [TIE1 TIE2]. rewrite TIE1, arr_len_of_list in Winl.
  open_DSTG ST. clear LAY. open_A GA. open_zs ZS.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  destruct (lgo_S _ _ _ _ LAY0) as (_ & LSm & _).
  assert (MS1 : ds_strstart X mod 4294967296 = ds_strstart X) by (apply Z.mod_small; lia).
  assert (LSa : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  (* the 1.4 walk (base fwg_read): strm null check, strm alignment, avail_in = 0 -> fill_window_high *)
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { exfalso; lia. }
  zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { exfalso; apply K2; exact LSa. }
  zs. zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { rewrite (fwB_0 X more) by lia. apply (fw_highG L WS HS LB inp nout lo r fj F fc me CTX X); [exact INV0| exact FW0]. }
  (* the window + strstart and window + strstart + lookahead pointer checks *)
  zs.
  zs.
  zs.
  zs.
  brc.
  zs. zs. zs. zstep.
  replace (0 <? dl_Aw L) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (dl_Aw L + ds_strstart X mod 4294967296 <? 1) with false by (symmetry; apply Z.ltb_ge; rewrite Z.mod_small by lia; lia).
  cbn [Z.b2z Z.lxor]. if_false.
  zs.
  zs.
  zstep. if_cases K6; rewrite ?MS1 in K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { exfalso; lia. }
  zs. zs. zstep.
  replace (ds_lookahead X + (dl_Aw L + ds_strstart X mod 4294967296) <? 1) with false by (symmetry; apply Z.ltb_ge; rewrite MS1; lia).
  cbn [Z.b2z Z.lxor]. if_false.
  zs.
  replace (ds_lookahead X + (dl_Aw L + ds_strstart X mod 4294967296)) with (dl_Aw L + (ds_strstart X + ds_lookahead X)) by (rewrite MS1; lia).
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -96)) = bv_unsigned (r_sp r) + -96) by (apply unsigned_lit; lia).
  clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  (* read_buf (       's W5H G spec, every wrap) *)
  zstep. call (read_buf_win_specGw HADL L WS HS LB X inp nout lo more (ds_strstart X + ds_lookahead X) (dl_Aw L + (ds_strstart X + ds_lookahead X))).
  1:{ exact DR. } 1:{ exact SZ. } 1:{ exact DIN. } 1:{ exact TIE. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. unfold Z_READBUF_STACK. lia. }
  1:{ rewrite ESP. clear - SP16 RSP LOsp. Z.div_mod_to_equations. lia. } 1:{ rewrite ESP. unfold dlay_belowG in *; repeat split; lia. } 1:{ exact IO. }
  1:{ first [exact Wwl | lia]. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact Wwr. }
  1:{ intros W1. destruct (Z.eq_dec (ds_wrap X) 1) as [E1|E1]; [exact (Wad1 E1)| apply Wad2; lia]. }
  1:{ exact Wni. } 1:{ lia. } 1:{ exact Winl. } 1:{ exact Wti. }
  1:{ reflexivity. }
  lazymatch goal with H : stk usegs _ lo (bv_unsigned _) |- _ => rewrite ESP in H; rename H into STK1 end.
  lazymatch goal with H : DREPG _ L (fst _) |- _ => rename H into DR1 end.
  lazymatch goal with H : din _ L inp |- _ => rename H into DIN1 end.
  destruct (read_buf_small X (ds_strstart X + ds_lookahead X) more) as (R1 & R2 & R3 & R4 & R5 & _ & _).
  pose proof (read_buf_wf WS HS X (ds_strstart X + ds_lookahead X) more FW0 eq_refl ltac:(lia) ltac:(lia)) as RW. cbv zeta in RW.
  pose proof (rb_len_range X more ltac:(lia) ltac:(lia)) as (RN1 & RN2 & RN3).
  remember (read_buf X (RB_window (ds_strstart X + ds_lookahead X)) more) as rb eqn:Erb.
  assert (SZ1 : dszG (fst rb) WS HS LB).
  { destruct SZ as (SZa & SZb & SZc). unfold dszG. rewrite Erb. unfold read_buf. cbv zeta.
    repeat match goal with |- context[if ?c then _ else _] => destruct c end; dsred; auto. }
  rewrite (fwB_pos X more ltac:(lia)). rewrite <- Erb.
  (* y23 (s7's old binder) is unused at 1.4, so it is given, as the base gives it (wz 0) *)
  apply (fwg_tailG L WS HS LB inp nout lo r fj F fc me CTX (fst rb) (snd rb) _ _ _ _ _ _ _ _ _ _ _ _ _ (wz 0)).
  - split; [exact DR1|]. split; [exact SZ1|]. split; [exact DIN1|]. split; [exact FR|]. split; [exact STK1|]. split; [exact MU|]. split; [exact WM| assumption].
  - exact (proj1 RW).
  - rewrite R1. lia.
  - rewrite R4, R3, R1. lia.
  - rewrite R3, R2, R1. intros Hsmall. pose proof (FULL ltac:(lia)) as F2. unfold rb_len in *.
    destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia.
Qed.
End READ.
