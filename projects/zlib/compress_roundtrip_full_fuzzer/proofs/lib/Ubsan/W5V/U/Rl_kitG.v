(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Rl_kitG — deflate_rle's machine frame and continuation shapes at every deflateInit2 geometry, on the
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
      UBSan round-trip image (                  , roots follow-on DRAFT; the U twin of plain              + Rl_kitG,
      built like W5V/U/Hf_kitG).

    Read off the UBSan binary (w5u/startup-dis/all.dis); the U base never walked deflate_rle.  deflate_rle at        
    (up to the UBSan trap at        ) saves ra and s0..s11 in a 128-byte frame above two locals and a padding slot:
    [sp] = padding ([CB 8 fj]), [sp + 8] = s + 2504 (dyn_dtree), [sp + 16] = 2^64 - 1 - (s + 2504) (UBSan's bound for
    the dyn_dtree index).  Through its loop it keeps ([rleR]):
      s0 = s, s1 = flush, s2 = 0xffffffff, s3 = 2^64 - 1, s4 = s + 212 (dyn_ltree), s5 = 259, s6 = 3, s7 = 1,
      s8 = s + 5888 (sym_buf's cell), s9 = 2^64 - 1 - (s + 212), s10 = 2^64 - 3, s11 = 250.
    flush_pending is a CALL (       ), so the exits keep this shape (no plain [RKsG]).  The loop's points:
      HEAD         (lookahead >= 259, else fill_window), SCAN         (a0 = lookahead, a1 = strstart; the run scan),
      MATCH         (a1 = match_length; _tr_tally_dist (1, len - 3)), LIT         (_tr_tally_lit), FBA        
      (a0 = the new strstart), AOUT        , NEEDMORE         (flush = 0 and lookahead < 259 after the fill:
      return 0), TAIL         (insert = 0; FINISH -> FBB        , else SYMC        ), FBC        , FINB        ,
      FINC        , EPI        .
    Unlike plain, the U SCAN gets (a0, a1) = (lookahead, strstart) and the U MATCH a1 = match_length only.  NEW. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_DEFLATE_RLE : Z := (symaddr Symbols.Ubsan.s_deflate_rle).
Definition Z_RLE_HEAD : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x8c)%Z).
Definition Z_RLE_SCAN : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0xcc)%Z).
Definition Z_RLE_MATCH : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x1d8)%Z).
Definition Z_RLE_LIT : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x304)%Z).
Definition Z_RLE_FBA : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x3f8)%Z).
Definition Z_RLE_AOUT : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x474)%Z).
Definition Z_RLE_NEEDMORE : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x490)%Z).
Definition Z_RLE_TAIL : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x498)%Z).
Definition Z_RLE_FBB : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x4a4)%Z).
Definition Z_RLE_SYMC : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x4e4)%Z).
Definition Z_RLE_FBC : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x4ec)%Z).
Definition Z_RLE_FINB : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x560)%Z).
Definition Z_RLE_FINC : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x5cc)%Z).
Definition Z_RLE_EPI : Z := (symaddr (Symbols.Ubsan.s_deflate_rle + 0x5e8)%Z).

Definition rle_frame (fj : list byte) (L : dlay) (r : sregs) : list cell :=
  [CB 8 fj; C8 (wz (dl_As L + 2504)); C8 (wz (18446744073709551615 - (dl_As L + 2504)));
   C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
   C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition rleR (L : dlay) (flush : Z) (r : sregs)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush)
      x10 x11 x12 x13 x14 x15 x16 x17
      (wz 4294967295) (wz 18446744073709551615) (wz (dl_As L + 212)) (wz 259) (wz 3) (wz 1) (wz (dl_As L + 5888))
      (wz (18446744073709551615 - (dl_As L + 212))) (wz 18446744073709551613) (wz 250) x28 x29 x30 x31.

Definition RINVG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (me : mem)
    (X : deflate_state) (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -128) (rle_frame fj L r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_WG L WS HS LB rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

(** the loop's points, the fixed registers held *)
Definition RKG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
    (F : bvmap 5 word) (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

(** the scan: a0 = lookahead, a1 = strstart *)
Definition RKSG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
    (F : bvmap 5 word) (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_lookahead X)) (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17
                          y28 y29 y30 y31) F (wz Z_RLE_SCAN) fc None m' (seg_rom usegs)).

(** the match: a1 = match_length *)
Definition RKMG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
    (F : bvmap 5 word) (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 y10 (wz (ds_match_length X)) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz Z_RLE_MATCH) fc None m' (seg_rom usegs)).

(** the in-loop flush site: a0 holds the new strstart *)
Definition RKAG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
    (F : bvmap 5 word) (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz Z_RLE_FBA) fc None m' (seg_rom usegs)).

(** the epilogue, a0 = the block state's code *)
Definition RKretG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
    (F : bvmap 5 word) (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINVG L WS HS LB flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz code) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz Z_RLE_EPI) fc None m' (seg_rom usegs)).

Section KITG.
Variables (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

(** The UBSan epilogue at [Z_RLE_EPI]: ld ra, s0 .. s11 (13 loads); addi sp,sp,128; ret. *)
Lemma rle_epiG : forall (dF : deflate_state) (code : Z),
  RKretG L WS HS LB flush rest0 lo r fj F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) code dF.
Proof using All.
  intros dF code. unfold RKretG. intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI).
  unfold rle_frame in FR. unfold Z_RLE_EPI.
  pose proof (slow_dinG L WS HS LB inp rest0 lo r me CTX m' MU) as DIN. unfold slow_WG in MU.
  pose proof (scg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  unfold rleR.
  do 15 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
End KITG.
