(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Hf_kitG — deflate_huff's machine frame and continuation shapes at every deflateInit2 geometry, on the
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
      UBSan round-trip image (                  , the roots pilot,           s1; the U twin of plain              +
      ZL2D3/Hf_kitG, built after the U deflate_fast G kit W5V/U/Zg_fast_kitG).

    The U base never walked deflate_huff, so this kit is read off the UBSan binary (w5u/startup-dis/all.dis):
    deflate_huff at         (216 instructions, up to the UBSan trap at        ) saves ra and s0..s5 in a 64-byte frame
    (slot 0 is padding: [CB 8 fj], as deflate_fast's [fast_frame]) and keeps, through its loop ([hufR]):
      s0 = s, s1 = flush, s2 = 0xffffffff, s3 = s + 5888 (sym_buf's cell), s4 = s + 212 (dyn_ltree),
      s5 = 2^64 - 1 - (s + 212) (UBSan's bound for the dyn_ltree index);
    s6..s11 are not touched.  flush_pending is a CALL here (       ), not inlined as on the plain image.
    The loop's points: the head (lookahead test, fill_window call) at        , the literal at        , the in-loop
    flush site (sym_next = sym_end) at         with a0 = the new strstart, the epilogue at        .
    The invariant [HINVG] is [Zg_fast_kitG.FINVG]'s, with this frame.  Definitions only.  NEW. *)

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

Definition Z_DEFLATE_HUFF : Z := (symaddr Symbols.Ubsan.s_deflate_huff).
Definition Z_HUFF_HEAD : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x4c)%Z).
Definition Z_HUFF_LIT : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x64)%Z).
Definition Z_HUFF_FBA : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x15c)%Z).
Definition Z_HUFF_EPI : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x350)%Z).

Definition huff_frame (fj : list byte) (r : sregs) : list cell :=
  [CB 8 fj; C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition hufR (L : dlay) (flush : Z) (r : sregs)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush)
      x10 x11 x12 x13 x14 x15 x16 x17
      (wz 4294967295) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (18446744073709551615 - (dl_As L + 212)))
      (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) x28 x29 x30 x31.

Definition HINVG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (me : mem)
    (X : deflate_state) (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -64) (huff_frame fj r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -64)
  /\ munch (slow_WG L WS HS LB rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

(** the loop's points, the fixed registers held *)
Definition HKG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
    (F : bvmap 5 word) (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    HINVG L WS HS LB flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (hufR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom usegs)).

(** the in-loop flush site: a0 holds the new strstart *)
Definition HKAG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
    (F : bvmap 5 word) (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    HINVG L WS HS LB flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (hufR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz Z_HUFF_FBA) fc None m' (seg_rom usegs)).
