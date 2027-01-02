(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Hf_kit2G — deflate_huff's epilogue at every deflateInit2 geometry, on the UBSan round-trip image
      (                  , roots pilot follow-on; the U twin of plain              's [HKretG] / [huff_epiG]).

    Kept apart from W5V/U/Hf_kitG (frozen in         as the pilot unit's context) so the pilot's text does not move.
    [HKretG]: the epilogue point         with a0 = the block state's code and the loop's fixed registers ([hufR]).
    [huff_epiG]: the UBSan epilogue (ld ra, s0..s5 (7 loads); addi sp,sp,64; ret) over [slow_ctxG] /
    [slow_post_genG], as Zg_fast_kitG's [fast_epiG].  NEW. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Hf_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** fill_window's lookahead = 0 exit (                         ): flush = Z_NO_FLUSH returns need_more, else the
    end-of-input tail *)
Definition Z_HUFF_TAIL : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1f4)%Z).

(** the flush sites and their exits (flush_pending is a CALL here, so the s registers survive: the exits use [HKG]
    and [HKretG], not plain's [HKsG]):
    in-loop: FBA         ..        , then AOUT         (avail_out: head or return 0);
    FINISH:  FBB         ..        , then FINB         (return 2 / 3);
    end:     SYMC         (sym_next = 0: return 1), FBC         ..        , then FINC         (return 0 / 1) *)
Definition Z_HUFF_AOUT : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x1d8)%Z).
Definition Z_HUFF_FBB : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x204)%Z).
Definition Z_HUFF_SYMC : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x24c)%Z).
Definition Z_HUFF_FBC : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x254)%Z).
Definition Z_HUFF_FINB : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x2c8)%Z).
Definition Z_HUFF_FINC : Z := (symaddr (Symbols.Ubsan.s_deflate_huff + 0x334)%Z).

(** the epilogue, a0 = the block state's code *)
Definition HKretG (L : dlay) (WS HS LB flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
    (F : bvmap 5 word) (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    HINVG L WS HS LB flush rest0 lo r fj me X m' ->
    evt usegs Q (MS (hufR L flush r y1 y5 y6 y7 (wz code) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz Z_HUFF_EPI) fc None m' (seg_rom usegs)).

Section KIT2G.
Variables (L : dlay) (WS HS LB flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

(** The UBSan epilogue at [Z_HUFF_EPI]: ld ra, s0 .. s5 (7 loads); addi sp,sp,64; ret. *)
Lemma huff_epiG : forall (dF : deflate_state) (code : Z),
  HKretG L WS HS LB flush rest0 lo r fj F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) code dF.
Proof using All.
  intros dF code. unfold HKretG. intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI).
  unfold huff_frame in FR. unfold Z_HUFF_EPI.
  pose proof (slow_dinG L WS HS LB inp rest0 lo r me CTX m' MU) as DIN. unfold slow_WG in MU.
  pose proof (scg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  unfold hufR.
  do 9 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
End KIT2G.
