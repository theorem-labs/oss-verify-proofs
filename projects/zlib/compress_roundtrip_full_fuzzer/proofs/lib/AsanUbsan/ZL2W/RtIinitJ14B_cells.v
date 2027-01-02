(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtIinitJ14B_cells (            ,           ; B-series rows,                   ): the combined 1.4 post-state
      of inflateInit2_ as CELLS: the B twin of                       (ASan 1.4, mine), for the B init family
      (W5B/GzIA/IB_InitR / IB_Reset2R / IB_ResetR and their citers).  NEW at 1.4.

    Read off the combined 1.4 image (                                    ): inflateInit2_         (ZALLOC(1, 7176),
    ra        ; __asan_memset(A + 8, 0, 7168); jal inflateReset2        ), inflateReset2         (its own function in
    the combined image: A+16 := wrap, A+20 := wrap, A+68 := wbits, A+64 := wbits, then the tail call of inflateReset),
    inflateReset         (13 saves; wbits = reqbits, so the window is kept; A+16 := A+20; A+72 / 76 / 80 := 0; the
    inlined inflateResetKeep stores A+48, S+40, S+16, S+48 (8 bytes each: the combined image has no memset cut) and
    S+88 (4 bytes); w <> 0 -> S+96 := w land 1; then the 1.3.1 tail at the 1.4 offsets, A+160 = A+128 = A+120 :=
    A + 1384, A+7160 := 1, A+7164 := -1).  The field layout is the C struct's, so the cell lists are the ASan
    text's, unchanged. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** 1.4 IB_Init.ib_cellsA: the 33 head cells (1.3.1's 29 + reqwrap at 20, pad at 36, reqbits at 64, pad at 84) *)
Definition ib_cellsA14 (v0 v8 v12 v16 v20 v24 v28 v32 v36 v40 v48 v56 v64 v68 v72 v76 v80 v84 v88 v96 v104 v108
    v112 v116 v120 v128 v136 v140 v144 v148 v152 v156 v160 : word) : list cell :=
  [C8 v0; C4 v8; C4 v12; C4 v16; C4 v20; C4 v24; C4 v28; C4 v32; C4 v36; C8 v40; C8 v48; C8 v56; C4 v64; C4 v68;
   C4 v72; C4 v76; C4 v80; C4 v84; C8 v88; C8 v96; C4 v104; C4 v108; C4 v112; C4 v116; C8 v120; C8 v128; C4 v136;
   C4 v140; C4 v144; C4 v148; C4 v152; C4 v156; C8 v160].

(** the state's last 16 bytes at 1.4 (A + 7160): sane, back, was, padding *)
Definition ib_tailA14 (v7160 v7164 vwas : word) (padT : list byte) : list cell :=
  [C4 v7160; C4 v7164; C4 vwas; CB 4 padT].

(** windowBits -> (wrap, wbits): the 1.3.1 formulas (IB_InitR.ibr_wrap / ibr_wbits); the 1.4 code computes the same
    on its success path (inflateReset2,        ) *)
Definition ibr_wrap14 (wb : Z) : Z := if wb <? 0 then 0 else Z.shiftr wb 4 + 5.
Definition ibr_wbits14 (wb : Z) : Z := if wb <? 0 then - wb else Z.land wb 15.

(** inflateInit2_'s state block A after a successful return, head + arrays + tail: all concrete *)
Definition ibr_stateR14 (m : mem) (S A wb : Z) : Prop :=
  rw_cells asegs m A
    (ib_cellsA14 (wz S) (wz 16180) (wz 0) (wz (ibr_wrap14 wb)) (wz (ibr_wrap14 wb)) (wz 0) (wz (-1)) (wz 32768)
       (wz 0) (wz 0) (wz 0) (wz 0) (wz (ibr_wbits14 wb)) (wz (ibr_wbits14 wb)) (wz 0) (wz 0) (wz 0) (wz 0)
       (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz (A + 1384)) (wz (A + 1384))
       (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz (A + 1384)))
  /\ rw_cells asegs m (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]
  /\ rw_cells asegs m (A + 7160) (ib_tailA14 (wz 1) (wz (-1)) (wz 0) (repeat (Z_to_bv 8 0) 4)).

(** the stream's private cells from S + 48 at 1.4: msg 0, state A, zalloc / zfree as installed, opaque, data_type 0
    (NEW at 1.4: inflateReset stores S+88 := 0, 4 bytes), 4 junk bytes, adler (w land 1 when w <> 0), reserved *)
Definition ibr_adler14 (wr : Z) (jad : list byte) : cell := if wr =? 0 then CB 8 jad else C8 (wz (Z.land wr 1)).
Definition ibr_privR14 (A wr zal zfr op : Z) (jdt jad jrs : list byte) : list cell :=
  [C8 (wz 0); C8 (wz A); C8 (wz zal); C8 (wz zfr); C8 (wz op); C4 (wz 0); CB 4 jdt; ibr_adler14 wr jad; CB 8 jrs].

Definition ibr_repR14 (m : mem) (S A wb zal zfr op : Z) : Prop :=
  ibr_stateR14 m S A wb
  /\ exists jdt jad jrs, rw_cells asegs m (S + 48) (ibr_privR14 A (ibr_wrap14 wb) zal zfr op jdt jad jrs).
