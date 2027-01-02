(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtIinitJ14_cells (            ,           ;           s2 / g-residue        s1): the ASan 1.4 post-state of
      inflateInit2_ as CELLS, for g-residue's init reps (RtIInitRepAX, RtIinitRepA 1.4 editions).  NEW at 1.4.
      ZL2W/RtIinitJ's 1.4 walk (iinit_tail14) proves iar_repR14 at any nonzero allocator pair: the round trip's
      rt_zalloc / rt_zfree (inflateInit2_JA) and inflateInit_'s zcalloc / zcfree (ZL2W/RtIinitJd).

    Read off the 1.4 image (                                  ): inflateInit2_        , inflateReset        ,
    inflateInit_ = `j inflateInit2_` with windowBits 15 (       ).  inflateInit2_: ZALLOC(1, 7176) (ra        );
    __asan_memset(A + 8, 0, 7168) (ra        ); S+56 := A; A+0 := S; A+8 := 16180; A+16 := w; A+20 := w; A+68 := b;
    A+64 := b (4-byte stores); jal inflateReset (ra        ).  inflateReset: (wbits != reqbits /\ window != 0 ->
    ZFREE window: not taken here); A+68 := A+64; A+16 := A+20; A+72 / 76 / 80 := 0; A+48 := 0 (8); S+16 := 0 (8);
    __asan_memset(S + 40, 0, 16); S+88 := 0 (4); w <> 0 -> S+96 := w land 1 (8); A+8 := 16180; A+12 := 0;
    A+24 := 0; A+28 := -1; A+32 := 32768; A+56 := 0 (8); A+96 := 0 (8); A+104 := 0 (4); A+160 = A+128 = A+120 :=
    A + 1384; A+7160 := 1; A+7164 := -1.  So every byte of [A+8, A+7176) is determined: NO kept junk at 1.4.

    Field layout: g-residue's 1.4 isA order (33 cells, 168 bytes; W5A/A/ZG_irep draft 47f29aba). *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** 1.4 IA_Init.ia_cellsA: the 33 head cells (1.3.1's 29 + reqwrap at 20, pad at 36, reqbits at 64, pad at 84) *)
Definition ia_cellsA14 (v0 v8 v12 v16 v20 v24 v28 v32 v36 v40 v48 v56 v64 v68 v72 v76 v80 v84 v88 v96 v104 v108
    v112 v116 v120 v128 v136 v140 v144 v148 v152 v156 v160 : word) : list cell :=
  [C8 v0; C4 v8; C4 v12; C4 v16; C4 v20; C4 v24; C4 v28; C4 v32; C4 v36; C8 v40; C8 v48; C8 v56; C4 v64; C4 v68;
   C4 v72; C4 v76; C4 v80; C4 v84; C8 v88; C8 v96; C4 v104; C4 v108; C4 v112; C4 v116; C8 v120; C8 v128; C4 v136;
   C4 v140; C4 v144; C4 v148; C4 v152; C4 v156; C8 v160].

(** the state's last 16 bytes at 1.4 (A + 7160): sane, back, was, padding *)
Definition ia_tailA14 (v7160 v7164 vwas : word) (padT : list byte) : list cell :=
  [C4 v7160; C4 v7164; C4 vwas; CB 4 padT].

(** windowBits -> (wrap, wbits): the 1.3.1 formulas (IA_InitR.iar_wrap / iar_wbits); the 1.4 code computes the same
    on its success path (        ..        ) *)
Definition iar_wrap14 (wb : Z) : Z := if wb <? 0 then 0 else Z.shiftr wb 4 + 5.
Definition iar_wbits14 (wb : Z) : Z := if wb <? 0 then - wb else Z.land wb 15.

(** inflateInit2_'s state block A after a successful return, head + arrays + tail: all concrete *)
Definition iar_stateR14 (m : mem) (S A wb : Z) : Prop :=
  rw_cells asegs m A
    (ia_cellsA14 (wz S) (wz 16180) (wz 0) (wz (iar_wrap14 wb)) (wz (iar_wrap14 wb)) (wz 0) (wz (-1)) (wz 32768)
       (wz 0) (wz 0) (wz 0) (wz 0) (wz (iar_wbits14 wb)) (wz (iar_wbits14 wb)) (wz 0) (wz 0) (wz 0) (wz 0)
       (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz (A + 1384)) (wz (A + 1384))
       (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz (A + 1384)))
  /\ rw_cells asegs m (A + 168) [CB (Z.to_nat 6992) (repeat (Z_to_bv 8 0) (Z.to_nat 6992))]
  /\ rw_cells asegs m (A + 7160) (ia_tailA14 (wz 1) (wz (-1)) (wz 0) (repeat (Z_to_bv 8 0) 4)).

(** the stream's private cells from S + 48 at 1.4: msg 0, state A, zalloc / zfree as installed, opaque, data_type 0
    (NEW at 1.4: inflateReset stores S+88 := 0, 4 bytes), 4 junk bytes, adler (w land 1 when w <> 0), reserved *)
Definition iar_adler14 (wr : Z) (jad : list byte) : cell := if wr =? 0 then CB 8 jad else C8 (wz (Z.land wr 1)).
Definition iar_privR14 (A wr zal zfr op : Z) (jdt jad jrs : list byte) : list cell :=
  [C8 (wz 0); C8 (wz A); C8 (wz zal); C8 (wz zfr); C8 (wz op); C4 (wz 0); CB 4 jdt; iar_adler14 wr jad; CB 8 jrs].

Definition iar_repR14 (m : mem) (S A wb zal zfr op : Z) : Prop :=
  iar_stateR14 m S A wb
  /\ exists jdt jad jrs, rw_cells asegs m (S + 48) (iar_privR14 A (iar_wrap14 wb) zal zfr op jdt jad jrs).
