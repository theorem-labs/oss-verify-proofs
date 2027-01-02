(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): ImgOS/AsanOSegs.v, from W5A md5                                  *)
(*                    (B foundation): the four segment records set to the 1.4 combined         's values (mat-b14po); the relocation had moved them as addresses *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): ImgOS/AsanOSegs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta c23431f34407363c2583a72a24271c67 *)
(** * ImgOS.AsanOSegs — the ORIGINAL gzio asan image's four LOAD segments by POSITION (            ,           ;
                s2, L1a;        's        FINDING)

    Why by position: [Tgt_compress_roundtrip_full_fuzzer_both] is a definitional ALIAS of [Tgt_compress_roundtrip_full_fuzzer_both.M] at mat-gz1, and a
    REAL          (its own [Tgt_compress_roundtrip_full_fuzzer_both_segment_00k] constants) at the patched materials (relay-p05
    mat-r30q2), where [Tgt_compress_roundtrip_full_fuzzer_both] is the PATCHED build. A proof that names either world's          constants
    builds in that world only. The cured files name [aoseg0] .. [aoseg3] and [aobytes0] .. [aobytes3] instead, and
    every fact below is proved by conversion over [Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments], so this file builds in
    both worlds (       's GzBO/BOSegs form).

    The values (both worlds' original         ): r--         +        , r-x         +        , rw-         + 0x2000,
    rw-         +         . NEW;              its only editor. *)

From Stdlib Require Import ZArith NArith List String.
From Corelib Require PrimString.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.
Import ListNotations.
Import PrimString.PStringNotations.

Definition aoseg_none : Segment :=
  {| seg_base := 0%N; seg_size := 0%N; seg_perms := EmptyString; seg_bytes := []; seg_kind := SegLoader |}.

Definition aoseg0 : Segment := nth 0 Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments aoseg_none.
Definition aoseg1 : Segment := nth 1 Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments aoseg_none.
Definition aoseg2 : Segment := nth 2 Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments aoseg_none.
Definition aoseg3 : Segment := nth 3 Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments aoseg_none.

(** The image's segment list, by position. *)
Lemma aosegs_eq : Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments = [aoseg0; aoseg1; aoseg2; aoseg3].
Proof. reflexivity. Qed.

(** Each segment's one hex chunk, by position. *)
Definition aobytes (s : Segment) : PrimString.string :=
  match seg_bytes s with c :: _ => c | [] => ""%pstring end.
Definition aobytes0 : PrimString.string := aobytes aoseg0.
Definition aobytes1 : PrimString.string := aobytes aoseg1.
Definition aobytes2 : PrimString.string := aobytes aoseg2.
Definition aobytes3 : PrimString.string := aobytes aoseg3.

Lemma aoseg0_bytes : seg_bytes aoseg0 = [aobytes0]. Proof. reflexivity. Qed.
Lemma aoseg1_bytes : seg_bytes aoseg1 = [aobytes1]. Proof. reflexivity. Qed.
Lemma aoseg2_bytes : seg_bytes aoseg2 = [aobytes2]. Proof. reflexivity. Qed.
Lemma aoseg3_bytes : seg_bytes aoseg3 = [aobytes3]. Proof. reflexivity. Qed.

(** The records, field by field: a proof that unfolded a          constant to its record rewrites with these. *)
Lemma aoseg0_rec : aoseg0 =
  {| seg_base := 0x10000%N; seg_size := 0x24000%N; seg_perms := "r--"%string; seg_bytes := [aobytes0]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.
Lemma aoseg1_rec : aoseg1 =
  {| seg_base := 0x34000%N; seg_size := 0x8c000%N; seg_perms := "r-x"%string; seg_bytes := [aobytes1]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.
Lemma aoseg2_rec : aoseg2 =
  {| seg_base := 0xc0000%N; seg_size := 0x2000%N; seg_perms := "rw-"%string; seg_bytes := [aobytes2]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.
Lemma aoseg3_rec : aoseg3 =
  {| seg_base := 0xc2000%N; seg_size := 0x53d000%N; seg_perms := "rw-"%string; seg_bytes := [aobytes3]; seg_kind := SegLoader |}.
Proof. reflexivity. Qed.

(** The whole list as records: [rewrite aosegs_rec] where a proof unfolded the         's list constant. *)
Lemma aosegs_rec : Tgt_compress_roundtrip_full_fuzzer_both.M.loaded_segments =
  [ {| seg_base := 0x10000%N; seg_size := 0x24000%N; seg_perms := "r--"%string; seg_bytes := [aobytes0]; seg_kind := SegLoader |};
    {| seg_base := 0x34000%N; seg_size := 0x8c000%N; seg_perms := "r-x"%string; seg_bytes := [aobytes1]; seg_kind := SegLoader |};
    {| seg_base := 0xc0000%N; seg_size := 0x2000%N; seg_perms := "rw-"%string; seg_bytes := [aobytes2]; seg_kind := SegLoader |};
    {| seg_base := 0xc2000%N; seg_size := 0x53d000%N; seg_perms := "rw-"%string; seg_bytes := [aobytes3]; seg_kind := SegLoader |} ].
Proof. reflexivity. Qed.
