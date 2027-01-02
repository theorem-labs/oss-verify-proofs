(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zr_m1 - the U twin (UBSan round-trip image RtImageU) of plain live               (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(* unit-d           , W5 §1: M1's deflate-side allocator programs (RtMSpec          l.89-109: wb9, SIZEOF_deflate_state,
   dsizes, dblk, dalloc_s, dfree_s), copied VERBATIM with primed names over Zs_rtz's primed effects, because RtMSpec
   does not build in this world. In the world of record each primed name is RtMSpec's by reflexivity. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation St := Prog.PState.
Local Notation MP := (@Monad.M St).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Local Open Scope mspec_scope.
Local Notation ret := Monad.mret.

Definition wb9' (wb : Z) : Z :=
  let w := if wb <? 0 then - wb else if 15 <? wb then wb - 16 else wb in if w =? 8 then 9 else w.

Definition SIZEOF_deflate_state' : Z := 5968.

Definition dsizes' (wb ml : Z) : Z * Z * Z * Z * Z :=
  (SIZEOF_deflate_state', 2 * 2 ^ wb9' wb, 2 * 2 ^ wb9' wb, 2 * 2 ^ (ml + 7), 4 * 2 ^ (ml + 6)).

Definition dblk' : Type := (zgptr * zgptr * zgptr * zgptr * zgptr)%type.

Definition dalloc_s' (wb ml : Z) : MP dblk' :=
  let '(n0, n1, n2, n3, n4) := dsizes' wb ml in
  b0 <- zalloc_s' n0 ;; b1 <- zalloc_s' n1 ;; b2 <- zalloc_s' n2 ;; b3 <- zalloc_s' n3 ;; b4 <- zalloc_s' n4 ;;
  ret (b0, b1, b2, b3, b4).

Definition dfree_s' (b : dblk') : MP unit :=
  let '(b0, b1, b2, b3, b4) := b in
  g_free_s' b4 ;;; g_free_s' b3 ;;; g_free_s' b2 ;;; g_free_s' b1 ;;; g_free_s' b0.

(** at the W5-covered setting, windowBits 15 and memLevel 8: the state and four 65536-byte blocks *)
Lemma dsizes'_15_8 : dsizes' 15 8 = (5968, 65536, 65536, 65536, 65536).
Proof. reflexivity. Qed.

End WithCeiling0.
