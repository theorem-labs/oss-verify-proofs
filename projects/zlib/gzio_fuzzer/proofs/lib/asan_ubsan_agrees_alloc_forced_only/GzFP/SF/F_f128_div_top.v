(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_f128_div_top.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 66 lines of code are new or changed and 51 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFP/SF/F_f128_div_top.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import F_sf_helpers F_sf_helpers2 F_f128_mul_core1 F_f128_mul F_f128_mul_top
     F_sf_helpers3 F_f128_div_wide F_f128_div_core1 F_f128_div_core2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac flia ::= flia_fast.
Local Ltac unfold_sf_in H ::= unfold_sf_in_recast H.
Local Ltac blia ::= blia_fast.

Local Ltac step ::= step_fast.
Local Ltac zsimp ::= zsimp_fast.

Definition f128_div_entry := 0x11360%Z.


Section Model.
  Variables a_lo a_hi b_lo b_hi : Z.
  Let aExp := shr64 (shl64 a_hi 1) 49.
  Let bExp := shr64 (shl64 b_hi 1) 49.
  Let signHi := shl64 (shr64 (Z.lxor b_hi a_hi) 63) 63.
  Let aSigHi := Z.land a_hi MASK48.
  Let bSigHi := Z.land b_hi MASK48.
  Let aAbsHi := Z.land a_hi ABS_HI.
  Let bAbsHi := Z.land b_hi ABS_HI.


  Definition FD_p2b (aSigHi1 aLo1 scale1 : Z) : Z :=
    let '(bSigHi1, bLo1, scale2) :=
      if shr64 bAbsHi 48 =? 0 then
        let '(nhi, nlo, nclz) := norm_denormal bSigHi b_lo in (nhi, nlo, (scale1 + nclz) - 16)
      else (bSigHi, b_lo, scale1) in
    div_core signHi aExp bExp aSigHi1 aLo1 bSigHi1 bLo1 scale2.

  Definition FD_p2 : Z :=
    let '(aSigHi1, aLo1, scale1) :=
      if shr64 aAbsHi 48 =? 0 then
        let '(nhi, nlo, nclz) := norm_denormal aSigHi a_lo in (nhi, nlo, 16 - nclz)
      else (aSigHi, a_lo, 0) in
    FD_p2b aSigHi1 aLo1 scale1.

  Definition FD_inf : Z :=
    if Z.lor (Z.lxor aAbsHi INF_HI) a_lo =? 0 then
      (if negb (Z.lor b_lo (Z.lxor bAbsHi INF_HI) =? 0) then mk128 (Z.lor signHi INF_HI) 0 else mk128 QNAN_HI 0)
    else if Z.lor b_lo (Z.lxor bAbsHi INF_HI) =? 0 then mk128 signHi 0
    else if Z.lor a_lo aAbsHi =? 0 then
      (if negb (Z.lor b_lo bAbsHi =? 0) then mk128 signHi 0 else mk128 QNAN_HI 0)
    else if Z.lor b_lo bAbsHi =? 0 then mk128 (Z.lor signHi INF_HI) 0
    else FD_p2.

  Definition FD_b : Z :=
    let bIsNaN := if bAbsHi =? INF_HI then negb (b_lo =? 0) else negb (bAbsHi <? INF_HI) in
    if bIsNaN then mk128 (Z.lor b_hi QUIET_HI) b_lo else FD_inf.

  Definition FD_a : Z :=
    let aIsNaN := if aAbsHi =? INF_HI then negb (a_lo =? 0) else negb (aAbsHi <? INF_HI) in
    if aIsNaN then mk128 (Z.lor a_hi QUIET_HI) a_lo else FD_b.

  Definition FD_0b : Z :=
    let bExpM := add64 bExp 0xffffffffffff8001 in
    if bExpM <=? 0xffffffffffff8001 then FD_a
    else div_core signHi aExp bExp aSigHi a_lo bSigHi b_lo 0.
  Definition f128_div_w : Z :=
    let aExpM := add64 aExp 0xffffffffffff8001 in
    if aExpM <? 0xffffffffffff8002 then FD_a else FD_0b.
End Model.

Lemma f128_div_words : forall a_lo a_hi b_lo b_hi,
  0 <= a_lo < 2^64 -> 0 <= a_hi < 2^64 -> 0 <= b_lo < 2^64 -> 0 <= b_hi < 2^64 ->
  f128_div (mk128 a_hi a_lo) (mk128 b_hi b_lo) = f128_div_w a_lo a_hi b_lo b_hi.
Proof.
  intros. unfold f128_div, f128_div_w, FD_0b. rewrite !lo64_mk128, !hi64_mk128 by lia. cbv zeta.
  destruct (_ <? _); destruct (_ <=? _); reflexivity.
Qed.








