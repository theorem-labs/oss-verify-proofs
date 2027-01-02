(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lor_disjoint_add, land_even_mask, land_1 and land_W64 moved here, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SFModel.v (lines 86-87, 89-95, 97-100:
   lor_disjoint_add, land_even_mask, land_1, land_W64), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SoftFloat.v, SHA-256
   a2a071bc548dfe86acd94452f64cf2f78edf500768a6d1209f9dba58f67dc280; the items that hold data of
   asan_agrees_alloc_forced_only/Common/SoftFloat.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SoftFloat_masks.v, SHA-256
   e8cb783f92d4cbbcf5b6a156c25088128967a0497f0016ec2c6c365e871608a5; with the module paths of this target. *)
(* The items that state data of SoftFloat. *)
From Stdlib Require Import ZArith Bool List Lia.
Unset Lia Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common
  Require Export SoftFloat_bits.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition clz64_mirror (x : Z) : Z :=
  let x1 := Z.lor x  (shr64 x 1) in
  let x2 := Z.lor x1 (shr64 x1 2) in
  let x3 := Z.lor x2 (shr64 x2 4) in
  let x4 := Z.lor x3 (shr64 x3 8) in
  let x5 := Z.lor x4 (shr64 x4 16) in
  let x6 := Z.lor x5 (shr64 x5 32) in
  let y  := not64 x6 in
  let c1 := sub64 y (Z.land (shr64 y 1) 0x5555555555555555) in
  let c2 := add64 (Z.land c1 0x3333333333333333) (Z.land (shr64 c1 2) 0x3333333333333333) in
  let c3 := Z.land (add64 c2 (shr64 c2 4)) 0x0f0f0f0f0f0f0f0f in
  let c4 := shr64 (mul64 c3 0x0101010101010101) 56 in
  c4.

Definition f128_of_d (dbits : Z) : Z :=
  let aRep := lo64 dbits in
  let aExp := shr64 (shl64 aRep 1) 53 in
  let aSig := shr64 (shl64 aRep 12) 12 in
  let signHi := shl64 (shr64 aRep 63) 63 in
  if negb (aExp =? 0) then
    if negb (aExp =? 2047) then
      let dstExp := add64 aExp 0x3c00 in
      let hi := Z.lor (Z.lor (shl64 dstExp 48) (shr64 aSig 4)) signHi in
      let lo := shl64 aSig 60 in
      mk128 hi lo
    else
      let hi := Z.lor (Z.lor INF_HI (shr64 aSig 4)) signHi in
      let lo := shl64 aSig 60 in
      mk128 hi lo
  else if aSig =? 0 then mk128 (Z.lor (Z.lor (shl64 0 48) 0) signHi) aSig
  else
    let half := shr64 aSig 1 in
    let clz := clz64_mirror aSig in
    let shM64 := sub64 clz 15 in
    let sh := add64 clz 49 in
    let hi0 := if negb (is_neg64 shM64) then shl64 aSig (Z.land shM64 63)
               else shr64 half (Z.land (sext32 (sub64 14 clz)) 63) in
    let dstExp := sub64 0x3c0c clz in
    let lo := Z.land (smask64 shM64) (shl64 aSig (Z.land sh 63)) in
    let sigHi := Z.lxor hi0 IMPLICIT_HI in
    let hi := Z.lor (Z.lor (shl64 dstExp 48) sigHi) signHi in
    mk128 hi lo.

Lemma land_even_mask : forall y, Z.land y 18446744073709551614 = (Z.land y 18446744073709551615 - Z.land y 1)%Z.
Proof.
  intros y. change 18446744073709551615%Z with (Z.lor 18446744073709551614 1).
  rewrite Z.land_lor_distr_r, lor_disjoint_add; [lia|].
  rewrite (Z.land_comm (Z.land y _) (Z.land y 1)), Z.land_assoc, (Z.land_comm (Z.land y 1) y), Z.land_assoc, Z.land_diag.
  rewrite <- Z.land_assoc. change (Z.land 1 18446744073709551614) with 0%Z. apply Z.land_0_r.
Qed.
