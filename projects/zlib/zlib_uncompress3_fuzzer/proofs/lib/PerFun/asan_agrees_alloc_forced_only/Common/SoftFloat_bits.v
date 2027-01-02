(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lor_disjoint_add, land_even_mask, land_1 and land_W64 moved here, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SFModel.v (lines 86-87, 89-95, 97-100:
   lor_disjoint_add, land_even_mask, land_1, land_W64), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SoftFloat.v, SHA-256
   a2a071bc548dfe86acd94452f64cf2f78edf500768a6d1209f9dba58f67dc280; items without data of
   asan_agrees_alloc_forced_only/Common/SoftFloat.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/SoftFloat_bits.v, SHA-256
   9151446d2519bdba721432e9a32e6e5d7b779b7e61b2e6ed8d658c0547cf19d4; with the module paths of this target. *)
(* Items without data of SoftFloat. *)
From Stdlib Require Import ZArith Bool List Lia.
Unset Lia Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition ONES64 : Z := 0xffffffffffffffff.
Definition M32    : Z := 0xffffffff.
Definition SIGN64 : Z := 0x8000000000000000.

Definition wrap64 (x : Z) : Z := Z.land x ONES64.
Lemma wrap64_mod : forall x, wrap64 x = x mod 2^64.
Proof. intro x. unfold wrap64. change ONES64 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma wrap64_range : forall x, 0 <= wrap64 x < 2^64.
Proof. intro x. rewrite wrap64_mod. apply Z.mod_pos_bound. lia. Qed.

Definition b2z (b : bool) : Z := if b then 1 else 0.
Definition lo64 (x : Z) : Z := wrap64 x.
Definition hi64 (x : Z) : Z := wrap64 (Z.shiftr x 64).
Definition mk128 (hi lo : Z) : Z := Z.lor (Z.shiftl hi 64) lo.
Definition add64 (x y : Z) : Z := wrap64 (x + y).
Definition sub64 (x y : Z) : Z := wrap64 (x - y).
Definition mul64 (x y : Z) : Z := wrap64 (x * y).
Definition mulhu (x y : Z) : Z := Z.shiftr (x * y) 64.
Definition shl64 (x n : Z) : Z := wrap64 (Z.shiftl x n).
Notation shr64 := Z.shiftr (only parsing).
Definition not64 (x : Z) : Z := Z.lxor x ONES64.
Definition ltu64 (x y : Z) : Z := b2z (x <? y).
Definition eqz64 (x : Z) : Z := b2z (x =? 0).
Definition nez64 (x : Z) : Z := b2z (negb (x =? 0)).
Definition is_neg64 (x : Z) : bool := negb (Z.shiftr x 63 =? 0).
Definition lt_s64 (a b : Z) : bool := (Z.lxor a SIGN64) <? (Z.lxor b SIGN64).
Definition sra63 (x : Z) : Z := if is_neg64 x then ONES64 else 0.
Notation smask64 := sra63 (only parsing).
Definition zext32 (x : Z) : Z := Z.land x M32.
Definition sext32 (x : Z) : Z := sub64 (Z.lxor (Z.land x M32) 0x80000000) 0x80000000.
Definition srliw (x k : Z) : Z := sext32 (Z.shiftr (Z.land x M32) k).

Definition MASK48      : Z := 0x0000ffffffffffff.
Definition MASKLO      : Z := 0xffffffffffffffff.
Definition ABS_HI      : Z := 0x7fffffffffffffff.
Definition INF_HI      : Z := 0x7fff000000000000.
Definition QUIET_HI    : Z := 0x0000800000000000.
Definition QNAN_HI     : Z := 0x7fff800000000000.
Definition IMPLICIT_HI : Z := 0x0001000000000000.

Lemma lor_disjoint_add : forall a b, Z.land a b = 0%Z -> Z.lor a b = (a + b)%Z.
Proof. intros a b H. rewrite <- Z.lxor_lor by exact H. symmetry. apply Z.add_nocarry_lxor. exact H. Qed.

Lemma land_1 : forall y, Z.land y 1 = (y mod 2)%Z.
Proof. intros. change 1%Z with (Z.ones 1) at 1. rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_W64 : forall y, Z.land y 18446744073709551615 = (y mod 2^64)%Z.
Proof. intros. change 18446744073709551615%Z with (Z.ones 64). apply Z.land_ones. lia. Qed.
