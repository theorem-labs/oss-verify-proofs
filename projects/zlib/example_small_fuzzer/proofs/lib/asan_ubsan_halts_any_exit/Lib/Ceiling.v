                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith Lia.

Module Stage.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Definition pstage : Z := 0x2a379.
Definition ustage : Z := 0x2d2e9.

(* [comment removed for export] *)
Definition RSTAGE_LEN : Z := 65536.

Lemma pstage_range : 0x2a000 <= pstage /\ pstage + RSTAGE_LEN <= 0x5b000.
Proof. unfold pstage, RSTAGE_LEN. split; reflexivity || (vm_compute; discriminate) || easy. Qed.

Lemma ustage_range : 0x2c110 <= ustage /\ ustage + RSTAGE_LEN <= 0x3e000.
Proof. unfold ustage, RSTAGE_LEN. split; reflexivity || (vm_compute; discriminate) || easy. Qed.
End Stage.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Class Ceiling : Type := mkCeiling {
  alloc_ceiling : Z;
  (* [comment removed for export] *)
  alloc_ceiling_ge : 0x7fff7f800000 <= alloc_ceiling;
  (* [comment removed for export] *)
  alloc_ceiling_le : alloc_ceiling + 8388608 <= 0x800000000000;
  (* [comment removed for export] *)
  alloc_ceiling_al : alloc_ceiling mod 16 = 0
}.

Ltac ceil_bounds :=
  pose proof alloc_ceiling_ge; pose proof alloc_ceiling_le; pose proof alloc_ceiling_al.

Section Facts.
  Context {CE : Ceiling}.

  Lemma alloc_ceiling_lt_2p47 : alloc_ceiling < 2^47.
  Proof. ceil_bounds. lia. Qed.

  Lemma alloc_ceiling_lt_2p63 : alloc_ceiling < 2^63.
  Proof. ceil_bounds. lia. Qed.

  Lemma alloc_ceiling_pos : 0 < alloc_ceiling.
  Proof. ceil_bounds. lia. Qed.

  Lemma alloc_ceiling_range : 0x7fff7f800000 <= alloc_ceiling <= 0x7fffff800000.
  Proof. ceil_bounds. lia. Qed.
End Facts.

(* [comment removed for export] *)

Definition ceiling_raw (sp : Z) : Z :=
  Z.max 0x7fff7f800000 (Z.min 0x7fffff800000 ((sp - 8388608) / 16 * 16)).

Lemma ceiling_raw_ge : forall sp, 0x7fff7f800000 <= ceiling_raw sp.
Proof. intros sp. unfold ceiling_raw. lia. Qed.

Lemma ceiling_raw_le : forall sp, ceiling_raw sp + 8388608 <= 0x800000000000.
Proof. intros sp. unfold ceiling_raw. lia. Qed.

Lemma ceiling_raw_al : forall sp, ceiling_raw sp mod 16 = 0.
Proof.
  intros sp. unfold ceiling_raw.
  destruct (Z.max_spec 0x7fff7f800000 (Z.min 0x7fffff800000 ((sp - 8388608) / 16 * 16))) as [[_ ->]|[_ ->]];
    [|reflexivity].
  destruct (Z.min_spec 0x7fffff800000 ((sp - 8388608) / 16 * 16)) as [[_ ->]|[_ ->]]; [reflexivity|].
  apply Z_mod_mult.
Qed.

Definition ceiling_of_sp (sp : Z) : Ceiling :=
  mkCeiling (ceiling_raw sp) (ceiling_raw_ge sp) (ceiling_raw_le sp) (ceiling_raw_al sp).

Lemma ceiling_of_sp_eq : forall sp,
  0x7fff80000000 <= sp <= 0x800000000000 -> sp mod 16 = 0 ->
  @alloc_ceiling (ceiling_of_sp sp) = sp - 8388608.
Proof.
  intros sp Hsp Hal. cbn [alloc_ceiling ceiling_of_sp]. unfold ceiling_raw.
  assert (E : (sp - 8388608) / 16 * 16 = sp - 8388608).
  { pose proof (Z.div_mod (sp - 8388608) 16 ltac:(lia)) as D.
    replace ((sp - 8388608) mod 16) with 0 in D.
    - lia.
    - rewrite Zminus_mod, Hal. reflexivity. }
  rewrite E. lia.
Qed.
