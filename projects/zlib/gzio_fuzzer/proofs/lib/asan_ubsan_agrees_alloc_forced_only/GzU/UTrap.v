(* SPDX-License-Identifier: MIT *)
(** * GzU.UTrap — the facts that keep a U4 walk off UBSan's traps

    The UBSan build checks, before a typed access or an arithmetic step, that the C rules hold, and branches to an
    [unimp] (a trap) when one does not.  On the gz layer the checks are: alignment of a typed pointer
    ([andi rX, p, 7] or [3], then [bnez rX, trap]); pointer overflow ([p + n] wraps, or is null); signed overflow
    of an [int] / [long] step.  Each walk closes the trap branch from facts the plain contracts already carry:
    - alignment: [GzEnvLaws.law_owned_align] (every owned block is 16-aligned), here [handle_align] for the handle;
    - pointer and signed overflow: the handle's ranges ([gz_ok], [gz_room], the footprint's [0 < a] and
      [a < 2^63]).

    [ubr K] is the plain walks' [br K] for a branch with a trap on one side: the stepper's two cases, and the
    trap's case closed by [utrap_close] (alignment from a [_ mod 16 = 0] fact in the context, or lia). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzEnvLaws GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf.
Import ListNotations.
Local Open Scope Z_scope.

(** An alignment check's low bits, as a remainder lia reads. *)
Lemma land7_mod : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land3_mod : forall x, Z.land x 3 = x mod 4.
Proof. intros x. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land1_mod : forall x, Z.land x 1 = x mod 2.
Proof. intros x. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

(** RISC-V's [slt] as the stepper leaves it: a signed word [v] compared through [v mod 2^64] with its sign bit
    flipped. *)
Lemma slt_sign : forall v, - 9223372036854775808 <= v < 9223372036854775808 ->
  Z.lxor (v mod 18446744073709551616) 9223372036854775808 = v + 9223372036854775808.
Proof.
  intros v Hv. change 18446744073709551616 with (2 ^ 64). change 9223372036854775808 with (2 ^ 63).
  rewrite zb_lxor_sign by (apply Z.mod_pos_bound; lia). rewrite Zplus_mod_idemp_l. apply Z.mod_small. lia.
Qed.

(** The same, once the stepper has dropped the [mod] of a value it knows is in [0, 2^64). *)
Lemma slt_sign_nn : forall v, 0 <= v < 9223372036854775808 ->
  Z.lxor v 9223372036854775808 = v + 9223372036854775808.
Proof. intros v Hv. change 9223372036854775808 with (2 ^ 63). apply zb_lxor_pow2_small; lia. Qed.

(** A signed word's value, as [blt] / [bge] leave it ([bv_lts] unfolded). *)
Lemma bvs64_small : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> bv_signed (Z_to_bv 64 v) = v.
Proof.
  intros v Hv. rewrite Z_to_bv_signed. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 64) with (2 ^ 63). change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. lia.
Qed.

(** [K], a branch condition: [slt]'s sign flips (and [blt]'s signed views) undone where lia proves the value a
    signed word, then every comparison split. *)
Ltac slt_norm K :=
  repeat match type of K with
  | context [Z.lxor (?v mod 18446744073709551616) 9223372036854775808] => rewrite (slt_sign v) in K by lia
  | context [Z.lxor ?v 9223372036854775808] => rewrite (slt_sign_nn v) in K by lia
  | context [bv_signed (Z_to_bv 64 ?v)] => rewrite (bvs64_small v) in K by lia
  end;
  repeat match type of K with
  | context [?a <? ?b] => revert K; destruct (Z.ltb_spec a b); intros K
  end;
  cbn [Z.b2z] in K.

(** The xor of two flags (0 / 1), as [utrap_close] leaves it once the comparisons are split. *)
Lemma lxor_00 : Z.lxor 0 0 = 0. Proof. reflexivity. Qed.
Lemma lxor_01 : Z.lxor 0 1 = 1. Proof. reflexivity. Qed.
Lemma lxor_10 : Z.lxor 1 0 = 1. Proof. reflexivity. Qed.
Lemma lxor_11 : Z.lxor 1 1 = 0. Proof. reflexivity. Qed.

(** The trap's case of a branch on [K]: an alignment check's low bits as a remainder (lia, from a [_ mod 16 = 0]
    or [_ mod 4 = 0] fact), else overflow by lia after [slt_norm]. *)
Ltac utrap_close K :=
  exfalso;
  first
    [ match type of K with
      | context [Z.land ?x 7] => rewrite (land7_mod x) in K
      | context [Z.land ?x 3] => rewrite (land3_mod x) in K
      | context [Z.land ?x 1] => rewrite (land1_mod x) in K
      end; lia
    | slt_norm K; lia
    (* a pointer check's flags combined by xor (p != 0 against p + n == 0): the comparisons split, the xor of
       the two literal flags computed *)
    | slt_norm K; rewrite ?lxor_00, ?lxor_01, ?lxor_10, ?lxor_11 in K; lia ].

Ltac ubr K := brf K; try utrap_close K.

Section Align.
Context {St ptr DS IS Cl : Type}.
Variable addr : ptr -> Z.
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> (word -> option byte) -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.

(** A live handle's state block, the first thing it owns, is 16-aligned. *)
Lemma handle_align : forall c s m (g : gzst ptr DS IS) sp tp lo,
  env c s m (owned dblocks iblocks (Some g)) sp tp lo -> addr (g_self g) mod 16 = 0.
Proof.
  intros c s m g sp tp lo H. pose proof (Halign c s m _ sp tp lo H) as F.
  cbn [owned gz_allocs fp_of map] in F. inversion F as [|? ? Hh _]. exact Hh.
Qed.
End Align.
