(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZMatchLz — MATCH's byte copy writes the LZ77 copy (pc-inflate,           ; Z1's S2, layer 2)

    [mc_lz]: if every byte [mc_nat] reads is the next byte of a reference sequence [z] (given the bytes already
    written), then after [n] more bytes the output holds [z] on the copied range and is unchanged elsewhere. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsC.
Import ListNotations.
Local Open Scope Z_scope.

(** [ob] holds [z 0 .. z (k-1)] at [P ..] and [ob0] elsewhere. *)
Definition WrInv (ob0 ob : arr) (P k : Z) (z : Z -> Z) : Prop :=
  (forall i, 0 <= i < k -> arr_get ob (P + i) = z i)
  /\ (forall j, ~ (P <= j < P + k) -> arr_get ob j = arr_get ob0 j)
  /\ arr_len ob = arr_len ob0.

Lemma mc_lz : forall n (win ob0 : arr) (P : Z) (z : Z -> Z) (f0 : fromptr) k ob,
  0 <= P -> 0 <= k -> P + k + Z.of_nat n <= arr_len ob0 ->
  WrInv ob0 ob P k z ->
  (forall k' ob', k <= k' < k + Z.of_nat n -> WrInv ob0 ob' P k' z -> mc_read win ob' (from_add f0 (Z.to_nat k')) = z k') ->
  WrInv ob0 (fst (fst (mc_nat n win ob (P + k) (from_add f0 (Z.to_nat k))))) P (k + Z.of_nat n) z.
Proof.
  induction n as [|n IH]; intros win ob0 P z f0 k ob HP Hk Hlen Hinv Hsrc.
  - cbn [mc_nat fst]. replace (k + Z.of_nat 0) with k by lia. exact Hinv.
  - cbn [mc_nat]. destruct Hinv as (I1 & I2 & I3).
    set (v := mc_read win ob (from_add f0 (Z.to_nat k))).
    assert (Hv : v = z k) by (apply Hsrc; [lia | split; [exact I1 | split; [exact I2 | exact I3]]]).
    replace (from_succ (from_add f0 (Z.to_nat k))) with (from_add f0 (Z.to_nat (k + 1))).
    2: { replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia. clear. revert f0.
         induction (Z.to_nat k) as [|m IHm]; intros f0; cbn [from_add]; [reflexivity | apply IHm]. }
    replace (P + k + 1) with (P + (k + 1)) by lia.
    replace (k + Z.of_nat (S n)) with ((k + 1) + Z.of_nat n) by lia.
    apply IH; [lia | lia | lia | |].
    + split; [|split].
      * intros i Hi. rewrite arr_get_set_in by lia.
        destruct (Z.eqb_spec (P + k) (P + i)) as [E|E]; [replace i with k by lia; exact Hv | apply I1; lia].
      * intros j Hj. rewrite arr_get_set_in by lia.
        destruct (Z.eqb_spec (P + k) j) as [E|E]; [lia | apply I2; lia].
      * rewrite arr_len_set. exact I3.
    + intros k' ob' Hk' Hw. apply Hsrc; [lia | exact Hw].
Qed.
