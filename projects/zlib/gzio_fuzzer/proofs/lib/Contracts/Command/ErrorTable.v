(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Framework Require Protected.
Open Scope Z_scope.

Definition mapped (rom : heap) (base : Z) :=
  forallb (fun i =>
    match rom (Z_to_bv 64 (base + Z.of_nat i)) with Some _ => true | None => false end)
    (seq 0 80) = true.

(* zError reads a pointer and the harness discards it. The image guarantees
   that a load succeeds even if a write has changed the pointer's value. *)
Lemma entry (rom : heap) base (m : heap) idx :
  mapped rom base -> 0 <= base -> base + 80 <= 2^64 -> 0 <= idx < 10 ->
  exists bs, length bs = 8%nat /\
    holds (Protected.contents rom (base + 8 * idx) bs) m.
Proof.
  intros R Lo Hi I. unfold mapped in R. rewrite forallb_forall in R.
  set (a := base + 8 * idx).
  set (get := fun i : nat => let w := Z_to_bv 64 (a + Z.of_nat i) in
    match m w with Some b => b | None =>
      match rom w with Some b => b | None => Z_to_bv 8 0 end end).
  exists (map get (seq 0 8)). split; [rewrite length_map, length_seq; reflexivity|].
  split; [unfold a; lia|]. split; [rewrite length_map, length_seq; unfold a; lia|].
  intros i H. rewrite length_map, length_seq in H.
  specialize (R (Z.to_nat (8 * idx) + i)%nat ltac:(apply in_seq; lia)).
  replace (base + Z.of_nat (Z.to_nat (8 * idx) + i)) with (a + Z.of_nat i) in R by (unfold a; lia).
  rewrite nth_error_map, (nth_error_nth' _ 0%nat) by (rewrite length_seq; lia).
  rewrite seq_nth by lia. unfold get. cbn [option_map Nat.add].
  destruct (m (Z_to_bv 64 (a + Z.of_nat i))); [reflexivity|].
  destruct (rom (Z_to_bv 64 (a + Z.of_nat i))); [reflexivity|discriminate].
Qed.
