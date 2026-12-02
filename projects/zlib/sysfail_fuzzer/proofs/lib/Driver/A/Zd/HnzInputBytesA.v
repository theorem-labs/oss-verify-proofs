(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem ZBridge.

Local Open Scope Z_scope.



Lemma hnz_input_bytes : forall segs m inp bs,
  Mem.bytes_at segs m inp bs -> (bs <> nil -> inp <> 0) ->
  let ni := inp mod 2^64 in
  Mem.bytes_at segs m ni bs /\ 0 <= ni < 2^64 /\
  (length bs <> 0%nat -> ni <> 0) /\ (bs <> nil -> ni = inp).
Proof.
  intros segs m inp bs AT NZ. cbv zeta.
  pose proof (ZBridge.zr_mod64 inp) as WORD. unfold ZBridge.inr64 in WORD.
  destruct bs as [|b tail].
  - split; [apply Mem.bytes_at_nil; lia|]. split; [exact WORD|].
    split; intros H; exfalso; exact (H eq_refl).
  - pose proof (Mem.bytes_at_bound segs m inp (b :: tail) AT) as [LO HI].
    change (inp + Z.of_nat (S (length tail)) <= 2^64) in HI.
    assert (SMALL : inp mod 2^64 = inp) by (apply Z.mod_small; lia).
    rewrite SMALL in WORD |- *. split; [exact AT|]. split; [exact WORD|].
    split; [intros _; apply NZ; discriminate | intros _; reflexivity].
Qed.
