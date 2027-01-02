(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Framework Require Import Spatial.
Local Open Scope Z_scope.

Definition fields := Z -> Z -> Z -> Z -> Z -> Z -> Prop.

(* Dictionary installation leaves both caller buffers in place.
   Deflate can change the totals. Inflate preserves both counters. *)
Definition install (header : fields) (state : assertion) (m : heap)
    (ni ai ti no ao total : Z) :=
  header ni ai ti no ao total /\ holds state m.

Definition initialize (header : fields) (state : assertion) (m : heap)
    (ni ai no ao ti total : Z) :=
  header ni ai 0 no ao 0 /\ ti = 0 /\ total = 0 /\ holds state m.

Theorem preserve header (state : assertion) m n ni ai ti no ao total :
  install header state m ni ai ti no ao total ->
  (forall a, support state a -> n a = m a) -> holds state n.
Proof. intros [_ H] E. exact (local state m n E H). Qed.
