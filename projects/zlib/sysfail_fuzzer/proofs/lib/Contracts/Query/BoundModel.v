(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Length.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Query Require Import Spec.
Open Scope Z_scope.

Lemma compressBound_small : forall n, 0 <= n < 2^20 ->
  Deflate.compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= Deflate.compressBound_m n < 2^21.
Proof. exact Length.small. Qed.

Theorem room M (H : bound M) (range : forall s n, ready M s n -> valid n) :
  implements M size.
Proof.
  intros s n F Ready Sep Frame.
  unfold size, Length.size. rewrite <- (proj1 (compressBound_small n (range _ _ Ready))).
  exact (H s n F Ready Sep Frame).
Qed.

(* The overflow mask in the compiled bound is zero on the driver's range. *)
Lemma encoded n : 0 <= n < 2^20 ->
  let r := (n + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + 13) mod 18446744073709551616 in
  Z.lor ((0 - Z.b2z (r <? n)) mod 18446744073709551616) r = Deflate.compressBound_m n.
Proof.
  intro V. rewrite (proj1 (compressBound_small n V)).
  exact (Length.encoded n (Length.extend n V)).
Qed.
