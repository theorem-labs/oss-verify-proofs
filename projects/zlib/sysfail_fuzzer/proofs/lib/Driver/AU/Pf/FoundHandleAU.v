(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_hset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts VmCells.
Import ListNotations. Local Open Scope Z_scope.

Lemma first_update count before rest ptr n j :
  ASegKitA.hset_findA (before++rest) (Z.of_nat (length before)) count ptr=Some j ->
  H_hset.hset_upd rest 3 ptr ptr n =
    Some (KitFacts.set_nth (Z.to_nat (j-Z.of_nat (length before))) rest (3,ptr,n)).
Proof.
  revert before rest j. induction count as [|k ih];intros pre rest j found;[discriminate|].
  cbn [ASegKitA.hset_findA] in found. rewrite Nat2Z.id,nth_error_app2,Nat.sub_diag in found by lia.
  destruct rest as [|[[kind p] num] rest];[discriminate|].
  cbn [nth_error] in found. cbn [H_hset.hset_upd].
  destruct ((kind=?3) && (p=?ptr))%bool eqn:hit.
  - apply andb_true_iff in hit as [ks _];apply Z.eqb_eq in ks;subst kind. injection found as <-. rewrite Z.sub_diag. reflexivity.
  - replace (pre++(kind,p,num)::rest) with ((pre++[(kind,p,num)])++rest) in found by now rewrite <-app_assoc.
    assert (next:Z.of_nat (length (pre++[(kind,p,num)]))=Z.of_nat (length pre)+1)
      by (rewrite length_app;cbn [length];lia).
    rewrite <-next in found. specialize (ih _ _ _ found).
    pose proof (ASegKitA.hset_findA_some _ _ _ _ _ found) as (low & _).
    replace (Z.to_nat (j-Z.of_nat (length pre))) with (S (Z.to_nat (j-Z.of_nat (length (pre++[(kind,p,num)]))))) by lia.
    rewrite ih;reflexivity.
Qed.

Lemma selected c i ptr n :
  ASegKitA.hset_findA (VmCells.mv_h c) 0 16 ptr=Some (Z.of_N i) ->
  H_hset.hset_vmc c 3 ptr ptr n =
  VmCells.set_h c (KitFacts.set_nth (Z.to_nat (Z.of_N i)) (VmCells.mv_h c) (3,ptr,n)).
Proof.
  intros found. pose proof (first_update 16 [] (VmCells.mv_h c) ptr n (Z.of_N i) found) as upd.
  cbn [length] in upd;rewrite Z.sub_0_r in upd. unfold H_hset.hset_vmc. now rewrite upd.
Qed.
