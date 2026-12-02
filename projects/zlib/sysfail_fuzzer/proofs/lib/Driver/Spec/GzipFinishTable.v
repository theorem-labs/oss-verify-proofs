(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
Import ListNotations.

Local Lemma listed bl bs x k : bmapA bl bs x = Some k -> In x (map fst bl).
Proof.
  revert bs. induction bl as [|[key v] bl IH]; intros [|blk bs] hit; cbn in hit; try discriminate.
  destruct (key =? x)%N eqn:test; [left; now apply N.eqb_eq|right; exact (IH _ hit)].
Qed.

Lemma unique bl old current : List.NoDup (map fst bl) -> lbl_relA bl old -> lbl_relA bl current ->
  (forall x k, bmapA bl old x=Some k -> bmapA bl current x=Some k) -> old=current.
Proof.
  revert old current. induction bl as [|[i [ptr n]] bl IH]; intros [|a old] [|b current] ids src dst keep;
    cbn in src,dst; try contradiction; try reflexivity.
  inversion ids as [|? ? fresh rest]; subst.
  assert (a=b).
  { specialize (keep i a). cbn in keep. rewrite N.eqb_refl in keep. now injection (keep eq_refl). }
  subst b. f_equal. eapply IH; [exact rest|tauto|tauto|].
  intros x k at_x. assert (i<>x) by (intros ->; exact (fresh (listed _ _ _ _ at_x))).
  specialize (keep x k). cbn in keep. rewrite (proj2 (N.eqb_neq _ _) H) in keep. exact (keep at_x).
Qed.
