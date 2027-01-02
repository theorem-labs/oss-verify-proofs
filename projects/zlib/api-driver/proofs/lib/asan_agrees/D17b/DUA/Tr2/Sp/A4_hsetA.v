(*                      (                      A4_hsetA becomes a LIBRARY text under           's cross-row rule; rows A_A04,
   A_A08): D17b/DUA/Tr2/Sp/A4_hsetA.v, the CODE-FREE CUT of relabel e9's D17b/DUA/Tr2/Sp/A4_hsetA.v (       
   D17b/DUA/Sp/A4_hsetA.v r0,       ; replay count 0). KEPT VERBATIM: [hset_find4A_none] and [ZN_nat4h] (the two lemmas
   before the text's Section; no code point, no register, no image term). CUT: Section Hset4A (hset4_closeA, the walk of
   arm 4's inlined dsl_hset at code points of target_run: row A_A04's walk text). The imports are only what the two lemmas
   read (ASegKitA.hset_findA). No statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA.
Import ListNotations.
Open Scope Z_scope.

(** A4_segA's scan finds no slot only if no slot from [t] holds (K_DEF, pv) (A9_dprimeA's hset_findA_none9) *)
Lemma hset_find4A_none : forall hs c t pv i n, ASegKitA.hset_findA hs t c pv = None -> 0 <= t -> t <= i < t + Z.of_nat c ->
  nth_error hs (Z.to_nat i) = Some (3, pv, n) -> False.
Proof.
  intros hs c. induction c as [|c IH]; intros t pv i n H T0 R E; [lia|].
  cbn [ASegKitA.hset_findA] in H.
  destruct (Z.eq_dec i t) as [->|NE].
  - rewrite E in H. rewrite !Z.eqb_refl in H. cbn in H. discriminate H.
  - destruct (nth_error hs (Z.to_nat t)) as [[[k p] n']|] eqn:Et.
    + destruct ((k =? 3) && (p =? pv))%bool; [discriminate H|].
      exact (IH (t + 1) pv i n H ltac:(lia) ltac:(lia) E).
    + apply nth_error_None in Et. assert (Hi : nth_error hs (Z.to_nat i) <> None) by congruence.
      apply nth_error_Some in Hi. lia.
Qed.

Lemma ZN_nat4h : forall n, Z.to_nat (Z.of_N n) = N.to_nat n.
Proof. intros n. rewrite <- Z_N_nat, N2Z.id. reflexivity. Qed.
