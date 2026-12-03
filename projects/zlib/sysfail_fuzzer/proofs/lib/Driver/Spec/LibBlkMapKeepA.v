(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
Import ListNotations.

Lemma bmapA_lookup : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (x : N) (k : ablk3),
    lbl_relA bl LBL -> bmapA bl LBL x = Some k -> blk_lookup x bl = Some (fst (fst k), ab3_size k).
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|k0 LBL] x k Hr Hm; cbn in Hr, Hm |- *; try contradiction; try discriminate Hm.
  destruct (b =? x)%N.
  - injection Hm as <-. destruct Hr as (E1 & E2 & _). rewrite E1, E2. reflexivity.
  - eapply IH; [exact (proj2 (proj2 Hr))| exact Hm].
Qed.

Lemma lookup_bmapA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (x : N) (e : aptrA * Z),
    lbl_relA bl LBL -> blk_lookup x bl = Some e ->
    exists k, bmapA bl LBL x = Some k /\ fst (fst k) = fst e /\ ab3_size k = snd e.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|k0 LBL] x e Hr Hl; cbn in Hr, Hl |- *; try contradiction; try discriminate Hl.
  destruct (b =? x)%N.
  - injection Hl as <-. exists k0. destruct Hr as (E1 & E2 & _). cbn. split; [reflexivity| split; assumption].
  - eapply IH; [exact (proj2 (proj2 Hr))| exact Hl].
Qed.

Lemma NoDup_map_eq_inA : forall (A : Type) (f : ablk3 -> A) (l : list ablk3) (a b : ablk3),
    List.NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  intros A f. induction l as [|c l IH]; intros a b ND Ha Hb E; [destruct Ha|].
  cbn in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND'].
  destruct Ha as [Ha|Ha], Hb as [Hb|Hb]; subst.
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hb.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Ha.
  - apply IH; assumption.
Qed.

Lemma bmapA_keep : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (bl' : list (N * (aptrA * Z))) (LBL' : list ablk3)
                         (x : N) (k : ablk3),
    lbl_relA bl LBL -> lbl_relA bl' LBL' -> List.NoDup (map (fun b : ablk3 => fst (fst b)) LBL') -> bmapA bl LBL x = Some k ->
    blk_lookup x bl' = blk_lookup x bl -> In k LBL' -> bmapA bl' LBL' x = Some k.
Proof.
  intros bl LBL bl' LBL' x k R R' ND M L I.
  pose proof (bmapA_lookup bl LBL x k R M) as L0.
  rewrite L0 in L.
  destruct (lookup_bmapA bl' LBL' x _ R' L) as (k' & M' & E1 & _).
  cbn in E1. rewrite M'. f_equal.
  exact (NoDup_map_eq_inA _ (fun b : ablk3 => fst (fst b)) LBL' k' k ND (bmapA_In _ _ _ _ M') I E1).
Qed.
