(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Permutation.
From stdpp Require base.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
Import ListNotations.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

Definition gz_in_heap_slotSA_stmt : Prop :=
  forall (d : DS) (LBL : list ablk3) (i : N) (g : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_gz g) ->
    List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) ->
    Permutation (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL ->
    List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_in_heapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) g LBL.

 
Lemma nthN_in_neSA : forall (T : Type) (l : list T) (n : N) (d0 x : T),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN n l d0 = x -> x <> d0 -> In x l.
Proof.
  intros T l. induction l as [|y l IH]; intros n d0 x Hx Hne; cbn in Hx.
  - subst x. contradiction (Hne eq_refl).
  - destruct (n =? 0)%N.
    + left. exact Hx.
    + right. exact (IH _ _ _ Hx Hne).
Qed.

Lemma nodup_app_splitSA : forall (T : Type) (l1 l2 : list T), List.NoDup (l1 ++ l2) -> List.NoDup l1 /\ List.NoDup l2.
Proof.
  intros T l1. induction l1 as [|a l1 IH]; intros l2 H; cbn in H.
  - split; [constructor | exact H].
  - apply NoDup_cons_iff in H as [Hn H]. destruct (IH l2 H) as [H1 H2]. split; [| exact H2].
    apply NoDup_cons_iff. split; [| exact H1]. intro Ha. apply Hn. apply in_or_app. left. exact Ha.
Qed.

Lemma nodup_flat_map_inSA : forall (T U : Type) (f : T -> list U) (l : list T) (x : T),
    In x l -> List.NoDup (flat_map f l) -> List.NoDup (f x).
Proof.
  intros T U f l. induction l as [|y l IH]; intros x Hin ND; [destruct Hin|].
  cbn in ND. destruct (nodup_app_splitSA _ _ _ ND) as [ND1 ND2]. destruct Hin as [<-|Hin].
  - exact ND1.
  - exact (IH x Hin ND2).
Qed.

Lemma bmapA_some_of_inSA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL -> In b (map fst bl) ->
    exists k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some k.
Proof.
  intros bl. induction bl as [|[b' [p n]] bl IH]; intros LBL b HR Hin.
  - destruct Hin.
  - destruct LBL as [|k LBL]; cbn in HR; [contradiction|].
    cbn in Hin |- *. destruct (N.eqb b' b) eqn:E; [exists k; reflexivity|].
    destruct Hin as [Hb|Hin].
    + subst b'. rewrite N.eqb_refl in E. discriminate E.
    + destruct HR as (_ & _ & HR). exact (IH LBL b HR Hin).
Qed.

Lemma bmapA_InSA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b : N) (k : ablk3),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b = Some k -> In k LBL.
Proof.
  intros bl. induction bl as [|[b' x] bl IH]; intros LBL b k H; [cbn in H; discriminate H|].
  destruct LBL as [|k' LBL]; cbn in H; [discriminate H|].
  destruct (N.eqb b' b).
  - injection H as <-. left. reflexivity.
  - right. exact (IH _ _ _ H).
Qed.

Lemma bmapA_ptr_injSA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (b1 b2 : N) (k1 k2 : ablk3),
    List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b1 = Some k1 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA bl LBL b2 = Some k2 ->
    fst (fst k1) = fst (fst k2) -> b1 = b2.
Proof.
  intros bl. induction bl as [|[b' pn] bl IH]; intros LBL b1 b2 k1 k2 ND H1 H2 E; [cbn in H1; discriminate H1|].
  destruct LBL as [|k LBL]; [cbn in H1; discriminate H1|].
  cbn in ND. apply NoDup_cons_iff in ND as [Hnin ND'].
  cbn in H1, H2. revert H1 H2.
  destruct (N.eqb b' b1) eqn:E1, (N.eqb b' b2) eqn:E2; intros H1 H2.
  - apply N.eqb_eq in E1. apply N.eqb_eq in E2. subst. reflexivity.
  - injection H1 as Hk. subst k1. exfalso. apply Hnin. rewrite E.
    apply (in_map (fun k : ablk3 => fst (fst k))). exact (bmapA_InSA _ _ _ _ H2).
  - injection H2 as Hk. subst k2. exfalso. apply Hnin. rewrite <- E.
    apply (in_map (fun k : ablk3 => fst (fst k))). exact (bmapA_InSA _ _ _ _ H1).
  - exact (IH LBL b1 b2 k1 k2 ND' H1 H2 E).
Qed.

 
Lemma gz_in_heap_slotSA : gz_in_heap_slotSA_stmt.
Proof.
  unfold gz_in_heap_slotSA_stmt. intros d LBL i g Hslot NDid HP HR NDk.
  assert (He : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d)).
  { apply (nthN_in_neSA _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) i OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty _ eq_refl).
    intro Heq. rewrite Heq in Hslot. cbn in Hslot. discriminate Hslot. }
  assert (Hsub : forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_blks g) -> In b (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d))).
  { intros b Hb. eapply Permutation_in; [apply Permutation_sym; exact HP|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA. apply in_flat_map.
    exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty).
    split; [exact He|]. cbn beta. rewrite Hslot. exact Hb. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_in_heapA. split; [| split].
  - assert (NDs : List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d)))
      by (eapply Permutation_NoDup; [exact HP | exact NDid]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slots_blksA in NDs.
    pose proof (nodup_flat_map_inSA _ _ (fun e => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.obj_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p e)) _ _ He NDs) as Hn.
    cbn beta in Hn. rewrite Hslot in Hn. apply (proj2 (stdpp.base.NoDup_ListNoDup _)). exact Hn.
  - intros b Hb. destruct (bmapA_some_of_inSA _ _ _ HR (Hsub b Hb)) as [k Hk].
    exists k. split; [exact Hk|]. exact (bmapA_InSA _ _ _ _ Hk).
  - intros b1 b2 k1 k2 _ _ H1 H2 E. exact (bmapA_ptr_injSA _ _ _ _ _ _ NDk H1 H2 E).
Qed.
