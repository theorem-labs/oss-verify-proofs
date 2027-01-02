(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzipCloseTables to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AInstanceM.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzRdErrno LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Import ListNotations.
Open Scope Z_scope.
Local Notation ablk := (AsanCtrl.aptr * Z * Z)%type.
Local Definition pointer (k : ablk) := fst (fst k).
Local Notation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Lemma nodup_map_injK : forall {A B} (f : A -> B) (l : list A) x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; cbn in *; [contradiction|].
  inversion ND as [|z zs NI ND' HZ]; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.


Lemma in_set_nthNK : forall {A} (n : N) (l : list A) (v x : A), In x (set_nthN n l v) -> In x l \/ x = v.
Proof.
  intros A n l. revert n. induction l as [|y l IH]; intros n v x H; cbn in H; [destruct H|].
  destruct (n =? 0)%N; destruct H as [H|H].
  - right. symmetry. exact H.
  - left. right. exact H.
  - left. left. exact H.
  - destruct (IH _ _ _ H) as [H'|H']; [left; right; exact H'| right; exact H'].
Qed.


Lemma ztinv_clearK : forall (d d' : DS) i s e, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d -> d_h d' = set_nthN i (d_h d) h_empty ->
  d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e ->
  (GzRdErrno.erange (DslZlibS.zt_errno (d_t d)) -> GzRdErrno.erange e) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d'.
Proof.
  intros d d' i s e ZI EH ET HE.
  destruct ZI as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12).
  lazymatch type of I12 with _ /\ _ => destruct I12 as [I12 ER0] | _ => idtac end.
  assert (EHd : forall x, In x (d_h d') -> In x (d_h d) \/ x = h_empty)
    by (intros x Hx; rewrite EH in Hx; exact (in_set_nthNK _ _ _ _ Hx)).
  assert (TH : DslZlibS.zt_heads (d_t d') = DslZlibS.zt_heads (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TI : DslZlibS.zt_ibufs (d_t d') = DslZlibS.zt_ibufs (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TN : DslZlibS.zt_next_hid (d_t d') = DslZlibS.zt_next_hid (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TIH : DslZlibS.zt_ihdr (d_t d') = DslZlibS.zt_ihdr (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  assert (TW : DslZlibS.zt_win (d_t d') = DslZlibS.zt_win (d_t d)) by (rewrite ET; destruct (d_t d); reflexivity).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv. split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split;
    [| split]]]]]]]]]].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.HDR_IDS_FRESH in *. rewrite TH, TN. exact I1.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.IBUF_IDS in *. rewrite TI, TH. exact I2.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_GZHEAD_NUL in *. rewrite TH. intros x z ds Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I3 x z ds Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_HEAD_IDS in *. rewrite TH. intros x z st Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I4 x z st Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.IHDR_VIEW in *. rewrite TIH, TI. exact I5.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_HEAD_FIT in *. rewrite TH. intros x z st Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I6 x z st Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_GZHEAD_XLEN in *. rewrite TH. intros x z ds Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I7 x z ds Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.HEAD_ROLES in *. rewrite TI. destruct I8 as [I8a I8b]. split.
    + intros x z ds Hx Hp. destruct (EHd x Hx) as [Hy| ->]; [exact (I8a x z ds Hy Hp)| discriminate Hp].
    + intros x z st Hx Hp. destruct (EHd x Hx) as [Hy| ->]; [exact (I8b x z st Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.INF_CAR in *. intros x z st Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I9 x z st Hy Hp)| discriminate Hp].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.WIN_BYTES in *. rewrite TW. exact I10.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.DEF_HDRP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.def_hdr_ok in *. rewrite TH. intros x z ds Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I11 x z ds Hy Hp)| discriminate Hp].
  - lazymatch goal with |- _ /\ _ => split; [| red; rewrite ET; exact (HE ER0)] | |- _ => idtac end.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.GZ_SLOT_MODE in *. intros x g Hx Hp.
    destruct (EHd x Hx) as [Hy| ->]; [exact (I12 x g Hy Hp)| discriminate Hp].
Qed.


Lemma lbl_rel_idsK : forall bl (A B : list ablk), LibBlkMapA.lbl_relA bl A -> LibBlkMapA.lbl_relA bl B ->
  map pointer A = map pointer B.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|x A] [|y B] HA HB; cbn [LibBlkMapA.lbl_relA map] in HA, HB |- *;
    try contradiction; try reflexivity.
  destruct HA as (E1 & _ & HA'). destruct HB as (E2 & _ & HB'). f_equal; [unfold pointer; congruence| exact (IH A B HA' HB')].
Qed.

Lemma in_lremK : forall b bl (LBL : list ablk) k, In k (LibBlkMapA.lremA b bl LBL) -> In k LBL.
Proof.
  intros b. induction bl as [|[b' pn] bl IH]; intros [|blk LBL] k H; cbn [LibBlkMapA.lremA] in H; try exact H.
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH _ _ H)].
Qed.

Lemma in_lremsK : forall F bl (LBL : list ablk) k, In k (LibBlkMapA.lremsA F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k H; cbn in H; [exact H|].
  exact (in_lremK b bl LBL k (IH _ _ _ H)).
Qed.

Lemma nodup_lremK : forall b bl (LBL : list ablk), LibBlkMapA.lbl_relA bl LBL -> List.NoDup (map pointer LBL) ->
  List.NoDup (map pointer (LibBlkMapA.lremA b bl LBL)).
Proof.
  intros b bl LBL R ND. destruct (LibBlkMapA.bmapA bl LBL b) as [blk|] eqn:E.
  - pose proof (LibBlkMapA.lremA_perm b bl LBL blk R E) as P.
    pose proof (Permutation_NoDup (Permutation_sym (Permutation_map pointer P)) ND) as N1.
    cbn [map] in N1. apply List.NoDup_cons_iff in N1. exact (proj2 N1).
  - rewrite (LibBlkMapA.lremA_none b bl LBL R E). exact ND.
Qed.

Lemma lrems_notK : forall F bl (LBL : list ablk) k b, LibBlkMapA.lbl_relA bl LBL -> List.NoDup (map fst bl) ->
  List.NoDup (map pointer LBL) -> In k (LibBlkMapA.lremsA F bl LBL) -> In b F -> LibBlkMapA.bmapA bl LBL b <> Some k.
Proof.
  induction F as [|b0 F IH]; intros bl LBL k b R NF NL Hk Hb BM; [destruct Hb|].
  cbn [LibBlkMapA.lremsA] in Hk. destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (LibBlkMapA.lremA_perm b0 bl LBL k R BM) as P.
    pose proof (Permutation_NoDup (Permutation_sym (Permutation_map pointer P)) NL) as N1.
    cbn [map] in N1. apply List.NoDup_cons_iff in N1. destruct N1 as [NI _].
    apply NI. apply in_map. exact (in_lremsK F (LibBlkMapA.bremA b0 bl) (LibBlkMapA.lremA b0 bl LBL) k Hk).
  - destruct Hb as [E|Hb]; [exfalso; apply NE; symmetry; exact E|].
    apply (IH (LibBlkMapA.bremA b0 bl) (LibBlkMapA.lremA b0 bl LBL) k b (LibBlkMapA.lremA_bremA_rel b0 bl LBL R)
             (LibBlkMapA.NoDup_bremA b0 bl NF) (nodup_lremK b0 bl LBL R NL) Hk Hb).
    rewrite LibBlkMapA.bremA_remove. rewrite (LibBlkMapA.bmapA_rem b0 bl LBL b NF NE R). exact BM.
Qed.

Lemma incl_ids_eqK : forall (A B : list ablk), map pointer A = map pointer B -> List.NoDup (map pointer B) ->
  (forall k, In k A -> In k B) -> A = B.
Proof.
  intros A B E ND I.
  assert (L : length A = length B) by (rewrite <- (length_map pointer A), <- (length_map pointer B), E; reflexivity).
  destruct A as [|a0 A0]; [destruct B; [reflexivity| cbn in L; discriminate L]|].
  apply (nth_ext (a0 :: A0) B a0 a0 L). intros n Hn.
  assert (IA : In (nth n (a0 :: A0) a0) B) by (apply I; apply nth_In; exact Hn).
  assert (IB : In (nth n B a0) B) by (apply nth_In; rewrite <- L; exact Hn).
  apply (nodup_map_injK pointer B _ _ ND IA IB).
  rewrite <- (map_nth pointer (a0 :: A0) a0 n), <- (map_nth pointer B a0 n), E. reflexivity.
Qed.

Lemma lbl_after_closeK : forall (F : list N) bl (LBL LBL' : list ablk),
  LibBlkMapA.lbl_relA bl LBL -> List.NoDup (map fst bl) -> List.NoDup (map pointer LBL) ->
  LibBlkMapA.lbl_relA (LibBlkMapA.bremsA F bl) LBL' -> List.NoDup (map pointer LBL') ->
  (forall k, In k LBL -> In k LBL' \/ exists b, In b F /\ LibBlkMapA.bmapA bl LBL b = Some k) ->
  LBL' = LibBlkMapA.lremsA F bl LBL.
Proof.
  intros F bl LBL LBL' R NF NL R' NL' KEEP. symmetry.
  apply incl_ids_eqK; [| exact NL'|].
  - exact (lbl_rel_idsK _ _ _ (LibBlkMapA.lbl_relA_rems F bl LBL R) R').
  - intros k Hk. destruct (KEEP k (in_lremsK F bl LBL k Hk)) as [H|(b & Hb & Hm)]; [exact H|].
    exfalso. exact (lrems_notK F bl LBL k b R NF NL Hk Hb Hm).
Qed.
