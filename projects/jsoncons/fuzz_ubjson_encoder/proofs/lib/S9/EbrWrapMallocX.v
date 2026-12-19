(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatSim S8.StoreOk S8.AsanAcct S8.HeapIface S8.HeapIfaceA S8.HeapIfaceAEx.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import As0Tables.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.ArtMem S9.EbtInitCache S9.EbtPopulate1 S8.ArtRuns S8.ArtRunsMem S9.EbtCls S9.EbtFp S9.EbtClsRep S9.EbtClsGfa2 S9.EbtClsRefill S9.EbtCellEx S9.EbtCARSpec S9.EbtAlloc3Pure S9.EbtDepot S8.ArtBridge S9.EbtAllocate3 S9.EbrInv S9.EbtInvMallocPure S9.EbtInvMallocFp S9.EbrInvMalloc S9.EbtLift S9.EbtWrapPure S9.EbrWrapKit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLia. Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLiaT. Local Ltac lia := L5FastLiaT.plia2.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation ASEGS := AsanUbsan.M.loaded_segments.
#[local] Abbreviation cellA := (cell AsanUbsan.M.loaded_segments).
#[local] Abbreviation wrA := (wr AsanUbsan.M.loaded_segments).
#[local] Notation "'U' r" := (bv_unsigned r) (at level 10, r at level 9).

Lemma art_cost_sum_app : forall l1 l2, art_cost_sum (l1 ++ l2) = art_cost_sum l1 + art_cost_sum l2.
Proof. induction l1 as [|e l IH]; intros l2; [reflexivity|]. cbn [app]. unfold art_cost_sum in *. cbn [fold_right]. rewrite IH. lia. Qed.

Lemma art_ca_pre_free_len : forall c cl, 1 <= c <= 30 -> art_cls_ok c cl ->
  Z.of_nat (length (cl_free (art_ca_pre c cl))) <= Z.of_nat (length (cl_free cl)) + 8192.
Proof.
  intros c cl Hc OK. pose proof (art_new_le c cl Hc OK) as Hnew. unfold art_ca_pre. destruct (cl_cache cl); [|lia].
  rewrite art_cls_refill_eq. cbn [art_cls_take cl_free]. rewrite length_firstn. unfold art_cls_pre_take.
  destruct (art_cls_needs_populate c cl); [|lia]. cbn [art_cls_populate cl_free]. rewrite length_app, art_carved_length. lia.
Qed.

Lemma art_removelast_le : forall (l : list Z), (length (removelast l) <= length l)%nat.
Proof. induction l as [|a l IH]; [cbn; lia|]. cbn [removelast]. destruct l; [cbn; lia|]. cbn [length] in *. lia. Qed.

Lemma art_pre_pop_len : forall c cl, 1 <= c <= 30 -> art_cls_ok c cl ->
  let cl' := art_cls_pop (art_ca_pre c cl) in
  Z.of_nat (length (cl_free cl')) + Z.of_nat (length (cl_cache cl')) <= Z.of_nat (length (cl_free cl)) + Z.of_nat (length (cl_cache cl))
  \/ Z.of_nat (length (cl_free cl')) + Z.of_nat (length (cl_cache cl')) <= 8 + 8192.
Proof.
  intros c cl Hc OK cl'. subst cl'. pose proof (art_new_le c cl Hc OK) as Hnew. destruct (art_refill_need c Hc) as (_ & Hn8).
  unfold art_cls_pop. cbn [cl_free cl_cache].
  match goal with |- context [length (removelast ?l)] => pose proof (art_removelast_le l) as RL end. revert RL.
  unfold art_ca_pre. destruct (cl_cache cl) as [|z l] eqn:E.
  - rewrite art_cls_refill_eq. cbn [art_cls_take cl_free cl_cache]. rewrite length_firstn, length_skipn. unfold art_cls_pre_take.
    destruct (art_cls_needs_populate c cl) eqn:NP.
    + intros RL. right. cbn [art_cls_populate cl_free] in *. rewrite length_app, art_carved_length in *. unfold art_cls_needs_populate in NP. apply Nat.ltb_lt in NP. lia.
    + intros RL. left. cbn [length]. lia.
  - intros RL. left. rewrite E in *. cbn [length] in *. lia.
Qed.

Lemma art_nq_nonneg : forall bs, 0 <= art_nq bs.
Proof. induction bs as [|b r IH]; [cbn; lia|]. unfold art_nq in *. cbn [fold_right]. lia. Qed.

Lemma art_page_base_bounds : forall w : word, U (page_base w) <= U w < U (page_base w) + 4096.
Proof.
  intros w. unfold page_base, page_base_of, page_size. pose proof (u64_range w) as R.
  pose proof (Z.div_mod (U w) 4096 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (U w) 4096 ltac:(lia)) as Rm.
  assert (0 <= U w / 4096) by (apply Z.div_pos; lia).
  rewrite art_u_lit by lia. lia.
Qed.

Lemma art_page_allowedb_incl : forall A A' p, incl A A' -> page_allowedb A p = true -> page_allowedb A' p = true.
Proof.
  intros A A' p INC H. unfold page_allowedb in *. apply existsb_exists in H. destruct H as (iv & Hin & Hiv).
  apply existsb_exists. exists iv. split; [apply INC; exact Hin|exact Hiv].
Qed.

Section Lazy.
Variable FSG : Type.

#[using="Type"] Lemma art_wmx_lazy : forall rn (G : art_gs FSG) A lazy A' lazy' c w u n (kb : nat),
  art_lazy_ok FSG rn G A lazy -> incl A A' ->
  (forall x : word, mkH lazy' A' x = true -> mkH lazy A x = true) ->
  (forall wd, In wd A' -> In wd A) ->
  (forall x : word, page_in_ranges (page_base x) lazy' = true -> page_in_ranges (page_base x) lazy = true) ->
  (forall x : word, let cl' := art_cls_pop (art_ca_pre c (g_cls FSG G c)) in
     (rn_spb rn + c * 2 ^ 32 <= U x < rn_spb rn + c * 2 ^ 32 + cl_mu cl'
      \/ rn_spb rn + c * 2 ^ 32 + 3758096384 <= U x < rn_spb rn + c * 2 ^ 32 + 3758096384 + cl_mfa cl') -> mkH lazy' A' x = false) ->
  art_lazy_ok FSG rn (art_gs_malloc G (rn_spb rn) c w u n kb) A' lazy'.
Proof.
  intros rn G A lazy A' lazy' c w u n kb (L1 & L2 & L3 & L4) INC B2 B4 B5 VIS.
  split; [|split; [|split]].
  - intros x Hlz. destruct (page_allowedb A' (page_base x)) eqn:EA.
    + unfold page_allowedb in EA. apply existsb_exists in EA. destruct EA as (iv & Hin & Hiv). apply andb_prop in Hiv as [I1 I2].
      apply Z.leb_le in I1. apply Z.leb_le in I2. unfold page_size in I2. pose proof (art_page_base_bounds x) as PB.
      destruct (L2 iv (B4 iv Hin)) as [Z|[Z|NL]]; [left; lia|right; left; lia|]. exfalso. pose proof (B5 x Hlz) as E0. rewrite (NL x ltac:(lia)) in E0. discriminate E0.
    + assert (Hh : mkH lazy' A' x = true) by (unfold mkH; rewrite Hlz, EA; reflexivity).
      pose proof (B2 x Hh) as Hh0. unfold mkH in Hh0. apply andb_prop in Hh0 as [Hl0 _].
      destruct (L1 x Hl0) as [Z|[Z|[Z NC]]]; [left; exact Z|right; left; exact Z|]. right; right. split; [exact Z|].
      intros [RI|[(c0 & Hc0 & Zc)|P]]; apply NC.
      * left. exact RI.
      * cbn [art_gs_malloc g_cls] in Zc. destruct (Z.eqb_spec c0 c) as [->|Ne].
        -- exfalso. rewrite (VIS x Zc) in Hh. discriminate Hh.
        -- right; left. exists c0. split; [exact Hc0|exact Zc].
      * right; right. exact P.
  - intros wd Hwd. destruct (L2 wd (B4 wd Hwd)) as [Z|[Z|NL]]; [left; exact Z|right; left; exact Z|right; right].
    intros x Hx. destruct (page_in_ranges (page_base x) lazy') eqn:E; [|reflexivity]. pose proof (B5 x E) as E0. rewrite (NL x Hx) in E0. discriminate E0.
  - intros x Hx. apply (art_page_allowedb_incl A A' _ INC). exact (L3 x Hx).
  - intros x Hx. apply (art_page_allowedb_incl A A' _ INC). exact (L4 x Hx).
Qed.
End Lazy.

Section Eager.
Variable FSG : Type.
#[using="Type"] Lemma art_wmx_eager : forall rn (G' : art_gs FSG) LB A lazy A' lazy' u n,
  art_eager_ok LB A lazy -> A_wf A' -> art_lazy_ok FSG rn G' A' lazy' ->
  (forall x : word, page_in_ranges (page_base x) lazy' = true -> page_in_ranges (page_base x) lazy = true) ->
  0x10007fff8000 <= rn_spb rn -> apart (rn_blk rn) (2 ^ 23) (rn_spb rn) (2 ^ 37 + 4096) ->
  rn_spb rn <= u -> u + n <= rn_spb rn + 2 ^ 37 -> (forall a, u <= a < u + n -> art_committed FSG rn G' a) ->
  art_eager_ok ((u, n) :: LB) A' lazy'.
Proof.
  intros rn G' LB A lazy A' lazy' u n (AW & EG) AW' (L1 & _) B5 Hspb Abs Hu1 Hu2 CM. split; [exact AW'|].
  intros b x [<-|Hb] Hx; cbn [fst snd] in Hx; destruct (page_in_ranges (page_base x) lazy') eqn:E; try reflexivity; exfalso.
  - destruct (L1 x E) as [Z|[Z|[Z NC]]]; [lia|unfold apart in Abs; lia|]. apply NC. apply CM. exact Hx.
  - pose proof (B5 x E) as E0. rewrite (EG b x Hb Hx) in E0. discriminate E0.
Qed.
End Eager.

