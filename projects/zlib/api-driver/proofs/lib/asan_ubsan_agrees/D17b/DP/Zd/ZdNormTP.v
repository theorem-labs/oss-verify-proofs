(*              (Part D, the deflate top, W r3 / F0b,           ): the P twin of              's representation part.
   normT X (ZdNormT, model level) has the same plain-image memory representation as X: srep_at_normTP. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel STower DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdNormW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdNormT.
Import ListNotations.
Local Open Scope Z_scope.

Lemma prevA_normTP : forall (m : word -> option byte) p X, DS6p.ds6p_prevA m p X -> DS6p.ds6p_prevA m p (normT X).
Proof.
  intros m p X H. unfold DS6p.ds6p_prevA in *. rewrite normT_prev, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_prev X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.
Lemma headA_normTP : forall (m : word -> option byte) p X, DS6p.ds6p_headA m p X -> DS6p.ds6p_headA m p (normT X).
Proof.
  intros m p X H. unfold DS6p.ds6p_headA in *. rewrite normT_head, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_head X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.

Lemma arrays_normTP : forall (m : word -> option byte) S X, DS6p.ds6p_arrays m S X -> DS6p.ds6p_arrays m S (normT X).
Proof.
  intros m S X H. unfold DS6p.ds6p_arrays, DSLayout.dsl_arrays in *.
  rewrite normT_lfc, normT_ldl, normT_dfc, normT_ddl, normT_bfc, normT_bdl, normT_blc, normT_depth, nT_heap.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_ltree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H1)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_ltree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H2)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_dtree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H3)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_dtree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H4)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_tree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H5)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_tree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H6)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_count X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H7)]|].
  split; [exact H8|].
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap8 (arr_get (ds_depth X) i))); [intros i; rewrite amap8_get; reflexivity|].
  exact (cells1_wrap8' _ _ _ _ _ _ H9).
Qed.

(** the scalar fields: only match_start / prev_match change, each to a value with the same 4-byte cell *)
Lemma scalars_normTP : forall (m : word -> option byte) S p X gh,
  DS6p.ds6p_scalars m S p (set_gzhead X gh) -> DS6p.ds6p_scalars m S p (set_gzhead (normT X) gh).
Proof.
  intros m S p X gh H. unfold DS6p.ds6p_scalars in *.
  refine (STower.fields_eqm_transfer _ _ _ _ _ _ H _).
  destruct X. unfold normT, DS6p.ds6p_vals, DSLayout.dsl_vals, DS6p.ds6p_layout, DSLayout.dsl_layout.
  cbn -[Z.pow Z.modulo wrap32].
  repeat split; first [reflexivity | symmetry; apply wrap32_mod32].
Qed.

Lemma tl_normTP : forall X, TreeModel.tree_lens X -> TreeModel.tree_lens (normT X).
Proof. intros X H. unfold TreeModel.tree_lens in *. nt_rw. exact H. Qed.
Lemma rg_normTP : forall X, ZdRepP.dsk_ranges X -> ZdRepP.dsk_ranges (normT X).
Proof. intros X H. unfold ZdRepP.dsk_ranges in *. nt_rw. exact H. Qed.
Lemma sz_normTP : forall X, ZdRepP.dsizesP X -> ZdRepP.dsizesP (normT X).
Proof. intros X H. unfold ZdRepP.dsizesP in *. nt_rw. exact H. Qed.
Lemma by_normTP : forall X, ZdRepP.dsk_bytes X -> ZdRepP.dsk_bytes (normT X).
Proof. intros X H. unfold ZdRepP.dsk_bytes in *. nt_rw. exact H. Qed.
Lemma wa_normTP : forall (m : word -> option byte) p X, DS6p.ds6p_windowA m p X -> DS6p.ds6p_windowA m p (normT X).
Proof. intros m p X H. unfold DS6p.ds6p_windowA in *. nt_rw. exact H. Qed.
Lemma pba_normTP : forall (m : word -> option byte) p X, DS6p.ds6p_pendA m p X -> DS6p.ds6p_pendA m p (normT X).
Proof. intros m p X H. unfold DS6p.ds6p_pendA in *. nt_rw. exact H. Qed.
Lemma bl_normTP : forall hdr L X S p, ZdRepP.dsk_blocks_hz hdr L X S p -> ZdRepP.dsk_blocks_hz hdr L (normT X) S p.
Proof. intros hdr L X S p H. unfold ZdRepP.dsk_blocks_hz, ZdRepP.dsk_bout, LibInvD.def_blks in *. nt_rw. exact H. Qed.
Lemma wr_normTP : forall (m : word -> option byte) X S p, ZdRepP.dsk_wr m X S p -> ZdRepP.dsk_wr m (normT X) S p.
Proof. intros m X S p H. unfold ZdRepP.dsk_wr in *. nt_rw. exact H. Qed.
Lemma ap_normTP : forall pv S p X, ZdRepP.dsk_apart pv S p X -> ZdRepP.dsk_apart pv S p (normT X).
Proof. intros pv S p X H. unfold ZdRepP.dsk_apart in *. nt_rw. exact H. Qed.
Lemma iv_normTP : forall X S p, ZdRepP.dsk_inv X S p -> ZdRepP.dsk_inv (normT X) S p.
Proof. intros X S p H. unfold ZdRepP.dsk_inv in *. nt_rw. exact H. Qed.

Lemma srep_at_normTP : forall (m : word -> option byte) L HA pv z X S p gh,
  ZdRepP.srep_at m L HA pv z X S p gh -> ZdRepP.srep_at m L HA pv z (normT X) S p gh.
Proof.
  intros m L HA pv z X S p gh H. unfold ZdRepP.srep_at, ZdRepP.srep_at_hz in *.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & SZ & BY & WA & PA & HDA & PBA & BL & WR & AP & IV).
  split; [exact ZS|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [rewrite nT_gzhead; exact GZ|].
  split; [exact (scalars_normTP m S p X gh SC)|].
  split; [exact (arrays_normTP m S X AR)|].
  split; [exact (tl_normTP X TL)|].
  split; [exact (rg_normTP X RG)|].
  split; [exact (sz_normTP X SZ)|].
  split; [exact (by_normTP X BY)|].
  split; [exact (wa_normTP m p X WA)|].
  split; [exact (prevA_normTP m p X PA)|].
  split; [exact (headA_normTP m p X HDA)|].
  split; [exact (pba_normTP m p X PBA)|].
  split; [exact (bl_normTP _ L X S p BL)|].
  split; [exact (wr_normTP m X S p WR)|].
  split; [exact (ap_normTP pv S p X AP)|].
  exact (iv_normTP X S p IV).
Qed.
