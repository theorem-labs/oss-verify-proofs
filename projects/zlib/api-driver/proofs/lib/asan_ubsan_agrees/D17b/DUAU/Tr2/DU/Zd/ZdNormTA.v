(*                                (                  ,                    ;                      ,                     ; AU r2
   = the ASan+UBSan pin, lps         ): D17b/DUAU/Tr2/DU/Zd/ZdNormTA.v by the 11-15 BOTH ROUTE from the unreplayed       text
   D17b/Both/DU/Zd/ZdNormTA.v md5                                  (five-pattern guard OK):                          
              +                , then                +                 (                  ). Walk-free (no AddrA.f_ walked;
                            ), so no dis compare is needed. port_r4: see                   ; retarget_r5: no image literal
   (output = port). Hand edits after the port: none. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*              (W4b part b,           ): the normal twin ZdNormT.normT on the ASan representation. normT X has the same
   ASan memory representation as X (srep_defA_at_normT), as ZdNormT.srep_at_normT has it on U: the DS6a cells read only
   the low bytes normT keeps, the model-level parts read fields normT does not touch, and the shadow and placement read
   array lengths normT keeps. ZdNormT's U proofs, at DS6a / ZdRepA's names. Model and memory facts only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateDeq Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel STower DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdNormW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdNormT.
Import ListNotations.
Local Open Scope Z_scope.

Lemma prevA_normTA : forall (m : word -> option byte) p X, DS6a.ds6a_prevA m p X -> DS6a.ds6a_prevA m p (normT X).
Proof.
  intros m p X H. unfold DS6a.ds6a_prevA in *. rewrite normT_prev, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_prev X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.
Lemma headA_normTA : forall (m : word -> option byte) p X, DS6a.ds6a_headA m p X -> DS6a.ds6a_headA m p (normT X).
Proof.
  intros m p X H. unfold DS6a.ds6a_headA in *. rewrite normT_head, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_head X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.

Lemma arrays_normTA : forall (m : word -> option byte) S X, DS6a.ds6a_arrays m S X -> DS6a.ds6a_arrays m S (normT X).
Proof.
  intros m S X H. unfold DS6a.ds6a_arrays, DSLayout.dsl_arrays in *.
  rewrite normT_lfc, normT_ldl, normT_dfc, normT_ddl, normT_bfc, normT_bdl, normT_blc, normT_depth.
  assert (Eh : ds_heap (normT X) = ds_heap X) by (destruct X; reflexivity). rewrite Eh.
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
Lemma scalars_normTA : forall (m : word -> option byte) S p X gh,
  DS6a.ds6a_scalars m S p (set_gzhead X gh) -> DS6a.ds6a_scalars m S p (set_gzhead (normT X) gh).
Proof.
  intros m S p X gh H. unfold DS6a.ds6a_scalars in *.
  refine (STower.fields_eqm_transfer _ _ _ _ _ _ H _).
  destruct X. unfold normT, DS6a.ds6a_vals, DSLayout.dsl_vals, DS6a.ds6a_layout, DSLayout.dsl_layout.
  cbn -[Z.pow Z.modulo wrap32].
  repeat split; first [reflexivity | symmetry; apply wrap32_mod32].
Qed.

Lemma tl_normTA : forall X, TreeModel.tree_lens X -> TreeModel.tree_lens (normT X).
Proof. intros X H. unfold TreeModel.tree_lens in *. nt_rw. exact H. Qed.
Lemma rg_normTA : forall X, ZdRepA.dsk_rangesA X -> ZdRepA.dsk_rangesA (normT X).
Proof. intros X H. unfold ZdRepA.dsk_rangesA in *. nt_rw. exact H. Qed.
Lemma sz_normTA : forall X, ZdRepA.dsizesA X -> ZdRepA.dsizesA (normT X).
Proof.
  intros X H. unfold ZdRepA.dsizesA in *.
  rewrite nT_w_bits, nT_hash_bits, nT_w_size, nT_w_mask, nT_hash_size, nT_hash_mask, nT_hash_shift, nT_lit_bufsize,
    nT_window_size, nT_window, normT_prev, normT_head, nT_pending_buf, nT_pbs, !amap16_len.
  exact H.
Qed.
Lemma by_normTA : forall X, ZdRepA.dsk_bytesA X -> ZdRepA.dsk_bytesA (normT X).
Proof. intros X H. unfold ZdRepA.dsk_bytesA in *. nt_rw. exact H. Qed.
Lemma wa_normTA : forall (m : word -> option byte) p X, DS6a.ds6a_windowA m p X -> DS6a.ds6a_windowA m p (normT X).
Proof. intros m p X H. unfold DS6a.ds6a_windowA in *. nt_rw. exact H. Qed.
Lemma pba_normTA : forall (m : word -> option byte) p X, DS6a.ds6a_pendA m p X -> DS6a.ds6a_pendA m p (normT X).
Proof. intros m p X H. unfold DS6a.ds6a_pendA in *. nt_rw. exact H. Qed.
Lemma bl_normTA : forall hdr L X S p, ZdRepA.dsk_blocksA hdr L X S p -> ZdRepA.dsk_blocksA hdr L (normT X) S p.
Proof. intros hdr L X S p H. unfold ZdRepA.dsk_blocksA, ZdRepA.dsk_boutA, LibRepA.def_blksA in *. nt_rw. exact H. Qed.
Lemma wr_normTA : forall (m : word -> option byte) X S p, ZdRepA.dsk_wrA m X S p -> ZdRepA.dsk_wrA m (normT X) S p.
Proof. intros m X S p H. unfold ZdRepA.dsk_wrA in *. nt_rw. exact H. Qed.
Lemma ap_normTA : forall pv S p X, ZdRepA.dsk_apartA pv S p X -> ZdRepA.dsk_apartA pv S p (normT X).
Proof. intros pv S p X H. unfold ZdRepA.dsk_apartA in *. nt_rw. exact H. Qed.
Lemma iv_normTA : forall X S p, ZdRepA.dsk_invA X S p -> ZdRepA.dsk_invA (normT X) S p.
Proof. intros X S p H. unfold ZdRepA.dsk_invA in *. nt_rw. exact H. Qed.
Lemma sh_normTA : forall (m : word -> option byte) X S p, ZdRepA.dsk_shA m X S p -> ZdRepA.dsk_shA m (normT X) S p.
Proof. intros m X S p H. unfold ZdRepA.dsk_shA in *. nt_rw. exact H. Qed.

Lemma srep_defA_at_normT : forall za zf hdr (m : word -> option byte) L HA pv z X S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z (normT X) S p gh.
Proof.
  intros za zf hdr m L HA pv z X S p gh H. unfold ZdRepA.srep_defA_at_hz in *.
  destruct H as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HDA & PBA & BL & WR & AP & DI & SH).
  split; [exact ZS|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [rewrite nT_gzhead; exact GZ|].
  split; [exact (scalars_normTA m S p X gh SC)|].
  split; [exact (arrays_normTA m S X AR)|].
  split; [exact (tl_normTA X TL)|].
  split; [exact (rg_normTA X RG)|].
  split; [exact (sz_normTA X DZ)|].
  split; [exact (by_normTA X BY)|].
  split; [exact (wa_normTA m p X WA)|].
  split; [exact (prevA_normTA m p X PA)|].
  split; [exact (headA_normTA m p X HDA)|].
  split; [exact (pba_normTA m p X PBA)|].
  split; [exact (bl_normTA _ L X S p BL)|].
  split; [exact (wr_normTA m X S p WR)|].
  split; [exact (ap_normTA pv S p X AP)|].
  split; [exact (iv_normTA X S p DI) | exact (sh_normTA m X S p SH)].
Qed.
