(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflInvCore DeflateDeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateHdrpDef DeflateDeqLz OverlayFBS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflFacts0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdNormT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinDI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdSafe0bU.
Import ListNotations.

Local Open Scope Z_scope.

Lemma set_gzhead_same : forall s, set_gzhead s (ds_gzhead s) = s.
Proof. intros s. destruct s; reflexivity. Qed.

Lemma core_fields : forall s1 s2, dcoreq s2 = dcoreq s1 ->
  ds_status s2 = ds_status s1 /\ ds_wrap s2 = ds_wrap s1 /\ ds_pending s2 = ds_pending s1
  /\ ds_lit_bufsize s2 = ds_lit_bufsize s1 /\ ds_gzhead s2 = ds_gzhead s1.
Proof. intros s1 s2 E.
  

  pose proof (f_equal (fun t => match t with
      (st, _, _, pe, wr, g, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       lb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => (st, wr, pe, lb, g) end) E) as P.
  unfold dcoreq in P. cbv beta iota in P. injection P. intros. repeat split; congruence.
Qed.

Lemma rank_err_core : forall s1 s2 st f, dcoreq s2 = dcoreq s1 ->
  Defl6h_M.rank_err (set_strm s2 st) f = Defl6h_M.rank_err (set_strm s1 st) f.
Proof.
  intros s1 s2 st f E.
  

  pose proof (f_equal (fun t => match t with
      (_, _, _, pe, _, _, _, lf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
       _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => (pe, lf) end) E) as P.
  clear E. unfold dcoreq in P. cbv beta iota in P. injection P as E4 E8.
  unfold Defl6h_M.rank_err. destruct s1, s2. cbn in *. rewrite E4, E8. reflexivity.
Qed.

Lemma DI_fc_ranges : forall s, DI s ->
  0 < ds_w_size s
  /\ (forall i, 0 <= i < L_CODES -> 0 <= arr_get (ds_dyn_ltree_fc s) i < 65536)
  /\ (forall i, 0 <= i < D_CODES -> 0 <= arr_get (ds_dyn_dtree_fc s) i < 65536)
  /\ (forall i, 0 <= i < BL_CODES -> 0 <= arr_get (ds_bl_tree_fc s) i < 65536)
  /\ 0 <= ds_match_start s < 2 ^ 32 /\ 0 <= ds_prev_match s < 2 ^ 32.
Proof.
  intros s [C I]. pose proof (dcfg_sizes s C) as (Sw & _ & _ & _).
  pose proof (cf_tl _ C) as TL. unfold OverlayFBS.fbs_tree_lens in TL. destruct TL as (L1 & _ & L3 & _ & L5 & _).
  pose proof (di_cty _ _ _ _ I) as T.
  destruct (ZdNormT.zin_arrays s) as (E1 & _ & E3 & _ & E5 & _).
  pose proof (ct_lfc _ T) as U1. pose proof (ct_dfc _ T) as U3. pose proof (ct_bfc _ T) as U5.
  rewrite E1 in U1. rewrite E3 in U3. rewrite E5 in U5.
  pose proof (di_ms _ _ _ _ I) as MS. pose proof (di_pm _ _ _ _ I) as PM.
  rewrite ZdTwinDI.zin_ms in MS. rewrite ZdTwinDI.zin_pm in PM.
  split; [lia|].
  split; [intros i Hi; apply U1; unfold L_CODES in Hi; lia|].
  split; [intros i Hi; apply U3; unfold D_CODES in Hi; lia|].
  split; [intros i Hi; apply U5; unfold BL_CODES in Hi; lia|].
  split; assumption.
Qed.
