(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflateDeq DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG12U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflFactsGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6x_G.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6x_T0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Defl6g_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.D6U Require Defl6u_E8M.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
Import ListNotations.

Local Open Scope Z_scope.

Lemma HDRP_twin : forall gzh s1 s2 g st, ZdDeqU.DEQs s1 s2 -> DeflateHdrpDef.HDRP gzh s1 -> g <> 0 ->
  DeflateHdrpDef.HDRP gzh (set_strm (set_gzhead s2 g) st).
Proof.
  intros gzh s1 s2 g st (DR & _ & _ & _ & _ & _ & _ & GE) (HA & HB & HC & HD & HE) G.
  pose proof DR as (CORE & _). unfold dcoreq in CORE.
  assert (Es : ds_status s2 = ds_status s1) by (exact (f_equal (fun t => match t with (x, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => x end) CORE)).
  assert (Ew : ds_wrap s2 = ds_wrap s1) by (exact (f_equal (fun t => match t with (_, _, _, _, x, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => x end) CORE)).
  assert (Ts : ds_status (set_strm (set_gzhead s2 g) st) = ds_status s1) by (rewrite <- Es; destruct s2; reflexivity).
  assert (Tw : ds_wrap (set_strm (set_gzhead s2 g) st) = ds_wrap s1) by (rewrite <- Ew; destruct s2; reflexivity).
  assert (Tg : ds_gzhead (set_strm (set_gzhead s2 g) st) = g) by (destruct s2; reflexivity).
  assert (Ti : ds_gzindex (set_strm (set_gzhead s2 g) st) = ds_gzindex s2) by (destruct s2; reflexivity).
  unfold DeflateHdrpDef.HDRP. rewrite Ts, Tw, Tg, Ti.
  split; [exact HA|]. split; [intros _; exact G|].
  split; [intros E; rewrite (GE (or_introl E)); exact (HC E)|].
  split; [intros E; rewrite (GE (or_intror (or_introl E))); exact (HD E)|].
  intros E; rewrite (GE (or_intror (or_intror E))); exact (HE E).
Qed.

Lemma rank_twin : forall s1 s2 g st f, DREL s1 s2 ->
  Defl6h_M.rank_err (set_strm (set_gzhead s2 g) st) f = Defl6h_M.rank_err (set_strm s1 st) f.
Proof.
  intros s1 s2 g st f DR. pose proof DR as (CORE & _). unfold dcoreq in CORE.
  assert (Ep : ds_pending s2 = ds_pending s1) by (exact (f_equal (fun t => match t with (_, _, _, x, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => x end) CORE)).
  assert (El : ds_last_flush s2 = ds_last_flush s1) by (exact (f_equal (fun t => match t with (_, _, _, _, _, _, _, x, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => x end) CORE)).
  assert (Xp : ds_pending (set_strm (set_gzhead s2 g) st) = ds_pending (set_strm s1 st))
    by (transitivity (ds_pending s2); [destruct s2; reflexivity | rewrite Ep; destruct s1; reflexivity]).
  assert (Xl : ds_last_flush (set_strm (set_gzhead s2 g) st) = ds_last_flush (set_strm s1 st))
    by (transitivity (ds_last_flush s2); [destruct s2; reflexivity | rewrite El; destruct s1; reflexivity]).
  assert (Xm : ds_strm (set_strm (set_gzhead s2 g) st) = ds_strm (set_strm s1 st)) by (destruct s1, s2; reflexivity).
  unfold Defl6h_M.rank_err. rewrite Xp, Xl, Xm. reflexivity.
Qed.
