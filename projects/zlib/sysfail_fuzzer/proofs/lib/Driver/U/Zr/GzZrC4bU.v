(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzRunFacts GzRunS GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC0U GzZrC2U GzZrC2fU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC3.
Import ListNotations.
Open Scope Z_scope.

Lemma wok_pass0 : forall g n, gz_wok g -> gz_size g <> 0 -> 0 <= n <= gz_size g ->
  gz_wok (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g)).
Proof.
  intros g n W Hs Hn. destruct (Z.eq_dec n 0) as [E|E].
  - subst n. exact (GzZrC2fU.wok_fail g W Hs).
  - exact (GzZrC2fU.wok_pass g n W Hs ltac:(lia)).
Qed.

Lemma byte_list_splice0 : forall bs N, byte_list bs -> byte_list (splice bs 0 (repeat 0 N)).
Proof.
  intros bs N H. unfold byte_list in *. unfold splice.
  apply Forall_forall. intros x Hx. apply in_app_iff in Hx. destruct Hx as [Hx|Hx].
  - apply (proj1 (Forall_forall _ _) H). unfold zfirst in Hx.
    rewrite <- (firstn_skipn (Z.to_nat 0) bs). apply in_app_iff. left. exact Hx.
  - apply in_app_iff in Hx. destruct Hx as [Hx|Hx].
    + apply repeat_spec in Hx. lia.
    + apply (proj1 (Forall_forall _ _) H). unfold zskip in Hx.
      rewrite <- (firstn_skipn (Z.to_nat (0 + zlen (repeat 0 N))) bs). apply in_app_iff. right. exact Hx.
Qed.
