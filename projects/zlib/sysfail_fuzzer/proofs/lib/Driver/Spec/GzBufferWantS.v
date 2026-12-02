(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzWrite_m GzWriteRun.
Open Scope Z_scope.

 
Lemma gz_rhinv_set_want : forall g v, GzReadM.gz_rhinv g -> 8 <= v <= 65536 -> GzReadM.gz_rhinv (gz_set_want v g).
Proof.
  intros g v H Hv. revert H. destruct g. unfold GzReadM.gz_rhinv. cbn. intros H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
   
  repeat match goal with |- _ /\ _ => split end; try assumption; lia.
Qed.



Lemma gz_wokw_set_want : forall g v, GzWriteRun.gz_wokw g -> gz_size g = 0 -> 8 <= v <= 65536 ->
  GzWriteRun.gz_wokw (gz_set_want v g).
Proof.
  intros g v H Hs Hv. revert H Hs. destruct g. unfold GzWriteRun.gz_wokw, GzWriteRun.gz_wokx, GzWrite_m.gz_wok. cbn.
  intros H Hs.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
   
  all: intros Hne; exfalso; exact (Hne Hs).
Qed.
