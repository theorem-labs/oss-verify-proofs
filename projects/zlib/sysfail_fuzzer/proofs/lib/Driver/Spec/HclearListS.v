(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.

 
Definition hclear_list (hs : list (Z * Z * Z)) (i : nat) : list (Z * Z * Z) := firstn i hs ++ hzero :: skipn (S i) hs.

Lemma hclear_list_length : forall hs i, (i < length hs)%nat -> length (hclear_list hs i) = length hs.
Proof. intros hs i H. unfold hclear_list. rewrite length_app, length_firstn. cbn [length]. rewrite length_skipn. lia. Qed.

Lemma hclear_list_wf : forall hs i, Forall h_wf hs -> Forall h_wf (hclear_list hs i).
Proof.
  intros hs i F. unfold hclear_list. apply Forall_app. split; [apply Forall_firstn'; exact F|].
  constructor; [cbn; unfold zi31, zu64; lia|]. apply Forall_skipn'. exact F.
Qed.

Lemma set_h_wf : forall v hs, vmc_wf v -> length hs = NHANDLES -> Forall h_wf hs -> vmc_wf (set_h v hs).
Proof. intros v hs WF L F. destruct WF; split; cbn; assumption. Qed.

 
Lemma hclear_list_set_nth : forall (hs : list (Z * Z * Z)) i, (i < length hs)%nat -> hclear_list hs i = set_nth i hs hzero.
Proof.
  induction hs as [|e hs IH]; intros [|i] Hi; cbn in Hi |- *; try lia; unfold hclear_list; cbn; [reflexivity|].
  f_equal. rewrite <- (IH i) by lia. unfold hclear_list. reflexivity.
Qed.
