(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU.

 
Lemma hn_fields : forall s, ds_w_size (hn s) = ds_w_size s /\ ds_dyn_ltree_fc (hn s) = ds_dyn_ltree_fc s
  /\ ds_dyn_dtree_fc (hn s) = ds_dyn_dtree_fc s /\ ds_bl_tree_fc (hn s) = ds_bl_tree_fc s
  /\ ds_match_start (hn s) = ds_match_start s /\ ds_prev_match (hn s) = ds_prev_match s.
Proof. intros s. unfold hn, hs, zb, sg. destruct (hz s); destruct s; repeat split. Qed.
