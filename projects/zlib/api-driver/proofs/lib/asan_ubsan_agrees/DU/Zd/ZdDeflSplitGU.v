(*              (Part D, FG,           ): [hn] keeps every field ZdNormT.DEQs_normT reads, so at gzhead <> 0 the model
   state's DIG (DI of [hn ds]) gives DEQs_normT's premises (ZdDeflFGU, ZdDeflRankU, and their P twins). The early-return
   split that lived here is superseded by ZdDeflSplitRU's three-way split at SAFEU3 (removed). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU.

(** [hn] keeps every field DEQs_normT reads *)
Lemma hn_fields : forall s, ds_w_size (hn s) = ds_w_size s /\ ds_dyn_ltree_fc (hn s) = ds_dyn_ltree_fc s
  /\ ds_dyn_dtree_fc (hn s) = ds_dyn_dtree_fc s /\ ds_bl_tree_fc (hn s) = ds_bl_tree_fc s
  /\ ds_match_start (hn s) = ds_match_start s /\ ds_prev_match (hn s) = ds_prev_match s.
Proof. intros s. unfold hn, hs, zb, sg. destruct (hz s); destruct s; repeat split. Qed.
