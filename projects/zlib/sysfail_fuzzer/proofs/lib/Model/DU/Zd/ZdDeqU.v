(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateInvHash DeflateDeq DeflateDeqLz.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Export ZdHzNewU.


#[global] Transparent arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Open Scope Z_scope.

Definition HZ (s1 s2 : deflate_state) : Prop :=
  ds_level s1 = 0 -> 0 <= ds_matches s1 < 2 ->
  exists Ins, hc_inv Ins (ds_strstart s1 + ds_matches s1 * ds_w_size s1) (ds_w_size s1) (ds_head s1) (ds_prev s1) (ds_hash_size s1)
              /\ prev_agree Ins (ds_strstart s1 + ds_matches s1 * ds_w_size s1) (ds_w_size s1) (ds_prev s1) (ds_prev s2).

 
Definition dcells (s : deflate_state) : Prop :=
  (forall i, 0 <= i < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ds_w_size s -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < ds_hash_size s -> 0 <= arr_get (ds_head s) i < 65536).

 
Definition deq_gze (s1 s2 : deflate_state) : Prop :=
  ds_status s1 = EXTRA_STATE \/ ds_status s1 = NAME_STATE \/ ds_status s1 = COMMENT_STATE ->
  ds_gzindex s2 = ds_gzindex s1.

Definition DEQs (s1 s2 : deflate_state) : Prop :=
  DREL s1 s2 /\ HZ14 s1 s2 /\ (ds_pending s1 = 0 -> ds_pending_out s1 = 0)
  /\ ds_block_start s1 <= ds_strstart s1 /\ 0 <= ds_lookahead s1
  /\ dcells s1 /\ ds_strstart s1 <= ds_high_water s1 /\ deq_gze s1 s2.
