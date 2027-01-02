(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (NEW): from                    md5           *)
(** * W5B.A.RT_depinv2 (              ,           ; ASan 1.4 depot, DEV).
    [dep_inv_hash1]: a put keeps the depot's first hash (dep_inv's third conjunct gives d_n >= 1).  The 1.3.1 texts
    RT_freeA2 (dp_hash1) and RT_malcore_p (mc_hash1) proved it with a replayed term that took dep_inv apart with
    its old conjunct types; their statements are this one, so their proofs become this lemma. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
Import ListNotations.
Open Scope Z_scope.

Lemma dep_inv_hash1 : forall D tr, dep_inv D -> hash_of (d_hs (fst (depot_put D tr))) 1 = hash_of (d_hs D) 1.
Proof.
  intros D tr (_ & _ & H1 & _). unfold depot_put. cbv zeta.
  destruct (find_of (d_hs D) (depot_hash tr) =? 0); cbn [fst d_hs]; [|reflexivity].
  apply hash_of_snoc_old. unfold d_n in H1. lia.
Qed.
