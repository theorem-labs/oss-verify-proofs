(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_hset A_hset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import hset_siteA_r2.

Theorem hset_siteA_r2_proof : forall hp, hset_siteA_r2_stmt hp.
Proof. intros hp. unfold hset_siteA_r2_stmt, P_DSL_HSET_r2. exact (hset_siteA hp). Qed.
Print Assumptions hset_siteA_r2_proof.
