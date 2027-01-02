(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UW_Par_stmt UW_Par_proof UW_DA_Path4.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma defl_pathg4_out : forall inp flush R d, defl_pathg4 inp flush R d ->
  (length (cs_out_rev (ds_strm d)) <= length (cs_out_rev (ds_strm (fst R))))%nat.
Proof. intros inp flush R d H. exact (proj1 (proj1 H)). Qed.

Theorem deflateParams_spec4U : deflate_in_stmtg4 -> slide_hash_stmtU -> deflateParams_in_stmtg4P defl_pathg4.
Proof. intros HDEFL HSLH. exact (deflateParams_specP defl_pathg4 defl_pathg4_out HDEFL HSLH). Qed.
