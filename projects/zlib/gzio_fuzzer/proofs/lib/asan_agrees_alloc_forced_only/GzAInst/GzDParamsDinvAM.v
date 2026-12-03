(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_Stmt4 DAA_ParModel DAA_ParStmt DAA_ParDinvq.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require Import GzDeflA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma m_dp_dinv : forall x level strategy ao, dinvq x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  dinvq (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy)).
Proof.
  intros x level strategy ao HQ HL HS HA. unfold in_int in HL, HS.
  eapply dparams_dinvq; eassumption.
Qed.
