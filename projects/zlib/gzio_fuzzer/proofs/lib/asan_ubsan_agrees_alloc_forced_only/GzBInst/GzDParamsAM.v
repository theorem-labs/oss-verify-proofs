(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Stmt4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_ParStmt DAB_ParamsBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzDeflB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac dp_intro :=
  let x := fresh "x" in let lv := fresh "level" in let st := fresh "strategy" in let ao := fresh "ao" in
  let HQ := fresh "HQ" in let HL := fresh "HL" in let HS := fresh "HS" in let HA := fresh "HA" in
  intros x lv st ao HQ HL HS HA; pose proof (proj1 HQ) as HD; unfold in_int in HL, HS.

Lemma m_dp_patha : forall x level strategy ao, dinvq x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  dparams_pathA4 [] level strategy
    (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy)
    (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)).
Proof. dp_intro. eapply dparams_path_intro; eassumption. Qed.

Lemma m_dp_strm : forall x level strategy ao, dinvq x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  cs_next_in (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy))) = 0
  /\ cs_avail_in (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy))) = 0
  /\ (length (cs_out_rev (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao))
                                                           level strategy)))) <= Z.to_nat ao)%nat
  /\ cs_avail_out (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy)))
     = ao - Z.of_nat (length (cs_out_rev (ds_strm (fst (deflateParams_core
                                                       (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao))
                                                       level strategy)))))
  /\ - 2 ^ 31 <= snd (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy) < 2 ^ 31.
Proof. dp_intro. eapply dparams_strm; eassumption. Qed.

Lemma m_dp_live : forall x level strategy ao, dinvq x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  ds_status x <> FINISH_STATE ->
  ds_status (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy))
  <> FINISH_STATE.
Proof. dp_intro. intros NF. eapply dparams_live; eassumption. Qed.
