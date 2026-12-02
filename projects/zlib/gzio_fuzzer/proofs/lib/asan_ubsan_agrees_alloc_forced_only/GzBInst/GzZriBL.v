(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.Z_dimgA.
Import ListNotations.
Local Open Scope Z_scope.

(** The light ASan inflate relation. *)
Notation zriL := (IInstance.zriG bsegs ZA_ZCALLOC ZA_ZCFREE gaddr).

(** ZRIF at the light relation. *)
Lemma gA_zriL_framed : forall W m m' S (i : gptr), zriL m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (IInstance.iblocks i)) ->
  zriL m' S i.
Proof.
  intros W m m' S i Z MU WM D1 D2.
  exact (IInstance.zriG_frame bsegs ZA_ZCALLOC ZA_ZCFREE gaddr W m m' S i Z MU WM D1 D2).
Qed.

(** The keep law at the light relation. *)
Lemma gA_zriL_keep : zri_keep_law bsegs gaddr zriL IInstance.iblocks.
Proof.
  intros m m' S i Z K.
  exact (IInstance.zriG_keep bsegs ZA_ZCALLOC ZA_ZCFREE gaddr m m' S i Z K).
Qed.
