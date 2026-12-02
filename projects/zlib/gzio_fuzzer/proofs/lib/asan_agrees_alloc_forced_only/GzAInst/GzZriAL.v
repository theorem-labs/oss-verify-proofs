(* SPDX-License-Identifier: MIT *)
(** * GzAInst.GzZriAL - the LIGHT ASan inflate relation's two laws at gzio's image, zlib 1.4

    The equivalence rows use the light instance (PlainE0/GzInst/GzModelsL: handle [gptr], inflate never runs); the
    ASan relation there is [IInstance.zriG asegs ZA_ZCALLOC ZA_ZCFREE gaddr] (GiEnd's light cells at the state block,
    1.4's layout).  This file restates GzZriA's ZRIF and keep law at that relation and IInstance's [iblocks], with
    the window / inflateStateCheck conjuncts gone (both proofs are IInstance's [zriG_frame] / [zriG_keep]). *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Mem Cells Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Z_dimgA.
Import ListNotations.
Local Open Scope Z_scope.

(** The light ASan inflate relation. *)
Notation zriL := (IInstance.zriG asegs ZA_ZCALLOC ZA_ZCFREE gaddr).

(** ZRIF at the light relation. *)
Lemma gA_zriL_framed : forall W m m' S (i : gptr), zriL m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (IInstance.iblocks i)) ->
  zriL m' S i.
Proof.
  intros W m m' S i Z MU WM D1 D2.
  exact (IInstance.zriG_frame asegs ZA_ZCALLOC ZA_ZCFREE gaddr W m m' S i Z MU WM D1 D2).
Qed.

(** The keep law at the light relation. *)
Lemma gA_zriL_keep : zri_keep_law asegs gaddr zriL IInstance.iblocks.
Proof.
  intros m m' S i Z K.
  exact (IInstance.zriG_keep asegs ZA_ZCALLOC ZA_ZCFREE gaddr m m' S i Z K).
Qed.
