(* SPDX-License-Identifier: MIT *)
(** * GzUInst.UZri — the inflate stream relation on gzio_fuzzer's patched UBSan image

    GzI/IInstance's [zri] at [usegs] and the U link's zcalloc / zcfree ([U.Z_drep.Z_ZCALLOC] / [Z_ZCFREE], the
    function pointers inflateInit2_ stores in the stream): [zriU := IInstance.zriG usegs Z_ZCALLOC Z_ZCFREE gaddr],
    as the ASan tier's zriA is [zriG asegs ..].  [zriU_keep] is GzContracts' [zri_keep_law] for it and [zriU_frame]
    the frame hypothesis the U read walks take; the footprint, totals, inflateInit2_'s allocation and inflateEnd's
    free are IInstance's ([iblocks], [i_tin] / [i_tout], [gi_init2_of], [gi_end_of]: image-free). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition zriU (m : mem) (S : Z) (i : gptr) : Prop :=
  IInstance.zriG usegs U.Z_drep.Z_ZCALLOC U.Z_drep.Z_ZCFREE gaddr m S i.

Lemma zriU_keep : zri_keep_law usegs gaddr zriU IInstance.iblocks.
Proof. intros m m' S i H K. exact (IInstance.zriG_keep usegs U.Z_drep.Z_ZCALLOC U.Z_drep.Z_ZCFREE gaddr m m' S i H K). Qed.

Lemma zriU_frame : forall W m m' S i, zriU m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (IInstance.iblocks i)) ->
  zriU m' S i.
Proof. exact (IInstance.zriG_frame usegs U.Z_drep.Z_ZCALLOC U.Z_drep.Z_ZCFREE gaddr). Qed.
