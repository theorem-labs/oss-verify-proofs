(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Frame ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Module ZMI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel.Inflate.

(** The ASan tier's inflate handle. *)
Notation gistA := (IRealS.istate gptr).

(** The ASan inflate relation ([zri] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzAT/GzHaltsA.v at the ASan instance, with [IS := IRealS.istate gptr]); zalloc /
    zfree hold the ASan image's zcalloc / zcfree. *)
Definition zriA (m : mem) (S : Z) (i : gistA) : Prop :=
  IRealS.ii_w i = None /\ ZMI.inflateStateCheck (IRealS.ii_x i) = false
  /\ IInstance.zriG bsegs ZA_ZCALLOC ZA_ZCFREE gaddr m S (IRealS.ii_s i).

(** The relation's memory part is GiEnd's light representation at the state block. *)
Lemma zriA_rep : forall m S i, zriA m S i -> gi_repG bsegs ZA_ZCALLOC ZA_ZCFREE m S (gaddr (IRealS.ii_s i)).
Proof. intros m S i (_ & _ & Z). exact Z. Qed.

(** Without a window, IRealS's footprint is the state block alone (IInstance's). *)
Lemma iblocks_nowin : forall i : gistA, IRealS.ii_w i = None ->
  IRealS.iblocks i = IInstance.iblocks (IRealS.ii_s i).
Proof.
  intros [x z s w] Hw. cbn [IRealS.ii_w] in Hw. subst w. reflexivity.
Qed.

Lemma zriA_iblocks : forall m S i, zriA m S i -> IRealS.iblocks i = [(IRealS.ii_s i, 7176)].
Proof. intros m S i (Hw & _ & _). rewrite (iblocks_nowin i Hw). reflexivity. Qed.

(** ZRIF. *)
Lemma gA_zri_framed : forall W m m' S i, zriA m S i -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (IRealS.iblocks i)) ->
  zriA m' S i.
Proof.
  intros W m m' S i (Hw & Hc & Z) MU WM D1 D2. rewrite (iblocks_nowin i Hw) in D2.
  split; [exact Hw| split; [exact Hc|]].
  exact (IInstance.zriG_frame bsegs ZA_ZCALLOC ZA_ZCFREE gaddr W m m' S (IRealS.ii_s i) Z MU WM D1 D2).
Qed.

(** The keep law at the ASan image. *)
Lemma gA_zri_keep : zri_keep_law bsegs gaddr zriA IRealS.iblocks.
Proof.
  intros m m' S i (Hw & Hc & Z) K. rewrite (iblocks_nowin i Hw) in K.
  split; [exact Hw| split; [exact Hc|]].
  exact (IInstance.zriG_keep bsegs ZA_ZCALLOC ZA_ZCFREE gaddr m m' S (IRealS.ii_s i) Z K).
Qed.

(** inflateInit2(strm, 31)'s model state passes the check ([init31_check] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzM/MIsInvInst.v, restated here so this
    file stays off GzModels' cone). *)
Lemma zriA_init31_check : forall j, ZMI.inflateStateCheck (fst (IRealS.init31 j)) = false.
Proof.
  intros j. unfold IRealS.init31. unfold ZMI.inflateReset. rewrite (IRealS.init31_pre_check j).
  unfold ZMI.inflateResetKeep.
  match goal with |- context [if ZMI.inflateStateCheck ?y then _ else _] =>
    replace (ZMI.inflateStateCheck y) with false by (symmetry; exact (IRealS.init31_pre_check j)) end.
  reflexivity.
Qed.

(** inflateInit2's handle ([IRealS.gi_init2_of]'s result at block [p]) is related once memory holds the cells. *)
Lemma zriA_init31 : forall m S (p : gptr) j,
  gi_repG bsegs ZA_ZCALLOC ZA_ZCFREE m S (gaddr p) ->
  zriA m S (let '(s, z) := IRealS.init31 j in IRealS.mkIState s z p None).
Proof.
  intros m S p j R. pose proof (zriA_init31_check j) as C.
  destruct (IRealS.init31 j) as [s z]. cbn [fst] in C.
  split; [reflexivity| split; [exact C| exact R]].
Qed.

(** inflateReset keeps the check ([i_reset_inv_inst] of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzM/MIsInvInst.v, restated), the block and the window. *)
Lemma zriA_reset_check : forall i : gistA, ZMI.inflateStateCheck (IRealS.ii_x i) = false ->
  ZMI.inflateStateCheck (IRealS.ii_x (IRealS.gi_reset_of i)) = false.
Proof.
  intros [x z s w] H. cbn [IRealS.ii_x] in H.
  unfold IRealS.gi_reset_of. cbn [IRealS.ii_x IRealS.ii_z].
  unfold ZMI.inflateReset. rewrite H. unfold ZMI.inflateResetKeep.
  match goal with |- context [if ZMI.inflateStateCheck ?y then _ else _] =>
    replace (ZMI.inflateStateCheck y) with false by (symmetry; exact H) end.
  reflexivity.
Qed.

Lemma gi_reset_of_sw : forall i : gistA,
  IRealS.ii_s (IRealS.gi_reset_of i) = IRealS.ii_s i /\ IRealS.ii_w (IRealS.gi_reset_of i) = IRealS.ii_w i.
Proof.
  intros [x z s w]. unfold IRealS.gi_reset_of. cbn [IRealS.ii_x IRealS.ii_z IRealS.ii_s IRealS.ii_w].
  destruct (ZMI.inflateReset _ x z) as [[x' z'] u]. split; reflexivity.
Qed.

Lemma zriA_reset : forall m m' S i, zriA m S i ->
  gi_repG bsegs ZA_ZCALLOC ZA_ZCFREE m' S (gaddr (IRealS.ii_s i)) -> zriA m' S (IRealS.gi_reset_of i).
Proof.
  intros m m' S i (Hw & Hc & _) R. destruct (gi_reset_of_sw i) as [Es Ew].
  split; [rewrite Ew; exact Hw| split; [exact (zriA_reset_check i Hc)|]].
  rewrite Es. exact R.
Qed.
