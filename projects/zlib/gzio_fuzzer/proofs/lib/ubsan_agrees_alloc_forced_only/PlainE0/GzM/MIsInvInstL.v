(* SPDX-License-Identifier: MIT *)
(** * PlainE0.GzM.MIsInvInstL — the read side's inflate facts at the LIGHT instance (zlib 1.4)


    The light twin of projects/zlib/gzio_fuzzer/proofs/lib/ubsan_halts_any_exit/GzM/MIsInvInst.v, with the same five names, at
    PlainE0/GzInst/GzModelsL's inflate side (GzI/IInstance: inflateInit2 allocates the state block, inflateEnd
    frees it, inflateReset is the identity, inflate never runs):
    - [gm_isinv]: the inflate state invariant the 1.4 handle invariant carries ([MHandle.ISInv]) is [True] here:
      the light state is a pointer, and its inflateEnd frees the block whatever the state;
    - [i_reset_blk_inst] / [i_reset_inv_inst]: the identity reset keeps the blocks and the invariant;
    - [i_init2_k_rs] / [i_end_k_rs]: MRead's [I_INIT_K] / [I_END_K], as the 1.3.1 proofs stated them,
      with the invariant's conjunct.
    No image fact: usable by every sanitizer's equivalence row. *)

From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
Import ListNotations.
Local Open Scope Z_scope.

(** MRead's [I_RESET_BLK] on the instance: the light reset is the identity. *)
Lemma i_reset_blk_inst : forall i, gm_iblocks (gm_i_reset i) = gm_iblocks i.
Proof. intros i. reflexivity. Qed.

(** The instance's inflate state invariant: none. *)
#[global] Instance gm_isinv : ISInv GIS := { isinv _ := True }.

(** MRead's [I_RESET_INV] on the instance. *)
Lemma i_reset_inv_inst : forall i : GIS, isinv i -> isinv (gm_i_reset i).
Proof. intros i _. exact I. Qed.

Section InstK.
Context {CE__ : Ceiling}.

(** MRead's [I_INIT_K] on the instance: inflateInit2 allocates the state block only. *)
Theorem i_init2_k_rs : forall X F FS, mspec (own_k X F FS) gm_i_init2
  (fun r => match r with
            | inl i => fun s mo => own_k (iblk gm_iblocks i ++ X) F FS s mo /\ isinv i
            | inr _ => own_k X F FS
            end).
Proof.
  intros X F FS. unfold gm_i_init2, IInstance.gi_init2_of.
  eapply mspec_bind; [apply g_malloc_spec_k; unfold IInstance.GI_STATE_SIZE; lia|].
  intros [p|]; apply mspec_ret; intros s mo H; [split; [exact H| exact I] | exact H].
Qed.

(** MRead's [I_END_K] on the instance: inflateEnd frees the state block. *)
Theorem i_end_k_rs : forall X F FS i, isinv i ->
  mspec (own_k (iblk gm_iblocks i ++ X) F FS) (gm_i_end i) (fun _ => own_k X F FS).
Proof.
  intros X F FS i _. unfold gm_i_end, IInstance.gi_end_of.
  eapply mspec_seq; [apply (g_free_spec_k X i F FS)|]. intros _. apply mspec_ret. intros s mo H. exact H.
Qed.

End InstK.
