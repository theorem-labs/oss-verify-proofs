(* SPDX-License-Identifier: MIT *)
(** * GzM.MUniqIW — the instance's inflateInit2 from the warm heap

    MUniqA's [u_iinit_w] at the instance's inflateInit2 (GzI/IInstance's [gi_init2_of] over GzSt's [g_malloc], which
    GzInst/GzModels' [gm_i_init2] is) and its one block ([IInstance.iblocks]): from a warm state with room, the state
    block comes from the warm heap ([u_malloc_w_all]), so inflateInit2 answers [inl] and the heap is warm with the
    block's slot added, fresh.  With the inflate blocks' bound this discharges DRV's [U_IINIT_W] and
    [IB_LEN] at the instance. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHandle MOkP MOkPP MUniqA MUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW Require Import MWarm.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section IW.
Context {CE__ : Ceiling}.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

Lemma u_iinit_w_inst : u_iinit_w (@IInstance.iblocks gptr) (IInstance.gi_init2_of g_malloc) ns.
Proof.
  intros S s0 W N HL. unfold IInstance.gi_init2_of.
  eapply ospecP_bind;
    [apply (u_malloc_w_all ns S s0 IInstance.GI_STATE_SIZE W); [unfold WARM_L; lia| unfold IInstance.GI_STATE_SIZE, WARM_N; lia]|].
  intros r. apply ospecP_pointwise. intros s mo (p & -> & Ni & Wp). apply ospecP_ret. intros s' mo' [-> ->].
  exists p. split; [reflexivity|].
  cbn [iblk IInstance.iblocks map app ablk fst]. split; [constructor; assumption| exact Wp].
Qed.

Lemma ib_len_inst : forall i : gptr, (length (IInstance.iblocks i) <= 5)%nat.
Proof. intros i. cbn. lia. Qed.

End IW.
