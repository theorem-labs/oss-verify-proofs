(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState StrError GzErrorS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import KeepGzS2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudConcS BlkConcS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import KeepGzS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma KR_gz33 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 33%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 33%N) with (@SysArmsS.op_fd_open PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold SysArmsS.op_fd_open. kr_gzx.
Qed.

 
Definition bud_gz20S (k : N) : bool :=
  match k with
  | 28%N | 29%N | 30%N | 31%N | 32%N | 33%N | 34%N | 35%N | 36%N | 37%N | 38%N
  | 45%N | 46%N | 47%N | 52%N | 53%N | 54%N | 56%N | 57%N | 58%N => true
  | _ => false
  end.

Lemma bud_gz20S_ge28 : forall k, bud_gz20S k = true -> (28 <= k)%N.
Proof. intros k Hk. destruct k as [|p]; [discriminate Hk|]. repeat (destruct p as [p|p|]; try discriminate Hk); lia. Qed.

Lemma KR_gz20S : forall (sc : Z) (k : N), bud_gz20S k = true -> KR (ZArmsModelS.ZSTEPS sc k).
Proof.
  intros sc k Hk. destruct (N.eq_dec k 33%N) as [E|NE].
  - subst k. exact (KR_gz33 sc).
  - apply KR_gzS. destruct k as [|p]; [discriminate Hk|].
    repeat (destruct p as [p|p|]; try discriminate Hk); first [reflexivity | exfalso; apply NE; reflexivity].
Qed.

 
Theorem bud_keep_gz20S : forall (sc : Z) zsd zsi zsg zsf (k : N), bud_gz20S k = true ->
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ BD.
  apply tall_of_KRS; [| exact BD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf k (bud_gz20S_ge28 k Hk) (KR_gz20S sc k Hk)).
Qed.

Theorem blk_keep_gz20S : forall (sc : Z) zsd zsi zsg zsf (k : N), bud_gz20S k = true ->
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ _ KD.
  apply tall_of_KR_blkS; [| exact KD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf k (bud_gz20S_ge28 k Hk) (KR_gz20S sc k Hk)).
Qed.
