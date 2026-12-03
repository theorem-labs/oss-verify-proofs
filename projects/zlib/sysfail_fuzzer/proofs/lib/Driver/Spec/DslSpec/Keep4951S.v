(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState StrError GzErrorS GzqS GzSeekM GzFlushM.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import KeepGzS2 KeepGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudConcS BlkConcS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma KR_gz49 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 49%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 49%N) with (@ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold ArmsGz4951S.op_gz_flush. kr_gzx.
Qed.

Lemma KR_gz50 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 50%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 50%N) with (@ArmsGz4951S.op_gz_seek PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold ArmsGz4951S.op_gz_seek. kr_gzx.
Qed.

Lemma KR_gz51 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 51%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 51%N) with (@ArmsGz4951S.op_gz_rewind PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold ArmsGz4951S.op_gz_rewind. kr_gzx.
Qed.

Lemma KR_4951S : forall (sc : Z) (k : N), (49 <= k <= 51)%N -> KR (ZArmsModelS.ZSTEPS sc k).
Proof.
  intros sc k Hk.
  assert (E : k = 49%N \/ k = 50%N \/ k = 51%N) by lia.
  destruct E as [E|[E|E]]; subst k; [exact (KR_gz49 sc) | exact (KR_gz50 sc) | exact (KR_gz51 sc)].
Qed.

 
Theorem bud_keep_4951S : forall (sc : Z) zsd zsi zsg zsf (k : N), (49 <= k <= 51)%N ->
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ BD.
  apply tall_of_KRS; [| exact BD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf k ltac:(lia) (KR_4951S sc k Hk)).
Qed.

Theorem blk_keep_4951S : forall (sc : Z) zsd zsi zsg zsf (k : N), (49 <= k <= 51)%N ->
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ _ KD.
  apply tall_of_KR_blkS; [| exact KD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf k ltac:(lia) (KR_4951S sc k Hk)).
Qed.

 
Theorem bud_keep_49S : forall (sc : Z) zsd zsi zsg zsf,
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 49%N.
Proof. intros sc zsd zsi zsg zsf. apply bud_keep_4951S. lia. Qed.

Theorem bud_keep_50S : forall (sc : Z) zsd zsi zsg zsf,
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 50%N.
Proof. intros sc zsd zsi zsg zsf. apply bud_keep_4951S. lia. Qed.

Theorem bud_keep_51S : forall (sc : Z) zsd zsi zsg zsf,
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 51%N.
Proof. intros sc zsd zsi zsg zsf. apply bud_keep_4951S. lia. Qed.

Theorem blk_keep_49S : forall (sc : Z) zsd zsi zsg zsf,
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 49%N.
Proof. intros sc zsd zsi zsg zsf. apply blk_keep_4951S. lia. Qed.

Theorem blk_keep_50S : forall (sc : Z) zsd zsi zsg zsf,
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 50%N.
Proof. intros sc zsd zsi zsg zsf. apply blk_keep_4951S. lia. Qed.

Theorem blk_keep_51S : forall (sc : Z) zsd zsi zsg zsf,
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 51%N.
Proof. intros sc zsd zsi zsg zsf. apply blk_keep_4951S. lia. Qed.
