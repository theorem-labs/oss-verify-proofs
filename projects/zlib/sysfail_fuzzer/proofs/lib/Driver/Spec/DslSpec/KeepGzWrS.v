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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import KeepGzS2 KeepGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudConcS BlkConcS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Ltac kr_gzw :=
  repeat (first [ lazymatch goal with
                  | |- KR (GzWriteArmS.gzw_hstore _ _ _ _) => apply KR_hstore_nondef; intros ? ?; discriminate
                  end
                | progress kr_gzx ]).

Lemma KR_gz44 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 44%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 44%N)
    with (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc).
  unfold GzWriteArmS.op_gz_write. kr_gzw.
Qed.

 
Theorem bud_keep_44S : forall (sc : Z) zsd zsi zsg zsf,
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 44%N.
Proof.
  intros sc zsd zsi zsg zsf d s B _ _ _ BD.
  apply tall_of_KRS; [| exact BD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf 44%N ltac:(lia) (KR_gz44 sc)).
Qed.

Theorem blk_keep_44S : forall (sc : Z) zsd zsi zsg zsf,
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) 44%N.
Proof.
  intros sc zsd zsi zsg zsf d s B _ _ _ _ KD.
  apply tall_of_KR_blkS; [| exact KD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf 44%N ltac:(lia) (KR_gz44 sc)).
Qed.
