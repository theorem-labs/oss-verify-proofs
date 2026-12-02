(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS ArmsGzqS GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Ltac kr_gz_step :=
  lazymatch goal with
  | |- KR (ZHooksS.zliftS _ _ _ _) => apply KH_KR, KH_zliftS
  | |- KR (DslPrimD.modify _) => unfold DslPrimD.modify
  | |- KR (modifyD _) =>
      try unfold DslZlibS.forget_slot; apply KR_modify_set; intros ? ? ? ?E; cbn in E; discriminate E
  | |- KR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore _ _ _ _) =>
      first [apply KR_hstore_nondef; intros ? ?; discriminate
            | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore]
  | _ => kr_step
  end.
Ltac kr_gz := repeat kr_gz_step.

Lemma KR_gz45 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 45%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 45%N)
    with (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc).
  unfold GzPutArmsS.op_gz_fwrite, GzPutArmsS.gz_of, GzPutArmsS.gz_hstore. kr_gz.
Qed.

Lemma KR_gz46 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 46%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 46%N) with (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzPutArmsS.op_gz_putc, GzPutArmsS.gz_of, GzPutArmsS.gz_hstore. kr_gz.
Qed.

Lemma KR_gz47 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 47%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 47%N) with (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzPutArmsS.op_gz_puts, GzPutArmsS.gz_of, GzPutArmsS.gz_hstore. kr_gz.
Qed.

Lemma KR_gz52 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 52%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 52%N) with (@ArmsGzqS.op_gz_tell PState bptr ps_so set_so_ps).
  unfold ArmsGzqS.op_gz_tell, ArmsGzqS.gzq_handle. kr_gz.
Qed.

Lemma KR_gz53 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 53%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 53%N) with (@ArmsGzqS.op_gz_offset PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold ArmsGzqS.op_gz_offset, ArmsGzqS.gzq_handle. kr_gz.
Qed.

Lemma KR_gz54 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 54%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 54%N) with (@ArmsGzqS.op_gz_eof PState bptr ps_so set_so_ps).
  unfold ArmsGzqS.op_gz_eof, ArmsGzqS.gzq_handle. kr_gz.
Qed.

Lemma KR_gz56 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 56%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 56%N) with (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold ArmsGzqS.op_gz_clearerr, ArmsGzqS.gzq_handle. kr_gz.
Qed.

Lemma KR_gz57 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 57%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 57%N) with (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps).
  unfold ArmsGzqS.op_gz_error, ArmsGzqS.gzq_handle. kr_gz.
Qed.

Lemma KR_gz58 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 58%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 58%N) with (@GzCloseArmS.op_gz_close PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzCloseArmS.op_gz_close, GzCloseArmS.gzc_call. kr_gz.
Qed.
