(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState StrError GzErrorS GzReadM GzReadFuel.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadArmS GzRdArmsS GzGetsArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ZArmsGenS ZArmsGenS48 ZArmsModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import KeepGzS2 KeepGzS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudConcS BlkConcS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma KR_gz39 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 39%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 39%N) with (@GzReadArmS.op_gz_read PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzReadArmS.op_gz_read. kr_gzx.
Qed.

Lemma KR_gz40 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 40%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 40%N)
    with (@GzRdArmsS.op_gz_fread PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
            (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
            (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
  unfold GzRdArmsS.op_gz_fread. kr_gzx.
Qed.

Lemma KR_gz41 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 41%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 41%N)
    with (@GzRdArmsS.op_gz_getc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
            (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
            (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
  unfold GzRdArmsS.op_gz_getc. kr_gzx.
Qed.

Lemma KR_gz42 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 42%N).
Proof.
  intros sc.
  change (ZArmsModelS.ZSTEPS sc 42%N)
    with (@GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m (@GzErrorS.gz_error_h)
            (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
            (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G)).
  unfold GzRdArmsS.op_gz_ungetc. kr_gzx.
Qed.

Lemma KR_gz43 : forall sc : Z, KR (ZArmsModelS.ZSTEPS sc 43%N).
Proof.
  intros sc. change (ZArmsModelS.ZSTEPS sc 43%N) with (@GzGetsArmS.op_gz_gets PState bptr raw_malloc raw_free ps_so set_so_ps).
  unfold GzGetsArmS.op_gz_gets. kr_gzx.
Qed.

Lemma KR_rdS : forall (sc : Z) (k : N), (39 <= k <= 43)%N -> KR (ZArmsModelS.ZSTEPS sc k).
Proof.
  intros sc k Hk.
  assert (E : k = 39%N \/ k = 40%N \/ k = 41%N \/ k = 42%N \/ k = 43%N) by lia.
  destruct E as [E|[E|[E|[E|E]]]]; subst k;
    [exact (KR_gz39 sc) | exact (KR_gz40 sc) | exact (KR_gz41 sc) | exact (KR_gz42 sc) | exact (KR_gz43 sc)].
Qed.

 
Theorem bud_keep_rdS : forall (sc : Z) zsd zsi zsg zsf (k : N), (39 <= k <= 43)%N ->
  BudLift.bud_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ BD.
  apply tall_of_KRS; [| exact BD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf k ltac:(lia) (KR_rdS sc k Hk)).
Qed.

Theorem blk_keep_rdS : forall (sc : Z) zsd zsi zsg zsf (k : N), (39 <= k <= 43)%N ->
  BlkLift.blk_keep (ZArmsModelS.ZSTEPS sc) ZArmsModelS.ZKD ZArmsModelS.ZKI ZArmsModelS.ZKG zsd zsi zsg zsf (fun _ => True) k.
Proof.
  intros sc zsd zsi zsg zsf k Hk d s B _ _ _ _ KD.
  apply tall_of_KR_blkS; [| exact KD].
  exact (KR_step_ge28S sc zsd zsi zsg zsf k ltac:(lia) (KR_rdS sc k Hk)).
Qed.
