(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Malloc Stdio PState StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzWrite_m GzErrorS StrError GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLiftSRT ZArmsFactsR GzWrReqs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Ltac pctxW := pose proof RXP_get as HXget; pose proof RXP_set as HXset; pose proof RXP_perm as HXperm;
  pose proof sub1 as Hsub; pose proof same1 as Hsame; pose proof io1 as Hio;
  pose proof malloc_pairC as HM; pose proof CL_P as CL; pose proof free_pair as HF; pose proof RSimD.Lz_req as HLz.

 
Ltac atomW := idtac;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (ZHooksS.zliftS _ _ _ _) (ZHooksS.zliftS _ _ _ _) _ =>
      refine (ZLiftSRT.zliftS_RPT _ _ _ _ _);
      first [ eapply GzWrReqs.gzwrite_reqs0S | eapply GzWrReqs.gzfwrite_reqs0S | eapply GzWrReqs.gzputs_reqs0S ]
  | |- RSDat _ _ _ _ _ _ _ (ZArmsD.stageD _ _) (ZArmsD.stageD _ _) _ => eapply ZArmsFactsR.stageD_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (GzWriteArmS.gzw_hstore _ _ _ _) (GzWriteArmS.gzw_hstore _ _ _ _) _ =>
      unfold GzWriteArmS.gzw_hstore; gropen
  | |- RSDat _ _ _ _ _ _ _ (GzPutArmsS.gz_hstore _ _ _ _) (GzPutArmsS.gz_hstore _ _ _ _) _ =>
      unfold GzPutArmsS.gz_hstore; gropen
  | |- _ => gratom_prim
  end.

 
Theorem armP_44 : forall sc_io_addr,
  RSDPo (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr)
        (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr).
Proof.
  intros sc E w _. pctxW. unfold GzWriteArmS.op_gz_write, GzWriteArmS.gzw_of. grchain_with atomW.
Qed.

 
Theorem armP_45 : forall sc_io_addr,
  RSDPo (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr)
        (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr).
Proof.
  intros sc E w _. pctxW. unfold GzPutArmsS.op_gz_fwrite, GzPutArmsS.gz_of. grchain_with atomW.
Qed.

 
Theorem armP_47 :
  RSDPo (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps)
        (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros E w _. pctxW. unfold GzPutArmsS.op_gz_puts, GzPutArmsS.gz_of. grchain_with atomW.
Qed.
