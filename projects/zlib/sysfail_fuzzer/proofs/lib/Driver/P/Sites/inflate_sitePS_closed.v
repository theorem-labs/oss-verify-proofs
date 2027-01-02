(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require PushPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require SyncZsT TSyncT HReadT HdNewT LibRepCurInf_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require inflate_sitePS inflate_sitePS_proof.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section InflSiteClosed.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  Hypothesis CNT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurInf_r2.LibRepCur_inf_cnt_r2_stmt librep hp.
  Hypothesis SYNC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SyncZsT.SLOTSYNC_ZS_T librep
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf trep tfp hfp.
  Hypothesis TSYNC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.TSyncT.TSYNC_T trep tfp
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtHrepP.hrep.
  Hypothesis HREAD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HReadT.HREAD_T trep tfp hfp
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtHrepP.hrep.
  Hypothesis TFP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.TREP_FP_T trep tfp.

  Theorem inflate_sitePS_closed :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflate_sitePS.inflate_sitePS_stmt librep hp
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf trep tfp hfp.
  Proof using CNT SYNC TSYNC HREAD TFP.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.inflate_sitePS_proof.inflate_sitePS_proof librep hp
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi.ZiRepP.srep_inf trep tfp hfp
             PushPlain.lower CNT SYNC TSYNC HREAD TFP).
  Qed.
End InflSiteClosed.
