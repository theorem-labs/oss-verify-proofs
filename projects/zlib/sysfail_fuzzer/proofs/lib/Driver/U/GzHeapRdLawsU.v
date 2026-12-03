(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface RMalloc_ifaceP RHeapTailU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzHeapRdLaws.
Import ListNotations.
Open Scope Z_scope.

Section GzHeapRdU.
  Context {rc : runConstT}.

  Lemma gz_rheap_rd_upto8U : @GzHeapRdLaws.GZ_RHEAP_RD_UPTO8 rc psegsUS RMalloc_iface.RHEAP.
  Proof using.
    intros s L m b x H I R. exact (RHeapTailU.RHEAP_rd_upto8 s L m b x H I R).
  Qed.

  Lemma gz_rheap_al16U : GzHeapRdLaws.GZ_RHEAP_AL16 RMalloc_iface.RHEAP.
  Proof using rc.
    intros s L m k H I. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof s L m k H I) as (_ & A16 & _). exact A16.
  Qed.
End GzHeapRdU.
