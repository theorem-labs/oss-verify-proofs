(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflPremA GlobRelroHeapA.
Local Open Scope Z_scope.

Section GzDcfgLawA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Lemma gza_dcfg_okA : forall L RNG s LBs m,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG s LBs m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.DeflPremA.dcfg_okA m.
  Proof.
    intros L RNG s LBs m H. split.
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_relro AI L RNG s LBs m H).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobRelroHeapA.cfg_shz_heapA AI L RNG s LBs m H).
  Qed.
End GzDcfgLawA.
