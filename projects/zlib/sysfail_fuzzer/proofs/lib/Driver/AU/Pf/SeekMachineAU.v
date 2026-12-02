(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sys_lseek ArmStmtSAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU RewindSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AInstanceIshzSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU GzLocpinXsysTopAU GzCloseRInstAU RewindNativeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.

Import ListNotations.
Local Open Scope Z_scope.

Ltac region := rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SeekNativeAU SeekErrorAU SeekJumpAU.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCloseCallee2SAU GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzFreeInstAU GzErrNullAU RewindMachineAU.
Section Clear.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA
    GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_RATPA AciLocaleSAU.LOCP_SAU RtCellsA.rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  Theorem seek64 : base (@RewindSpecAU.gzseek64_spec_sAU_stmt rc) resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA (SeekNativeAU.GZSEEK64_STACK_SAU (80+ABase.AFREE_STACK)).
  Proof.
    apply SeekNativeAU.gzseek64_spec_sAU with (aclientS:=GzCallInstSAU.gzc_aclientA AI).
    1-39: RewindMachineAU.runtime.
    - RewindMachineAU.trace.
    - apply (GzCallInstSAU.gzc_aheap_posA AI AciLocaleSAU.LOCP_SAU);vm_compute;split;discriminate.
    - apply GzCallInstSAU.gzc_sys_pushA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_errno_pushA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_apres_clientA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_apres_shiftA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_aclient_stkshA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_xsys_off_stkshA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_locale_wrA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_locpin_frameA; vm_compute;repeat split;discriminate.
    - apply GzCallInstSAU.gzc_aheap_off_shadowA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_aclient_aboveA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_xsys_belowA; RewindMachineAU.law.
    - apply SeekErrorAU.error. vm_compute;discriminate.
    - vm_compute;reflexivity.
    - vm_compute;reflexivity.
    - apply GzCallInstSAU.gzc_aclient_heapA; RewindMachineAU.law.
    - apply GzCallInstSAU.gzc_aheap_off_xsysA; RewindMachineAU.law.
  Qed.
  Theorem seek : base (@RewindSpecAU.gzseek_spec_sAU_stmt rc) resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA (SeekNativeAU.GZSEEK64_STACK_SAU (80+ABase.AFREE_STACK)).
  Proof. apply SeekJumpAU.gzseek_of_gzseek64AU,seek64. Qed.
End Clear.
