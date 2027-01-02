(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require F_tramp_sys_lseek ArmStmtSA GzCallInstSA GzRepsCA GzRepsCKeepA RewindSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GlobalShadowA GzVprintfTopLawsA GzipSysPostA RewindNativeA GzipRuntimeA GzHeapWriteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
Import ListNotations.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzSeekSAK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require RewindMachineA GzSeek64TopAK GzSeek64PfAK GzSeekJmpPfAK.
Section Clear.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation base f := (f (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
    GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
    GzCallInstSA.gzc_RATPA AciLocaleSA.LOCP_SA RtCellsA.rt_cellsA GzCallInstSA.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun L => AMalloc_iface.aresv_ok L resv)).
  Theorem seek64 : base (@GzSeekSAK.gzseek64_spec_sAK_stmt rc) resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzSeek64PfAK.GZSEEK64_STACK_SA.
  Proof.
    apply GzSeek64TopAK.gzseek64_spec_sAK with (aclientS:=GzCallInstSA.gzc_aclientA AI).
    1-39: RewindMachineA.runtime.
    - RewindMachineA.trace.
    - apply (GzCallInstSA.gzc_aheap_posA AI AciLocaleSA.LOCP_SA);vm_compute;split;discriminate.
    - apply GzCallInstSA.gzc_sys_pushA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_errno_pushA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_apres_clientA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_apres_shiftA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_aclient_stkshA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_xsys_off_stkshA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_locale_wrA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_locpin_frameA; vm_compute;repeat split;discriminate.
    - apply GzCallInstSA.gzc_aheap_off_shadowA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_aclient_aboveA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_xsys_belowA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_aclient_heapA; RewindMachineA.law.
    - apply GzCallInstSA.gzc_aheap_off_xsysA; RewindMachineA.law.
  Qed.
  Theorem seek : base (@GzSeekSAK.gzseek_spec_sAK_stmt rc) resv GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzSeek64PfAK.GZSEEK64_STACK_SA.
  Proof. apply GzSeekJmpPfAK.gzseek_of_gzseek64AK,seek64. Qed.
End Clear.
