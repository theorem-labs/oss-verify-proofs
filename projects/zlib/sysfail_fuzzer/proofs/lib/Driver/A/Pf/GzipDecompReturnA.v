(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompExitA.
Module C := GzCallInstSA.
Module Exit := GzipDecompExitA.
Local Notation AI := AInstanceFSA.AI_SA.
Definition finish {rc:runConstT} (resv:list (Z*Z)) :=
  @Exit.dexitA rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv) (C.gzc_aclientA AI)
    C.gzc_sys_pre_lawA (C.gzc_aheap_below_lawA AI) (C.gzc_apres_clientA AI) (C.gzc_aheap_wrA AI)
    (C.gzc_apres_wr_lawA AI) (C.gzc_rauxv_wrA AI) (C.gzc_sched_wrA AI) (C.gzc_rt_wrA AI) (C.gzc_glob_wrA AI)
    (C.gzc_stksh_wrA AI) (C.gzc_sys_wrA AI) (C.gzc_errno_wrA AI) (C.gzc_apres_transA AI) (C.gzc_apres_shiftA AI)
    (C.gzc_aclient_stkshA AI) C.gzc_xsys_off_stkshA.
