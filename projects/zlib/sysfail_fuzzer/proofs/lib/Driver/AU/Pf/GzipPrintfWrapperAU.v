(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats GzPrintf_m ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzRepsCAU ArmStmtSAU
  TrampSysStmt2SAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipPrintfFixedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfInnerSpecAU GzipRuntimePinAU.
Local Open Scope Z_scope.
Module E := GzipPrintfInnerSpecAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module D := GzStackDepthsSA.
Module C := GzCallInstSAU.
Local Notation wz := (Z_to_bv 64).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Section Contract.
  Context {rc : runConstT}.
  Definition fixed resv := GzipPrintfFixedAU.gzprintf_stmtSA
    (AMalloc_iface.AHEAP AInstanceFSAU.AI_SA) (C.gzc_apresA AInstanceFSAU.AI_SA) C.gzc_sched_repA
    C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_sys_fpA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA
    (fun L=>AMalloc_iface.aresv_ok L resv) AciLocaleSAU.LOCP_SAU resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
    GzRhinvCAU.gz_rhinvCA (C.gzc_aclientA AInstanceFSAU.AI_SA) D.DEFL_STACK_SA D.TMALLOC_STACK_SA D.FREE_STACK_SA
    TrampSysStmt2SAU.WRITE_DEPTH_A D.GZERROR_STACK_SA D.MEMSET_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU
    D.ERRNO_STACK_SA (fun _ _=>True) D.GZVACATE_STACK_SA D.AMEMMOVE_STACK_SA D.ICVSN_STACK_SA
    GzipPrintfFormats.format_result (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
  Definition inner resv := forall
  ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn,
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  let post := GzipPrintfInnerSpecAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  I.implMDA R (lift resv (fun hk=>GzPrintf_m.gzvprintf_x hk g (concat ps) r) d) st
    (fun res s R ms=>post res s R ms /\ GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU (ms_mem ms) tp)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gzvprintf) fc None m (seg_rom psegsAUS)).
End Contract.
