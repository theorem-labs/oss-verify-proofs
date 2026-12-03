(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfOuterDepthAU GzipPrintfDispatchAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module C := GzCallInstSAU.

Definition post {rc : runConstT} F FB R d m la lib pv g k n width ptr :=
  GzVprintfSAU.gzv_postA (AMalloc_iface.AHEAP AInstanceFSAU.AI_SA) (C.gzc_apresA AInstanceFSAU.AI_SA)
    C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
    C.gzc_rt_cellsA C.gzc_glob_shzA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA
    GzipPrintfOuterDepthAU.depth (wz (GzipPrintfDispatchAU.return_address (Z.to_N k))) (wz (ac_s1 F))
    (wz (ac_gp F)) (wz RATP_A) (wz (ac_sp F)) (wz (ac_s1 F)) (wz FB) (wz (shadow_of FB)) (wz FB)
    (wz k) (wz pv) (wz width) (wz (FB+128)) (wz n) (wz ptr) (wz (V_A F))
    (ac_L F) (ac_lb F ++ la) lib (ac_fk (arm_ctxA F FB)) (ac_lo F) (ac_ab F) pv m R g d.
