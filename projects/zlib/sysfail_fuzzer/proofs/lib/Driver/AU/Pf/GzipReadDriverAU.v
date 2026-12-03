(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU DispatchSAU D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverDispatchA DriverRuntimeKitA LibRepA DriverCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadOperationAU GzipReadDispatchOnAU.
Local Open Scope Z_scope.
Module Op := GzipReadOperationAU.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation wz := (Z_to_bv 64).
Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition ready (cases:GzStateS.gzst->Prop) (_:actxA) (_:word)
    (_:word->option byte) d := Op.zero_requests d /\ Op.selected d cases.
Theorem dispatch_on (covered:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj->Prop) (arm:forall d,covered d -> Op.on_input resv d) :
  DriverCallAU.call resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS
    ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI DriverRuntimeKitA.kit (fun _ _ _ d=>covered d) 39%N.
Proof. apply GzipReadDispatchOnAU.dispatch_on;[lia|exact arm]. Qed.
Theorem dispatch cases (native:Op.call resv cases) :
  DriverCallAU.call resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS
    ZSerS.ser_gzS ZSerS.ser_fdS LR HP AI DriverRuntimeKitA.kit (ready cases) 39%N.
Proof.
  eapply dispatch_on. intros d [zero coverage]. exact (Op.operation resv cases native d zero coverage).
Qed.
End Driver.
