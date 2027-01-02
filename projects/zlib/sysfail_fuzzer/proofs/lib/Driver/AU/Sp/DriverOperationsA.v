(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU LocPin0InstSAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require OperationBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA.

Definition operation {rc : runConstT} (resv : list (Z * Z)) (op : N) : Prop :=
  ArmStmtSAU.arm_stmtSAUx resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA
    AInstanceFSAU.AI_SA DriverRuntimeKitA.kit op.

Lemma from_original {rc : runConstT} resv op :
  OperationBindAU.operation resv op -> operation resv op.
Proof.
  unfold operation, OperationBindAU.operation, ArmStmtSAU.arm_stmtSAUx.
  intros arm. intros. eapply arm; first [eassumption | apply DriverRuntimeKitA.original; eassumption].
Qed.
