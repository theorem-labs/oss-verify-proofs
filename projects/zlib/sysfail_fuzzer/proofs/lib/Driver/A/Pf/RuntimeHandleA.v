(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA RuntimeInsertionA RuntimeInsertionProofA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.

Theorem insert_handle {rc : runConstT} (resv : list (Z * Z)) (close_stack : Z) :
  RuntimeInsertionA.hins_siteA_stmt DriverRuntimeKitA.kit (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    LibRepFullA.librepFullA LibRepA.hpA AInstanceFSA.AI_SA close_stack resv.
Proof.
  apply RuntimeInsertionProofA.hins_siteA_gen.
  all: first [exact (LibRepA.ll_hp_noneA _ _ LibRepFullA.lib_lawsA_full)
             |exact (LibRepA.ll_hp_someA _ _ LibRepFullA.lib_lawsA_full)
             |exact DriverDispatchA.exit_kit_keep
             |CoreCallsA.operation_frame |CoreCallsA.operation_cell].
Qed.
