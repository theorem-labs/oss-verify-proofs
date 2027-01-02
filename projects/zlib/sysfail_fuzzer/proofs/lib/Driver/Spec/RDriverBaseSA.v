(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
Open Scope Z_scope.

 
Definition errno0_ok (e : word) : Prop := e = Z_to_bv 64 0 \/ 1 <= bv_unsigned e <= 4095.

Section TGTE. Context {rc : runConstT}.
Variable RESV : list (BinNums.Z * BinNums.Z).
 
Definition TGT_eSA :=
  @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa.
End TGTE.
