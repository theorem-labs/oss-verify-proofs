(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.

Section ZA. Context {rc : runConstT}.
Variable RESV : list (BinNums.Z * BinNums.Z).
Definition runD_zlibA :=
  @runD_zlib PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr (amallocD RESV) afreeD psa_so set_so_psa.
Definition zlib_targetDA :=
  @zlib_targetD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr (amallocD RESV) psa_so set_so_psa.
End ZA.
