(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StdioFilesA.
Import ListNotations.
Open Scope Z_scope.

Definition got_std_lawA : Prop :=
  forall m : word -> option byte,
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI ->
       m (Mem.wa i) = None) ->
    rw_cells psegsAUS m ArmStmtSAU.A_GOT_STDOUT [C8 (Z_to_bv 64 ArmStmtSAU.A_STDOUT_CONST)].
Definition stdc_lawA : Prop :=
  forall m : word -> option byte,
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI ->
       m (Mem.wa i) = None) ->
    rw_cells psegsAUS m ArmStmtSAU.A_STDOUT_CONST [C8 (Z_to_bv 64 StdioFilesA.RSTDOUT)].
