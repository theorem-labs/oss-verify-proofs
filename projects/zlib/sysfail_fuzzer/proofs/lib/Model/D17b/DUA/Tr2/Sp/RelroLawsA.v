(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require StdioFilesA.
Import ListNotations.
Open Scope Z_scope.

Definition got_std_lawA : Prop :=
  forall m : word -> option byte,
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI ->
       m (Mem.wa i) = None) ->
    rw_cells psegs m ArmStmtA.A_GOT_STDOUT [C8 (Z_to_bv 64 ArmStmtA.A_STDOUT_CONST)].
Definition stdc_lawA : Prop :=
  forall m : word -> option byte,
    (forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI ->
       m (Mem.wa i) = None) ->
    rw_cells psegs m ArmStmtA.A_STDOUT_CONST [C8 (Z_to_bv 64 StdioFilesA.RSTDOUT)].
