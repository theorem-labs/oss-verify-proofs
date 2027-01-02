(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg ArmStmtS kill_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require ProgExit MainCode HaltsExit PrintfNoExit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require AssembleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top Require Import AsmBindP.
Open Scope Z_scope.

Section HaltsNc.
  Hypothesis H_ARMS : forall (rc : runConstT) k, (k < 59)%N -> k <> 27%N ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP k.
  Hypothesis H_ARM27 : forall (rc : runConstT),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ArmStmtS.arm_stmtSxB ZS KD KI KG SD SI SG SF LIBP HPP 27%N.
  Hypothesis H_KILL : forall (rc : runConstT), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.kill_stmtS.KILL_S_stmt KD KI KG LIBP HPP.

   
  Theorem plain_halts_nc_P : forall lim, 2^31 <= lim ->
    forall en inp, valid_entry (mkImage OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS
                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.p_init_pc
                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.p_phdrs) en inp ->
      valid_input inp ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.MainCode.counting_requested_fs (in_fs inp) (in_cwd inp) (in_argv inp) ->
      must_exit_in_scfg forced_only_cfg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.ProgExit.S3
        (mkImage OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.psegsS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.p_init_pc
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.DPSImg.p_phdrs) lim en inp.
  Proof.
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.HaltsExit.plain_halts_exit ZS KD KI KG SD SI SG SF
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.PrintfNoExit.ARM_NOEXIT_fin SCP)
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AssembleP.plain_impl_P H_ARMS H_ARM27 H_KILL)
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Top.AssembleP.asm_mok_P).
  Qed.
End HaltsNc.
