(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require ProgExit MainCode HaltsExit PrintfNoExit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require AsmModelU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Top Require Import AsmBindU.
Open Scope Z_scope.


Theorem ubsan_halts_nc_of_impl :
    ZTopDsl.ubsanD_impl_stmt ZS KD KI KG SD SI SG SF ->
    forall lim, 2^31 <= lim ->
    forall en inp, valid_entry (mkImage OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.usegs
                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.u_init_pc
                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.u_phdrs) en inp ->
      valid_input inp ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.MainCode.counting_requested_fs (in_fs inp) (in_cwd inp) (in_argv inp) ->
      must_exit_in_scfg forced_only_cfg OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.ProgExit.S3
        (mkImage OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.usegs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.u_init_pc
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.u_phdrs) lim en inp.
Proof.
  intro IMPL.
  exact (HaltsExit.ubsan_halts_exit ZS KD KI KG SD SI SG SF
           (PrintfNoExit.ARM_NOEXIT_fin SCU) IMPL AsmModelU.asm_mok_U).
Qed.
