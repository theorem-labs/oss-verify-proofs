(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGenS ZArmsGenS48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import VmNoExit NoExitDrv SpineNoExit ArmNoExit SysArmNoExit.
Open Scope Z_scope.

 
Lemma nx_op48 :
  VmNoExit.noexitD (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.PState OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.bptr
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.raw_malloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.raw_free
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.ps_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.set_so_ps).
Proof. unfold GzPrintfArmS.op_gz_printf, GzPrintfArmS.gz_hstore. cbv zeta. nxI. Qed.

 
Theorem ARM_NOEXIT_fin : forall sc : Z,
  VmNoExit.ARM_NOEXIT_lawS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin sc)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_defP
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_infP
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gzP.
Proof. intros sc. exact (SysArmNoExit.ARM_NOEXIT_instP _ sc nx_op48). Qed.
