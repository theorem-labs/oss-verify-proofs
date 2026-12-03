(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS.
Open Scope Z_scope.

 
Definition z_stepS_fin (sc : Z) :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS.z_stepS_allP
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.PState OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.bptr
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.raw_malloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.raw_free
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.ps_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.set_so_ps)
    sc.

 
Lemma z_stepS_fin_48 : forall sc : Z,
  z_stepS_fin sc 48%N =
  @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPrintfArmS.op_gz_printf
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.PState OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.bptr
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.raw_malloc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.ProgDeps.raw_free
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.ps_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.PState.set_so_ps.
Proof. intros sc. reflexivity. Qed.
