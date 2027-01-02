(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require Spec.

Definition remaining (s : ZArmsGen.ib_inst) : Z :=
  if fst s then 0%Z else zlength (snd s).
Definition model := Spec.model ZArmsGen.ib_in ZArmsGen.ib_out remaining.
Definition contract := Spec.contract ZArmsGen.ib_in ZArmsGen.ib_out remaining.
Definition call := Spec.call ZArmsGen.ib_in ZArmsGen.ib_out remaining.
Definition agree {B : Type} := @Spec.agree _ _ ZArmsGen.ib_in ZArmsGen.ib_out remaining B.
