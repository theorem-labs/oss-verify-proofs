(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdSetDictA15.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateSetDictionary Require Spec Combined.

Section Link.
Context {rc : runConstT}.

Definition image := DeflateSetDictionary.Combined.image.
Definition verified : DeflateSetDictionary.Spec.contract image :=
  DeflateSetDictionary.Combined.lift ZdSetDictA15.deflateSetDictionary_stmtA_okA.
Definition lower :=
  DeflateSetDictionary.Combined.lower verified.
End Link.
