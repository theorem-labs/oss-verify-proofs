(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdGetDictA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateDictionary Require Spec Combined.

Section Link.
Context {rc : runConstT}.

Definition image := DeflateDictionary.Combined.image.
Definition verified : DeflateDictionary.Spec.contract image :=
  DeflateDictionary.Combined.lift ZdGetDictA2.deflateGetDictionary_stmtA_ok.
Definition lower :=
  DeflateDictionary.Combined.lower verified.
End Link.
