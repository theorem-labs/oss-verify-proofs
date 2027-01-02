(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdGetDictA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateDictionary Require Spec Asan.

Section Link.
Context {rc : runConstT}.

Definition image := DeflateDictionary.Asan.image.
Definition verified : DeflateDictionary.Spec.contract image :=
  DeflateDictionary.Asan.lift ZdGetDictA2.deflateGetDictionary_stmtA_ok.
Definition lower :=
  DeflateDictionary.Asan.lower verified.
End Link.
