(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdSetDictA15.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateSetDictionary Require Spec Asan.

Section Link.
Context {rc : runConstT}.

Definition image := DeflateSetDictionary.Asan.image.
Definition verified : DeflateSetDictionary.Spec.contract image :=
  DeflateSetDictionary.Asan.lift ZdSetDictA15.deflateSetDictionary_stmtA_okA.
Definition lower :=
  DeflateSetDictionary.Asan.lower verified.
End Link.
