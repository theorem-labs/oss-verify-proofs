(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdSetDictU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateSetDictionary Require Spec Ubsan.

Section Link.
Context {rc : runConstT}.

Definition image := DeflateSetDictionary.Ubsan.image ZdRepU.srep_def.
Definition verified room checksum laws : DeflateSetDictionary.Spec.contract image :=
  DeflateSetDictionary.Ubsan.lift ZdRepU.srep_def (ZdSetDictU.deflateSetDictionary_stmtU_ok room checksum laws).
Definition lower room checksum laws :=
  DeflateSetDictionary.Ubsan.lower ZdRepU.srep_def (verified room checksum laws).
End Link.
