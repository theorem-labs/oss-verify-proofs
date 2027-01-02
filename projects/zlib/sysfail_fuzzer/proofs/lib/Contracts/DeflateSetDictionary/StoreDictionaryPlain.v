(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdSetDictP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateSetDictionary Require Spec Plain.

Section Link.
Context {rc : runConstT}.

Definition image := DeflateSetDictionary.Plain.image ZdRepP.srep_def.
Definition verified checksum laws : DeflateSetDictionary.Spec.contract image :=
  DeflateSetDictionary.Plain.lift ZdRepP.srep_def (ZdSetDictP.deflateSetDictionary_stmtP_ok checksum laws).
Definition lower checksum laws :=
  DeflateSetDictionary.Plain.lower ZdRepP.srep_def (verified checksum laws).
End Link.
