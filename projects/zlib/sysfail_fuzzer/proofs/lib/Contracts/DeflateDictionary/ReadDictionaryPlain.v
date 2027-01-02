(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP ZdLiftP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateDictionary Require Spec Plain.

Section Link.
Context {rc : runConstT}.

Definition image := DeflateDictionary.Plain.image ZdRepP.srep_def.
Definition verified : DeflateDictionary.Spec.contract image :=
  DeflateDictionary.Plain.lift ZdRepP.srep_def (ZdLiftP.deflateGetDictionary_stmtP_r11 ZdDeqSmallU.deq_getdict_ok).
Definition lower :=
  DeflateDictionary.Plain.lower ZdRepP.srep_def verified.
End Link.
