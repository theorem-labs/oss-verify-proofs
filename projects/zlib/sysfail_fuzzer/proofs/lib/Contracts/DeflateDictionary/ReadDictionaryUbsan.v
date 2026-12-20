(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLiftU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateDictionary Require Spec Ubsan.

Section Link.
Context {rc : runConstT}.

Definition image := DeflateDictionary.Ubsan.image ZdRepU.srep_def.
Definition verified : DeflateDictionary.Spec.contract image :=
  DeflateDictionary.Ubsan.lift ZdRepU.srep_def (ZdLiftU.deflateGetDictionary_stmtU_r11 ZdDeqSmallU.deq_getdict_ok).
Definition lower :=
  DeflateDictionary.Ubsan.lower ZdRepU.srep_def verified.
End Link.
