(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU ZdDeqSmallU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLiftU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U.

Section Link.
Context {rc : runConstT}.
Variable laws : ZdRdiStmtU.rdi_apisU.

Definition image := Update.Ubsan.image ZdRepU.srep_def.
Definition verified : Update.Spec.contract image :=
  Update.Ubsan.lift ZdRepU.srep_def
    (ZdLiftU.deflateSetHeader_stmtU_r11 laws ZdDeqSmallU.deq_setheader_ok)
    (ZdLiftU.deflatePrime_stmtU_r11 laws ZdRows14U.deq_prime14_ok)
    (ZdLiftU.deflateTune_stmtU_r11 laws ZdDeqSmallU.deq_tune_ok).

Definition header := Update.Ubsan.header ZdRepU.srep_def verified.
Definition prime := Update.Ubsan.prime ZdRepU.srep_def verified.
Definition tune := Update.Ubsan.tune ZdRepU.srep_def verified.
End Link.
