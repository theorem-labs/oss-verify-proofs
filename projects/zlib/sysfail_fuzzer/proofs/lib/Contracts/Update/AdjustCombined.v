(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdSetHeaderA3 ZdPrimeA5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdTuneA3.

Section Link.
Context {rc : runConstT}.

Definition image := Update.Combined.image.
Definition verified : Update.Spec.contract image :=
  Update.Combined.lift
    (ZdSetHeaderA3.deflateSetHeader_stmtA_ok ZdRdiPostU.rdi_sethdr)
    ZdPrimeA5.deflatePrime_stmtA_closed
    ZdTuneA3.deflateTune_stmtA_ok.

Definition header := Update.Combined.header verified.
Definition prime := Update.Combined.prime verified.
Definition tune := Update.Combined.tune verified.
End Link.
