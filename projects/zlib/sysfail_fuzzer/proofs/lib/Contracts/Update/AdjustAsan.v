(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Update Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdSetHeaderA3 ZdPrimeA5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiPostU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U ZdRdiPostTPU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateTune_calleeSA.

Section Link.
Context {rc : runConstT}.

Definition image := Update.Asan.image.
Definition verified : Update.Spec.contract image :=
  Update.Asan.lift
    (ZdSetHeaderA3.deflateSetHeader_stmtA_ok ZdRdiPostU.rdi_sethdr)
    (ZdPrimeA5.deflatePrime_stmtA_ok ZdRows14U.deq_prime14_core ZdRows14U.RS_prime14 ZdRdiPostTPU.rdi_prime)
    deflateTune_calleeSA.deflateTune_calleeSA_ok.

Definition header := Update.Asan.header verified.
Definition prime := Update.Asan.prime verified.
Definition tune := Update.Asan.tune verified.
End Link.
