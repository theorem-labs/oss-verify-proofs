(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateReset Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U ZdRdiRkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdReset2A4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateReset Require KeepCombined.

Section Link.
Context {rc : runConstT}.

Definition image := DeflateReset.Combined.image.
Theorem verified m : DeflateReset.Spec.contract m (image m).
Proof.
  apply (DeflateReset.Combined.lift m). destruct m.
  - exact (ZdReset2A4.deflateReset_stmtA_ok ZdRows14U.deq_reset14_core ZdRdiRkU.rdi_reset).
  - exact (KeepCombined.deflateResetKeep_stmtA_ok ZdRows14U.deq_resetkeep14_tl ZdRdiRkU.rdi_resetkeep).
Qed.

Definition lower m := DeflateReset.Combined.lower m (verified m).
Definition reset := lower DeflateReset.Spec.Clear.
Definition keep := lower DeflateReset.Spec.Keep.
End Link.
