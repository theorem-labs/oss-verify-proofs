(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateReset Require Spec Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdLiftU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Ck Require CkLibDU.

Section Link.
Context {rc : runConstT}.
Variable laws : ZdRdiStmtU.rdi_apisU.

Definition image := DeflateReset.Ubsan.image ZdRepU.srep_def.
Theorem verified m : DeflateReset.Spec.contract m (image m).
Proof.
  apply (DeflateReset.Ubsan.lift ZdRepU.srep_def m). destruct m.
  - exact (ZdLiftU.deflateReset_stmtU_r11 laws ZdRows14U.deq_reset14_ok
      (fun F fc => CkLibDU.ck_libDU_all _)).
  - exact (ZdLiftU.deflateResetKeep_stmtU_r11 laws ZdRows14U.deq_resetkeep14_ok
      (fun F fc => CkLibDU.ck_libDU_all _)).
Qed.

Definition lower m := DeflateReset.Ubsan.lower ZdRepU.srep_def m (verified m).
Definition reset := lower DeflateReset.Spec.Clear.
Definition keep := lower DeflateReset.Spec.Keep.
End Link.
