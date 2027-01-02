(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sys_close.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseRInstP_d1 GzCloseTopP_c.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipClose Require Plain.

Section Link.
Context {rc : runConstT}.
Theorem verified k : contract k (Plain.image k).
Proof.
  apply Plain.lift. destruct k.
  - exact (@GzCloseTopP_c.gzclose_top_c rc).
  - exact (GzCloseRInstP_d1.gzclose_r_inst_d1 F_tramp_sys_close.tramp_sys_close_spec).
  - exact (@GzCloseTopP_c.gzclose_w_inst_c rc).
Qed.

Definition close := Plain.lower Dispatch (verified Dispatch).
Definition reader := Plain.lower Read (verified Read).
Definition writer := Plain.lower Write (verified Write).
End Link.
