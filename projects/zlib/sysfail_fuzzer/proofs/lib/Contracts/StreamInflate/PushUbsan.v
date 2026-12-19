(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require Spec Model Ubsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiInflCloseUE ZiInflFaPfUE ZiLib2U.

Section Link.
Context {rc : runConstT}.

Definition image := StreamInflate.Ubsan.image ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp.
Theorem verified : StreamInflate.Spec.contract image.
Proof.
  apply StreamInflate.Ubsan.lift.
  exact (ZiInflCloseUE.inflate_stmtU_e_top ZiLib2U.cb_c_ok
          ZiInflFaPfUE.zalloc_hook_granted_gE_fa_closed ZiInflFaPfUE.zalloc_hook_denied_gE_fa_closed).
Qed.

Definition provider : StreamInflate.Model.implementation :=
  Owned.link StreamInflate.Spec.model (StreamInflate.Spec.ports image) verified
    (StreamInflate.Ubsan.semantics ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp).

Definition lower := StreamInflate.Ubsan.lower ZiRepU.srep_inf ZtHrepU.hrep ZtHrepU.hfp (Owned.verified provider).
End Link.
