(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadTopAt GzRocDS RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2_proof SnprintfDynSL_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd GzReadDecompBPf.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipRead Require Spec Plain ReadPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipReader Require Spec Plain.
Local Open Scope Z_scope.

Lemma asm_d39_r0 : 0 <= GzRocDS.GZREAD_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d39_r48 : GzRocDS.GZREAD_DEPTH_P + 48 <= GzRocDS.GZREADX_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.
Lemma asm_d39_e : 8240 + 48 <= GzRocDS.GZREADX_DEPTH_P.
Proof. vm_compute; first [ discriminate | (intros H; discriminate H) ]. Qed.

Section Link.
Context {rc : runConstT}.
Lemma verify (read : GzipRead.Spec.contract GzipRead.Plain.image) :
    GzipReader.Spec.contract GzipReader.Plain.image.
Proof.
  apply GzipReader.Plain.lift.
  exact (@GzReadTopAt.gzread_at_P rc
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.strlen_spec_r2_proof.strlen_spec_r2 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_mallocE.rmalloc_spec_e
    SnprintfDynSL_proof.snprintf_dyn_proofSL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RF_freeE.rfree_spec_e
    GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS
    GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B
    GzRocDS.GZREADX_DEPTH_P GzRocDS.GZREAD_DEPTH_P
    asm_d39_r0 asm_d39_r48 asm_d39_e
    (GzipRead.Plain.lower read)).
Qed.
Definition verified := verify ReadPlain.verified.
End Link.
