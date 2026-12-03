(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
Local Open Scope Z_scope.
Lemma after_skip f turns g v h gh ghx :
  GzEAKeepLoad.gz_ea g ->
  gzgets_siteP_prefix.skl f turns g (ZHooksS.hooksS ZHooksD.G0) gh=Prog.MRet ((v,h),ghx) ->
  gz_mode h=GZ_READ -> GzEAKeepLoad.gz_ea h.
Proof.
  intros old outcome read.
  exact (GzEAKeepLoad.skip_loop_ear GZ_READ StrError.strerror_m f (ZHooksS.hooksS ZHooksD.G0) turns f g gh (v,h) ghx
    (fun _=>old) outcome read).
Qed.
