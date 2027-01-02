(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGenS ZArmsGenS48 ZArmsModelS ZArmsModelSD GzRunsAllD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ArmChainP ArmChainL.

Lemma armPS_of_PZ : forall k : N, (k <= 26)%N ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmChainP.armPZ k ->
  forall sc : Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armPS sc k.
Proof.
  intros k Hk H sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armPS_eru. intros d X. intros.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS.z_stepS_allP_lo _ _ k Hk).
  apply H; assumption.
Qed.

Lemma armLS_of_LZ : forall k : N, (k <= 26)%N ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ArmChainL.armLZ k ->
  forall sc : Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.armLS sc k.
Proof.
  intros k Hk H sc. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzRunsAllD.armLS_eru. intros d X. intros.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelS.ZSTEPS,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS48.z_stepS_fin.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGenS.z_stepS_allP_lo _ _ k Hk).
  apply H; assumption.
Qed.
