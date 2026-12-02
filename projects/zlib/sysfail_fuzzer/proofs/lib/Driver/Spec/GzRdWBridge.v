(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.

Lemma gz_rdW_of_oi : forall g : GzStateS.gzst,
  OIdef.WQ g -> OIdef.GzUI g -> OIdef.GzWB g -> GzReadRun.gz_rdW g.
Proof.
  intros g HQ HU HB. exact (conj HB (conj HQ HU)).
Qed.
