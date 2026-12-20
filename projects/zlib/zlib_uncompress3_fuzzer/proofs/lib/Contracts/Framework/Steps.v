(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require CatSim.

(* Both replay libraries use their own inductive closure of the same machine step. *)
Lemma transport segs s t :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.CatSim.msteps segs s t ->
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim.msteps segs s t.
Proof.
  intro Run. induction Run.
  - constructor.
  - econstructor 2; eassumption.
Qed.
