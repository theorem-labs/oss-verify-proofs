(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Adler Require Import Spec.
Local Open Scope Z_scope.

Theorem checksum_value a p d : 0 <= a -> 0 < p ->
  AdlerModel.adler32_z_spec a p d = checksum (Build_input a p (ZChkAdl.bZ d)).
Proof.
  intros A P. unfold checksum. cbn [seed pointer contents].
  rewrite (proj2 (Z.eqb_neq p 0) ltac:(lia)).
  destruct d as [|c [|next rest]].
  - apply AdlerModel.adler32_z_spec_model; [exact A|cbn [length]; lia|lia].
  - reflexivity.
  - apply AdlerModel.adler32_z_spec_model; [exact A|cbn [length]; lia|lia].
Qed.
