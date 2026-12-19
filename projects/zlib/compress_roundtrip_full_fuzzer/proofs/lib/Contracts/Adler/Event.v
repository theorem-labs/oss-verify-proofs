(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require AdlerModel ZChkAdl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Adler Require Import Spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Adler Require Import Value.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Checksum Require Export Event.
Local Open Scope Z_scope.

Section Calls.
Context {SP : Type} (L : @layout SP).
Definition answer (s : @call SP) := AdlerModel.adler32_z_spec (initial s) (ptr s) (data s).

Lemma value s : pre L s -> answer s = checksum (query s).
Proof. intros [[H _] [P _]]. exact (checksum_value _ _ _ H P). Qed.

Definition lift := lift_value L checksum answer value.
Definition lower := lower_value L checksum answer value.
End Calls.
