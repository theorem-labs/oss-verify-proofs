(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Spec.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Mutable.

Definition site := @Mutable.site request result.
Definition finishes {L q} (s : site L q) := Mutable.finishes s.
Definition call := Mutable.call valid run.
Definition agree := Mutable.agree valid run deterministic.
Definition realize := Mutable.realize valid run deterministic.
