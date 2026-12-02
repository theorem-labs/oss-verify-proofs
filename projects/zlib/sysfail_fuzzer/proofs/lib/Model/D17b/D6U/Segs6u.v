(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Segs6u to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/Segs6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require DUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition s6u_segs : list Segment := DUImg.psegs.
Definition s6u_rom : word -> option byte := seg_rom s6u_segs.
End FXG.
Global Strategy 200 [s6u_segs s6u_rom].
