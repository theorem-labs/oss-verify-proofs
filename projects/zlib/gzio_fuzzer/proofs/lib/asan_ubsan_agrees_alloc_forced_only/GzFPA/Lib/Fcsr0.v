(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Agent/ASlot_I.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 6 of its 8 lines of code are new or changed and 210 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFPA/Lib/Fcsr0.v of this fuzz target, with its module paths changed. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require FP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Record fcsr0 : Type := mkFc { fcv :> bv 32; fc_ok : FP.frm0 fcv }.

Lemma fcsr0_zero_ok : FP.frm0 (Z_to_bv 32 0).
Proof. reflexivity. Qed.
Definition fcsr0_zero : fcsr0 := mkFc (Z_to_bv 32 0) fcsr0_zero_ok.
