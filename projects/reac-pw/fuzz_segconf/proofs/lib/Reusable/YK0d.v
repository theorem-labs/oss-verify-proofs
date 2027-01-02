(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0d.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: carryG decides a store against a whole group of facts where it can (verdictS, chainKS), with the same result; the code for it is taken from projects/curl/fuzz_bufq/proofs/lib/R/Reusable/YK0d.v. *)
(* Modified by Theorem Labs, 2026-12: this file only loads common/Reusable/YK0d.v now, whose carryG has no verdictS and
   no chainKS. *)
From OSSVerify.Common.Reusable Require Export YK0d.
