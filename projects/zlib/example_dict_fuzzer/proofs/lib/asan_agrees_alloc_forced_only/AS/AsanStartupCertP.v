(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the start-up certificate at both values of the CONFIG_RSEQ flag). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/AS/AsanStartupCert.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 2 of its 10 lines of code are new or changed and 22 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/AS/AsanStartupCertP.v, with its module paths changed. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan StartupHSAsan.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition BFUEL : nat := 400080.
Definition KC0 : nat := 0.
Definition FUEL : nat := 3000.
Definition IT0 : itab := mk_itab_ranges ASEGS startup_plan_ranges.
Definition startup_shape : shape := (SHole 0).
