(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/boost-beast/http_request/proofs/lib/Agent/ASlot_M0.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 15 of its 21 lines of code are new or changed and 263 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzFP/Spec/FpWidenF.v of this fuzz target, with its module paths changed. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import FmtFpDig FmtFpF FpWiden.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Theorem widen_dflt : forall md a,
  let d := fst (fp_convert fmt_single fmt_double md a) in
  0 <= d < 2^64 /\ (d_exp d = 2047 \/ dflt d).
Proof.
  intros md a. cbv zeta. destruct (widen_range md a) as [R [E|E]].
  - split; [exact R| left; exact E].
  - split; [exact R| right]. unfold dflt, dfin. change (d_exp (fst (fp_convert fmt_single fmt_double md a))) with (d_exp' (fst (fp_convert fmt_single fmt_double md a))). lia.
Qed.


Theorem widen_dflt3 : forall md a,
  let d := fst (fp_convert fmt_single fmt_double md a) in
  0 <= d < 2^64 /\ ((d = 0x7ff0000000000000 \/ d = 0xfff0000000000000 \/ d = 0x7ff8000000000000) \/ dflt d).
Proof.
  intros md a. cbv zeta. destruct (widen_range3 md a) as [R [E|E]].
  - split; [exact R| left; exact E].
  - split; [exact R| right]. unfold dflt, dfin. change (d_exp (fst (fp_convert fmt_single fmt_double md a))) with (d_exp' (fst (fp_convert fmt_single fmt_double md a))). lia.
Qed.
