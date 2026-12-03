(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/bzip2/bzip2_compress_target/proofs/lib/K/Malloc/CeilWin.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)

From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition ceil_window {CE : Ceiling} : Prop := (0x7fff7f800000 <= alloc_ceiling <= 0x7fffff800000)%Z.

Lemma ceil_window_holds {CE : Ceiling} : ceil_window.
Proof. exact alloc_ceiling_range. Qed.
