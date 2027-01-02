(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/bzip2/bzip2_compress_target/proofs/lib/K/AS/ErrEscape.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/AS/ErrEscape.v, with its module paths changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run OmniRun.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ExitSim PropExec CatSim.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section WithFP1.
Context {fx : FPState}.

Section WithSegs.
Variable segs : list Segment.

End WithSegs.

Section OmniWithSegs.
Variable segs : list Segment.

End OmniWithSegs.

Section AllErrorWithSegs.
Variable segs : list Segment.

End AllErrorWithSegs.

Section NoUnmodeledWithSegs.
Variable segs : list Segment.

End NoUnmodeledWithSegs.

End WithFP1.
