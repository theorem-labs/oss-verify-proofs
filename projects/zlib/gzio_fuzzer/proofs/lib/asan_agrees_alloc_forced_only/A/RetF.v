(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_iface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 5 of its 9 lines of code are new or changed and 1076 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RetF.v of this fuzz target, with its module paths changed. *)
(* The text lineage's return state. RT_iface's ret_st returns with the caller's exact fcsr (the
   runtime half); a text-proved contract whose walk is fcsr-generic returns with SOME fcsr0 instead, so
   frm0 is kept by the type (A/RetF.ret_stF, the pre-change ret_st with fc' : fcsr0). *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec ImageA Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).

Definition ret_stF (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (m' : mem) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : fcsr0),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) (fcv fc') None m' (seg_rom asegs).
