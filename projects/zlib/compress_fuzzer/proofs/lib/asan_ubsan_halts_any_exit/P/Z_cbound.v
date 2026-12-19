(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_cbound.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)

(* Modified by Theorem Labs, 2026-12. Link the scalar compressBound contract. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Framework Require Length Size.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface Deflate ZApiInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Zlib_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wq := (Z_to_bv 64).
Local Transparent the_zapi.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Local Definition bound_image :=
  Size.load (Z_to_bv 64 Z_COMPRESSBOUND) ret_pc (seg_rom psegs)
    (mem_inv psegs) mkR MS (evt psegs) (evt_mono psegs).

Lemma bound_link : Size.contract bound_image.
Proof. Size.prove bound_image ltac:(do 11 zstep; apply evt_done). Qed.

Theorem compressBound_proof : compressBound_stmt.
Proof.
  unfold compressBound_stmt. intros until n. intros Hn -> MI.
  refine (Size.project bound_image bound_link
    (Size.pack m F fc ra sp gp tp t0 t1 t2 s0 s1
       a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    n (fun a => 1 <= n <= ZH_MAX -> a = Z_to_bv 64 (z_bound the_zapi n)) Hn MI _).
  intro. f_equal. symmetry. first [exact (Length.saturated n 18446744073709551615 Hn) | exact (Length.wrapped n Hn)].
Qed.
End WithCeiling0.
