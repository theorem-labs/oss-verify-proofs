(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_adler32.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 13 of its 31 lines of code are new or changed and 73 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzW/Crc32Null.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 c279dc71b943e3e7713ffebdcce99c30 *)
                                                  
(** * GzW.Crc32Null: crc32(crc, Z_NULL, len) on gzio_fuzzer's image returns 0
(* reloc_lits: moved to the unpatched link (inv3) *)

    crc32 (0x1d19c) zero-extends len and tail-calls crc32_z (0x1cb38), whose first instruction returns 0 for a
    NULL buffer.  deflate's GZIP_STATE arm and deflateResetKeep at wrap 2 call crc32(0L, Z_NULL, 0). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation psegs := Image.psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Definition Z_CRC32 : Z := 0x1d584.
Definition Z_CRC32_Z : Z := 0x1cf20.

Definition crc32_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (v : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma crc32_null_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv psegs m ->
  evt psegs (crc32_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_CRC32) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI. unfold Z_CRC32.
  do 3 zstep.
  zstep. if_true. zstep. zstep.
  apply evt_done. unfold crc32_post. do 14 eexists. exists m.
  split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl| exact MI].
Qed.
