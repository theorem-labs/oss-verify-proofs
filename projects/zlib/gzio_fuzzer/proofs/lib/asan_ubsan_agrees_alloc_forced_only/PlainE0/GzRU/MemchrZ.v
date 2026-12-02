(* SPDX-License-Identifier: MIT *)
                                                  
(** * GzRU.MemchrZ: musl's memchr (0x2ae7c) with its address, byte and count as plain integers
(* reloc_lits: moved to the unpatched link (gzio5) *)

    The machine proof is the kit's [P.F_memchr.memchr_spec] (the source's, moved to gzio's link).  This is its
    form for gzgets ([memchr(state->x.next, '\n', n)] with [n] bytes readable): the bytes at [P] read as [buf]
    with [n <= |buf|], [c] a byte, and the result [P + i] for the first [c] at [i < n], else NULL; in the shape of
    [GzH.MuslSeal.memcpy_z]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import F_memchr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** memchr's return: callee-saved registers kept, a0 the result, no memory written. *)
Definition memchr_post_z (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P c : Z) (n : nat) (buf : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (memchr_res P c (Z.of_nat n) buf))
                 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ bytes_at psegs m' P buf.

Lemma memchr_z : forall (P c : Z) (n : nat) (buf : list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  bytes_at psegs m P buf -> (n <= length buf)%nat -> 0 <= c < 256 ->
  bv_unsigned a0 = P -> bv_unsigned a1 = c -> bv_unsigned a2 = Z.of_nat n ->
  mem_inv psegs m ->
  evt psegs (memchr_post_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P c n buf m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2b8d4) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros BUF LEN HC H0 H1 H2 MI.
  eapply evt_mono.
  - apply memchr_spec; [rewrite H0; exact BUF| | exact MI].
    rewrite H0, H1, H2, (Z.mod_small c 256) by lia. unfold memchr_ok. rewrite Nat2Z.id.
    destruct (find_byte c (firstn n buf)); [left|]; lia.
  - intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & BUF').
    rewrite H0, H1, H2, (Z.mod_small c 256) in E by lia. rewrite H0 in BUF'.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. auto.
Qed.

(** The result, by cases: the first [c] among the [n] bytes, or NULL. *)
