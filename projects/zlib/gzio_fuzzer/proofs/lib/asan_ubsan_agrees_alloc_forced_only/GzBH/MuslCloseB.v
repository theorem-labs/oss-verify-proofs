(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/X_openw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 45 of its 101 lines of code are new or changed and 120 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzBH/MuslCloseB.v of this fuzz target, with its module paths changed. *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.MuslCloseB — musl's close on gzio_fuzzer's PATCHED ASan image: the machine stretches

    close(fd) (0xc2924; src/unistd/close.c): __aio_close (a ret), then __syscall_cp(SYS_close, fd) (__syscall_cp_c's
    ecall at 0xbdee8), EINTR read as 0, and __syscall_ret.  A/X_close's walks are compress-A's, over fcsr0; these are the
    harness's (fc : bv 32), with any word in a0 (the harness closes -1 after a failed mkstemp).
    - [closeA_walkA]: to the trap;
    - [closeA_walkB_ok]: from the trap's 0 to close's return of 0;
    - [closeA_walkB_ebadf]: from the trap's -EBADF to close's return of -1, errno = EBADF (__syscall_ret).
    The file is written on the patched link (overlay-asan-patched). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Notation wz := (Z_to_bv 64).

(** close's entry and its return point from __syscall_cp. *)
Definition E_CLOSE : Z := 0xc7168.
Definition CL_RA : Z := 0xc7194.

(** close(fd) to its trap: close's 16-byte frame (ra saved), __aio_close, __syscall_cp_c's register shuffle. *)
Lemma closeA_walkA : forall (sp fd : Z) (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                              t5 t6 : word) F (fc : bv 32) (m : word -> option byte) (lo : Z),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 32 <= sp -> sp < 2^64 -> -1 <= fd < 2^31 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte) junk,
      ms' = MSsvc (mkR (wz CL_RA) (wz (sp + -16)) gp tp t0 t1 t2 s0 s1
                       (wz fd) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 57) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (wz 0xc272c) (wz 57) fc None m' (seg_rom bsegs)
      /\ munch [(sp + -16, sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp + -16) [CB 8 junk; C8 ra]
      /\ stk bsegs m' lo (sp + -16))
    (entry_st ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc E_CLOSE m).
Proof.
  intros until lo. intros ST LO0 LO UT Hfd MI.
  unfold entry_st, E_CLOSE, CL_RA. pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -16, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
  carve_frame 16%nat ST.
  do 11 step.
  do 9 step.
  step_ecall.
  do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact FR| exact ST].
Qed.

(** From the trap's 0 to close's return of 0. *)
Lemma closeA_walkB_ok : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : bv 32) (m : word -> option byte) (lo : Z) junk,
  stk bsegs m lo (sp + -16) -> SEGTOP_A <= lo -> lo + 32 <= sp -> sp < 2^64 ->
  rw_cells bsegs m (sp + -16) [CB 8 junk; C8 ra] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m (seg_rom bsegs))
                 /\ stk bsegs m lo sp)
    (MS (mkR (wz CL_RA) (wz (sp + -16)) gp tp t0 t1 t2 s0 s1
             (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 57) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xc2730) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST LO0 LO UT FR MI.
  unfold CL_RA. pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -16)) = sp + -16) by (apply unsigned_lit; lia).
  do 10 step. if_true.
  do 5 step.
  release_frame FR ST sp.
  apply evt_done. split; [| replace (sp + -16 + 16) with sp in ST by lia; exact ST].
  do 15 eexists. reflexivity.
Qed.


(** From the trap's -EBADF to close's return of -1, with errno = EBADF (__syscall_ret's store at tp - 164). *)
Lemma closeA_walkB_ebadf : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : bv 32) (m : word -> option byte) (lo : Z) (errv : word) junk,
  stk bsegs m lo (sp + -16) -> SEGTOP_A <= lo -> lo + 32 <= sp -> sp < 2^64 ->
  rw_cells bsegs m (sp + -16) [CB 8 junk; C8 ra] -> rw_cells bsegs m (bv_unsigned tp + -164) [C4 errv] ->
  164 <= bv_unsigned tp -> bv_unsigned tp + -164 + 4 <= 0x624d58 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))
                 /\ munch [(sp + -32, sp + -16); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m m'
                 /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ rw_cells bsegs m' (bv_unsigned tp + -164) [C4 (wz 9)]
                 /\ stk bsegs m' lo sp)
    (MS (mkR (wz CL_RA) (wz (sp + -16)) gp tp t0 t1 t2 s0 s1
             (wz (-9)) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 57) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0xc2730) fc None m (seg_rom bsegs)).
Proof.
  intros until junk. intros ST LO0 LO UT FR ERR TP TPB MI.
  unfold CL_RA. pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -32, sp + -16); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp + -16)) = sp + -16) by (apply unsigned_lit; lia).
  do 10 step. if_false.
  carve_frame 16%nat ST.
  step. step. change (Z_to_le_bytes 8 815532) with (le8 (Z_to_bv 64 815532)). mem_after_store.
  step.
  do 6 step.
  do 5 step.
  release_frame FR0 ST (sp + -16).
  do 4 step.
  release_frame FR ST sp.
  apply evt_done. eexists. split.
  { do 15 eexists. reflexivity. }
  split; [intros x Hx; apply MU; cbn [outside] in *; intuition lia|]. split; [exact WM|]. split; [exact MI|].
  split; [exact ERR| replace (sp + -16 + 16) with sp in ST by lia; exact ST].
Qed.
