(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_openw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 113 of its 173 lines of code are new or changed and 255 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzBH/MuslSysB.v of this fuzz target, with its module paths changed. *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)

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

Definition E_REMOVE : Z := 0xbe188.

(** remove(path) to the first trap: unlinkat(AT_FDCWD, path, 0). *)
Lemma rmA_entry : forall (sp path : Z) (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  evt bsegs (eq (MSsvc (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (-100)) (wz path) (wz 0) a3 a4 a5 a6 (wz 35)
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz 0xbe198) (wz 35) fc None m (seg_rom bsegs)))
    (entry_st ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz path) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc E_REMOVE m).
Proof.
  intros. unfold entry_st, E_REMOVE.
  do 4 step. step_ecall. reflexivity.
Qed.

(** The first trap's answer 0 (the file removed): __syscall_ret's 0, remove's return. *)
Lemma rm_ok : forall (sp lo path : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 32 <= sp -> sp < 2^64 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))
                 /\ munch [(sp - 16, sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) (wz path) (wz 0) a3 a4 a5 a6 (wz 35)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xbe19c) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST LO0 LO UT MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  step. step. step. if_true.
  carve_frame 16%nat ST.
  do 4 step.
  step. step. step. if_true.
  do 5 step.
  release_frame FR ST sp.
  apply evt_done. eexists. split; [do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  replace (sp + -16 + 16) with sp in ST by lia. exact ST.
Qed.

(** The first trap's answer EISDIR (an implied directory): the second trap, unlinkat(AT_FDCWD, path, AT_REMOVEDIR). *)
Lemma rm_eisdir : forall (sp path : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  evt bsegs (eq (MSsvc (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (-100)) (wz path) (wz 512) (wz (-21)) a4 a5 a6 (wz 35)
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (wz 0xbe1b4) (wz 35) fc None m (seg_rom bsegs)))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (-21)) (wz path) (wz 0) a3 a4 a5 a6 (wz 35)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xbe19c) fc None m (seg_rom bsegs)).
Proof.
  intros.
  step. step. step. if_false.
  do 3 step. step_ecall. reflexivity.
Qed.

(** The second trap's answer 0 (the empty directory removed): __syscall_ret's 0, remove's return. *)
Lemma rm2_ok : forall (sp lo path : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6 : word) F fc (m : word -> option byte),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 32 <= sp -> sp < 2^64 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))
                 /\ munch [(sp - 16, sp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz 0) (wz path) (wz 512) a3 a4 a5 a6 (wz 35)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xbe1b8) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST LO0 LO UT MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  carve_frame 16%nat ST.
  do 4 step.
  step. step. step. if_true.
  do 5 step.
  release_frame FR ST sp.
  apply evt_done. eexists. split; [do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  replace (sp + -16 + 16) with sp in ST by lia. exact ST.
Qed.

(** The second trap's answer -e (ENOTEMPTY: the implied directory has entries): __syscall_ret sets errno to e and
    gives -1, remove's return. *)
Lemma rm2_err : forall (sp lo path e : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 : word) F fc (m : word -> option byte) (errv : word),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 32 <= sp -> sp < 2^64 -> 1 <= e <= 4095 ->
  rw_cells bsegs m (bv_unsigned tp + -164) [C4 errv] ->
  164 <= bv_unsigned tp -> bv_unsigned tp + -164 + 4 <= 0x624d58 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))
                 /\ munch [(sp + -32, sp); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m m'
                 /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ rw_cells bsegs m' (bv_unsigned tp + -164) [C4 (wz e)]
                 /\ stk bsegs m' lo sp)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (- e)) (wz path) (wz 512) a3 a4 a5 a6 (wz 35)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xbe1b8) fc None m (seg_rom bsegs)).
Proof.
  intros until errv. intros ST LO0 LO UT He ERR TP TPB MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -32, sp); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EE : bv_unsigned (wz (- e)) = 2^64 - e) by (rewrite unsigned_lit_wrap; Z.div_mod_to_equations; lia).
  assert (ES : bv_swrap 32 (2^64 - e + 0) = - e).
  { rewrite Z.add_0_r. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    replace (2^64 - e + 2^31) with ((2^31 - e) + 2^32 * 2^32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  carve_frame 16%nat ST.
  step. step.
  step. rewrite ?EE, ?ES.
  assert (EE' : bv_unsigned (wz (- e)) = 2^64 - e) by exact EE.
  do 4 step. if_false.
  carve_frame 16%nat ST.
  step. step. change (Z_to_le_bytes 8 778696) with (le8 (Z_to_bv 64 778696)). mem_after_store.
  step.
  do 6 step.
  do 5 step.
  release_frame FR0 ST (sp + -16).
  do 4 step.
  release_frame FR ST sp.
  apply evt_done. eexists. split.
  { do 15 eexists. reflexivity. }
  split; [intros x Hx; apply MU; cbn [outside] in *; intuition lia|]. split; [exact WM|]. split; [exact MI|].
  rewrite EE, negw_errno in ERR by lia. replace (2^64 - (2^64 - e)) with e in ERR by lia.
  split; [exact ERR| replace (sp + -16 + 16) with sp in ST by lia; exact ST].
Qed.

(** The first trap's answer -ENOENT (no file and no directory at the name): __syscall_ret sets errno to ENOENT and gives
    -1, remove's return. *)
Lemma rm_enoent : forall (sp lo path : Z) (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 : word) F fc (m : word -> option byte) (errv : word),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 32 <= sp -> sp < 2^64 ->
  rw_cells bsegs m (bv_unsigned tp + -164) [C4 errv] ->
  164 <= bv_unsigned tp -> bv_unsigned tp + -164 + 4 <= 0x624d58 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 (exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
                 ms' = MS (mkR ra (wz sp) gp tp t0' t1' t2' s0 s1 (wz (-1)) a1' a2' a3' a4' a5' a6' a7'
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc None m' (seg_rom bsegs))
                 /\ munch [(sp + -32, sp); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m m'
                 /\ wmono bsegs m m' /\ mem_inv bsegs m'
                 /\ rw_cells bsegs m' (bv_unsigned tp + -164) [C4 (wz 2)]
                 /\ stk bsegs m' lo sp)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (-2)) (wz path) (wz 0) a3 a4 a5 a6 (wz 35)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0xbe19c) fc None m (seg_rom bsegs)).
Proof.
  intros until errv. intros ST LO0 LO UT ERR TP TPB MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in LO0.
  pose proof (munch_refl [(sp + -32, sp); (bv_unsigned tp + -164, bv_unsigned tp + -164 + 4)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  step. step. step. if_true.
  carve_frame 16%nat ST.
  step. step.
  step.
  do 4 step. if_false.
  carve_frame 16%nat ST.
  step. step. change (Z_to_le_bytes 8 778696) with (le8 (Z_to_bv 64 778696)). mem_after_store.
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
