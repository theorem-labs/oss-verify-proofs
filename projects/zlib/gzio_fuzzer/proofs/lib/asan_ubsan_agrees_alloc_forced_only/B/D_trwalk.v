(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/D_trwalk.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 46 of its 112 lines of code are new or changed and 137 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/D_trwalk.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_trpro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Lemma wr_at_app' : forall segs m a n1 n2, (0 <= n1)%Z -> (0 <= n2)%Z ->
  wr_at segs m a (n1 + n2) <-> wr_at segs m a n1 /\ wr_at segs m (a + n1) n2.
Proof.
  intros segs m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i)%Z with (a + (n1 + i))%Z by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i)%Z with (a + n1 + (i - n1))%Z by lia. apply HB. lia.
Qed.

Lemma rw_cells_app' : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app' by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
    rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
    rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.

Lemma rw_cells_addr : forall segs m A A' cs, rw_cells segs m A cs -> A = A' -> rw_cells segs m A' cs.
Proof. intros segs m A A' cs H <-. exact H. Qed.

Lemma tr_copy_walk : forall (sp owned : Z) (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : word -> option byte),
  0 < owned < 2^64 -> mem_inv bsegs m ->
  evt bsegs (eq (entry_st (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1
                          (Z_to_bv 64 owned) s1 s0 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 s4 s5 s6 s7 s8 s9 s10 s11
                          t3 t4 t5 t6 F fc e_memcpy m))
    (MS (mkR (Z_to_bv 64 RET_MALLOC) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 owned)
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 RET_MALLOC) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Ho MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EO : bv_unsigned (Z_to_bv 64 owned) = owned) by (apply unsigned_lit; lia).
  step. if_false. do 4 step.
  apply evt_done. unfold entry_st. reflexivity.
Qed.

Lemma tr_copy_ret_walk : forall (sp owned : Z) (gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : word -> option byte),
  mem_inv bsegs m ->
  evt bsegs (eq (MS (mkR (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 (Z_to_bv 64 owned) v a1 a2 a3 a4 a5 a6 a7
                       (Z_to_bv 64 owned) s3 s4 s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs)))
    (MS (mkR (Z_to_bv 64 RET_MEMCPY) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 v
             a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 RET_MEMCPY) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 4 step.
  apply evt_done. reflexivity.
Qed.

Lemma tr_loop_top : forall (sp : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word) (v : byte)
    F (fc : fcsr0) (m : word -> option byte),
  rw_cells bsegs m IN_CB [C1 v] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (m' : word -> option byte),
                 ms' = entry_st (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 s1 s0 a2 a3 a4 a5 a6 a7 s2 s3
                          (Z_to_bv 64 TR_LATCH) s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fuzz m'
       /\ munch [(IN_CB, IN_CB + 1)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 1)])
    (MS (mkR ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 TR_LATCH) s5 (Z_to_bv 64 0)
             (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros INCB MI. unfold TR_LATCH in *. unfold IN_CB in INCB.
  pose proof (munch_refl [(IN_CB, IN_CB + 1)] m) as MU. unfold IN_CB in MU. pose proof (wmono_refl bsegs m) as WM.
  step. step.
  change (le1 (Z_to_bv 64 1)) with (le1 (zxb (Z_to_bv 8 1))). mem_after_store.
  step. step. step.
  apply evt_done. eexists. split; [unfold entry_st; reflexivity|].
  unfold IN_CB. split; [assumption|]. split; [assumption|]. split; assumption.
Qed.



Lemma tr_free_ret_walk : forall (sp : Z) (gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (x0 x1 x2 x3 x4 x5 x6 x7 : word) F (fc : fcsr0) (m : word -> option byte) (lo : Z),
  stk bsegs m lo (sp - 80) -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  tr_frame m sp (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7 -> mem_inv bsegs m ->
  evt bsegs (fun ms' => ms' = MS (mkR (Z_to_bv 64 RET_TR) (Z_to_bv 64 sp) gp tp t0 t1 t2 x0 x1 (Z_to_bv 64 0)
                                      a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 RET_TR) fc None m (seg_rom bsegs)
                       /\ stk bsegs m lo sp)
    (MS (mkR (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 s0 s1 v
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 RET_FREE) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros ST SL LO U16 UT (junk & FR) MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (sp - 80)) = sp - 80) by (apply unsigned_lit; lia).
  do 3 step.
  do 11 step.
  release_frame FR ST sp.
  apply evt_done. split; [| exact ST].
  replace (sp - 80 + 80) with sp by lia. reflexivity.
Qed.
