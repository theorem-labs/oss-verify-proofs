(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 49 of its 66 lines of code are new or changed and 1720 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzCrcB/CrcB_null.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit X_atexit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzCrcB Require Import CrcB_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

(** crc32's entry on the both image *)
Definition ZA_CRC32 : Z := 0x8a774.

Section NULL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** buf = NULL: the prologue, beqz a1 to li a0,0, the epilogue (the ASan proof, unchanged) *)
Lemma crc32_z_null_specA : crc32_z_null_stmtA RT.
Proof using AF.
  unfold crc32_z_null_stmtA. intros until m. intros MI HA LOW STK LO TOP ->.
  unfold ZA_CRC32_Z, ZA_CRC32_STACK in *.
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; lia).
  carve_frame 144%nat STK.
  zstep. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  zstep. brT.
  zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with FR : rw_cells _ _ (bv_unsigned ?sp + -144) _, STK : stk _ _ _ (bv_unsigned ?sp + -144) |- _ =>
    release_frame FR STK (bv_unsigned sp) end.
  zstep.
  apply evt_done; unfold crc32_z_postA; do 15 eexists.
  split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; [eassumption| eassumption].
Qed.

(** crc32(crc, Z_NULL, len) returns 0 *)
Definition crc32_null_stmtA : Prop :=
  forall (Σ : rts RT) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  stk bsegs m lo (bv_unsigned sp) -> lo + ZA_CRC32_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  a1 = wz 0 ->
  evt bsegs (crc32_z_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_CRC32) fc None m (seg_rom bsegs)).

Lemma crc32_null_specA : crc32_null_stmtA.
Proof using AF.
  unfold crc32_null_stmtA. intros until m. intros MI HA LOW STK LO TOP ->.
  unfold ZA_CRC32. zstep. zstep. zstep.
  eapply (crc32_z_null_specA Σ lo); try eassumption; reflexivity.
Qed.
End NULL.
