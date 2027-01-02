(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the lemma deflateInit_proofGA, which no proof uses, is taken out, and so is what
   is left of the section DINIT. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel ZProg RefDeflSafeI5b HarnessSmall ZApiInst DeflateTaintRel ZTaint BoundPat ZPat ZApiOk DeflateSafe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_zrdA Z_dresetA Z_dresetA2 Z_dresetA3 Z_dresetA4 I_lkit D_rlkit Zg_dresetGA Zg_dinit_ifaceGA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_dinitGA Zg_dinitGA2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Notation za := the_zapi.

Definition G5 (jks jkw jkp jkh jkb : list byte) (k : N) : Z -> Z :=
  match k with 0%N => orc jks | 1%N => orc jkw | 2%N => orc jkp | 3%N => orc jkh | _ => orc jkb end.

Section Fresh.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Lemma fresh_chunk_nclient : forall Σ1 (m : mem) A n live sp a,
  ART RT Σ1 m -> rt_live RT Σ1 = (A, n) :: live -> A + n <= sp ->
  aclient live (rt_frames RT Σ1) sp a -> ~ (A <= a < A + n).
Proof using AF.
  intros Σ1 m A n live sp a HA LV LE H. assert (INA : In (A, n) (rt_live RT Σ1)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ1 m A n HA INA) as (R0 & R1 & R2).
  destruct H as [H|[H|[H|[H|H]]]].
  - lia.
  - pose proof (client_static_range a H). lia.
  - destruct H as (p & k & Hin & Hx). pose proof (af_live_disj RT AF Σ1 m A n p k [] live HA LV Hin). lia.
  - destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ1 m f k HA Hin) as (_ & _ & _ & FL). pose proof (FL A n INA). lia.
  - destruct H as (f & k & Hin & Hx). pose proof (proj1 (af_fshadow_apart RT AF Σ1 m f k HA Hin) A n INA). lia.
Qed.
End Fresh.

Lemma recast_A0 : forall (m : mem) As jks, rw_cells bsegs m As [CB (Z.to_nat 5968) jks] ->
  rw_cells bsegs m As (diA0 (orc jks) jks (jw jks 0) (jw jks 16) (jw jks 32) (jw jks 56) (jw jks 96) (jw jks 112) (jw jks 120)).
Proof. intros m As jks H. unfold diA0. exact (recast_A bsegs m As jks 0%N dinit_cs H). Qed.
Lemma recast_D0 : forall (m : mem) As jks, rw_cells bsegs m As [CB (Z.to_nat 5968) jks] ->
  (forall k, 8 <= Z.of_nat k < 5968 -> nth k jks (Z_to_bv 8 0) = Z_to_bv 8 0) -> rw_cells bsegs m (As + 5881) (diD0 (orc jks) jks (jw jks 5888)).
Proof. intros m As jks H HZ. unfold diD0. exact (recast_D bsegs m As jks 0%N dinit_cs H HZ). Qed.

Definition jksB : list byte := repeat (Z_to_bv 8 0) (Z.to_nat 5968).

Lemma jksB_zero : forall k, 8 <= Z.of_nat k < 5968 -> nth k jksB (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof. intros k Hk. unfold jksB. apply nth_repeat. Qed.

Lemma jksB_orc : forall i, orc jksB i = 0.
Proof. intros i. unfold orc, jksB. rewrite nth_repeat. reflexivity. Qed.

Lemma jksB_jw56 : jw jksB 56 = wz 0.
Proof. unfold jw, init_u64, init_u32, init_u16. rewrite !jksB_orc. reflexivity. Qed.

Lemma zmemzero_cellsB : forall (m m' : mem) A jks,
  rw_cells bsegs m A [CB (Z.to_nat 5968) jks] -> wmono bsegs m m' ->
  bytes_at bsegs m' A (repeat (Z_to_bv 8 0) (Z.to_nat 5968)) ->
  rw_cells bsegs m' A [CB (Z.to_nat 5968) jksB].
Proof.
  intros m m' A jks H W BZ. unfold jksB.
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [apply repeat_length| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BZ.
  - apply (wr_at_transport bsegs m m'); [| exact W]. pose proof (proj2 H) as WQ. cbn [cells_size csize] in WQ |- *. exact WQ.
Qed.

Lemma spreGA_win : forall segs G po lv (m : mem) L, u8arr segs m (dl_Aw L) (av8 (blk_bytes (G 1%N) 65536) 65536) -> dwin segs m L (spreG G po lv).
Proof. intros segs G po lv m L H0. exact H0. Qed.
Lemma spreGA_prev : forall segs G po lv (m : mem) L, u16arr segs m (dl_Ap L) (av16 (blk_ush (G 2%N) 32768) 32768) -> dprev segs m L (spreG G po lv).
Proof. intros segs G po lv m L H0. exact H0. Qed.
Lemma spreGA_head : forall segs G po lv (m : mem) L, u16arr segs m (dl_Ah L) (av16 (blk_ush (G 3%N) 32768) 32768) -> dhead segs m L (spreG G po lv).
Proof. intros segs G po lv m L H0. exact H0. Qed.
Lemma spreGA_pend : forall segs G po lv (m : mem) L, u8arr segs m (dl_Ab L) (av8 (blk_bytes (G 4%N) 65536) 65536) -> dpend segs m L (spreG G po lv).
Proof. intros segs G po lv m L H0. exact H0. Qed.
Lemma spreGA_lt : forall segs G po lv (m : mem) L, dlt segs m L (s_raw G) -> dlt segs m L (spreG G po lv).     Proof. intros segs G po lv m L H0. exact H0. Qed.
Lemma spreGA_dt : forall segs G po lv (m : mem) L, ddt segs m L (s_raw G) -> ddt segs m L (spreG G po lv).     Proof. intros segs G po lv m L H0. exact H0. Qed.
Lemma spreGA_bt : forall segs G po lv (m : mem) L, dbt segs m L (s_raw G) -> dbt segs m L (spreG G po lv).     Proof. intros segs G po lv m L H0. exact H0. Qed.
Lemma spreGA_blc : forall segs G po lv (m : mem) L, dblc segs m L (s_raw G) -> dblc segs m L (spreG G po lv).  Proof. intros segs G po lv m L H0. exact H0. Qed.
Lemma spreGA_heap : forall segs G po lv (m : mem) L, dheap segs m L (s_raw G) -> dheap segs m L (spreG G po lv). Proof. intros segs G po lv m L H0. exact H0. Qed.
Lemma spreGA_dep : forall segs G po lv (m : mem) L, ddep segs m L (s_raw G) -> ddep segs m L (spreG G po lv).  Proof. intros segs G po lv m L H0. exact H0. Qed.
