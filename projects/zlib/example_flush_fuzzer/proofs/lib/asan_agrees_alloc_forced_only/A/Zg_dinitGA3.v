(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the lemma deflateInit_proofGA, which no proof uses, is taken out, and so is what
   is left of the section DINIT. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel ZProg RefDeflSafeI5b HarnessSmall ZApiInst DeflateTaintRel ZTaint BoundPat ZPat ZApiOk DeflateSafe.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_zrdA Z_dresetA Z_dresetA2 Z_dresetA3 Z_dresetA4 I_lkit D_rlkit Zg_dresetGA Zg_dinit_ifaceGA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_dinitGA Zg_dinitGA2.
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

Lemma recast_A0 : forall (m : mem) As jks, rw_cells asegs m As [CB (Z.to_nat 5968) jks] ->
  rw_cells asegs m As (diA0 (orc jks) jks (jw jks 0) (jw jks 16) (jw jks 32) (jw jks 56) (jw jks 96) (jw jks 112) (jw jks 120)).
Proof. intros m As jks H. unfold diA0. exact (recast_A asegs m As jks 0%N dinit_cs H). Qed.
Lemma recast_D0 : forall (m : mem) As jks, rw_cells asegs m As [CB (Z.to_nat 5968) jks] ->
  (forall k, 8 <= Z.of_nat k < 5968 -> nth k jks (Z_to_bv 8 0) = Z_to_bv 8 0) -> rw_cells asegs m (As + 5881) (diD0 (orc jks) jks (jw jks 5888)).
Proof. intros m As jks H HZ. unfold diD0. exact (recast_D asegs m As jks 0%N dinit_cs H HZ). Qed.

Definition jks14 (jks : list byte) : list byte := firstn 8 jks ++ repeat (Z_to_bv 8 0) (Z.to_nat 5960).

Lemma jks14_len : forall jks, length jks = Z.to_nat 5968 -> length (jks14 jks) = Z.to_nat 5968.
Proof. intros jks H. unfold jks14. rewrite app_length, firstn_length, repeat_length, H. lia. Qed.

Lemma jks14_zero : forall jks, length jks = Z.to_nat 5968 ->
  forall k, 8 <= Z.of_nat k < 5968 -> nth k (jks14 jks) (Z_to_bv 8 0) = Z_to_bv 8 0.
Proof. intros jks H k Hk. unfold jks14. rewrite app_nth2 by (rewrite firstn_length, H; lia). apply nth_repeat. Qed.

Lemma jks14_orc : forall jks, length jks = Z.to_nat 5968 -> forall i, 8 <= i < 5968 -> orc (jks14 jks) i = 0.
Proof. intros jks H i Hi. unfold orc. rewrite (jks14_zero jks H (Z.to_nat i)) by lia. reflexivity. Qed.

Lemma jks14_jw56 : forall jks, length jks = Z.to_nat 5968 -> jw (jks14 jks) 56 = wz 0.
Proof.
  intros jks H. unfold jw, init_u64, init_u32, init_u16. rewrite !(jks14_orc jks H) by lia. reflexivity.
Qed.

Lemma zmemzero_cells : forall (m m' : mem) A jks,
  rw_cells asegs m A [CB (Z.to_nat 5968) jks] -> wmono asegs m m' ->
  agree_on (fun x => A <= x < A + 8) m m' ->
  bytes_at asegs m' (A + 8) (repeat (Z_to_bv 8 0) (Z.to_nat 5960)) ->
  rw_cells asegs m' A [CB (Z.to_nat 5968) (jks14 jks)].
Proof.
  intros m m' A jks H W K BZ.
  assert (LEN : length jks = Z.to_nat 5968) by exact (proj1 (proj1 (proj1 H))).
  assert (LENZ : Z.of_nat (length jks) = 5968) by (rewrite LEN; reflexivity).
  pose proof H as H'. rewrite <- LEN in H'.
  pose proof (cb_subZ asegs m A jks 0 8 H' ltac:(lia) ltac:(lia) ltac:(lia)) as Q1. rewrite Z.add_0_r in Q1.
  pose proof (cb_subZ asegs m A jks 8 5960 H' ltac:(lia) ltac:(lia) ltac:(lia)) as Q2. clear H'.
  assert (P1 : rw_cells asegs m' A [CB (Z.to_nat 8) (sub jks (Z.to_nat 0) (Z.to_nat 8))]).
  { apply (rw_cells_agree_nw asegs m m' _ _ Q1). intros a Ha. apply K. cbn [cells_size csize] in Ha. lia. }
  assert (P2 : rw_cells asegs m' (A + 8) [CB (Z.to_nat 5960) (repeat (Z_to_bv 8 0) (Z.to_nat 5960))]).
  { split; [split|].
    - cbn [cells_wf cell_wf]. split; [apply repeat_length| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact BZ.
    - apply (wr_at_transport asegs m m'); [| exact W]. pose proof (proj2 Q2) as WQ. cbn [cells_size csize] in WQ |- *. exact WQ. }
  assert (PM : rw_cells asegs m' A ([CB (Z.to_nat 8) (sub jks (Z.to_nat 0) (Z.to_nat 8))] ++ [CB (Z.to_nat 5960) (repeat (Z_to_bv 8 0) (Z.to_nat 5960))])).
  { apply Zh_kit.rw_cells_app. split; [exact P1|]. cbn [cells_size csize]. replace (A + Z.of_nat (Z.to_nat 8 + 0)) with (A + 8) by lia. exact P2. }
  apply (rw_cells_recastG asegs m' A _ _ PM).
  - cbn [cells_wf cell_wf]. split; [exact (jks14_len jks LEN)| exact I].
  - unfold jks14, sub. cbn [cells_bytes cbytes app skipn]. rewrite ?app_nil_r. reflexivity.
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
