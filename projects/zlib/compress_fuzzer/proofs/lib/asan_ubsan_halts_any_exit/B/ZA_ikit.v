(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the stack-top bound from main's alignment). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_file4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 27 of its 39 lines of code are new or changed and 490 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_unwind_chain RT_iface D_clx ZA_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Lemma uw_chain_agree : forall T (m m' : mem) ras f fp,
  uw_chain T m f fp ras -> 0 <= f -> T <= 2^64 -> (forall a, f <= a < T -> m' (wa a) = m (wa a)) -> uw_chain T m' f fp ras.
Proof.
  intros T m m' ras. induction ras as [|r ras IH]; intros f fp CH Hf HT AG; cbn [uw_chain] in *; [exact CH|].
  destruct CH as (H1 & H2 & H3 & fp' & R & CE & CH). split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  exists fp'. split; [exact R|]. split.
  - apply (rw_cells_agree bsegs m m' _ _ CE). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG. lia.
  - apply (IH fp fp' CH); [lia| exact HT|]. intros a Ha. apply AG. lia.
Qed.

Lemma uw_chain_lower : forall T (m : mem) r ras f f' fp, uw_chain T m f fp (r :: ras) -> f' <= f -> uw_chain T m f' fp (r :: ras).
Proof.
  intros T m r ras f f' fp CH LE. cbn [uw_chain] in *. destruct CH as (H1 & H2 & H3 & REST). split; [lia|]. split; [exact H2|]. split; [exact H3| exact REST].
Qed.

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
