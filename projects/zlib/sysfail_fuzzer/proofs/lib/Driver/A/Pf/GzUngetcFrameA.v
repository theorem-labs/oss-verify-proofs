(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzUngetcFrameA to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkA/CrcA_zkit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition gzua_saves (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

 
Lemma gzua_cells_drop : forall (segs : list Segment) (m : mem) (A : Z) (cs1 cs2 : list cell),
  rw_cells segs m A (cs1 ++ cs2) -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  intros [[[W1 W2] [B1 B2]] WR].
  pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
  destruct WR as (HA & HN & HW).
  split; [split; assumption|].
  split; [lia|]. split; [lia|]. intros i Hi.
  replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply HW. lia.
Qed.

 
Lemma gzua_cells_take : forall (segs : list Segment) (m : mem) (A : Z) (cs1 cs2 : list cell),
  rw_cells segs m A (cs1 ++ cs2) -> rw_cells segs m A cs1.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  intros [[[W1 W2] [B1 B2]] WR].
  destruct WR as (HA & HN & HW).
  split; [split; assumption|].
  split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
Qed.

 
Lemma gzua_cells_join : forall (segs : list Segment) (m : mem) (A : Z) (cs1 cs2 : list cell),
  rw_cells segs m A cs1 -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  intros [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)].
  pose proof (cells_bytes_length cs1 W1) as L1.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

 
Definition gzua_frameA (m : mem) (spz : Z) (low : list cell) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
  cells_size low = 88%nat
  /\ rw_cells psegsAS m (spz + -192) (low ++ gzua_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
