(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_xdefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 37 of its 46 lines of code are new or changed and 465 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr ImageA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit X_atexit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ATX : Z := 0x61a2e8.
Definition BUILTIN : Z := 0x61a300.
Definition ATX_F1 : Z := 0x61a310.
Definition ATX_A0 : Z := 0x61a408.
Definition ATX_A1 : Z := 0x61a410.
Definition E_CALL : Z := 0xadc90.
Definition E_GUARD : Z := 0x84d94.
Definition HND : Z := 0x743cc.

Inductive atx_phase := AXP1 | AXP2.
Definition atx_latch (k : atx_phase) : Z := match k with AXP1 => 0 | AXP2 => 1 end.
Definition atx_slot (k : atx_phase) : Z := match k with AXP1 => 1 | AXP2 => 2 end.

Definition atx_tab (k : atx_phase) (m : mem) (fin : byte) (p1 p2 : list byte) : Prop :=
  rw_cells bsegs m TR_LATCH [C1 (Z_to_bv 8 (atx_latch k))]
  /\ rw_cells bsegs m ATX (atexit_cells fin p1 p2 (atx_slot k) BUILTIN 0 E_CALL)
  /\ (exists f1 a1 : word, rw_cells bsegs m ATX_F1 [C8 f1] /\ rw_cells bsegs m ATX_A1 [C8 a1]
        /\ (k = AXP2 -> f1 = Z_to_bv 64 E_CALL /\ a1 = Z_to_bv 64 E_GUARD))
  /\ fin = Z_to_bv 8 0.

Definition atx_ph (m : mem) (fin : byte) (p1 p2 : list byte) : Prop := exists k, atx_tab k m fin p1 p2.

Definition ATX_FP : list (Z * Z) := [(0x5f9910, 0x5f9911); (0x61a2e8, 0x61a310); (0x61a310, 0x61a318); (0x61a410, 0x61a418)].

Lemma atx_tab_agree : forall k m m' fin p1 p2, atx_tab k m fin p1 p2 ->
  (forall lo hi (a : word), In (lo, hi) ATX_FP -> lo <= bv_unsigned a < hi -> m' a = m a) ->
  atx_tab k m' fin p1 p2.
Proof.
  intros k m m' fin p1 p2 (HL & HT & (f1 & a1 & HF & HA & HK) & HFIN) AG.
  assert (R : forall lo hi cs A, In (lo, hi) ATX_FP -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
            rw_cells bsegs m A cs -> rw_cells bsegs m' A cs).
  { intros lo hi cs A Hin H1 H2 H. apply (rw_cells_agree_nw bsegs m m' _ _ H). intros a Ha. apply (AG lo hi a Hin). lia. }
  unfold ATX_FP in R. unfold atx_tab. unfold TR_LATCH, ATX, ATX_F1, ATX_A1 in *.
  split; [apply (R 0x5f9910 0x5f9911); [cbn; tauto| lia| cbn; lia| exact HL]|].
  split; [apply (R 0x61a2e8 0x61a310); [cbn; tauto| lia| cbn [cells_size csize atexit_cells Nat.add]; lia| exact HT]|].
  split; [| exact HFIN].
  exists f1, a1. split; [apply (R 0x61a310 0x61a318); [cbn; tauto| lia| cbn; lia| exact HF]|].
  split; [apply (R 0x61a410 0x61a418); [cbn; tauto| lia| cbn; lia| exact HA]| exact HK].
Qed.

Lemma atx_ph_agree : forall m m' fin p1 p2, atx_ph m fin p1 p2 ->
  (forall lo hi (a : word), In (lo, hi) ATX_FP -> lo <= bv_unsigned a < hi -> m' a = m a) ->
  atx_ph m' fin p1 p2.
Proof. intros m m' fin p1 p2 (k & H) AG. exists k. exact (atx_tab_agree k m m' fin p1 p2 H AG). Qed.

