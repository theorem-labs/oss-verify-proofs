(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/X_atx.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): A/X_atx.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta f45a9d99dd02acf79ff77c8de608e976 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ATX : Z := 0x5fd1e8.
Definition BUILTIN : Z := 0x5fd200.
Definition ATX_F1 : Z := 0x5fd210.
Definition ATX_A0 : Z := 0x5fd308.
Definition ATX_A1 : Z := 0x5fd310.
Definition E_CALL : Z := 0xb09d8.
Definition E_GUARD : Z := 0x853dc.
Definition HND : Z := 0x74a14.

Inductive atx_phase := AXP1 | AXP2.
Definition atx_latch (k : atx_phase) : Z := match k with AXP1 => 0 | AXP2 => 1 end.
Definition atx_slot (k : atx_phase) : Z := match k with AXP1 => 1 | AXP2 => 2 end.

Definition atx_tab (k : atx_phase) (m : mem) (fin : byte) (p1 p2 : list byte) : Prop :=
  rw_cells asegs m TR_LATCH [C1 (Z_to_bv 8 (atx_latch k))]
  /\ rw_cells asegs m ATX (atexit_cells fin p1 p2 (atx_slot k) BUILTIN 0 E_CALL)
  /\ (exists f1 a1 : word, rw_cells asegs m ATX_F1 [C8 f1] /\ rw_cells asegs m ATX_A1 [C8 a1]
        /\ (k = AXP2 -> f1 = Z_to_bv 64 E_CALL /\ a1 = Z_to_bv 64 E_GUARD))
  /\ fin = Z_to_bv 8 0.

Definition atx_ph (m : mem) (fin : byte) (p1 p2 : list byte) : Prop := exists k, atx_tab k m fin p1 p2.

Definition ATX_FP : list (Z * Z) := [(0x5fc7d0, 0x5fc7d1); (0x5fd1e8, 0x5fd210); (0x5fd210, 0x5fd218); (0x5fd310, 0x5fd318)].

Lemma atx_tab_agree : forall k m m' fin p1 p2, atx_tab k m fin p1 p2 ->
  (forall lo hi (a : word), In (lo, hi) ATX_FP -> lo <= bv_unsigned a < hi -> m' a = m a) ->
  atx_tab k m' fin p1 p2.
Proof.
  intros k m m' fin p1 p2 (HL & HT & (f1 & a1 & HF & HA & HK) & HFIN) AG.
  assert (R : forall lo hi cs A, In (lo, hi) ATX_FP -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
            rw_cells asegs m A cs -> rw_cells asegs m' A cs).
  { intros lo hi cs A Hin H1 H2 H. apply (rw_cells_agree_nw asegs m m' _ _ H). intros a Ha. apply (AG lo hi a Hin). lia. }
  unfold ATX_FP in R. unfold atx_tab. unfold TR_LATCH, ATX, ATX_F1, ATX_A1 in *.
  split; [apply (R 0x5fc7d0 0x5fc7d1); [cbn; tauto| lia| cbn; lia| exact HL]|].
  split; [apply (R 0x5fd1e8 0x5fd210); [cbn; tauto| lia| cbn [cells_size csize atexit_cells Nat.add]; lia| exact HT]|].
  split; [| exact HFIN].
  exists f1, a1. split; [apply (R 0x5fd210 0x5fd218); [cbn; tauto| lia| cbn; lia| exact HF]|].
  split; [apply (R 0x5fd310 0x5fd318); [cbn; tauto| lia| cbn; lia| exact HA]| exact HK].
Qed.

Lemma atx_ph_agree : forall m m' fin p1 p2, atx_ph m fin p1 p2 ->
  (forall lo hi (a : word), In (lo, hi) ATX_FP -> lo <= bv_unsigned a < hi -> m' a = m a) ->
  atx_ph m' fin p1 p2.
Proof. intros m m' fin p1 p2 (k & H) AG. exists k. exact (atx_tab_agree k m m' fin p1 p2 H AG). Qed.

