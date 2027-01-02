(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5bb-carry (          , class-5 contract pkg-both-p3-r3): W5BB/RTB_rec.v, RT-both, from g-residue W5AB/RTB_rec.v md5                                  by                     (counted rules; the RT-ASan env terms replaced by their RT-both values) *)
(* g-residue (          ,           s3: the product runtime record        instantiates).  NEW.
   RTB : rt_sig over             's product runtime rtsB = rtsA * fsst (RT_B 3a1a5cf8, a read-only DEP): ART := ART_B,
   rt_frames := frames_B (the class-5 frames, read off the flags), the A-world fields of the first component for the
   rest.  Then       's named runtime laws at RTB (DrvTRunA4 l.237-251):
     L1 ART_ff5_slot, L2 ART_slot_place (in the APART form of my G7 finding: the fake stack may map below the low
     shadow, where a slot lies below shad 0 and its shadow above it), L3 ART_vsh_reset (RT_vshB), L4 ART_fs_det
     (RT_B.ART_fs_det_B), ART_live_place, ART_live_ff_apart.  ART_sha and art_facts RTB are not here (priced in the note). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_vshB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the product runtime record *)
Definition RTB : rt_sig :=
  mkRTS rtsB ART_B (fun B mo => ARTM_A (fst B) mo) live_B frames_B (fun B => rtA_allow (fst B)) sp0_B
    (fun B => rtA_credit (fst B)) (fun B => l_vsh (lay (fst B))).

(** L1: with no class-5 frame out, the next slot is a slot *)
Theorem ART_ff5_slot_RTB : forall (B : rts RTB) (m : mem), ART RTB B m -> rt_frames RTB B = [] -> slot5_B B (ff5_B B).
Proof.
  intros B m _ _. unfold ff5_B, slot5_B.
  destruct (scan_from (fss_flags (snd B)) 512 (fss_hint (snd B)) 512) as [j|].
  - exists ((fss_hint (snd B) + Z.of_nat j) mod 512). split; [apply Z.mod_pos_bound; lia| reflexivity].
  - exists 0. split; [lia| reflexivity].
Qed.

(** L2, the APART form (G7): a class-5 slot lies apart from the shadow region, in the stack window's floor, and apart
    from its own shadow *)
Theorem ART_slot_place_RTB : forall (B : rts RTB) (m : mem) f, ART RTB B m -> slot5_B B f ->
  (f + 2048 <= shad 0 \/ shad UTOP <= f) /\ f + 2048 <= rt_sp0 RTB B - STACK_WIN
  /\ (shad f + 256 <= f \/ f + 2048 <= shad f).
Proof.
  intros [S g] m f (HA & _) (p & Hp & ->). cbn [rt_sp0 RTB fst]. unfold sp0_B, FSB_B. cbn [fst].
  pose proof (fsb_grant S m HA) as G.
  unfold grant_ok, l_ACEIL, STACK_WIN, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in G.
  unfold STACK_WIN, frame_addr, fsz. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880.
  unfold shad, SHB, UTOP. change (0 / 8) with 0. change (0x800000000000 / 8) with 17592186044416.
  destruct G as (G0 & G1 & G2 & G3 & G4).
  split; [| split; [lia|]].
  - destruct G3 as [G3|G3]; [left; lia| right; lia].
  - destruct G3 as [G3|G3].
    + right. Z.div_mod_to_equations. lia.
    + left. Z.div_mod_to_equations. lia.
Qed.

(** L3 at RTB *)
Theorem ART_vsh_reset_RTB : forall (B : rts RTB) (m : mem), ART RTB B m ->
  (forall a, rt_ceil RTB B <= a -> a + 8 <= USTACK_TOP -> a mod 8 = 0 -> bytes_at asegs m (shad a) [z8]) ->
  exists B', ART RTB B' m /\ rt_vsh RTB B' = [] /\ rt_live RTB B' = rt_live RTB B
             /\ rt_frames RTB B' = rt_frames RTB B /\ rt_sp0 RTB B' = rt_sp0 RTB B.
Proof. intros B m H Z. exact (ART_vsh_reset_B B m H Z). Qed.

(** L4 at RTB *)
Theorem ART_fs_det_RTB : forall (B1 B2 : rts RTB) (m : mem), ART RTB B1 m -> ART RTB B2 m ->
  rt_frames RTB B1 = rt_frames RTB B2.
Proof. intros B1 B2 m H1 H2. exact (ART_fs_det_frames_B B1 B2 m H1 H2). Qed.

(**       's ART_live_place and ART_live_ff_apart at RTB *)
Theorem ART_live_place_RTB : forall (B : rts RTB) (m : mem) p n, ART RTB B m -> In (p, n) (rt_live RTB B) ->
  SEGTOP_A <= p /\ p + n <= rt_sp0 RTB B - STACK_WIN /\ (p + n <= shad 0 \/ shad UTOP <= p).
Proof.
  intros B m p n H Hin. destruct (live_place_B B m p n H Hin) as (P1 & P2 & P3).
  unfold SEGTOP_A, STACK_WIN. cbn [fst snd].
  split; [exact P1|]. split; [exact P2| exact P3].
Qed.

Theorem ART_live_ff_apart_RTB : forall (B : rts RTB) (m : mem) p n f, ART RTB B m -> In (p, n) (rt_live RTB B) ->
  slot5_B B f -> p + n <= f \/ f + 2048 <= p.
Proof. intros B m p n f H Hin Hs. exact (live_ff_apart_B B m p n f H Hin Hs). Qed.
