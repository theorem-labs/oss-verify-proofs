(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/RtbaLawsA.v from live W5D/RtbaLawsA.v, md5                                  *)
(** * W5E.RtbaLawsA — three of AsmTopRtJ's runtime-law HTOP slots at RT := RTBA (      ,           ).  NEW.
    Each statement is AsmTopRtJ's Section hypothesis word for word at RT := RTBA, rt_ff5 := ff5_B and
    rt_slot5 := slot5_B.  Each proof is g-residue's RTB law (W5AB/RTB_rec) through RtbArA.art_rtba_rtb, because RTBA
    is RTB with ART strengthened by the layout link.
    - ART_ff5_slot_RTBA (L1), ART_live_place_RTBA and ART_live_ff_apart_RTBA;
    - ART_slot_place_RTBA (L2): RTB_rec's G7 apart form lacks AsmTopRtJ's RTA_SEGTOP <= f conjunct, added here from
      the FS block's grant (fsb_grant: SEGTOP_A <= l_FSB).
    NOT here: ART_flag_place, ART_sha, ART_allowB and AF (no RTB text yet, g-residue's price). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtEnvB0
  AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX AsanUbsan.ZL2W.RtM2FsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section LawsA.
(* r2 (RtbArA r3): RTBA is at a ceiling; r3 (RtbArA r4): and at the run's layout LAY *)
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).

Theorem ART_ff5_slot_RTBA : forall (Σ : rts RTBA) (m : mem), ART RTBA Σ m -> rt_frames RTBA Σ = [] ->
  slot5_B Σ (ff5_B Σ).
Proof. intros Σ m H F. exact (ART_ff5_slot_RTB Σ m (art_rtba_rtb Σ m H) F). Qed.

Theorem ART_live_place_RTBA : forall (Σ : rts RTBA) (m : mem) p n, ART RTBA Σ m -> In (p, n) (rt_live RTBA Σ) ->
  RTA_SEGTOP <= p /\ p + n <= rt_sp0 RTBA Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Proof. intros Σ m p n H I. exact (ART_live_place_RTB Σ m p n (art_rtba_rtb Σ m H) I). Qed.

Theorem ART_live_ff_apart_RTBA : forall (Σ : rts RTBA) (m : mem) p n f, ART RTBA Σ m -> In (p, n) (rt_live RTBA Σ) ->
  slot5_B Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
Proof. intros Σ m p n f H I S. exact (ART_live_ff_apart_RTB Σ m p n f (art_rtba_rtb Σ m H) I S). Qed.

(** L2 in AsmTopRtJ's form: RTB_rec's G7 apart form, plus RTA_SEGTOP <= f in the low case (the FS block's grant
    has SEGTOP_A <= l_FSB, and every class-5 frame is above l_FSB), and rta_ff_sh = 176 <= 256 *)
Theorem ART_slot_place_RTBA : forall (Σ : rts RTBA) (m : mem) f, ART RTBA Σ m -> slot5_B Σ f ->
  ((RTA_SEGTOP <= f /\ f + rta_ff_cls <= shad 0) \/ SHTOP <= f) /\ f + rta_ff_cls <= rt_sp0 RTBA Σ - STACK_WIN_X
  /\ (shad f + rta_ff_sh <= f \/ f + rta_ff_cls <= shad f).
Proof.
  intros Σ m f H Hs.
  pose proof (ART_slot_place_RTB Σ m f (art_rtba_rtb Σ m H) Hs) as (P1 & P2 & P3).
  assert (LB : RTA_SEGTOP <= f).
  { destruct Σ as [S g]. destruct H as ((HA & _) & _). destruct Hs as (p & Hp & ->).
    pose proof (fsb_grant S m HA) as G. unfold grant_ok in G. destruct G as (G0 & _ & _ & _ & G4).
    unfold FSB_B, RTA_SEGTOP, frame_addr, fsz. cbn [fst]. unfold SEGTOP_A in G4.
    change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880. lia. }
  unfold rta_ff_cls, rta_ff_sh, SHTOP in *.
  split; [| split; [exact P2|]].
  - destruct P1 as [P1|P1]; [left; split; [exact LB| exact P1]| right; exact P1].
  - destruct P3 as [P3|P3]; [left; lia| right; exact P3].
Qed.
End LawsA.
