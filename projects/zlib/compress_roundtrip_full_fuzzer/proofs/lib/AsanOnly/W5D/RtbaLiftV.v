(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.RtbaLiftV —                   (               owed list for axtw;           s3: MSET at RTBA and H_VER).
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    NEW.                's W5D/RtcaLiftV pattern at RT := RTBA:
    - [rtba_asan_memsetV] / [rtba_asan_memcpyV] : I_lift2V's asan_memset_liftV / asan_memcpy_liftV at RTBA, with
      AF := RtbaSlotsA.AF_RTBA, RIP := R_isPoisoned.rip_proof, AF_IC by ART RTBA -> ART_B -> ART_A -> rta_ic, and AF_SHW
      by rta_shw on the A part with the class-5 frames by RtcaLiftV.rtc_shw_frame5 (at ART_C, from ART_B by
      RTC_rec.ART_B_C); RTBA's frames are frames_B, so there is no A-frame case.
    - [H_VER_RTBA] / [H_VER_RTCA] : `acc asegs m         1` (RtM2ZDefsA.RZA_VERSION =        ) from ART_A's static_acc,
      CS_ACC's H_VER row (       ,        ) (            's,           ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memcpyw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memsetw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memchrw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_strnlenw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_artfacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_icfacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iclifts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift2V.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtcArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.RtcaLiftV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.

(** H_VER from ART_A (the static_acc row (       ,        )) *)
Lemma h_ver_A : forall S m, ART_A S m -> acc asegs m (symaddr (RtSymsA.sec_rodata + 0x10e20)) 1.
Proof.
  intros S m HA. apply (rta_acc_static_cs S m HA ((symaddr (RtSymsA.sec_rodata + 0x10e20)), (symaddr (RtSymsA.sec_rodata + 0x10e24)))); [| cbn; lia | cbn; lia].
  unfold CS_ACC. solve [repeat (first [left; reflexivity | right])].
Qed.

Section RtbaLift.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}.
Context {LAY : layoutA}.
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).
Local Notation RTCA := (@RtcArA.RTCA CE__ AR__ LAY).

Lemma rtba_ART_A : forall (B : rts RTBA) (m : mem), ART RTBA B m -> ART_A (fst B) m.
Proof. intros B m H. exact (proj1 (art_rtba_rtb B m H)). Qed.

Lemma rtba_ic : forall (B : rts RTBA) (m : mem), ART RTBA B m ->
  icells m /\ icells_ms m /\ icells_mc m /\ icells_sn m /\ m2s_cells m.
Proof. intros B m H. exact (rta_ic (fst B) m (rtba_ART_A B m H)). Qed.

Lemma rtba_shw : forall (B : rts RTBA) (m : mem) p n, ART RTBA B m -> 0 < n ->
  rng_class RTBA B p n -> qc_words m p n /\ region_in_mem p n.
Proof.
  intros B m p n H Hn RC.
  pose proof (rtba_ART_A B m H) as HA.
  destruct RC as [RC|[RC|RC]].
  - apply (rta_shw (fst B) m p n HA Hn). left. exact RC.
  - destruct RC as (f & k & Hin & H1 & H2).
    change (In (f, k) (frames_B B)) in Hin.
    exact (RtcaLiftV.rtc_shw_frame5 B m f k p n (ART_B_C B m (art_rtba_rtb B m H)) Hin H1 H2 ltac:(lia)).
  - apply (rta_shw (fst B) m p n HA Hn). right. right. exact RC.
Qed.

(** MSET at RTBA (and memcpy with it) *)
Theorem rtba_asan_memsetV : memset_icontractV RTBA e_asan_memset.
Proof. exact (asan_memset_liftV RTBA RtbaSlotsA.AF_RTBA rip_proof rtba_ic rtba_shw). Qed.

Theorem rtba_asan_memcpyV : memcpy_icontractV RTBA e_asan_memcpy.
Proof. exact (asan_memcpy_liftV RTBA RtbaSlotsA.AF_RTBA rip_proof rtba_ic rtba_shw). Qed.

(** H_VER at RTBA and at RTCA *)
Theorem H_VER_RTBA : forall (Σ : rts RTBA) (m : mem), ART RTBA Σ m -> acc asegs m (symaddr (RtSymsA.sec_rodata + 0x10e20)) 1.
Proof. intros Σ m H. exact (h_ver_A (fst Σ) m (rtba_ART_A Σ m H)). Qed.

Theorem H_VER_RTCA : forall (Σ : rts RTCA) (m : mem), ART RTCA Σ m -> acc asegs m (symaddr (RtSymsA.sec_rodata + 0x10e20)) 1.
Proof. intros Σ m H. exact (h_ver_A (fst Σ) m (ART_C_A Σ m (proj1 H))). Qed.
End RtbaLift.
