(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/RtcArA.v from live W5D/RtcArA.v, md5                                  *)
(** * W5E.RtcArA —                   (                  RTC, a runtime for the zlib call).  NEW.
    RTCA: W5AB/RTC_rec's RTC with the A5 instance's link, as W5D/RtbArA's RTBA is RTB with it:
      ART_CA B m := ART_C B m /\ lay_link B /\ drv_consts m,   rt_frames := frames_C (A-world frames, then class 5).
    The BOUNDARY with RTBA at a zlib call's env points (             , (B0)-(B2)):
    - (B0) [ASTA] reads only rt_allow and ARTM, the same at RTBA and RTCA, so J's ghost is the same (by conversion);
    - (B1) [envAX_BA_CA] / [envAX_CA_BA]: envAX at RTBA's fields <-> at RTCA's (only ART and rt_frames differ; envAX's
      `incl (rt_frames Σ) [(rcX_ff c, 5)]` forces RTCA's A-world frames to be [], RTC_rec.frames_C_held_nil);
      [envAXS_BA_CA] / [envAXS_CA_BA] the same at a named state (the glue's link);
    - (B2) [ffheldAX_BA_CA] / [ffheldAX_CA_BA]: the K stream home's held frame, the same way. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB
  AsanUbsan.ZL2W.RtEnvBX.
Import ListNotations.
Open Scope Z_scope.

Section RTCA.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Context {LAY : layoutA}.

Definition ART_CA (B : rtsB) (m : mem) : Prop := ART_C B m /\ @lay_link CE__ AR__ LAY B /\ drv_consts m.

Definition RTCA : rt_sig :=
  mkRTS rtsB ART_CA (fun B mo => ARTM_A (fst B) mo) live_B frames_C (fun B => rtA_allow (fst B)) sp0_B
    (fun B => rtA_credit (fst B)) (fun B => l_vsh (lay (fst B))).

Local Notation RTBA := (@RTBA CE__ AR__ LAY).

(** ** the states *)
Lemma ART_BA_CA : forall B m, ART RTBA B m -> ART RTCA B m.
Proof. intros B m (HB & Hl & Hd). exact (conj (ART_B_C B m HB) (conj Hl Hd)). Qed.

Lemma ART_CA_BA : forall B m, ART RTCA B m -> frames (fst B) = [] -> ART RTBA B m.
Proof. intros B m (HC & Hl & Hd) E. exact (conj (ART_C_B B m HC E) (conj Hl Hd)). Qed.

Lemma ART_BA_frames : forall B m, ART RTBA B m -> rt_frames RTCA B = rt_frames RTBA B.
Proof. intros B m (HB & _ & _). exact (frames_C_nil B (ART_B_frames_nil B m HB)). Qed.

Lemma ART_CA_held : forall B m ff, ART RTCA B m -> incl (rt_frames RTCA B) [(ff, 5%nat)] ->
  ART RTBA B m /\ rt_frames RTCA B = rt_frames RTBA B.
Proof.
  intros B m ff (HC & Hl & Hd) Hinc. destruct (ART_C_held B m ff HC Hinc) as (HB & E).
  exact (conj (conj HB (conj Hl Hd)) E).
Qed.

(** (B0) the ghost: ASTA is the same at both *)
Lemma ASTA_BA_CA : forall (Σ : rtsB) PMc Pm c, ASTA RTBA Σ PMc Pm c <-> ASTA RTCA Σ PMc Pm c.
Proof. intros Σ PMc Pm c. split; intro H; exact H. Qed.

(** ** (B1) the env, at the instance's class-5 fields *)
Section Env.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable rt_slot5 : rtsB -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rtsB -> Z -> Z.
Variable rt_allowB : rtsB -> Prop.

Local Notation envB := (@envAX St ptr addr rtsB (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA)
                         rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation envC := (@envAX St ptr addr rtsB (ART RTCA) (rt_live RTCA) (rt_frames RTCA) (rt_sp0 RTCA) (rt_ceil RTCA)
                         rt_slot5 rt_cstatic rt_flag5 rt_allowB).

Theorem envAX_BA_CA : forall c s m O sp tp lo, envB c s m O sp tp lo -> envC c s m O sp tp lo.
Proof.
  intros c s m O sp tp lo (Σ & HA & Hrest). exists Σ.
  rewrite (ART_BA_frames Σ m HA). exact (conj (ART_BA_CA Σ m HA) Hrest).
Qed.

Theorem envAX_CA_BA : forall c s m O sp tp lo, envC c s m O sp tp lo -> envB c s m O sp tp lo.
Proof.
  intros c s m O sp tp lo (Σ & HA & Hrest). exists Σ.
  destruct Hrest as (H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & Hinc & Hrest2).
  destruct (ART_CA_held Σ m (rcX_ff c) HA Hinc) as (HB & E).
  rewrite E in Hinc.
  exact (conj HB (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10
           (conj Hinc Hrest2))))))))))).
Qed.

Local Notation envSB := (@envAXS St ptr addr rtsB (ART RTBA) (rt_live RTBA) (rt_frames RTBA) (rt_sp0 RTBA) (rt_ceil RTBA)
                          rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation envSC := (@envAXS St ptr addr rtsB (ART RTCA) (rt_live RTCA) (rt_frames RTCA) (rt_sp0 RTCA) (rt_ceil RTCA)
                          rt_slot5 rt_cstatic rt_flag5 rt_allowB).

Theorem envAXS_BA_CA : forall Σ c s m O sp tp lo, envSB Σ c s m O sp tp lo -> envSC Σ c s m O sp tp lo.
Proof.
  intros Σ c s m O sp tp lo (HA & Hrest).
  unfold envAXS. rewrite (ART_BA_frames Σ m HA). exact (conj (ART_BA_CA Σ m HA) Hrest).
Qed.

Theorem envAXS_CA_BA : forall Σ c s m O sp tp lo, envSC Σ c s m O sp tp lo -> envSB Σ c s m O sp tp lo.
Proof.
  intros Σ c s m O sp tp lo (HA & Hrest).
  destruct Hrest as (H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & Hinc & Hrest2).
  destruct (ART_CA_held Σ m (rcX_ff c) HA Hinc) as (HB & E).
  rewrite E in Hinc.
  exact (conj HB (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10
           (conj Hinc Hrest2))))))))))).
Qed.

(** ** (B2) the K stream home's held frame *)
Local Notation heldB := (@ffheldAX St rtsB (ART RTBA) (rt_frames RTBA) rt_flag5).
Local Notation heldC := (@ffheldAX St rtsB (ART RTCA) (rt_frames RTCA) rt_flag5).

Theorem ffheldAX_BA_CA : forall c s m FF, heldB c s m FF -> heldC c s m FF.
Proof.
  intros c s m FF (EF & Σ & HA & Hfr & Hfl). split; [exact EF|]. exists Σ.
  rewrite (ART_BA_frames Σ m HA). exact (conj (ART_BA_CA Σ m HA) (conj Hfr Hfl)).
Qed.

Theorem ffheldAX_CA_BA : forall c s m FF, heldC c s m FF -> heldB c s m FF.
Proof.
  intros c s m FF (EF & Σ & HA & Hfr & Hfl). split; [exact EF|]. exists Σ.
  assert (Hinc : incl (rt_frames RTCA Σ) [(FF, 5%nat)]) by (rewrite Hfr; apply incl_refl).
  destruct (ART_CA_held Σ m FF HA Hinc) as (HB & E). rewrite E in Hfr.
  exact (conj HB (conj Hfr Hfl)).
Qed.
End Env.
End RTCA.
