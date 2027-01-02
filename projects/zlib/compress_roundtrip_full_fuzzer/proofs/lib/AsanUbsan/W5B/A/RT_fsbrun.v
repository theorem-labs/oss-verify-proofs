(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_fsbrun.v, from W5A md5                                  *)
(*             ,                   (FREE RTB lift).  NEW.
   `fsb_run L m m'`: the run from m to m' keeps every cell outside a gone set G viewable (wmono_off G), G misses the
   fake-stack box (fsb_miss), and the box keeps its contents (fsb_keep).  This is the form             's bridge
   rtb_carry_k reads, word for word.  It sits on RT_fsbmiss alone, so the free statements (RT_freestmt and
   downstream) can state it without the drain's files; free's wmono_out (RT_drain_ldefs) has the same body as
   wmono_off and converts. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells
  ubsan_halts.Lib.Step ubsan_halts.Lib.Arr ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

Definition fsb_run (L : layoutA) (m m' : word -> option byte) : Prop :=
  exists G, wmono_off G m m' /\ fsb_miss L G /\ fsb_keep L m m'.

Lemma wmono_wmono_off : forall G (m1 m2 m3 : word -> option byte),
  wmono asegs m1 m2 -> wmono_off G m2 m3 -> wmono_off G m1 m3.
Proof. intros G m1 m2 m3 W12 W23 x Hx Ho. exact (W23 x (W12 x Hx) Ho). Qed.

Lemma wmono_off_wmono : forall G (m1 m2 m3 : word -> option byte),
  wmono_off G m1 m2 -> wmono asegs m2 m3 -> wmono_off G m1 m3.
Proof. intros G m1 m2 m3 W12 W23 x Hx Ho. exact (W23 x (W12 x Hx Ho)). Qed.

Lemma fsb_run_refl : forall L (m : word -> option byte), fsb_run L m m.
Proof.
  intros L m. exists []. split; [exact (wmono_off_nil m m (wmono_refl asegs m))|].
  split; [exact (fsb_miss_nil L) | exact (fsb_keep_refl L m)].
Qed.

Lemma fsb_run_of_keep : forall L (m m' : word -> option byte), wmono asegs m m' -> fsb_keep L m m' -> fsb_run L m m'.
Proof.
  intros L m m' WM FK. exists []. split; [exact (wmono_off_nil m m' WM)|].
  split; [exact (fsb_miss_nil L) | exact FK].
Qed.

Lemma fsb_run_l : forall L (m1 m2 m3 : word -> option byte),
  wmono asegs m1 m2 -> fsb_keep L m1 m2 -> fsb_run L m2 m3 -> fsb_run L m1 m3.
Proof.
  intros L m1 m2 m3 WM FK (G & WG & FG & FK2). exists G. split; [exact (wmono_wmono_off G m1 m2 m3 WM WG)|].
  split; [exact FG | exact (fsb_keep_trans L m1 m2 m3 FK FK2)].
Qed.

Lemma fsb_run_r : forall L (m1 m2 m3 : word -> option byte),
  fsb_run L m1 m2 -> wmono asegs m2 m3 -> fsb_keep L m2 m3 -> fsb_run L m1 m3.
Proof.
  intros L m1 m2 m3 (G & WG & FG & FK) WM FK2. exists G. split; [exact (wmono_off_wmono G m1 m2 m3 WG WM)|].
  split; [exact FG | exact (fsb_keep_trans L m1 m2 m3 FK FK2)].
Qed.

(** two runs compose; the gone sets append *)
Lemma fsb_run_trans : forall L (m1 m2 m3 : word -> option byte),
  fsb_run L m1 m2 -> fsb_run L m2 m3 -> fsb_run L m1 m3.
Proof.
  intros L m1 m2 m3 (G1 & W1 & F1 & K1) (G2 & W2 & F2 & K2). exists (G1 ++ G2). split.
  - intros x Hx Ho. destruct (outside_app_l G1 G2 _ Ho) as [A B]. exact (W2 x (W1 x Hx A) B).
  - split; [exact (fsb_miss_app L G1 G2 F1 F2) | exact (fsb_keep_trans L m1 m2 m3 K1 K2)].
Qed.
