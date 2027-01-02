(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimArmH3 — mmap-port            (LimMono, the five PATH arms, for       ).  NEW.
    The generic lim_auto2 cases every scrutinee of the fully unfolded arm up front, and on the path arms the cases
    multiply (      's measurement: past 250 s each).  Here LimF / LimP are proved COMPOSITIONALLY over lps's monad
    instead (Monad.v: pure / bind / unmodeled / choose / alt / emit / input / get_model / modify), one combinator lemma
    each, so every match is cased once, where it stands:
    - [limF_bind]: LimF c and LimF (k x) for every x give LimF (bind c k);
    - [limF_gm]: a continuation of [get_model] whose          is read only through fields [setlim] keeps
      ([k (setlim L m) = k m], by conversion: [reflexivity]) is LimF when each [k m] is;
    - [limF_modify]: a state update that commutes with [setlim] (every [with_X] but [with_vmmaps]);
    - [LimP] the same way, with [limP_modify] for the updates that keep the limit.
    The arms: table indices 10 / 12 / 13 / 27 / 89 = sys 35 unlinkat / 48 faccessat / 56 openat / 79 newfstatat /
    439 faccessat2, each [armok_k : ArmOK (nth k spec_table dflt_arm)] by LimTableDefs.armok_of_FP.
                       (lps         ): the combinator lemmas and the driver moved, unchanged in statement, to
    LM/LimComp (which adds the 7706 refusal forms the path arms now wrap), so this file imports it; the five
    per-spec lemmas keep their statements.  The table gained four arms (sys 34 / 99 / 114 / 287), so the indices of the
    tail now name other arms, statements kept: 10 mkdirat (sys 34) and 13 faccessat (sys 48) and 27 readlinkat
    (sys 78) by LimComp's arm tactics, 12 ftruncate (sys 46) and 89 prlimit64 (sys 261) by the generic tactics; the five
    path arms of before are at 11 / 13 / 14 / 28 / 93 (LM/LimArmP00, P01, F00, F01 and this file). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch Syscall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimUnf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimComp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTableDefs.
Import ListNotations.

(** ** the five specs, at every argument *)
Lemma limF_unl : forall d p fl, LimF (unlinkat_spec d p fl).
Proof. intros d p fl. repeat limc_step. Qed.
Lemma limP_unl : forall d p fl, LimP (unlinkat_spec d p fl).
Proof. intros d p fl. repeat limp_step. Qed.

Lemma limF_fac : forall d p mo, LimF (faccessat_spec d p mo).
Proof. intros d p mo. repeat limc_step. Qed.
Lemma limP_fac : forall d p mo, LimP (faccessat_spec d p mo).
Proof. intros d p mo. repeat limp_step. Qed.

Lemma limF_opn : forall d p fl, LimF (openat_spec d p fl).
Proof. intros d p fl. repeat limc_step. Qed.
Lemma limP_opn : forall d p fl, LimP (openat_spec d p fl).
Proof. intros d p fl. repeat limp_step. Qed.

(*          lps 7706's newfstatat_spec takes the stat buffer word too (four arguments) *)
Lemma limF_nst : forall d p b fl, LimF (newfstatat_spec d p b fl).
Proof. intros d p b fl. repeat limc_step. Qed.
Lemma limP_nst : forall d p b fl, LimP (newfstatat_spec d p b fl).
Proof. intros d p b fl. repeat limp_step. Qed.

Lemma limF_fa2 : forall d p mo fl, LimF (faccessat2_spec d p mo fl).
Proof. intros d p mo fl. repeat limc_step. Qed.
Lemma limP_fa2 : forall d p mo fl, LimP (faccessat2_spec d p mo fl).
Proof. intros d p mo fl. repeat limp_step. Qed.

(** ** the table arms: each row applies its spec to the input's own argument words *)
Ltac lim_row F :=
  unfold spec_table; cbn [nth sa_spec]; intros L i m o H; exact (F _ _ _ L i m o H).
Ltac lim_rowP P :=
  unfold spec_table; cbn [nth sa_spec]; intros i m y m' evs H; exact (P _ _ _ i m y m' evs H).

Lemma limF_10 : LimF (sa_spec (nth 10 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_comp_F. Qed.
Lemma limP_10 : LimP (sa_spec (nth 10 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_comp_P. Qed.
Lemma limF_12 : LimF (sa_spec (nth 12 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimF. lim_auto2. Qed.
Lemma limP_12 : LimP (sa_spec (nth 12 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimP. limp_auto. Qed.
Lemma limF_13 : LimF (sa_spec (nth 13 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_row limF_fac. Qed.
Lemma limP_13 : LimP (sa_spec (nth 13 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_rowP limP_fac. Qed.
Lemma limF_27 : LimF (sa_spec (nth 27 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_comp_F. Qed.
Lemma limP_27 : LimP (sa_spec (nth 27 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_comp_P. Qed.
Lemma limF_89 : LimF (sa_spec (nth 89 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimF. lim_auto2. Qed.
Lemma limP_89 : LimP (sa_spec (nth 89 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimP. limp_auto. Qed.

Lemma armok_10 : ArmOK (nth 10 spec_table dflt_arm).
Proof. exact (armok_of_FP _ limF_10 limP_10). Qed.
Lemma armok_12 : ArmOK (nth 12 spec_table dflt_arm).
Proof. exact (armok_of_FP _ limF_12 limP_12). Qed.
Lemma armok_13 : ArmOK (nth 13 spec_table dflt_arm).
Proof. exact (armok_of_FP _ limF_13 limP_13). Qed.
Lemma armok_27 : ArmOK (nth 27 spec_table dflt_arm).
Proof. exact (armok_of_FP _ limF_27 limP_27). Qed.
Lemma armok_89 : ArmOK (nth 89 spec_table dflt_arm).
Proof. exact (armok_of_FP _ limF_89 limP_89). Qed.
