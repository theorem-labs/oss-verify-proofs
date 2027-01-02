(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimArmH —                   (LimMono, the HMISS arms by hand).  NEW.
    ArmOK at table indices the generic pass left open, each by its own proof:
    - 20 (readv): LimF by lim_auto3 (lim_fin3's congruence closes the "scatter <> None" leaves); LimP is the generic
      LimArmP00.limP_20;
    - 45 (rt_sigprocmask): LimF by lim_auto3 (LimComm.sdm_setlim commutes the mask install); LimP by limp_auto and
      LimComm.sdm_limit.
                       (lps           four arms inserted, sys 34 / 99 / 114 / 287): the statements are kept; index 20
    is now write (sys 64), whose LimF is LM/LimComp's compositional lim_comp_F, and index 45 is now tgkill (sys 131),
    closed by the generic lim_auto2 / limp_auto (with G2's regenerated LM/LimUnf); readv and rt_sigprocmask moved to
    21 / 48 (LM/LimArmF01, LimArmF03, LimArmP02). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimUnf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimComp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTableDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimArmP00.
Import ListNotations.

Lemma limF_20h : LimF (sa_spec (nth 20 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_comp_F. Qed.

Lemma limF_45h : LimF (sa_spec (nth 45 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimF. lim_auto2. Qed.

Lemma limP_45h : LimP (sa_spec (nth 45 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimP. limp_auto. Qed.

Lemma armok_20 : ArmOK (nth 20 spec_table dflt_arm).
Proof. exact (armok_of_FP _ limF_20h limP_20). Qed.

Lemma armok_45 : ArmOK (nth 45 spec_table dflt_arm).
Proof. exact (armok_of_FP _ limF_45h limP_45h). Qed.
