(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimArmN —                    (LimMono on lps           the table indices no older arm file holds).  NEW.
    The 7706 table has 94 arms (sys 34 / 99 / 114 / 287 inserted), so these indices have no generated or hand lemma:
    - 77 (shutdown, sys 210) and 79 (recvmsg, sys 212, LimF only: its LimP is LimArmP03.limP_79): indices that before
      held brk and mremap, whose lemmas follow their arms (LM/LimTableDefs.armok_brk at 80, LM/LimMr at 82);
    - 90 getrandom (sys 278), 91 pwritev2 (sys 287, new), 92 clone3 (sys 435), 93 faccessat2 (sys 439).
    The same statements as the generated lemmas; the generic tactics where they close the arm (       's 7706
    measurement), LM/LimComp's compositional route where they do not (91, 93). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimUnf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimComp.
Import ListNotations.

Lemma limF_77 : LimF (sa_spec (nth 77 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimF. lim_auto2. Qed.

Lemma limP_77 : LimP (sa_spec (nth 77 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimP. limp_auto. Qed.

Lemma limF_79 : LimF (sa_spec (nth 79 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimF. lim_auto2. Qed.

Lemma limF_90 : LimF (sa_spec (nth 90 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimF. lim_auto2. Qed.

Lemma limP_90 : LimP (sa_spec (nth 90 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimP. limp_auto. Qed.

Lemma limF_91 : LimF (sa_spec (nth 91 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_comp_F. Qed.

Lemma limP_91 : LimP (sa_spec (nth 91 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_comp_P. Qed.

Lemma limF_92 : LimF (sa_spec (nth 92 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimF. lim_auto2. Qed.

Lemma limP_92 : LimP (sa_spec (nth 92 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimP. limp_auto. Qed.

Lemma limF_93 : LimF (sa_spec (nth 93 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_comp_F. Qed.

Lemma limP_93 : LimP (sa_spec (nth 93 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. lim_comp_P. Qed.
