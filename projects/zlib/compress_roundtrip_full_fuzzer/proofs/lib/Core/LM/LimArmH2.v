(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimArmH2 —                   (LimMono, the budgeted mm arms by hand).  NEW.
    ArmOK at table index 85 (mprotect, sys 226), as LimTableDefs.armok_brk does for brk:
    - forward: LimMm.limFm_85 (the budget gate is monotone in the limit);
    - reverse: LimMm.limFd_85 (DOWN to the input's own limit, where the request is not refused) from setlim L m to
      m, then the limit preservation limP_85 (LimArmP03) to read the output back as setlim L of it;
    - LimP: LimArmP03.limP_85.
                       (lps         ): the table gained four arms (sys 34 / 99 / 114 / 287), so mprotect (sys 226) moved from table index 82 to 85; every index of this file (statements and names) follows it. Its LimP is LimArmP03.limP_85 (that file's statement at index 85, which is now mprotect). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTableDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimBrk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimMm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimArmP03.
Import ListNotations.

Lemma armok_85 : ArmOK (nth 85 spec_table dflt_arm).
Proof.
  split; [|split].
  - intros L i m o HL _ _ H. exact (limFm_85 L i m o HL H).
  - intros L i m o2 HL HR Hno H.
    set (L0 := vm_limit (m_vmmaps m)).
    assert (HR' : alloc_budget_refused_b i (setlim L0 (setlim L m)) = false).
    { rewrite setlim_setlim. rewrite (setlim_eta L0 m eq_refl). exact HR. }
    pose proof (limFd_85 L0 i (setlim L m) o2 HR' Hno H) as H1.
    rewrite setlim_setlim, (setlim_eta L0 m eq_refl) in H1.
    exists (setlim_o L0 o2). split; [exact H1|].
    destruct o2 as [x m2 evs|]; [|reflexivity]. cbn [setlim_o]. rewrite setlim_setlim.
    rewrite (setlim_eta L m2); [reflexivity|]. rewrite (limP_85 i (setlim L m) x m2 evs H). reflexivity.
  - exact limP_85.
Qed.
