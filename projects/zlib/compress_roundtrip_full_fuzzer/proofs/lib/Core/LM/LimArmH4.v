(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimArmH4 —                   (LimMono, the mmap arm by hand).  NEW.
    ArmOK at table index 81 (mmap, sys 222), as LM/LimArmH2 does for mprotect:
    - forward: LM/LimMmap.limFm_81 (every budget gate is monotone in the limit);
    - reverse: LM/LimMmap.limFd_81 DOWN to the input's own limit, where the request is not refused, then limP_81 to
      read the output back as setlim L of it;
    - LimP: limP_81 below (the generic pass leaves [with_mmap_backing]'s case on MAP_NORESERVE folded; here it is
      unfolded and cased, and every branch keeps the limit by conversion).
                       (lps           four arms inserted, sys 34 / 99 / 114 / 287): mmap moved to index 84 and munmap
    (sys 215) is now at 81.  The statements [limP_81] and [armok_81] are kept and now name munmap, closed by the
    generic tactics with munmap's new [limF_81]; mmap's ArmOK is the new [armok_84], the former armok_81 proof over
    LM/LimMmap.limFm_84 / limFd_84 and LimArmP03.limP_84 (that file's statement at index 84, now mmap, proved by the
    MAP_NORESERVE case split above). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimUnf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTableDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimBrk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimMmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimArmP03.
Import ListNotations.

Lemma limP_81 : LimP (sa_spec (nth 81 spec_table dflt_arm)).
Proof. unfold spec_table, dflt_arm; cbn [nth sa_spec]; unfold LimP. limp_auto. Qed.

Lemma limF_81 : LimF (sa_spec (nth 81 spec_table (mkSpecArm 0%Z unmodeled))).
Proof. unfold spec_table; cbn [nth sa_spec]; unfold LimF. lim_auto2. Qed.

Lemma armok_81 : ArmOK (nth 81 spec_table dflt_arm).
Proof. exact (armok_of_FP _ limF_81 limP_81). Qed.

Lemma armok_84 : ArmOK (nth 84 spec_table dflt_arm).
Proof.
  split; [|split].
  - intros L i m o HL _ _ H. exact (limFm_84 L i m o HL H).
  - intros L i m o2 HL HR Hno H.
    set (L0 := vm_limit (m_vmmaps m)).
    assert (HR' : alloc_budget_refused_b i (setlim L0 (setlim L m)) = false).
    { rewrite setlim_setlim. rewrite (setlim_eta L0 m eq_refl). exact HR. }
    pose proof (limFd_84 L0 i (setlim L m) o2 HR' Hno H) as H1.
    rewrite setlim_setlim, (setlim_eta L0 m eq_refl) in H1.
    exists (setlim_o L0 o2). split; [exact H1|].
    destruct o2 as [x m2 evs|]; [|reflexivity]. cbn [setlim_o]. rewrite setlim_setlim.
    rewrite (setlim_eta L m2); [reflexivity|]. rewrite (limP_84 i (setlim L m) x m2 evs H). reflexivity.
  - exact limP_84.
Qed.
