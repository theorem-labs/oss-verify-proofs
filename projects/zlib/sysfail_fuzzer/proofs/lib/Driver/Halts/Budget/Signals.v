(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Pipe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker Frame.
Import ListNotations.

Definition calls : list CheckedArm :=
  [ arm_exit; arm_exit_group; arm_set_tid_address; arm_futex; arm_set_robust_list; arm_nanosleep;
  arm_clock_gettime; arm_clock_getres; arm_sched_setscheduler; arm_sched_getaffinity;
  arm_sched_yield; arm_tkill; arm_tgkill; arm_sigaltstack; arm_rt_sigaction; arm_rt_sigprocmask ].

Lemma checked : Forall handles calls.
Proof.
  unfold calls. repeat lazymatch goal with
  | |- Forall _ (?arm :: _) => constructor;
      [ first [solve [left; vm_compute; tauto] | right; unbudgeted_checker arm] | ]
  end. constructor.
Qed.

Lemma frames : Forall arm_frame calls.
Proof.
  unfold calls. repeat lazymatch goal with
  | |- Forall _ (?arm :: _) => constructor; [frame_case arm|]
  end. constructor.
Qed.
