(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Pipe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker Frame.
Import ListNotations.

Definition calls : list CheckedArm :=
  [ arm_setgid; arm_setuid; arm_setresuid; arm_setresgid; arm_setsid; arm_getgroups; arm_setgroups;
  arm_uname; arm_prctl; arm_gettimeofday; arm_getpid; arm_getuid; arm_geteuid; arm_getgid;
  arm_getegid ].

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
