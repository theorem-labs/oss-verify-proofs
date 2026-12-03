(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Pipe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker Frame.
Import ListNotations.

Definition calls : list CheckedArm :=
  [ arm_recvmsg; arm_brk; arm_munmap; arm_mremap; arm_clone; arm_mmap; arm_mprotect; arm_madvise;
  arm_accept4; arm_wait4; arm_prlimit64; arm_getrandom; arm_pwritev2; arm_clone3; arm_faccessat2 ].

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
