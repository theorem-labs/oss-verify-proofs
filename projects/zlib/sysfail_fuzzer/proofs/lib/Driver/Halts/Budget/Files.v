(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Pipe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker Frame.
Import ListNotations.

Local Opaque alloc_fd.
Local Lemma pipe_budget : check_ignores_budget arm_pipe2.
Proof.
  unfold check_ignores_budget. intros i eff m hi. cbn [arm_pipe2 ca_check].
  unfold check_pipe2, pipe2_model, pipe2_fdw, pipe2_fds1, pipe2_fdr.
  change (m_fds (BudgetTransfer.set_model_limit hi m)) with (m_fds m).
  change (m_pipes (BudgetTransfer.set_model_limit hi m)) with (m_pipes m).
  calc_limit.
Qed.

Definition calls : list CheckedArm :=
  [ arm_getcwd; arm_eventfd2; arm_epoll_create1; arm_epoll_ctl; arm_epoll_pwait; arm_dup; arm_dup3;
  arm_fcntl; arm_ioctl; arm_flock; arm_mkdirat; arm_unlinkat; arm_ftruncate; arm_faccessat;
  arm_openat; arm_close; arm_pipe2 ].

Lemma checked : Forall handles calls.
Proof.
  unfold calls. repeat lazymatch goal with
  | |- Forall _ (?arm :: _) => constructor;
      [ first [exact (or_intror pipe_budget) | right; unbudgeted_checker arm] | ]
  end. constructor.
Qed.

Lemma frames : Forall arm_frame calls.
Proof.
  unfold calls. repeat lazymatch goal with
  | |- Forall _ (?arm :: _) => constructor; [frame_case arm|]
  end. constructor.
Qed.
