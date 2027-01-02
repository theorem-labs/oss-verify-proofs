(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs Require Import Pipe.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker Frame.
Import ListNotations.

Definition calls : list CheckedArm :=
  [ arm_gettid; arm_socket; arm_socketpair; arm_bind; arm_listen; arm_accept; arm_connect;
  arm_getsockname; arm_getpeername; arm_sendto; arm_recvfrom; arm_setsockopt; arm_getsockopt;
  arm_shutdown; arm_sendmsg ].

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
