(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require F_tramp_sys_fcntl.
Local Open Scope Z_scope.

Lemma sign_extend fd : -2^31 <= fd < 2^31 -> sx32 (Z_to_bv 64 fd) = Z_to_bv 64 fd.
Proof.
  intro bounds. apply bv_eq. rewrite (F_tramp_sys_fcntl.fcntl_sx32_int fd bounds).
  rewrite Z_to_bv_unsigned. reflexivity.
Qed.
