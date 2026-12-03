(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ZBridge.

Local Open Scope Z_scope.

Lemma hnz_input_word_add (inp k : Z) :
  Z_to_bv 64 (inp mod 2^64 + k) = Z_to_bv 64 (inp + k).
Proof.
  apply ZBridge.Z_to_bv_eqm. apply Z.add_mod_idemp_l; discriminate.
Qed.
