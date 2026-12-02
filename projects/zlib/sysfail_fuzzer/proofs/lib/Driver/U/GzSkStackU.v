(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface.
Open Scope Z_scope.

Definition GZREWIND_STACK_SU : Z := 16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK.
Definition GZSEEK64_STACK_SU : Z := 32 + (48 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK).
Definition GZSEEK_STACK_SU : Z := GZSEEK64_STACK_SU.

 
Lemma GZREWIND_STACK_SU_val : GZREWIND_STACK_SU = 8208.
Proof. reflexivity. Qed.
Lemma GZSEEK64_STACK_SU_val : GZSEEK64_STACK_SU = 8272.
Proof. reflexivity. Qed.
Lemma GZSEEK_STACK_SU_val : GZSEEK_STACK_SU = 8272.
Proof. reflexivity. Qed.

 
Lemma GZSEEK64_STACK_SU_rewind : 32 + GZREWIND_STACK_SU <= GZSEEK64_STACK_SU.
Proof. unfold GZSEEK64_STACK_SU, GZREWIND_STACK_SU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK. lia. Qed.
