(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.
Open Scope Z_scope.



Lemma gzv_top_depthsA :
  0 <= GzStackDepthsSA.DEFL_STACK_SA /\ GzStackDepthsSA.DEFL_STACK_SA mod 16 = 0
  /\ 0 <= GzStackDepthsSA.TMALLOC_STACK_SA /\ GzStackDepthsSA.TMALLOC_STACK_SA mod 16 = 0
  /\ 0 <= GzStackDepthsSA.FREE_STACK_SA /\ GzStackDepthsSA.FREE_STACK_SA mod 16 = 0
  /\ 0 <= TrampSysStmt2SAU.WRITE_DEPTH_A /\ TrampSysStmt2SAU.WRITE_DEPTH_A mod 16 = 0
  /\ 0 < GzStackDepthsSA.GZERROR_STACK_SA /\ GzStackDepthsSA.GZERROR_STACK_SA mod 16 = 0
  /\ 0 <= GzStackDepthsSA.MEMSET_STACK_SA /\ GzStackDepthsSA.MEMSET_STACK_SA mod 16 = 0
  /\ 0 <= GzStackDepthsSA.MEMCPY_STACK_SA /\ GzStackDepthsSA.MEMCPY_STACK_SA mod 16 = 0
  /\ 0 <= StrErrorStmtSAU.STRERROR_DEPTH_AU /\ StrErrorStmtSAU.STRERROR_DEPTH_AU mod 16 = 0
  /\ 0 <= GzStackDepthsSA.ERRNO_STACK_SA /\ GzStackDepthsSA.ERRNO_STACK_SA mod 16 = 0
  /\ 0 <= GzStackDepthsSA.GZVACATE_STACK_SA /\ GzStackDepthsSA.GZVACATE_STACK_SA mod 16 = 0
  /\ 0 <= GzStackDepthsSA.AMEMMOVE_STACK_SA /\ GzStackDepthsSA.AMEMMOVE_STACK_SA mod 16 = 0
  /\ 0 <= GzStackDepthsSA.ICVSN_STACK_SA /\ GzStackDepthsSA.ICVSN_STACK_SA mod 16 = 0.
Proof.
  repeat split; vm_compute; first [ reflexivity | (intro H; discriminate H) ].
Qed.
