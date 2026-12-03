(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.

Open Scope Z_scope.

 
Definition TSWRITE_DEPTH_BA : Z := TrampSysStmt2SA.WRITE_DEPTH_A.

 
Definition STRERR_DEPTH_BA : Z := StrErrorStmtSA.STRERROR_DEPTH_A.

 
Lemma tsw_fit_bindA : TrampSysStmt2SA.WRITE_DEPTH_A <= TSWRITE_DEPTH_BA.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

 
Lemma str_fit_bindA : StrErrorStmtSA.STRERROR_DEPTH_A <= STRERR_DEPTH_BA.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
