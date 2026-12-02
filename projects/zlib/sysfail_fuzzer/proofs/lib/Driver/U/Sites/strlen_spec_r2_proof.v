(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_strlen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import strlen_spec_r2.

Theorem strlen_spec_r2 : strlen_spec_r2_stmt.
Proof.
  unfold strlen_spec_r2_stmt, strlen_post_r2. exact F_strlen.strlen_spec.
Qed.

Print Assumptions strlen_spec_r2.
