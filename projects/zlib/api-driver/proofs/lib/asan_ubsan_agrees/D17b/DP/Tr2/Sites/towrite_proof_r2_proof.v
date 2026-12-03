(*                           PROOF of SITE towrite_proof_r2 (RULING R3.4) from the r2 walk D17b/DP/Pf/F_vfprintf.towrite_proof
   (w2 text, built on 7706b902 over the r2 image). The site statement module is loaded as LibL1Sites.towrite_proof_r2. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_vfprintf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import towrite_proof_r2.

Theorem towrite_proof_r2 : towrite_proof_r2_stmt.
Proof. exact F_vfprintf.towrite_proof. Qed.

Print Assumptions towrite_proof_r2.
