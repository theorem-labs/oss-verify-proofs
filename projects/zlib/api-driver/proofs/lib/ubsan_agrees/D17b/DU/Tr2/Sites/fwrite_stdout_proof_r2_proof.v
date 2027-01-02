(*                              PROOF of the UBSan SITE fwrite_stdout_proof_r2 (RULING R3.4;                                                ) from the r2 UBSan walks of the
   L1 layer (D17b/DU texts of w2, built on          over the r2 UBSan image,        round l1c). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require F_fwrite_so F_fwrite_so_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import fwrite_stdout_proof_r2.

Theorem fwrite_stdout_proof_r2 : fwrite_stdout_proof_r2_stmt.
Proof.
  unfold fwrite_stdout_proof_r2_stmt. intros St get_so set_so. exact (F_fwrite_so_proof.fwrite_stdout_proof get_so set_so).
Qed.

(*              [Print Assumptions fwrite_stdout_proof_r2] runs in       's check file ChkL1Sites.v, not here (     gate). *)
