(*                           PROOF of SITE fwrite_stdout_proof_r2 (RULING R3.4) from the r2 walks of the fwrite stack
   (D17b/DP/F_fwrite_so_proof.fwrite_stdout_proof over F_fwrite / F_fwritex_* / F_stdio_write / F_stdout_write, w2 texts, built
   on 7706b902 over the r2 image). The site statement module is loaded as LibL1Sites.fwrite_stdout_proof_r2. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require F_fwrite_so F_fwrite_so_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import fwrite_stdout_proof_r2.

Theorem fwrite_stdout_proof_r2 : fwrite_stdout_proof_r2_stmt.
Proof.
  unfold fwrite_stdout_proof_r2_stmt. intros St get_so set_so.
  exact (F_fwrite_so_proof.fwrite_stdout_proof get_so set_so).
Qed.

(*              [Print Assumptions fwrite_stdout_proof_r2] runs in       's check file ChkL1Sites.v, not here (     gate). *)
