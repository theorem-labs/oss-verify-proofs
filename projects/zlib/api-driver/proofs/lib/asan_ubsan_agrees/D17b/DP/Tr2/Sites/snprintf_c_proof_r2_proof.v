(*                           PROOF of SITE snprintf_c_proof_r2 (RULING R3.4) from the r2 walks of the printf stack
   (D17b/DP/Pf/Pf_iface.snprintf_c_proof over F_snprintf / F_vsnprintf / ..., w2 texts, built on 7706b902 over the r2 image).
   The site statement module is loaded as LibL1Sites.snprintf_c_proof_r2. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import snprintf_c_proof_r2.

Theorem snprintf_c_proof_r2 : snprintf_c_proof_r2_stmt.
Proof. exact Pf_iface.snprintf_c_proof. Qed.

(*              [Print Assumptions snprintf_c_proof_r2] runs in       's check file ChkL1Sites.v, not here (     gate). *)
