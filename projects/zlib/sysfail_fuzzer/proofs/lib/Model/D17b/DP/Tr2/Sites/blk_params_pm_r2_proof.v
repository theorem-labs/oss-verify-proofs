(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Sites Require blk_params_pm_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require BlkApi.

Theorem blk_params_pm_r2_proof : blk_params_pm_r2.blk_params_pm_r2_stmt.
Proof. exact BlkApi.blk_params_pm. Qed.
