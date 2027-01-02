(*                        for        (                    ): PROOF of the R3 site blk_params_pm_r2
   (                                ,          , md5         ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.blk_params_pm_r2_proof (   ). The statement is word for word the 11-15
   Theorem D17b/DslSpec/BlkApi.v:33 blk_params_pm;       builds that module (after the     re-point), so the proof is the
   11-15 lemma itself (      's route a). Image free; no Section hypotheses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require blk_params_pm_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BlkApi.

Theorem blk_params_pm_r2_proof : blk_params_pm_r2.blk_params_pm_r2_stmt.
Proof. exact BlkApi.blk_params_pm. Qed.
