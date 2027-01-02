(*           (                           )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan
           , lps         ) of         D17b/AU21e/CkA/AdlA_closed.v (md5                                 ) by           's
   mkone recipe (relabel_a1: no change; repath_a1 only), names kept (   (c)). *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require Import CkAIface AdlA_wrap AdlA_z AdlA_comb.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Theorem adler32_z_A : adler32_z_stmtA. Proof. exact adler32_z_proofA. Qed.
Theorem adler32_z_null_A : adler32_z_null_stmtA. Proof. exact adler32_z_null_proofA. Qed.
Theorem adler32_A : adler32_stmtA. Proof. exact (adler32_proofA adler32_z_proofA). Qed.
Theorem adler32_null_A : adler32_null_stmtA. Proof. exact (adler32_null_proofA adler32_z_null_proofA). Qed.
Theorem adler32_combine_A : adler32_combine_stmtA. Proof. exact adler32_combine_proofA. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
