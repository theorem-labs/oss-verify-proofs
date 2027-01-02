(*                           PROOF of SITE strlen_spec_r2 (RULING R3.4) from the r2 walk D17b/DP/Pf/F_strlen.v (w2 text md5
   0cce39ac5e25, built on 7706b902 over the r2 image). The site statement module is loaded as LibL1Sites.strlen_spec_r2
   (in a seat's or      's tree: bind               with -Q to the logical root of your choice and change the From line). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require F_strlen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import strlen_spec_r2.

Theorem strlen_spec_r2 : strlen_spec_r2_stmt.
Proof. unfold strlen_spec_r2_stmt, strlen_post_r2. exact F_strlen.strlen_spec. Qed.

Print Assumptions strlen_spec_r2.
