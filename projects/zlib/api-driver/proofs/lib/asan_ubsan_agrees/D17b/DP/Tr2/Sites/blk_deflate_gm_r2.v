(*                                 SITE blk_deflate_gm_r2 (        R3,    ,    ,    ), from 11-15 D17b/DU/Zd/ZdRdiSymLoU.v:782
   (Theorem blk_deflate_gm), the statement word for word (image free: the model's deflate_gm keeps the two block-boundary facts
   of a represented deflate state, for any flush f >= 0). Stated as a site because its 11-15 module cannot build on r2 yet: its
   cone D17b/DU/Zd {ZdZbCoreU, ZdDeflResGU, ZdCpTopU, ZdZbTopU, ZdRows14U, ZdRdiLf2U} is not in       at        (              
   ZdRdiSymLoU -> ZdDeflResGU -> ZdDeflPostU -> ZdStmt2DU -> D17b/DslSpec/ArmStmtU; the sibling site blk_setdict14_r2 states the
   same reason). Proof owner:        (the 11-15 proof, once ZdRdiSymLoU builds on r2). Used by             's
   deflate_push_site_r2 proof (the slot_blk re-file after deflate, 11-15 P_dpushO.v l.925-930).
   Use as a Section Hypothesis named blk_deflate_gm_r2 : blk_deflate_gm_r2_stmt.
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.blk_deflate_gm_r2 (   ). *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiBlkDefU.
Open Scope Z_scope.

Definition blk_deflate_gm_r2_stmt : Prop :=
  forall gzh ds z zc f, 0 <= f ->
    ZdRdiDefU.dsk_rdi ds z -> ZdRdiBlkDefU.dsk_blk ds -> ZdRdiBlkDefU.dsk_blk (fst (DeflateGz.deflate_gm gzh ds zc f)).
