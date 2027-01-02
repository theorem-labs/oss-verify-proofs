(*                             SITE blk_setdict14_r2 (        R3,    ,    ), from 11-15 D17b/DU/Zd/ZdRdiSymLoU.v:775 (Theorem
   blk_setdict14), the statement word for word (it is image free: the model's deflateSetDictionary keeps the two block-boundary
   facts of a represented deflate state). Stated as a site because its 11-15 module cannot build on r2 yet:        (      )
   reports ZdRdiSymLoU -> ZdDeflResGU -> ZdDeflPostU -> ZdStmt2DU -> D17b/DslSpec/ArmStmtU, which names the 11-15 UBSan dsl_step.
   Proof owner:        (the 11-15 proof, once       's DU ZdStmt2DU port lets ZdRdiSymLoU build). Used by         's
   deflateSetDictionary_siteO_r2_proof (the slot_blk re-file, 11-15 A6PO.v l.584-588).
   Use as a Section Hypothesis named blk_setdict14_r2 : blk_setdict14_r2_stmt. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiBlkDefU.

Definition blk_setdict14_r2_stmt : Prop :=
  forall ds z zc d,
    ZdRdiDefU.dsk_rdi ds z -> ZdRdiBlkDefU.dsk_blk ds -> ZdRdiBlkDefU.dsk_blk (fst (Api14.deflateSetDictionary14_m ds zc d)).
