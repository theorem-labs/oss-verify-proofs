(*                                 SITE blk_prime14_r2 (        R3,    ,    ,    ), from 11-15 D17b/DU/Zd/ZdRdiSymLoU.v:734 (Theorem
   blk_prime14), the statement word for word (it is image free: the model's deflatePrime keeps the block-boundary facts of a
   represented deflate state). Stated as a site because its 11-15 module cannot build on r2 yet (the same chain as         's
   blk_setdict14_r2: ZdRdiSymLoU -> ZdDeflResGU -> ZdDeflPostU -> ZdStmt2DU -> D17b/DslSpec/ArmStmtU). Proof owner:        (the
   11-15 proof, once ZdRdiSymLoU builds on r2). Used by             's deflatePrime_siteO_r2_proof (the slot_blk re-file,
   11-15 D17b/DP/Sp/P_dprimeO_p.v l.183-184). Use as a Section Hypothesis named blk_prime14_r2 : blk_prime14_r2_stmt. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.

Definition blk_prime14_r2_stmt : Prop :=
  forall (ds : DeflateState.deflate_state) (bits value : Z),
    ZdRdiBlkDefU.dsk_blk ds -> ZdRdiBlkDefU.dsk_blk (fst (Api14.deflatePrime14_m ds bits value)).
