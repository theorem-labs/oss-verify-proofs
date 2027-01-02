(*                              SITE blk_params_pm_r2 (        R3,    ,    ,    ;       's word          ), from 11-15
   D17b/DslSpec/BlkApi.v:33 (Theorem blk_params_pm), the statement word for word (it is image free: the model's whole
   deflateParams_pm keeps the two block-boundary facts of a represented deflate state). Stated as a site because its 11-15
   module cannot build on r2 yet: BlkApi -> D17b/DU/Zd/ZdDeflResGU / ZdRdiSymLoU / ZdRdiLf2U -> ... -> ZdStmt2DU ->
   D17b/DslSpec/ArmStmtU (the 11-15 UBSan vocabulary) and DUImg / AddrU, as         's blk_setdict14_r2 found for ZdRdiSymLoU.
   Proof owner:        (the 11-15 proof, once that cone builds in      ). Used by          's deflateParams_siteO_r2_proof
   (the block fact after the call, 11-15 D17b/DP/Sp/P_dparams.v l.931-936).
   Use as a Section Hypothesis named blk_params_pm_r2 : blk_params_pm_r2_stmt.
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.blk_params_pm_r2. STATEMENT ONLY. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU ZdRdiDefU ZdRdiBlkDefU.
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
Local Open Scope Z_scope.

Definition blk_params_pm_r2_stmt : Prop :=
  forall (gzh : gz_header) (ds : deflate_state) (z : zstrm) (out_cap level st : Z),
  ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
  0 <= zs_total_in z < 2^64 -> 0 <= zs_total_out z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
  0 <= out_cap < 2^31 ->
  DeflateHdrpDef.HDRP gzh ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l)) ->
  (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
  ZdRdiBlkDefU.dsk_blk ds ->
  ZdRdiBlkDefU.dsk_blk (fst (deflateParams_pm gzh ds (mkZCall [] out_cap z) level st)).
