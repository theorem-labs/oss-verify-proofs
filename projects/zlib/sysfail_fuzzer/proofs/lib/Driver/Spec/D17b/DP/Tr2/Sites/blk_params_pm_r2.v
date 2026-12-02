(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiStmtU ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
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
