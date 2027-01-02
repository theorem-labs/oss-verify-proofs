(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
Open Scope Z_scope.

Definition blk_deflate_gm_r2_stmt : Prop :=
  forall gzh ds z zc f, 0 <= f ->
    ZdRdiDefU.dsk_rdi ds z -> ZdRdiBlkDefU.dsk_blk ds -> ZdRdiBlkDefU.dsk_blk (fst (DeflateGz.deflate_gm gzh ds zc f)).
