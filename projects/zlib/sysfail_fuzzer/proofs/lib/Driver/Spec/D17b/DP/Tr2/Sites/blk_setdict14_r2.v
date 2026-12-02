(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.

Definition blk_setdict14_r2_stmt : Prop :=
  forall ds z zc d,
    ZdRdiDefU.dsk_rdi ds z -> ZdRdiBlkDefU.dsk_blk ds -> ZdRdiBlkDefU.dsk_blk (fst (Api14.deflateSetDictionary14_m ds zc d)).
