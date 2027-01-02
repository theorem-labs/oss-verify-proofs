(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.

Definition blk_prime14_r2_stmt : Prop :=
  forall (ds : DeflateState.deflate_state) (bits value : Z),
    ZdRdiBlkDefU.dsk_blk ds -> ZdRdiBlkDefU.dsk_blk (fst (Api14.deflatePrime14_m ds bits value)).
