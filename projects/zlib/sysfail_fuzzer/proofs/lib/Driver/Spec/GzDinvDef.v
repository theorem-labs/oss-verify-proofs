(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState DeflateInv AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdHzNewU ZdRdiBlkDefU.
Local Open Scope Z_scope.

 
Definition gz_dinv4 (z : zstrm) (ds : DeflateState.deflate_state) : Prop :=
  DeflateInv.DI ds
  /\ 512 <= DeflateState.ds_lit_bufsize ds * 4
  /\ (0 <= zs_adler z < 2 ^ 32 /\ (DeflateState.ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z)))
  /\ (0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31).

 
Definition gz_dinv (z : zstrm) (ds : DeflateState.deflate_state) : Prop :=
  DeflateInv.DI ds
  /\ 512 <= DeflateState.ds_lit_bufsize ds * 4
  /\ (0 <= zs_adler z < 2 ^ 32 /\ (DeflateState.ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z)))
  /\ (0 <= zs_total_in z < 2 ^ 64 /\ 0 <= zs_total_out z < 2 ^ 64 /\ - 2 ^ 31 <= zs_data_type z < 2 ^ 31)
  /\ ZdRdiDefU.r_lz0s ds /\ ZdHzNewU.HZ14 ds ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
