(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.

Definition keep_def12A (s s' : deflate_state) : Prop :=
  ds_gzhead s' = ds_gzhead s /\ ds_status s' = ds_status s /\ ds_wrap s' = ds_wrap s /\ ds_gzindex s' = ds_gzindex s.
