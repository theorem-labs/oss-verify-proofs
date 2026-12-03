(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState GzHeader DeflateApi2 InflateApi2.
Import -(notations) ZIface DeflateState InflateState GzHeader DeflateApi2 InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition ser_pending (r : Z * Z * Z) : list Z :=
  let '(prc, pend, bits) := r in ser_i64 prc ++ ser_u32 pend ++ ser_i64 bits.

 
Definition ser_zhead (tag n : Z) (z : zstrm) : list Z :=
  ser_tag tag ++ ser_u32 n ++ ser_u64 (zs_total_in z) ++ ser_u64 (zs_total_out z) ++ ser_u64 (zs_adler z)
  ++ ser_i64 (zs_data_type z) ++ DslZlib.ser_msg z.

 
Definition ser_def_pub (n : Z) (z : zstrm) (ds : deflate_state) (h : gz_header) : list Z :=
  ser_zhead 68 n z
  ++ ser_pending (deflatePending14_m ds)
  ++ ser_u64 (deflateBound_gm h ds 0)
  ++ DslZlib.ser_window (deflateGetDictionary_m ds).

 
Definition ser_inf_pub (n : Z) (z : zstrm) (st : inflate_state) : list Z :=
  ser_zhead 73 n z
  ++ ser_i64 (inflateMark_m st)
  ++ DslZlib.ser_window (inflateGetDictionary_m st).
