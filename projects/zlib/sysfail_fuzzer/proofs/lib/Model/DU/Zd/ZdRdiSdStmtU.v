(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
Import ListNotations.
Local Open Scope Z_scope.

Definition RDI_SETDICT : Prop :=
  forall (ds : deflate_state) (z : zstrm) (d : list Z),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    Forall (fun b => 0 <= b < 256) d -> 0 <= zs_total_in z < 2 ^ 64 ->
    let r := Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d in ZdRdiDefU.dsk_rdi (fst r) (zr_strm (snd r)).
