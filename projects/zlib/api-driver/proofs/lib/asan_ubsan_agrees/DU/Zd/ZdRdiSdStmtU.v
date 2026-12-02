(*         (the RDI post of deflateSetDictionary,           ,           item 1): the row ZdSetDictU / ZdSetDictP take
   as a Section hypothesis, in ZdRdiStmtU's form: deflateSetDictionary keeps ZdRdiDefU.dsk_rdi from its input to its
   result, at the result's stream, under srep_def r16's model triple (ZdRdiStmtU.rdi_r4), dsk_rdi of the input and the
   call statement's own premises on its arguments (deflateSetDictionary_stmtU: the dictionary is bytes) plus srep_def's
   64-bit total_in. Statement only; the proof is ZdRdiSdU.rdi_setdict. Model-level, image free; U and P share it. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
Import ListNotations.
Local Open Scope Z_scope.

Definition RDI_SETDICT : Prop :=
  forall (ds : deflate_state) (z : zstrm) (d : list Z),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    Forall (fun b => 0 <= b < 256) d -> 0 <= zs_total_in z < 2 ^ 64 ->
    let r := Deflate.deflateSetDictionary_m ds (mkZCall [] 0 z) d in ZdRdiDefU.dsk_rdi (fst r) (zr_strm (snd r)).
