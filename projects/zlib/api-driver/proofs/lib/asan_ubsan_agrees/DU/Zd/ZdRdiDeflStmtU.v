(*              (the RDI text's deflate() row,           ,           item 1(b)): [RDI_DEFLATE], deflate() keeps
   ZdRdiDefU.dsk_rdi from its input to the model's result at the result's stream, under srep_def r16's model triple,
   the input's dsk_rdi and the premises deflate_stmt's DFACTS takes (the input bytes and sizes, the flush range, the
   bad-call guard false, HDRP, and the header's terminator / extra-length facts when gzhead <> 0). Model level: the
   deflate tops (ZdDeflTopU / ZdDeflBlockU / ZdDeflTop0ZcU, and their P twins) take it as their Section hypothesis
   RDI_DEFL;             's item (b) proves it. Its form follows the RDI text (r2: the ResetKeep form,          ). *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
Import ListNotations.
Local Open Scope Z_scope.

Definition RDI_DEFLATE : Prop :=
  forall (gzh : gz_header) (ds : deflate_state) (z : zstrm) (inb : list Z) (out_cap flush : Z),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    (* r17d: the stream's counters, srep_at's (efl's zcall_ok reads them) *)
    0 <= zs_total_in z < 2^64 -> 0 <= zs_total_out z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
    Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
    ZArmsD.dslp_deflate_bad gzh ds (zlength inb) out_cap flush = false -> DeflateHdrpDef.HDRP gzh ds ->
    (ds_gzhead ds <> 0 ->
       (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
       /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l)) ->
    (* r17d: the record's extra field is bytes (trep's BYX): the gzip header writes it into the pending buffer *)
    (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
    ZdRdiDefU.dsk_rdi (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
      (zr_strm (snd (deflate_gm gzh ds (mkZCall inb out_cap z) flush))).
