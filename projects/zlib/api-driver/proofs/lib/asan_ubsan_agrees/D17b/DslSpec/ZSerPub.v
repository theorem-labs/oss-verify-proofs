(*                       (edition sm1): the PUBLIC-ONLY serializer of the api driver at oss-verify zlib-api-driver         
   (dsl_serialize, the             build): what it folds into the digest for a K_DEF / K_INF handle. Only z_stream fields
   that zlib.h documents and the answers of read-only queries zlib.h documents; nothing behind strm->state:
     K_DEF: tag 'D', n (u32), total_in, total_out, adler (u64), data_type (i64), msg; deflatePending's rc (i64), pending
            (u32), bits (i64) (the driver zeroes both outputs first: deflatePending14_m returns 0s on Z_STREAM_ERROR);
            deflateBound(strm, 0) (u64); the window through deflateGetDictionary (ser_window);
     K_INF: tag 'I', n, total_in, total_out, adler, data_type, msg; inflateMark (i64); the window through
            inflateGetDictionary.
   The 11-15 serializers DslZlib.ser_def / ser_inf (internal state, gz header) stay as they are. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader DeflateApi2 InflateApi2.
Import -(notations) ZIface DeflateState InflateState GzHeader DeflateApi2 InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import ListNotations.
Local Open Scope Z_scope.

(** deflatePending's three outputs as the driver folds them: rc (int, as i64), pending (unsigned, as u32), bits (int, as i64) *)
Definition ser_pending (r : Z * Z * Z) : list Z :=
  let '(prc, pend, bits) := r in ser_i64 prc ++ ser_u32 pend ++ ser_i64 bits.

(** the z_stream head both kinds fold first *)
Definition ser_zhead (tag n : Z) (z : zstrm) : list Z :=
  ser_tag tag ++ ser_u32 n ++ ser_u64 (zs_total_in z) ++ ser_u64 (zs_total_out z) ++ ser_u64 (zs_adler z)
  ++ ser_i64 (zs_data_type z) ++ DslZlib.ser_msg z.

(** K_DEF: [h] is the gz header the state's gzhead names (deflateBound consults it) *)
Definition ser_def_pub (n : Z) (z : zstrm) (ds : deflate_state) (h : gz_header) : list Z :=
  ser_zhead 68 n z
  ++ ser_pending (deflatePending14_m ds)
  ++ ser_u64 (deflateBound_gm h ds 0)
  ++ DslZlib.ser_window (deflateGetDictionary_m ds).

(** K_INF *)
Definition ser_inf_pub (n : Z) (z : zstrm) (st : inflate_state) : list Z :=
  ser_zhead 73 n z
  ++ ser_i64 (inflateMark_m st)
  ++ DslZlib.ser_window (inflateGetDictionary_m st).
