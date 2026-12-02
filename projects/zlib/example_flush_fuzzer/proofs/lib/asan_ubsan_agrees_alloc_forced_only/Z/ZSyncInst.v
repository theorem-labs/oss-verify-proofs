(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync ZApiInst.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition sync_hooks : zhooks unit := mkHooks (fun _ _ => sret None) (fun _ => sret tt).

Definition inflateSync_p (s : inflate_state) (zc : ZCall) : inflate_state * ZRet :=
  match inflateSync_m ivar_ref sync_hooks s zc tt with
  | MRet (r, _) => r
  | _ => (s, zret0 (zc_strm zc) Z_STREAM_ERROR)
  end.

(** inflateSync on the API stream: the input window is the next ain bytes of c after total_in; the result is the new
    stream, the avail_in left, and the return code *)
Definition zi_sync (c : list Z) (x : istream) (ain : Z) : istream * Z * Z :=
  let zc := zi_zcall c x ain 0 in
  let '(s', zr) := inflateSync_p (iz_s x) zc in
  (mkIZ s' (zr_strm zr), zlength (zc_input zc) - zr_consumed zr, zr_rc zr).

(** the walk's precondition: no window free is reachable (inflateReset's wbits <> reqbits, inflateSync's wbits = 0) *)
Definition sync_nofree (x : istream) : Prop := is_wbits (iz_s x) = is_reqbits (iz_s x) /\ is_wbits (iz_s x) <> 0.
