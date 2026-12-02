(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inflate GzHeader.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.



Definition inflateMark_m (s : inflate_state) : Z :=
  if inflateStateCheck s then - 65536
  else is_back s * 65536
       + (if is_mode s =? COPY then is_length s
          else if is_mode s =? MATCH then (is_was s - is_length s) mod 2^32 else 0).    

 
Definition inflateCodesUsed_m (s : inflate_state) : Z :=
  if inflateStateCheck s then 18446744073709551615 else is_next s.

 
Definition inflateSyncPoint_m (s : inflate_state) : Z :=
  if inflateStateCheck s then Z_STREAM_ERROR
  else if (is_mode s =? STORED) && (is_bits s =? 0) then 1 else 0.



Definition inflateGetDictionary_m (s : inflate_state) : Z * list Z :=
  if inflateStateCheck s then (Z_STREAM_ERROR, [])
  else if is_whave s =? 0 then (Z_OK, [])
  else (Z_OK, arr_slice (is_window s) (is_wnext s) (is_whave s - is_wnext s) ++ arr_slice (is_window s) 0 (is_wnext s)).



Definition inflateResetKeep_m (s : inflate_state) (z : zstrm) : inflate_state * zstrm * Z :=
  inflateResetKeep ivar_ref s z.
Definition inflateReset_m (s : inflate_state) (z : zstrm) : inflate_state * zstrm * Z :=
  inflateReset ivar_ref s z.

 
Definition inflateReset2_m {St : Type} (hooks : zhooks St) (s : inflate_state) (z : zstrm) (windowBits : Z)
  : SM St (inflate_state * zstrm * Z) :=
  inflateReset2 ivar_ref hooks s z windowBits.



Definition inflateGetHeader_m (s : inflate_state) (hid : Z) (h : gz_header) : inflate_state * Z * gz_header :=
  if inflateStateCheck s then (s, Z_STREAM_ERROR, h)
  else if Z.land (is_wrap s) 2 =? 0 then (s, Z_STREAM_ERROR, h)
  else (iset_head s hid, Z_OK, gzh_set_done h 0).



Definition inflatePrime_m (s : inflate_state) (bits value : Z) : inflate_state * Z :=
  if inflateStateCheck s then (s, Z_STREAM_ERROR)
  else if bits =? 0 then (s, Z_OK)
  else if bits <? 0 then (iset_bits (iset_hold s 0) 0, Z_OK)
  else if (16 <? bits) || (32 <? is_bits s + bits) then (s, Z_STREAM_ERROR)
  else (iset_bits (iset_hold s (is_hold s + Z.shiftl (Z.land value (Z.ones bits)) (is_bits s))) (is_bits s + bits),
        Z_OK).



Definition inflateValidate_m (s : inflate_state) (check : Z) : inflate_state * Z :=
  if inflateStateCheck s then (s, Z_STREAM_ERROR)
  else if negb (check =? 0) && negb (is_wrap s =? 0)
  then (iset_wrap s (Z.lor (is_wrap s) 4), Z_OK)
  else (iset_wrap s (Z.land (is_wrap s) (Z.lnot 4)), Z_OK).



Definition inflateUndermine_m (s : inflate_state) (subvert : Z) : inflate_state * Z :=
  if inflateStateCheck s then (s, Z_STREAM_ERROR)
  else (iset_sane s 1, Z_DATA_ERROR).



Definition inflateCopy_m {St : Type} (hooks : zhooks St) (s : inflate_state) : SM St (option inflate_state * Z) :=
  if inflateStateCheck s then sret (None, Z_STREAM_ERROR)
  else
    do r <- zalloc hooks 1 SIZEOF_inflate_state ;
    match r with
    | None => sret (None, Z_MEM_ERROR)
    | Some (b, _) =>
        match is_window_blk s with
        | Some _ =>
            do r2 <- zalloc hooks (shl32 1 (is_wbits s)) 1 ;
            match r2 with
            | None => zfree hooks b ;; sret (None, Z_MEM_ERROR)
            | Some (wb, _) => sret (Some (iset_window_blk (iset_self_blk s b) (Some wb)), Z_OK)
            end
        | None => sret (Some (iset_self_blk s b), Z_OK)
        end
    end.
