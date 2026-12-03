(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzWrite_m.
Import ListNotations.
Open Scope Z_scope.



Definition params_step (g : gzst) (level strategy : Z) : gzst :=
  match gz_strm g with
  | GzDef z ds =>
      let '(ds', zr) := DeflateGz.deflateParams_pm GzHeader.gz_header_zero ds
                          (mkZCall (GzWrite_m.in_src g []) (gz_avail_out g) z) level strategy in
      let o := zr_output zr in
      let no := GzWrite_m.ptr_off (gz_next_out g) in
      let '(g1, _) := GzWrite_m.in_adv g [] (zr_consumed zr) in
      gz_set_strm (GzDef (zr_strm zr) ds')
        (gz_set_out (GzWrite_m.buf_set (gz_out g1) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_out g1)) no o))
           (gz_set_next_out (GpBuf (no + GzWrite_m.zlen o))
              (gz_set_avail_out (gz_avail_out g1 - GzWrite_m.zlen o) g1)))
  | _ => g
  end.

Section GzSetparamsM.
  Local Open Scope sm_scope.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.
   
  Variable gzerr_m : gzst -> Z -> option (list Z) -> SM G gzst.
  Variable strerror_m : Z -> list Z.

   
  Definition gzsetparams_m (g : gzst) (level strategy : Z) : SM G (Z * gzst) :=
    if negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0)) || negb (gz_direct g =? 0)
    then sret (Z_STREAM_ERROR, g)
    else
      do g <- gzerr_m g Z_OK None ;
      if (level =? gz_level g) && (strategy =? gz_strategy g) then sret (Z_OK, g)
      else
        do rz <- (if gz_skip g =? 0 then sret (0, g) else GzWrite_m.gz_zero_m hk gzerr_m strerror_m g) ;
        let '(r1, g) := rz in
        if r1 =? -1 then sret (gz_err g, g)
        else
          do rc <- (if gz_size g =? 0 then sret (0, g)
                    else if gz_avail_in g =? 0 then sret (0, params_step g level strategy)
                    else
                      do rc <- GzWrite_m.gz_comp_m hk gzerr_m strerror_m g Z_BLOCK ;
                      let '(r2, g) := rc in
                      sret (r2, if r2 =? -1 then g else params_step g level strategy)) ;
          let '(r2, g) := rc in
          if r2 =? -1 then sret (gz_err g, g)
          else sret (Z_OK, gz_set_strategy strategy (gz_set_level level g)).
End GzSetparamsM.
