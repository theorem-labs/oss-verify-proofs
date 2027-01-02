(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWrite_m.
Local Open Scope Z_scope.



Definition gzflush_m {G} (hk : ZHooksS.gzhooks G) (g : gzst) (flush : Z) : ZIface.SM G (Z * gzst) :=
  if negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))
  then ZIface.sret (GzWrite_m.ZW_STREAM_ERROR, g)
  else
    ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun g1 =>
      if (flush <? 0) || (GzWrite_m.ZW_FINISH <? flush) then ZIface.sret (GzWrite_m.ZW_STREAM_ERROR, g1)
      else
        ZIface.sbind (if gz_skip g1 =? 0 then ZIface.sret (0, g1)
                      else GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1) (fun p =>
          let '(r, g2) := p in
          if negb (gz_skip g1 =? 0) && (r =? -1) then ZIface.sret (gz_err g2, g2)
          else ZIface.sbind (GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2 flush) (fun p3 =>
                 let '(_, g3) := p3 in ZIface.sret (gz_err g3, g3)))).
