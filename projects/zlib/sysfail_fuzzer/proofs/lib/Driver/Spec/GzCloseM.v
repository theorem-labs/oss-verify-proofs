(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate Inflate.
Import (notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

Definition GZCLOSE_TICKS_S : Z := 15.

Local Open Scope sm_scope.

 
Definition gzc_zero {G} (hk : ZHooksS.gzhooks G) (g : gzst) : ZIface.SM G (Z * gzst) :=
  GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g.
Definition gzc_comp {G} (hk : ZHooksS.gzhooks G) (g : gzst) (flush : Z) : ZIface.SM G (Z * gzst) :=
  GzWrite_m.gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush.

 
Definition gzc_free_buf {G} (hk : ZHooksS.gzhooks G) (o : option (N * list Z)) : ZIface.SM G unit :=
  match o with Some (b, _) => ZHooksS.gh_free hk b | None => ZIface.sret tt end.



Definition gzc_strm_end {G} (hk : ZHooksS.gzhooks G) (s : gzstrm) : ZIface.SM G unit :=
  match s with
  | GzDef z ds => (Deflate.deflateEnd_m (ZHooksS.gh_z hk) ds (ZIface.mkZCall [] 0 z) ;; ZIface.sret tt)
  | GzInf z st => (Inflate.inflateEnd_m (ZHooksS.gh_z hk) st (ZIface.mkZCall [] 0 z) ;; ZIface.sret tt)
  | GzNoStrm => ZIface.sret tt
  end.



Definition gzclose_r_m {G} (hk : ZHooksS.gzhooks G) (g : gzst) : ZIface.SM G Z :=
  (if gz_size g =? 0 then ZIface.sret tt
   else (gzc_strm_end hk (gz_strm g) ;; gzc_free_buf hk (gz_out g) ;; gzc_free_buf hk (gz_in g))) ;;
  GzErrorS.gz_msg_free_h hk g ;;
  ZHooksS.gh_free hk (gz_path_blk g) ;;
  (do r <- ZHooksS.gh_close hk (gz_fd g) ;
   (ZHooksS.gh_free hk (gz_self g) ;;
    ZIface.sret (if r =? 0 then (if gz_err g =? -5 then -5 else 0) else -1))).



Definition gzclose_w_m {G} (hk : ZHooksS.gzhooks G) (g : gzst) : ZIface.SM G Z :=
  do zr <- (if gz_skip g =? 0 then ZIface.sret (0, g)
            else (do rz <- gzc_zero hk g ;
                  ZIface.sret (if fst rz =? -1 then gz_err (snd rz) else 0, snd rz))) ;
  let '(ret0, g1) := zr in
  do rc2 <- gzc_comp hk g1 4 ;
  let '(c, g2) := rc2 in
  let ret1 := if c =? -1 then gz_err g2 else ret0 in
  (if gz_size g2 =? 0 then ZIface.sret tt
   else ((if gz_direct g2 =? 0 then (gzc_strm_end hk (gz_strm g2) ;; gzc_free_buf hk (gz_out g2))
          else ZIface.sret tt) ;;
         gzc_free_buf hk (gz_in g2))) ;;
  GzErrorS.gz_msg_free_h hk g2 ;;
  ZHooksS.gh_free hk (gz_path_blk g2) ;;
  (do r <- ZHooksS.gh_close hk (gz_fd g2) ;
   (ZHooksS.gh_free hk (gz_self g2) ;;
    ZIface.sret (if r =? -1 then -1 else ret1))).



Definition gzclose_m {G} (hk : ZHooksS.gzhooks G) (g : gzst) : ZIface.SM G Z :=
  if gz_mode g =? GZ_READ then gzclose_r_m hk g
  else if gz_mode g =? GZ_WRITE then gzclose_w_m hk g
  else ZIface.sret (-2).
