(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
Import ListNotations.
Open Scope Z_scope.

 
Definition MSG_SIZET : list Z :=
  [114; 101; 113; 117; 101; 115; 116; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102; 105; 116; 32; 105; 110; 32;
   97; 32; 115; 105; 122; 101; 95; 116].
 
Definition MSG_STRINT : list Z :=
  [115; 116; 114; 105; 110; 103; 32; 108; 101; 110; 103; 116; 104; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102;
   105; 116; 32; 105; 110; 32; 105; 110; 116].

 
Definition SIZE_T_MOD : Z := 18446744073709551616.



Definition gz_guard_w (g : gzst) : bool :=
  (gz_mode g =? GZ_WRITE) && ((gz_err g =? Z_OK) || negb (gz_again g =? 0)).

Section GzPutModel.
  Local Open Scope sm_scope.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.

  

  Definition gzfwrite_m (g : gzst) (a : Z) (src : list Z) (size nitems : Z) : SM G (Z * gzst) :=
    if negb (gz_guard_w g) then sret (0, g)
    else
      do g <- GzErrorS.gz_error_h hk g Z_OK None ;
      if negb (size =? 0) && (SIZE_T_MOD <=? size * nitems) then
        (do g <- GzErrorS.gz_error_h hk g ZW_STREAM_ERROR (Some MSG_SIZET) ; sret (0, g))
      else
        let len := size * nitems in
        if len =? 0 then sret (0, g)
        else
          do rg <- gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len ;
          let '(put, g) := rg in sret (put / size, g).

  

  Definition gzputc_m (g : gzst) (a : Z) (c : Z) : SM G (Z * gzst) :=
    if negb (gz_guard_w g) then sret (-1, g)
    else
      do g <- GzErrorS.gz_error_h hk g Z_OK None ;
      do rg <- (if gz_skip g =? 0 then sret (0, g) else gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) ;
      let '(z, g) := rg in
      if z =? -1 then sret (-1, g)
      else
        do rg <- gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a [c mod 256] 1 ;
        let '(put, g) := rg in
        sret (if put =? 1 then c mod 256 else -1, g).

  

  Definition gzputs_m (g : gzst) (a : Z) (str : list Z) : SM G (Z * gzst) :=
    if negb (gz_guard_w g) then sret (-1, g)
    else
      do g <- GzErrorS.gz_error_h hk g Z_OK None ;
      let len := zlen str in
      if 2147483648 <=? len then
        (do g <- GzErrorS.gz_error_h hk g ZW_STREAM_ERROR (Some MSG_STRINT) ; sret (-1, g))
      else
        do rg <- gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a str len ;
        let '(put, g) := rg in
        sret (if negb (len =? 0) && (put =? 0) then -1 else put, g).
End GzPutModel.
