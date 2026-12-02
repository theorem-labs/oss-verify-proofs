(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzqS GzSeekM GzFlushM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.    
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

 
Definition LLONG_MAX : Z := GzSeekM.GZ_OFF_MAX.
Definition LLONG_MIN : Z := - GzSeekM.GZ_OFF_MAX - 1.



Definition gz_seek_off (hn whence : Z) (offsel : N) (mag tell : Z) : Z :=
  let os := if (hn =? GZ_W) && (4 <=? offsel)%N then (offsel - 4)%N else offsel in
  match os with
  | 0%N => mag
  | 1%N => - mag
  | 2%N => LLONG_MIN
  | 3%N => if (whence =? SysState.SEEK_CUR) && (0 <? tell) then LLONG_MAX else mag
  | 4%N => 16 * mag
  | _ => - (16 * mag)
  end.

Section GzArms4951.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).

   
  Definition op_gz_flush : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    c <- dsl_choice 9 ;;
    let fl := Z.of_N c - 1 in
    match w with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_gz g) =>
            res <- lift (fun hk => GzFlushM.gzflush_m hk g fl) ;;
            let '(r, g') := res in
            ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e) ;;;
            note (s"gz_flush fl=" ++ sdecZ fl ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzqS.gz_errnum g') ++ [10]) ;;;
            ret (if r =? 0 then DSL_OK else DSL_LIBERR)
        | _ => ret DSL_SKIP    
        end
    | None => ret DSL_SKIP
    end.

   
  Definition op_gz_seek : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    wh <- dsl_choice 4 ;;
    offsel <- dsl_choice 6 ;;
    mag <- dsl_u16 ;;
    let whence := Z.of_N wh in
    match w with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_gz g) =>
            let off := gz_seek_off (h_n e) whence offsel mag (GzqS.gztell_m g) in
            res <- lift (fun hk => GzSeekM.gzseek_m hk g off whence) ;;
            let '(r, g') := res in
            ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e) ;;;
            note (s"gz_seek whence=" ++ sdecZ whence ++ s" off=" ++ sdecZ off ++ s" rc=" ++ sdecZ r
                  ++ s" err=" ++ sdecZ (GzqS.gz_errnum g') ++ [10]) ;;;
            ret (if r <? 0 then DSL_LIBERR else DSL_OK)
        | _ => ret DSL_SKIP
        end
    | None => ret DSL_SKIP
    end.

   
  Definition op_gz_rewind : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    match w with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_gz g) =>
            res <- lift (fun hk => GzSeekM.gzrewind_m hk g) ;;
            let '(r, g') := res in
            ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e) ;;;
            note (s"gz_rewind rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzqS.gz_errnum g') ++ [10]) ;;;
            ret (if r <? 0 then DSL_LIBERR else DSL_OK)
        | _ => ret DSL_SKIP
        end
    | None => ret DSL_SKIP
    end.
End GzArms4951.
