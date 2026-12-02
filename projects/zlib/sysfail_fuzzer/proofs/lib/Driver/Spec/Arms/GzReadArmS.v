(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzErrorS StrError GzqS
     GzReadM GzReadFuel GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen.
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

Section ReadArm.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).
  #[local] Abbreviation keep := (ZArmsD.keepD dmalloc dfree).
  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.

   
  Definition op_gz_read : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    b <- dsl_bounded Lz SC_IO ;;
    keepit <- dsl_flag ;;
    match w with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_gz g) =>
            let len := Z.of_N b in
            res <- lift (fun hk => GzReadM.gzread_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                     (@GzReadFuel.rd_decomp strerr fuelS) hk fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g) ;;
            let '(r, bytes, g') := res in
            ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e) ;;;
            note (s"gz_read len=" ++ udecZ len ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzqS.gz_errnum g')
                  ++ s" eof=" ++ sdecZ (GzqS.gzeof_m g') ++ [10]) ;;;
            (if 0 <? r then report (s"  data") 0 bytes ;;; (if keepit then keep K_RAW bytes else ret tt)
             else ret tt) ;;;
            ret (if r <? 0 then DSL_LIBERR else DSL_OK)
        | _ => ret DSL_SKIP    
        end
    | None => ret DSL_SKIP
    end.
End ReadArm.
