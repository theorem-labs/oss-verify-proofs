(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzErrorS StrError GzqS
     GzReadM GzReadFuel GzGetsM GzRdSFuel.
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

Section GetsArm.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).
  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.

   
  Definition op_gz_gets : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    b <- dsl_bounded Lz SC_IO ;;
    match w with
    | Some (slot, e) =>
        match h_p e with
        | Some (ZO_gz g) =>
            let len := Z.of_N b in
            res <- lift (fun hk => GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                     (@GzReadFuel.rd_decomp strerr fuelS) hk (GzRdSFuel.GZ_RD_SFUEL g) fuelS len g) ;;
            let '(out, g') := res in
            ZArmsGen.hstore slot K_GZ (ZO_gz g') (h_n e) ;;;
            note (s"gz_gets len=" ++ udecZ len ++ s" null=" ++ sdecZ (match out with None => 1 | Some _ => 0 end)
                  ++ s" err=" ++ sdecZ (GzqS.gz_errnum g') ++ s" eof=" ++ sdecZ (GzqS.gzeof_m g') ++ [10]) ;;;
            match out with
            | Some l => report (s"  line") 0 (firstn (DeflateApi2.zstrlen l) l) ;;; ret DSL_OK
            | None => ret DSL_LIBERR
            end
        | _ => ret DSL_SKIP    
        end
    | None => ret DSL_SKIP
    end.
End GetsArm.
