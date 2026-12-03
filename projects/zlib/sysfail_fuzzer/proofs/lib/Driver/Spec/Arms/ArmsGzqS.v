(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzqS GzqM.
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

Section GzqArms.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).

   
  Definition gzq_handle : ZMD (option (N * Z * GzStateS.gzst)) :=
    w <- dsl_hget Lz K_GZ ;;
    match w with
    | Some (slot, e) => match h_p e with Some (ZO_gz g) => ret (Some (slot, h_n e, g)) | _ => ret None end
    | None => ret None
    end.

   
  Definition op_gz_tell : ZMD Z :=
    h <- gzq_handle ;;
    match h with
    | None => ret DSL_SKIP
    | Some (_, _, g) =>
        let r := GzqS.gztell_m g in
        note (s"gz_tell rc=" ++ sdecZ r ++ nl) ;;;
        ret (if r <? 0 then DSL_LIBERR else DSL_OK)
    end.

   
  Definition op_gz_offset : ZMD Z :=
    h <- gzq_handle ;;
    match h with
    | None => ret DSL_SKIP
    | Some (_, _, g) =>
        r <- (if GzqS.gz_valid g
              then lift (fun hk => ZIface.sbind (ZHooksS.gh_lseek hk (GzStateS.gz_fd g) 0 1)
                                       (fun o => ZIface.sret (GzqS.gzoffset_m g o)))
              else ret (-1)) ;;
        note (s"gz_offset rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzqS.gz_errnum g) ++ nl) ;;;
        ret (if r <? 0 then DSL_LIBERR else DSL_OK)
    end.

   
  Definition op_gz_eof : ZMD Z :=
    h <- gzq_handle ;;
    match h with
    | None => ret DSL_SKIP
    | Some (_, _, g) => note (s"gz_eof rc=" ++ sdecZ (GzqS.gzeof_m g) ++ nl) ;;; ret DSL_OK
    end.

   
  Definition op_gz_direct : ZMD Z :=
    h <- gzq_handle ;;
    match h with
    | None => ret DSL_SKIP
    | Some (slot, n, g) =>
        rg <- lift (fun hk => GzqM.gzdirect_hm hk g) ;;
        let '(r, g1) := rg in
        ZArmsGen.hstore slot K_GZ (ZO_gz g1) n ;;;
        note (s"gz_direct rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (GzqS.gz_errnum g1) ++ nl) ;;;
        ret DSL_OK
    end.

   
  Definition op_gz_clearerr : ZMD Z :=
    h <- gzq_handle ;;
    match h with
    | None => ret DSL_SKIP
    | Some (slot, n, g) =>
        g1 <- lift (fun hk => GzqM.gzclearerr_hm hk g) ;;
        ZArmsGen.hstore slot K_GZ (ZO_gz g1) n ;;;
        note (s"gz_clearerr err=" ++ sdecZ (GzqS.gz_errnum g1) ++ s" eof=" ++ sdecZ (GzqS.gzeof_m g1) ++ nl) ;;;
        ret DSL_OK
    end.

   
  Definition op_gz_error : ZMD Z :=
    h <- gzq_handle ;;
    match h with
    | None => ret DSL_SKIP
    | Some (_, _, g) =>
        let e := GzqS.gz_errnum g in
        note (s"gz_error err=" ++ sdecZ e ++ nl) ;;;
        (match GzqS.gz_msgstr g with Some bs => report (s"  msg") e bs | None => ret tt end) ;;;
        ret DSL_OK
    end.
End GzqArms.
