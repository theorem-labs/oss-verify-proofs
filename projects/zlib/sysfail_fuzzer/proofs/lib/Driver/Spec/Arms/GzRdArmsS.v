(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzReadM GzRdOpsM GzRdSFuel.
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

Section RdArms.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).
   
  Variable strerror_m : Z -> list Z.
  Variable gz_error_h :
    forall {G : Type}, ZHooksS.gzhooks G -> GzStateS.gzst -> Z -> option (list Z) -> ZIface.SM G GzStateS.gzst.
  Variable gz_look_m : forall {G : Type}, ZHooksS.gzhooks G -> GzStateS.gzst -> ZIface.SM G (Z * GzStateS.gzst).
  Variable gz_decomp_m : forall {G : Type}, ZHooksS.gzhooks G -> GzStateS.gzst -> GzReadM.gz_target -> Z ->
                                             ZIface.SM G (Z * list Z * GzStateS.gzst).
  

  #[local] Abbreviation fuelS := GzReadM.GZ_RD_FUEL.

   
  #[local] Abbreviation gz_hstore := (ZArmsGen.hstore (St:=St) (ptr:=ptr)).
  Definition gz_errS (g : GzStateS.gzst) : Z := GzStateS.gz_err g.
  Definition gz_eofS (g : GzStateS.gzst) : Z := if GzStateS.gz_mode g =? GzStateS.GZ_READ then GzStateS.gz_past g else 0.
   
  Definition gz_of (w : option (N * handle zobj)) : option (N * Z * GzStateS.gzst) :=
    match w with Some (slot, e) => match h_p e with Some (ZO_gz g) => Some (slot, h_n e, g) | _ => None end
            | None => None end.

  

  Definition op_gz_fread : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    size0 <- dsl_choice 17 ;;
    nitems0 <- dsl_bounded Lz 4096 ;;
    ov <- dsl_flag ;;
    match gz_of w with
    | None => ret DSL_SKIP
    | Some (slot, n, g) =>
        let size := if ov then 4294967297 else Z.of_N size0 in
        let nitems := if ov then 4294967296
                      else if negb (size =? 0) && (Z.of_N SC_IO <? size * Z.of_N nitems0) then Z.of_N SC_IO / size
                      else Z.of_N nitems0 in
        res <- lift (fun hk => GzRdOpsM.gzfread_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk
                                 fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS size nitems g) ;;
        let '(r, bytes, g') := res in
        gz_hstore slot K_GZ (ZO_gz g') n ;;;
        let e := gz_errS g' in
        note (s"gz_fread size=" ++ udecZ (if ov then 0 else size) ++ s" n=" ++ udecZ (if ov then 0 else nitems)
              ++ s" ov=" ++ sdecZ (if ov then 1 else 0) ++ s" rc=" ++ udecZ r ++ s" err=" ++ sdecZ e
              ++ s" eof=" ++ sdecZ (gz_eofS g') ++ [10]) ;;;
        (if negb ov && (0 <? r) then report (s"  data") 0 (firstn (Z.to_nat (r * size)) bytes) else ret tt) ;;;
        ret (if (r =? 0) && (ov || (negb (size =? 0) && negb (nitems =? 0)))
                && negb (e =? GzStateS.Z_OK) && negb (e =? GzReadM.Z_BUF_ERROR)
             then DSL_LIBERR else DSL_OK)
    end.

  

  Definition op_gz_getc : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    v <- dsl_choice 2 ;;
    match gz_of w with
    | None => ret DSL_SKIP
    | Some (slot, n, g) =>
        res <- lift (fun hk =>
                 if (v =? 0)%N
                 then GzRdOpsM.gzgetc_macro_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk
                        fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g
                 else GzRdOpsM.gzgetc_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk
                        fuelS (GzRdSFuel.GZ_RD_SFUEL g) fuelS g) ;;
        let '(c, g') := res in
        gz_hstore slot K_GZ (ZO_gz g') n ;;;
        note (s"gz_getc v=" ++ udecN v ++ s" c=" ++ sdecZ c ++ s" err=" ++ sdecZ (gz_errS g')
              ++ s" eof=" ++ sdecZ (gz_eofS g') ++ [10]) ;;;
        ret (if c <? 0 then DSL_LIBERR else DSL_OK)
    end.

  

  Definition op_gz_ungetc : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    b <- dsl_bounded Lz 257 ;;
    let c := Z.of_N b - 1 in
    match gz_of w with
    | None => ret DSL_SKIP
    | Some (slot, n, g) =>
        res <- lift (fun hk => GzRdOpsM.gzungetc_m strerror_m (@gz_error_h) (@gz_look_m) (@gz_decomp_m) hk
                                 (GzRdSFuel.GZ_RD_SFUEL g) fuelS c g) ;;
        let '(r, g') := res in
        gz_hstore slot K_GZ (ZO_gz g') n ;;;
        note (s"gz_ungetc c=" ++ sdecZ c ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ (gz_errS g') ++ [10]) ;;;
        ret (if r <? 0 then DSL_LIBERR else DSL_OK)
    end.
End RdArms.
