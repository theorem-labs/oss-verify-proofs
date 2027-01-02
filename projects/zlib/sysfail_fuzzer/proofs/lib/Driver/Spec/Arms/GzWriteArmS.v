(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS ZHooksS GzErrorS StrError GzWrite_m.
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

 
Definition GZW_SENT_LEN : Z := 2147483648.

Section WriteArms.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation lift := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).
   
  Variable stageD : N -> Z -> ZMD (list Z).
   
  Variable sc_io_addr : Z.

   
  Definition gzw_hstore (slot : N) (kind : Z) (p : zobj) (n : Z) : ZMD unit :=
    modify (fun d : dstate ptr zt zobj => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := Some p; h_n := n |})).
  Definition gzw_errS (g : GzStateS.gzst) : Z := GzStateS.gz_err g.
  Definition gzw_of (w : option (N * handle zobj)) : option (N * Z * GzStateS.gzst) :=
    match w with Some (slot, e) => match h_p e with Some (ZO_gz g) => Some (slot, h_n e, g) | _ => None end
            | None => None end.

  

  Definition op_gz_write : ZMD Z :=
    w <- dsl_hget Lz K_GZ ;;
    bs <- stageD SC_IO K_RAW ;;
    sent <- dsl_flag ;;
    let n := Z.of_nat (List.length bs) in
    match gzw_of w with
    | None => ret DSL_SKIP
    | Some (slot, hn, g) =>
        res <- lift (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g sc_io_addr bs
                                 (if sent then GZW_SENT_LEN else n)) ;;
        let '(r, g') := res in
        gzw_hstore slot K_GZ (ZO_gz g') hn ;;;
        note (s"gz_write n=" ++ udecZ n ++ s" sent=" ++ sdecZ (if sent then 1 else 0) ++ s" rc=" ++ sdecZ r
              ++ s" err=" ++ sdecZ (gzw_errS g') ++ [10]) ;;;
        ret (if (r =? 0) && (sent || negb (n =? 0)) then DSL_LIBERR else DSL_OK)
    end.
End WriteArms.
