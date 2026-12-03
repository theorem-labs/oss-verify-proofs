(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Deflate ZApiMisc.
Import -(notations) ZIface Deflate ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.    
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section Op0R2.
  Context {St ptr : Type}.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZMD := (MD St ptr zt zobj).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).
  #[local] Abbreviation report := (zreport (ptr:=ptr) get_so set_so).

   
  Definition op_info_r2 : ZMD Z :=
    sl <- dsl_u32 ;;
    let slen := Z.land sl 1048575 in
    note (s"info flags=" ++ hex8 zlibCompileFlags_m ++ s" cbound=" ++ udecZ (compressBound_m slen) ++ nl) ;;;
    report (s"  version") 0 zlibVersion_m ;;;
    ret (DSL_OK).
End Op0R2.

 
Definition info_line_r2 (slen : Z) : list Z :=
  s"info flags=" ++ hex8 zlibCompileFlags_m ++ s" cbound=" ++ udecZ (compressBound_m slen) ++ nl.
