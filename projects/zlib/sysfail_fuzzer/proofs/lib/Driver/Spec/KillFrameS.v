(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List.
Open Scope Z_scope.

 
Definition kill_noneS (o : option DslZlibS.zobj) : bool :=
  match o with
  | Some (ZO_def _ _) | Some (ZO_inf _ _) | Some (ZO_gz _) => false
  | _ => true
  end.
