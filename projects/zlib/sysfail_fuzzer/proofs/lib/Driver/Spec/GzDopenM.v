(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzOpenM.
Import ListNotations.
Open Scope Z_scope.

 
Definition GZDOPEN_PATH_SIZE : Z := 19.
 
Definition gzdopen_path (fd : Z) : list Z := DslBytes.s "<fd:"%string ++ DslBytes.sdecZ fd ++ DslBytes.s ">"%string.

Section GzDopenM.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.

   
  Definition gzdopen_m (fd : Z) (mode : list Z) : ZIface.SM G (option gzst) :=
    if fd <? 0 then ZIface.sret None
    else ZIface.sbind (ZHooksS.gh_malloc hk GZDOPEN_PATH_SIZE) (fun r =>
      match r with
      | None => ZIface.sret None
      | Some (pb, _) =>
          ZIface.sbind (GzOpenM.gz_open_m hk (gzdopen_path fd) fd mode) (fun g =>
          ZIface.sbind (ZHooksS.gh_free hk pb) (fun _ => ZIface.sret g))
      end).
End GzDopenM.
