(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
Import ListNotations.
Open Scope Z_scope.

Section GzErrorH.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.

   
  Definition gz_msg_free_h (g : gzst) : ZIface.SM G unit :=
    match gz_msg_freed g with
    | Some b => ZHooksS.gh_free hk b
    | None => ZIface.sret tt
    end.

   
  Definition gz_error_h (g : gzst) (err : Z) (msg : option (list Z)) : ZIface.SM G gzst :=
    ZIface.sbind (gz_msg_free_h g) (fun _ =>
      match msg with
      | Some s =>
          if err =? Z_MEM_ERROR then ZIface.sret (gz_error_m g err msg None)
          else ZIface.sbind (ZHooksS.gh_malloc hk (gz_msg_size g s))
                 (fun r => ZIface.sret (gz_error_m g err msg (option_map fst r)))
      | None => ZIface.sret (gz_error_m g err None None)
      end).
End GzErrorH.
