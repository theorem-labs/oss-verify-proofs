(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzReadM GzReadFuel.
Import ListNotations.
Open Scope Z_scope.

Section GzqH.
  Context {G : Type}.
  Variable hk : ZHooksS.gzhooks G.

   
  Definition gzclearerr_hm (g : gzst) : ZIface.SM G gzst :=
    if gz_valid g then GzErrorS.gz_error_h hk (gz_clearerr_eof g) Z_OK None else ZIface.sret g.

   
  Definition gzdirect_hm (g : gzst) : ZIface.SM G (Z * gzst) :=
    ZIface.sbind
      (if gzdirect_looks g
       then ZIface.sbind (@GzReadFuel.rd_look StrError.strerror_m G hk g)
              (fun rg => ZIface.sret (GzReadM.gz_skip_have_m (snd rg)))
       else ZIface.sret g)
      (fun g1 => ZIface.sret (gzdirect_m g1, g1)).
End GzqH.
