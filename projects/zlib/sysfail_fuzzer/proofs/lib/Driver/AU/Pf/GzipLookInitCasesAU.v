(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzErrorS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitOracleAU GzipLookInitLiftAU GzipLookInitCellsAU LookCleanupAU.
Module Cells:=GzipLookInitCellsAU. Module Oracle:=GzipLookInitOracleAU.
Local Open Scope Z_scope.
Local Opaque ZIface.sbind ZIface.sret GzErrorS.gz_error_h Inflate.inflateInit2_m.
Definition after g bi fi bo fo r (hk:ZHooksS.gzhooks ZHooksS.zgS) :=
  let '(os,zr):=r in match os with
  | Some ist=>ZIface.sret (true,Cells.state g bi fi bo fo (GzInf (ZIface.zr_strm zr) ist))
  | None=>LookCleanupAU.cleanup (gz_set_size 0 (gz_set_out None (gz_set_in None (GzLookAllocU.la_g1 g bi fi bo fo)))) (Some bi) (Some bo) hk
  end.
Lemma split_grants g bi fi bo fo :
  GzLookAllocU.la_cases g (Some (bi,fi)) (Some (bo,fo)) =
  (fun hk=>ZIface.sbind (Oracle.init hk) (fun v=>after g bi fi bo fo v hk)).
Proof.
  cbv beta iota zeta delta [GzLookAllocU.la_cases Oracle.init GzipLookInitLiftAU.model Cells.state GzLookAllocU.la_g1
     after LookCleanupAU.cleanup LookCleanupAU.report GzReadM.gz_free_opt].
  reflexivity.
Qed.
