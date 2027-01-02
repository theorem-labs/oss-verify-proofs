(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadM GzReadFuel GzReadRun.
Open Scope Z_scope.

Definition gz_read_runWL_stmt : Prop :=
  forall (f sf : nat) (len : Z) (g : gzst) (gh : ZHooksS.zgS) (bytes : list Z) (g' : gzst) (gh' : ZHooksS.zgS),
    GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 0 <= len ->
    GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f sf f len g gh
      = Prog.MRet ((bytes, g'), gh') ->
    Z.of_nat (length bytes) <= len.

Definition gzread_resL_stmt : Prop :=
  forall (f sf : nat) (len : Z) (g : gzst) (gh : ZHooksS.zgS) (r : Z) (bytes : list Z) (g' : gzst) (gh' : ZHooksS.zgS),
    GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    0 <= len <= GzReadM.GZ_RD_LEN_MAX ->
    GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f sf f len g gh
      = Prog.MRet ((r, bytes, g'), gh') ->
    -1 <= r /\ (0 < r -> r = Z.of_nat (length bytes)) /\ Z.of_nat (length bytes) <= len.
