(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzBoundS GzErrorS StrError GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m GzPutRun.
Open Scope Z_scope.

Definition gzwrite_inc (len : Z) : Z := if len <? 2^31 then len else 0.

Definition gzwrite_growth_stmt : Prop :=
  forall g a src len (gh gh' : ZHooksS.zgS) r g',
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> 0 <= len ->
    (0 < len < 2^31 -> len <= GzWrite_m.zlen src /\ GzWrite_m.byte_list src) -> gz_u32 (gz_have g) ->
    GzBoundS.gz_lowU g -> GzBoundS.gz_sum g + gzwrite_inc len <= GzBoundS.GZ_OFF_MAX ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzWrite_m.gzwrite_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0)) StrError.strerror_m
      g a src len gh = Prog.MRet ((r, g'), gh') ->
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + gzwrite_inc len /\ gz_mode g' = gz_mode g.

Definition gzfwrite_growth_stmt : Prop :=
  forall g a src size nitems (gh gh' : ZHooksS.zgS) r g',
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    0 <= size < 2^64 -> 0 <= nitems < 2^64 ->
    (size = 0 \/ 2^64 <= size * nitems \/ size * nitems < 2^31) ->
    (0 < size * nitems < 2^31 -> size * nitems <= GzWrite_m.zlen src /\ GzWrite_m.byte_list src) -> gz_u32 (gz_have g) ->
    GzBoundS.gz_lowU g -> GzBoundS.gz_sum g + GzPutRun.gzfwrite_inc size nitems <= GzBoundS.GZ_OFF_MAX ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzPut_m.gzfwrite_m (ZHooksS.hooksS ZHooksD.G0) g a src size nitems gh = Prog.MRet ((r, g'), gh') ->
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzPutRun.gzfwrite_inc size nitems
    /\ gz_mode g' = gz_mode g.

Definition gzputc_growth_stmt : Prop :=
  forall g a c (gh gh' : ZHooksS.zgS) r g',
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> gz_u32 (gz_have g) ->
    GzBoundS.gz_lowU g -> GzBoundS.gz_sum g + 1 <= GzBoundS.GZ_OFF_MAX ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzPut_m.gzputc_m (ZHooksS.hooksS ZHooksD.G0) g a c gh = Prog.MRet ((r, g'), gh') ->
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + 1 /\ gz_mode g' = gz_mode g.

Definition gzputs_growth_stmt : Prop :=
  forall g a str (gh gh' : ZHooksS.zgS) r g',
    (gz_mode g = GZ_WRITE -> GzWriteRun.gz_wokw g) -> GzWrite_m.byte_list str -> gz_u32 (gz_have g) ->
    GzBoundS.gz_lowU g -> GzBoundS.gz_sum g + gzwrite_inc (GzWrite_m.zlen str) <= GzBoundS.GZ_OFF_MAX ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    GzPut_m.gzputs_m (ZHooksS.hooksS ZHooksD.G0) g a str gh = Prog.MRet ((r, g'), gh') ->
    GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + gzwrite_inc (GzWrite_m.zlen str)
    /\ gz_mode g' = gz_mode g.
