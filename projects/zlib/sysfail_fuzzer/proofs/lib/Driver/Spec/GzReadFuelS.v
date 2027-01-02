(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzRdOpsM GzReadFuel GzReadRun
  GzGetsM GzRdSFuel.
Open Scope Z_scope.

 
Definition rd_skip2 (f sf : nat) (g : gzst) :=
  GzReadM.gz_skip_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) sf f g.
Definition rd_read2 (f sf : nat) (len : Z) (g : gzst) :=
  GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f sf f len g.
Definition rd_gzread2 (f sf : nat) (len : Z) (g : gzst) :=
  GzReadM.gzread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f sf f len g.
Definition rd_ungetc2 (f sf : nat) (c : Z) (g : gzst) :=
  GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) sf f c g.
Definition rd_getc2 (f sf : nat) (g : gzst) :=
  GzRdOpsM.gzgetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f sf f g.
Definition rd_fread2 (f sf : nat) (size nitems : Z) (g : gzst) :=
  GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f sf f size nitems g.
Definition rd_gets2 (f sf : nat) (len : Z) (g : gzst) :=
  GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) sf f len g.

 
Definition gz_rd_fuel_stmtS : Prop :=
  forall (g : gzst) (gh : ZHooksS.zgS) (len : Z) (f sf : nat),
    GzReadFuel.rd_bounded g gh -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX) ->
    0 <= len <= GZ_RD_LEN_MAX -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    (gz_have g = 0 ->
       GzReadFuel.rd_fetch StrError.strerror_m ZHooksD.G0 f g gh
       = GzReadFuel.rd_fetch StrError.strerror_m ZHooksD.G0 GZ_RD_FUEL g gh)
    /\ rd_skip2 f sf g gh = rd_skip2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g gh
    /\ rd_read2 f sf len g gh = rd_read2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh
    /\ rd_gzread2 f sf len g gh = rd_gzread2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh
    /\ (forall c : Z, rd_ungetc2 f sf c g gh = rd_ungetc2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) c g gh)
    /\ rd_getc2 f sf g gh = rd_getc2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g gh
    /\ (forall size nitems : Z, 0 <= size -> 0 <= nitems ->
          (size * nitems <= GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
          rd_fread2 f sf size nitems g gh = rd_fread2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) size nitems g gh)
    /\ rd_gets2 f sf len g gh = rd_gets2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh.

 
Definition gz_rd_fuel_stmtS1 : Prop :=
  forall (g : gzst) (gh : ZHooksS.zgS) (len : Z) (f : nat),
    GzReadFuel.rd_bounded g gh -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX) ->
    0 <= len <= GZ_RD_LEN_MAX -> (GzRdSFuel.GZ_RD_SFUEL g <= f)%nat ->
    (gz_have g = 0 ->
       GzReadFuel.rd_fetch StrError.strerror_m ZHooksD.G0 f g gh
       = GzReadFuel.rd_fetch StrError.strerror_m ZHooksD.G0 GZ_RD_FUEL g gh)
    /\ rd_skip2 f f g gh = rd_skip2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g gh
    /\ rd_read2 f f len g gh = rd_read2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh
    /\ rd_gzread2 f f len g gh = rd_gzread2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh
    /\ (forall c : Z, rd_ungetc2 f f c g gh = rd_ungetc2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) c g gh)
    /\ rd_getc2 f f g gh = rd_getc2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g gh
    /\ (forall size nitems : Z, 0 <= size -> 0 <= nitems ->
          (size * nitems <= GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
          rd_fread2 f f size nitems g gh = rd_fread2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) size nitems g gh)
    /\ rd_gets2 f f len g gh = rd_gets2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh.
