(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzBoundS GzReadRun GzRdSFuel GzReadFuelS.
Open Scope Z_scope.

 
Definition gz_rstep (g g1 : gzst) : Prop :=
  GzBoundS.gz_lowU g1 /\ GzBoundS.gz_sum g1 <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP.

 
Definition rd_spre (g : gzst) (gh : ZHooksS.zgS) : Prop :=
  GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g /\ (gz_how g = COPY -> gz_avail_in g = 0) /\ GzBoundS.gz_bndU g
  /\ SysState.sys_wf (ZHooksS.gs_sys gh)
  /\ (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX).

Definition gzread_rstep_stmt : Prop :=
  forall (g : gzst) (gh : ZHooksS.zgS) (len : Z) (f sf : nat) r gh',
    rd_spre g gh -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat -> 0 <= len <= GZ_RD_LEN_MAX ->
    GzReadFuelS.rd_gzread2 f sf len g gh = MRet (r, gh') -> gz_rstep g (snd r).

Definition gzfread_rstep_stmt : Prop :=
  forall (g : gzst) (gh : ZHooksS.zgS) (size nitems : Z) (f sf : nat) r gh',
    rd_spre g gh -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat -> 0 <= size -> 0 <= nitems ->
    (size * nitems <= GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
    GzReadFuelS.rd_fread2 f sf size nitems g gh = MRet (r, gh') -> gz_rstep g (snd r).

Definition gzgetc_rstep_stmt : Prop :=
  forall (g : gzst) (gh : ZHooksS.zgS) (f sf : nat) r gh',
    rd_spre g gh -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    GzReadFuelS.rd_getc2 f sf g gh = MRet (r, gh') -> gz_rstep g (snd r).

Definition gzungetc_rstep_stmt : Prop :=
  forall (g : gzst) (gh : ZHooksS.zgS) (c : Z) (f sf : nat) r gh',
    rd_spre g gh -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    GzReadFuelS.rd_ungetc2 f sf c g gh = MRet (r, gh') -> gz_rstep g (snd r).

Definition gzgets_rstep_stmt : Prop :=
  forall (g : gzst) (gh : ZHooksS.zgS) (len : Z) (f sf : nat) r gh',
    rd_spre g gh -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat -> 0 <= len <= GZ_RD_LEN_MAX ->
    GzReadFuelS.rd_gets2 f sf len g gh = MRet (r, gh') -> gz_rstep g (snd r).
