(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzReadFuel GzReadRun
  GzRdSFuel GzReadFuelS GzReadFuelSPf.
Open Scope Z_scope.

 
Definition gz_rd_fuel_stmtSC : Prop :=
  forall (g : gzst) (gh : ZHooksS.zgS) (len : Z) (f sf : nat),
    GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX) ->
    0 <= len <= GZ_RD_LEN_MAX -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    (gz_have g = 0 ->
       GzReadFuel.rd_fetch StrError.strerror_m ZHooksD.G0 f g gh
       = GzReadFuel.rd_fetch StrError.strerror_m ZHooksD.G0 GZ_RD_FUEL g gh)
    /\ GzReadFuelS.rd_skip2 f sf g gh = GzReadFuelS.rd_skip2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g gh
    /\ GzReadFuelS.rd_read2 f sf len g gh = GzReadFuelS.rd_read2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh
    /\ GzReadFuelS.rd_gzread2 f sf len g gh = GzReadFuelS.rd_gzread2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh
    /\ (forall c : Z, GzReadFuelS.rd_ungetc2 f sf c g gh = GzReadFuelS.rd_ungetc2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) c g gh)
    /\ GzReadFuelS.rd_getc2 f sf g gh = GzReadFuelS.rd_getc2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g gh
    /\ (forall size nitems : Z, 0 <= size -> 0 <= nitems ->
          (size * nitems <= GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
          GzReadFuelS.rd_fread2 f sf size nitems g gh
          = GzReadFuelS.rd_fread2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) size nitems g gh)
    /\ GzReadFuelS.rd_gets2 f sf len g gh = GzReadFuelS.rd_gets2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh.

 
Definition gz_rd_fuel_stmtSC1 : Prop :=
  forall (g : gzst) (gh : ZHooksS.zgS) (len : Z) (f : nat),
    GzReadM.gz_rhinv g -> GzReadRun.gz_msgok g -> GzReadRun.gz_rdW g -> (gz_how g = COPY -> gz_avail_in g = 0) ->
    SysState.sys_wf (ZHooksS.gs_sys gh) ->
    (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX) ->
    0 <= len <= GZ_RD_LEN_MAX -> (GzRdSFuel.GZ_RD_SFUEL g <= f)%nat ->
    (gz_have g = 0 ->
       GzReadFuel.rd_fetch StrError.strerror_m ZHooksD.G0 f g gh
       = GzReadFuel.rd_fetch StrError.strerror_m ZHooksD.G0 GZ_RD_FUEL g gh)
    /\ GzReadFuelS.rd_skip2 f f g gh = GzReadFuelS.rd_skip2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g gh
    /\ GzReadFuelS.rd_read2 f f len g gh = GzReadFuelS.rd_read2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh
    /\ GzReadFuelS.rd_gzread2 f f len g gh = GzReadFuelS.rd_gzread2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh
    /\ (forall c : Z, GzReadFuelS.rd_ungetc2 f f c g gh = GzReadFuelS.rd_ungetc2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) c g gh)
    /\ GzReadFuelS.rd_getc2 f f g gh = GzReadFuelS.rd_getc2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) g gh
    /\ (forall size nitems : Z, 0 <= size -> 0 <= nitems ->
          (size * nitems <= GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
          GzReadFuelS.rd_fread2 f f size nitems g gh
          = GzReadFuelS.rd_fread2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) size nitems g gh)
    /\ GzReadFuelS.rd_gets2 f f len g gh = GzReadFuelS.rd_gets2 GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) len g gh.

Theorem gz_rd_fuel_SC : gz_rd_fuel_stmtSC.
Proof.
  intros g gh len f sf RH MO RW CP W F2 L LF LS.
  assert (J : GzReadFuelSPf.fj g gh) by exact (GzReadFuelSPf.fj_intro g gh (conj RH MO) RW W CP F2).
  split.
  { intros H0. unfold GzReadFuel.rd_fetch. exact (GzReadFuelSPf.fetch_at f g gh J H0 LF). }
  split.
  { unfold GzReadFuelS.rd_skip2, gz_skip_m.
    exact (GzReadFuelSPf.skip_stable (GzRdSFuel.GZ_RD_SFUEL g) sf f g gh J (GzReadFuelSPf.sphi_lt_sfuel g gh J) LS LF). }
  split; [exact (GzReadFuelSPf.rd_read_stable f sf len g gh J L LF LS)|].
  split; [exact (GzReadFuelSPf.rd_gzread_stable f sf len g gh J L LF LS)|].
  split; [intros c; exact (GzReadFuelSPf.rd_ungetc_stable f sf c g gh J LF LS)|].
  split; [exact (GzReadFuelSPf.rd_getc_stable f sf g gh J LF LS)|].
  split; [intros size nitems S0 N0 SN; exact (GzReadFuelSPf.rd_fread_stable f sf size nitems g gh J LF LS S0 N0 SN)|].
  exact (GzReadFuelSPf.rd_gets_stable f sf len g gh J ltac:(lia) LF LS).
Qed.

Theorem gz_rd_fuel_SC1 : gz_rd_fuel_stmtSC1.
Proof.
  intros g gh len f RH MO RW CP W F2 L LS.
  pose proof (Nat.le_trans _ _ _ (GzReadFuelSPf.sfuel_ge g) LS) as LF.
  exact (gz_rd_fuel_SC g gh len f f RH MO RW CP W F2 L LF LS).
Qed.
