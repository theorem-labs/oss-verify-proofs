(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzErrorS.
Import ListNotations.
Open Scope Z_scope.

Section GzReadFuel.
  Variable strerror_m : Z -> list Z.
  Variable garb : Z -> Z -> Z.

  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
   
  Definition rd_look : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> ZIface.SM G (Z * gzst) :=
    fun G h => @gz_look_m strerror_m (@GzErrorS.gz_error_h) G h.
  Definition rd_decomp (f : nat) : forall {G : Type}, ZHooksS.gzhooks G -> gzst -> gz_target -> Z ->
      ZIface.SM G (Z * list Z * gzst) :=
    fun G h => @gz_decomp_m strerror_m (@GzErrorS.gz_error_h) G h f.

   
  Definition rd_fetch (f : nat) (g : gzst) :=
    gz_fetch_m strerror_m (@GzErrorS.gz_error_h) (@rd_look) (@rd_decomp f) hk f g.
  Definition rd_skip (f : nat) (g : gzst) :=
    gz_skip_m strerror_m (@GzErrorS.gz_error_h) (@rd_look) (@rd_decomp f) hk f f g.
  Definition rd_read (f : nat) (len : Z) (g : gzst) :=
    gz_read_m strerror_m (@GzErrorS.gz_error_h) (@rd_look) (@rd_decomp f) hk f f f len g.
  Definition rd_gzread (f : nat) (len : Z) (g : gzst) :=
    gzread_m strerror_m (@GzErrorS.gz_error_h) (@rd_look) (@rd_decomp f) hk f f f len g.

   
  Definition rd_bounded (g : gzst) (gh : ZHooksS.zgS) : Prop :=
    gz_rhinv g /\ gz_size g <= GZ_RD_BUF_MAX /\ 0 <= gz_want g <= GZ_RD_BUF_MAX
    /\ SysState.sysm_file_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX.

   
  Definition gz_rd_fuel_stmt : Prop :=
    forall (g : gzst) (gh : ZHooksS.zgS) (len : Z) (f : nat),
      rd_bounded g gh -> 0 <= len <= GZ_RD_LEN_MAX -> (GZ_RD_FUEL <= f)%nat ->
      rd_fetch f g gh = rd_fetch GZ_RD_FUEL g gh
      /\ rd_skip f g gh = rd_skip GZ_RD_FUEL g gh
      /\ rd_read f len g gh = rd_read GZ_RD_FUEL len g gh
      /\ rd_gzread f len g gh = rd_gzread GZ_RD_FUEL len g gh.
End GzReadFuel.
