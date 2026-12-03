(* SPDX-License-Identifier: MIT *)
(** * HaltsRowsOkr — gzio_fuzzer's plain halts row with the exit set {0, 2} at the instance

    The chain [GzInst.GzModelsGm.gzio_halts_plain_gm] -> [GzOblAll.gzio_halts_plain_open] ->
    [GzHaltsRows.gzio_halts_plain_rows] -> [GzHaltsRows.gzio_halts_plain_fin], text for text, with
    [HaltsOkr.gzio_halts_plain_okr] in place of [gzio_halts_plain] (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzHalts.v) and the five zlib-call premises of
    [HaltsOkr] discharged by [ModelsOk].  [gzio_halts_plain_okr_fin]'s one premise is [NAME_OK], as
    [gzio_halts_plain_fin]'s ([name_ok] (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzNameOk.v)). *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Ceiling Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzEnv GzModels GzModelsGm GzOblAll GzOblC GzOblC11 GzHaltsRows.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MHandle MApiS MHarness MOpen MRowsInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzC3 Require GzPf80.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts Require Import ExitsIn ModelsOk HaltsOkr.
Local Open Scope Z_scope.

Section HaltsGm.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** [GzModelsGm.gzio_halts_plain_gm] with the exit set [okr_codes]. *)
Definition gzio_halts_plain_gm_okr :=
  fun (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_obligations vsnprintf gfuel) HRUN NAME_OK =>
    @gzio_halts_plain_okr GDS GIS gm_strerror vsnprintf (@gm_d_init2) gm_d_deflate gm_d_reset gm_d_params (@gm_d_end)
      (@gm_i_init2) (@gm_i_inflate) gm_i_reset (@gm_i_end) gfuel gm_cs gm_xs gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
      gm_i_tout gm_dblocks gm_iblocks OBL HRUN NAME_OK gm_gzsb
      (@gm_d_init2_okr) (@gm_d_end_okr) (@gm_i_init2_okr) (@gm_i_inflate_okr) (@gm_i_end_okr).

End HaltsGm.

(** [GzOblAll.gzio_halts_plain_open] with the exit set [okr_codes]. *)
Definition gzio_halts_plain_open_okr (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat) :=
  fun (OPEN : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_open vsnprintf gfuel) HRUN NAME_OK =>
    gzio_halts_plain_gm_okr vsnprintf gfuel (fun CE__ RN__ => gm_obligations_of_open vsnprintf gfuel (OPEN CE__ RN__))
      HRUN NAME_OK.

(** [GzHaltsRows.gzio_halts_plain_rows] with the exit set [okr_codes]. *)
Definition gzio_halts_plain_rows_okr (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat)
    (GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel)
    (OPEN : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_open_c vsnprintf gfuel)
    (PF80 : pf80 vsnprintf) NAME_OK :=
  gzio_halts_plain_open_okr vsnprintf gfuel (fun CE__ RN__ => gm_open_of_c vsnprintf gfuel (OPEN CE__ RN__))
    (fun CE__ => @gm_hrun CE__ vsnprintf gfuel GFUEL PF80) NAME_OK.

(** [GzHaltsRows.gzio_halts_plain_fin] with the exit set [okr_codes]: its one premise is [NAME_OK]. *)
Definition gzio_halts_plain_okr_fin NAME_OK :=
  gzio_halts_plain_rows_okr (gvs_of F_fpglue.FPP_gz) gz_fuel gz_fuel_ok
    (fun CE__ RN__ => @gm_open_c_inst CE__ RN__ gz_fuel) GzPf80.pf80_gvs NAME_OK.
