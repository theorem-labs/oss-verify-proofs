(* SPDX-License-Identifier: MIT *)
(** * HaltsRowsOkr — gzio_fuzzer's UBSan halts row with the exit set {0, 2} at the instance

    The chain [GzUD.UHaltsRows.gzio_halts_ubsan_gm] -> [gzio_halts_ubsan_rows] -> [gzio_halts_ubsan_vs] ->
    [GzUD.UHaltsFin.gzio_halts_ubsan_fin] -> [gzio_halts_ubsan_closed] (projects/zlib/gzio_fuzzer/proofs/lib/ubsan_halts_any_exit/GzUD/UHaltsTop.v), text for text, with
    [HaltsOkr.gzio_halts_ubsan_okr] in place of [gzio_halts_ubsan] (projects/zlib/gzio_fuzzer/proofs/lib/ubsan_halts_any_exit/GzUD/UHalts.v) and the five zlib-call premises
    of [HaltsOkr] discharged by [ModelsOk]. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MHarness MRowsInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUC3 Require GzPf80.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzNameOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUW Require UW_DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UStackTable UBudgets.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require UOblUm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUD Require Import UTop UModels UMRowsInst UHaltsRows UHaltsFin.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts Require Import ExitsIn ModelsOk HaltsOkr.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section HaltsGm.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable zrd : bool -> mem -> Z -> UDS -> Prop.

(** [UHaltsRows.gzio_halts_ubsan_gm] with the exit set [okr_codes]. *)
Definition gzio_halts_ubsan_gm_okr :=
  fun (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), um_obligations vsnprintf gfuel zrd) HRUN NAME_OK =>
    @gzio_halts_ubsan_okr UDS UIS um_strerror vsnprintf (@um_d_init2) um_d_deflate um_d_reset um_d_params (@um_d_end)
      (@um_i_init2) um_i_inflate um_i_reset (@um_i_end) gfuel ucs uxs zrd um_zri um_d_tin um_d_tout um_i_tin
      um_i_tout um_dblocks um_iblocks OBL HRUN NAME_OK ugzsb
      (@um_d_init2_okr) (@um_d_end_okr) (@um_i_init2_okr) um_i_inflate_okr (@um_i_end_okr).

End HaltsGm.

(** [UHaltsRows.gzio_halts_ubsan_rows] with the exit set [okr_codes]. *)
Definition gzio_halts_ubsan_rows_okr (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat)
    (GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel) (zrd : bool -> mem -> Z -> UDS -> Prop)
    (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), um_obligations vsnprintf gfuel zrd)
    (PF80 : pf80 vsnprintf) NAME_OK :=
  gzio_halts_ubsan_gm_okr vsnprintf gfuel zrd OBL (fun CE__ => @um_hrun CE__ vsnprintf gfuel GFUEL PF80) NAME_OK.

(** [UHaltsRows.gzio_halts_ubsan_vs] with the exit set [okr_codes]. *)
Definition gzio_halts_ubsan_vs_okr (gfuel : nat) (GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel)
    (zrd : bool -> mem -> Z -> UDS -> Prop)
    (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), um_obligations (gvs_of U.F_fpglue.FPP_gz) gfuel zrd) NAME_OK :=
  gzio_halts_ubsan_rows_okr (gvs_of U.F_fpglue.FPP_gz) gfuel GFUEL zrd OBL GzPf80.pf80_gvs NAME_OK.

(** [UHaltsFin.gzio_halts_ubsan_fin] with the exit set [okr_codes]. *)
Definition gzio_halts_ubsan_fin_okr (zrd : bool -> mem -> Z -> UDS -> Prop)
    (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), um_obligations (gvs_of U.F_fpglue.FPP_gz) um_fuel zrd) :=
  gzio_halts_ubsan_vs_okr um_fuel um_fuel_ok zrd OBL GzNameOk.name_ok.

(** [gzio_halts_ubsan_closed] (projects/zlib/gzio_fuzzer/proofs/lib/ubsan_halts_any_exit/GzUD/UHaltsTop.v) with the exit set [okr_codes]. *)
Theorem gzio_halts_ubsan_closed_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source okr_codes
    (mkImage Tgt_gzio_fuzzer_ubsan.M.loaded_segments Tgt_gzio_fuzzer_ubsan.M.init_pc
             Tgt_gzio_fuzzer_ubsan.M.phdrs).
Proof.
  exact (gzio_halts_ubsan_fin_okr (UW_DInstance.zrdf gaddr Br_qzd.dinvq) (fun CE RN => @UOblUm.um_obl CE RN um_fuel)).
Qed.
