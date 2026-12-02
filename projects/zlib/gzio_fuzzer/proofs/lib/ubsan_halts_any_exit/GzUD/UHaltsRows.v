(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MHarness MRowsInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUC3 Require GzPf80.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UStackTable UBudgets.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUD Require Import UTop UHalts UModels UMRowsInst.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section Halts.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable zrd : bool -> mem -> Z -> UDS -> Prop.

(** The issued row at the instance: GzUD/UHalts.gzio_halts_ubsan from [OBL] (each ceiling and run draw's
    [um_obligations]), the model side's [HRUN] and the named initial-fs premise [NAME_OK] at these model functions;
    the stack bound is UBudgets' [ugzsb]. *)
Definition gzio_halts_ubsan_gm :=
  fun (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), um_obligations vsnprintf gfuel zrd) HRUN NAME_OK =>
    @gzio_halts_ubsan UDS UIS um_strerror vsnprintf (@um_d_init2) um_d_deflate um_d_reset um_d_params (@um_d_end)
      (@um_i_init2) um_i_inflate um_i_reset (@um_i_end) gfuel ucs uxs zrd um_zri um_d_tin um_d_tout um_i_tin
      um_i_tout um_dblocks um_iblocks OBL HRUN NAME_OK ugzsb.

End Halts.

Definition gzio_halts_ubsan_rows (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat)
    (GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel) (zrd : bool -> mem -> Z -> UDS -> Prop)
    (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), um_obligations vsnprintf gfuel zrd)
    (PF80 : pf80 vsnprintf) NAME_OK :=
  gzio_halts_ubsan_gm vsnprintf gfuel zrd OBL (fun CE__ => @um_hrun CE__ vsnprintf gfuel GFUEL PF80) NAME_OK.

Definition gzio_halts_ubsan_vs (gfuel : nat) (GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel)
    (zrd : bool -> mem -> Z -> UDS -> Prop)
    (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), um_obligations (gvs_of U.F_fpglue.FPP_gz) gfuel zrd) NAME_OK :=
  gzio_halts_ubsan_rows (gvs_of U.F_fpglue.FPP_gz) gfuel GFUEL zrd OBL GzPf80.pf80_gvs NAME_OK.
