(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzTop GzHalts GzModels.
Import ListNotations.
Open Scope Z_scope.

Section Inst.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** GzTop's open record at the instance. *)
Definition gm_obligations : Prop :=
  gz_machine_obligations gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end gm_i_init2
    gm_i_inflate gm_i_reset gm_i_end gfuel gm_cs gm_xs gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin gm_i_tout
    gm_dblocks gm_iblocks.

End Inst.

Section Halts.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** The issued row at the instance: GzHalts.gzio_halts_plain from [OBL] (each ceiling and run draw's
    [gm_obligations]), the model side's [HRUN] and the named initial-fs premise [NAME_OK] at these model
    functions; the stack bound is [gm_gzsb]. *)
Definition gzio_halts_plain_gm :=
  fun (OBL : forall (CE__ : Ceiling) (RN__ : RunRnd), gm_obligations vsnprintf gfuel) HRUN NAME_OK =>
    @gzio_halts_plain GDS GIS gm_strerror vsnprintf (@gm_d_init2) gm_d_deflate gm_d_reset gm_d_params (@gm_d_end)
      (@gm_i_init2) (@gm_i_inflate) gm_i_reset (@gm_i_end) gfuel gm_cs gm_xs gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
      gm_i_tout gm_dblocks gm_iblocks OBL HRUN NAME_OK gm_gzsb.

End Halts.
