(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDP Require DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUD Require Import UTop.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The zlib states (GzModels' [GDS] / [GIS]). *)
Definition UDS : Type := DInstance.dstate gptr.
Definition UIS : Type := gptr.

(** The calls that allocate or free take the ceiling, as GzSt's allocator does. *)
Section WithCeiling.
Context {CE__ : Ceiling}.
Definition um_d_init2 : Z -> Z -> M GSt (UDS + Z) := DInstance.gd_init2_of g_malloc g_free g_fresh.
Definition um_d_end : UDS -> M GSt Z := DInstance.gd_end_of g_free.
Definition um_i_init2 : M GSt (UIS + Z) := IInstance.gi_init2_of g_malloc.
Definition um_i_end : UIS -> M GSt Z := IInstance.gi_end_of g_free.
End WithCeiling.

(** deflate's other calls.  [um_d_params] is DP_Bridge.gd_params_of's text at [gptr]. *)
Definition um_d_deflate : UDS -> list Z -> Z -> Z -> UDS * Z * list Z * Z := DInstance.gd_deflate_of.
Definition um_d_reset : UDS -> UDS := DInstance.gd_reset_of.
Definition um_d_params (d : UDS) (ao level strategy : Z) : UDS * list Z * Z :=
  let x0 := DeflateState.set_strm (DInstance.dd_x d)
              (DInstance.call_strm (DeflateState.ds_strm (DInstance.dd_x d)) [] ao) in
  let '(x1, rc) := DP_Model.deflateParams_core x0 level strategy in
  (DInstance.set_dx d x1, rev (DeflateState.cs_out_rev (DeflateState.ds_strm x1)), rc).

(** inflate itself and inflateReset never run. *)
Definition um_i_inflate (i : UIS) (_ : list Z) (_ : Z) : M GSt (UIS * Z * list Z * Z * option (list Z)) :=
  mret (i, 0, [], Z_DATA_ERROR, None).
Definition um_i_reset (i : UIS) : UIS := i.

(** strerror's text is never read. *)
Definition um_strerror (_ : Z) : list Z := [].

(** The inflate stream relation at usegs, the footprints and totals. *)
Definition um_zri : mem -> Z -> UIS -> Prop := zriU.
Definition um_d_tin : UDS -> Z := DInstance.d_tin.
Definition um_d_tout : UDS -> Z := DInstance.d_tout.
Definition um_i_tin : UIS -> Z := IInstance.i_tin.
Definition um_i_tout : UIS -> Z := IInstance.i_tout.
Definition um_dblocks : UDS -> list (gptr * Z) := DInstance.dblocks.
Definition um_iblocks : UIS -> list (gptr * Z) := IInstance.iblocks.

Section Inst.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable zrd : bool -> mem -> Z -> UDS -> Prop.

(** GzUD/UTop's open record at the instance. *)
Definition um_obligations : Prop :=
  gz_machine_obligations_u um_strerror vsnprintf um_d_init2 um_d_deflate um_d_reset um_d_params um_d_end um_i_init2
    um_i_inflate um_i_reset um_i_end gfuel ucs uxs zrd um_zri um_d_tin um_d_tout um_i_tin um_i_tout um_dblocks
    um_iblocks.

End Inst.
