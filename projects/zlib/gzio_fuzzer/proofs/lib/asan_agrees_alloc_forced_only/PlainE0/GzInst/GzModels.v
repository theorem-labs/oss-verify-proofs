(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzStackTable.  (* GzModelsRS' table, as the 1.4 GzInst/GzModels *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require GzModelsRS.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The zlib states. *)
Definition GDS : Type := GzModelsRS.GDS.
Definition GIS : Type := GzModelsRS.GISR.

(** The allocator's model takes the ceiling (GzSt's [g_malloc] / [g_free] / [g_fresh]), so the zlib calls that
    allocate or free do too. *)
Section WithCeiling.
Context {CE__ : Ceiling}.
Definition gm_d_init2 : Z -> Z -> M GSt (GDS + Z) := GzModelsRS.gr_d_init2.
Definition gm_d_end : GDS -> M GSt Z := GzModelsRS.gr_d_end.
Definition gm_i_init2 : M GSt (GIS + Z) := GzModelsRS.gr_i_init2.
Definition gm_i_end : GIS -> M GSt Z := GzModelsRS.gr_i_end.
End WithCeiling.
(** inflate takes the ceiling as the other allocating calls do (it allocates its window). *)
Definition gm_i_inflate {CE__ : Ceiling} (i : GIS) (inb : list Z) (ao : Z)
    : M GSt (GIS * Z * list Z * Z * option (list Z)) :=
  GzModelsRS.gr_i_inflate i inb ao.

(** deflate's other calls (DInstance, DP_Bridge). *)
Definition gm_d_deflate : GDS -> list Z -> Z -> Z -> GDS * Z * list Z * Z := GzModelsRS.gr_d_deflate.
Definition gm_d_reset : GDS -> GDS := GzModelsRS.gr_d_reset.
Definition gm_d_params : GDS -> Z -> Z -> Z -> GDS * list Z * Z := GzModelsRS.gr_d_params.

(** inflateReset: IRealS's. *)
Definition gm_i_reset (i : GIS) : GIS := GzModelsRS.gr_i_reset i.

(** strerror's text is never read. *)
Definition gm_strerror (z : Z) : list Z := GzModelsRS.gr_strerror z.

(** The stream relations, footprints and totals. *)
Definition gm_zrd : bool -> mem -> Z -> GDS -> Prop := GzModelsRS.gr_zrd.
Definition gm_zri : mem -> Z -> GIS -> Prop := GzModelsRS.gr_zri.
Definition gm_d_tin : GDS -> Z := GzModelsRS.gr_d_tin.
Definition gm_d_tout : GDS -> Z := GzModelsRS.gr_d_tout.
Definition gm_i_tin : GIS -> Z := GzModelsRS.gr_i_tin.
Definition gm_i_tout : GIS -> Z := GzModelsRS.gr_i_tout.
Definition gm_dblocks : GDS -> list (gptr * Z) := GzModelsRS.gr_dblocks.
Definition gm_iblocks : GIS -> list (gptr * Z) := GzModelsRS.gr_iblocks.

(** The leaf callees' stack budgets (GzModelsRS' tables, GzH/GzStackTable's [cs] / [xs]). *)
Definition gm_cs (c : gz_callee) : Z := GzModelsRS.gr_cs c.
Definition gm_xs (x : gz_xcallee) : Z := GzModelsRS.gr_xs x.

(** The harness's stack bound at these budgets. *)
Lemma gm_gzsb : gzio_gz_stack gm_cs gm_xs <= 4194304.
Proof. exact GzModelsRS.gr_gzsb. Qed.
