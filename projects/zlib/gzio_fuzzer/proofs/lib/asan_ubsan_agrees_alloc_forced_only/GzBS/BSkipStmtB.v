(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzLibContractsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section SkipStmtB.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
(** gz_skip's entry pc, stack budget and runtime budget *)
Variables (skip_pc skip_stack : Z) (skip_fk : nat) (skip_cr : Z) (skip_lv : nat).

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation rd_live := (GzReadContracts.rd_live bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rd_res := (GzReadContracts.rd_res bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

(** What gz_skip's callers carry past the skip (the UBSan statement's post). *)
Definition skip_res (g : G) (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  rd_res file r s' m' a0'
  /\ x_pos (g_x g) <= x_pos (g_x (fst r)) <= x_pos (g_x g) + g_skip g
  /\ g_fd (fst r) = g_fd g /\ (snd r = 0 -> g_skip (fst r) = 0)
  /\ (snd r = 0 -> g_size g <> 0 -> g_size (fst r) <> 0)
  /\ x_pos (g_x (fst r)) + g_skip (fst r) <= x_pos (g_x g) + g_skip g
  /\ x_have (g_x (fst r)) <= x_have (g_x g)
  /\ errno_cellA m'.

(** gz_skip(state): skip the pending [g_skip g] bytes of output, or to the end of the file. *)
Definition gz_skip_stmtB : Prop :=
  forall (g : G) (file : Z),
  0 < g_skip g < 2 ^ 63 -> x_pos (g_x g) + g_skip g <= POS_MAX ->
  call_contract_A addr env frame cl_live cl_frames RT nstep skip_pc skip_stack skip_fk skip_cr skip_lv
    (owned (Some g)) (gz_skip gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => rd_live g file s m a0 /\ errno_cellA m) (fun _ _ _ _ => []) (skip_res g file).

End SkipStmtB.
