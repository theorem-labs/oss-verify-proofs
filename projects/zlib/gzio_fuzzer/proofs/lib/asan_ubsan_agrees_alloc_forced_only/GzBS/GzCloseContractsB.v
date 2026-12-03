(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section CloseContractsA.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
(** The two sides' file predicates (GzR.GzReadContracts' [rd_eof], GzAW.GzWriteContractsA's [wr_ok]). *)
Variables (rd_eof wr_ok : St -> Z -> Prop).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
(** The write side's credit terms (GzAW.GzCreditA). *)
Variables (C K : Z) (phi : DS -> Z) (PHI0 : Z).

Local Notation car := (call_contract_Ar addr env frame cl_live cl_frames RT nstep).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation flusho := (cr_flusho C K phi PHI0 (cr_of FGz_init)).
Local Notation backo := (cr_backo C K phi).
Local Notation at_file := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_file := (GzContracts.res_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzclose's credit: its arm's. *)
Definition cr_close (f : option G) : Z :=
  match f with
  | Some g => if g_mode g =? GZ_READ then cr_of FGzclose_r else flusho f + cr_of FGz_error
  | None => 0
  end.

(** gzclose(file). *)
Definition gzclose_stmtAr : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> mode_ok f -> api_ok f ->
  car (pc_of FGzclose) (stack_of FGzclose) (fk_of FGzclose) (cr_close f) (fun r => backo (fst r)) (lv_of FGzclose)
    (owned f) (gzclose gops gfuel f) ERRNO_IV [] (fun r => owned (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       at_file f file s m a0 /\ GzReadContracts.rd_ok rd_eof f s /\ wr_okf wr_ok s f /\ errno_cellA m)
    (fun _ _ _ _ => [])
    (fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None /\ errno_cellA m').

End CloseContractsA.
