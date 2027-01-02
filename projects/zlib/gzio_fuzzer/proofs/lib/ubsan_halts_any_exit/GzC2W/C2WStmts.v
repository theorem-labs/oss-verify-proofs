(* SPDX-License-Identifier: MIT *)
(** * GzC2W.C2WStmts — the statements c2's public write wrappers take beyond GzContracts (half of c2)

    gz_comp is taken as [GzContracts.gz_comp_stmt] itself (it gives [w_back], the position
    used and [x.pos] kept, 0 or -1), and so is gz_zero ([GzContracts.gz_zero_stmt], proved by
    the projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v; PGzFlush and projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC2W/PGzPutc.v take it, and [gz_zero_c2w] below has no user left).
    gz_write is taken as [GzContracts.gz_write_stmt] (proved by 
    GzWriteP): its post is [gz_write_c2w]'s below plus the direct flag kept, so [gz_write_c2w] has no user left either.  The four wrappers are proved against GzContracts' API statements (gzfwrite's has had its buffer
    above sp since commit B). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Stmts.
Variable segs : list Segment.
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
Variable wr_ok : St -> Z -> Prop.

Local Notation contract := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation at_file' := (at_file segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w' := (res_w segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(* ------------------------------------------------------------------------- *)
(* The internal calls, with what the wrappers need back                      *)
(* ------------------------------------------------------------------------- *)

(** [GzContracts.gz_zero_stmt], and back: [w_back], the position used grown by at most [len], [x.pos] not
    lowered, 0 or -1.
    zlib 1.4: gz_zero(state) has no len argument and
    writes [state->skip] (> 0) zeros, so [len] becomes [g_skip g] (no binder, no a1 conjunct). *)
Definition gz_zero_c2w : Prop :=
  forall (g : G) (file : Z),
  0 < g_skip g < 2 ^ 63 -> g_mode g = GZ_WRITE -> x_pos (g_x g) + g_skip g <= POS_MAX -> fresh_ok g -> msg_ok g ->
  out_ok g ->
  contract FGz_zero (Some g) (gz_zero gops gfuel g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file' (Some g) file s m a0 /\ wr_ok s (g_fd g))
    (fun r s' m' a0' => res_w' file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) <= gz_used g + g_skip g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r)) /\ (snd r = 0 \/ snd r = -1)).

(** [GzContracts.gz_write_stmt], and back: [w_back], the position used grown by at most [len], [x.pos] not
    lowered, [len] or 0. *)
Definition gz_write_c2w : Prop :=
  forall (g : G) (file Bf len : Z) (buf : list Z),
  0 <= len < 2 ^ 31 -> zlen buf = len -> Forall (fun c => 0 <= c < 256) buf -> g_mode g = GZ_WRITE ->
  gz_room (Some g) len -> fresh_ok g -> msg_ok g -> out_ok g ->
  contract FGz_write (Some g) (gz_write gops gfuel g buf len) [] (fun r => Some (fst r))
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ =>
       at_file' (Some g) file s m a0 /\ bytes_at segs m Bf (gz_bytes buf) /\ a1 = wz Bf /\ a2 = wz len
       /\ wr_ok s (g_fd g))
    (fun r s' m' a0' => res_w' file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) <= gz_used g + len
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r)) /\ (snd r = 0 \/ snd r = len)).

End Stmts.
