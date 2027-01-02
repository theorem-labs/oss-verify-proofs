(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition GZC_INFLATERESET_A : Z := 0x8dbdc.

Section ResetCallA.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable reset_stack : Z.
Variable addr : ptr -> Z.
Variable zri : mem -> Z -> IS -> Prop.
Variables (i_tin i_tout : IS -> Z).
Variable iblocks : IS -> list (ptr * Z).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.

Local Notation callA := (call_contract_A addr env frame cl_live cl_frames RT nstep).
Local Notation ret := (gret gops).

(** inflateReset(strm): Z_OK; the state is the model's reset, nothing allocated or freed, the totals the reset
    state's, next / avail as they were ([GzR.GzReadCallsG.ireset_spec]'s text). *)
Definition ireset_specA : Prop :=
  forall (O : list (ptr * Z)) (S ni ai no ao : Z) (i : IS) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx ->
  owned_in addr (O ++ iblocks i) [(S, S + ZSTREAM_SIZE)] ->
  (* the stream apart from the
     inflate blocks, inflateEnd's own premise (IA_Calls.iend_specA): inflateReset writes both, and the light relation
     zriB carries no apartness. *)
  Forall (fun iv => S + ZSTREAM_SIZE <= fst iv \/ snd iv <= S) (fp_of addr (iblocks i)) ->
  0 < S -> S mod 8 = 0 ->
  callA GZC_INFLATERESET_A reset_stack 0 0 0 (O ++ iblocks i) (ret (gi_reset gops i)) [] Kx
    (fun _ => O ++ iblocks i)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells bsegs m S (zs_head ni ai (i_tin i) no ao (i_tout i) p1 p2) /\ zri m S i /\ a0 = wz S
       /\ kx_off addr (O ++ iblocks i) sp Kx)
    (fun _ _ _ _ => [])
    (fun i' _ m' a0' =>
       a0' = gzw Z_OK /\ iblocks i' = iblocks i
       /\ (exists p1' p2', rw_cells bsegs m' S (zs_head ni ai (i_tin i') no ao (i_tout i') p1' p2'))
       /\ zri m' S i').

End ResetCallA.
