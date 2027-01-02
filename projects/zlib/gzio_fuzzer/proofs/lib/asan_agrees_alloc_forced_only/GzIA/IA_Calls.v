(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The ASan link: inflateInit2_, inflateEnd, and the "1.3.1" gz_look passes (.str.7). *)
Definition GZC_INFLATEINIT2_A : Z := 0xa67a4.
Definition GZC_INFLATEEND_A : Z := 0xacb98.
Definition GZC_ZVERSION_A : Z := 0x23f40.

(** The inflate state's size and its malloc cost. *)
Definition GIA_STATE_SIZE : Z := 7176.

Section ReadCallsA.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variables (init2_stack end_stack : Z).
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

Definition iinit2_specA : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (p1 p2 : list byte)
         (jmsg jstate : word) (jrest : list byte) (Kx : list (Z * Z)),
  disj_all [(S, S + ZSTREAM_SIZE)] Kx -> owned_in addr O [(S, S + ZSTREAM_SIZE)] -> 0 < S -> S mod 8 = 0 ->
  (length O <= 9)%nat ->
  callA GZC_INFLATEINIT2_A init2_stack 0 (mcost GIA_STATE_SIZE) 1 O (gi_init2 gops) [] Kx
    (fun r => match r with inl i => O ++ iblocks i | inr _ => O end)
    (fun _ _ m sp a0 a1 a2 a3 _ _ _ _ =>
       rw_cells asegs m S (zs_head ni ai ti no ao to p1 p2
                           ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest])
       /\ a0 = wz S /\ a1 = wz 31 /\ a2 = wz GZC_ZVERSION_A /\ a3 = wz ZSTREAM_SIZE /\ kx_off addr O sp Kx)
    (fun _ _ _ _ => [])
    (fun r _ m' a0' =>
       exists i, r = inl i /\ a0' = gzw Z_OK /\ i_tin i = 0 /\ i_tout i = 0
       /\ (exists p1' p2', rw_cells asegs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
       /\ zri m' S i
       /\ ivs_disjoint (fp_of addr (iblocks i))
       /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (iblocks i))
       /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr O))
                 (fp_of addr (iblocks i))).

(** inflateEnd(strm): the stream's allocations freed ([GzReadCalls.iend_spec]'s text). *)
Definition iend_specA : Prop :=
  forall (O : list (ptr * Z)) (S ni ai ti no ao to : Z) (i : IS) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx ->
  owned_in addr O [(S, S + ZSTREAM_SIZE)] ->
  Forall (fun iv => S + ZSTREAM_SIZE <= fst iv \/ snd iv <= S) (fp_of addr (iblocks i)) ->
  0 < S -> S mod 8 = 0 -> Forall (fun iv => 0 < fst iv) (fp_of addr (iblocks i)) ->
  callA GZC_INFLATEEND_A end_stack 0 0 0 (O ++ iblocks i) (gi_end gops i) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells asegs m S (zs_head ni ai ti no ao to p1 p2) /\ zri m S i /\ a0 = wz S
       /\ kx_off addr (O ++ iblocks i) sp Kx)
    (fun _ _ _ _ => [])
    (fun rc _ m' a0' =>
       a0' = gzw rc /\ rw_cells asegs m' S (zs_head ni ai ti no ao to p1 p2)
       /\ (exists j, rw_cells asegs m' (S + ZSTREAM_PUB) [CB 64 j])).

End ReadCallsA.
