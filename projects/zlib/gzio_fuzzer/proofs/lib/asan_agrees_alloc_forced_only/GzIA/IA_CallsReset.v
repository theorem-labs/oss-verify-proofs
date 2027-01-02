(* SPDX-License-Identifier: MIT *)
(** * GzIA.IA_CallsReset: inflateReset's call contract on gzio_fuzzer's ASan image at zlib 1.4.

    1.4's gz_look calls inflateReset (0xa438c: [jal 0xa6130]) when the handle's buffers exist; the 1.3.1 image had
    no such call, so [GzA.PGzlookOkA]'s Section carried no contract for it.  [GzR.GzReadCallsG.ireset_spec]'s text
    word for word, with plain's [call] as [GzContractsA.call_contract_A] (as [GzIA.IA_Calls.iend_specA]):
    - no fake frame, no credit, no live chunk: inflateReset allocates nothing, and the plain text's
      [iblocks i' = iblocks i] says it frees nothing either;
    - no caller buffer to an interceptor ([Bs] empty): its __asan_memset(strm + 40, 0, 16) writes the stream, an
      owned block whose chunk [env_A] makes live (as inflateInit2_'s, GzIA.IR14_W1);
    - one premise beyond plain's text, as IA_Calls': the stream is 8-aligned ([S mod 8 = 0]; gzio's is
      gz_state + 136, gz_state a malloc chunk), which the ASan walks' shadow arithmetic needs.
    inflateReset is 0xa6130..0xa6804 on the 1.4 ASan image (437 instructions, a 144-byte frame); it is GzAInst/GzStackA's
    [xpcA XAInflateReset], so an instance takes [reset_stack := xs XAInflateReset]. *)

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

(** The ASan link's inflateReset at zlib 1.4. *)
Definition GZC_INFLATERESET_A : Z := 0xa60d0.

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
  (* the stream apart from the inflate blocks, inflateEnd's own
     premise (IA_Calls.iend_specA): inflateReset writes both, and the light relation zriA carries no apartness. *)
  Forall (fun iv => S + ZSTREAM_SIZE <= fst iv \/ snd iv <= S) (fp_of addr (iblocks i)) ->
  0 < S -> S mod 8 = 0 ->
  callA GZC_INFLATERESET_A reset_stack 0 0 0 (O ++ iblocks i) (ret (gi_reset gops i)) [] Kx
    (fun _ => O ++ iblocks i)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells asegs m S (zs_head ni ai (i_tin i) no ao (i_tout i) p1 p2) /\ zri m S i /\ a0 = wz S
       /\ kx_off addr (O ++ iblocks i) sp Kx)
    (fun _ _ _ _ => [])
    (fun i' _ m' a0' =>
       a0' = gzw Z_OK /\ iblocks i' = iblocks i
       /\ (exists p1' p2', rw_cells asegs m' S (zs_head ni ai (i_tin i') no ao (i_tout i') p1' p2'))
       /\ zri m' S i').

End ResetCallA.
