(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac Image SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit I_lift Zh_kit ZA_kit Z_dimgA Zlib_iface I_lkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IRealS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzZriB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzIB Require Import IA_Calls.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section S.
Context {DS Cl : Type}.

(** inflateInit2_(strm, 31, "1.4", 112): IA_Calls' [iinit2_specA] at IRealS's handle. *)
Definition iinit2_bridge14S : Prop :=
  forall (gops : gz_ops (@M GSt) gptr DS gistA)
    (env : Cl -> GSt -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop)
    (frame : Cl -> GSt -> GSt -> mem -> mem -> word -> list (Z * Z) -> Prop)
    (client : Cl -> GSt -> word -> Z -> Z -> Prop)
    (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat))
    (RT : rt_sig) (nstep : node -> Model -> resp -> Model -> list event -> Prop)
    (cpc_of cstack_of : gz_callee -> Z) (init2_stack : Z),
  art_facts RT ->
  (forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
     exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2') ->
  cpc_of CMalloc = e_malloc ->
  256 + RT_STACK <= init2_stack /\ 112 + cstack_of CMalloc <= init2_stack ->
  env_laws bsegs gaddr env frame client ->
  law_A_keep gaddr env frame cl_live cl_frames RT ->
  (forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of gaddr O)) ->
  malloc_specA gops gaddr env frame cl_live cl_frames RT nstep cpc_of cstack_of ->
  memset_icontract RT e_asan_memset ->
  gi_init2 gops = IRealS.gi_init2_of (gmalloc gops) g_fresh ->
  iinit2_specA gops init2_stack gaddr zriA IRealS.i_tin IRealS.i_tout IRealS.iblocks env frame cl_live cl_frames RT nstep.

(** inflateEnd(strm): IA_Calls' [iend_specA] at IRealS's handle (zriA gives no window and a passing state, so
    IRealS's inflateEnd frees the state block alone, as IA_End's walks do). *)
Definition iend_bridge14S : Prop :=
  forall (gops : gz_ops (@M GSt) gptr DS gistA)
    (env : Cl -> GSt -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop)
    (frame : Cl -> GSt -> GSt -> mem -> mem -> word -> list (Z * Z) -> Prop)
    (client : Cl -> GSt -> word -> Z -> Z -> Prop)
    (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat))
    (RT : rt_sig) (nstep : node -> Model -> resp -> Model -> list event -> Prop)
    (cpc_of cstack_of : gz_callee -> Z) (end_stack : Z),
  art_facts RT ->
  (forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
     exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2') ->
  cpc_of CFree = e_free ->
  64 + RT_STACK <= end_stack /\ 64 + cstack_of CFree <= end_stack ->
  env_laws bsegs gaddr env frame client ->
  (forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of gaddr O)) ->
  free_specA gops gaddr env frame cl_live cl_frames RT nstep cpc_of cstack_of ->
  (forall i, gi_end gops i = IRealS.gi_end_of (gfree gops) i) ->
  iend_specA gops end_stack gaddr zriA IRealS.iblocks env frame cl_live cl_frames RT nstep.

End S.
