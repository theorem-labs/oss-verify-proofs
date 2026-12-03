(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzCallees.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ZAllocU.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Hypothesis CPC_MALLOC : cpc_of CMalloc = 0x27ff8.
Hypothesis CPC_FREE : cpc_of CFree = 0x27eb8.

Local Notation call := (call_contract usegs env frame).

(** zcalloc(opaque, items, size) = malloc(items * size) *)

(** zcfree(opaque, ptr) = free(ptr), of a block the gz layer owns *)
Lemma zcfree_specU : free_spec usegs gops cpc_of cstack_of addr env frame ->
  forall (O1 O2 : list (ptr * Z)) (p : ptr) (n : Z),
  call Z_ZCFREE (cstack_of CFree) (O1 ++ (p, n) :: O2) (gfree gops (Some p)) [] (fp_of addr (O1 ++ O2))
    (fun _ => O1 ++ O2)
    (fun _ _ _ _ _ a1 _ _ _ _ _ _ => a1 = wz (addr p))
    (fun _ _ _ _ => True).
Proof.
  intros FREE O1 O2 p n. unfold call_contract.
  intros until lo. intros ENV -> LO SP16 FRM.
  eapply implM_evt with (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (addr p)) (wz (addr p)) a2
                                                      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                                 F (wz 0x27eb8) fc None m (seg_rom usegs)).
  - unfold Z_ZCFREE. zstep. zstep. apply evt_done. reflexivity.
  - intros ms' ->. rewrite <- CPC_FREE. eapply (FREE O1 O2 p n); [exact ENV| reflexivity| exact LO| exact SP16| exact FRM].
Qed.

(** zcfree(opaque, NULL) = free(NULL) *)

End ZAllocU.
