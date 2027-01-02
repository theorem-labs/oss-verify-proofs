(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require D_clx D_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness GzioNodes GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzContractsBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessHeadP HarnessTplP HarnessDefsP HarnessPreP HarnessEpiP.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section BridgeW.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.

Local Notation call_contract_AW := (call_contract_AW addr env frame cl_live cl_frames RT nstep).

(** The bits a call with one refusable trap of node [n] reads: one when [n] may refuse at the entry model. *)
Definition bit_of (n : node) (cf : config) : nat := if fs_refusable n (cfg_model cf) then 1%nat else 0%nat.

(** mkstemp's trap: the openat of the sealed name. *)
Definition MK_NODE : node := open_node (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE).
(** remove's trap: the plain unlinkat of the name. *)
Definition RM_NODE : node := NUnlinkat (bytes_of GZIO_NAME) false.

(** [mkstemp_stmtA]'s text in the word form. *)
Variable mk_stk : Z.
Definition mkstemp_stmtMW : Prop :=
  forall (T fT : Z) (kT : nat),
  call_contract_AW (bit_of MK_NODE) HW_MKSTEMP mk_stk 0 0 0 [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    ((T, T + 12) :: ERRNO_IV) [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ => a0 = wz T /\ client c s sp T 16
       /\ In (fT, kT) (cl_frames c) /\ fT <= T /\ T + 16 <= fT + fs_size kT - 8 /\ T mod 8 = 0
       /\ bytes_at bsegs m T (gz_bytes HW_TPL0)
       /\ (exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v]) /\ exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g])
    (fun _ _ _ _ => [(T, 12)])
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ bytes_at bsegs m' T (gz_bytes (GZIO_NAME ++ [0]))
       /\ exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]).

(** [REMOVE]'s text in the word form. *)
Definition remove_stmtMW : Prop :=
  forall (O : list (ptr * Z)) (P : Z),
  call_contract_AW (bit_of RM_NODE) HW_REMOVE 32 0 0 0 O (remove_path gops hops GZIO_NAME)
    ERRNO_IV [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at bsegs m P (gz_bytes (GZIO_NAME ++ [0]))
                                     /\ exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v])
    (fun _ _ _ _ => [])
    (fun _ _ m' _ => exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]).

End BridgeW.
