(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s2_stmt SA_A27_s7_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Definition SA27_RET_REP : Z := (addr! (AddrAS.f_dsl_step + 0x5078)).     
Definition SA27_RET_HPUT : Z := (addr! (AddrAS.f_dsl_step + 0x508c)).    

Section SA27S8.
  Context {rc : runConstT}.
  Definition sa27_s8_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA C nn : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= C < 2 ^ 64 -> 0 <= nn < 2 ^ 64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 40) [C8 (Z_to_bv 64 C); C8 (Z_to_bv 64 nn)] ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 -> rng RNG (S1 + 40) 80 ->
    evtF psegsAS RNG Q
      (MS (mkR (Z_to_bv 64 SA27_RET_REP) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 vA)
               (Z_to_bv 64 AddrAS.d___str__40) (Z_to_bv 64 0) (Z_to_bv 64 C) (Z_to_bv 64 nn) x15 x16 x17 x18 x19
               (Z_to_bv 64 vA) (Z_to_bv 64 nn) x22 (Z_to_bv 64 C) x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrAS.f_dsl_report) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               (Z_to_bv 64 vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_RET_NOTE) fc None m (seg_rom psegsAS)).

  Definition sa27_s9_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA C nn kind : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (Z_to_bv 64 SA27_RET_HPUT) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 vA)
               (Z_to_bv 64 kind) (Z_to_bv 64 C) (Z_to_bv 64 nn) x14 x15 x16 x17 x18 x19
               (Z_to_bv 64 vA) (Z_to_bv 64 nn) (Z_to_bv 64 kind) (Z_to_bv 64 C) x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrAS.f_dsl_hput) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               (Z_to_bv 64 vA) (Z_to_bv 64 nn) (Z_to_bv 64 kind) (Z_to_bv 64 C) x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_RET_REP) fc None m (seg_rom psegsAS)).

  Definition sa27_s10_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 0) x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
               x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_RET_HPUT) fc None m (seg_rom psegsAS)).
End SA27S8.
