(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s6_stmt SA_A27_s6x_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Definition SA27_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x5054)).    
 
Definition sa27_kstr (fl : Z) : Z := if fl =? 0 then AddrAS.d___str__79 else AddrAS.d___str__78.
 
Definition sa27_m5 (md len : Z) : Z := if md =? 2 then len else 0.

Section SA27S7.
  Context {rc : runConstT}.
  Definition sa27_s7n_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 fl : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= fl < 2 ^ 64 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 64) [C8 (Z_to_bv 64 fl)] ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 -> rng RNG (S1 + 40) 80 ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 (Z_to_bv 64 fl) x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_JOIN) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_NOMUT) fc None m (seg_rom psegsAS)).

  Definition sa27_s7_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA fl kind n md off len mk : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x8 x10 x11 x12 x13 x14 x15 x16 x18 x19 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= fl < 2 ^ 64 -> 0 <= kind < 2 ^ 64 -> 0 <= n < 2 ^ 64 -> 0 <= md < 3 -> 0 <= off < 2 ^ 64 -> 0 <= len < 2 ^ 64 ->
    0 <= mk < 2 ^ 64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 72) [C8 (Z_to_bv 64 kind)] -> rw_cells psegsAS m (S1 + 112) [C8 (Z_to_bv 64 n)] ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 -> rng RNG (S1 + 40) 80 ->
    evtF psegsAS RNG Q
      (MS (mkR (Z_to_bv 64 SA27_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 (Z_to_bv 64 fl) x8 (Z_to_bv 64 S1) (Z_to_bv 64 vA)
               (Z_to_bv 64 AddrAS.d___str__77) (Z_to_bv 64 (sa27_kstr fl)) (Z_to_bv 64 md) (Z_to_bv 64 n) (Z_to_bv 64 off)
               (Z_to_bv 64 (sa27_m5 md len)) (Z_to_bv 64 mk) x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 len) (Z_to_bv 64 kind) x23
               (Z_to_bv 64 off) x25 (Z_to_bv 64 md) x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 (Z_to_bv 64 fl) x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 (Z_to_bv 64 mk)
               x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 len) x22 x23 (Z_to_bv 64 off) x25 (Z_to_bv 64 md) x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_JOIN) fc None m (seg_rom psegsAS)).
End SA27S7.
