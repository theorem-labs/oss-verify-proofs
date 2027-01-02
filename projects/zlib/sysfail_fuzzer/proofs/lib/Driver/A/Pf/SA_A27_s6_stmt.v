(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s5_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Definition SA27_FILL : Z := (addr! (AddrAS.f_dsl_step + 0x4f5c)).     
Definition SA27_NOMUT : Z := (addr! (AddrAS.f_dsl_step + 0x5008)).    
Definition SA27_FLIP : Z := (addr! (AddrAS.f_dsl_step + 0x4aac)).     

Section SA27S6.
  Context {rc : runConstT}.
  Definition sa27_s6_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 md mk : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= md < 3 -> 0 <= mk < 2 ^ 64 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 56) [C8 (Z_to_bv 64 mk)] ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 -> rng RNG (S1 + 40) 80 ->
    (md = 2 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 2) x11 x12 x13 x14 x15 x16 x17 x18 x19
                  x20 x21 x22 x23 x24 x25 (Z_to_bv 64 md) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SA27_FILL) fc None m (seg_rom psegsAS))) ->
    (md = 1 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 2) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 mk)
                  x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 md) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SA27_NOMUT) fc None m (seg_rom psegsAS))) ->
    (md = 0 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 2) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 mk)
                  x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 md) x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SA27_FLIP) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               x20 x21 x22 x23 x24 x25 (Z_to_bv 64 md) x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_RET_CPY) fc None m (seg_rom psegsAS)).
End SA27S6.
