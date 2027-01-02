(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s1_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Definition SA27_RET_U16A : Z := (addr! (AddrAS.f_dsl_step + 0x2c9c)).   
Definition SA27_DEPI : Z := (addr! (AddrAS.f_dsl_step + 0x5090)).       

Section SA27S2.
  Context {rc : runConstT}.
  Definition sa27_s2_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA fl pv sn : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (w48 w64 : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2 ^ 64 -> 0 <= sn < 2 ^ 64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 48) [C8 w48] -> rw_cells psegsAS m (S1 + 64) [C8 w64] ->
    rw_cells psegsAS m (S1 + 112) [C8 (Z_to_bv 64 sn)] ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 -> rng RNG (S1 + 48) 72 ->
    (pv = 0 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19
                  (Z_to_bv 64 vA) (Z_to_bv 64 2) (Z_to_bv 64 fl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SA27_DEPI) fc None m (seg_rom psegsAS))) ->
    (pv <> 0 -> sn = 0 -> forall m' : word -> option byte,
       rw_cells psegsAS m' (S1 + 64) [C8 (Z_to_bv 64 fl)] ->
       munch [(S1 + 64, S1 + 72)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19
                  (Z_to_bv 64 vA) (Z_to_bv 64 2) (Z_to_bv 64 sn) x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SA27_DEPI) fc None m' (seg_rom psegsAS))) ->
    (pv <> 0 -> sn <> 0 -> forall m' : word -> option byte,
       rw_cells psegsAS m' (S1 + 48) [C8 (Z_to_bv 64 pv)] -> rw_cells psegsAS m' (S1 + 64) [C8 (Z_to_bv 64 fl)] ->
       munch [(S1 + 48, S1 + 56); (S1 + 64, S1 + 72)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 SA27_RET_U16A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 vA) x11 x12 x13 x14 x15
                  x16 x17 x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 2) (Z_to_bv 64 sn) x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrAS.f_dsl_u16) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 x19
               (Z_to_bv 64 vA) x21 (Z_to_bv 64 fl) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_RET_HGET) fc None m (seg_rom psegsAS)).
End SA27S2.
