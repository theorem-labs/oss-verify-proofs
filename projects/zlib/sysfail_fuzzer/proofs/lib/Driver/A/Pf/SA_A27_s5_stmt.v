(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s2_stmt SA_A27_s4_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Definition SA27_RET_CPY : Z := (addr! (AddrAS.f_dsl_step + 0x4a9c)).    

Section SA27S5.
  Context {rc : runConstT}.
  Definition sa27_s5_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA n l16 cp pv nn : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (w40 : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x26 x27 x28 x29 x30 x31 : word),
    0 < n < 2 ^ 64 -> 0 <= l16 < 2 ^ 64 -> 0 <= cp < 2 ^ 64 -> 0 <= pv < 2 ^ 64 -> 0 <= nn < 2 ^ 64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 40) [C8 w40; C8 (Z_to_bv 64 pv)] ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 -> rng RNG (S1 + 40) 80 ->
    (cp = 0 ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 cp) x11 x12 x13 x14 x15 x16 x17 x18 x19
                  (Z_to_bv 64 vA) x21 (Z_to_bv 64 n) (Z_to_bv 64 l16) x24 (Z_to_bv 64 nn) x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SA27_DEPI) fc None m (seg_rom psegsAS))) ->
    (cp <> 0 -> forall m' : word -> option byte,
       rw_cells psegsAS m' (S1 + 40) [C8 (Z_to_bv 64 cp); C8 (Z_to_bv 64 nn)] ->
       munch [(S1 + 40, S1 + 56)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 SA27_RET_CPY) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 cp) (Z_to_bv 64 pv)
                  (Z_to_bv 64 nn) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 (l16 mod n + 1)) (Z_to_bv 64 (l16 mod n))
                  (Z_to_bv 64 l16) x24 (Z_to_bv 64 nn) x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrAS.f___asan_memcpy) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 cp) x11 x12 x13 x14 x15 x16 x17 x18 x19
               (Z_to_bv 64 vA) x21 (Z_to_bv 64 n) (Z_to_bv 64 l16) x24 (Z_to_bv 64 nn) x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_RET_ZAL) fc None m (seg_rom psegsAS)).
End SA27S5.
