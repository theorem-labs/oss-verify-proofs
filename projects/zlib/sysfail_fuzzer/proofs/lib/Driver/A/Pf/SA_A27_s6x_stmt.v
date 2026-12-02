(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s6_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Definition SA27_JOIN : Z := (addr! (AddrAS.f_dsl_step + 0x500c)).    

Section SA27S6X.
  Context {rc : runConstT}.
  Definition sa27_s6x_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 C off nn mk fl : Z) (bs : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x25 x26 x28 x29 x30 x31 : word),
    0 < nn -> 0 <= off < nn -> 1 <= mk <= 255 -> 0 <= fl < 2 ^ 64 -> length bs = Z.to_nat nn ->
    mem_inv psegsAS m -> rw_cells psegsAS m C [CB (Z.to_nat nn) bs] -> shz psegsAS m C nn -> amem_rng C nn ->
    rw_cells psegsAS m (S1 + 40) [C8 (Z_to_bv 64 C)] -> rw_cells psegsAS m (S1 + 64) [C8 (Z_to_bv 64 fl)] ->
    (S1 + 120 <= C \/ C + nn <= S1 + 40) -> HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 ->
    rng RNG (S1 + 40) 80 -> rng RNG C nn -> rng RNG (shadow_of C) (Z.of_nat (nshz C nn)) ->
    (forall m' : word -> option byte,
       rw_cells psegsAS m' C [CB (Z.to_nat nn)
         (upd bs (Z.to_nat off) (Z_to_bv 8 (Z.lxor (bv_unsigned (nth (Z.to_nat off) bs (Z_to_bv 8 0))) mk)))] ->
       munch [(C, C + nn)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       forall y10 y11 y12 : word,
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 (Z_to_bv 64 fl) x8 (Z_to_bv 64 S1) y10 y11 y12 x13 x14 x15 x16 (Z_to_bv 64 mk)
                  x18 x19 x20 x21 x22 x23 (Z_to_bv 64 off) x25 x26 (Z_to_bv 64 SHB) x28 x29 x30 x31)
             F (Z_to_bv 64 SA27_JOIN) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 (Z_to_bv 64 mk)
               x18 x19 x20 x21 x22 x23 (Z_to_bv 64 off) x25 x26 (Z_to_bv 64 SHB) x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_FLIP) fc None m (seg_rom psegsAS)).
End SA27S6X.
