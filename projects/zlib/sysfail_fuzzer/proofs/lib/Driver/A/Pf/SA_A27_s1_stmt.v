(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Definition SA27_RET_FLAG : Z := (addr! (AddrAS.f_dsl_step + 0x8e4)).    
Definition SA27_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0x2c74)).   

Section SA27S1.
  Context {rc : runConstT}.
  Definition sa27_s1_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA fl : Z) (v : vmc) (P : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (w72 w80 w112 : word)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    fl = 0 \/ fl = 1 ->
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P ->
    shbase_ok psegsAS m -> shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAS.img_hi <= vA -> 0 < mv_prog_len v ->
    rw_cells psegsAS m (S1 + 72) [C8 w72; C8 w80] -> rw_cells psegsAS m (S1 + 112) [C8 w112] ->
    (S1 + 120 <= vA \/ vA + VSIZE <= S1 + 72) -> (S1 + 120 <= mv_prog v \/ mv_prog v + mv_prog_len v <= S1 + 72) ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 ->
    rng RNG (S1 + 72) 48 -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall m' : word -> option byte,
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shbase_ok psegsAS m' -> shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       rw_cells psegsAS m' (S1 + 72) [C8 (Z_to_bv 64 (fl + 1)); C8 (Z_to_bv 64 (u8_val v P mod 3))] ->
       rw_cells psegsAS m' (S1 + 112) [C8 (Z_to_bv 64 0)] ->
       munch [(vA + 16, vA + 24); (S1 + 72, S1 + 88); (S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 SA27_RET_HGET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1)
                  (Z_to_bv 64 vA) (Z_to_bv 64 (fl + 1)) (Z_to_bv 64 (S1 + 112)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 vA) x21
                  (Z_to_bv 64 fl) (Z_to_bv 64 (shadow_of (vA + 16))) (Z_to_bv 64 (shadow_of (vA + 32))) (Z_to_bv 64 (vA + 16))
                  (Z_to_bv 64 (vA + 32)) (Z_to_bv 64 SHB) x28 x29 x30 x31)
             F (Z_to_bv 64 AddrAS.f_dsl_hget) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 fl) x11 x12 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 vA) x21 x22 x23 x24 x25 x26 (Z_to_bv 64 SHB) x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_RET_FLAG) fc None m (seg_rom psegsAS)).
End SA27S1.
