(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s6_stmt SA_A27_s6x_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

 
Definition sa27_lenf (l16m off nn : Z) : Z := if l16m <? nn - off then l16m + 1 else nn - off.

Section SA27S6F.
  Context {rc : runConstT}.
  Definition sa27_s6f_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA C off nn l16m mk fl : Z) (v : vmc) (bs : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x25 x28 x29 x30 x31 : word),
    0 < nn -> 0 <= off < nn -> 0 <= l16m < nn -> 0 <= mk < 2 ^ 64 -> 0 <= fl < 2 ^ 64 -> length bs = Z.to_nat nn ->
    vmc_wf v -> vA mod 8 = 0 ->
    VAT psegsAS m vA v -> shz0 psegsAS m vA VSIZE -> amem_rng vA VSIZE -> mem_inv psegsAS m ->
    rw_cells psegsAS m C [CB (Z.to_nat nn) bs] -> shz psegsAS m C nn -> amem_rng C nn ->
    rw_cells psegsAS m (S1 + 40) [C8 (Z_to_bv 64 C); C8 (Z_to_bv 64 nn); C8 (Z_to_bv 64 mk); C8 (Z_to_bv 64 fl)] ->
    (C + nn <= vA \/ vA + VSIZE <= C) -> (S1 + 120 <= C \/ C + nn <= S1 + 40) -> (S1 + 120 <= vA \/ vA + VSIZE <= S1 + 40) ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 ->
    rng RNG (S1 + 40) 80 -> rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG C nn -> rng RNG (shadow_of C) (Z.of_nat (nshz C nn)) ->
    (forall m' : word -> option byte,
       VAT psegsAS m' vA (set_rng v (snd (DslState.fill_bytes (Z.to_nat (sa27_lenf l16m off nn)) (mv_rng v) []))) ->
       rw_cells psegsAS m' C [CB (Z.to_nat nn)
         (firstn (Z.to_nat off) bs
          ++ map (Z_to_bv 8) (fst (DslState.fill_bytes (Z.to_nat (sa27_lenf l16m off nn)) (mv_rng v) []))
          ++ skipn (Z.to_nat (off + sa27_lenf l16m off nn)) bs)] ->
       munch [(vA + 168, vA + 176); (C, C + nn)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       forall y5 y6 y10 y11 y12 y13 y14 y16 y28 y29 : word,
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 y5 y6 (Z_to_bv 64 fl) x8 (Z_to_bv 64 S1) y10 y11 y12 y13 y14 x15 y16 (Z_to_bv 64 mk)
                  x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 (sa27_lenf l16m off nn)) (Z_to_bv 64 l16m) x23 (Z_to_bv 64 off) x25
                  (Z_to_bv 64 2) (Z_to_bv 64 SHB) y28 y29 x30 x31)
             F (Z_to_bv 64 SA27_JOIN) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 vA) (Z_to_bv 64 (l16m + 1)) (Z_to_bv 64 l16m) x23 (Z_to_bv 64 off) x25
               (Z_to_bv 64 2) (Z_to_bv 64 SHB) x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_FILL) fc None m (seg_rom psegsAS)).
End SA27S6F.
