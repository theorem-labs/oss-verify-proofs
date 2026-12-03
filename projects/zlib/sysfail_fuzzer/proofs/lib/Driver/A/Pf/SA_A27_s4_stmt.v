(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s2_stmt SA_A27_s3_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Definition SA27_RET_ZAL : Z := (addr! (AddrAS.f_dsl_step + 0x4a7c)).    

 
Definition sa27_mask (v : vmc) (P : list byte) : Z := 1 + u8_val v P mod 255.
 
Definition sa27_newn (md off n : Z) : Z := if md =? 1 then (if off =? 0 then 1 else off) else n.

Section SA27S4.
  Context {rc : runConstT}.
  Definition sa27_s4_stmt : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (SP S1 vA n o16 l16 md : Z) (v : vmc) (P : list byte)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x28 x29 x30 x31 : word),
    0 < n < 2 ^ 64 -> 0 <= o16 < 2 ^ 64 -> 0 <= l16 < 2 ^ 64 -> 0 <= md < 2 ^ 64 ->
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P ->
    shbase_ok psegsAS m -> shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAS.img_hi <= vA -> 0 < mv_prog_len v ->
    rw_cells psegsAS m (S1 + 56) [C8 (Z_to_bv 64 o16)] -> rw_cells psegsAS m (S1 + 80) [C8 (Z_to_bv 64 md)] ->
    (S1 + 120 <= vA \/ vA + VSIZE <= S1 + 48) -> (S1 + 120 <= mv_prog v \/ mv_prog v + mv_prog_len v <= S1 + 48) ->
    HIGHMEM_LO <= S1 -> S1 + 120 <= 2 ^ 64 ->
    rng RNG (S1 + 48) 72 -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (md <> 1 -> 65536 < n -> forall m' : word -> option byte,
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shbase_ok psegsAS m' -> shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       forall y10 y11 y12 y13 y14 : word,
       evtF psegsAS RNG Q
         (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) y10 y11 y12 y13 y14 x15 x16 x17 x18 x19
                  (Z_to_bv 64 vA) x21 (Z_to_bv 64 n) (Z_to_bv 64 (shadow_of (vA + 16))) (Z_to_bv 64 (o16 mod n)) (Z_to_bv 64 n)
                  (Z_to_bv 64 (vA + 32)) (Z_to_bv 64 SHB) x28 x29 x30 x31)
             F (Z_to_bv 64 SA27_DEPI) fc None m' (seg_rom psegsAS))) ->
    (md = 1 \/ n <= 65536 -> forall m' : word -> option byte,
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shbase_ok psegsAS m' -> shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       rw_cells psegsAS m' (S1 + 56) [C8 (Z_to_bv 64 (sa27_mask v P))] ->
       munch [(vA + 16, vA + 24); (S1 + 56, S1 + 64)] m m' -> wmono psegsAS m m' ->
       forall y12 y13 y14 : word,
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 SA27_RET_ZAL) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 vA)
                  (Z_to_bv 64 (sa27_newn md (o16 mod n) n)) y12 y13 y14 x15 x16 x17 x18 x19
                  (Z_to_bv 64 vA) x21 (Z_to_bv 64 n) (Z_to_bv 64 l16) (Z_to_bv 64 (o16 mod n))
                  (Z_to_bv 64 (sa27_newn md (o16 mod n) n)) (Z_to_bv 64 md) (Z_to_bv 64 SHB) x28 x29 x30 x31)
             F (Z_to_bv 64 AddrAS.f_dsl_zalloc) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S1) (Z_to_bv 64 l16) x11 x12 x13 x14 x15 x16 x17 x18 x19
               (Z_to_bv 64 vA) x21 (Z_to_bv 64 n) (Z_to_bv 64 (shadow_of (vA + 16))) (Z_to_bv 64 (shadow_of (vA + 32)))
               (Z_to_bv 64 (vA + 16)) (Z_to_bv 64 (vA + 32)) (Z_to_bv 64 SHB) x28 x29 x30 x31)
          F (Z_to_bv 64 SA27_RET_U16B) fc None m (seg_rom psegsAS)).
End SA27S4.
