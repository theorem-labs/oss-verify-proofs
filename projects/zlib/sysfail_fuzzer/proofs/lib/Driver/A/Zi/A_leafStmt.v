(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.



Definition A_IMK : Z := AddrAS.f_inflateMark.                          
Definition A_IGH : Z := AddrAS.f_inflateGetHeader.                     



Definition alfA_geo (sp lo pv S : Z) : Prop :=
  lo + 16 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 16
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAS.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrAS.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrAS.img_hi <= lo.

 
Definition alfA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 16) 16
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.

 
Definition alfA_live (m : mem) (pv S zah zfh mode : Z) : Prop :=
  rw_cells psegsAS m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh)]
  /\ rw_cells psegsAS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]
  /\ shz0 psegsAS m pv 112 /\ shz0 psegsAS m S 7176
  /\ 0 < zah < 2 ^ 64 /\ 0 < zfh < 2 ^ 64 /\ 16180 <= mode <= 16211.

Section Stmts.
Context {rc : runConstT}.



Definition amk_low (mode len was : Z) : Z :=
  if mode =? 16195 then len else if mode =? 16204 then (was - len) mod 2 ^ 32 else 0.
Definition amkA : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh mode back was len : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    alfA_geo sp lo pv S -> alfA_fp RNG sp pv S -> stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    alfA_live m pv S zah zfh mode ->
    rw_cells psegsAS m (S + 108) [C4 (Z_to_bv 64 len)] ->
    rw_cells psegsAS m (S + 7164) [C4 (Z_to_bv 64 back); C4 (Z_to_bv 64 was)] ->
    0 <= len < 2 ^ 32 -> 0 <= was < 2 ^ 32 -> - 2 ^ 31 <= back < 2 ^ 31 ->
    (forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 16, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (back * 65536 + amk_low mode len was))
                  a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IMK) fc None m (seg_rom psegsAS)).


Definition aghA : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S hp : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh mode wrap head done : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    alfA_geo sp lo pv S -> alfA_fp RNG sp pv S -> stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    alfA_live m pv S zah zfh mode ->
    rw_cells psegsAS m (S + 16) [C4 (Z_to_bv 64 wrap)] -> - 2 ^ 31 <= wrap < 2 ^ 31 ->
    rw_cells psegsAS m (S + 56) [C8 (Z_to_bv 64 head)] ->
    

    rw_cells psegsAS m (hp + 72) [C4 (Z_to_bv 64 done)] -> u8ro psegsAS m (shadow_of (hp + 72)) [Z_to_bv 8 0] ->
    0 <= hp -> amem_rng (hp + 72) 4 -> AddrAS.img_hi <= hp + 72 -> (hp + 76 <= lo \/ sp <= hp + 72) ->
    (hp + 76 <= pv \/ pv + 112 <= hp + 72) -> (hp + 76 <= S \/ S + 7176 <= hp + 72) ->
    rng RNG (hp + 72) 4 -> rng RNG (shadow_of (hp + 72)) 1 ->
    (Z.land wrap 2 = 0 ->
     forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 16, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    (Z.land wrap 2 <> 0 ->
     forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 16, sp); (S + 56, S + 64); (hp + 72, hp + 76)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rt_cellsA m' -> stk psegsAS m' lo sp -> alfA_live m' pv S zah zfh mode ->
       rw_cells psegsAS m' (S + 56) [C8 (Z_to_bv 64 hp)] -> rw_cells psegsAS m' (hp + 72) [C4 (Z_to_bv 64 0)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 hp) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IGH) fc None m (seg_rom psegsAS)).
End Stmts.
