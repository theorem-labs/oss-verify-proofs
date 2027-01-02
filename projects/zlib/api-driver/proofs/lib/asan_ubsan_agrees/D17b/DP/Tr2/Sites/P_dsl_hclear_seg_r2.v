(*                           SITE P_dsl_hclear_seg_r2 (RULING R3, owner       ), from 11-15 w2 D17b/DP/Sp/P_hclear.v l.44
   (P_dsl_hclear_seg; hclear_list l.30), carried to r2. r2 plain pin: dsl_hclear = 17 instructions, the 11-15 sequence word for
   word (slot*24 by two shifts and a sub; lw kind @192; beqz -> ret; ld p @200; li 4; sw/sd/sd zero; beq 4 -> j inflateEnd;
   li 3; bne 3 -> ret; j deflateEnd), so only the vocabulary moves: D17b/DP/Tr2/PSpFrame (P_DSL_HCLEAR, VmCells) instead of
   the 11-15 Sp/PSpFrame. [hclear_list] is inlined (firstn ++ hzero :: skipn), so the Tr2/Sp/P_hclear.v proof closes this
   by conversion. Use as a Section Hypothesis named P_dsl_hclear_seg_r2 : P_dsl_hclear_seg_r2_stmt. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
Import ListNotations.
Open Scope Z_scope.

Definition P_HCLR_DEFLATE_END_r2 : Z := AddrP.f_deflateEnd.
Definition P_HCLR_INFLATE_END_r2 : Z := AddrP.f_inflateEnd.

Definition P_dsl_hclear_seg_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (vA slot : Z) (v : vmc) (k p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> 0 <= vA -> vA + VSIZE <= 2^64 -> mem_inv psegs m ->
  0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (k, p, n) ->
  (* exit 1: empty slot, nothing happens *)
  (k = 0 -> forall (y11 y12 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegs))) ->
  (* exit 2: a kind without destructor (K_RAW, K_ZBUF, junk): slot cleared, return *)
  (k <> 0 -> k <> 3 -> k <> 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' vA (set_h v (firstn (Z.to_nat slot) (mv_h v) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h v))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  (* exit 3: K_DEF: at deflateEnd's entry with a0 = p, the slot already cleared *)
  (k = 3 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' vA (set_h v (firstn (Z.to_nat slot) (mv_h v) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h v))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_HCLR_DEFLATE_END_r2) fc None m' (seg_rom psegs))) ->
  (* exit 4: K_INF: at inflateEnd's entry *)
  (k = 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' vA (set_h v (firstn (Z.to_nat slot) (mv_h v) ++ hzero :: skipn (S (Z.to_nat slot)) (mv_h v))) ->
     munch [(vA + VH_OFF + 24 * slot, vA + VH_OFF + 24 * slot + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_HCLR_INFLATE_END_r2) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 slot) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_DSL_HCLEAR) fc None m (seg_rom psegs)).
