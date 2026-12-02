(*                                 SITE P_dsl_hclear_seg_r2, the UBSan (DU) TWIN (        R3,    ,    ) of       's plain
                                      ; proof owner        (     the owner of the plain site owns the DU twin's proof).
                 w2                       l.48-75 (dsl_hclear_seg, the UBSan dsl_hclear walk; hclear_list l.34), carried to r2
   UBSan. r2 UBSan pin             (        ), symbol + offset (objdump): dsl_hclear+0x0 .. +0x60 is the 11-15 UBSan sequence
   instruction for instruction: and a2,a0,7 ; bnez -> dsl_hclear+0x60 (unimp) ; li 16 ; bgeu slot -> +0x60 ; add &h[0] = vA+192 ;
   two shifts and a sub (24 * slot) ; not ; bltu -> +0x60 (pointer overflow) ; add ; lw kind ; beqz -> +0x58 ret ; ld p ; li 4 ;
   sw/sd/sd zero ; beq kind,4 -> +0x5c j inflateEnd ; li 3 ; bne kind,3 -> +0x58 ret ; +0x54 j deflateEnd.
   So the 11-15 UBSan statement is kept word for word: its premises (vA mod 8 = 0, 0 < vA, vA + VSIZE <= 2^64, slot < 16; the
   UBSan checks are the not-taken trap branches) and its four exits (exit 1 also frees a0: the UBSan code overwrites it with
   24 * slot). Nothing stronger. Only the vocabulary moves, as in the plain twin:                      (P_DSL_HCLEAR, VmCells)
   instead of the 11-15 Sp/USpVm; [hclear_list] inlined (firstn ++ hzero :: skipn); the destructor entries are AddrU's.
   Module (       ): OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.P_dsl_hclear_seg_r2.
   Use as a Section Hypothesis named P_dsl_hclear_seg_r2 : P_dsl_hclear_seg_r2_stmt. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
Import ListNotations.
Open Scope Z_scope.

Definition P_HCLR_DEFLATE_END_r2 : Z := AddrU.f_deflateEnd.
Definition P_HCLR_INFLATE_END_r2 : Z := AddrU.f_inflateEnd.

Definition P_dsl_hclear_seg_r2_stmt : Prop :=
  forall (Q : machine_state -> Prop) (vA slot : Z) (v : vmc) (k p n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 -> mem_inv psegs m ->
  0 <= slot < 16 -> nth_error (mv_h v) (Z.to_nat slot) = Some (k, p, n) ->
  (* exit 1: empty slot, nothing happens *)
  (k = 0 -> forall (y10 y11 y12 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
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
