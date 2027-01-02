(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Definition A_IBE : Z := AddrAUS.f_inflateBackEnd.
Definition A_IBE_RA : Z := AddrAUS.f_inflateBackEnd + 0x84.
Definition abeA_frame (sp : Z) (m : mem) (jk : list byte) (x1 x8 x9 : word) : Prop :=
  rw_cells psegsAUS m (sp - 32) [CB 8 jk; C8 x9; C8 x8; C8 x1].
Definition abeA_geo (sp lo pv : Z) : Prop :=
  lo + 32 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 32
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAUS.img_hi <= pv
  /\ AddrAUS.img_hi <= lo.
Definition abeA_fp (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (sp - 32) 32 /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14.
Section Stmts.
Context {rc : runConstT}.
Definition abeA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (S zfh opq : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    abeA_geo sp lo pv -> abeA_fp RNG sp pv ->
    stk psegsAUS m lo sp -> mem_inv psegsAUS m -> rt_cellsA m ->
    rw_cells psegsAUS m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegsAUS m (pv + 72) [C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAUS m pv 112 ->
    0 < S < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    (forall (m' : mem) (jk : list byte) (a2 a4 a5 : word),
       munch [(sp - 32, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rt_cellsA m' -> stk psegsAUS m' lo (sp - 32) ->
       abeA_frame sp m' jk x1 x8 x9 ->
       rw_cells psegsAUS m' (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegsAUS m' (pv + 72) [C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)] ->
       shz0 psegsAUS m' pv 112 ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 A_IBE_RA) (Z_to_bv 64 (sp - 32)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56))
                  (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 opq) (Z_to_bv 64 S) a2 (Z_to_bv 64 zfh) a4 a5 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IBE) fc None m (seg_rom psegsAUS)).
Definition abeA_zf : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (sv : Z) (jk : list byte) (x1 x8 x9 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    abeA_geo sp lo pv -> abeA_fp RNG sp pv ->
    stk psegsAUS m lo (sp - 32) -> mem_inv psegsAUS m -> abeA_frame sp m jk x1 x8 x9 ->
    rw_cells psegsAUS m (pv + 56) [C8 (Z_to_bv 64 sv)] -> shz0 psegsAUS m pv 112 ->
    (forall (m' : mem),
       munch [(pv + 56, pv + 64)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo sp ->
       rw_cells psegsAUS m' (pv + 56) [C8 (Z_to_bv 64 0)] -> shz0 psegsAUS m' pv 112 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 32)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (shadow_of (pv + 56)))
               y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_IBE_RA) fc None m (seg_rom psegsAUS)).
End Stmts.
