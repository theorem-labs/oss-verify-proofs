(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.
Local Notation wz z := (Z_to_bv 64 z).
Definition A_IC : Z := AddrAS.f_inflateCopy.
Definition A_IC_RA_ZA : Z := AddrAS.f_inflateCopy + 0x134.
Definition A_IC_RA_MS : Z := AddrAS.f_inflateCopy + 0x14c.
Definition A_IC_RA_ZW : Z := AddrAS.f_inflateCopy + 0x1b0.
Definition A_IC_RA_ZF : Z := AddrAS.f_inflateCopy + 0x1e0.
Definition A_IC_RA_M1 : Z := AddrAS.f_inflateCopy + 0x278.
Definition A_IC_RA_M2 : Z := AddrAS.f_inflateCopy + 0x28c.
Definition A_IC_RA_M3 : Z := AddrAS.f_inflateCopy + 0x398.
Definition A_MEMCPY : Z := AddrAS.f___asan_memcpy.
Definition A_MEMSET : Z := AddrAS.f___asan_memset.
Definition rebaseA (S C p : Z) : Z := if (S + 1384 <=? p) && (p <=? S + 7156) then C + 1384 + (p - (S + 1384)) else p.
Definition rebase_dcA (S C lc dc : Z) : Z :=
  if (S + 1384 <=? lc) && (lc <=? S + 7156) then C + 1384 + (dc - (S + 1384)) else dc.
Definition aicA_frame (sp : Z) (m : mem) (c0 : cell) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegsAS m (sp - 112)
    [c0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
Definition aicA_geo (sp lo pv pd : Z) : Prop :=
  lo + 112 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 112 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAS.img_hi <= pv
  /\ 0 < pd /\ pd mod 8 = 0 /\ amem_rng pd 112 /\ (pd + 112 <= lo \/ sp <= pd) /\ AddrAS.img_hi <= pd
  /\ (pd + 112 <= pv \/ pv + 112 <= pd) /\ AddrAS.img_hi <= lo.
Definition aicA_fp (RNG : footprint) (sp pv pd : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 112 - AM_STK) (112 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG pd 112 /\ rng RNG (shadow_of pd) 14.
Definition aicA_blk (RNG : footprint) (lo pv pd B : Z) : Prop :=
  0 < B /\ B mod 8 = 0 /\ amem_rng B 7176 /\ AddrAS.img_hi <= B /\ B + 7176 <= lo
  /\ (pv + 112 <= B \/ B + 7176 <= pv) /\ (pd + 112 <= B \/ B + 7176 <= pd)
  /\ rng RNG B 7176 /\ rng RNG (shadow_of B) 897.
Section Stmts.
Context {rc : runConstT}.
Definition aicA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq mode : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd -> aicA_blk RNG lo pv pd S ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh); C8 (wz opq)] -> shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m S [C8 (wz pv); C4 (wz mode)] -> shz0 psegsAS m S 7176 ->
    0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 < zfh < 2 ^ 64 -> 0 <= opq < 2 ^ 64 -> 16180 <= mode <= 16211 ->
    (forall (m' : mem) (j0 : list byte) (a3 a5 a6 : word),
       munch [(sp - 112, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
       stk psegsAS m' lo (sp - 112) ->
       aicA_frame sp m' (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh); C8 (wz opq)] -> shz0 psegsAS m' pv 112 ->
       rw_cells psegsAS m' S [C8 (wz pv); C4 (wz mode)] -> shz0 psegsAS m' S 7176 ->
       evtF psegsAS RNG Q
         (MS (mkR (wz A_IC_RA_ZA) (wz (sp - 112)) x3 x4 x5 x6 x7 x8 (wz S) (wz opq) (wz 1) (wz 7176) a3 (wz zah) a5 a6 x17
                  (wz 7176) (wz (pv + 72)) (wz (pv + 64)) (wz (pv + 80)) (wz SHB) (wz pd) (wz pv)
                  (wz (shadow_of (pv + 72))) (wz (shadow_of (pv + 64))) (wz (shadow_of (pv + 80))) x28 x29 x30 x31)
             F (wz zah) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz pd) (wz pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (wz A_IC) fc None m (seg_rom psegsAS)).
Definition aicA_ret (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp : Z) (m : mem) (rcv : Z)
    (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    Q (MS (mkR x1 (wz sp) x3 x4 y5 y6 y7 x8 x9 (wz rcv) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegsAS)).
Definition aicA_fail_post (Q : machine_state -> Prop) (F : bvmap 5 word) (fc : bv 32) (sp lo pd : Z) (m : mem)
    (rcv : Z) (x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  forall (m' : mem),
    munch [(pd + 56, pd + 64)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo sp ->
    rw_cells psegsAS m' (pd + 56) [C8 (wz 0)] ->
    aicA_ret Q F fc sp m' rcv x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
Definition aicA_za0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (j0 j56 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pd + 56) [CB 8 j56] -> shz0 psegsAS m pd 112 ->
    aicA_fail_post Q F fc sp lo pd m (-4) x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 (wz SHB) (wz pd) y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_ZA) fc None m (seg_rom psegsAS)).
Definition aicA_zaC : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp C : Z) (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < C < 2 ^ 64 ->
    evtF psegsAS RNG Q
      (MS (mkR (wz A_IC_RA_MS) (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) y9 (wz C) (wz 0) (wz 7176) y13 y14 y15 y16 y17
               (wz 7176) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_MEMSET) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (wz C) y11 y12 y13 y14 y15 y16 y17
               (wz 7176) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_ZA) fc None m (seg_rom psegsAS)).
Definition aicA_ms : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S W wbits zah opq : Z)
         (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd -> aicA_blk RNG lo pv pd S ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 64) [C8 (wz zah)] -> rw_cells psegsAS m (pv + 80) [C8 (wz opq)] -> shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m (S + 88) [C8 (wz W)] -> shz0 psegsAS m S 7176 ->
    0 <= W < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    (W <> 0 -> rw_cells psegsAS m (S + 68) [C4 (wz wbits)] /\ 0 <= wbits <= 23) ->
    (W = 0 ->
     forall (a3 : word),
       evtF psegsAS RNG Q
         (MS (mkR (wz A_IC_RA_M1) (wz (sp - 112)) y3 y4 y5 y6 y7 y8 (wz S) (wz pd) (wz pv) (wz 112) a3 y14 y15 y16 y17
                  (wz (S + 88)) y19 (wz 0) (wz (pv + 80)) (wz SHB) (wz pd) (wz pv)
                  y25 (wz (shadow_of (S + 88))) (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
             F (wz A_MEMCPY) fc None m (seg_rom psegsAS))) ->
    (W <> 0 ->
     evtF psegsAS RNG Q
       (MS (mkR (wz A_IC_RA_ZW) (wz (sp - 112)) y3 y4 y5 y6 y7 y8 (wz S) (wz opq) (wz (2 ^ wbits)) (wz 1) (wz opq) (wz zah)
                y15 y16 y17
                (wz (S + 88)) y19 (wz (pv + 64)) (wz (pv + 80)) (wz SHB) (wz pd) (wz pv)
                y25 (wz (shadow_of (S + 88))) (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
           F (wz zah) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 (wz S) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz (pv + 64)) (wz (pv + 80)) (wz SHB) (wz pd) (wz pv)
               y25 (wz (shadow_of (pv + 64))) (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
          F (wz A_IC_RA_MS) fc None m (seg_rom psegsAS)).
Definition aicA_zw0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd C zfh opq : Z)
         (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y23 y24 y26 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 72) [C8 (wz zfh); C8 (wz opq)] -> shz0 psegsAS m pv 112 ->
    0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 < C < 2 ^ 64 ->
    evtF psegsAS RNG Q
      (MS (mkR (wz A_IC_RA_ZF) (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) y9 (wz opq) (wz C) (wz zfh)
               y13 y14 y15 y16 y17 y18 (wz (pv + 72)) (wz 0) (wz (pv + 80)) y22 y23 y24
               (wz (shadow_of (pv + 72))) y26 (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
          F (wz zfh) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) y9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               y18 (wz (pv + 72)) y20 (wz (pv + 80)) y22 y23 y24
               (wz (shadow_of (pv + 72))) y26 (wz (shadow_of (pv + 80))) y28 y29 y30 y31)
          F (wz A_IC_RA_ZW) fc None m (seg_rom psegsAS)).
Definition aicA_zf : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (j0 j56 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y24 y25 y26 y27 y28 y29 y30 y31
          : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pd + 56) [CB 8 j56] -> shz0 psegsAS m pd 112 ->
    aicA_fail_post Q F fc sp lo pd m (-4) x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 (wz SHB) (wz pd) y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_ZF) fc None m (seg_rom psegsAS)).
Definition aicA_zwW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp pv pd W' : Z)
         (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < W' < 2 ^ 64 ->
    evtF psegsAS RNG Q
      (MS (mkR (wz A_IC_RA_M1) (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (wz pd) (wz pv) (wz 112)
               y13 y14 y15 y16 y17 y18 y19 (wz W') y21 y22 (wz pd) (wz pv) y25 y26 y27 y28 y29 y30 y31)
          F (wz A_MEMCPY) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (wz W') y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 (wz pd) (wz pv) y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_ZW) fc None m (seg_rom psegsAS)).
Definition aicA_mc1 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp S C : Z) (Q : machine_state -> Prop) (m : mem)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    evtF psegsAS RNG Q
      (MS (mkR (wz A_IC_RA_M2) (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) (wz S) (wz C) (wz S) (wz 7176)
               y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_MEMCPY) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) (wz S) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_M1) fc None m (seg_rom psegsAS)).
Definition aicA_mc2 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S C W W' whave lc dc nx : Z)
         (Q : machine_state -> Prop) (m : mem) (j0 j00 j88 j160 j56 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd -> aicA_blk RNG lo pv pd S -> aicA_blk RNG lo pv pd C ->
    (S + 7176 <= C \/ C + 7176 <= S) ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (S + 120) [C8 (wz lc); C8 (wz dc)] -> rw_cells psegsAS m (S + 160) [C8 (wz nx)] ->
    shz0 psegsAS m S 7176 ->
    rw_cells psegsAS m C [CB 8 j00] -> rw_cells psegsAS m (C + 88) [CB 8 j88] ->
    rw_cells psegsAS m (C + 120) [C8 (wz lc); C8 (wz dc)] -> rw_cells psegsAS m (C + 160) [CB 8 j160] ->
    shz0 psegsAS m C 7176 ->
    rw_cells psegsAS m (pd + 56) [CB 8 j56] -> shz0 psegsAS m pd 112 ->
    0 <= lc < 2 ^ 64 -> 0 <= dc < 2 ^ 64 -> S + 1384 <= nx <= S + 1384 + 5776 -> 0 <= W' < 2 ^ 64 ->
    (W' <> 0 -> rw_cells psegsAS m (S + 76) [C4 (wz whave)] /\ rw_cells psegsAS m (S + 88) [C8 (wz W)]
                /\ 0 <= whave < 2 ^ 32) ->
    let WR := [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] in
    (W' = 0 ->
     forall (m' : mem),
       munch (WR ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo sp ->
       rw_cells psegsAS m' C [C8 (wz pd)] -> rw_cells psegsAS m' (C + 88) [C8 (wz 0)] ->
       rw_cells psegsAS m' (C + 120) [C8 (wz (rebaseA S C lc)); C8 (wz (rebase_dcA S C lc dc))] ->
       rw_cells psegsAS m' (C + 160) [C8 (wz (C + (nx - S)))] -> rw_cells psegsAS m' (pd + 56) [C8 (wz C)] ->
       aicA_ret Q F fc sp m' 0 x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    (W' <> 0 ->
     forall (m' : mem) (a3 a4 a5 : word),
       munch WR m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp - 112) ->
       aicA_frame sp m' (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' C [C8 (wz pd)] -> rw_cells psegsAS m' (C + 88) [CB 8 j88] ->
       rw_cells psegsAS m' (C + 120) [C8 (wz (rebaseA S C lc)); C8 (wz (rebase_dcA S C lc dc))] ->
       rw_cells psegsAS m' (C + 160) [C8 (wz (C + (nx - S)))] -> rw_cells psegsAS m' (pd + 56) [CB 8 j56] ->
       shz0 psegsAS m' S 7176 -> shz0 psegsAS m' C 7176 -> shz0 psegsAS m' pd 112 ->
       evtF psegsAS RNG Q
         (MS (mkR (wz A_IC_RA_M3) (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) (wz S) (wz W') (wz W) (wz whave)
                  a3 a4 a5 y16 y17 y18 y19 (wz W') y21 (wz SHB) (wz pd) y24 y25
                  (wz (shadow_of (S + 88))) y27 y28 y29 y30 y31)
             F (wz A_MEMCPY) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) (wz S) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz W') y21 (wz SHB) (wz pd) y24 y25
               (wz (shadow_of (S + 88))) y27 y28 y29 y30 y31)
          F (wz A_IC_RA_M2) fc None m (seg_rom psegsAS)).
Definition aicA_mc3 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd C W' : Z) (Q : machine_state -> Prop)
         (m : mem) (j0 j88 j56 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    aicA_geo sp lo pv pd -> aicA_fp RNG sp pv pd -> aicA_blk RNG lo pv pd C ->
    stk psegsAS m lo (sp - 112) -> mem_inv psegsAS m ->
    aicA_frame sp m (CB 8 j0) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (C + 88) [CB 8 j88] -> shz0 psegsAS m C 7176 ->
    rw_cells psegsAS m (pd + 56) [CB 8 j56] -> shz0 psegsAS m pd 112 -> 0 <= W' < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(C + 88, C + 96); (pd + 56, pd + 64)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (C + 88) [C8 (wz W')] -> rw_cells psegsAS m' (pd + 56) [C8 (wz C)] ->
       aicA_ret Q F fc sp m' 0 x1 y3 y4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (wz (sp - 112)) y3 y4 y5 y6 y7 (wz C) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz W') y21 (wz SHB) (wz pd) y24 y25 y26 y27 y28 y29 y30 y31)
          F (wz A_IC_RA_M3) fc None m (seg_rom psegsAS)).
End Stmts.
