(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require Import A_dcCells.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK.
#[local] Abbreviation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win.
#[local] Abbreviation win_shad_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng.

Definition A_DC : Z := AddrAS.f_deflateCopy.

Definition A_DC_RA_S : Z := AddrAS.f_deflateCopy + 0x198.
Definition A_DC_RA_W : Z := AddrAS.f_deflateCopy + 0x1e8.
Definition A_DC_RA_P : Z := AddrAS.f_deflateCopy + 0x238.
Definition A_DC_RA_H : Z := AddrAS.f_deflateCopy + 0x290.
Definition A_DC_RA_B : Z := AddrAS.f_deflateCopy + 0x2fc.

Definition A_DC_RA_FB : Z := AddrAS.f_deflateCopy + 0x634.
Definition A_DC_RA_FH : Z := AddrAS.f_deflateCopy + 0x664.
Definition A_DC_RA_FP : Z := AddrAS.f_deflateCopy + 0x690.
Definition A_DC_RA_FW : Z := AddrAS.f_deflateCopy + 0x6c0.
Definition A_DC_RA_FS : Z := AddrAS.f_deflateCopy + 0x6e0.

Definition DC_SIZE : Z := 5968.

Definition adc_status_ok (st : Z) : Prop := In st [42; 57; 69; 73; 91; 103; 113; 666].

Definition adcA_frame (sp : Z) (m : mem) (c0 c8 c16 c24 c32 c40 c48 c56 c64 c72 c80 c88 c96 : cell)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegsAS m (sp - 208) [c0; c8; c16; c24; c32; c40; c48; c56; c64; c72; c80; c88; c96; C8 x27; C8 x26; C8 x25;
                               C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Definition adcA_geo (sp lo pv pd : Z) : Prop :=
  lo + 208 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 208 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAS.img_hi <= pv
  /\ 0 < pd /\ pd mod 8 = 0 /\ amem_rng pd 112 /\ (pd + 112 <= lo \/ sp <= pd) /\ AddrAS.img_hi <= pd
  /\ (pd + 112 <= pv \/ pv + 112 <= pd) /\ AddrAS.img_hi <= lo.

Definition adcA_sgeo (sp lo pv pd S : Z) : Prop :=
  0 < S /\ S mod 8 = 0 /\ amem_rng S DC_SIZE /\ (S + DC_SIZE <= lo \/ sp <= S) /\ AddrAS.img_hi <= S
  /\ (pv + 112 <= S \/ S + DC_SIZE <= pv) /\ (pd + 112 <= S \/ S + DC_SIZE <= pd).

Definition adcA_fp (RNG : footprint) (sp pv pd : Z) : Prop :=
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - 208 - AM_STK) (208 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG pd 112 /\ rng RNG (shadow_of pd) 14
  /\ win_shad_rng RNG pv 112 /\ win_shad_rng RNG pd 112.

Definition adcA_sfp (RNG : footprint) (S NS : Z) : Prop :=
  rng RNG S DC_SIZE /\ rng RNG (shadow_of S) 746 /\ rng RNG NS DC_SIZE /\ rng RNG (shadow_of NS) 746
  /\ win_shad_rng RNG S DC_SIZE /\ win_shad_rng RNG NS DC_SIZE.

Definition adc_pn (c : dcs) : Z :=
  if (c_sld c mod 2^32 =? 0) && (0 <=? c_ss c - c_ins c) && (c_ss c - c_ins c <=? c_ws c) then c_ss c - c_ins c else c_ws c.

Definition adc_ap (a n b k : Z) : Prop := a + n <= b \/ b + k <= a.
Definition adc_off (sp lo X n : Z) : Prop := X + n <= lo \/ sp <= X.

Definition adcA_buf (sp lo X n : Z) : Prop := 0 < X /\ amem_rng X n /\ adc_off sp lo X n /\ AddrAS.img_hi <= X.

Definition adcA_run (RNG : footprint) (sp lo src dst n : Z) : Prop :=
  0 < src /\ amem_rng src n /\ adc_off sp lo src n /\ rng RNG src n /\ rng RNG dst n
  /\ (0 < n -> win_shad_rng RNG src n /\ win_shad_rng RNG dst n).

Definition adcA_runM (m : mem) (src dst n : Z) : Prop :=
  0 < n -> shz0 psegsAS m src n /\ shz0 psegsAS m dst n /\ asan_win m src n /\ asan_win m dst n.

Definition adcA_bufap (pd S NS W P HH B : Z) (c : dcs) : Prop :=
  adc_ap W (2 * c_ws c) NS DC_SIZE
  /\ adc_ap W (2 * c_ws c) pd 112
  /\ adc_ap W (2 * c_ws c) S DC_SIZE
  /\ adc_ap P (2 * c_ws c) NS DC_SIZE
  /\ adc_ap P (2 * c_ws c) pd 112
  /\ adc_ap P (2 * c_ws c) S DC_SIZE
  /\ adc_ap HH (2 * c_hs c) NS DC_SIZE
  /\ adc_ap HH (2 * c_hs c) pd 112
  /\ adc_ap HH (2 * c_hs c) S DC_SIZE
  /\ adc_ap B (4 * c_lb c) NS DC_SIZE
  /\ adc_ap B (4 * c_lb c) pd 112
  /\ adc_ap B (4 * c_lb c) S DC_SIZE
  /\ adc_ap W (2 * c_ws c) P (2 * c_ws c)
  /\ adc_ap W (2 * c_ws c) HH (2 * c_hs c)
  /\ adc_ap W (2 * c_ws c) B (4 * c_lb c)
  /\ adc_ap P (2 * c_ws c) HH (2 * c_hs c)
  /\ adc_ap P (2 * c_ws c) B (4 * c_lb c)
  /\ adc_ap HH (2 * c_hs c) B (4 * c_lb c).

Definition adcA_far (a n pd NS W P HH B : Z) (c : dcs) : Prop :=
  adc_ap a n NS DC_SIZE /\ adc_ap a n pd 112 /\ adc_ap a n W (2 * c_ws c) /\ adc_ap a n P (2 * c_ws c)
  /\ adc_ap a n HH (2 * c_hs c) /\ adc_ap a n B (4 * c_lb c).

Definition adcA_okS (RNG : footprint) (sp lo pv pd S NS W P HH B : Z) (c : dcs) : Prop :=
  adcA_geo sp lo pv pd /\ adcA_sgeo sp lo pv pd S /\ adcA_sgeo sp lo pv pd NS
  /\ (NS + DC_SIZE <= S \/ S + DC_SIZE <= NS) /\ adcA_fp RNG sp pv pd /\ adcA_sfp RNG S NS
  /\ (0 <= c_ws c < 2^30 /\ 0 <= c_hs c < 2^30 /\ 0 <= c_lb c < 2^29 /\ 0 <= c_ss c < 2^31 /\ 0 <= c_ins c < 2^31
      /\ 0 <= c_sn c < 2^32 /\ 0 <= c_hw c <= 2 * c_ws c /\ 0 <= c_pn c
      /\ 0 <= c_pb c <= c_po c /\ c_po c - c_pb c + c_pn c <= 4 * c_lb c /\ c_lb c + c_sn c <= 4 * c_lb c)
  /\ adcA_buf sp lo W (2 * c_ws c) /\ adcA_buf sp lo P (2 * c_ws c) /\ adcA_buf sp lo HH (2 * c_hs c) /\ adcA_buf sp lo B (4 * c_lb c)
  /\ adcA_run RNG sp lo (c_win c) (W) (c_hw c)
  /\ adcA_run RNG sp lo (c_prv c) (P) (2 * adc_pn c)
  /\ adcA_run RNG sp lo (c_hd c) (HH) (2 * c_hs c)
  /\ adcA_run RNG sp lo (c_po c) (B + (c_po c - c_pb c)) (c_pn c)
  /\ adcA_run RNG sp lo (c_sb c) (B + c_lb c) (c_sn c)
  /\ adcA_bufap pd S NS W P HH B c
  /\ adcA_far (c_win c) (c_hw c) pd NS W P HH B c
  /\ adcA_far (c_prv c) (2 * adc_pn c) pd NS W P HH B c
  /\ adcA_far (c_hd c) (2 * c_hs c) pd NS W P HH B c
  /\ adcA_far (c_po c) (c_pn c) pd NS W P HH B c
  /\ adcA_far (c_sb c) (c_sn c) pd NS W P HH B c.

Definition adcA_ok0 (m0 : mem) (sp lo pv pd S NS W P HH B za zf opq : Z) (c : dcs)
    (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  stk psegsAS m0 lo (sp - 208) /\ rt_cellsA m0
  /\ adcA_frame sp m0 (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132))))
       (C8 (Z_to_bv 64 (shadow_of (NS + 5896)))) (C8 (Z_to_bv 64 (NS + 5888))) (C8 (Z_to_bv 64 (shadow_of (NS + 80))))
       (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
       (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96))))
       (C8 (Z_to_bv 64 pd)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
  /\ rw_cells psegsAS m0 pv (zs_cellsA z0 S za zf opq z1) /\ shz0 psegsAS m0 pv 112 /\ asan_win m0 pv 112
  /\ shz0 psegsAS m0 pd 112 /\ asan_win m0 pd 112
  /\ rw_cells psegsAS m0 S (dc_cells c) /\ shz0 psegsAS m0 S DC_SIZE /\ shz0 psegsAS m0 NS DC_SIZE
  /\ rw_cells psegsAS m0 (c_win c) [CB (Z.to_nat (c_hw c)) wsrc]
  /\ rw_cells psegsAS m0 (c_prv c) [CB (Z.to_nat (2 * adc_pn c)) psrc]
  /\ rw_cells psegsAS m0 (c_hd c) [CB (Z.to_nat (2 * c_hs c)) hsrc]
  /\ rw_cells psegsAS m0 (c_po c) [CB (Z.to_nat (c_pn c)) bsrc]
  /\ rw_cells psegsAS m0 (c_sb c) [CB (Z.to_nat (c_sn c)) ysrc]
  /\ rw_cells psegsAS m0 W [CB (Z.to_nat (2 * c_ws c)) jw]
  /\ rw_cells psegsAS m0 P [CB (Z.to_nat (2 * c_ws c)) jp]
  /\ rw_cells psegsAS m0 HH [CB (Z.to_nat (2 * c_hs c)) jh]
  /\ rw_cells psegsAS m0 B [CB (Z.to_nat (4 * c_lb c)) jb]
  /\ adcA_runM m0 (c_win c) (W) (c_hw c)
  /\ adcA_runM m0 (c_prv c) (P) (2 * adc_pn c)
  /\ adcA_runM m0 (c_hd c) (HH) (2 * c_hs c)
  /\ adcA_runM m0 (c_po c) (B + (c_po c - c_pb c)) (c_pn c)
  /\ adcA_runM m0 (c_sb c) (B + c_lb c) (c_sn c).

Section Stmts.
Context {rc : runConstT}.

Definition adcA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq : Z) (z0 z1 : list byte) (c : dcs)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd S -> adcA_fp RNG sp pv pd -> rng RNG S 16 -> rng RNG (shadow_of S) 2 ->
    stk psegsAS m lo sp -> mem_inv psegsAS m -> rt_cellsA m ->
    rw_cells psegsAS m pv (zs_cellsA z0 S za zf opq z1) -> shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m S (dc_cells c) -> c_strm c = pv -> adc_status_ok (c_st c) -> shz0 psegsAS m S 16 ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 < zf < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    (forall (m' : mem) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 : list byte) (a4 a5 a6 : word),
       munch [(sp - 208, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
       stk psegsAS m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56)
         (CB 8 j64) (CB 8 j72) (C8 (Z_to_bv 64 pv)) (CB 8 j88) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_S) (Z_to_bv 64 (sp - 208)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 DC_SIZE) (Z_to_bv 64 za) a4 a5 a6 x17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80)))
                  (Z_to_bv 64 DC_SIZE) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 S) x24
                  (Z_to_bv 64 (shadow_of (pv + 64))) x26 (Z_to_bv 64 (pv + 64)) x28 x29 x30 x31)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pd) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DC) fc None m (seg_rom psegsAS)).

Definition adcA_s0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (dst0 : Z) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 : list byte) (v80 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    adcA_geo sp lo pv pd -> adcA_fp RNG sp pv pd ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64)
      (CB 8 j72) (C8 v80) (CB 8 j88) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pd + 56) [C8 (Z_to_bv 64 dst0)] -> shz0 psegsAS m pd 112 ->
    (forall (m' : mem) (a1 : word),
       munch [(pd + 56, pd + 64)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (pd + 56) [C8 (Z_to_bv 64 0)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 SHB) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_S) fc None m (seg_rom psegsAS)).

Definition adcA_sS : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq : Z) (body j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j88 : list byte) (c : dcs)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y24 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd S -> adcA_sgeo sp lo pv pd NS -> (NS + DC_SIZE <= S \/ S + DC_SIZE <= NS) ->
    adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m -> rt_cellsA m -> stk_shz0 psegsAS m (sp - 208) AM_STK ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64)
      (CB 8 j72) (C8 (Z_to_bv 64 pv)) (CB 8 j88) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 64) [C8 (Z_to_bv 64 za)] -> rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m S (dc_cells c) -> shz0 psegsAS m S DC_SIZE -> asan_win m S DC_SIZE ->
    rw_cells psegsAS m NS [CB (Z.to_nat DC_SIZE) body] -> shz0 psegsAS m NS DC_SIZE -> asan_win m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= c_ws c < 2^31 ->
    (forall (m' : mem) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 208 - AM_STK, sp); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208)); (NS, NS + DC_SIZE)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo (sp - 208) ->
       stk_shz0 psegsAS m' (sp - 208) AM_STK ->
       adcA_frame sp m' (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (C8 (Z_to_bv 64 S)) (CB 8 j56)
         (CB 8 j64) (CB 8 j72) (C8 (Z_to_bv 64 pv)) (CB 8 j88) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' NS (dc_cells c) ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_W) (Z_to_bv 64 (sp - 208)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za) a4 a5 a6 a7
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 80)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 80))) y24
                  (Z_to_bv 64 (shadow_of (pv + 64))) y26 (Z_to_bv 64 (pv + 64)) t3 t4 t5 t6)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 SHB) (Z_to_bv 64 NS) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 DC_SIZE)
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 S) y24 (Z_to_bv 64 (shadow_of (pv + 64))) y26
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_S) fc None m (seg_rom psegsAS)).

Definition adcA_w : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq W : Z) (c : dcs) (j0 j8 j16 j24 j32 j40 j56 j64 j72 j88 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y24 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32)
      (CB 8 j40) (C8 (Z_to_bv 64 S)) (CB 8 j56) (CB 8 j64)
      (CB 8 j72) (C8 (Z_to_bv 64 pv)) (CB 8 j88) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 64) [C8 (Z_to_bv 64 za)] -> rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m NS (dc_cells c) -> shz0 psegsAS m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= c_ws c < 2^31 -> 0 <= W < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(sp - 208, sp); (NS + 96, NS + 104)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
       stk psegsAS m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32)
         (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (CB 8 j64)
         (CB 8 j72) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' NS (dc_cells (dc_win c W)) ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_P) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 80))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 80))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) y26
                  (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 W)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 80))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 80))) y24 (Z_to_bv 64 (shadow_of (pv + 64))) y26
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_W) fc None m (seg_rom psegsAS)).

Definition adcA_p : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq P : Z) (c : dcs) (j0 j8 j16 j24 j32 j64 j72 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32)
      (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (CB 8 j64)
      (CB 8 j72) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 64) [C8 (Z_to_bv 64 za)] -> rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m NS (dc_cells c) -> shz0 psegsAS m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= c_hs c < 2^31 -> 0 <= P < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(sp - 208, sp); (NS + 112, NS + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
       stk psegsAS m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (CB 8 j8) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (CB 8 j24) (CB 8 j32)
         (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
         (CB 8 j72) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' NS (dc_cells (dc_prv c P)) ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_H) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_hs c)) (Z_to_bv 64 2) (Z_to_bv 64 za) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) y26
                  (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 P)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 80))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 80))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) y26
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_P) fc None m (seg_rom psegsAS)).

Definition adcA_h : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq H : Z) (c : dcs) (j0 j8 j24 j32 j72 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (CB 8 j8) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (CB 8 j24) (CB 8 j32)
      (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
      (CB 8 j72) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 64) [C8 (Z_to_bv 64 za)] -> rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m NS (dc_cells c) -> shz0 psegsAS m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= c_lb c < 2^31 -> 0 <= H < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(sp - 208, sp); (NS + 120, NS + 128)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
       stk psegsAS m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (C8 (Z_to_bv 64 (shadow_of (NS + 5896)))) (C8 (Z_to_bv 64 (NS + 5888)))
         (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
         (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' NS (dc_cells (dc_hd c H)) ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_B) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_lb c)) (Z_to_bv 64 4) (Z_to_bv 64 za) (Z_to_bv 64 (NS + 5896)) y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 H)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) y26
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_H) fc None m (seg_rom psegsAS)).

Definition adcA_fail : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq B : Z) (c : dcs) (j0 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (C8 (Z_to_bv 64 (shadow_of (NS + 5896))))
      (C8 (Z_to_bv 64 (NS + 5888))) (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
      (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m NS (dc_cells c) -> shz0 psegsAS m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= B < 2 ^ 64 ->
    0 <= c_win c < 2 ^ 64 -> 0 <= c_prv c < 2 ^ 64 -> 0 <= c_hd c < 2 ^ 64 ->
    (c_win c = 0 \/ c_prv c = 0 \/ c_hd c = 0 \/ B = 0) ->
    (B <> 0 -> forall (m' : mem),
       munch [(NS + 16, NS + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
       stk psegsAS m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (C8 (Z_to_bv 64 (shadow_of (NS + 5896))))
         (C8 (Z_to_bv 64 (NS + 5888))) (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
         (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' NS (dc_cells (dc_pbuf c B)) ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_FB) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 B) (Z_to_bv 64 B) (Z_to_bv 64 zf) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m' (seg_rom psegsAS))) ->
    (B = 0 -> forall (m' : mem) (a0 : word),
       munch [(NS + 16, NS + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' ->
       stk psegsAS m' lo (sp - 208) ->
       adcA_frame sp m' (CB 8 j0) (C8 (Z_to_bv 64 (NS + 5896))) (C8 (Z_to_bv 64 (shadow_of (NS + 132)))) (C8 (Z_to_bv 64 (shadow_of (NS + 5896))))
         (C8 (Z_to_bv 64 (NS + 5888))) (C8 (Z_to_bv 64 (shadow_of (NS + 80)))) (C8 (Z_to_bv 64 S)) (C8 (Z_to_bv 64 (NS + 80))) (C8 (Z_to_bv 64 (NS + 132)))
         (C8 (Z_to_bv 64 (shadow_of (NS + 120)))) (C8 (Z_to_bv 64 pv)) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegsAS m' NS (dc_cells (dc_pbuf c B)) ->
       evtF psegsAS RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  a0 (Z_to_bv 64 pv) (Z_to_bv 64 0) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FB) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 B)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_B) fc None m (seg_rom psegsAS)).

Definition adcA_fH : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : dcs) (j0 : list byte) (v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m ->
    adcA_frame sp m (CB 8 j0) (C8 v8) (C8 v16) (C8 v24) (C8 v32) (C8 v40) (C8 v48) (C8 v56) (C8 v64) (C8 (Z_to_bv 64 (shadow_of (NS + 120))))
      (C8 v80) (C8 v88) (C8 v96)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m NS (dc_cells c) -> shz0 psegsAS m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= c_hd c < 2 ^ 64 ->
    (c_hd c <> 0 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_FH) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_hd c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (seg_rom psegsAS))) ->
    (c_hd c = 0 -> forall a0 : word,
       evtF psegsAS RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FH) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FB) fc None m (seg_rom psegsAS)).

Definition adcA_fP : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : dcs) (j0 : list byte) (v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m ->
    adcA_frame sp m (CB 8 j0) (C8 v8) (C8 v16) (C8 v24) (C8 v32) (C8 v40) (C8 v48) (C8 v56) (C8 v64) (C8 v72)
      (C8 v80) (C8 v88) (C8 v96)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m NS (dc_cells c) -> shz0 psegsAS m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= c_prv c < 2 ^ 64 ->
    (c_prv c <> 0 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_FP) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_prv c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (seg_rom psegsAS))) ->
    (c_prv c = 0 -> forall a0 : word,
       evtF psegsAS RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FP) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FH) fc None m (seg_rom psegsAS)).

Definition adcA_fW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : dcs) (j0 : list byte) (v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m ->
    adcA_frame sp m (CB 8 j0) (C8 v8) (C8 v16) (C8 v24) (C8 v32) (C8 v40) (C8 v48) (C8 v56) (C8 v64) (C8 v72)
      (C8 v80) (C8 (Z_to_bv 64 (shadow_of (NS + 96)))) (C8 v96)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAS m pv 112 ->
    rw_cells psegsAS m NS (dc_cells c) -> shz0 psegsAS m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= c_win c < 2 ^ 64 ->
    (c_win c <> 0 ->
       evtF psegsAS RNG Q
         (MS (mkR (Z_to_bv 64 A_DC_RA_FW) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (c_win c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (seg_rom psegsAS))) ->
    (c_win c = 0 -> forall a0 : word,
       evtF psegsAS RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
                  (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FW) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FP) fc None m (seg_rom psegsAS)).

Definition adcA_fS : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegsAS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    shz0 psegsAS m pv 112 -> 0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    evtF psegsAS RNG Q
      (MS (mkR (Z_to_bv 64 A_DC_RA_FS) (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               (Z_to_bv 64 opq) (Z_to_bv 64 NS) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 zf) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv 64 (NS + 112))
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS + 96)) (Z_to_bv 64 (shadow_of (NS + 16))) (Z_to_bv 64 (NS + 120))
               (Z_to_bv 64 (NS + 16)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FW) fc None m (seg_rom psegsAS)).

Definition adcA_fret : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (dst0 : Z) (j0 : list byte) (v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    adcA_geo sp lo pv pd -> adcA_fp RNG sp pv pd ->
    stk psegsAS m lo (sp - 208) -> mem_inv psegsAS m -> rt_cellsA m ->
    adcA_frame sp m (CB 8 j0) (C8 v8) (C8 v16) (C8 v24) (C8 v32) (C8 v40) (C8 v48) (C8 v56) (C8 v64) (C8 v72) (C8 v80)
      (C8 v88) (C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegsAS m (pd + 56) [C8 (Z_to_bv 64 dst0)] -> shz0 psegsAS m pd 112 ->
    (forall (m' : mem) (a1 : word),
       munch [(pd + 56, pd + 64)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       rw_cells psegsAS m' (pd + 56) [C8 (Z_to_bv 64 0)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 SHB) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FS) fc None m (seg_rom psegsAS)).

Definition adcA_ok : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq W P HH B : Z) (c : dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 pdj : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
               x20 x21 x22 x23 x24 x25 x26 x27 ->
    mem_inv psegsAS m -> stk_shz0 psegsAS m (sp - 208) AM_STK ->
    rw_cells psegsAS m NS (dc_cells (dc_hd (dc_prv (dc_win c W) P) HH)) -> rw_cells psegsAS m pd [CB 112 pdj] ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 208 - AM_STK, sp - 208); (shadow_of (sp - 208 - AM_STK), shadow_of (sp - 208 - AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * c_ws c); (P, P + 2 * c_ws c); (HH, HH + 2 * c_hs c); (B,
             B + 4 * c_lb c)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> rt_cellsA m' -> stk psegsAS m' lo sp ->
       stk_shz0 psegsAS m' (sp - 208) AM_STK ->
       rw_cells psegsAS m' NS (dc_cells (dc_copy c pd NS W P HH B)) -> rw_cells psegsAS m' pd (zs_cellsA z0 NS za zf opq z1) ->
       rw_cells psegsAS m' W [CB (Z.to_nat (2 * c_ws c)) (bblit jw 0 wsrc)] ->
       rw_cells psegsAS m' P [CB (Z.to_nat (2 * c_ws c)) (bblit jp 0 psrc)] ->
       rw_cells psegsAS m' HH [CB (Z.to_nat (2 * c_hs c)) (bblit jh 0 hsrc)] ->
       rw_cells psegsAS m' B [CB (Z.to_nat (4 * c_lb c)) (bblit (bblit jb (c_po c - c_pb c) bsrc) (c_lb c) ysrc)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 208)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 SHB) (Z_to_bv 64 B) y11 y12 y13
           y14 y15 y16 y17 (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (shadow_of (pv + 80))) (Z_to_bv
           64 (NS + 112)) (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (NS + 112))) (Z_to_bv 64 (NS +
           96)) (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 (NS + 120)) (Z_to_bv 64 (pv + 64)) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_B) fc None m (seg_rom psegsAS)).

End Stmts.
