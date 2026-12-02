(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require Import A_dcCells.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
#[local] Abbreviation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
#[local] Abbreviation win_shad_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
Definition A_DC : Z := AddrAUS.f_deflateCopy.
Definition A_DC_RA_S : Z := AddrAUS.f_deflateCopy + 0x1ac.
Definition A_DC_RA_W : Z := AddrAUS.f_deflateCopy + 0x210.
Definition A_DC_RA_P : Z := AddrAUS.f_deflateCopy + 0x25c.
Definition A_DC_RA_H : Z := AddrAUS.f_deflateCopy + 0x2b4.
Definition A_DC_RA_B : Z := AddrAUS.f_deflateCopy + 0x320.
Definition A_DC_RA_FB : Z := AddrAUS.f_deflateCopy + 0x6c8.
Definition A_DC_RA_FH : Z := AddrAUS.f_deflateCopy + 0x6fc.
Definition A_DC_RA_FP : Z := AddrAUS.f_deflateCopy + 0x728.
Definition A_DC_RA_FW : Z := AddrAUS.f_deflateCopy + 0x754.
Definition A_DC_RA_FS : Z := AddrAUS.f_deflateCopy + 0x774.
Definition DC_SIZE : Z := 5968.
Definition adc_status_ok (st : Z) : Prop := In st [42; 57; 69; 73; 91; 103; 113; 666].
Definition adcA_frame (sp : Z) (m : mem) (c0 c8 c16 c24 c32 c40 c48 c56 c64 c72 c80 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 192) [c0; c8; c16; c24; c32; c40; c48; c56; c64; c72; c80; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x27; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x26; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x25;
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1].
Definition adcA_geo (sp lo pv pd : Z) : Prop :=
  lo + 192 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 192 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAUS.img_hi <= pv
  /\ 0 < pd /\ pd mod 8 = 0 /\ amem_rng pd 112 /\ (pd + 112 <= lo \/ sp <= pd) /\ AddrAUS.img_hi <= pd
  /\ (pd + 112 <= pv \/ pv + 112 <= pd) /\ AddrAUS.img_hi <= lo.
Definition adcA_sgeo (sp lo pv pd S : Z) : Prop :=
  0 < S /\ S mod 8 = 0 /\ amem_rng S DC_SIZE /\ (S + DC_SIZE <= lo \/ sp <= S) /\ AddrAUS.img_hi <= S
  /\ (pv + 112 <= S \/ S + DC_SIZE <= pv) /\ (pd + 112 <= S \/ S + DC_SIZE <= pd).
Definition adcA_fp (RNG : footprint) (sp pv pd : Z) : Prop :=
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (sp - 192 - AM_STK) (192 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG pd 112 /\ rng RNG (shadow_of pd) 14
  /\ win_shad_rng RNG pv 112 /\ win_shad_rng RNG pd 112.
Definition adcA_sfp (RNG : footprint) (S NS : Z) : Prop :=
  rng RNG S DC_SIZE /\ rng RNG (shadow_of S) 746 /\ rng RNG NS DC_SIZE /\ rng RNG (shadow_of NS) 746
  /\ win_shad_rng RNG S DC_SIZE /\ win_shad_rng RNG NS DC_SIZE.
Definition adc_pn (c : dcs) : Z :=
  if (c_sld c mod 2^32 =? 0) && (0 <=? c_ss c - c_ins c) && (c_ss c - c_ins c <=? c_ws c) then c_ss c - c_ins c else c_ws c.
Definition adc_ap (a n b k : Z) : Prop := a + n <= b \/ b + k <= a.
Definition adc_off (sp lo X n : Z) : Prop := X + n <= lo \/ sp <= X.
Definition adcA_buf (sp lo X n : Z) : Prop := 0 < X /\ amem_rng X n /\ adc_off sp lo X n /\ AddrAUS.img_hi <= X.
Definition adcA_run (RNG : footprint) (sp lo src dst n : Z) : Prop :=
  0 < src /\ amem_rng src n /\ adc_off sp lo src n /\ rng RNG src n /\ rng RNG dst n
  /\ (0 < n -> win_shad_rng RNG src n /\ win_shad_rng RNG dst n).
Definition adcA_runM (m : mem) (src dst n : Z) : Prop :=
  0 < n -> shz0 psegsAUS m src n /\ shz0 psegsAUS m dst n /\ asan_win m src n /\ asan_win m dst n.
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
Definition adcA_okS (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (sp lo pv pd S NS W P HH B : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs) : Prop :=
  adcA_geo sp lo pv pd /\ adcA_sgeo sp lo pv pd S /\ adcA_sgeo sp lo pv pd NS
  /\ (NS + DC_SIZE <= S \/ S + DC_SIZE <= NS) /\ adcA_fp RNG sp pv pd /\ adcA_sfp RNG S NS
  /\ (0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c < 2^30 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c < 2^30 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c < 2^29 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ss c < 2^31 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ins c < 2^31
      /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sn c < 2^32 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hw c <= 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pn c
      /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pb c <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_po c /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_po c - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pb c + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pn c <= 4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sn c <= 4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c)
  /\ adcA_buf sp lo W (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c) /\ adcA_buf sp lo P (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c) /\ adcA_buf sp lo HH (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c) /\ adcA_buf sp lo B (4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c) (W) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hw c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c) (P) (2 * adc_pn c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c) (HH) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_po c) (B + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_po c - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pb c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pn c)
  /\ adcA_run RNG sp lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sb c) (B + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sn c)
  /\ adcA_bufap pd S NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hw c) pd NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c) (2 * adc_pn c) pd NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c) pd NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_po c) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pn c) pd NS W P HH B c
  /\ adcA_far (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sb c) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sn c) pd NS W P HH B c
  /\ P mod 2 = 0 /\ HH mod 2 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c mod 2 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c mod 2 = 0.
Definition adcA_ok0 (m0 : mem) (sp lo pv pd S NS W P HH B za zf opq : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs)
    (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 lo (sp - 192) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m0
  /\ adcA_frame sp m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 120))))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
       x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.zs_cellsA z0 S za zf opq z1) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 pv 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m0 pv 112
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 pd 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m0 pd 112
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 S DC_SIZE /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 NS DC_SIZE
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hw c)) wsrc]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (2 * adc_pn c)) psrc]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c)) hsrc]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_po c) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pn c)) bsrc]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sb c) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sn c)) ysrc]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 W [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c)) jw]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 P [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c)) jp]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 HH [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c)) jh]
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m0 B [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c)) jb]
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c) (W) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hw c)
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c) (P) (2 * adc_pn c)
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c) (HH) (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c)
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_po c) (B + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_po c - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pb c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pn c)
  /\ adcA_runM m0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sb c) (B + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_sn c).
Section Stmts.
Context {rc : runConstT}.
Definition adcA_enter : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq : Z) (z0 z1 : list byte) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
            : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd S -> adcA_fp RNG sp pv pd -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 16 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of S) 2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.zs_cellsA z0 S za zf opq z1) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_strm c = pv -> adc_status_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_st c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S 16 ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 < zf < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    (forall (m' : mem) (j0 j8 j16 j24 j32 j40 j56 j64 j72 : list byte) (a4 a5 a6 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 192, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j72) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_S) (Z_to_bv 64 (sp - 192)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 DC_SIZE) (Z_to_bv 64 za) a4 a5 a6 x17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 S)
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64))) x22 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80))) (Z_to_bv 64 (pv + 64))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pd) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DC) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_s0 : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (dst0 : Z) (j0 j8 j16 j24 j32 j40 j56 j64 j72 : list byte) (v48 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    adcA_geo sp lo pv pd -> adcA_fp RNG sp pv pd ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j72) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pd + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 dst0)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pd 112 ->
    (forall (m' : mem) (a1 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(pd + 56, pd + 64)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (pd + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0)] ->
       Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_S) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_sS : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq : Z) (body j0 j8 j16 j24 j32 j40 j56 j64 j72 : list byte) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y22 y26 y27 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd S -> adcA_sgeo sp lo pv pd NS -> (NS + DC_SIZE <= S \/ S + DC_SIZE <= NS) ->
    adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 192) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j72) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 64) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 za)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S DC_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m S DC_SIZE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat DC_SIZE) body] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS DC_SIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c < 2^31 ->
    (forall (m' : mem) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 192 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, sp); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (sp - 192 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (sp - 192)); (NS, NS + DC_SIZE)] m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 192) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (sp - 192) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_W) (Z_to_bv 64 (sp - 192)) y3 y4 t0 t1 t2 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za) a4 a5 a6 a7
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 S)
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) y26 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))
                  t3 t4 t5 t6)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 NS) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 S)
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64))) y22 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80))) (Z_to_bv 64 (pv + 64))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_S) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_w : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq W : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs) (j0 j8 j16 j24 j32 j40 j56 j64 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y26 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j24) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 64) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 za)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c < 2^31 -> 0 <= W < 2 ^ 64 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 192, sp); (NS + 96, NS + 104)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j32)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_win c W)) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_P) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c)) (Z_to_bv 64 2) (Z_to_bv 64 za) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80))) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 W)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) y20
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) y26
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_W) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_p : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq P : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs) (j0 j8 j16 j32 j56 j64 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y27 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j32)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 64) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 za)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c < 2^31 -> 0 <= P < 2 ^ 64 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 192, sp); (NS + 112, NS + 120)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 132))))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 132))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 80)))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_prv c P)) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_H) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c)) (Z_to_bv 64 2) (Z_to_bv 64 za) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 P)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64))) y22 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_P) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_h : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za opq H : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs) (j0 j8 j56 j64 : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 132))))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 132))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 80)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 j64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 64) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 za)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS DC_SIZE ->
    0 < za < 2 ^ 64 -> za mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> -2^31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c < 2^31 -> 0 <= H < 2 ^ 64 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 192, sp); (NS + 120, NS + 128)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 120))))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_hd c H)) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_B) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c)) (Z_to_bv 64 4) (Z_to_bv 64 za) (Z_to_bv 64 (NS + 5896)) y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 za) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 H)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 64))) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_H) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_fail : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq B : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 120))))
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 72) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= B < 2 ^ 64 ->
    0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c < 2 ^ 64 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c = 0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c = 0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c = 0 \/ B = 0) ->
    (B <> 0 -> forall (m' : mem),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(NS + 16, NS + 24)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 120))))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_pbuf c B)) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FB) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 B) (Z_to_bv 64 zf) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 16))) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    (B = 0 -> forall (m' : mem) (a2 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(NS + 16, NS + 24)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 192) ->
       adcA_frame sp m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 5896)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 5896)))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 132)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 80)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 132)))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 80))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 120))))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
         x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_pbuf c B)) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 pd) (Z_to_bv 64 0) a2 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 16))) y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FB) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 B)
               y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_B) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_fH : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v72 v80 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v48)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 120)))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (NS + 120))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v80)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 72) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c < 2 ^ 64 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c <> 0 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FH) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hd c = 0 -> forall a0 : word,
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FH) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FB) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_fP : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v80)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 72) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c < 2 ^ 64 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c <> 0 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FP) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_prv c = 0 -> forall a0 : word,
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FP) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FH) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_fW : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v80)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 72) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS DC_SIZE ->
    0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c < 2 ^ 64 ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c <> 0 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FW) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c)) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 zf) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_win c = 0 -> forall a0 : word,
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
                  a0 (Z_to_bv 64 0) y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
                  (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
                  (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
             F (Z_to_bv 64 A_DC_RA_FW) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FP) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_fS : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (zf opq : Z)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_geo sp lo pv pd -> adcA_sgeo sp lo pv pd NS -> adcA_fp RNG sp pv pd -> adcA_sfp RNG S NS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 72) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pv + 80) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pv 112 -> 0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 A_DC_RA_FS) (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
               (Z_to_bv 64 opq) (Z_to_bv 64 NS) (Z_to_bv 64 zf) y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 zf) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (NS + 16)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FW) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_fret : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd : Z) (Q : machine_state -> Prop) (m : mem)
         (dst0 : Z) (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 : word)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
            : word),
    adcA_geo sp lo pv pd -> adcA_fp RNG sp pv pd ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo (sp - 192) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    adcA_frame sp m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v48) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v56) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v64) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 v72)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pd))
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (pd + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 dst0)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pd 112 ->
    (forall (m' : mem) (a1 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(pd + 56, pd + 64)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (pd + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0)] ->
       Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_FS) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Definition adcA_ok : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd S NS : Z) (Q : machine_state -> Prop) (m : mem)
         (za zf opq W P HH B : Z) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dcs) (z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 pdj : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    adcA_okS RNG sp lo pv pd S NS W P HH B c ->
    adcA_ok0 m sp lo pv pd S NS W P HH B za zf opq c z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb j0 x1 x8 x9 x18 x19
               x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (sp - 192) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_hd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_prv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_win c W) P) HH)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m pd [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 112 pdj] ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 192 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, sp - 192); (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (sp - 192 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (sp - 192 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) + 512);
             (NS, NS + DC_SIZE); (pd, pd + 112); (W, W + 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c); (P, P + 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c); (HH, HH + 2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c); (B,
             B + 4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c)] m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo sp ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (sp - 192) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' NS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_cells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.dc_copy c pd NS W P HH B)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' pd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.zs_cellsA z0 NS za zf opq z1) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' W [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.bblit jw 0 wsrc)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' P [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_ws c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.bblit jp 0 psrc)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' HH [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (2 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_hs c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.bblit jh 0 hsrc)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' B [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat (4 * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.bblit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.bblit jb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_po c - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_pb c) bsrc) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd.A_dcCells.c_lb c) ysrc)] ->
       Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 192)) y3 y4 y5 y6 y7 (Z_to_bv 64 NS) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 B) y11 y12 y13
               y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 96)))
               (Z_to_bv 64 (NS + 5888)) (Z_to_bv 64 (NS + 112)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 80)))
               (Z_to_bv 64 (pv + 64)) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (NS + 96))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
          F (Z_to_bv 64 A_DC_RA_B) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
End Stmts.
