(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Zp_tr_cb3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel FlushBlockModel RefFlushBlk13.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_env ZAp_trkit ZA_trrod ZAp_tremit Zp_bkit Zp_bkit2 Zp_trcbA1 Zp_trcbA4 Zp_trcbA5 Zp_trinitA Zp_trees_iface Zp_trbtA_iface Zp_trfbA1.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Local Ltac shpc := lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac pc | |- _ => idtac "no-evt" end.
Local Ltac shregs := lazymatch goal with |- evt _ _ (MS ?R _ ?pc _ _ _ _) => idtac pc R | |- _ => idtac "no-evt" end.

Definition TFB_D2 : Z := 0x97be8.
Definition TFB_D3 : Z := 0x97db4.
Definition TFB_D4 : Z := 0x97f44.
Definition TFB_BLO : Z := 0x980c4.

Section SITES.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, dl_lb L * 4) (rt_live RT Σ).

Definition tfb_d1A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x21 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x14 x17 x20 x28 x30 x31 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
                  (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D2) fc None m' (seg_rom bsegs)
    /\ munch (Wem L) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d1A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x5 x6 x11 x12 x13 x14 x17 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  0 <= last <= 1 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= dl_lb L * 4) ->
  evt bsegs (tfb_d1A_post s last mb (sbF_PB PB PD BB BV (last + 4) 3) (sbF_PD PD BV 3) (sbF_BB BB BV (last + 4) 3) (sbF_BV BV 3)
                x1 sp gp tp x21 x24 x25 x26 x27 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 (wz BV) (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) x11 x12 x13 x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
               (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_DYN) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HBB MI MU WM AM Rl RBV RPD ROOM. unfold TFB_DYN.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  assert (EV : Z.land (last + 4) 65535 = last + 4) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).

  zstep. zs2. zstep. zstep. try reg_as (dl_As L + 5912 + 24) (dl_As L + 5936). zstep. zstep. zstep. zstep.
  zstep. br_cases K.
  -
    ustep TFB_TRAP. zstep. gF.
    ck3. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d1A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    ustep TFB_TRAP. zstep. gF.
    zstep. rewrite EV. zstep. zstep. shl_g0. gF.
    ck3. sl.
    zs. zs. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. sl.
    ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (last + 4)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (last + 4)) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (last + 4))) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (last + 4) (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -13) (BV + 3 - 16).
    zstep. sl. zs.
    apply evt_done. unfold tfb_d1A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d2A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x14 x19 x20 x21 x28 x30 x31 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) (wz (ds_d_max_code s + 1)) x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
                  (wz (dl_As L + 5912)) x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D3) fc None m' (seg_rom bsegs)
    /\ munch (Wem L) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d2A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (hB1 hB2 hB3 : list byte) (m0 : mem)
    (x1 sp gp tp x6 x7 x14 x17 x20 x21 x24 x25 x26 x27 x28 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  rw_cells bsegs m (dl_As L + 2904) (dsB_cells haI L s hB1 hB2 hB3) ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  256 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= dl_lb L * 4) ->
  evt bsegs (tfb_d2A_post s last mb (sbF_PB PB PD BB BV (ds_l_max_code s - 256) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_l_max_code s - 256) 5) (sbF_BV BV 5)
                x1 sp gp tp x24 x25 x26 x27 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
               (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
               (wz (dl_As L + 5912)) (wz (dl_As L + 2750)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D2) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HBB MI GB MU WM AM Rlm Rdm RBV RPD ROOM. unfold TFB_D2.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH. unfold dsB_cells in GB.
  set (V := ds_l_max_code s - 256).
  assert (EV : Z.land V 65535 = V) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).

  zstep. try reg_as (dl_As L + 2750 + 162) (dl_As L + 2912). ck3. sl. zs. zs2. gF.
  zstep. try reg_as (dl_As L + 2750 + 186) (dl_As L + 2936). ck3. sl. zs. zs2. gF.
  zs2. try reg_as (ds_l_max_code s + 1 + -257) V. try reg_as (ds_l_max_code s + 1 - 257) V. try reg_as (ds_l_max_code s + -256) V.

  zstep. zstep. zstep.
  zstep. br_cases K.
  -
    ustep TFB_TRAP. zstep. gF.
    ck3. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d2A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    ustep TFB_TRAP. zstep. gF.
    zstep. rewrite EV. zstep. zstep. shl_g0. gF.
    ck3. sl.
    zs. zs. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. sl.
    ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -11) (BV + 5 - 16).
    zstep. sl. zs.
    apply evt_done. unfold tfb_d2A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d3A_post (s : deflate_state) (last mb spb : Z) (PB : arr) (PD BB BV : Z) (j0 j8 : list byte)
    (x1 gp tp x20 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x14 x21 x24 x28 x30 x31 wbb m',
    ms' = MS (mkR x1 (wz spb) gp tp (wz 65535) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
                  (wz (dl_As L + 5912)) (wz (ds_d_max_code s)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D4) fc None m' (seg_rom bsegs)
    /\ munch ((spb + 16, spb + 24) :: Wem L) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ rw_cells bsegs m' spb [CB 8 j0; CB 8 j8; C8 (wz 0)].

Lemma tfb_d3A : forall (s : deflate_state) (last mb spb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (j0 j8 j16 : list byte) (m0 : mem)
    (x1 gp tp x7 x14 x19 x20 x21 x24 x25 x26 x27 x28 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  rw_cells bsegs m spb [CB 8 j0; CB 8 j8; CB 8 j16] -> 0 < spb -> spb + 128 < 2^47 -> spb mod 16 = 0 -> dl_As L + 5968 <= spb -> dl_Ab L + dl_lb L * 4 <= spb ->
  munch ((spb + 16, spb + 24) :: Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch ((spb + 16, spb + 24) :: Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  256 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= dl_lb L * 4) ->
  evt bsegs (tfb_d3A_post s last mb spb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5) j0 j8
                x1 gp tp x20 x25 x26 x27 F fc m0)
      (MS (mkR x1 (wz spb) gp tp (wz 65535) (wz (ds_d_max_code s + 1)) x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
               (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
               (wz (dl_As L + 5912)) x19 x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D3) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HBB MI FR SP0 SPH SPA BELs BELb MU WM AM Rlm Rdm RBV RPD ROOM. unfold TFB_D3.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  set (V := ds_d_max_code s) in *.
  assert (EV : Z.land V 65535 = V) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).

  zs2. try reg_as (V + 1 + -1) V. try reg_as (V + 1 - 1) V.
  zstep. zstep. zstep.
  rewrite (slt_lxor V (V + 1)) by lia. rewrite (proj2 (Z.ltb_lt V (V + 1))) by lia. change (Z.lxor (Z.b2z true) 1) with 0.
  zs.
  zstep. br_cases K.
  -
    ustep TFB_TRAP. zstep. gF.
    ck3. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d3A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend|]. split; [exact LO|].
    lazymatch goal with H : rw_cells bsegs _ spb _ |- _ => close_cells H end.
  -
    ustep TFB_TRAP. zstep. gF.
    zstep. rewrite EV. zstep. zstep. shl_g0. gF.
    ck3. sl.
    zs. zs. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. sl.
    ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -11) (BV + 5 - 16).
    zstep. sl. zs.
    apply evt_done. unfold tfb_d3A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend|]. split; [apply lo16_unsigned_wz|].
    lazymatch goal with H : rw_cells bsegs _ spb _ |- _ => close_cells H end.
Qed.

Definition tfb_d4A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x24 x25 x27 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x14 x21 x28 x29 x30 x31 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz (mb + 1)) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
                  (wz (dl_As L + 5912)) (wz (ds_d_max_code s)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 (wz BV) x27 x28 x29 x30 x31) F (wz TFB_BLO) fc None m' (seg_rom bsegs)
    /\ munch (Wem L) m0 m' /\ wmono bsegs m0 m' /\ mem_inv bsegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d4A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x6 x7 x14 x20 x21 x24 x25 x26 x27 x28 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv bsegs m ->
  munch (Wem L) m0 m -> wmono bsegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono bsegs m0 m' -> ART RT Σ m') ->
  3 <= mb <= 18 -> 256 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (12 < BV -> PD + 2 <= dl_lb L * 4) ->
  evt bsegs (tfb_d4A_post s last mb (sbF_PB PB PD BB BV (mb - 3) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb - 3) 4) (sbF_BV BV 4)
                x1 sp gp tp x20 x24 x25 x27 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L)) (wz last) (wz (dl_As L + 5940)) (wz (dl_As L + 5936)) (wz (dl_As L + 16)) (wz (dl_As L + 40)) x14 (wz mb)
               (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz (ds_l_max_code s + 1))
               (wz (dl_As L + 5912)) (wz (ds_d_max_code s)) x20 x21 (wz SHB) (wz (dl_As L + 2047)) x24 x25 x26 x27 x28 (wz BV) x30 x31) F (wz TFB_D4) fc None m (seg_rom bsegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HBB MI MU WM AM Rmb Rlm Rdm RBV RPD ROOM. unfold TFB_D4.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  set (V := mb - 3).
  assert (EV : Z.land V 65535 = V) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).

  zstep. zstep. try reg_as (mb + -3) V. try reg_as (mb - 3) V.
  zstep. br_cases K.
  -
    zstep. gF.
    ck3. sl. zs. zs. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zstep. try reg_as (dl_As L + 5912 + 28) (dl_As L + 5940). zs.
    apply evt_done. unfold tfb_d4A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - 4) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. gF.
    zstep. rewrite EV. zstep. zstep. shl_g0. gF.
    ck3. sl.
    zs. zs. zstep. zstep.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zstep. zstep. sl.
    ck3. sl.
    zstep. zstep. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zstep. sl. zstep. sl.
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zstep. zstep. zs.
    gF. zstep. zstep. zstep. ustep TFB_TRAP. gF.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs.
    zstep. zstep. zs2. gF. zs2. zstep. gF.
    zstep. sl.
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs. zstep. br_true.
    reg_as (BV + -12) (BV + 4 - 16).
    zstep. sl. zstep. try reg_as (dl_As L + 5912 + 28) (dl_As L + 5940). zs.
    apply evt_done. unfold tfb_d4A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - 4) BV)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.
End SITES.
