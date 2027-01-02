(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel FlushBlockModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env ZAp_trkit ZA_trrod ZAp_tremit Zp_trees_iface Zp_trbtA_iface Zp_trfbA1.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma land16_range : forall V, 0 <= Z.land V 65535 < 65536.
Proof.
  intros V. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. change 65536 with (2 ^ 16). apply Z.mod_pos_bound. lia.
Qed.
Lemma wrap16_land16 : forall V, wrap16 (Z.land V 65535) = wrap16 V.
Proof.
  intros V. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. rewrite !wrap16_mod. apply Z.mod_mod. lia.
Qed.

Section SITES.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, (dl_lb L * 4)) (rt_live RT Σ).

Definition tfb_d1A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x21 x24 x25 x26 x27 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x10 x12 x13 x28 x29 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 (wz BV) x12 x13 (wz (last + 4)) (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
                  (wz last) (wz (dl_As L + 2506)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x97c28) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d1A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x10 x11 x12 x14 x17 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= last <= 1 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= dl_lb L * 4) ->
  evt asegs (tfb_d1A_post s last mb (sbF_PB PB PD BB BV (last + 4) 3) (sbF_PD PD BV 3) (sbF_BB BB BV (last + 4) 3) (sbF_BV BV 3)
                x1 sp gp tp x20 x21 x24 x25 x26 x27 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 (wz BV) x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x17
               (wz last) (wz (dl_As L + 2506)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_DYN) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HBB MI MU WM AM Rl RBV RPD ROOM. unfold TFB_DYN.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (E17 : Z.land (dl_As L + 5940) 7 = 4).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  open_EM EMH.
  assert (EV : Z.land (last + 4) 65535 = last + 4) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  zstep. zstep. zstep. zstep. zstep. zstep. rewrite E17. zstep. br_cases K.
  -
    zstep. ck3. sl. zs2. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d1A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 9 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. ck3. sl. zs2. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs. zstep. zstep. sl.
    zstep. ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (last + 4)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (last + 4)) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (last + 4))) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep. rewrite EV. zstep.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (last + 4) (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. reg_as (BV + -13) (BV + 3 - 16). zs.
    apply evt_done. unfold tfb_d1A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 9 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d2A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x21 x24 x25 x26 x27 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x7 x10 x13 x14 x28 x29 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) (wz (ds_l_max_code s + 65280)) x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 (wz BV) (wz (ds_l_max_code s)) x13 x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
                  (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x97d60) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d2A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (hB1 hB2 hB3 : list byte) (m0 : mem)
    (x1 sp gp tp x6 x7 x10 x12 x13 x14 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  rw_cells asegs m (dl_As L + 2904) (dsB_cells haI L s hB1 hB2 hB3) ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= dl_lb L * 4) ->
  evt asegs (tfb_d2A_post s last mb (sbF_PB PB PD BB BV (ds_l_max_code s + 65280) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_l_max_code s + 65280) 5) (sbF_BV BV 5)
                x1 sp gp tp x20 x21 x24 x25 x26 x27 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 (wz BV) x12 x13 x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
               (wz last) (wz (dl_As L + 2506)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x97c28) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HBB MI GB MU WM AM Rlm Rdm RBV RPD ROOM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH. unfold dsB_cells in GB.
  set (V := ds_l_max_code s + 65280). pose proof (land16_range V) as RV.
  zstep. ck3. sl. zstep. ck3. zs. sl. zs. zstep. zstep. zstep. reg_as (65535 + ds_l_max_code s + -255) V. zstep. zstep. br_cases K.
  -
    ck3. sl. zs2. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d2A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    ck3. sl. zs2. zstep. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs. zstep. zstep. sl.
    zstep. ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep. zstep.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (Z.land V 65535) (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. reg_as (BV + -11) (BV + 5 - 16). zs.
    apply evt_done. unfold tfb_d2A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. rewrite <- (wrap16_land16 V). do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d3A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x21 x24 x26 x27 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x10 x11 x13 x14 x28 x29 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 (wz (ds_l_max_code s)) x13 x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
                  (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 (wz BV) x26 x27 x28 x29 x30 x31) F (wz 0x97e60) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d3A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x6 x7 x10 x13 x14 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= dl_lb L * 4) ->
  evt asegs (tfb_d3A_post s last mb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5)
                x1 sp gp tp x20 x21 x24 x26 x27 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 (wz BV) (wz (ds_l_max_code s)) x13 x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
               (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz 0x97d60) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HBB MI MU WM AM Rlm Rdm RBV RPD ROOM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  set (V := ds_d_max_code s) in *.
  assert (EV : Z.land V 65535 = V) by (change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  zstep. zstep. zstep. br_cases K.
  -
    zstep. ck3. sl. zs2. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zs.
    apply evt_done. unfold tfb_d3A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. ck3. sl. zs2. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs. zstep. zstep. sl.
    zstep. ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep. rewrite EV. zstep.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. reg_as (BV + -11) (BV + 5 - 16). zs.
    apply evt_done. unfold tfb_d3A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition tfb_d4A_post (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp x20 x21 x24 x26 x27 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x6 x7 x10 x11 x13 x14 x28 x29 wbb m',
    ms' = MS (mkR x1 sp gp tp (wz (mb + 1)) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 (wz (ds_l_max_code s)) x13 x14 (wz mb)
                  (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
                  (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 (wz BV) x26 x27 x28 x29 x30 x31) F (wz 0x97f6c) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma tfb_d4A : forall (s : deflate_state) (last mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 sp gp tp x6 x7 x10 x11 x13 x14 x20 x21 x24 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= mb <= 18 -> 0 <= BV <= 16 -> 0 <= PD -> (12 < BV -> PD + 2 <= dl_lb L * 4) ->
  evt asegs (tfb_d4A_post s last mb (sbF_PB PB PD BB BV (mb + 65533) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb + 65533) 4) (sbF_BV BV 4)
                x1 sp gp tp x20 x21 x24 x26 x27 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp (wz 65535) x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 (wz (ds_l_max_code s)) x13 x14 (wz mb) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) (wz 4)
               (wz last) (wz (ds_d_max_code s)) x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 (wz BV) x26 x27 x28 x29 x30 x31) F (wz 0x97e60) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HBB MI MU WM AM Rlm Rdm Rmb RBV RPD ROOM.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  set (V := mb + 65533). pose proof (land16_range V) as RV.
  zstep. zstep. reg_as (65535 + mb + -2) V. zstep. zstep. zstep. br_cases K.
  -
    zstep. ck3. sl. zs2. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs2.
    zstep. sl. zstep. zs.
    apply evt_done. unfold tfb_d4A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| exact LO].
  -
    zstep. ck3. sl. zs2. zstep. zs2.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs. zstep. zstep. sl.
    zstep. ck3. sl.
    zs. zs. zs. zs. zs.
    ck3. sl.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zstep. zstep.
    zs2. zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (Z.land V 65535) (16 - BV) ltac:(lia)) as RSH.
    zs. zs2. zstep.
    zstep. sl. zstep. reg_as (BV + -12) (BV + 4 - 16). zs.
    apply evt_done. unfold tfb_d4A_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. rewrite <- (wrap16_land16 V). do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.
End SITES.
