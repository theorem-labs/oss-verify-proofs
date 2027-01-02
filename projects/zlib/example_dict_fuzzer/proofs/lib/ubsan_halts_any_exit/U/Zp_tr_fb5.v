(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkFast.v are loaded; a comment
   that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_tr_kit Z_tr_rod Zp_tr_emit Zp_ukit Zp_tr_cb4 Zp_tr_cb5 Zp_tr_st4 Zp_tr_fb1 Zp_tr_fb4.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel FlushBlockModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition tfb_d3_post (L : dlay) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 a7 w pcx m',
    ms' = MS (utfR L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) w (wz (mb + -3)) (wz 13) (wz BV) a7
                (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch (Wem L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EM m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ ((pcx = 0x1ce80 /\ BV <= 12) \/ (pcx = 0x1cd64 /\ 13 <= BV)).

Lemma tfb_d3k : forall (L : dlay) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t0 t1 t2 a3 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlay_ok L ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 11 -> 0 <= PD -> 0 <= mb <= 18 ->
  evt usegs (tfb_d3_post L s sp last bufp mb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5)
                ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfR L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) a3 w (wz 12) (wz BV) a7 (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz 0x1ce54) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rlm Rdm RBV RPD Rmb. unfold utfR.
  pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. open_EM EMH.
  ustep TF_TRAP. zs2. ustep TF_TRAP. zs. zs. sb_or w1 LO BB (exact HW).
  zstep. zs2. zstep. zs2. zs2.
  zstep. br_cases K2.
  - dsite_fin tfb_d3_post ltac:(do 6 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia) ltac:(exact LO) ltac:(right).
  - dsite_fin tfb_d3_post ltac:(do 6 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia) ltac:(exact LO) ltac:(left).
Qed.

Lemma tfb_d3f : forall (L : dlay) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t0 t1 t2 a3 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlay_ok L ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 12 <= BV <= 16 -> 0 <= PD -> PD + 2 <= dl_lb L * 4 -> 0 <= mb <= 18 ->
  evt usegs (tfb_d3_post L s sp last bufp mb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5)
                ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfR L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) a3 w (wz 12) (wz BV) a7 (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz 0x1cc98) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rlm Rdm RBV RPD ROOM Rmb. unfold utfR.
  pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. open_EM EMH.
  ustep TF_TRAP. zs2. ustep TF_TRAP. zs2. rewrite (land16_small (ds_d_max_code s)) by lia.
  zs2. zs2. shl_g0. ustep TF_TRAP.
  zs. zs. zs. zs. sb_or w1 LO BB (exact HW).
  zs. zs. zstep. zs.
  uwalk 0x1ccec TF_TRAP. at_pc 0x1ccec.
  pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (ds_d_max_code s)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
  zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
  uwalk 0x1cd20 TF_TRAP. at_pc 0x1cd20.
  pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (ds_d_max_code s)) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (ds_d_max_code s))) 8)) ltac:(apply hi8_lo16; exact LO).
  uwalk 0x1cd44 TF_TRAP. at_pc 0x1cd44.
  zs2. rewrite srlw_val16 by lia.
  pose proof (shiftr_wrap16_range (ds_d_max_code s) (16 - BV) ltac:(lia)) as RSH.
  zs2. zstep. ustep TF_TRAP. zstep. zs2. zs2. reg_as (BV + -11) (BV + 5 - 16).
  zstep. br_cases K2.
  - dsite_fin tfb_d3_post ltac:(do 6 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(left).
  - dsite_fin tfb_d3_post ltac:(do 6 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(right).
Qed.

Definition tfb_d4_post (L : dlay) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a2 a3 a4 a5 a6 a7 w m',
    ms' = MS (utfR L sp last (ds_d_max_code s) bufp ra gp tp w (wz BV) t2 (wz (mb + 1)) (wz (ds_l_max_code s + 1)) a2 a3 a4 a5 a6 a7
                (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz 0x1cea0) fc None m' (seg_rom usegs)
    /\ munch (Wem L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EM m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma tfb_d4k : forall (L : dlay) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlay_ok L ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 12 -> 0 <= PD -> 3 <= mb <= 18 ->
  evt usegs (tfb_d4_post L s sp last bufp mb (sbF_PB PB PD BB BV (mb - 3) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb - 3) 4) (sbF_BV BV 4)
                ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfR L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) w (wz (mb + -3)) (wz 13) (wz BV) a7 (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz 0x1ce80) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rlm Rdm RBV RPD Rmb. unfold utfR.
  pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. open_EM EMH. replace (mb + -3) with (mb - 3) by lia.
  zs2. ustep TF_TRAP. zs. zs. sb_or w1 LO BB (exact HW).
  zstep. zs2. zs2. zstep.
  dsite_fin tfb_d4_post ltac:(do 8 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 4) BV)) by lia) ltac:(exact LO) ltac:(idtac).
Qed.

Lemma tfb_d4f : forall (L : dlay) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlay_ok L ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 13 <= BV <= 16 -> 0 <= PD -> PD + 2 <= dl_lb L * 4 -> 3 <= mb <= 18 ->
  evt usegs (tfb_d4_post L s sp last bufp mb (sbF_PB PB PD BB BV (mb - 3) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb - 3) 4) (sbF_BV BV 4)
                ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfR L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) w (wz (mb + -3)) (wz 13) (wz BV) a7 (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz 0x1cd64) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rlm Rdm RBV RPD ROOM Rmb. unfold utfR.
  pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. open_EM EMH. replace (mb + -3) with (mb - 3) by lia.
  zs2. ustep TF_TRAP. zs2. rewrite (land16_small (mb - 3)) by lia.
  zs2. zs2. shl_g0. ustep TF_TRAP.
  zs. zs. zs. zs. sb_or w1 LO BB (exact HW).
  zs. zs. zstep. zs.
  uwalk 0x1cdb4 TF_TRAP. at_pc 0x1cdb4.
  pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (mb - 3)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
  zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
  uwalk 0x1cde8 TF_TRAP. at_pc 0x1cde8.
  pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (mb - 3)) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (mb - 3))) 8)) ltac:(apply hi8_lo16; exact LO).
  uwalk 0x1ce0c TF_TRAP. at_pc 0x1ce0c.
  zs2. rewrite srlw_val16 by lia.
  pose proof (shiftr_wrap16_range (mb - 3) (16 - BV) ltac:(lia)) as RSH.
  zs2. zstep. zstep. br_true. zs2. zstep. reg_as (BV + -12) (BV + 4 - 16).
  dsite_fin tfb_d4_post ltac:(do 8 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 4) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(idtac).
Qed.
