(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import InitMem Z_kit Z_dview Zp_drep Zp_dkit Zp_defl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Zp_slow_model.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Import Zp_slow_kit Zp_tr_kit Zp_fw_model Zp_fw_kit Zgp_fw_model Zd_sdkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz Deflate FillWinModel LmatchModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition sd_finX (T : deflate_state) : deflate_state :=
  set_wrap (set_match_available (set_match_length (set_prev_length (set_lookahead (set_insert (set_block_start
    (set_strstart T (ds_strstart T + ds_lookahead T)) (ds_strstart T + ds_lookahead T)) (ds_lookahead T)) 0) 2) 2) 0) 1.

Lemma cells_sim_refl : forall cs, cells_sim cs cs.
Proof.
  induction cs as [|c cs IH]; cbn [cells_sim]; [exact I|]. split; [| exact IH]. destruct c; cbn [cell_sim]; auto.
Qed.

Section EXIT.
Variables (L : dlay) (F : bvmap 5 word) (fc : bv 32).
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fj : list byte) (lo : Z).
Notation usp := (bv_unsigned sp).
Hypothesis LAY : dlay_ok L.
Hypothesis SP63 : usp < 2^63.
Hypothesis LO3 : 0x5c000 <= lo.
Hypothesis LOSP : lo + 64 <= usp.
Hypothesis SUP : usp <= dl_S L.
Hypothesis BELs : dl_As L + DS_SIZE <= lo.

Definition sd_ret (rc : word) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem) : machine_state :=
  MS (mkR ra sp gp tp y5 y6 y7 s0 s1 rc y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
     F (ret_pc ra) fc None m' (seg_rom psegs).

Lemma sd_epi : forall (Q : machine_state -> Prop) (y1 rc y5 y6 y7 y8 y9 y10 y11 y12 y14 y15 y16 y17 y18 y19 y20 y21 y22 y28 y29 y30 y31 : word) (m : mem),
  rw_cells psegs m (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (usp + -64) -> mem_inv psegs m ->
  (stk psegs m lo usp -> Q (sd_ret rc y5 y6 y7 y11 y12 rc y14 y15 y16 y17 y28 y29 y30 y31 m)) ->
  evt psegs Q (MS (mkR y1 (wz (usp + -64)) gp tp y5 y6 y7 y8 y9 y10 y11 y12 rc y14 y15 y16 y17 y18 y19 y20 y21 y22 s7 s8 s9 s10 s11 y28 y29 y30 y31)
                 F (wz 0x16864) fc None m (seg_rom psegs)).
Proof using LOSP LO3 SP63.
  intros until m. intros FR STK MI HQ.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (E64 : bv_unsigned (wz (usp + -64)) = usp + -64) by (apply unsigned_lit; lia).
  do 8 zs. zs. zs.
  release_frame FR STK (bv_unsigned sp).
  replace (wz (usp + -64 + 64)) with sp by (rewrite <- (Z_to_bv_bv_unsigned sp) at 1; f_equal; lia).
  zstep. apply evt_done. apply HQ. exact STK.
Qed.

Variables (hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 : list byte) (zrest : list cell) (wni wai : word).

Definition sdx_post (T : deflate_state) (m : mem) : machine_state -> Prop :=
  fun ms' => exists y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 m',
    ms' = sd_ret (wz 0) y5 y6 y7 y11 y12 (wz 0) y14 y15 y16 y17 y28 y29 y30 y31 m'
    /\ munch [(dl_S L, dl_S L + 12); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo usp
    /\ rw_cells psegs m' (dl_As L) (dsA_cells L (sd_finX T) hA1 hA2 hA3 hA4 hA5)
    /\ rw_cells psegs m' (dl_As L + 5881) (dsD_cells L (sd_finX T) hD0 hD1 hD2 hD3 hD4)
    /\ rw_cells psegs m' (dl_S L) (C8 wni :: C4 wai :: zrest).

Lemma sd_exit : forall (T : deflate_state) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y28 y29 y30 y31 wni0 wai0 : word) (m : mem),
  fw_wf (dl_ws L) (dl_hs L) T ->
  rw_cells psegs m (usp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegs m lo (usp + -64) -> mem_inv psegs m ->
  rw_cells psegs m (dl_As L) (dsA_cells L T hA1 hA2 hA3 hA4 hA5) ->
  rw_cells psegs m (dl_As L + 5881) (dsD_cells L T hD0 hD1 hD2 hD3 hD4) ->
  rw_cells psegs m (dl_S L) (C8 wni0 :: C4 wai0 :: zrest) ->
  le4 wai = le4 (zx32 wai) ->
  evt psegs (sdx_post T m)
    (MS (mkR y1 (wz (usp + -64)) gp tp y5 y6 y7 (wz (dl_As L)) wai (wz (ds_lookahead T)) y11 y12 y13 y14 y15 y16 y17
             wni (wz 1) (wz (dl_As L + 5932)) (wz (dl_S L)) y22 s7 s8 s9 s10 s11 y28 y29 y30 y31)
        F (wz ZSD_EXIT) fc None m (seg_rom psegs)).
Proof using BELs SUP LOSP LO3 SP63 LAY.
  intros until m. intros FW FR STK MI GA GD ZS WAI. unfold ZSD_EXIT.
  pose proof (munch_refl [(dl_S L, dl_S L + 12); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m) as MU0.
  pose proof (wmono_refl psegs m) as WM0.
  lay_open LAY.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (E64 : bv_unsigned (wz (usp + -64)) = usp + -64) by (apply unsigned_lit; lia).
  pose proof FW as FW0. destruct FW as [Wws Wwsr Wwl Wwsz Wpl Wwm Whs Whsr Whl Whm Whsh Wins Wlook Wsl Wms Wih Whw Wni Wai Winl Wti Wwr Wad1 Wad2 Wwb Wpb Whb Wib].
  unfold dsA_cells in GA. unfold dsD_cells in GD.

  zs. zs. zs. zs.

  zs. zs. zs. zs.

  zs. zs. zs.
  replace (Z.land (ds_strstart T + ds_lookahead T) 4294967295) with (ds_strstart T + ds_lookahead T)
    by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
  zs. zs. zs. zs. zs.

  zstep.
  name_mem m1.
  eapply sd_epi; [exact FR| exact STK| assumption|].
  intros STK'. unfold sdx_post. do 13 eexists. exists m1.
  split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [assumption|]. split; [exact STK'|].
  split; [unfold dsA_cells, sd_finX; dsred; close_cells GA|].
  split; [unfold dsD_cells, sd_finX; dsred; close_cells GD|].
  close_cells ZS. apply cells_sim_refl.
Qed.
End EXIT.
