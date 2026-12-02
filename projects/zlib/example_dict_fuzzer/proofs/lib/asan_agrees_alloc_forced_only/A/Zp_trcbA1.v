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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_trkit ZA_trrod ZAp_tremit.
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

Local Notation wz := (Z_to_bv 64).
Local Definition acba1_hideP (P : Prop) : Prop := P.
Local Ltac hidec H := lazymatch type of H with ?T => change T with (acba1_hideP T) in H end.

Definition ZA_COMPRESS_BLOCK : Z := 0x9a9d4.
Definition CB_HEAD : Z := 0x9aa9c.
Definition CB_LATCH : Z := 0x9b110.
Definition CB_LATCH2 : Z := 0x9b114.
Definition CB_S1 : Z := 0x9ac40.
Definition CB_END : Z := 0x9b3c0.
Definition CB_EPI : Z := 0x9b4e8.

Definition acbR (L : dlay) (LT DT sx : Z) (x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp : word) : bvmap 5 word :=
  mkR x1 sp gp tp (wz (dl_As L + 5888)) x6 x7 x8 (wz 257) (wz (dl_As L + 5940)) (wz LT) (wz DT) (wz (dl_As L + 16)) x14 (wz (dl_As L + 5936))
      (wz (dl_As L + 40)) (wz (dl_As L + 5900)) (wz 65535) (wz (Z.shiftr (dl_As L + 5888) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB)) x21
      (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (wz 4) x24 x25 x26 x27 (wz SHB) (wz (Z.shiftr (dl_As L + 5900) 3 + SHB)) (wz sx) (wz 16).

Definition acb_post2 (L : dlay) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 w m',
    ms' = MS (acbR L LT DT sx x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp) F (wz CB_LATCH2) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Section CB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, (dl_lb L * 4)) (rt_live RT Σ).

Lemma cbA_S1 : forall (s : deflate_state) (lfc ldl : arr) (LT DT sx lc pT nT : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 x6 x7 x8 x14 x21 x24 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L) m LT lfc ldl 286 -> 0 <= lc < 286 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  shz_or RT Σ pT nT -> pT <= LT -> LT + 4 * 286 <= pT + nT ->
  0 <= arr_get lfc lc < 65536 -> 0 <= arr_get ldl lc <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - arr_get ldl lc < BV -> PD + 2 <= dl_lb L * 4) ->
  evt asegs (acb_post2 L s LT DT sx (sbF_PB PB PD BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_PD PD BV (arr_get ldl lc))
                       (sbF_BB BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_BV BV (arr_get ldl lc)) sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 x6 x7 x8 x14 x21 x24 (wz lc) x26 x27 sp gp tp) F (wz CB_S1) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH HBB MI MU WM AM RDL Rlc RLT1 RLT2 ALT ORT RT1 RT2 RV Rl RBV RPD ROOM. unfold acbR, CB_S1.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). clear Rw Rp Rh RS.
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI lc Rlc) as [RDc RDl].
  zstep. shl_norm. zstep. zstep.

  ck3. sl. zstep. zs. rewrite (zx16_small (arr_get ldl lc)) by lia. sl.

  ck3. zs. sl. zstep. zs. rewrite (zx16_small (arr_get lfc lc)) by lia. sl.

  set (V := arr_get lfc lc) in *. set (l := arr_get ldl lc) in *. clearbody V l.
  zs. zs. zs. zs.

  sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs. zstep. br_cases K.
  -

    zs. zstep. zstep. if_true. reg_as (l + BV) (BV + l). zs.

    apply evt_done. unfold acb_post2, acbR, CB_LATCH2, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| exact LO].
  -

    ck3. sl. ck3. sl. zs. zs. zs. zs. zs.

    ck3. sl.
    first [ assert (RPD2 : PD + 2 <= (dl_lb L * 4)) by (apply ROOM; lia) | assert (RPD2 : PD + 2 <= (dl_lb L * 4)) by (apply ROOM; [reflexivity| lia]) | idtac ]. try hidec HW. try hidec HBB. try hidec LO.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).

    zstep. sl. zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.

    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zs. zs.

    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs. zstep. zstep. if_true.

    reg_as (l + BV + -16) (BV + l - 16). zs.
    apply evt_done. unfold acb_post2, acbR, CB_LATCH2, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition cbA_S6_post (L : dlay) (s : deflate_state) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 wbb m',
    ms' = MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz CB_EPI) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ rw_cells asegs m' (bv_unsigned sp + 16) [C8 (wz (dl_As L))].

Lemma cbA_S6 : forall (s : deflate_state) (lfc ldl : arr) (LT V l pT nT : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 t0 t1 t2 s0 s1 a2 a4 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get lfc 256 -> l = arr_get ldl 256 ->
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  rw_cells asegs m (bv_unsigned sp + 16) [C8 (wz (dl_As L))] -> dl_As L + 5968 <= bv_unsigned sp -> dl_Ab L + (dl_lb L * 4) <= bv_unsigned sp -> bv_unsigned sp + 128 <= 2^47 ->
  ct_readable (Wem L) m LT lfc ldl 286 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  shz_or RT Σ pT nT -> pT <= LT -> LT + 4 * 286 <= pT + nT ->
  0 <= V < 65536 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= dl_lb L * 4) ->
  evt asegs (cbA_S6_post L s (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) sp gp tp F fc m0)
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L + 5940)) (wz LT) a2 (wz (dl_As L + 16)) a4 (wz (dl_As L + 5936)) (wz (dl_As L + 40)) a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz SHB) t4 t5 t6) F (wz CB_END) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EV El EMH HBB MI MU WM AM F16 SPs SPb SPH RDL RLT1 RLT2 ALT ORT RT1 RT2 RV Rl RBV RPD ROOM. unfold CB_END.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). clear Rw Rp Rh RS.
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI 256 ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  zstep. ck3. sl. ck3. zs. rewrite (zx16_small l) by lia. sl.

  zstep. ck3. zs. sl. ck3. zs. rewrite (zx16_small V) by lia. sl.

  clear EV El.
  zs. zs. zs. zs. zs.

  sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs. zstep. br_cases K.
  -
    zs. zstep. sl. zs.

    apply evt_done. unfold cbA_S6_post, CB_EPI, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 30 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend|]. split; [exact LO| assumption].
  -
    ck3. sl. ck3. sl. zs. zs. zs. zs. zs. zs.

    ck3. sl.
    first [ assert (RPD2 : PD + 2 <= (dl_lb L * 4)) by (apply ROOM; lia) | assert (RPD2 : PD + 2 <= (dl_lb L * 4)) by (apply ROOM; [reflexivity| lia]) | idtac ]. try hidec HW. try hidec HBB. try hidec LO.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zstep. sl. zs. zs. zs. zs. zs.
    ck3. rd_c2 GD 55%nat 1. zsb. sl.

    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zstep. sl. zs. zs. zs. zs.

    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs. zs. zstep. zstep. sl. zs.

    reg_as (l + BV + -16) (BV + l - 16).
    apply evt_done. unfold cbA_S6_post, CB_EPI, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 30 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend|]. split; [apply lo16_unsigned_wz| assumption].

Qed.
End CB.
