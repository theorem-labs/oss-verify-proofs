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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_tr_fbtail Zp_tr_fb1.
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
Notation wuF_PB := P.Zp_tr_fbtail.wuF_PB.
Notation wuF_PD := P.Zp_tr_fbtail.wuF_PD.
Local Ltac close_EMu GA GD Gp :=
  unfold EM; split; [eexists _, _, _, _, _; unfold eA_cells; close_cells GA|];
  split; [first [ eexists _, _, _, _, _; unfold eD_cells; close_cells GD
                | eexists _, _, _, _, _; unfold eD_cells; eapply rw_cells_sim; [exact GD| cells_sim_tac] ]|];
  split; [exact Gp| rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; first [assumption | lia]].

Section WIND.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Hypothesis LAY : dlay_okA haI L.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, (dl_lb L * 4)) (rt_live RT Σ).

Definition tfb_windA_post (s : deflate_state) (PB : arr) (PD : Z)
    (x1 sp gp tp x5 x6 x7 x9 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 x12 x13 x14 x15 x16 x17 m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
                  x9 x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_EPI) fc None m' (seg_rom asegs)
    /\ munch (Wem L) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L s PB PD (wz 0) (wz 0).

Lemma tfb_windA_w : forall (s : deflate_state) (PB : arr) (PD BB BV : Z) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD (wz BB) (wz BV) -> mem_inv asegs m ->
  munch (Wem L) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= BV <= 16 -> 0 <= BB < 2^16 -> 0 <= PD -> wuF_PD PD BV <= dl_lb L * 4 ->
  evt asegs (tfb_windA_post s (wuF_PB PB PD BB BV) (wuF_PD PD BV) x1 sp gp tp x5 x6 x7 x9 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
               x9 x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_WIND) fc None m (seg_rom asegs)).
Proof using AF INs INb LAY. pose proof (dlayA_sizes haI L LAY) as (DLSZw0 & DLSZh0 & DLSZl0).
  intros until m. intros EMH MI MU WM AM RBV RBB RPD ROOM. unfold TFB_WIND.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl).
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH. unfold P.Zp_tr_fbtail.wuF_PD in ROOM.
  ck3. sl. zs2. zstep. zstep. zstep. br_cases K.
  -
    zstep. br_cases K0.
    +
      zstep. sl. zstep. ck3. zstep. sl. zstep. zstep. zstep. zs. ck3. sl. zs. zs.
      apply evt_done. unfold tfb_windA_post, P.Zp_tr_fbtail.wuF_PB, P.Zp_tr_fbtail.wuF_PD. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 9 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMu GA GD Gpend.
    +
      rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) in ROOM by lia.
      ck3. sl. zstep. ck3. sl. zstep. ck3. sl.
      zs2. zs2. zs2. rewrite (zx16_small BB) by lia. zs2. zs2. zs2.
      ck3. sl.
      pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 BB) ltac:(apply lo8_wz_wrap8; lia).
      zstep. sl. zstep. ck3. zstep. sl. zstep. zstep. zstep. zs. ck3. sl. zs. zs.
      apply evt_done. unfold tfb_windA_post, P.Zp_tr_fbtail.wuF_PB, P.Zp_tr_fbtail.wuF_PD. rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) by lia. do 9 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMu GA GD Gpend.
  -
    rewrite (proj2 (Z.ltb_lt 8 BV)) in ROOM by lia.
    ck3. sl. zstep. ck3. sl. zstep. ck3. sl.
    zs2. zs2. zs2. rewrite (zx16_small BB) by lia. zs2. zs2. zs2.
    ck3. sl.
    pb_store Gpend PB (dl_lb L * 4) (dl_Ab L) PD (wrap8 (Z.land BB 255)) ltac:(apply lo8_wrap8_land; apply lo16_unsigned_wz).
    zs2. zs2. rd_c2 GD 55%nat 1. zsb. zs2. zs2. zs2.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land BB 255))) (dl_lb L * 4) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8)) ltac:(apply b1_val; lia).
    zstep.
    zstep. sl. zstep. ck3. zstep. sl. zstep. zstep. zstep. zs. ck3. sl. zs. zs.
    apply evt_done. unfold tfb_windA_post, P.Zp_tr_fbtail.wuF_PB, P.Zp_tr_fbtail.wuF_PD. rewrite (proj2 (Z.ltb_lt 8 BV)) by lia. do 9 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMu GA GD Gpend.
Qed.
End WIND.

Section STAGE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L buf len last lo r me.

Lemma tfb_windA : forall Σ c Q X,
  BINV (DS_PEND L) X -> ds_pending (bi_windup X) <= dl_lb L * 4 ->
  TK_FIN RT Σ0 L buf len last lo r me TFB_EPI Σ c Q (bi_windup X) -> TK_FIN RT Σ0 L buf len last lo r me TFB_WIND Σ c Q X.
Proof using AF CTX.
  intros Σ c Q X BI ROOM K. unfold TK_FIN. intros F fc. intros until j. intros m TI0.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ _ _ _ _ _ _ LV _ _ _ _ _ _ _].
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LVe; apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, (dl_lb L * 4)) (rt_live RT Σ)) by (rewrite LVe; apply LV; left; reflexivity).
  destruct DR as [DZ ST]. pose proof BI as (RBV & RBB & RPD).
  rewrite P.Zp_tr_fb1.bi_windup_flat in ROOM, K. rewrite upd4_pending in ROOM.
  open_DST ST. pose proof (ln_pend _ _ LENS) as LNP.
  pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH.
  assert (SUB : sub_fp (Wem L) (tfW L lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM : forall m', munch (Wem L) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }
  eapply evt_cut; [eapply (tfb_windA_w RT AF Σ L LAY INs INb X _ _ _ _ m); [exact EMH| exact (de_mi _ _ _ _ _ _ ENV)| apply munch_refl| apply wmono_refl| exact AM
                                                                           | exact RBV| lia| lia| exact ROOM]|].
  intros ms' (y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & -> & MU & WM & MI' & EMf).
  destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EMf eq_refl eq_refl) as (HA & HD & HP). clear GA GD Gpend EMH.
  eapply K. apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X j m m' _ j TI0 (munch_weaken _ _ _ _ SUB MU) WM MI').
  - exact (stk_wmono' m m' _ _ (de_stk _ _ _ _ _ _ ENV) WM).
  - split.
    + change (ds_strm (upd4 X _ _ _ _)) with (ds_strm X). eapply (dzs_munch haI asegs m m' L _ (ds_strm X) DZ MU). pose proof (la_Ss _ _ LAY) as SP; pose proof (la_Sb _ _ LAY) as SP2; unfold apart in SP, SP2. cbn [disjoint_from]. lia.
    + tr_groupsA MU.
      constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact HP| | exact LAY0].
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; rewrite ?P.Zp_tr_fb1.wuF_PB_len; assumption.
  - exact (rw_cells_transport asegs _ m m' _ _ FR MU WM ltac:(pose proof CTX as [LO' _ _ _ _ BEL' _ _ _ _ _ _ _ _ _ _]; below_openA BEL'; cbn [cells_size csize Nat.add disjoint_from]; lia)).
Qed.
End STAGE.
