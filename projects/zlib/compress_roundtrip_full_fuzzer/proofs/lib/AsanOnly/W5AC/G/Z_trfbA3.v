(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 _tr_flush_block 1.4: registers permuted; shz_sc also sees the hidden room premise; source md5                                  *)
(* unit-d            a14 Z_trfbA3 1.4: registers permuted (                       ), the windup join's new bi_used store; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trfbA3.v md5                                  *)
(* w5a-carry (            ): A/Z_trfbA3.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_tr_fbtail Asan.P.Z_tr_fb1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] | solve [ unfold hid in *; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation wuF_PB := P.Z_tr_fbtail.wuF_PB.
Notation wuF_PD := P.Z_tr_fbtail.wuF_PD.
(* 1.4 (unit-d): the windup's join (       ) stores bi_used = ((bi_valid - 1) & 7) + 1 at As+5944, the 5-list dsD's
   bi_used junk cell; close_EM re-closes that cell by cell_sim when close_cells does not. *)
Local Ltac close_EMu GA GD Gp :=
  unfold EM; split; [eexists _, _, _, _, _; unfold eA_cells; close_cells GA|];
  split; [first [ eexists _, _, _, _, _; unfold eD_cells; close_cells GD
                | eexists _, _, _, _, _; unfold eD_cells; eapply rw_cells_sim; [exact GD| cells_sim_tac] ]|];
  split; [exact Gp| rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; first [assumption | lia]].

Section WIND.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).

Definition tfb_windA_post (s : deflate_state) (PB : arr) (PD : Z)
    (x1 sp gp tp x5 x6 x7 x9 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x10 x11 x12 x13 x14 x15 x16 x17 m',
    ms' = MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
                  x9 x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_EPI) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB PD (wz 0) (wz 0).

Lemma tfb_windA_w : forall (s : deflate_state) (PB : arr) (PD BB BV : Z) (m0 : mem)
    (x1 sp gp tp x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD (wz BB) (wz BV) -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  0 <= BV <= 16 -> 0 <= BB < 2^16 -> 0 <= PD -> wuF_PD PD BV <= 4 * lbG ->
  evt asegs (tfb_windA_post s (wuF_PB PB PD BB BV) (wuF_PD PD BV) x1 sp gp tp x5 x6 x7 x9 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 F fc m0)
      (MS (mkR x1 sp gp tp x5 x6 x7 (wz (dl_As L + 5912)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
               x9 x19 x20 x21 (wz (dl_As L + 5940)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31) F (wz TFB_WIND) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH MI MU WM AM RBV RBB RPD ROOM. unfold TFB_WIND.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  open_EM EMH. unfold P.Z_tr_fbtail.wuF_PD in ROOM.
  ck3. sl. zs2. zstep. zstep. zstep. br_cases K.
  -
    zstep. br_cases K0.
    +
      zstep. sl. zstep. ck3. zstep. sl. zstep. zstep. zstep. zs. ck3. sl. zs. zs.
      apply evt_done. unfold tfb_windA_post, P.Z_tr_fbtail.wuF_PB, P.Z_tr_fbtail.wuF_PD. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 9 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMu GA GD Gpend.
    +
      rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) in ROOM by lia.
      ck3. sl. zstep. ck3. sl. zstep. ck3. sl.
      zs2. zs2. zs2. rewrite (zx16_small BB) by lia. zs2. zs2. zs2.
      ck3. sl.
      pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 BB) ltac:(apply lo8_wz_wrap8; lia).
      zstep. sl. zstep. ck3. zstep. sl. zstep. zstep. zstep. zs. ck3. sl. zs. zs.
      apply evt_done. unfold tfb_windA_post, P.Z_tr_fbtail.wuF_PB, P.Z_tr_fbtail.wuF_PD. rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) by lia. do 9 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMu GA GD Gpend.
  -
    rewrite (proj2 (Z.ltb_lt 8 BV)) in ROOM by lia.
    ck3. sl. zstep. ck3. sl. zstep. ck3. sl.
    zs2. zs2. zs2. rewrite (zx16_small BB) by lia. zs2. zs2. zs2.
    ck3. sl.
    pb_store Gpend PB (4 * lbG) (dl_Ab L) PD (wrap8 (Z.land BB 255)) ltac:(apply lo8_wrap8_land; apply lo16_unsigned_wz).
    zs2. zs2. rd_c2 GD 55%nat 1. zsb. zs2. zs2. zs2.
    ck3. sl.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land BB 255))) (4 * lbG) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8)) ltac:(apply b1_val; lia).
    zstep.
    zstep. sl. zstep. ck3. zstep. sl. zstep. zstep. zstep. zs. ck3. sl. zs. zs.
    apply evt_done. unfold tfb_windA_post, P.Z_tr_fbtail.wuF_PB, P.Z_tr_fbtail.wuF_PD. rewrite (proj2 (Z.ltb_lt 8 BV)) by lia. do 9 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMu GA GD Gpend.
Qed.
End WIND.
Arguments tfb_windA_post : clear implicits.

Section STAGE.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (buf : option Z) (len last lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : tfb_ctxA RT Σ0 L wsG hsG lbG buf len last lo r me.

Lemma tfb_windA : forall Σ c Q X,
  BINV (4 * lbG) X -> ds_pending (bi_windup X) <= 4 * lbG ->
  TK_FIN RT Σ0 L wsG hsG lbG buf len last lo r me TFB_EPI Σ c Q (bi_windup X) -> TK_FIN RT Σ0 L wsG hsG lbG buf len last lo r me TFB_WIND Σ c Q X.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X BI ROOM K. unfold TK_FIN. intros F fc. intros until j. intros m TI0.
  pose proof (tctx_geom RT Σ0 L buf len last lo r me CTX) as (LO & SPH & LOS & LAY & BEL & EU).
  pose proof TI0 as (DR & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [_ _ _ _ _ _ _ _ LV _ _ _ _ _ _ _].
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (rewrite LVe; apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (rewrite LVe; apply LV; left; reflexivity).
  destruct DR as [DZ ST]. pose proof BI as (RBV & RBB & RPD).
  rewrite P.Z_tr_fb1.bi_windup_flat in ROOM, K. rewrite upd4_pending in ROOM.
  open_DSTAGs ST. pose proof (lnag_pend _ LENS) as LNP.
  pose proof (@EM_of_groups wsG hsG lbG _ _ _ GA GD Gpend ltac:(geo_facts; lia)) as EMH.
  assert (SUB : sub_fp (Wem L lbG) (tfW L wsG hsG lbG lo r)) by (intros xx Hxx; unfold tfW in Hxx; cbn [outside] in *; lia).
  assert (AM : forall m', munch (Wem L lbG) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. exact (tinvA_AM RT Σ0 L buf len last lo r me AF CTX Σ c X j m TI0 m' (munch_weaken _ _ _ _ SUB MU') WM'). }
  eapply evt_cut; [eapply (tfb_windA_w RT AF Σ L LAY INs INb X _ _ _ _ m); [exact EMH| exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)| apply munch_refl| apply wmono_refl| exact AM
                                                                           | exact RBV| lia| lia| exact ROOM]|].
  intros ms' (y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & -> & MU & WM & MI' & EMf).
  destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EMf eq_refl eq_refl) as (HA & HD & HP). clear GA GD Gpend EMH.
  eapply K. apply (tinvA_silent RT Σ0 L buf len last lo r me AF CTX Σ c X j m m' _ j TI0 (munch_weaken _ _ _ _ SUB MU) WM MI').
  - exact (stk_wmono' m m' _ _ (deg_stk _ _ _ _ _ _ _ _ _ ENV) WM).
  - split.
    + change (ds_strm (upd4 X _ _ _ _)) with (ds_strm X). eapply (dzs_munch haG asegs m m' L _ (ds_strm X) DZ MU). pose
      proof (lag_Ss _ _ _ _ _ LAY) as SP; pose proof (lag_Sb _ _ _ _ _ LAY) as SP2; unfold apart in SP, SP2. cbn
      [disjoint_from]. lia.
    + tr_groupsAGs MU.
      constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact HP| | exact LAY0| assumption| assumption].
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; rewrite ?P.Z_tr_fb1.wuF_PB_len; assumption.
  - exact (rw_cells_transport asegs _ m m' _ _ FR MU WM ltac:(pose proof CTX as [LO' _ _ _ _ BEL' _ _ _ _ _ _ _ _ _ _]; below_openAG BEL'; cbn [cells_size csize Nat.add disjoint_from]; lia)).
Qed.
End STAGE.
