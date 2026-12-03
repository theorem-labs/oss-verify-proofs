(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_stored.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 246 of its 270 lines of code are new or changed and 174 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Z_trstoA2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_tr_kit Z_dkit Z_tr_fbtail.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit ZA_trrod ZA_tremit Z_bkit Z_trees_iface Z_trwuA Z_trfbA1 Z_trstoA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RetF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma tsb_head_flat : forall s last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2^16 ->
  wuF_PB (sbF_PB (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) last 3) (sbF_PD (ds_pending s) (ds_bi_valid s) 3)
         (sbF_BB (ds_bi_buf s) (ds_bi_valid s) last 3) (sbF_BV (ds_bi_valid s) 3) = tsb_hA s last
  /\ wuF_PD (sbF_PD (ds_pending s) (ds_bi_valid s) 3) (sbF_BV (ds_bi_valid s) 3) = tsb_hP s.
Proof.
  intros s last H1 H2.
  pose proof (tsb_head_eq s last H1 H2) as E.
  pose proof (send_bits_sbF s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) last 3) as E2.
  rewrite upd4_self in E2. apply (f_equal bi_windup) in E2. rewrite P.Z_tr_fbtail.bi_windup_wuF, E in E2.
  split; [apply (f_equal ds_pending_buf) in E2; rewrite !upd4_pending_buf in E2| apply (f_equal ds_pending) in E2; rewrite !upd4_pending in E2];
    symmetry; exact E2.
Qed.

Section TSBP.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.

Local Ltac ul := unfold ZA_TSB_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Definition tso_hideP (P : Prop) : Prop := P.
Local Ltac hide H := lazymatch type of H with ?T => change T with (tso_hideP T) in H end.
Local Ltac gside GEO S1 S2 :=
  let G1 := fresh "GS" in let G2 := fresh "GS" in
  pose proof S1 as G1; pose proof S2 as G2; unfold tso_hideP in G1, G2; clear - G1 G2 GEO; cbn [disjoint_from]; slia.

Local Ltac tr_groupsB MUf GEO Ssw Ssp Ssh Ssb Swb Spb Shb :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsA ?sg ma ?L ?s |- _ => apply (dsA_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dsB ?I ?sg ma ?L ?s |- _ => apply (dsB_munch I sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dsC ?sg ma ?L ?s |- _ => apply (dsC_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dsD ?sg ma ?L ?s |- _ => apply (dsD_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dlt ?sg ma ?L ?s |- _ => apply (dlt_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : ddt ?sg ma ?L ?s |- _ => apply (ddt_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dbt ?sg ma ?L ?s |- _ => apply (dbt_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dblc ?sg ma ?L ?s |- _ => apply (dblc_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dheap ?sg ma ?L ?s |- _ => apply (dheap_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : ddep ?sg ma ?L ?s |- _ => apply (ddep_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      | H : dwin ?sg ma ?L ?s |- _ => apply (dwin_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssw Swb ]
      | H : dprev ?sg ma ?L ?s |- _ => apply (dprev_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssp Spb ]
      | H : dhead ?sg ma ?L ?s |- _ => apply (dhead_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssh Shb ]
      | H : dpend ?sg ma ?L ?s |- _ => apply (dpend_munch sg ma mb L s W) in H; [ | exact MUf | gside GEO Ssb Ssb ]
      end
  end.
Local Ltac agr_chunk AGR IN SP := let G := fresh "GS" in pose proof SP as G; unfold tso_hideP in G;
  cbn [cells_size csize Nat.add eA_cells eD_cells]; apply AGR; [intros x Hx; split; [right; right; left; apply (in_live_of _ _ _ _ IN); lia| lia]| ul| ul].

Local Ltac am_tac AF ARTx LOW INs INb :=
  let m' := fresh "m'" in let MU' := fresh "MU'" in let WM' := fresh "WM'" in
  intros m' MU' WM'; apply (ART_of_munch _ AF _ _ m' _ _ ARTx LOW MU' WM');
  repeat (apply wclient_cons; [intros ? ?; first [left; ul | right; right; left; first [apply (in_live_of _ _ _ _ INs); lia | apply (in_live_of _ _ _ _ INb); lia]] |]);
  apply wclient_nil.

Theorem tr_stored_block_proofA : tr_stored_block_cpsA RT.
Proof using AF MCPY.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s buf len last lo.
  intros FDO MST ETP -> -> -> -> ST ENV LOR BI ROOM NZ BOK Rlen Rl FCZ. intros T c Hc Hk. subst tp.
  pose proof (denvA_geom RT AF Σ m L (bv_unsigned sp) lo ENV) as (LOS & BS & Bs & Bw & Bp & Bh & Bb & SPH).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY. pose proof (st_lens _ _ _ _ _ _ ST) as LENS. pose proof (ln_pend _ LENS) as LNP.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  assert (INw : In (dl_Aw L, 65536) (rt_live RT Σ)) by (apply LV; do 3 right; left; reflexivity).
  assert (INp : In (dl_Ap L, 65536) (rt_live RT Σ)) by (apply LV; do 2 right; left; reflexivity).
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σ)) by (apply LV; right; left; reflexivity).
  pose proof (la_sb _ _ LAY) as SEPb. pose proof (la_wb _ _ LAY) as SEPwb. pose proof (la_sw _ _ LAY) as SEPsw. unfold apart in SEPb, SEPwb, SEPsw.
  pose proof (la_pb _ _ LAY) as SEPpb. pose proof (la_hb _ _ LAY) as SEPhb. unfold apart in SEPpb, SEPhb.
  pose proof (la_sp _ _ LAY) as SEPsp. pose proof (la_sh _ _ LAY) as SEPsh. unfold apart in SEPsp, SEPsh.
  pose proof BI as (RBV & RBB & RPD).
  assert (Rlen2 : 0 <= len <= 65536).
  { destruct buf as [off|]; [cbn [fb_buf_ok] in BOK; lia|]. destruct (Z.eq_dec len 0); [lia| exfalso; exact (NZ n eq_refl)]. }
  rewrite tr_stored_block_eq in ROOM by lia. rewrite tsb_tail_pending in ROOM. pose proof (tsb_hP_range s) as RHP.
  destruct (tsb_head_flat s last ltac:(lia) ltac:(lia)) as [EhA EhP].
  assert (LO96 : lo + 96 <= bv_unsigned sp) by ul.
  assert (EU : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; ul).
  assert (GEO : dl_As L + 5968 <= lo /\ dl_Aw L + 65536 <= lo /\ dl_Ap L + 65536 <= lo /\ dl_Ah L + 65536 <= lo /\ dl_Ab L + 65536 <= lo
                /\ lo + 96 <= bv_unsigned sp /\ bv_unsigned sp + 16 <= 2^47 /\ 0 < dl_As L /\ 0 < dl_Aw L /\ 0 < dl_Ap L /\ 0 < dl_Ah L /\ 0 < dl_Ab L /\ 0 <= lo) by lia.
  hide SEPb. hide SEPwb. hide SEPsw. hide SEPpb. hide SEPhb. hide SEPsp. hide SEPsh.

  pose proof (tsbA_pro RT AF Σ L LAY INs INb len (buf_ptrA L buf) last lo ra sp gp (wz TP_A) t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                MI (af_client_consts RT AF Σ m HA) HA LOW STK ltac:(lia) TOP) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (y12 & j & m1 & -> & MU1 & WM1 & MI1 & FR1 & STK1) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HA LOW MU1 WM1). apply wclient_cons; [intros x Hx; left; ul| apply wclient_nil]. }
  assert (AM1 : forall m', munch (Wem L) m1 m' -> wmono bsegs m1 m' -> ART RT Σ m') by (am_tac AF ART1 LOW INs INb).
  open_DST ST. clear LAY0. tr_groupsA MU1.
  pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH1.

  pose proof (tsbA_send RT AF Σ L LAY INs INb s len (buf_ptrA L buf) last (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) (wz (ds_bi_buf s)) m1
                (wz (bv_unsigned sp + -80)) gp (wz TP_A) t0 t1 t2 y12 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 ra
                EMH1 (lo16_unsigned_wz _) MI1 (munch_refl _ _) (wmono_refl _ _) AM1 ltac:(lia) ltac:(lia)
                ltac:(intros C; unfold tsb_hP in RHP, ROOM; rewrite !(proj2 (Z.leb_gt _ _)) in ROOM by lia; lia) Rl) as W.
  to_cps RT AF W c1 Hc1' Σ MST. intros c2 Hc2. clear Hc1'.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (z5 & z6 & z7 & z11 & z12 & z13 & z15 & z16 & z17 & z28 & wbb & m2 & -> & MU2 & WM2 & MI2 & EM2 & LO2) & Hc2').
  clear Hc2 GA GD Gpend EMH1.
  pose proof (AM1 m2 MU2 WM2) as ART2.
  pose proof (stk_wmono' m1 m2 _ _ STK1 WM2) as STK2.

  assert (AMwu : forall m', munch (Wwu L (wz (bv_unsigned sp + -80))) m2 m' -> wmono bsegs m2 m' -> ART RT Σ m') by (am_tac AF ART2 LOW INs INb).
  pose proof (bi_windup_specA RT AF Σ L LAY INs INb s _ _ _ _ lo wbb (wz TS_WURET) (wz (bv_unsigned sp + -80)) gp (wz TP_A) z5 z6 z7 (wz len) (wz (buf_ptrA L buf))
                (wz (dl_As L)) z11 z12 z13 (wz (gsh (dl_As L + 5940))) z15 z16 z17 (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz (dl_As L)) (wz SHB) (wz 65535)
                s7 s8 s9 s10 s11 z28 t4 t5 t6 F fc m2
                EM2 MI2 (af_client_consts RT AF Σ m2 ART2) ltac:(rewrite EU; exact STK2) ltac:(rewrite EU; lia) ltac:(rewrite EU; ul) LOW AMwu LO2
                ltac:(unfold sbF_BV; destruct (Z.ltb_spec (16 - 3) (ds_bi_valid s)); lia)
                ltac:(unfold sbF_PD; destruct (Z.ltb_spec (16 - 3) (ds_bi_valid s)); lia)
                ltac:(rewrite EhP; lia) eq_refl) as W.
  to_cps RT AF W c2 Hc2' Σ MST. intros c3 Hc3. clear Hc2'.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m3 & -> & MU3 & WM3 & MI3 & STK3 & EM3) & Hc3').
  clear Hc3 EM2.
  replace (ret_pc (wz TS_WURET)) with (wz TS_WURET) in Hc3' by (symmetry; apply ret_pc_even; [unfold TS_WURET; lia| reflexivity]).
  rewrite EhA, EhP in EM3.
  pose proof (AMwu m3 MU3 WM3) as ART3.
  rewrite EU in MU3, STK3.
  assert (AM3 : forall m', munch (Wem L) m3 m' -> wmono bsegs m3 m' -> ART RT Σ m') by (am_tac AF ART3 LOW INs INb).
  set (A1 := tsb_hA s last) in *. set (P1 := tsb_hP s) in *.
  assert (LA1 : arr_len A1 = 65536) by (subst A1; rewrite tsb_hA_len; exact LNP).
  assert (LA2 : arr_len (tsb_lenA A1 P1 len) = 65536) by (unfold tsb_lenA; rewrite !arr_len_set; exact LA1).

  pose proof (tsbA_len RT AF Σ L LAY INs INb s len (buf_ptrA L buf) A1 P1 m3 (wz TS_WURET) (wz (bv_unsigned sp + -80)) gp (wz TP_A) u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17
                s7 s8 s9 s10 s11 u28 u29 u30 u31 F fc m3
                EM3 MI3 (munch_refl _ _) (wmono_refl _ _) AM3 Rlen2 ltac:(lia) ltac:(lia)) as W.
  to_cps RT AF W c3 Hc3' Σ MST. intros c4 Hc4. clear Hc3'.
  destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (v1 & v10 & v12 & v13 & v14 & v15 & m4 & -> & MU4 & WM4 & MI4 & EM4) & Hc4'). clear Hc4 EM3.
  pose proof (AM3 m4 MU4 WM4) as ART4.

  assert (SUBw : sub_fp (Wem L) (((bv_unsigned sp + -80) - 16, bv_unsigned sp + -80) :: Wem L)) by (intros xx Hxx; cbn [outside] in *; lia).
  pose proof (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUBw MU2) (munch_trans _ _ _ _ MU3 (munch_weaken _ _ _ _ SUBw MU4))) as MU14.
  pose proof (wmono_trans _ _ _ _ WM2 (wmono_trans _ _ _ _ WM3 WM4)) as WM14.
  pose proof (rw_cells_transport bsegs _ m1 m4 _ _ FR1 MU14 WM14 ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)) as FR4.
  pose proof (stk_wmono' m3 m4 _ _ STK3 WM4) as STK4.
  clear MU2 WM2 MU3 WM3 MU4 WM4 STK1 STK2 STK3 FR1 AMwu AM1 ART2 ART3 MI1 MI2 MI3.
  assert (AM4 : forall m', munch ((bv_unsigned sp - 80, bv_unsigned sp) :: Wem L) m4 m' -> wmono bsegs m4 m' -> ART RT Σ m') by (am_tac AF ART4 LOW INs INb).
  destruct (Z.eq_dec len 0) as [L0|L1].
  -
    rewrite L0 in Hc4'.
    pose proof (tsbA_nocopy RT AF Σ L LAY INs INb s (buf_ptrA L buf) lo (tsb_lenA A1 P1 len) (P1 + 1 + 1 + 1 + 1) m4 j ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  v1 u5 u6 u7 v10 v12 v13 v14 v15 u16 u17 u28 u29 u30 u31 F fc m4 EM4 MI4 (munch_refl _ _) (wmono_refl _ _) AM4 FR4 STK4 ltac:(lia) Bs ltac:(lia) TOP) as W.
    to_cps RT AF W c4 Hc4' Σ MST. intros c5 Hc5. clear Hc4'.
    destruct (ASTA_unpack RT Σ _ _ c5 Hc5) as (ms5 & (e5 & e6 & e7 & e10 & e11 & e12 & e13 & e14 & e15 & e16 & e17 & e28 & e29 & e30 & e31 & m5 & -> & MU5 & WM5 & MI5 & EM5 & STK5) & Hc5'). clear Hc5 EM4.
    apply Hk. exists Σ. split; [| unfold za_same; repeat split; lia].
    eapply ASTA_conseq; [exact Hc5'|]. intros ms <-. exists e10, m5.
    split; [unfold ret_stF; do 15 eexists; exists (mkFc fc FCZ); reflexivity|].
    split; [split; [exact (AM4 m5 MU5 WM5)| split; [exact MI5| split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM14 WM5))| exact STK5]]]|].
    split.
    { intros a Ha Ho. cbn [outside] in Ho. rewrite (MU5 a ltac:(clear - Ho GEO; cbn [outside] in *; lia)). rewrite (MU14 a ltac:(clear - Ho GEO; cbn [outside] in *; lia)). exact (MU1 a ltac:(clear - Ho GEO; cbn [outside] in *; lia)). }
    rewrite tr_stored_block_eq by lia. unfold tsb_tail. cbv zeta. fold A1 P1. rewrite L0. cbn [Z.eqb negb].
    rewrite L0 in EM5, LA2. destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EM5 eq_refl eq_refl) as (KA & KD & KP).
    assert (SUBa : sub_fp (((bv_unsigned sp + -80) - 16, bv_unsigned sp + -80) :: Wem L) ((bv_unsigned sp - 96, bv_unsigned sp) :: Wem L)) by (intros xx Hxx; cbn [outside] in *; lia).
    assert (SUBb : sub_fp ((bv_unsigned sp - 80, bv_unsigned sp) :: Wem L) ((bv_unsigned sp - 96, bv_unsigned sp) :: Wem L)) by (intros xx Hxx; cbn [outside] in *; lia).
    pose proof (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUBa MU14) (munch_weaken _ _ _ _ SUBb MU5)) as MU15.
    tr_groupsB MU15 GEO SEPsw SEPsp SEPsh SEPb SEPwb SEPpb SEPhb.
    constructor; [exact KA| exact GB| exact GC| exact KD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact KP| | exact LAY].
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; first [assumption| exact LA2].
  -
    destruct buf as [off|]; [| exfalso; exact (NZ L1 eq_refl)]. cbn [buf_ptrA fb_buf_ok] in *. destruct BOK as [Ro1 Ro2].
    pose proof (tsbA_tocopy RT AF Σ L LAY INs INb s len (dl_Aw L + off) (tsb_lenA A1 P1 len) (P1 + 1 + 1 + 1 + 1) m4 v1 (wz (bv_unsigned sp + -80)) gp (wz TP_A) u5 u6 u7 v10 v12 v13 v14 v15 u16 u17
                  s8 s9 s10 s11 u28 u29 u30 u31 F fc m4 EM4 MI4 (munch_refl _ _) (wmono_refl _ _) ltac:(am_tac AF ART4 LOW INs INb) ltac:(lia) ltac:(lia)) as W.
    to_cps RT AF W c4 Hc4' Σ MST. intros c5 Hc5. clear Hc4'.
    destruct (ASTA_unpack RT Σ _ _ c5 Hc5) as (ms5 & (e13 & e14 & ->) & Hc5'). clear Hc5.

    pose proof Gwin as Gw. tr_groupsB MU14 GEO SEPsw SEPsp SEPsh SEPb SEPwb SEPpb SEPhb. open_win Gw.
    pose proof (u8arr_sub_bytes bsegs _ (dl_Aw L) _ (Z.to_nat off) (Z.to_nat len) Gw ltac:(rewrite av8_length; lia)) as SRC.
    rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
    set (bs := map (Z_to_bv 8) (arr_slice (ds_window s) off len)) in *.
    assert (LBS : length bs = Z.to_nat len) by (subst bs; rewrite length_map; apply P.Z_dkit.arr_slice_length').
    assert (LBSz : Z.of_nat (length bs) = len) by (rewrite LBS; lia).
    pose proof EM4 as ((hA1 & hA2 & hA3 & hA4 & hA5 & GA4) & (hD0 & hD1 & hD2 & hD3 & hD4 & GD4) & Gp4 & LN4).
    destruct (u8arr_split3 bsegs _ (dl_Ab L) _ (Z.to_nat (P1 + 1 + 1 + 1 + 1)) (Z.to_nat len) Gp4 ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3).
    rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.

    eapply (cps_realizes bsegs _ _ T c5).
    { apply (MCPY Σ PMc (wz TS_TAIL) (wz (bv_unsigned sp + -80)) gp (wz TP_A) u5 u6 u7 (wz len) (wz (dl_Aw L + off)) (wz (dl_Ab L + (P1 + 1 + 1 + 1 + 1))) (wz (dl_Aw L + off)) (wz len)
               e13 e14 v15 u16 u17 (wz (dl_As L + 40)) (wz (dl_As L + 16)) (wz (dl_As L)) (wz SHB) (wz 65535) (wz (gsh (dl_As L + 40)))
               s8 s9 s10 s11 u28 u29 u30 u31 F fc m4 (dl_Ab L + (P1 + 1 + 1 + 1 + 1)) (dl_Aw L + off) bs lo FDO MST eq_refl eq_refl);
        [rewrite LBSz; reflexivity| lia| lia| rewrite LBSz; lia| exact SRC| | | pose proof SEPwb as GS; unfold tso_hideP in GS; rewrite LBSz; lia| exact ART4| exact MI4|].
      - rewrite LBSz. split; [intros _; split| left; lia].
        + apply (acc_sub bsegs m4 (dl_Aw L) 65536); [exact (proj2 (af_acc_live RT AF Σ m4 _ _ ART4 INw))| lia| lia].
        + left. exists (dl_Aw L), 65536. split; [exact INw| lia].
      - rewrite LBSz. unfold checked_dst. rewrite EU. split; [intros _; split| split].
        + apply (acc_sub bsegs m4 (dl_Ab L) 65536); [exact (proj2 (af_acc_live RT AF Σ m4 _ _ ART4 INb))| lia| lia].
        + left. exists (dl_Ab L), 65536. split; [exact INb| lia].
        + intros i Hi. right; right; left. apply (in_live_of _ _ _ _ INb). lia.
        + apply (wr_at_sub m4 (dl_Ab L) 65536); [| lia| lia| lia]. pose proof (proj2 Gp4) as WR. rewrite av8_length, Z2Nat.id in WR by lia. exact WR.
      - unfold call_ok. rewrite EU. split; [exact STK4|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - AL LO96. Z.div_mod_to_equations. lia. }
    { exact Hc5'. }
    clear Hc5'. intros c6 Hc6. unfold icpt_post in Hc6.
    destruct (ASTA_unpack RT Σ _ _ c6 Hc6) as (ms6 & (m6 & RS6 & (ART6 & MI6 & WM6 & STK6) & PRES6 & BY6) & Hc6'). clear Hc6.
    rewrite EU in STK6, PRES6. rewrite LBSz in PRES6.
    (* the interceptor contract returns RT_iface.ret_st: the caller's exact fcsr (fc), 14 words and F' *)
    destruct RS6 as (w0 & w1 & w2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & w3 & w4 & w5 & w6 & F6 & ->).
    replace (ret_pc (wz TS_TAIL)) with (wz TS_TAIL) in Hc6' by (symmetry; apply ret_pc_even; [unfold TS_TAIL; lia| reflexivity]).

    assert (AGR : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp + -80) x /\ ~ (dl_Ab L + (P1 + 1 + 1 + 1 + 1) <= x < dl_Ab L + (P1 + 1 + 1 + 1 + 1) + len)) ->
                   0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m4 m6).
    { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp + -80) x /\ ~ (dl_Ab L + (P1 + 1 + 1 + 1 + 1) <= x < dl_Ab L + (P1 + 1 + 1 + 1 + 1) + len)) m4 m6);
        [intros a (H1 & H2); exact (PRES6 a H1 H2)| exact Hl| exact Hh| exact H]. }
    apply (rw_cells_agree bsegs m4 m6) in FR4; [| cbn [cells_size csize Nat.add]; apply AGR; [intros x Hx; split; [left; ul| ul]| ul| ul]].
    apply (rw_cells_agree bsegs m4 m6) in GA4; [| agr_chunk AGR INs SEPb].
    apply (rw_cells_agree bsegs m4 m6) in GD4; [| agr_chunk AGR INs SEPb].
    apply (dsB_agree haI bsegs m4 m6 L s) in GB; [| agr_chunk AGR INs SEPb].
    apply (dsC_agree bsegs m4 m6 L s) in GC; [| agr_chunk AGR INs SEPb].
    apply (dlt_agree bsegs m4 m6 L s) in Glt; [| agr_chunk AGR INs SEPb].
    apply (ddt_agree bsegs m4 m6 L s) in Gdt; [| agr_chunk AGR INs SEPb].
    apply (dbt_agree bsegs m4 m6 L s) in Gbt; [| agr_chunk AGR INs SEPb].
    apply (dblc_agree bsegs m4 m6 L s) in Gblc; [| agr_chunk AGR INs SEPb].
    apply (dheap_agree bsegs m4 m6 L s) in Gheap; [| agr_chunk AGR INs SEPb].
    apply (ddep_agree bsegs m4 m6 L s) in Gdep; [| agr_chunk AGR INs SEPb].
    apply (dwin_agree bsegs m4 m6 L s) in Gwin; [| agr_chunk AGR INw SEPwb].
    apply (dprev_agree bsegs m4 m6 L s) in Gprev; [| agr_chunk AGR INp SEPpb].
    apply (dhead_agree bsegs m4 m6 L s) in Ghead; [| agr_chunk AGR INh SEPhb].
    apply (u8arr_agree bsegs m4 m6) in O1; [| rewrite length_firstn, av8_length; agr_chunk AGR INb SEPb].
    apply (u8arr_agree bsegs m4 m6) in O3; [| rewrite length_skipn, av8_length; agr_chunk AGR INb SEPb].

    assert (O2' : rw_cells bsegs m6 (dl_Ab L + (P1 + 1 + 1 + 1 + 1)) [CB (Z.to_nat len) bs]).
    { split; [split; [cbn; split; [exact LBS| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact BY6]|].
      replace (Z.of_nat (cells_size [CB (Z.to_nat len) bs])) with len by (cbn [cells_size csize]; lia). apply (wr_at_wmono' m4 m6); [| exact WM6].
      destruct O2 as [_ W2]. revert W2. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact (fun W2 => W2). }
    assert (LF1 : length (firstn (Z.to_nat (P1 + 1 + 1 + 1 + 1)) (av8 (tsb_lenA A1 P1 len) 65536)) = Z.to_nat (P1 + 1 + 1 + 1 + 1)) by (rewrite length_firstn, av8_length; lia).
    assert (O2'' : rw_cells bsegs m6 (dl_Ab L + Z.of_nat (Z.to_nat (P1 + 1 + 1 + 1 + 1))) [CB (Z.to_nat len) bs]) by (rewrite Z2Nat.id by lia; exact O2').
    assert (O3' : u8arr bsegs m6 (dl_Ab L + Z.of_nat (Z.to_nat (P1 + 1 + 1 + 1 + 1)) + Z.of_nat (Z.to_nat len)) (skipn (Z.to_nat (P1 + 1 + 1 + 1 + 1) + Z.to_nat len) (av8 (tsb_lenA A1 P1 len) 65536)))
      by (rewrite !Z2Nat.id by lia; exact O3).
    pose proof (u8arr_join3k bsegs m6 (dl_Ab L) _ bs _ _ _ LF1 O1 O2'' O3') as Gp6. clear O1 O2' O2'' O3 O3' LF1.
    subst bs. rewrite (P.Z_tr_kit.av8_blit' (tsb_lenA A1 P1 len) (ds_window s) 65536 (P1 + 1 + 1 + 1 + 1) off len) in Gp6 by lia.
    assert (EM6 : EM m6 L s (arr_blit (tsb_lenA A1 P1 len) (P1 + 1 + 1 + 1 + 1) (ds_window s) off len) (P1 + 1 + 1 + 1 + 1) (wz 0) (wz 0)).
    { split; [exists hA1, hA2, hA3, hA4, hA5; exact GA4|]. split; [exists hD0, hD1, hD2, hD3, hD4; exact GD4|]. split; [exact Gp6| rewrite arr_len_blit; exact LA2]. }
    assert (AM6 : forall m', munch ((bv_unsigned sp - 80, bv_unsigned sp) :: Wem L) m6 m' -> wmono bsegs m6 m' -> ART RT Σ m') by (am_tac AF ART6 LOW INs INb).

    pose proof (tsbA_tail RT AF Σ L LAY INs INb s len lo _ _ m6 j ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz TS_TAIL) w0 w1 w2 (wz (dl_Aw L + off))
                  (wz (dl_Ab L + (P1 + 1 + 1 + 1 + 1))) q1 q2 q3 q4 q5 q6 q7 (wz (dl_As L + 16)) (wz (dl_As L)) (wz SHB) (wz 65535) w3 w4 w5 w6 F6 fc m6
                  EM6 MI6 (munch_refl _ _) (wmono_refl _ _) AM6 FR4 STK6 ltac:(lia) ltac:(lia) ltac:(lia) Bs ltac:(lia) TOP) as W.
    to_cps RT AF W c6 Hc6' Σ MST. intros c7 Hc7. clear Hc6'.
    destruct (ASTA_unpack RT Σ _ _ c7 Hc7) as (ms7 & (e5 & e6 & e7 & e10 & e11 & e12 & f13 & f14 & e15 & e16 & e17 & e28 & e29 & e30 & e31 & m7 & -> & MU7 & WM7 & MI7 & EM7 & STK7) & Hc7'). clear Hc7 EM6.
    apply Hk. exists Σ. split; [| unfold za_same; repeat split; lia].
    eapply ASTA_conseq; [exact Hc7'|]. intros ms <-. exists e10, m7.
    split; [unfold ret_stF; do 15 eexists; exists (mkFc fc FCZ); reflexivity|].
    split; [split; [exact (AM6 m7 MU7 WM7)| split; [exact MI7| split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM14 (wmono_trans _ _ _ _ WM6 WM7)))| exact STK7]]]|].
    split.
    { intros a Ha Ho. cbn [outside] in Ho. rewrite (MU7 a ltac:(clear - Ho GEO; cbn [outside] in *; lia)).
      rewrite (PRES6 a); [| apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)); [exact Ha| auto| auto| clear - GEO EU; lia]| clear - Ho GEO RHP RPD ROOM Rlen2; lia].
      rewrite (MU14 a ltac:(clear - Ho GEO; cbn [outside] in *; lia)). exact (MU1 a ltac:(clear - Ho GEO; cbn [outside] in *; lia)). }
    rewrite tr_stored_block_eq by lia. unfold tsb_tail. cbv zeta. fold A1 P1. replace (negb (len =? 0)) with true by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact L1).
    destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EM7 eq_refl eq_refl) as (KA & KD & KP).
    tr_groupsB MU7 GEO SEPsw SEPsp SEPsh SEPb SEPwb SEPpb SEPhb.
    constructor; [exact KA| exact GB| exact GC| exact KD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact KP| | exact LAY].
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; first [assumption| rewrite arr_len_blit; exact LA2].
Qed.
End TSBP.
