(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 _tr_stored_block part 2 at 1.4: part 1's new binders (x14 after bi_windup), the swapped t1 / t2 roles at the memcpy call, the 5-junk eD cells; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trstoA2.v md5                                  *)
(* w5a-carry (            ): A/Z_trstoA2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 1bfd931d5a5a33d2b322c61d33d0570e *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_tr_kit Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trfbA_asm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trstoA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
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

Section TSBP.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.

Local Ltac ul := unfold ZA_TSB_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.
Local Ltac agr_chunk AGR IN := cbn [cells_size csize Nat.add eA_cells eD_cells]; apply AGR; [intros x Hx; split; [right; right; left; apply (in_live_of _ _ _ _ IN); lia| lia]| ul| ul].

Theorem tr_stored_block_proofA : tr_stored_block_cpsA RT.
Proof using AF MCPY.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG s buf len last lo.
  intros FDO MST ETP -> -> -> -> ST ENV LOR BI ROOM NZ BOK Rlen Rl. intros T c Hc Hk. subst tp.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ (bv_unsigned sp) lo ENV) as (LOS & BS & Bs & Bw & Bp & Bh & Bb & SPH).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY. pose proof (stg_lens _ _ _ _ _ _ _ _ _ ST) as LENS. pose proof (lnag_pend _ LENS) as LNP.
  pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [GRw0 GRh0 GRl0 GRwa0 GRha0 GRla0].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  assert (INw : In (dl_Aw L, 2 * wsG) (rt_live RT Σ)) by (apply LV; do 3 right; left; reflexivity).
  assert (INp : In (dl_Ap L, 2 * wsG) (rt_live RT Σ)) by (apply LV; do 2 right; left; reflexivity).
  assert (INh : In (dl_Ah L, 2 * hsG) (rt_live RT Σ)) by (apply LV; right; left; reflexivity).
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. pose proof (lag_wb _ _ _ _ _ LAY) as SEPwb. pose proof (lag_sw _ _ _ _ _ LAY) as SEPsw. unfold apart in SEPb, SEPwb, SEPsw.
  pose proof (lag_pb _ _ _ _ _ LAY) as SEPpb. pose proof (lag_hb _ _ _ _ _ LAY) as SEPhb. unfold apart in SEPpb, SEPhb.
  pose proof BI as (RBV & RBB & RPD).
  assert (Rlen2 : 0 <= len <= 65536).
  { destruct buf as [off|]; [cbn [fb_buf_okG] in BOK; lia|]. destruct (Z.eq_dec len 0); [lia| exfalso; exact (NZ n eq_refl)]. }
  rewrite tr_stored_block_eq in ROOM by lia. rewrite tsb_tail_pending in ROOM. pose proof (tsb_hP_range s) as RHP.
  assert (LO32 : lo + 32 <= bv_unsigned sp) by ul.
  assert (EU : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; ul).

  pose proof (tsbA_pro RT AF Σ L LAY INs INb len (buf_ptrA L buf) last lo ra sp gp (wz TP_A) t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                MI (af_client_consts RT AF Σ m HA) HA LOW STK LO32 TOP) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (y5 & y7 & y9 & y14 & y16 & m1 & -> & MU1 & WM1 & MI1 & FR1 & STK1) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HA LOW MU1 WM1). apply wclient_cons; [intros x Hx; left; ul| apply wclient_nil]. }
  assert (AM1 : forall m', munch (Wem L lbG) m1 m' -> wmono asegs m1 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m1 m' _ lo ART1 LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INb); lia| apply wclient_nil]. }
  open_DSTAGs ST. clear LAY0. tr_groupsAGs MU1.
  pose proof (@EM_of_groups wsG hsG lbG _ _ _ GA GD Gpend ltac:(geo_facts; lia)) as EMH1.

  pose proof (tsbA_head (ALLOC := ALLOC) RT AF Σ L LAY INs INb s len (buf_ptrA L buf) last m1 ra (wz (bv_unsigned sp +
    -32)) gp (wz TP_A) y5 y7 y9 y14 y16 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
                EMH1 MI1 (munch_refl _ _) (wmono_refl _ _) AM1 BI ltac:(lia) Rl) as W.
  to_cps RT AF W c1 Hc1' Σ MST. intros c2 Hc2. clear Hc1'.
  destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (z13 & z14 & z16 & z28 & z29 & z30 & m2 & -> & MU2 & WM2 & MI2 & EM2) & Hc2'). clear Hc2 GA GD Gpend EMH1.

  pose proof (tsbA_len (ALLOC := ALLOC) RT AF Σ L LAY INs INb s len (buf_ptrA L buf) (tsb_hA s last) (tsb_hP s) m1 ra
    (wz (bv_unsigned sp + -32)) gp (wz TP_A) z13 z14 z16 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 t6 F fc m2
                EM2 MI2 MU2 WM2 AM1 Rlen2 ltac:(lia) ltac:(lia)) as W.
  to_cps RT AF W c2 Hc2' Σ MST. intros c3 Hc3. clear Hc2'.
  destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (v12 & v14 & v15 & v16 & v28 & v29 & v30 & m3 & -> & MU3 & WM3 & MI3 & EM3) & Hc3'). clear Hc3 EM2.
  pose proof (rw_cells_transport asegs _ m1 m3 _ _ FR1 MU3 WM3 ltac:(cbn [cells_size csize Nat.add disjoint_from]; lia)) as FR3.
  pose proof (stk_wmono' m1 m3 _ _ STK1 WM3) as STK3.
  assert (SUBw : sub_fp (Wem L lbG) ((bv_unsigned sp - 32, bv_unsigned sp) :: Wem L lbG)) by (intros xx Hxx; cbn [outside] in *; lia).
  assert (AM1' : forall m', munch ((bv_unsigned sp - 32, bv_unsigned sp) :: Wem L lbG) m1 m' -> wmono asegs m1 m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m1 m' _ lo ART1 LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; ul|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INb); lia| apply wclient_nil]. }
  set (A1 := tsb_hA s last) in *. set (P1 := tsb_hP s) in *.
  assert (LA1 : arr_len A1 = 4 * lbG) by (subst A1; rewrite tsb_hA_len, LNP; geo_facts; lia).
  assert (LA2 : arr_len (tsb_lenA A1 P1 len) = 4 * lbG) by (unfold tsb_lenA; rewrite !arr_len_set; exact LA1).
  destruct (Z.eq_dec len 0) as [L0|L1].
  -
    rewrite L0 in Hc3'.
    pose proof (tsbA_nocopy (ALLOC := ALLOC) RT AF Σ L LAY INs INb s (buf_ptrA L buf) lo (tsb_lenA A1 P1 len) (P1 + 1 +
      1 + 1 + 1) m1 ra sp gp (wz TP_A) s0 s1 s2 ra v12 v14 v15 v16
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 t6 F fc m3 EM3 MI3 (munch_weaken _ _ _ _ SUBw MU3) WM3 AM1' FR3 STK3 ltac:(lia) Bs LO32 TOP) as W.
    to_cps RT AF W c3 Hc3' Σ MST. intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m4 & -> & MU4 & WM4 & MI4 & EM4 & STK4) & Hc4'). clear Hc4 EM3.
    apply Hk. exists Σ. split; [| unfold za_same; repeat split; first [exact (fun _ h => h) | lia]].
    eapply ASTA_conseq; [exact Hc4'|]. intros ms <-. exists u10, m4.
    split; [unfold ret_stF; do 16 eexists; reflexivity|].
    split; [split; [exact (AM1' m4 MU4 WM4)| split; [exact MI4| split; [exact (wmono_trans _ _ _ _ WM1 WM4)| exact STK4]]]|].
    split.
    { intros a Ha Ho. cbn [outside] in Ho. rewrite (MU4 a ltac:(cbn [outside]; lia)). exact (MU1 a ltac:(cbn [outside]; lia)). }
    rewrite tr_stored_block_eq by lia. unfold tsb_tail. cbv zeta. fold A1 P1. rewrite L0. cbn [Z.eqb negb].
    rewrite L0 in EM4, LA2. destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EM4 eq_refl eq_refl) as (KA & KD & KP).
    tr_groupsAGs MU4.
    constructor; [exact KA| exact GB| exact GC| exact KD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact KP| | exact LAY| assumption| assumption].
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; first [assumption| exact LA2| (rewrite LA2; geo_facts; lia)].
  -
    destruct buf as [off|]; [| exfalso; exact (NZ L1 eq_refl)]. cbn [buf_ptrA fb_buf_okG] in *. destruct BOK as [Ro1 Ro2].
    pose proof (tsbA_tocopy (ALLOC := ALLOC) RT AF Σ L LAY INs INb s len (dl_Aw L + off) (tsb_lenA A1 P1 len) (P1 + 1 +
      1 + 1 + 1) m1 ra (wz (bv_unsigned sp + -32)) gp (wz TP_A) v12 v14 v15 v16
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 v28 v29 v30 t6 F fc m3 EM3 MI3 MU3 WM3 AM1 ltac:(lia) ltac:(lia)) as W.
    to_cps RT AF W c3 Hc3' Σ MST. intros c4 Hc4. clear Hc3'.
    destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (u13 & u14 & u15 & u16 & u28 & u29 & u30 & ->) & Hc4'). clear Hc4.

    pose proof Gwin as Gw. tr_groupsAGs MU3. open_winGs Gw.
    pose proof (u8arr_sub_bytes asegs _ (dl_Aw L) _ (Z.to_nat off) (Z.to_nat len) Gw ltac:(rewrite av8_length; lia)) as SRC.
    rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
    set (bs := map (Z_to_bv 8) (arr_slice (ds_window s) off len)) in *.
    assert (LBS : length bs = Z.to_nat len) by (subst bs; rewrite length_map; apply P.Z_dkit.arr_slice_length').
    assert (LBSz : Z.of_nat (length bs) = len) by (rewrite LBS; lia).
    pose proof EM3 as ((hA1 & hA2 & hA3 & hA4 & hA5 & GA3) & (hD0 & hD1 & hD2 & hD3 & hD4 & GD3) & Gp3 & LN3).
    destruct (u8arr_split3 asegs _ (dl_Ab L) _ (Z.to_nat (P1 + 1 + 1 + 1 + 1)) (Z.to_nat len) Gp3 ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3).
    rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
    pose proof (ART_of_munch RT AF Σ m1 m3 _ lo ART1 LOW MU3 WM3 ltac:(
      apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|];
      apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|];
      apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INb); lia| apply wclient_nil])) as ART3.

    eapply (cps_realizes asegs _ _ T c4).
    { apply (MCPY Σ PMc (wz (symaddr (Symbols.Asan.s__tr_stored_block + 0x378)%Z)) (wz (bv_unsigned sp + -32)) gp (wz TP_A) (wz 65535) (wz (Z.shiftr (dl_As L + 5936) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5940) 3 + SHB))
               (wz len) (wz (dl_As L + 40)) (wz (dl_Ab L + (P1 + 1 + 1 + 1 + 1))) (wz (dl_Aw L + off)) (wz len) u13 u14 u15 u16 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB))
               s3 s4 s5 s6 s7 s8 s9 s10 s11 u28 u29 u30 t6 F fc m3 (dl_Ab L + (P1 + 1 + 1 + 1 + 1)) (dl_Aw L + off) bs lo FDO MST eq_refl eq_refl);
        [rewrite LBSz; reflexivity| lia| lia| rewrite LBSz; lia| exact SRC| | | rewrite LBSz; lia| exact ART3| exact MI3|].
      - rewrite LBSz. split; [intros _; split| left; lia].
        + apply (acc_sub asegs m3 (dl_Aw L) (2 * wsG)); [exact (proj2 (af_acc_live RT AF Σ m3 _ _ ART3 INw))| lia| lia].
        + left. exists (dl_Aw L), (2 * wsG). split; [exact INw| lia].
      - rewrite LBSz. unfold checked_dst. rewrite EU. split; [intros _; split| split].
        + apply (acc_sub asegs m3 (dl_Ab L) (4 * lbG)); [exact (proj2 (af_acc_live RT AF Σ m3 _ _ ART3 INb))| lia| lia].
        + left. exists (dl_Ab L), (4 * lbG). split; [exact INb| lia].
        + intros i Hi. right; right; left. apply (in_live_of _ _ _ _ INb). lia.
        + apply (wr_at_sub m3 (dl_Ab L) (4 * lbG)); [| lia| lia| lia]. pose proof (proj2 Gp3) as WR. rewrite av8_length, Z2Nat.id in WR by lia. exact WR.
      - unfold call_ok. rewrite EU. split; [exact STK3|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - AL LO32. Z.div_mod_to_equations. lia. }
    { exact Hc4'. }
    clear Hc4'. intros c5 Hc5. unfold icpt_post in Hc5.
    destruct (ASTA_unpack RT Σ _ _ c5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & STK5) & PRES5 & BY5) & Hc5'). clear Hc5.
    rewrite EU in STK5, PRES5. rewrite LBSz in PRES5.
    destruct RS5 as (w0 & w1 & w2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & w3 & w4 & w5 & w6 & F5 & ->).
    replace (ret_pc (wz (symaddr (Symbols.Asan.s__tr_stored_block + 0x378)%Z))) with (wz (symaddr (Symbols.Asan.s__tr_stored_block + 0x378)%Z)) in Hc5' by (symmetry; apply ret_pc_even; [lia| reflexivity]).

    assert (AGR : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp + -32) x /\ ~ (dl_Ab L + (P1 + 1 + 1 + 1 + 1) <= x < dl_Ab L + (P1 + 1 + 1 + 1 + 1) + len)) ->
                   0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m3 m5).
    { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp + -32) x /\ ~ (dl_Ab L + (P1 + 1 + 1 + 1 + 1) <= x < dl_Ab L + (P1 + 1 + 1 + 1 + 1) + len)) m3 m5);
        [intros a (H1 & H2); exact (PRES5 a H1 H2)| exact Hl| exact Hh| exact H]. }
    apply (rw_cells_agree asegs m3 m5) in FR3; [| cbn [cells_size csize Nat.add]; apply AGR; [intros x Hx; split; [left; ul| ul]| ul| ul]].
    apply (rw_cells_agree asegs m3 m5) in GA3; [| agr_chunk AGR INs].
    apply (rw_cells_agree asegs m3 m5) in GD3; [| agr_chunk AGR INs].
    apply (dsB_agree haG asegs m3 m5 L s) in GB; [| agr_chunk AGR INs].
    apply (dsC_agree asegs m3 m5 L s) in GC; [| agr_chunk AGR INs].
    apply (dlt_agree asegs m3 m5 L s) in Glt; [| agr_chunk AGR INs].
    apply (ddt_agree asegs m3 m5 L s) in Gdt; [| agr_chunk AGR INs].
    apply (dbt_agree asegs m3 m5 L s) in Gbt; [| agr_chunk AGR INs].
    apply (dblc_agree asegs m3 m5 L s) in Gblc; [| agr_chunk AGR INs].
    apply (dheap_agree asegs m3 m5 L s) in Gheap; [| agr_chunk AGR INs].
    apply (ddep_agree asegs m3 m5 L s) in Gdep; [| agr_chunk AGR INs].
    apply (dwinGs_agree asegs m3 m5 L s) in Gwin; [| agr_chunk AGR INw| first [lia | geo_facts; lia]].
    apply (dprevGs_agree asegs m3 m5 L s) in Gprev; [| agr_chunk AGR INp| first [lia | geo_facts; lia]].
    apply (dheadGs_agree asegs m3 m5 L s) in Ghead; [| agr_chunk AGR INh| first [lia | geo_facts; lia]].
    apply (u8arr_agree asegs m3 m5) in O1; [| rewrite length_firstn, av8_length; agr_chunk AGR INb].
    apply (u8arr_agree asegs m3 m5) in O3; [| rewrite length_skipn, av8_length; agr_chunk AGR INb].

    assert (O2' : rw_cells asegs m5 (dl_Ab L + (P1 + 1 + 1 + 1 + 1)) [CB (Z.to_nat len) bs]).
    { split; [split; [cbn; split; [exact LBS| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact BY5]|].
      replace (Z.of_nat (cells_size [CB (Z.to_nat len) bs])) with len by (cbn [cells_size csize]; lia). apply (wr_at_wmono' m3 m5); [| exact WM5].
      destruct O2 as [_ W2]. revert W2. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact (fun W2 => W2). }
    assert (LF1 : length (firstn (Z.to_nat (P1 + 1 + 1 + 1 + 1)) (av8 (tsb_lenA A1 P1 len) (4 * lbG))) = Z.to_nat (P1 + 1 + 1 + 1 + 1)) by (rewrite length_firstn, av8_length; lia).
    assert (O2'' : rw_cells asegs m5 (dl_Ab L + Z.of_nat (Z.to_nat (P1 + 1 + 1 + 1 + 1))) [CB (Z.to_nat len) bs]) by (rewrite Z2Nat.id by lia; exact O2').
    assert (O3' : u8arr asegs m5 (dl_Ab L + Z.of_nat (Z.to_nat (P1 + 1 + 1 + 1 + 1)) + Z.of_nat (Z.to_nat len)) (skipn (Z.to_nat (P1 + 1 + 1 + 1 + 1) + Z.to_nat len) (av8 (tsb_lenA A1 P1 len) (4 * lbG))))
      by (rewrite !Z2Nat.id by lia; exact O3).
    pose proof (u8arr_join3k asegs m5 (dl_Ab L) _ bs _ _ _ LF1 O1 O2'' O3') as Gp5. clear O1 O2' O2'' O3 O3' LF1.
    subst bs. rewrite (P.Z_tr_kit.av8_blit' (tsb_lenA A1 P1 len) (ds_window s) (4 * lbG) (P1 + 1 + 1 + 1 + 1) off len) in Gp5 by lia.
    assert (EM5 : EM m5 L wsG hsG lbG s (arr_blit (tsb_lenA A1 P1 len) (P1 + 1 + 1 + 1 + 1) (ds_window s) off len) (P1 + 1 + 1 + 1 + 1) (wz 0) (wz 0)).
    { split; [exists hA1, hA2, hA3, hA4, hA5; exact GA3|]. split; [exists hD0, hD1, hD2, hD3, hD4; exact GD3|]. split; [exact Gp5| rewrite arr_len_blit; exact LA2]. }
    assert (AM5 : forall m', munch ((bv_unsigned sp - 32, bv_unsigned sp) :: Wem L lbG) m5 m' -> wmono asegs m5 m' -> ART RT Σ m').
    { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m5 m' _ lo ART5 LOW MU' WM').
      apply wclient_cons; [intros x Hx; left; ul|].
      apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
      apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
      apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INb); lia| apply wclient_nil]. }

    pose proof (tsbA_tail (ALLOC := ALLOC) RT AF Σ L LAY INs INb s len lo _ _ m5 ra sp gp (wz TP_A) s0 s1 s2 (wz
      (symaddr (Symbols.Asan.s__tr_stored_block + 0x378)%Z)) w0 w1 w2 (wz len) (wz (dl_Ab L + (P1 + 1 + 1 + 1 + 1))) q1
      q2 q3 q4 q5 q6 q7
                  s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F5 fc m5 EM5 MI5 (munch_refl _ _) (wmono_refl _ _) AM5 FR3 STK5 ltac:(lia) ltac:(lia) ltac:(lia) Bs LO32 TOP) as W.
    to_cps RT AF W c5 Hc5' Σ MST. intros c6 Hc6. clear Hc5'.
    destruct (ASTA_unpack RT Σ _ _ c6 Hc6) as (ms6 & (u5 & u6 & u7 & u10 & u11 & u12 & e13 & e14 & e15 & e16 & u17 & e28 & e29 & e30 & u31 & m6 & -> & MU6 & WM6 & MI6 & EM6 & STK6) & Hc6'). clear Hc6 EM5.
    apply Hk. exists Σ. split; [| unfold za_same; repeat split; first [exact (fun _ h => h) | lia]].
    eapply ASTA_conseq; [exact Hc6'|]. intros ms <-. exists u10, m6.
    split; [unfold ret_stF; do 16 eexists; reflexivity|].
    split; [split; [exact (AM5 m6 MU6 WM6)| split; [exact MI6| split; [exact (wmono_trans _ _ _ _ WM1 (wmono_trans _ _ _ _ WM3 (wmono_trans _ _ _ _ WM5 WM6)))| exact STK6]]]|].
    split.
    { intros a Ha Ho. cbn [outside] in Ho. rewrite (MU6 a ltac:(cbn [outside]; lia)).
      rewrite (PRES5 a); [| apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)); [exact Ha| auto| auto| lia]| lia].
      rewrite (MU3 a ltac:(cbn [outside]; lia)). exact (MU1 a ltac:(cbn [outside]; lia)). }
    rewrite tr_stored_block_eq by lia. unfold tsb_tail. cbv zeta. fold A1 P1. replace (negb (len =? 0)) with true by (symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact L1).
    destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EM6 eq_refl eq_refl) as (KA & KD & KP).
    tr_groupsAGs MU6.
    constructor; [exact KA| exact GB| exact GC| exact KD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact KP| | exact LAY| assumption| assumption].
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13]. constructor; unfold upd4; dsred; first [assumption| rewrite arr_len_blit; exact LA2| (rewrite arr_len_blit, LA2; geo_facts; lia)].
Qed.
End TSBP.
