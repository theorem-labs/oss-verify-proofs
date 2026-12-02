(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Z_infl_a_dist.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_bkit ZA_kit Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_a_matchA Z_infl_a_distextA Z_infl_a_dist1A Z_infl_a_distA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_infl_fastA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.

Local Ltac lia ::= gi_lia_tuned.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.islia ::= gi_islia.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_with XO f ::= gi_isep_with XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_defsA.isep_win XO f ::= gi_isep_win XO f.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A.ZG_dkit.cell_eq ::= gi_cell_eq.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B.Z_infl_c_kitA.ma_close_common RT AF X Σ m m1 MU WM XO HS HA il ft ::= ma_close_commonF RT AF X Σ m m1 MU WM XO HS HA il ft.
Definition PC_LENEXT_NB : Z := 0x9f288.
Definition PC_LENEXT_OFF : Z := 0xa2850.
Definition PC_LENEXT_P : Z := 0x9f2f0.
Definition PC_LENEXT_J : Z := 0xa0d64.
Definition PC_LENEXT_W : Z := 0xa2858.

Section A_LENEXT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition LXE (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  hhome X r q /\ h13 q = wz (is_extra s).
Definition LXO (X : ictx) (r : iregs) (q : iscrh) : Prop := hhome X r q.

Definition LXQ (X : ictx) (s : inflate_state) (r : iregs) (r1 : iregs) (q : iscrh) : Prop :=
  h14 q = wz (il_NI (ix_L X) + ir_next r1) /\ h12 q = wz (ir_have r1) /\ h15 q = wz (ir_bits r1) /\ h23 q = wz (ir_hold r1)
  /\ h13 q = wz (is_extra s) /\ h1 q = wz (ix_Fr X).

Definition LXW (X : ictx) (r0 rt : iregs) (q : iscrh) : Prop :=
  h14 q = wz (il_NI (ix_L X) + ir_next rt) /\ h12 q = wz (ir_have rt) /\ h5 q = wz (ir_bits rt) /\ h23 q = wz (ir_hold rt)
  /\ h15 q = wz (il_As (ix_L X) + 8) /\ h1 q = wz (ix_Fr X).

Lemma lenextA_was : forall X s1 c r0 rt Σ q ms,
  ILOOPk RT X (mkW s1 c r0) Σ PC_LENEXT_W q ms -> LXW X r0 rt q -> ix_ok X -> IΣ RT X Σ -> (is_window_blk s1 <> None -> ix_hasw X = true) ->
  ir_in rt = ir_in r0 -> ir_out rt = ir_out r0 -> ir_ret rt = ir_ret r0 -> ir_put rt = ir_put r0 -> ir_left rt = ir_left r0 -> 0 <= ir_next rt ->
  0 <= is_length s1 < 2^31 -> 0 <= ir_put r0 <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (lx_fin s1) c rt) Σ PC_DIST q' ms' /\ hhome X rt q') ms.
Proof.
  intros X s1 c r0 rt Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS Pwin EI EO ER EP EL RN RLEN RPUT. unfold LXW in HQ. hred_in HQ. destruct HQ as (E14 & E12 & E5 & E23 & E15 & E1). subst x14 x12 x5 x23 x15 x1.
  iarm_openk HL. hred.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LENEXT_W.

  zs. zs. zs. zs. zs. if_true. zs. zs. zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.

  zs. zs. zs. if_true. zs. zs. zs. clear XOS XSEP. zs. zs.
  unfold hide in Pwin.
  apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold hhome; hred; repeat split; ireg. }
  unfold lx_fin, iset_mode, iset_was. ired. rewrite <- EI, <- EO, <- ER, <- EL in FRM. rewrite <- EP in FRM, OUT, LOB. gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. ma_close_imem RT AF m c.
Qed.

Lemma lenextA_fin : forall X s c r r1 Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LENEXT_J q ms -> LXQ X s r r1 q ->
  ix_ok X -> IΣ RT X Σ -> PATI X (mkW s c r) ->
  ir_in r1 = ir_in r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_put r1 = ir_put r -> ir_left r1 = ir_left r ->
  1 <= is_extra s <= 15 -> 1 <= is_length s < 2^16 -> is_extra s <= ir_bits r1 <= 63 -> 0 <= ir_hold r1 < 2^64 ->
  0 <= ir_have r1 < 2^32 -> 0 <= ir_next r1 -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (lx_fin (lx_s s (ir_hold r1))) c (ddrop r1 (is_extra s))) Σ PC_DIST q' ms'
                        /\ hhome X (ddrop r1 (is_extra s)) q') ms.
Proof.
  intros X s c r r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP
         EI EO ER EP EL REX RLEN RB1 RH1 RHV1 RN1 RPUT.
  unfold LXQ in HQ. hred_in HQ. destruct HQ as (E14 & E12 & E15 & E23 & E13 & E1).
  subst x14 x12 x15 x23 x13 x1.
  iarm_openk HL. hred.
  pose proof HP as (_ & _ & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_back s)) as RBK. pose proof (sx32_wz_u (is_back s)) as EBK. set (bk := bv_swrap 32 (is_back s)) in *.
  zhide. unfold PC_LENEXT_J.

  zs. zs. br_true.
  zs. zs. zs. zs. if_true. zs. zs. zs. zs. zs. rewrite clang_mask32 by lia.
  assert (RO : 0 <= Z.ones (is_extra s) < 18446744073709551616).
  { rewrite Z.ones_equiv. pose proof (Z.pow_le_mono_r 2 (is_extra s) 15 ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 (is_extra s) ltac:(lia) ltac:(lia)). lia. }
  zs.
  pose proof (land_ones_rng (ir_hold r1) (is_extra s) ltac:(lia)) as RV. set (v := Z.land (ir_hold r1) (Z.ones (is_extra s))) in *.
  assert (RV' : 0 <= v < 32768) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RV)|]; change 32768 with (2^15); apply Z.pow_le_mono_r; lia).
  clear RV.
  assert (EV : BITSv (ir_hold r1) (is_extra s) = v) by (unfold v; apply BITSv_land; lia).
  zs. zs. zs.

  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
  zs. zs. zs. if_true. zs. rewrite ?EBK. zs. zs. rewrite (land63_small (is_extra s)) by lia. zs. zs. clear XOS XSEP.
  zs. zs.
  eapply (evt_cut bsegs (fun ms' => exists q', ILOOPk RT X (mkW (lx_s s (ir_hold r1)) c r) Σ PC_LENEXT_W q' ms' /\ LXW X r (ddrop r1 (is_extra s)) q')).
  { unfold hide in Pwin.
    apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold LXW, ddrop. hred. ired. repeat split; try reflexivity; ireg. }
    unfold lx_s, iset_back, iset_length. ired. rewrite EV, (wrap32_id (is_length s + v)) by lia. gi_close_pre0 RT AF m. gi_itr2. gi_itr2. gi_itr2. gi_itr2. gi_itr_rest. ma_close_imemk RT AF m c.
    all: first [apply le4_swrap32_r | unfold bk; apply le4_back_add]. }
  intros ms1 (q' & H1 & HQ1).
  pose proof (Z_infl_a_dist.ddrop_facts' r1 (is_extra s) ltac:(lia) ltac:(lia) RH1) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (lenextA_was X (lx_s s (ir_hold r1)) c r (ddrop r1 (is_extra s)) Σ q' ms1 H1 HQ1 XO HS _ _ _ _ _ _ _ _ RPUT); try congruence.
  all: first [ unfold lx_s, iset_back, iset_length; ired; exact Pwin
             | unfold ddrop; ired; lia
             | unfold lx_s, iset_back, iset_length; ired; rewrite EV, (wrap32_id (is_length s + v)) by lia; lia ].
Qed.

Lemma lenextA_off : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LENEXT_OFF q ms -> LXO X r q -> ix_ok X -> IΣ RT X Σ -> PATI X (mkW s c r) ->
  1 <= is_length s < 2^16 -> 0 <= ir_next r -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (lx_fin s) c r) Σ PC_DIST q' ms' /\ hhome X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HE XO HS HP RLEN RN RPUT.
  destruct HL as (m & -> & HMEM & HA).
  unfold LXO, hhome in HE. hred_in HE. destruct HE as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HP as (_ & _ & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_LENEXT_OFF. zs. zs.
  eapply (evt_cut bsegs (fun ms1 => exists q', ILOOPk RT X (mkW s c r) Σ PC_LENEXT_W q' ms1 /\ LXW X r r q')).
  { apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [apply IMEMK_of_IMEM; exact HMEM| exact HA]| unfold LXW; hred; repeat split; reflexivity]. }
  intros ms1 (q' & H1 & HQ1). exact (lenextA_was X s c r r Σ q' ms1 H1 HQ1 XO HS Pwin eq_refl eq_refl eq_refl eq_refl eq_refl RN ltac:(lia) RPUT).
Qed.

End A_LENEXT.
