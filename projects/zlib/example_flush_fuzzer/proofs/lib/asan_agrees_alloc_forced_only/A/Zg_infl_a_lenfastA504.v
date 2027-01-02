(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

(* Modified by Theorem Labs, 2026-12. Use the shared inflate_fast caller proof. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments that say nothing
   about the proof are taken out. *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require FastEvent.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist Zg_infl_defs Zg_infl_iface Zg_infl_a_lenfast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastSafe RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_LEN1 RefInflateA_LEN2 RefInflateA_LENF RefInflateSafeF3 RefInflateSafeOK RefInflateSafeOK2 InffastMem RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Zg_infl_defsA Zg_infl_ifaceA Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_a_lenfastA.
Require Import OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_hdrJA.
Require Import OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_iface504A.
Require Import OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A.Zg_infl_k504A.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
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
Local Ltac OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

Section A_LENFAST.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma lenfastG_load504 : forall X s1 c1 r Σ (x30 x5 x6 x1 x10 x11 x12 x13 x14 x15 x16 x17 x19 x27 x31 x28 x29 x7 : word) F fc m,
  IMEMF504 X (mkW s1 c1 (ld_r s1 c1 r)) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ ->
  (is_window_blk s1 <> None -> ix_hasw X = true) ->
  0 <= ic_avail_in c1 < 2^31 -> 0 <= ic_avail_out c1 < 2^31 -> 0 <= ic_next_in c1 -> ic_next_in c1 + ic_avail_in c1 <= arr_len (ix_input X) ->
  0 <= ic_next_out c1 -> ic_next_out c1 + ic_avail_out c1 <= Z.of_nat (length (ix_rest0 X)) ->
  0 <= is_bits s1 <= 63 -> 0 <= is_hold s1 < 2^64 -> 0 <= is_mode s1 < 2^31 ->
  evt asegs (fun ms' =>
      IHEAD RT X (if is_mode s1 =? TYPE then mkW (iset_back s1 (-1)) c1 (ld_r s1 c1 r) else mkW s1 c1 (ld_r s1 c1 r)) Σ ms')
    (MS (mkR x1 (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (il_S (ix_L X))) x19 (wz (il_As (ix_L X) + 96)) (wz SHB) (wz (il_S (ix_L X) + 24))
             (wz (Z.shiftr (il_S (ix_L X) + 24) 3 + SHB)) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_S (ix_L X) + 8)) x27 x28 x29 x30 x31)
        F (wz PC_LEN_R) fc None m (seg_rom asegs)).
Proof.
  intros X s1 c1 r Σ x30 x5 x6 x1 x10 x11 x12 x13 x14 x15 x16 x17 x19 x27 x31 x28 x29 x7 F fc m HM HA XO HS Pwin RAI RAO RNI RNH RNO RPL RFB RFH RMD.
  pose proof HM as ((r0 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [ld_r ir_in ir_out ir_ret ir_put ir_next ir_have ir_left ir_hold ir_bits w_s w_c w_r] in *.
  rewrite Fin, Fout, Fret in FRM. unfold iout in OUT.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c1 (ic_next_out c1) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN_R.

  zs. zs. if_true.
  zs. zs. zs. zs.
  zs. zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. if_true.
  
  zs. zs. zs. zs. if_true.
  zs. zs. zs.
  zs. br_cases K.
  -
    zs. zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
    replace (is_mode s1 =? TYPE) with true by (symmetry; apply Z.eqb_eq; exact K).
    apply evt_done. unfold ld_r. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_back. ired. ma_close_imemJ RT AF m c1.
  - replace (is_mode s1 =? TYPE) with false by (symmetry; apply Z.eqb_neq; exact K).
    zs. apply evt_done. unfold ld_r. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    ma_close_imemJ RT AF m c1.
Qed.
Hypothesis INFFAST : inflate_fast_specA504 RT.

Lemma lenfastG504 : len_fastK504 RT.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HW HT HP HM GH GL GB.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31 /\ ir_left r < 2^31) by (rewrite Pin in Rnh; rewrite Pout in Rpl; lia).
  pose proof (Zg_infl_a_lenfast.ff_typed_LEN (ixP X) s c r HW HP HM GH GL GB) as FT.
  pose proof (WINV_lenfast_okb s c r HW HM GH GL) as LFO.
  pose proof (lenfast_okb_sound s c r LFO) as [FOK CUR]. clear LFO.

  pose proof (arm_LEN_safe (mkW s c r) s c r HW HM (Z.le_refl _)) as PST. rewrite (arm_LEN_fast s c r GH GL GB) in PST.
  unfold lf_res, lf_w in PST. cbv zeta in PST. unfold lf_res, lf_w. cbv zeta.
  change (inflate_fast (RESTORE (mkW s c r))) with (inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)) in CUR.
  change (inflate_fast (RESTORE (mkW s c r))) with (inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)) in PST.
  change (inflate_fast (RESTORE (mkW s c r))) with (inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)).
  destruct (lf_shape' (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r) as (fh & fb & md & ob & fi & fo & ai & ao & omsg & Hmd & Es & Er & Ec).
  clear RH HCORE HMF HWB Pfl PL PHD.

  destruct HL as (m & -> & HMEM & HA). unfold hhomeKJ in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN.

  zs. zs. br_false. zs. zs. br_false.
  zs. zs. br_false.

  zs. zs. zs. zs. if_true.
  zs. pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs.
  zs. zs. zs. if_true.
  zs.
  zs. zs. zs. if_true.
  zs.
  zs. zs. zs. if_true.
  zs. zs. clear SEPNO XSEP.
  zs. zs. zs. if_true.
  zs. pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. zs.
  zs. zs. zs. if_true.
  zs. zs. clear XOS XSEP.
  zs. zs. zs.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => assert (HM1 : IMEMK504 X (RESTORE (mkW s c r)) mc) end.
  { unfold RESTORE, InflateState.wset_r. unfold iset_bits; ired. unfold iset_hold; ired.
    unfold icset_avail_out; ired. unfold icset_next_out; ired. unfold icset_avail_in; ired. unfold icset_next_in; ired.
    ma_close_imemk504 RT AF m c. }
  clear LOB.
  eapply evt_cut.
  { eapply (INFFAST X Σ (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r);
      [exact HM1 | exact (AM _ MU WM) | exact XO | exact HS | repeat split; reflexivity | exact FT | exact FOK]. }
  clear HM1 FT FOK FRM SAV FAK STK ZS GA GT padT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM AM HA p1 p2 dt p3 resv.
  cbv beta. intros ms' (x5' & x6' & x1' & x10' & x11' & x12' & x13' & x14' & x15' & x16' & x17' & x31' & x28' & x29' & x7' & F' & fc' & m' & -> & Returned).
  FastEvent.take Returned.
  destruct Returned as (HM' & HA' & _ & EIN & ELEN & PUTM & OB').
  rewrite (ret_pc_even 0x9ee6c) by lia.

  set (w1 := inflate_fast (mkW (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r)) in *.
  clearbody w1. destruct w1 as [s1 c1 r1]. cbn [w_s w_c w_r] in Es, Er, Ec, CUR, PUTM, EIN, ELEN, OB', HM', PST. cbn [w_s w_c w_r].
  subst s1 r1. clear Ec ob fi fo ai ao omsg.
  rewrite LOAD_eq in HM', PST |- *.
  unfold RESTORE, InflateState.wset_r in HM', PST, Hmd, CUR, PUTM, EIN, ELEN |- *. cbv zeta in HM'. cbv zeta in PST. cbv zeta in Hmd. cbv zeta in CUR.
  cbv zeta in PUTM. cbv zeta in EIN. cbv zeta in ELEN. cbv zeta.
  ired_in HM'. ired_in PST. ired_in Hmd. ired_in CUR. ired_in PUTM. ired_in EIN. ired_in ELEN. ired.
  rewrite HM in Hmd.
  destruct CUR as (Cn1 & Ca1 & Cna & Cp1 & Cl1 & Cpl).
  assert (RMD : 0 <= md < 2^31) by (destruct Hmd as [E|[E|E]]; rewrite E; unfold LEN, TYPE, BAD; lia).
  assert (RA1 : ic_avail_in c1 < 2^31 /\ ic_avail_out c1 < 2^31) by (rewrite Pin in Cna; rewrite Pout in Cpl; lia).

  assert (RFB : 0 <= fb <= 63 /\ 0 <= fh < 2^64).
  { destruct (md =? TYPE); cbn [RefInflateSafeD.POST] in PST; destruct PST as [(_ & HR1 & _) _]; cbn [w_s w_c w_r] in HR1;
      destruct HR1 as (_ & _ & _ & _ & _ & _ & [RB1 RH1] & _); unfold ld_r in RB1, RH1; cbn [ir_bits ir_hold] in RB1, RH1; ired_in RB1; ired_in RH1;
      (split; [exact RB1| split; [lia| eapply Z.lt_le_trans; [exact (proj2 RH1)| apply Z.pow_le_mono_r; lia]]]). }
  clear PST.

  eapply evt_mono.
  { eapply (lenfastG_load504 X _ c1 r Σ); [exact HM' | exact HA' | exact XO | exact HS | exact Pwin | ired; try rewrite <- Pin; lia .. ]. }
  cbv beta. intros ms2 H2. ired_in H2.
  destruct (md =? TYPE) eqn:ET; try rewrite ET in H2; (split; [exact H2|]); cbn [wof]; unfold ld_r;
      (eapply (Zg_infl_a_lenfast.PATG_call_out (ixP X) s c r _ c1 fh fb HP HM HWF); try reflexivity;
       [ | exact EIN | exact ELEN | exact OB' | lia | exact Cpl]).
  - apply Z.eqb_eq in ET. right; left. ired. exact ET.
  - ired. exact Hmd.
Qed.
End A_LENFAST.
