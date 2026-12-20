(* Moved from the 1.3.1 proof onto the 1.4 inflate: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. *)
(* reloc-zl14c dd2164bd1a215b8fc45b87d1f1dcfde7 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist Z_infl_a_lenlens1 Zg_infl_defs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate Inftrees ItableModel RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN RefInflateA_TABLE RefInflateSafeOK3 RefInflateA_LENLENS1 RefInflateA_LENLENS2 RefInflateA_CODELENS1 RefInflateA_CODELENS11 RefInflateSafeA5 RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_env ZA_ienv Z_infl_ifaceA Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_a_matchA Z_infl_a_distextA Z_infl_a_dist1A Z_infl_a_distA Z_infl_a_lenextA Z_infl_t_kitA Z_infl_a_tableA Z_infl_a_lenlens1A Z_infl_a_lenlensA Z_infl_a_len1A Z_infl_a_lenA Z_infl_a_codelens1A Z_infl_a_codelens2A Z_infl_a_codelens3A Zg_infl_defsA Zg_infl_t_kitA Zg_infl_c_kitA Zg_infl_a_codelens1A Zg_infl_a_codelens2A.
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
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Opaque inflate_table.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.
Local Ltac ul2 := unfold ZA_ITAB_STACK, RT_STACK, STACK_WIN, USTACK_TOP in *; lia.

Section A_CL3a.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(* PC_CL_RET1 / RET2, cl_pre1 / cl_pre2, the call states CL1CALL_st / CL1RET_st / CL2CALL_st and
   IMEMc_after_call are Z_infl_a_codelens3A's (1.4 registers, read off 0x9e2f4..0x9e1d0 and 0x9e9bc..0x9e878). The frames
   pin next (+496); left is at +112. *)
Lemma clG_exit : forall X s c r Σ q ms,
  ILOOPc RT (is_nlen s) (Some (ir_next r)) X (mkW s c r) Σ PC_CL_X q ms -> CLX X s r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  arr_len (is_lens s) = 320 -> 0 <= arr_get (is_lens s) 256 < 2^16 -> is_mode s = CODELENS -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' =>
    if arr_get (is_lens s) 256 =? 0
    then IHEAD RT X (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_code_missing_end_of_block) r) Σ ms'
    else exists x5 x6 x17 x23 F (fc : bv 32) m', ms' = CL1CALL_st X s r x5 x6 x17 x23 F fc m' /\ IMEMc (is_nlen s) (Some (ir_next r)) X (mkW (cl_pre1 s) c r) m' /\ ART RT Σ m') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP LL R256 HM RPUT.
  unfold CLX in HQ. hred_in HQ. destruct HQ as (E1 & E19 & E20 & E27 & E10 & E30 & E31 & E12 & E26). subst.
  destruct HL as (m & -> & HMEM & HA). hred. unfold CODELENS in HM.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_CL_X.

  pose proof Gl as Gl'. pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO.
  lazymatch type of MU with munch ?W ?ma ?mb => apply (ilens_munch asegs ma mb (ix_L X) s W) in Gl'; [| exact MU| cbn [disjoint_from]; clear - XOS XSEP XSt XAs XNo XLay; lia] end.
  clear XOS XSEP. unfold ilens, u16arr in Gl'.
  lazymatch type of Gl' with u8arr _ ?mm _ _ =>
    pose proof (u16arr_read asegs mm (il_As (ix_L X) + 168) (av16 (is_lens s) 320) 256 (wz (arr_get (is_lens s) 256)) (wa (il_As (ix_L X) + 680)) Gl'
                (av16_nth (is_lens s) 320 256 ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD256 end. clear Gl'.
  (* 1.4 X (0x9e2f4): lb a1,0(t5); beqz; lw a1,0(ra) (mode); lui/addw a3 (BAD); ld t4,112; ld t3,456; ld t2,480; bne a1,a3 *)
  zs. zs. if_true. zs. zs. zs. zs. zs. zs.
    zs. br_true.
  (* 0x9e320: ld a4,32 (&lens[256]); its shadow; lhu a1,0(a4); beqz a1 -> 0x9e824 *)
  zs. zs. zs. zs. zs. if_true. zs. rewrite (zx16_small (arr_get (is_lens s) 256)) by lia. clear RD256.
    zs. br_cases K.
  -
    replace (arr_get (is_lens s) 256 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    (* 0x9e824: strm->msg (0x9e844), j 0xa0288: state->mode := BAD (0xa028c), j DISPATCH (+504 dirty: IHEAD) *)
    zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs.
    apply evt_done. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold icset_msg; ired.
    ma_close_imemJ_C RT AF m c.
  - replace (arr_get (is_lens s) 256 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    (* 0x9e340: state->next := codes (0x9e35c), lencode := codes (0x9e380), lenbits := 9 (0x9e39c), a0 = LENS, a5 = work, jal *)
    zs. zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.

    zs. zs. zs. zs. zs. zs. zs. if_true.

    zs. zs. zs. zs. zs. if_true. zs. zs. clear XOS XSEP. zs. zs. zs.
    apply evt_done. do 7 eexists. split; [reflexivity|]. split; [| exact (AM _ MU WM)].
    unfold cl_pre1. unfold iset_lenbits; ired. unfold iset_lencode; ired. unfold iset_next; ired. ma_close_imemc RT AF m c.
    all: cbn [cp_addr]; f_equal; lia.
Qed.
End A_CL3a.

Section A_CL3b.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section CLcall1.
Hypothesis ITAB : inflate_table_cpsA RT.

Lemma clG_call1 : forall X s c r Σ PMc x5 x6 x17 x23 F (fc : bv 32) m ret tbl nxt lb wk,
  vmgrow_stable PMc -> mat_stable PMc -> ix_ok X -> IΣ RT X Σ ->
  IMEMc (is_nlen s) (Some (ir_next r)) X (mkW (cl_pre1 s) c r) m -> ART RT Σ m -> 1 <= rt_credit RT Σ ->
  (is_window_blk s <> None -> ix_hasw X = true) ->
  (is_window_blk s <> None -> is_wbits s = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) = (ret, tbl, nxt, lb, wk) ->
  it_safe LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) = true -> ATY s -> 257 <= is_nlen s <= 286 ->
  (forall i, 0 <= i < is_nlen s -> arr_get (is_lens s) (0 + i) <= 15) ->
  cps asegs (ASTA RT Σ PMc (eq (CL1CALL_st X s r x5 x6 x17 x23 F fc m)))
    (fun cf => exists Σ1, za_same RT Σ Σ1 1 /\ ASTA RT Σ1 PMc (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (fc' : bv 32) m',
         ms' = CL1RET_st X r x23 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m'
         /\ IMEMc (is_nlen s) (Some (ir_next r)) X (mkW (cl_tab1 s tbl nxt lb wk) c r) m' /\ ART RT Σ1 m') cf).
Proof.
  intros X s c r Σ PMc x5 x6 x17 x23 F fc m ret tbl nxt lb wk FDO MST XO HS HMEM HA CR Pwin Pwbw RPUT EIT SAFE HAT RNL HL15 T cf Hcf Hk.
  pose proof HMEM as (_ & _ & _ & STK & [ZS ST] & ZSH & _ & _ & MI & _). cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & _).
  pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; clear - XSt; ul2).
  assert (ER : it_result LENS false 0 (is_nlen s) (cl_pre1 s) = (ret, cl_tab1 s tbl nxt lb wk)).
  { unfold it_result, cl_pre1. cbn [it_bits_get it_bits_set is_lens is_codes is_next is_work is_lenbits iset_lencode iset_next iset_lenbits].
    rewrite EIT. unfold cl_tab1, it_bits_set.
    cbv [iset_work iset_lenbits iset_next iset_lencode iset_codes
      is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk
      is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next
      is_lens is_work is_codes is_sane is_back is_was is_self_blk]. reflexivity. }
  eapply (cps_realizes asegs _ _ T cf).
  { (* the 1.4 register file of CL1CALL_st, in ABI order *)
    apply (ITAB Σ PMc (wz PC_CL_RET1) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 (wz (il_As (ix_L X) + 56)) (ix_sp X) (wz (ix_spb X))
             (wz 1) (wz (il_As (ix_L X) + 168)) (wz (is_nlen s)) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) (wz (il_As (ix_L X) + 1384)) x17
             (wz (il_S (ix_L X))) (wz (ir_bits r)) (wz (ir_hold r)) (wz SHB) (wz (Z.shiftr (il_As (ix_L X) + 160) 3 + SHB)) x23
             (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (Z.shiftr (il_As (ix_L X) + 152) 3 + SHB)) (wz (ir_have r))
             (wz (il_As (ix_L X) + 28)) (wz (ir_left r)) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) (wz (il_As (ix_L X) + 108)) F fc m
             (ix_L X) (cl_pre1 s) LENS false 0 (is_nlen s) (ix_lo X) FDO MST (xo_tp _ XO) eq_refl ltac:(f_equal; lia) eq_refl eq_refl eq_refl eq_refl ST);
      rewrite ?EUB.
    - apply (ienvA_of_ix RT X Σ m (cl_pre1 s) XO HS HA MI STK ZSH); exact Pwin.   (* [N4a] *)
    - clear - XSt. ul2.
    - unfold ZA_ITAB_COST. exact CR.
    - unfold ilay_below. cbn [is_window_blk cl_pre1 iset_lenbits iset_lencode iset_next].
      split; [clear - XSt; ul2|]. split; [clear - AsLO; lia|]. split; [| split; [exact SLO| clear - XSt; lia]].
      intros NE. pose proof (xo_win _ XO (Pwin NE)) as (_ & _ & W & _). exact W.
    - lia. - lia. - lia.
    - cbn. lia.
    - cbn. lia.
    - cbn [it_bits_get is_lens is_codes is_next is_work is_lenbits cl_pre1 iset_lencode iset_next iset_lenbits]. exact SAFE.
    - (* the LENS bound (nlen <= 286, lenbits 9) *)
      split; [| split]; [intros _ | intros E; discriminate E | intros _];
        cbn [it_bits_get is_next is_lenbits cl_pre1 iset_lencode iset_next iset_lenbits]; lia.
    - exact HAT.
    - cbn [is_lens cl_pre1 iset_lencode iset_next iset_lenbits]. exact HL15. }
  { exact Hcf. }
  intros cf2 (Σ1 & Hc2 & SAME). apply Hk. exists Σ1. split; [exact SAME|].
  apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms' (v & m' & RS & Returned).
  ReturnFrame.shadow_return Returned.
  destruct Returned as (RA & PRES & Table).
  rewrite EUB in RA, PRES. ReturnFrame.read_table Table ER. destruct Table as [EV ST'].
  destruct RS as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & ->).
  destruct (IMEMc_after_call RT AF (is_nlen s) (Some (ir_next r)) X Σ Σ1 (cl_pre1 s) (cl_tab1 s tbl nxt lb wk) c r m m' XO HS HA HMEM RA PRES ST' RPUT) as [HM' HA'].
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'.
  split; [| split; [exact HM'| exact HA']].
  unfold CL1RET_st. rewrite EV. rewrite (ret_pc_even PC_CL_RET1) by (unfold PC_CL_RET1; lia). reflexivity.
Qed.
End CLcall1.

Lemma clG_mid : forall X s3 c r Σ ret x23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (fc : bv 32) m,
  ix_ok X -> IΣ RT X Σ -> IMEMc (is_nlen s3) (Some (ir_next r)) X (mkW s3 c r) m -> ART RT Σ m -> (is_window_blk s3 <> None -> ix_hasw X = true) ->
  (is_window_blk s3 <> None -> is_wbits s3 = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) -> (ret = 0 \/ ret = 1 \/ ret = -1) ->
  257 <= is_nlen s3 <= 286 -> 1 <= is_ndist s3 <= 30 -> (ret = 0 -> 0 <= is_next s3 <= 1444) ->
  evt asegs (fun ms' =>
    if negb (ret =? 0)
    then IHEAD RT X (mkW (iset_mode s3 BAD) (icset_msg c MSG_invalid_literal_lengths_set) (irset_ret r ret)) Σ ms'
    else exists x5 x6 x7 x28 x29 x30 x31 F' (fc' : bv 32) m', ms' = CL2CALL_st X s3 r x5 x6 x7 x23 x28 x29 x30 x31 F' fc' m'
         /\ IMEMc (is_nlen s3) (Some (ir_next r)) X (mkW (cl_pre2 s3) c r) m' /\ ART RT Σ m')
   (CL1RET_st X r x23 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros X s3 c r Σ ret x23 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m XO HS HMEM HA Pwin Pwbw RPUT RRET RNL RND RNX. unfold CL1RET_st.
  pose proof HMEM as ((r9 & j0 & j512 & j520 & ((Fin & Fout & Fput & Fret) & Fnx) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  cbn [next_pin] in Fnx.
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fnx in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  assert (RM : 0 <= ret mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  zhide. unfold PC_CL_RET1.
  (* 1.4 RET1 (0x9e3ac): beqz a0 -> 0x9e9bc (ok) *)
  zs. br_cases K.
  -
    assert (R0 : ret = 0) by (destruct RRET as [R|[R|R]]; rewrite R in K; [exact R| |]; exfalso; revert K; clear; intros K; cbv in K; lia).
    subst ret. cbn [Z.eqb negb]. specialize (RNX eq_refl).
    (* 0x9e9bc: lbu a0,0(s6); beqz; ld a2,192 (&distcode) and its shadow; ld a0,144; ld a4,136; ld a3,96; ld a5,400; ld a7,504
       (shadow(&nlen), +504); beqz; distcode := next (0x9e9f8); distbits := 6 (0x9ea18); the nlen / ndist shadows; lwu a0 (nlen);
       lw a2 (ndist); a1 = lens + 2 nlen; a0 = DISTS; a4 = &distbits; a5 = work; jal *)
    zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.

    zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.

    zs. zs. zs. zs. zs. if_true. zs. zs. clear XOS XSEP.

    zs. zs. if_true. zs. zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs.
        rewrite (Z.shiftl_mul_pow2 (is_nlen s3) 1) by lia. change (2 ^ 1) with 2.
    apply evt_done. do 10 eexists. split; [reflexivity|]. split; [| exact (AM _ MU WM)].
    unfold cl_pre2. unfold iset_distbits; ired. unfold iset_distcode; ired. ma_close_imemc RT AF m c.
    all: cbn [cp_addr]; f_equal; lia.
  -
    assert (R1 : (ret =? 0) = false) by (apply Z.eqb_neq; intros R; rewrite R in K; apply K; reflexivity). rewrite R1. cbn [negb].
    (* 0x9e3b0: sd a0,288 (the return word); strm->msg (0x9e3f0); the homes; j 0xa0288: state->mode := BAD; j DISPATCH (IHEAD) *)
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. if_false. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs.
    apply evt_done. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold icset_msg; ired. unfold irset_ret; ired. ma_close_imemJ_C RT AF m c.
Qed.
End A_CL3b.
