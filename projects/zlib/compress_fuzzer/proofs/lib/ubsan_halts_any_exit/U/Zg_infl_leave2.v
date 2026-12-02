(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)


From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Zg_infl_leave2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs Zg_infl_defs Z_infl_pure Z_infl_pure2 Zg_infl_pure Zh_kit Z_ukit Z_updwin_pure Z_updwin Zg_updwin_pure Zg_updwin_iface Z_infl_leave Zg_infl_leave Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefUpdWin1 RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Zg_infl_leave2: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition updw_core_wlen := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P.Zg_infl_leave2.updw_core_wlen.

Lemma leave_decideG : forall W X w mode x12 wsize o ms,
  ILVT W X w PC_LV_WIN (wz mode) x12 (wz (il_S (ix_L X))) (wz wsize) (wz o) ms ->
  16180 <= mode <= 16211 -> 0 <= wsize <= 32768 -> o = ir_out (w_r w) - ir_left (w_r w) -> 0 <= o < 2^31 ->
  0 <= ir_left (w_r w) < 2^31 -> 0 <= ix_flush X <= 4 ->
  evt usegs (fun ms' => exists x12' x14', ILVT W X w (if lv_condv (ix_flush X) mode wsize o then PC_LV_CALL else PC_LV_TAIL)
                                              (wz mode) x12' (wz (il_S (ix_L X))) x14' (wz o) ms') ms.
Proof.
  intros W X [s c r] mode x12 wsize o ms HL RM RW EO RO RL RF. cbn [w_r] in *.
  destruct HL as (x1 & x5 & x6 & x7 & x15 & x16 & x17 & x18 & x20 & x21 & x22 & x23 & x25 & x28 & x29 & x30 & x31 & m & -> & HMEM).
  pose proof HMEM as HM0.
  destruct HMEM as ((retw & j0 & j & FRM) & STK & HREP & IN & OUT & MI & MU & WM).
  unfold iframe_cells in FRM. cbn [w_s w_c w_r] in *.
  unfold lv_condv, BAD, CHECK, Z_FINISH.
  unfold PC_LV_WIN. zs. br_cases K.
  -
    replace (wsize =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb].
    rd_sub FRM 112%nat 0%nat 8%nat. zs.
    rd_sub FRM 88%nat 0%nat 8%nat. zs.
    zs. br_cases K1.
    + replace (o =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      rewrite ?andb_false_r, ?andb_false_l, ?andb_true_r, ?andb_true_l, ?orb_true_l, ?orb_true_r, ?orb_false_l, ?orb_false_r, ?negb_true, ?negb_false; cbv beta iota.
      apply evt_done. eexists _, _. eapply ILVT_intro; try reflexivity. exact HM0.
    + replace (o =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      zs. zs. zs. br_cases K2.
      * replace (mode <? 16209) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite ?andb_false_r, ?andb_false_l, ?andb_true_r, ?andb_true_l, ?orb_true_l, ?orb_true_r, ?orb_false_l, ?orb_false_r, ?negb_true, ?negb_false; cbv beta iota.
        apply evt_done. eexists _, _. eapply ILVT_intro; try reflexivity. exact HM0.
      * replace (mode <? 16209) with true by (symmetry; apply Z.ltb_lt; lia).
        zs. zs. br_cases K3.
        -- replace (ix_flush X =? 4) with false by (symmetry; apply Z.eqb_neq; lia).
           rewrite ?andb_false_r, ?andb_false_l, ?andb_true_r, ?andb_true_l, ?orb_true_l, ?orb_true_r, ?orb_false_l, ?orb_false_r, ?negb_true, ?negb_false; cbv beta iota.
           apply evt_done. eexists _, _. eapply ILVT_intro; try reflexivity. exact HM0.
        -- replace (ix_flush X =? 4) with true by (symmetry; apply Z.eqb_eq; lia).
           zs. zs. zs. br_cases K4.
           ++ replace (mode <? 16206) with true by (symmetry; apply Z.ltb_lt; lia).
              rewrite ?andb_false_r, ?andb_false_l, ?andb_true_r, ?andb_true_l, ?orb_true_l, ?orb_true_r, ?orb_false_l, ?orb_false_r, ?negb_true, ?negb_false; cbv beta iota.
              apply evt_done. eexists _, _. eapply ILVT_intro; try reflexivity. exact HM0.
           ++ replace (mode <? 16206) with false by (symmetry; apply Z.ltb_ge; lia).
              rewrite ?andb_false_r, ?andb_false_l, ?andb_true_r, ?andb_true_l, ?orb_true_l, ?orb_true_r, ?orb_false_l, ?orb_false_r, ?negb_true, ?negb_false; cbv beta iota.
              apply evt_done. eexists _, _. eapply ILVT_intro; try reflexivity. exact HM0.
  -
    replace (wsize =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite ?andb_false_r, ?andb_false_l, ?andb_true_r, ?andb_true_l, ?orb_true_l, ?orb_true_r, ?orb_false_l, ?orb_false_r, ?negb_true, ?negb_false; cbv beta iota.
    apply evt_done. eexists _, _. eapply ILVT_intro; try reflexivity. exact HM0.
Qed.

Section LeaveW.
Hypothesis UPDW_HAVE : updwin_have_stmt.
Hypothesis UPDW_BLOCK : updwin_ret_block_stmt.

Lemma leave_call_haveG : forall X w b x10 x12 x14 o ms,
  ILVT (ix_W X) X w PC_LV_CALL x10 x12 (wz (il_S (ix_L X))) x14 (wz o) ms ->
  ix_ok X -> ix_hasw X = true -> is_window_blk (w_s w) = Some b -> WFACTS (w_s w) ->
  0 <= o < 2^32 -> o <= ir_put (w_r w) -> ic_next_out (w_c w) = ir_put (w_r w) ->
  0 <= ir_put (w_r w) -> ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  evt usegs (fun ms' => exists x10' x12' x13' x14' x19',
               ILVT (ix_WF X) X (mkW (updw_core (w_s w) (ic_outbuf (w_c w)) (ir_put (w_r w)) o) (w_c w) (w_r w)) PC_LV_TAIL x10' x12' x13' x14' x19' ms') ms.
Proof using UPDW_HAVE.
  intros X [s c r] b x10 x12 x14 o ms HL XO HASW HB WFA RO ROP ENO RP RPL. cbn [w_s w_c w_r] in *.
  destruct WFA as (Wb & Ws & Wn & Wh & Wl). specialize (Wl ltac:(rewrite HB; discriminate)).
  destruct HL as (x1 & x5 & x6 & x7 & x15 & x16 & x17 & x18 & x20 & x21 & x22 & x23 & x25 & x28 & x29 & x30 & x31 & m & -> & HMEM).
  destruct HMEM as ((retw & j0 & j & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM).
  unfold iframe_cells in FRM; unfold iin in IN; unfold ix_W in MU; cbn [w_s w_c w_r] in *.
  ix_open XO.
  pose proof (xo_win _ XO HASW) as XW. pose proof (xo_sw _ XO HASW) as XSW. pose proof (xo_ow _ XO HASW) as XOW. pose proof (xo_os _ XO) as XOS. pose proof (xo_al _ XO) as XAL. pose proof (xo_iw _ XO HASW) as XIW. pose proof (xo_is _ XO) as XIS. pose proof (xo_io _ XO) as XIO. unfold apart in XIW, XIS, XIO.
  destruct XW as [XW1 XW2]. unfold apart in XSW, XOW, XOS.
  open_IST ST. pose proof ZS as ZS0. open_izs ZS.
  pose proof (iout_slice_bytes _ _ _ _ _ (ir_put r - o) o OUT ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BY.
  assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
  unfold PC_LV_CALL. do 4 zs. rewrite ENO.
  eapply evt_cut.
  { eapply (UPDW_HAVE (ix_L X) s c (ic_outbuf c) (ir_put r) o (il_NO (ix_L X) + ir_put r) (ix_lo X) b).
    all: rewrite ?E256 in *.
    all: try assumption.
    all: try lia.
    all: try (replace (il_NO (ix_L X) + ir_put r - o) with (il_NO (ix_L X) + (ir_put r - o)) by lia; exact BY).
    all: match goal with |- ?G => fail 0 "SIDE" G end. }
  intros ms' PO.
  unfold updwin_post in PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUc & WMc & MIc & STK' & IS' & IW').
  assert (OA : forall (W E : list ivl) x, outside (W ++ E) x -> outside W x).
  { intros W0 E0 x0; revert E0 x0; induction W0 as [|[a0 b0] W0 IH]; intros E0 x0 H; cbn in *; [exact I|]. destruct H as [Hn Hr]. split; [exact Hn| exact (IH _ _ Hr)]. }
  assert (MU2 : munch (ix_WF X) (ix_m0 X) m) by (unfold ix_WF; intros x Hx; apply MU; exact (OA (ix_W X) [(il_Aw (ix_L X), il_Aw (ix_L X) + 32768)] (bv_unsigned x) Hx)).
  clear MU. rename MU2 into MU. unfold ix_WF, ix_W in MU. cbn [app] in MU.
  itr_groups MUc WMc.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (u8ro_transport usegs _ m m' _ _ IN MUc ltac:(cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; try rewrite LIN; try rewrite E256; destruct XIS as [?|?]; destruct XIW as [?|?]; destruct XIO as [?|?]; repeat split; first [left; lia | right; lia])) as IN2.
  clear IN. rename IN2 into IN.
  unfold iout in OUT.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB0. apply (f_equal Z.of_nat) in LOB0.
  pose proof (u8arr_transport usegs _ m m' _ _ OUT MUc WMc ltac:(cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; try rewrite LOB0; destruct XOS as [?|?]; destruct XOW as [?|?]; repeat split; first [left; lia | right; lia])) as OUT2.
  clear OUT. rename OUT2 into OUT.
  transport_after_call usegs m m' MUc WMc.
  replace (ret_pc (wz PC_LV_BACK)) with (wz PC_LV_BACK) by (symmetry; apply ret_pc_even; [unfold PC_LV_BACK; lia| reflexivity]).
  unfold PC_LV_BACK.
  rd_sub FRM 80%nat 0%nat 8%nat. zs.
  rd_sub FRM 136%nat 0%nat 8%nat. zs.
  zs.
  br_cases K.
  - apply evt_done. eexists _, _, _, _, _. unfold ILVT. do 18 eexists. split; [reflexivity|].
    unfold IMEMLW. cbn [w_s w_c w_r].
    rewrite (updw_core_shape s (ic_outbuf c) (ir_put r) o).
    split; [unfold iframeL, iframe_cells; eexists _, _, _; exact FRM|].
    split; [rewrite E256 in STK'; exact STK'|].
    rewrite <- updw_core_shape.
    unfold IREP. split.
    + split.
      * first [exact ZS0 | (unfold izs; eexists _, _, _, _, _; assumption) | (match goal with |- ?G => fail 0 "IZSG" G end)].
      * constructor.
        all: try assumption.
        all: try (rewrite (updw_core_shape s (ic_outbuf c) (ir_put r) o)).
        all: cbn [uw_set iset_whave iset_wnext iset_wsize iset_window is_sane is_back is_was is_lens is_work is_codes is_window_blk is_window is_wsize is_wnext is_whave] in *.
        all: try assumption.
        all: try (unfold iarrs in *; cbn [uw_set iset_whave iset_wnext iset_wsize iset_window is_lens is_work is_codes is_window_blk is_window is_wsize is_wnext is_whave] in *;
                  destruct ARRS as (A1 & A2 & A3 & A4); repeat split; try assumption; intros _; apply updw_core_wlen; exact Wl).
        all: match goal with |- ?G => fail 0 "G3" G end.
    + split.
      * unfold iin. exact IN.
      * split.
        -- unfold iout. exact OUT.
        -- split.
           ++ assumption.
           ++ split.
              ** assumption.
              ** assumption.
  - exfalso. apply K. reflexivity.
Qed.

Lemma leave_from_malloc_blockG : forall X w A wb junk ms,
  ILVM (ix_WF X) X w PC_UW_RET (wz A) (fun m => rw_cells usegs m A [CB (Z.to_nat 32768) junk]) ms ->
  ix_ok X -> ix_hasw X = true -> il_Aw (ix_L X) = A -> blk_ok A 32768 ->
  is_window_blk (w_s w) = None -> WFACTS (w_s w) ->
  0 <= ir_out (w_r w) - ir_left (w_r w) < 2^32 -> ir_out (w_r w) - ir_left (w_r w) <= ir_put (w_r w) ->
  0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  evt usegs (fun ms' => exists x10' x12' x13' x14' x19',
               ILVT (ix_WF X) X (mkW (updw_core (s_fresh (w_s w) wb junk) (ic_outbuf (w_c w)) (ir_put (w_r w)) (ir_out (w_r w) - ir_left (w_r w))) (w_c w) (w_r w))
                    PC_LV_TAIL x10' x12' x13' x14' x19' ms') ms.
Proof using UPDW_BLOCK.
  intros X [s c r] A wb junk ms HL XO HASW EA BA HB WFA RO1 RO2 RP. cbn [w_s w_c w_r] in *.
  subst A.
  destruct WFA as (Wb & Ws & Wn & Wh & Wl).
  destruct HL as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x18c & x20 & x21 & x22 & x23 & x25 & t3 & t4 & t5 & t6 & fj & m & -> & FRU & (retw & j0 & j & FRM) & STK & [ZS ST] & IN & OUT & MI & MU & WM & PM).
  unfold iframe_cells in FRM; unfold iin in IN; unfold ix_WF, ix_W in MU; cbn [app] in MU; cbn [w_s w_c w_r] in *.
  ix_open XO.
  pose proof (xo_win _ XO HASW) as XW. pose proof (xo_sw _ XO HASW) as XSW. pose proof (xo_ow _ XO HASW) as XOW. pose proof (xo_os _ XO) as XOS. pose proof (xo_al _ XO) as XAL.
  destruct XW as [XW1 XW2]. unfold apart in XSW, XOW, XOS.
  pose proof (xo_iw _ XO HASW) as XIW. pose proof (xo_is _ XO) as XIS. pose proof (xo_io _ XO) as XIO. unfold apart in XIW, XIS, XIO.
  open_IST ST. pose proof ZS as ZS0. open_izs ZS.
  assert (E256 : bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) = bv_unsigned (ix_sp X) + -256) by (apply unsigned_lit; lia).
  assert (E320 : wz (bv_unsigned (ix_sp X) + -320) = wz (bv_unsigned (wz (bv_unsigned (ix_sp X) + -256)) + -64)) by (rewrite E256; f_equal; lia).
  rewrite E320.
  pose proof (iout_slice_bytes _ _ _ _ _ (ir_put r - (ir_out r - ir_left r)) (ir_out r - ir_left r) OUT ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BY0.
  eapply evt_cut.
  { eapply (UPDW_BLOCK fj (ix_L X) s (ic_outbuf c) (ir_put r) (ir_out r - ir_left r) (il_NO (ix_L X) + ir_put r) (ix_lo X) (il_Aw (ix_L X)) wb junk (wz PC_LV_BACK) _ _ _ _ _ _ (wz (il_As (ix_L X))) (wz (il_NO (ix_L X) + ir_put r)) (wz (il_S (ix_L X))) x18c (wz (ir_out r - ir_left r)) x20).
    all: rewrite ?E256 in *.
    all: try (replace (bv_unsigned (ix_sp X) + -256 + -64) with (bv_unsigned (ix_sp X) + -320) by lia).
    all: try (replace (il_NO (ix_L X) + ir_put r - (ir_out r - ir_left r)) with (il_NO (ix_L X) + (ir_put r - (ir_out r - ir_left r))) by lia; exact BY0).
    all: try assumption.
    all: try lia.
    all: match goal with |- ?G => fail 0 "SIDE" G end. }
  intros ms' PO.
  unfold updwin_post in PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUc & WMc & MIc & STK' & IS' & IW').
  assert (OA : forall (W E : list ivl) x, outside (W ++ E) x -> outside W x).
  { intros W0 E0 x0; revert E0 x0; induction W0 as [|[a0 b0] W0 IH]; intros E0 x0 H; cbn in *; [exact I|]. destruct H as [Hn Hr]. split; [exact Hn| exact (IH _ _ Hr)]. }
  itr_groups MUc WMc.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (u8ro_transport usegs _ m m' _ _ IN MUc ltac:(cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; try rewrite LIN; try rewrite E256; destruct XIS as [?|?]; destruct XIW as [?|?]; destruct XIO as [?|?]; repeat split; first [left; lia | right; lia])) as IN2.
  clear IN. rename IN2 into IN.
  unfold iout in OUT.
  pose proof (iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB0. apply (f_equal Z.of_nat) in LOB0.
  pose proof (u8arr_transport usegs _ m m' _ _ OUT MUc WMc ltac:(cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; try rewrite LOB0; destruct XOS as [?|?]; destruct XOW as [?|?]; repeat split; first [left; lia | right; lia])) as OUT2.
  clear OUT. rename OUT2 into OUT.
  transport_after_call usegs m m' MUc WMc.
  replace (ret_pc (wz PC_LV_BACK)) with (wz PC_LV_BACK) by (symmetry; apply ret_pc_even; [unfold PC_LV_BACK; lia| reflexivity]).
  unfold PC_LV_BACK.
  rd_sub FRM 80%nat 0%nat 8%nat. zs.
  rd_sub FRM 136%nat 0%nat 8%nat. zs.
  zs.
  br_cases K.
  - apply evt_done. eexists _, _, _, _, _. unfold ILVT. do 18 eexists. split; [reflexivity|].
    unfold IMEMLW. cbn [w_s w_c w_r].
    rewrite (updw_core_shape (s_fresh s wb junk) (ic_outbuf c) (ir_put r) (ir_out r - ir_left r)).
    split; [unfold iframeL, iframe_cells; eexists _, _, _; exact FRM|].
    split; [rewrite E256 in STK'; exact STK'|].
    rewrite <- updw_core_shape.
    unfold IREP. split.
    + split.
      * first [exact ZS0 | (unfold izs; eexists _, _, _, _, _; assumption) | (match goal with |- ?G => fail 0 "IZSG" G end)].
      * constructor.
        all: try assumption.
        all: try (rewrite (updw_core_shape (s_fresh s wb junk) (ic_outbuf c) (ir_put r) (ir_out r - ir_left r))).
        all: cbn [uw_set iset_whave iset_wnext iset_wsize iset_window is_sane is_back is_was is_lens is_work is_codes is_window_blk is_window is_wsize is_wnext is_whave] in *.
        all: try assumption.
        all: try (unfold iarrs in *; cbn [uw_set iset_whave iset_wnext iset_wsize iset_window is_lens is_work is_codes is_window_blk is_window is_wsize is_wnext is_whave] in *;
                  destruct ARRS as (A1 & A2 & A3 & A4); repeat split; try assumption; intros _; apply updw_core_wlen; unfold s_fresh; cbn [is_window iset_window iset_window_blk]; unfold iarr_u8_of; apply arr_len_init).
        all: try (unfold ilay_ok in *; cbn [uw_set iset_whave iset_wnext iset_wsize iset_window iset_window_blk s_fresh is_window_blk] in *;
                  destruct LAY as [LA1 LA2]; split; [exact LA1|]; intros _; split; [exact BA | exact XSW]).
        all: match goal with |- ?G => fail 0 "G3" G end.
    + split.
      * unfold iin. exact IN.
      * split.
        -- unfold iout. exact OUT.
        -- split.
           ++ assumption.
           ++ split.
              ** assumption.
              ** assumption.
  - exfalso. apply K. reflexivity.
Qed.
End LeaveW.
