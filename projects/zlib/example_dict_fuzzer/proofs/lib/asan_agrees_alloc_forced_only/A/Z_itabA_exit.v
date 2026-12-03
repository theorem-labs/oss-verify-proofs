(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_itab_exit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 99 of its 163 lines of code are new or changed and 127 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/A/Z_itabA_exit.v, with its module paths changed. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_dkit Zh_kit Z_itab_pure Z_itab_ldefs.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees ItableModel ItableModel2 RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs ZG_dview ZG_drep ZG_dkit ZA_kit ZG_irep Z_iimgA ZA_itab_kit Z_infl_ifaceA Z_itabA_defs Z_itabA_ldefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Section EXIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_ret_exit' : forall X wk tb ret (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word),
  u16arr asegs m (il_As (tx_L X) + 808) (av16 wk 288) -> u32arr asegs m (il_As (tx_L X) + 1384) (av32 tb 1444) ->
  mem_inv asegs m -> munch (tx_W1 X) (tx_m0 X) m -> wmono asegs (tx_m0 X) m ->
  itx_okA X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  tx_call X = (ret, tb, tx_table X, tx_bits X, wk) -> x10 = wz ret ->
  evt asegs (itab_postA X)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31) (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom asegs)).
Proof.
  intros until x31; intros Gw Gc MI MU WM XO IST0 LW LT CALL E10.
  pose proof (isA_munch haII asegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO)) as GA.
  pose proof (isT_munch asegs (tx_m0 X) m _ _ _ (ist_T _ _ _ _ _ IST0) MU (W1_apart_T X XO)) as GT.
  pose proof (ilens_munch asegs (tx_m0 X) m _ _ _ (ist_lens _ _ _ _ _ IST0) MU (W1_apart_lens X XO)) as Gl.
  assert (Gwin : iwin asegs m (tx_L X) (tx_s X)).
  { apply (iwin_munch asegs (tx_m0 X) m _ _ _ (ist_win _ _ _ _ _ IST0) MU). intros NE.
    pose proof (xo_win X XO NE) as [W1 W2]. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO).
    destruct (ist_lay _ _ _ _ _ IST0) as (_ & _ & _ & _ & _ & LW'). destruct (LW' NE) as (_ & AP & _).
    unfold apart, tx_W1 in *. cbn [disjoint_from]. lia. }
  apply evt_done.
  eapply (itab_postA_intro X) with (ret := ret) (s' := it_res_state (tx_s X) (tx_dsel X) tb (tx_table X) (tx_bits X) wk);
    [exact E10| apply it_result_eq; exact CALL| | exact MI| eapply munch_weaken; [apply tx_W1_sub| exact MU]| exact WM].
  apply IST_result; [exact XO| apply isA_result_same; exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact LW| exact LT].
Qed.

Lemma itab_ret_exit : forall X loc cnt ofs wk tb ret (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word),
  ITM X loc cnt ofs wk tb m ->
  itx_okA X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  tx_call X = (ret, tb, tx_table X, tx_bits X, wk) -> x10 = wz ret ->
  evt asegs (itab_postA X)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31) (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom asegs)).
Proof.
  intros until x31; intros TM XO IST0 LW LT CALL E10. destruct TM as [LOC OFS CNT Gw Gc ZC ZO MI MU WM].
  eapply itab_ret_exit'; [exact Gw| exact Gc| exact MI| exact MU| exact WM| exact XO| exact IST0| exact LW| exact LT| exact CALL| exact E10].
Qed.

Lemma itab_fail_exit : forall X root max q cnt wk tb ms,
  ITL X root max PC_IT_EPI q cnt wk tb ms -> l10 q = wz 1 ->
  itx_okA X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  tx_call X = (1, tb, tx_table X, tx_bits X, wk) ->
  evt asegs (itab_postA X) ms.
Proof.
  intros X root max q cnt wk tb ms HL E10 XO IST0 LW LT CALL.
  destruct q as [x1 x5 x6 x7 x10 x11 x15 x16 x17 x24 x25 x28 x29 x30 x31 s32 s64 s80].
  destruct HL as (m & ofs & -> & TM). cbn [l10] in E10. cbn [l1 l5 l6 l7 l10 l11 l15 l16 l17 l24 l25 l28 l29 l30 l31 u32 u64 u80] in TM.
  eapply itab_ret_exit; [exact TM| exact XO| exact IST0| exact LW| exact LT| exact CALL| exact E10].
Qed.

Lemma itab_done_tail : forall X root max cnt wk tb ms used x1 x5 x6 x7 x10 x11 x15 x16 x17 x24 x25 x28 x29 x30 x31 s32 s64 s80,
  ITL X root max PC_IT_TAIL (mkLS x1 x5 x6 x7 x10 x11 x15 x16 x17 x24 x25 x28 x29 x30 x31 s32 s64 s80) cnt wk tb ms -> s32 = wz used ->
  x16 = wz used ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 0 <= used < 65536 -> 0 <= tx_table X <= 1444 ->
  arr_len wk = 288 -> arr_len tb = 1444 ->
  tx_call X = (0, tb, tx_table X + used, root, wk) ->
  evt asegs (itab_postA X) ms.
Proof using AF.
  intros until s80; intros HL E32 E16 XO XR IST0 Rroot Rused Rtab LW LT CALL. pose proof XO as XO'.
  itl_open HL; subst s32 x16; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].

  pose proof (isA_munch haII asegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA.
  pose proof (isT_munch asegs (tx_m0 X) m _ _ _ (ist_T _ _ _ _ _ IST0) MU (W1_apart_T X XO')) as GT.
  pose proof (ilens_munch asegs (tx_m0 X) m _ _ _ (ist_lens _ _ _ _ _ IST0) MU (W1_apart_lens X XO')) as Gl.
  assert (Gwin : iwin asegs m (tx_L X) (tx_s X)).
  { apply (iwin_munch asegs (tx_m0 X) m _ _ _ (ist_win _ _ _ _ _ IST0) MU). intros NE. pose proof (XWIN NE) as [W1 W2].
    destruct LAY as (_ & _ & _ & _ & _ & LW'). destruct (LW' NE) as (_ & AP & _). unfold apart in AP. cbn [disjoint_from]. lia. }
  pose proof (munch_refl [(il_As (tx_L X) + 136, il_As (tx_L X) + 144); (il_As (tx_L X) + 160, il_As (tx_L X) + 168)] m) as MUa.
  apply (munch_weaken _ _ _ _ (tx_W1_sub X)) in MU. unfold tx_W1, tx_W in MU.
  itx_amW AF XR.
  unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
  pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  unfold PC_IT_TAIL at 1.

  zs. zs. zs. if_false.

  zs. zs. zs. zs. rewrite zext32_x4' by lia. zs. zs.

  unfold tx_bitsA. destruct (tx_dsel X) eqn:ED; (zs; zs; if_false; zs; zs).
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
    pose proof (isT_munch asegs m mf _ _ _ GT MUa ltac:(cbn [disjoint_from]; lia)) as GT';
    pose proof (ilens_munch asegs m mf _ _ _ Gl MUa ltac:(cbn [disjoint_from]; lia)) as Gl';
    assert (Gwin' : iwin asegs mf (tx_L X) (tx_s X)) by (apply (iwin_munch asegs m mf _ _ _ Gwin MUa); intros NE; cbn [disjoint_from]; destruct LAY as (_ & _ & _ & _ & _ & LW'); destruct (LW' NE) as (_ & AP & _); unfold apart in AP; lia) end.
  all: apply evt_done; eapply (itab_postA_intro X) with (ret := 0) (s' := it_res_state (tx_s X) (tx_dsel X) tb (tx_table X + used) root wk);
    [reflexivity| apply it_result_eq; exact CALL| | exact MI| exact MU| exact WM].
  all: apply IST_result; [exact XO'| | exact GT'| exact Gl'| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact Gwin'| exact LW| exact LT].
  all: unfold isA, it_res_state, P.Z_infl_iface.it_bits_set; rewrite ED; unfold isA_cells; ired; close_cells GA.
Qed.

Lemma itab_done : forall X root max cnt wk tb ms (huff next bits used : Z) x1 x5 x6 x7 x10 x11 x15 x16 x17 x24 x25 x28 x29 x30 x31 s32 s64 s80,
  ITL X root max PC_IT_DONE (mkLS x1 x5 x6 x7 x10 x11 x15 x16 x17 x24 x25 x28 x29 x30 x31 s32 s64 s80) cnt wk tb ms ->
  x30 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x24 = wz huff -> x6 = wz bits -> s32 = wz used ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 0 <= used < 65536 -> 0 <= tx_table X <= 1444 ->
  0 <= huff < 65536 -> 0 <= bits <= 15 -> 0 <= next -> (huff <> 0 -> next + huff < 1444) ->
  arr_len wk = 288 -> arr_len tb = 1444 -> ty32 tb ->
  tx_call X = (0, (if negb (huff =? 0) then arr_set tb (next + huff) (code_pack 64 bits 0) else tb), tx_table X + used, root, wk) ->
  evt asegs (itab_postA X) ms.
Proof using AF.
  intros until s80; intros HL E30 E24 E6 E32 XO XR IST0 Rroot Rused Rtab Rhuff Rbits Rnext Rroom LW LT TYT CALL. pose proof XO as XO'.
  itl_open HL; subst x30 x24 x6 s32; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  unfold PC_IT_DONE at 1. zs. zs. br_cases K.
  -
    replace (huff =? 0) with true in CALL by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in CALL.
    eapply itab_done_tail; [unfold PC_IT_TAIL; itl_close| reflexivity| reflexivity| exact XO'| exact XR| exact IST0| exact Rroot| exact Rused| exact Rtab| exact LW| exact LT| exact CALL].
  - replace (huff =? 0) with false in CALL by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in CALL. specialize (Rroom ltac:(lia)).
    zs. zs. rewrite zext32_x4' by lia. zs.
    set (idx := next + huff). set (A := il_As (tx_L X) + 1384) in *.
    pose proof (TYT idx) as Rc0. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.

    zs. zs. zs. zs. if_false. zs. zs.
    pose proof (u32arr_store_ok_part m A (av32 tb 1444) idx 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_b0 m0 A tb 1444 idx w 64 Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx) with E in Gc' by lia end.
    clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
    pose proof (av32_zlength (arr_set tb idx (put_b0 (arr_get tb idx) 64)) 1444 ltac:(lia)) as L32.
    pose proof (put_b0_range (arr_get tb idx) 64 Rc0) as Rc1.

    zs. zs. zs. zs. if_false.
    pose proof (u32arr_store_ok_part _ A _ idx 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_b1 m0 A tb 1444 idx _ w bits Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx + 1) with E in Gc' by lia end.
    clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
    pose proof (av32_zlength (arr_set tb idx (put_b1 (put_b0 (arr_get tb idx) 64) bits)) 1444 ltac:(lia)) as L32.
    pose proof (put_b1_range _ bits Rc1) as Rc2.

    zs. zs. zs. zs. zs. if_false.
    pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_h1 m0 A tb 1444 idx _ w 0 Gc ltac:(lia) ltac:(lia) Rc2 ltac:(reflexivity)) as Gc';
        replace (A + 4 * idx + 2) with E in Gc' by lia end.
    clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
    rewrite put3_pack in Gc. clear Rc0 Rc1 Rc2.
    eapply itab_done_tail; [unfold PC_IT_TAIL; itl_close| reflexivity| reflexivity| exact XO'| exact XR| exact IST0| exact Rroot| exact Rused| exact Rtab| exact LW| | exact CALL].
    subst idx. rewrite arr_len_set. exact LT.
Qed.
End EXIT.
