(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_itab_nosym.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed; 87 of its 138 lines of code are new or changed and 55 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/A/Z_itabA_nosym.v, with its module paths changed. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_dkit Zh_kit Z_itab_pure Z_itab_ldefs Z_itab_kraft.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees ItableModel ItableModel2 RefInflateSafeTY.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface R_cache_defs R_isPoisoned D_defs ZG_dview ZG_drep ZG_dkit ZA_kit ZG_irep Z_iimgA ZA_itab_kit Z_infl_ifaceA Z_itabA_defs Z_itabA_ldefs Z_itabA_cnt Z_itabA_exit Z_itabA_max Z_itabA_offs.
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

Section NOSYM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_nosym : forall X cnt wk tb (m : mem) o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80
    (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  ITCM X (it_loc (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) (CB 8 j72) (CB 8 j80) X)
         (ofs_junk o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15) cnt wk tb m ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 -> ty32 tb ->
  0 <= tx_table X -> tx_table X + 2 <= 1444 ->
  tx_call X = (0, arr_set (arr_set tb (tx_table X) (code_pack 64 1 0)) (tx_table X + 1) (code_pack 64 1 0), tx_table X + 2, 1, wk) ->
  evt asegs (itab_postA X)
    (MS (mx_regs X x1 x5 x6 x7 x10 x11 (wz (tx_bitsSh X)) x13 x14 x15 x16 x17 x28 x29 x30 x31) (tx_F X) (wz PC_IT_NOSYM) (tx_fc X) None m (seg_rom asegs)).
Proof using AF.
  intros until x31; intros CM XO XR IST0 LW LT TYT Rt0 Rt2 CALL. pose proof XO as XO'.
  destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold mx_regs, tx_bitsSh.
  destruct CM as [LOC OFSC CNT Gw Gc Gl ZC ZO MI MU WM]. unfold ofs_junk in OFSC. unfold it_loc in LOC.
  assert (EBA : il_As (tx_L X) + 136 <= tx_bitsA X <= il_As (tx_L X) + 140) by (unfold tx_bitsA; destruct (tx_dsel X); lia).
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w.
  pose proof (av32_zlength tb 1444 ltac:(lia)) as L32. pose proof (av16_zlength (tx_lens X) 320 ltac:(lia)) as L16l.

  pose proof (isA_munch haII asegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA.
  pose proof (isT_munch asegs (tx_m0 X) m _ _ _ (ist_T _ _ _ _ _ IST0) MU (W1_apart_T X XO')) as GT.
  pose proof (ilens_munch asegs (tx_m0 X) m _ _ _ (ist_lens _ _ _ _ _ IST0) MU (W1_apart_lens X XO')) as Gl2.
  assert (Gwin : iwin asegs m (tx_L X) (tx_s X)).
  { apply (iwin_munch asegs (tx_m0 X) m _ _ _ (ist_win _ _ _ _ _ IST0) MU). intros NE. pose proof (XWIN NE) as [W1 W2].
    destruct LAY as (_ & _ & _ & _ & _ & LW'). destruct (LW' NE) as (_ & AP & _). unfold apart, tx_W1 in *. cbn [disjoint_from]. lia. }
  pose proof (munch_refl [(il_As (tx_L X) + 136, il_As (tx_L X) + 144); (il_As (tx_L X) + 160, il_As (tx_L X) + 168);
                          (il_As (tx_L X) + 1384 + 4 * tx_table X, il_As (tx_L X) + 1384 + 4 * tx_table X + 8)] m) as MUa.
  apply (munch_weaken _ _ _ _ (tx_W1_sub X)) in MU. unfold tx_W1, tx_W in MU. itx_amW AF XR.
  unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
  set (A := il_As (tx_L X) + 1384) in *.
  unfold PC_IT_NOSYM.

  zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs.

  zs. zs. zs. zs. if_false. zs. zs.
  pose proof (TYT (tx_table X)) as Rc0.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X) 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_b0 m0 A tb 1444 (tx_table X) w 64 Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
      replace (A + 4 * tx_table X) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  pose proof (av32_zlength (arr_set tb (tx_table X) (put_b0 (arr_get tb (tx_table X)) 64)) 1444 ltac:(lia)) as L32.
  pose proof (put_b0_range (arr_get tb (tx_table X)) 64 Rc0) as Rc1.

  zs. zs. zs. zs. if_false. zs.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X) 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_b1 m0 A tb 1444 (tx_table X) _ w 1 Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
      replace (A + 4 * tx_table X + 1) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  pose proof (av32_zlength (arr_set tb (tx_table X) (put_b1 (put_b0 (arr_get tb (tx_table X)) 64) 1)) 1444 ltac:(lia)) as L32.
  pose proof (put_b1_range _ 1 Rc1) as Rc2.

  zs. zs. zs. zs. zs. if_false. zs. zs.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X) 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_h1 m0 A tb 1444 (tx_table X) _ w 0 Gc ltac:(lia) ltac:(lia) Rc2 ltac:(reflexivity)) as Gc';
      replace (A + 4 * tx_table X + 2) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  rewrite put3_pack in Gc. clear Rc0 Rc1 Rc2.
  set (tb1 := arr_set tb (tx_table X) (code_pack 64 1 0)) in Gc.
  pose proof (av32_zlength tb1 1444 ltac:(lia)) as L32. pose proof (arr_len_set tb (tx_table X) (code_pack 64 1 0)) as LT1. fold tb1 in LT1.
  assert (TYT1 : ty32 tb1) by (apply ty32_set; [exact TYT| apply code_pack_ty]).
  zs. zs.

  zs. zs. zs. zs. if_false. zs. zs.
  pose proof (TYT1 (tx_table X + 1)) as Rc0.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X + 1) 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_b0 m0 A tb1 1444 (tx_table X + 1) w 64 Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
      replace (A + 4 * (tx_table X + 1)) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  pose proof (av32_zlength (arr_set tb1 (tx_table X + 1) (put_b0 (arr_get tb1 (tx_table X + 1)) 64)) 1444 ltac:(lia)) as L32.
  pose proof (put_b0_range (arr_get tb1 (tx_table X + 1)) 64 Rc0) as Rc1.
  zs. zs. zs. zs. if_false. zs. zs.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X + 1) 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_b1 m0 A tb1 1444 (tx_table X + 1) _ w 1 Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
      replace (A + 4 * (tx_table X + 1) + 1) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  pose proof (av32_zlength (arr_set tb1 (tx_table X + 1) (put_b1 (put_b0 (arr_get tb1 (tx_table X + 1)) 64) 1)) 1444 ltac:(lia)) as L32.
  pose proof (put_b1_range _ 1 Rc1) as Rc2.
  zs. zs. zs. zs. if_false.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X + 1) 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_h1 m0 A tb1 1444 (tx_table X + 1) _ w 0 Gc ltac:(lia) ltac:(lia) Rc2 ltac:(reflexivity)) as Gc';
      replace (A + 4 * (tx_table X + 1) + 2) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  rewrite put3_pack in Gc. clear Rc0 Rc1 Rc2.
  set (tb2 := arr_set tb1 (tx_table X + 1) (code_pack 64 1 0)) in Gc.
  pose proof (av32_zlength tb2 1444 ltac:(lia)) as L32. pose proof (arr_len_set tb1 (tx_table X + 1) (code_pack 64 1 0)) as LT2. fold tb2 in LT2.

  zs. zs. if_true. zs. unfold tx_bitsA. destruct (tx_dsel X) eqn:ED; zs.
  all: subst A; subst tb2; subst tb1.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
    pose proof (isT_munch asegs m mf _ _ _ GT MUa ltac:(cbn [disjoint_from]; lia)) as GT';
    pose proof (ilens_munch asegs m mf _ _ _ Gl2 MUa ltac:(cbn [disjoint_from]; lia)) as Gl';
    assert (Gwin' : iwin asegs mf (tx_L X) (tx_s X)) by (apply (iwin_munch asegs m mf _ _ _ Gwin MUa); intros NE; cbn [disjoint_from]; destruct LAY as (_ & _ & _ & _ & _ & LW'); destruct (LW' NE) as (_ & AP & _); unfold apart in AP; lia) end.
  all: apply evt_done; eapply (itab_postA_intro X) with (ret := 0) (s' := it_res_state (tx_s X) (tx_dsel X) (arr_set (arr_set tb (tx_table X) (code_pack 64 1 0)) (tx_table X + 1) (code_pack 64 1 0)) (tx_table X + 2) 1 wk);
    [reflexivity| apply it_result_eq; exact CALL| | exact MI| exact MU| exact WM].
  all: apply IST_result; [exact XO'| | exact GT'| exact Gl'| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact Gwin'| exact LW| rewrite !arr_len_set; exact LT].
  all: unfold isA, it_res_state, P.Z_infl_iface.it_bits_set; rewrite ED; unfold isA_cells; ired; close_cells GA.
Qed.
End NOSYM.
