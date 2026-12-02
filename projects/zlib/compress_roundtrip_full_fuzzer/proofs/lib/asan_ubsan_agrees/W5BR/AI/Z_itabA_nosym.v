(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                       md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_nosym.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_nosym.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_nosym.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_nosym.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.P.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_itab_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_kraft.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_itab_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_cnt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_max.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_offs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.   (* [N4a]         P4: as the W5A twin *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.


(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Section NOSYM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_nosym : forall X cnt wk tb (m : mem) o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112
    (x1 x5 x6 x7 x10 x11 x12 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  ITCM X (it_loc (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) (CB 8 j72) (CB 8 j80) (CB 8 j88) (CB 8 j96) (CB 8 j104) (CB 8 j112) X)
         (ofs_junk o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15) cnt wk tb m ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 -> ty32 tb ->
  0 <= tx_table X -> tx_table X + 2 <= 1444 ->
  tx_call X = (0, arr_set (arr_set tb (tx_table X) (code_pack 64 1 0)) (tx_table X + 1) (code_pack 64 1 0), tx_table X + 2, 1, wk) ->
  evt bsegs (itab_postA X)
    (MS (mx_regs X x1 x5 x6 x7 x10 x11 x12 (wz (tx_bitsSh X)) x14 x15 x16 x17 x28 x29 x30 x31) (tx_F X) (wz PC_IT_NOSYM) (tx_fc X) None m (seg_rom bsegs)).
Proof using AF.
  intros until x31; intros CM XO XR IST0 LW LT TYT Rt0 Rt2 CALL. pose proof XO as XO'.
  destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold mx_regs, tx_bitsSh.
  destruct CM as [LOC OFSC CNT Gw Gc Gl ZC ZO MI MU WM]. unfold ofs_junk in OFSC. unfold it_loc in LOC.
  assert (EBA : il_As (tx_L X) + 136 <= tx_bitsA X <= il_As (tx_L X) + 140) by (unfold tx_bitsA; destruct (tx_dsel X); lia).
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w.
  pose proof (av32_zlength tb 1444 ltac:(lia)) as L32. pose proof (av16_zlength (tx_lens X) 320 ltac:(lia)) as L16l.

  pose proof (isA_munch haII bsegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA.
  pose proof (isT_munch bsegs (tx_m0 X) m _ _ _ (ist_T _ _ _ _ _ IST0) MU (W1_apart_T X XO')) as GT.
  pose proof (ilens_munch bsegs (tx_m0 X) m _ _ _ (ist_lens _ _ _ _ _ IST0) MU (W1_apart_lens X XO')) as Gl2.
  assert (Gwin : iwin bsegs m (tx_L X) (tx_s X)).
  { apply (iwin_munch bsegs (tx_m0 X) m _ _ _ (ist_win _ _ _ _ _ IST0) MU). intros NE. pose proof (XWIN NE) as [W1 W2].
    destruct LAY as (_ & _ & _ & _ & _ & LW'). destruct (LW' NE) as (_ & AP & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart, tx_W1 in *. cbn [disjoint_from]. lia. }
  pose proof (munch_refl [(il_As (tx_L X) + 136, il_As (tx_L X) + 144); (il_As (tx_L X) + 160, il_As (tx_L X) + 168);
                          (il_As (tx_L X) + 1384 + 4 * tx_table X, il_As (tx_L X) + 1384 + 4 * tx_table X + 8)] m) as MUa.
  apply (munch_weaken _ _ _ _ (tx_W1_sub X)) in MU. unfold tx_W1, tx_W in MU. itx_amW AF XR.
  unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
  set (A := il_As (tx_L X) + 1384) in *.
  unfold PC_IT_NOSYM.

  zs. zs. zs. zs. zs. if_false. zs. zs. zs. zs. ustep PC_IT_TRAP. zs. zs. if_false. zs. zs.

  zs. zs. zs. zs. if_false. zs. zs. zs. zs. zs. if_false. zs.
  pose proof (TYT (tx_table X)) as Rc0.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X) 0 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_h0 m0 A tb 1444 (tx_table X) w 320 Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
      replace (A + 4 * tx_table X) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  pose proof (av32_zlength (arr_set tb (tx_table X) (put_h0 (arr_get tb (tx_table X)) 320)) 1444 ltac:(lia)) as L32.
  pose proof (put_h0_range (arr_get tb (tx_table X)) 320 Rc0) as Rc1.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X) 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_h1 m0 A tb 1444 (tx_table X) _ w 0 Gc ltac:(lia) ltac:(lia) Rc1 ltac:(reflexivity)) as Gc';
      replace (A + 4 * tx_table X + 2) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  rewrite put2_pack in Gc by lia. change (320 mod 256) with 64 in Gc. change (320 / 256) with 1 in Gc. clear Rc0 Rc1.
  set (tb1 := arr_set tb (tx_table X) (code_pack 64 1 0)) in Gc.
  pose proof (av32_zlength tb1 1444 ltac:(lia)) as L32. pose proof (arr_len_set tb (tx_table X) (code_pack 64 1 0)) as LT1. fold tb1 in LT1.
  assert (TYT1 : ty32 tb1) by (apply ty32_set; [exact TYT| apply code_pack_ty]).

  zs. zs. zs. zs. ustep PC_IT_TRAP. zs. zs. if_false. zs. zs.

  zs. zs. zs. zs. if_false. zs. zs. zs. zs. zs. if_false. zs.
  pose proof (TYT1 (tx_table X + 1)) as Rc0.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X + 1) 0 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_h0 m0 A tb1 1444 (tx_table X + 1) w 320 Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
      replace (A + 4 * (tx_table X + 1)) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  pose proof (av32_zlength (arr_set tb1 (tx_table X + 1) (put_h0 (arr_get tb1 (tx_table X + 1)) 320)) 1444 ltac:(lia)) as L32.
  pose proof (put_h0_range (arr_get tb1 (tx_table X + 1)) 320 Rc0) as Rc1.
  pose proof (u32arr_store_ok_part _ A _ (tx_table X + 1) 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_h1 m0 A tb1 1444 (tx_table X + 1) _ w 0 Gc ltac:(lia) ltac:(lia) Rc1 ltac:(reflexivity)) as Gc';
      replace (A + 4 * (tx_table X + 1) + 2) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  rewrite put2_pack in Gc by lia. change (320 mod 256) with 64 in Gc. change (320 / 256) with 1 in Gc. clear Rc0 Rc1.
  set (tb2 := arr_set tb1 (tx_table X + 1) (code_pack 64 1 0)) in Gc.
  pose proof (av32_zlength tb2 1444 ltac:(lia)) as L32. pose proof (arr_len_set tb1 (tx_table X + 1) (code_pack 64 1 0)) as LT2. fold tb2 in LT2.

  zs. zs. zs. if_true. zs. unfold tx_bitsA. destruct (tx_dsel X) eqn:ED; zs.
  all: subst A; subst tb2; subst tb1.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
    pose proof (isT_munch bsegs m mf _ _ _ GT MUa ltac:(cbn [disjoint_from]; lia)) as GT';
    pose proof (ilens_munch bsegs m mf _ _ _ Gl2 MUa ltac:(cbn [disjoint_from]; lia)) as Gl';
    assert (Gwin' : iwin bsegs mf (tx_L X) (tx_s X)) by (apply (iwin_munch bsegs m mf _ _ _ Gwin MUa); intros NE; cbn [disjoint_from]; destruct LAY as (_ & _ & _ & _ & _ & LW'); destruct (LW' NE) as (_ & AP & _); unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in AP; lia) end.
  all: apply evt_done; eapply (itab_postA_intro X) with (ret := 0) (s' := it_res_state (tx_s X) (tx_dsel X) (arr_set (arr_set tb (tx_table X) (code_pack 64 1 0)) (tx_table X + 1) (code_pack 64 1 0)) (tx_table X + 2) 1 wk);
    [reflexivity| apply it_result_eq; exact CALL| | exact MI| exact MU| exact WM].
  all: apply IST_result; [exact XO'| | exact GT'| exact Gl'| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact Gwin'| exact LW| rewrite !arr_len_set; exact LT].
  all: unfold isA, it_res_state, W5N.P.Z_infl_iface.it_bits_set; rewrite ED; unfold isA_cells; ired; close_cells GA.
Qed.
End NOSYM.
