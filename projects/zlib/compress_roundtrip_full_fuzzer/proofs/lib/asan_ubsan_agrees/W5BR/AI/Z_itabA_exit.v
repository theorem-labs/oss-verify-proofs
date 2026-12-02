(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                      md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_exit.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_exit.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_exit.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_exit.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_itab_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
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

Section EXIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma itab_ret_exit' : forall X wk tb ret (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word),
  u16arr bsegs m (il_As (tx_L X) + 808) (av16 wk 288) -> u32arr bsegs m (il_As (tx_L X) + 1384) (av32 tb 1444) ->
  mem_inv bsegs m -> munch (tx_W1 X) (tx_m0 X) m -> wmono bsegs (tx_m0 X) m ->
  itx_okA X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  tx_call X = (ret, tb, tx_table X, tx_bits X, wk) -> x10 = wz ret ->
  evt bsegs (itab_postA X)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31) (tx_F X) (wz PC_IT_EPI) ((Fcsr0.fcv (tx_fc X))) None m (seg_rom bsegs)).
Proof.
  intros until x31; intros Gw Gc MI MU WM XO IST0 LW LT CALL E10.
  pose proof (isA_munch haII bsegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO)) as GA.
  pose proof (isT_munch bsegs (tx_m0 X) m _ _ _ (ist_T _ _ _ _ _ IST0) MU (W1_apart_T X XO)) as GT.
  pose proof (ilens_munch bsegs (tx_m0 X) m _ _ _ (ist_lens _ _ _ _ _ IST0) MU (W1_apart_lens X XO)) as Gl.
  assert (Gwin : iwin bsegs m (tx_L X) (tx_s X)).
  { apply (iwin_munch bsegs (tx_m0 X) m _ _ _ (ist_win _ _ _ _ _ IST0) MU). intros NE.
    pose proof (xo_win X XO NE) as [W1 W2]. pose proof (xo_As X XO). pose proof (xo_Fr X XO). pose proof (xo_lo X XO).
    destruct (ist_lay _ _ _ _ _ IST0) as (_ & _ & _ & _ & _ & LW'). destruct (LW' NE) as (_ & AP & _).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart, tx_W1 in *. cbn [disjoint_from].
    pose proof (iwsz_nonneg (tx_s X)). lia. }   (* [N4a] *)
  apply evt_done.
  eapply (itab_postA_intro X) with (ret := ret) (s' := it_res_state (tx_s X) (tx_dsel X) tb (tx_table X) (tx_bits X) wk);
    [exact E10| apply it_result_eq; exact CALL| | exact MI| eapply munch_weaken; [apply tx_W1_sub| exact MU]| exact WM].
  apply IST_result; [exact XO| apply isA_result_same; exact GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact LW| exact LT].
Qed.

Lemma itab_ret_exit : forall X loc cnt ofs wk tb ret (m : mem) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word),
  ITM X loc cnt ofs wk tb m ->
  itx_okA X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  tx_call X = (ret, tb, tx_table X, tx_bits X, wk) -> x10 = wz ret ->
  evt bsegs (itab_postA X)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31) (tx_F X) (wz PC_IT_EPI) ((Fcsr0.fcv (tx_fc X))) None m (seg_rom bsegs)).
Proof.
  intros until x31; intros TM XO IST0 LW LT CALL E10. destruct TM as [LOC OFS CNT Gw Gc ZC ZO MI MU WM].
  eapply itab_ret_exit'; [exact Gw| exact Gc| exact MI| exact MU| exact WM| exact XO| exact IST0| exact LW| exact LT| exact CALL| exact E10].
Qed.

Lemma itab_fail_exit : forall X root max q cnt wk tb ms,
  ITL X root max PC_IT_EPI q cnt wk tb ms -> l10 q = wz 1 ->
  itx_okA X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> arr_len wk = 288 -> arr_len tb = 1444 ->
  tx_call X = (1, tb, tx_table X, tx_bits X, wk) ->
  evt bsegs (itab_postA X) ms.
Proof.
  intros X root max q cnt wk tb ms HL E10 XO IST0 LW LT CALL.
  destruct q as [x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104].
  destruct HL as (m & ofs & -> & TM). cbn [l10] in E10. cbn [l1 l5 l6 l7 l10 l11 l12 l16 l17 l25 l28 l29 l30 l31 u40 u56 u88 u96 u104] in TM.
  eapply itab_ret_exit; [exact TM| exact XO| exact IST0| exact LW| exact LT| exact CALL| exact E10].
Qed.

Lemma land_ones32 : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof. intros x H. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. change (2^32) with 4294967296. lia. Qed.
Lemma shl2 : forall x, x ≪ 2 = 4 * x.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. lia. Qed.

Lemma itab_done_tail : forall X root max cnt wk tb ms used x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_TAIL (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms -> s40 = wz used ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 0 <= used < 65536 -> 0 <= tx_table X <= 1444 ->
  arr_len wk = 288 -> arr_len tb = 1444 ->
  tx_call X = (0, tb, tx_table X + used, root, wk) ->
  evt bsegs (itab_postA X) ms.
Proof using AF.
  intros until s104; intros HL E40 XO XR IST0 Rroot Rused Rtab LW LT CALL. pose proof XO as XO'.
  itl_open HL; subst s40; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].

  pose proof (isA_munch haII bsegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA.
  pose proof (isT_munch bsegs (tx_m0 X) m _ _ _ (ist_T _ _ _ _ _ IST0) MU (W1_apart_T X XO')) as GT.
  pose proof (ilens_munch bsegs (tx_m0 X) m _ _ _ (ist_lens _ _ _ _ _ IST0) MU (W1_apart_lens X XO')) as Gl.
  assert (Gwin : iwin bsegs m (tx_L X) (tx_s X)).
  { apply (iwin_munch bsegs (tx_m0 X) m _ _ _ (ist_win _ _ _ _ _ IST0) MU). intros NE. pose proof (XWIN NE) as [W1 W2].
    destruct LAY as (_ & _ & _ & _ & _ & LW'). destruct (LW' NE) as (_ & AP & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in AP. cbn [disjoint_from]. lia. }
  pose proof (munch_refl [(il_As (tx_L X) + 136, il_As (tx_L X) + 144); (il_As (tx_L X) + 160, il_As (tx_L X) + 168)] m) as MUa.
  apply (munch_weaken _ _ _ _ (tx_W1_sub X)) in MU. unfold tx_W1, tx_W in MU.
  itx_amW AF XR.
  unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
  pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  unfold PC_IT_TAIL at 1.

  zs. zs. zs. if_false.

  zs. zs. zs. zs. zs. rewrite zext32_x4' by lia. zs.
  ustep PC_IT_TRAP. zs. zs. zs. ustep PC_IT_TRAP.

  zs. zs. zs. if_false.
  zs. rewrite land_ones32 by lia. zs. rewrite shl2. zs. zs. zs.

  unfold tx_bitsA. destruct (tx_dsel X) eqn:ED; (zs; zs; if_false; zs; zs).
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
    pose proof (isT_munch bsegs m mf _ _ _ GT MUa ltac:(cbn [disjoint_from]; lia)) as GT';
    pose proof (ilens_munch bsegs m mf _ _ _ Gl MUa ltac:(cbn [disjoint_from]; lia)) as Gl';
    assert (Gwin' : iwin bsegs mf (tx_L X) (tx_s X)) by (apply (iwin_munch bsegs m mf _ _ _ Gwin MUa); intros NE; cbn [disjoint_from]; destruct LAY as (_ & _ & _ & _ & _ & LW'); destruct (LW' NE) as (_ & AP & _); unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in AP; lia) end.
  all: apply evt_done; eapply (itab_postA_intro X) with (ret := 0) (s' := it_res_state (tx_s X) (tx_dsel X) tb (tx_table X + used) root wk);
    [reflexivity| apply it_result_eq; exact CALL| | exact MI| exact MU| exact WM].
  all: apply IST_result; [exact XO'| | exact GT'| exact Gl'| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact Gwin'| exact LW| exact LT].
  all: unfold isA, it_res_state, W5N.P.Z_infl_iface.it_bits_set; rewrite ED; unfold isA_cells; ired; close_cells GA.
Qed.
Lemma lor_shl8_64 : forall b, 0 <= b -> Z.lor (b * 256) 64 = b * 256 + 64.
Proof. intros b Hb. change 256 with (2 ^ 8). apply lor_hi_lo; lia. Qed.
Lemma shr16_shl8 : forall b, 0 <= b < 256 -> (b * 256 + 64) ≫ 16 = 0.
Proof. intros b Hb. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. change (2 ^ 16) with 65536. lia. Qed.
Lemma pack_mod_div : forall b, 0 <= b -> (b * 256 + 64) mod 256 = 64 /\ (b * 256 + 64) / 256 = b.
Proof. intros b Hb. Z.div_mod_to_equations. lia. Qed.

Lemma itab_done : forall X root max cnt wk tb ms (huff next bits used : Z) x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104,
  ITL X root max PC_IT_DONE (mkLS x1 x5 x6 x7 x10 x11 x12 x16 x17 x25 x28 x29 x30 x31 s40 s56 s88 s96 s104) cnt wk tb ms ->
  x1 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x28 = wz huff -> s56 = wz (bits * 256) -> s40 = wz used ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 0 <= used < 65536 -> 0 <= tx_table X <= 1444 ->
  0 <= huff < 65536 -> 0 <= bits <= 15 -> 0 <= next -> (huff <> 0 -> next + huff < 1444) ->
  arr_len wk = 288 -> arr_len tb = 1444 -> ty32 tb ->
  tx_call X = (0, (if negb (huff =? 0) then arr_set tb (next + huff) (code_pack 64 bits 0) else tb), tx_table X + used, root, wk) ->
  evt bsegs (itab_postA X) ms.
Proof using AF.
  intros until s104; intros HL E1 E28 E56 E40 XO XR IST0 Rroot Rused Rtab Rhuff Rbits Rnext Rroom LW LT TYT CALL. pose proof XO as XO'.
  itl_open HL; subst x1 x28 s56 s40; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  unfold PC_IT_DONE at 1. zs. br_cases K.
  -
    replace (huff =? 0) with true in CALL by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in CALL.
    eapply itab_done_tail; [unfold PC_IT_TAIL; itl_close| reflexivity| exact XO'| exact XR| exact IST0| exact Rroot| exact Rused| exact Rtab| exact LW| exact LT| exact CALL].
  - replace (huff =? 0) with false in CALL by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in CALL. specialize (Rroom ltac:(lia)).
    set (idx := next + huff). set (A := il_As (tx_L X) + 1384) in *.
    pose proof (TYT idx) as Rc0. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
    ustep PC_IT_TRAP. zs. zs. rewrite zext32_x4' by lia. zs. ustep PC_IT_TRAP. ustep PC_IT_TRAP.
    zs. rewrite land_ones32 by lia. zs. rewrite shl2. zs.

    zs. zs. zs. zs. if_false. zs. zs. zs. zs. zs. if_false.

    zs. zs. rewrite lor_shl8_64 by lia. zs. rewrite shr16_shl8 by lia.
    pose proof (pack_mod_div bits ltac:(lia)) as [PM PD].
    pose proof (u32arr_store_ok_part m A (av32 tb 1444) idx 0 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_h0 m0 A tb 1444 idx w (bits * 256 + 64) Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
        replace (A + 4 * idx) with E in Gc' by lia end.
    clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
    pose proof (av32_zlength (arr_set tb idx (put_h0 (arr_get tb idx) (bits * 256 + 64))) 1444 ltac:(lia)) as L32.
    pose proof (put_h0_range (arr_get tb idx) (bits * 256 + 64) Rc0) as Rc1.
    pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
        let E := addr_expr a0 in
        pose proof (av32_put_h1 m0 A tb 1444 idx _ w 0 Gc ltac:(lia) ltac:(lia) Rc1 ltac:(reflexivity)) as Gc';
        replace (A + 4 * idx + 2) with E in Gc' by lia end.
    clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
    rewrite put2_pack in Gc by lia. rewrite PM, PD in Gc. clear Rc0 Rc1.
    subst idx A. eapply itab_done_tail; [unfold PC_IT_TAIL; itl_close| reflexivity| exact XO'| exact XR| exact IST0| exact Rroot| exact Rused| exact Rtab| exact LW| rewrite arr_len_set; exact LT| exact CALL].
Qed.
End EXIT.
