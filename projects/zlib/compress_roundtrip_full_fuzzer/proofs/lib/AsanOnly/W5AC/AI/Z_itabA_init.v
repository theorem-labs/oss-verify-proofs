(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_init.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_init.v,
  source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_itab_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_next.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ItableModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.ItableModel2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_itab_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_trip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.A.ZA_itab_safe29.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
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
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Section INIT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- ty16 _ => fail | |- ty32 _ => fail end).

(* [A14] g-residue 11-11: at 1.4's INIT (       ) the switch has already loaded a1 = slot 88 (&state->next) and
   t4 = match; INIT itself stores t4 to slot 72 (1.3.1 stored match in the switch and loaded slot 88 at INIT) *)
Lemma itab_init : forall X root max min cnt ofs wk tb (m : mem) j24 j32 j56 j64 j72 j80
    (x1 x5 x6 x7 x10 x16 x17 x24 x25 x28 x29 x30 x31 : word),
  ITM X (it_loc (C8 (wz (tx_fD X))) (C8 (wz (tx_fL X))) (CB 8 j24) (CB 8 j32) (C8 (wz (tx_extraA X))) (C8 (wz (tx_baseA X)))
                (CB 8 j56) (CB 8 j64) (CB 8 j72) (CB 8 j80) X) cnt ofs wk tb m ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= min <= 15 -> 0 <= tx_table X ->
  ty16 cnt -> arr_len cnt = 16 -> ty32 tb -> arr_len tb = 1444 -> ty16 wk -> arr_len wk = 288 ->
  it_loop_ok (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444
             (itm_st0 min (tx_table X) root cnt tb wk) = true ->
  ZA_itab_safe29.it_loop29 (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max)
             (itm_st0 min (tx_table X) root cnt tb wk) = true ->   (* [A14] g-residue 11-11 lext (B) *)
  tx_call X = it_fin (tx_table X) root (tx_bits X)
                (it_loop_n (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (tx_codes X + 1) (itm_st0 min (tx_table X) root cnt tb wk)) ->
  x29 = wz (tx_match X) ->
  evt asegs (itab_postA X)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 (wz (il_As (tx_L X) + 160)) (wz (tx_bitsSh X)) (wz root) (wz max) (wz min) x16 x17
             (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (tx_Fr X + 32)) x24 x25
             (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_INIT) (tx_fc X) None m (seg_rom asegs)).
Proof using AF.
  intros until x31; intros TM XO XR IST0 Rroot Rmax Rmin Rtab TYC LC TYT LT TYW LW OK L29 CALL E29. subst x29. pose proof XO as XO'.
  destruct TM as [LOC OFS CNT Gw Gc ZC ZO MI MU WM]. unfold it_loc in LOC. unfold tx_W1 in MU. unfold tx_tabSh, tx_bitsSh in *.
  pose proof (av16s_zlength ofs 1 15 ltac:(lia)) as L16o. pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c.
  unfold u16arr in Gw. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
  destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (isA_munch haII asegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA.
  unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
  pose proof (pow2_root_bounds root Rroot) as Pr.
  (* [A14] 1.4: no ld a0,88(s1) at INIT (a1 holds it); one more store, sd t4,72(s1) *)
  unfold PC_IT_INIT. zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. zs. zs. zs. rewrite sllw_1 by lia. zs. zs. zs. zs. zs. zs.
  zs. rewrite sllw_1 by lia. zs. zs. zs.
  eapply (itab_loop RT AF Σ (Z.to_nat (tx_codes X + 1)) X root max (itm_st0 min (tx_table X) root cnt tb wk) (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ | | | exact XO'| exact XR| exact IST0| exact Rroot| exact Rmax| exact OK| exact L29| rewrite Z2Nat.id by lia; exact CALL].
  - unfold itm_st0. cbn [t_count t_work t_tbl]. unfold PC_IT_TRIP. itl_close.
  - unfold TREGS, itm_st0. cbn [t_len t_curr t_next t_huff t_drop t_low t_used t_sym l15 u80 l30 l24 l17 l29 u64 u32 l31].
    rewrite itm_used_pow2 by lia. unfold lowx. rewrite Z.eqb_refl. splits; try reflexivity; try treg.
  - unfold LINV, itm_st0. cbn [t_drop t_low t_next t_count t_tbl t_work]. rewrite Z.eqb_refl. splits; try assumption; try lia.
Qed.

Lemma itab_type : forall X root max min cnt ofs wk tb (m : mem) j8 j16 j24 j32 j40 j48 j56 j64 j72 j80
    (x1 x5 x6 x7 x10 x11 x16 x17 x25 x28 x29 x30 x31 : word),
  ITM X (it_loc (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) (CB 8 j72) (CB 8 j80) X) cnt ofs wk tb m ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= min <= 15 -> 0 <= tx_table X ->
  ty16 cnt -> arr_len cnt = 16 -> ty32 tb -> arr_len tb = 1444 -> ty16 wk -> arr_len wk = 288 ->
  (it_not_enough (tx_ty X) (itm_used root) = true -> tx_call X = (1, tb, tx_table X, tx_bits X, wk)) ->
  (it_not_enough (tx_ty X) (itm_used root) = false ->
   it_loop_ok (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444
             (itm_st0 min (tx_table X) root cnt tb wk) = true /\
   ZA_itab_safe29.it_loop29 (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max)
             (itm_st0 min (tx_table X) root cnt tb wk) = true /\
   tx_call X = it_fin (tx_table X) root (tx_bits X)
                (it_loop_n (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (tx_codes X + 1) (itm_st0 min (tx_table X) root cnt tb wk))) ->
  evt asegs (itab_postA X)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 (wz (tx_bitsSh X)) (wz root) (wz max) (wz min) x16 x17
             (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (tx_Fr X + 32)) (wz (ity_code (tx_ty X))) x25
             (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_TYPE) (tx_fc X) None m (seg_rom asegs)).
Proof using AF.
  intros until x31; intros TM XO XR IST0 Rroot Rmax Rmin Rtab TYC LC TYT LT TYW LW NOSP LP. pose proof XO as XO'.
  destruct TM as [LOC OFS CNT Gw Gc ZC ZO MI MU WM]. unfold it_loc in LOC. unfold tx_W1 in MU.
  pose proof (av16s_zlength ofs 1 15 ltac:(lia)) as L16o. pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c.
  unfold u16arr in Gw. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
  destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof LOC as [[WF _] _]. cbn in WF. destruct WF as (L8 & L16 & L24 & Lj32 & L40 & L48 & L56 & L64 & L72 & L80 & _).
  rewrite itm_used_pow2 in NOSP, LP by lia. pose proof (enough_root root Rroot) as [ER1 ER2].
  (* [A14] g-residue 11-11: 1.4's switch (       ): li a0,2; beq s8,a0 -> DISTS (inline,        ); li a0,1;
     ld a1,88(s1); beq s8,a0 -> LENS (       ); bnez s8 -> default (unreachable); CODES falls through.  match goes to
     t4 (stored to slot 72 at INIT); extra -> slot 40, base -> slot 48; CODES stores base = extra = 0.  The LENS / DISTS
     room check (root > 9 -> return 1) sits in the switch at 1.4. *)
  unfold PC_IT_TYPE. destruct (ity_code_cases (tx_ty X)) as [[EC TY]|[[EC TY]|[EC TY]]]; rewrite EC.
  -
    assert (EN : it_not_enough (tx_ty X) (2 ^ root) = false) by (rewrite TY; reflexivity). rewrite EN in NOSP, LP.
    destruct (LP eq_refl) as [OK [L29 CALL]].
    zs. zs. if_false. zs. zs. zs. if_false. zs. if_false. zs. zs. zs. zs. zs. zs.
    eapply itab_init; [| exact XO'| exact XR| exact IST0| exact Rroot| exact Rmax| exact Rmin| exact Rtab| exact TYC| exact LC| exact TYT| exact LT| exact TYW| exact LW| exact OK| exact L29| exact CALL| unfold tx_match; rewrite TY; reflexivity].
    split; [| exact OFS| exact CNT| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM].
    unfold it_loc, tx_match, tx_extraA, tx_baseA, tx_fD, tx_fL. rewrite TY. cbn [it_match]. eassumption.
  -
    assert (EN : it_not_enough (tx_ty X) (2 ^ root) = (9 <? root)) by (rewrite TY; unfold it_not_enough, ENOUGH_LENS; exact ER1). rewrite EN in NOSP, LP.
    zs. zs. if_false. zs. zs. zs. if_true. zs. zs. br_cases K.
    {
      specialize (NOSP ltac:(apply Z.ltb_lt; lia)).
      eapply (itab_ret_exit X); [split; [exact LOC| exact OFS| exact CNT| exact Gw| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM]
        | exact XO'| exact IST0| exact LW| exact LT| exact NOSP| reflexivity]. }
    destruct (LP ltac:(apply Z.ltb_ge; lia)) as [OK [L29 CALL]].
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    eapply itab_init; [| exact XO'| exact XR| exact IST0| exact Rroot| exact Rmax| exact Rmin| exact Rtab| exact TYC| exact LC| exact TYT| exact LT| exact TYW| exact LW| exact OK| exact L29| exact CALL| unfold tx_match; rewrite TY; reflexivity].
    split; [| exact OFS| exact CNT| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM].
    unfold it_loc, tx_match, tx_extraA, tx_baseA, tx_fD, tx_fL, Z_LEXT, Z_LBASE. rewrite TY. cbn [it_match]. eassumption.
  -
    assert (EN : it_not_enough (tx_ty X) (2 ^ root) = (9 <? root)) by (rewrite TY; unfold it_not_enough, ENOUGH_DISTS; exact ER2). rewrite EN in NOSP, LP.
    zs. zs. if_true. zs. zs. zs. br_cases K.
    { specialize (NOSP ltac:(apply Z.ltb_lt; lia)).
      eapply (itab_ret_exit X); [split; [exact LOC| exact OFS| exact CNT| exact Gw| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM]
        | exact XO'| exact IST0| exact LW| exact LT| exact NOSP| reflexivity]. }
    destruct (LP ltac:(apply Z.ltb_ge; lia)) as [OK [L29 CALL]].
    zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    eapply itab_init; [| exact XO'| exact XR| exact IST0| exact Rroot| exact Rmax| exact Rmin| exact Rtab| exact TYC| exact LC| exact TYT| exact LT| exact TYW| exact LW| exact OK| exact L29| exact CALL| unfold tx_match; rewrite TY; reflexivity].
    split; [| exact OFS| exact CNT| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM].
    unfold it_loc, tx_match, tx_extraA, tx_baseA, tx_fD, tx_fL, Z_DEXT, Z_DBASE. rewrite TY. cbn [it_match]. eassumption.
Qed.
End INIT.
