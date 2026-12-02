(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                      md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_init.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_init.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_init.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_head.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_next.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Rnd.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_itab_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_ldefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_trip.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.ZA_itab_safe29.   (* [B14]             the lext (B) loop bound, as the ASan 1.4 init *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.   (* [N4a]         P4: as the W5A twin; MS's fcsr is fcsr0 *)
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.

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

Lemma loc56_recast : forall (m : mem) A c24 c32 c40 c48 (j56 : list byte) post,
  rw_cells bsegs m A (c24 :: c32 :: c40 :: c48 :: CB 8 j56 :: post) -> rw_cells bsegs m A (c24 :: c32 :: c40 :: c48 :: C8 (le_bytes_to_word j56) :: post).
Proof.
  intros m A c24 c32 c40 c48 j56 post H. pose proof H as [[W _] _].
  cbn [cells_wf] in W. destruct W as (W1 & W2 & W3 & W4 & L56 & W6).
  apply (rw_cells_recastG bsegs m A _ _ H).
  - cbn [cells_wf]. repeat split; try assumption; exact I.
  - cbn [cells_bytes cbytes]. rewrite (le8_le_bytes_to_word j56 L56). reflexivity.
Qed.
(* [B14]                        at 1.4 B the loop's slot-56 variable lives in slot 64, the 7th cell of the frame record
   that starts at 16 *)
Lemma loc64_recast : forall (m : mem) A c16 c24 c32 c40 c48 c56 (j64 : list byte) post,
  rw_cells bsegs m A (c16 :: c24 :: c32 :: c40 :: c48 :: c56 :: CB 8 j64 :: post) -> rw_cells bsegs m A (c16 :: c24 :: c32 :: c40 :: c48 :: c56 :: C8 (le_bytes_to_word j64) :: post).
Proof.
  intros m A c16 c24 c32 c40 c48 c56 j64 post H. pose proof H as [[W _] _].
  cbn [cells_wf] in W. destruct W as (W0 & W1 & W2 & W3 & W4 & W5 & L64 & W6).
  apply (rw_cells_recastG bsegs m A _ _ H).
  - cbn [cells_wf]. repeat split; try assumption; exact I.
  - cbn [cells_bytes cbytes]. rewrite (le8_le_bytes_to_word j64 L64). reflexivity.
Qed.

Section INIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- ty16 _ => fail | |- ty32 _ => fail end).

(* [B14]                        at 1.4 B's INIT (       ) the switch has stored extra (slot 16), base (48), the flag (56)
   and match (72), and the check block tabSh (24); slot 64 (the loop's 1.3.1 slot-56 variable) is still junk *)
Lemma itab_init : forall X root max min cnt ofs wk tb (m : mem) j32 j40 j64 j80 j88 j96 j104 j112
    (x5 x6 x7 x11 x16 x17 x23 x25 x28 x29 x30 x31 : word),
  ITM X (it_loc (C8 (wz (tx_extraA X))) (C8 (wz (tx_tabSh X))) (CB 8 j32) (CB 8 j40) (C8 (wz (tx_baseA X))) (C8 (wz (tx_fLD X))) (CB 8 j64) (C8 (wz (tx_match X)))
                (CB 8 j80) (CB 8 j88) (CB 8 j96) (CB 8 j104) (CB 8 j112) X) cnt ofs wk tb m ->
  x23 = wz (ity_code (tx_ty X)) ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= min <= 15 -> 0 <= tx_table X <= 1444 ->
  ty16 cnt -> arr_len cnt = 16 -> ty32 tb -> arr_len tb = 1444 -> ty16 wk -> arr_len wk = 288 ->
  it_loop_ok (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444
             (itm_st0 min (tx_table X) root cnt tb wk) = true ->
  ZA_itab_safe29.it_loop29 (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max)
             (itm_st0 min (tx_table X) root cnt tb wk) = true ->   (* [B14] lext (B) *)
  tx_call X = it_fin (tx_table X) root (tx_bits X)
                (it_loop_n (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (tx_codes X + 1) (itm_st0 min (tx_table X) root cnt tb wk)) ->
  evt bsegs (itab_postA X)
    (MS (mkR (wz (il_As (tx_L X) + 1384 + 4 * tx_table X)) (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) (wz 1) x11 (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) x16 x17
             (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) x23 (wz (tx_Fr X + 32)) x25
             (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_INIT) (tx_fc X) None m (seg_rom bsegs)).
Proof using AF.
  intros until x31; intros TM E23 XO XR IST0 Rroot Rmax Rmin Rtab TYC LC TYT LT TYW LW OK L29 CALL. pose proof XO as XO'. subst x23.
  destruct TM as [LOC OFS CNT Gw Gc ZC ZO MI MU WM]. unfold it_loc in LOC. unfold tx_W1 in MU. unfold tx_tabSh, tx_bitsSh in *.
  pose proof (av16s_zlength ofs 1 15 ltac:(lia)) as L16o. pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c.
  unfold u16arr in Gw. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
  destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (pow2_root_bounds root Rroot) as Pr.
  unfold PC_IT_INIT. zs. zs. zs. zs. rewrite sllw_1 by lia. zs. rewrite zb_lxor_ones by lia. zs. zs. rewrite zb_lxor_ones by lia. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
  lazymatch goal with H : rw_cells _ _ (tx_spa X + 16) _ |- _ => apply loc64_recast in H end.
  change (18446744073709551615 - (il_As (tx_L X) + 808)) with (cpl (il_As (tx_L X) + 808)) in *.
  change (18446744073709551615 - (tx_Fr X + 32)) with (cpl (tx_Fr X + 32)) in *.
  eapply (itab_loop RT AF Σ (Z.to_nat (tx_codes X + 1)) X root max (itm_st0 min (tx_table X) root cnt tb wk) (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ | | | exact XO'| exact XR| exact IST0| exact Rroot| exact Rmax| exact OK| exact L29| rewrite Z2Nat.id by lia; exact CALL].
  - unfold itm_st0. cbn [t_count t_work t_tbl]. unfold PC_IT_TRIP. itl_close.
  - unfold TREGS, itm_st0. cbn [t_len t_curr t_next t_huff t_drop t_low t_used t_sym l25 u96 l1 l28 l17 u88 u40 u104 l10 l12].
    rewrite itm_used_pow2 by lia. unfold lowx. rewrite Z.eqb_refl. splits; try reflexivity; try treg.
  - unfold LINV, itm_st0. cbn [t_drop t_low t_next t_count t_tbl t_work]. rewrite Z.eqb_refl. splits; try assumption; try lia.
Qed.

Lemma ity_code_cases : forall ty, (ity_code ty = 0 /\ ty = CODES) \/ (ity_code ty = 1 /\ ty = LENS) \/ (ity_code ty = 2 /\ ty = DISTS).
Proof. intros [| |]; cbn; tauto. Qed.

Lemma itab_type : forall X root max min cnt ofs wk tb (m : mem) j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112
    (x1 x5 x6 x7 x10 x11 x16 x17 x25 x28 x29 x30 x31 : word),
  ITM X (it_loc (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) (CB 8 j72) (CB 8 j80) (CB 8 j88) (CB 8 j96) (CB 8 j104) (CB 8 j112) X) cnt ofs wk tb m ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> 1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= min <= 15 -> 0 <= tx_table X <= 1444 ->
  ty16 cnt -> arr_len cnt = 16 -> ty32 tb -> arr_len tb = 1444 -> ty16 wk -> arr_len wk = 288 ->
  (it_not_enough (tx_ty X) (itm_used root) = true -> tx_call X = (1, tb, tx_table X, tx_bits X, wk)) ->
  (it_not_enough (tx_ty X) (itm_used root) = false ->
   it_loop_ok (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) 288 320 1444
             (itm_st0 min (tx_table X) root cnt tb wk) = true /\
   ZA_itab_safe29.it_loop29 (Z.to_nat (tx_codes X + 1)) (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max)
             (itm_st0 min (tx_table X) root cnt tb wk) = true /\
   tx_call X = it_fin (tx_table X) root (tx_bits X)
                (it_loop_n (itm_ctx (tx_ty X) (tx_lens X) (tx_lofs X) (tx_table X) root max) (tx_codes X + 1) (itm_st0 min (tx_table X) root cnt tb wk))) ->
  evt bsegs (itab_postA X)
    (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) x10 x11 (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) x16 x17
             (wz (tx_Fr X)) (wz (tx_bitsA X)) (wz SHB) (wz (il_As (tx_L X) + 808)) (wz (tx_lensA X)) (wz (ity_code (tx_ty X))) (wz (tx_Fr X + 32)) x25
             (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_TYPE) (tx_fc X) None m (seg_rom bsegs)).
Proof using AF.
  intros until x31; intros TM XO XR IST0 Rroot Rmax Rmin Rtab TYC LC TYT LT TYW LW NOSP LP. pose proof XO as XO'.
  destruct TM as [LOC OFS CNT Gw Gc ZC ZO MI MU WM]. unfold it_loc in LOC. unfold tx_W1 in MU. unfold tx_tabSh, tx_bitsSh in *.
  pose proof (av16s_zlength ofs 1 15 ltac:(lia)) as L16o. pose proof (av16_zlength cnt 16 ltac:(lia)) as L16c.
  unfold u16arr in Gw. pose proof (av16_zlength wk 288 ltac:(lia)) as L16w. pose proof (av32_zlength tb 1444 ltac:(lia)) as L32.
  destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (isA_munch haII bsegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA.
  unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
  rewrite itm_used_pow2 in NOSP, LP by lia. pose proof (enough_root root Rroot) as [ER1 ER2]. pose proof (pow2_root_bounds root Rroot) as Pr.
  unfold PC_IT_TYPE. destruct (ity_code_cases (tx_ty X)) as [[EC TY]|[[EC TY]|[EC TY]]]; rewrite EC.
  -
    assert (EN : it_not_enough (tx_ty X) (2 ^ root) = false) by (rewrite TY; reflexivity). rewrite EN in NOSP, LP.
    destruct (LP eq_refl) as [OK [L29 CALL]].
    (* [B14]             1.4's switch (       ): li a0,2; beq s7,a0 -> DISTS (       ); li a1,1; li a0,1; sd a0,56 (the
       flag); beq s7,a1 -> LENS (       ); bnez s7 -> default (unreachable); CODES (       ) stores base = flag =
       extra = 0 and match = 20, then the same check block (       ) as 1.3.1 *)
    zs. zs. if_false. zs. zs. zs. zs. if_false. zs. if_false. zs. zs. zs. zs. zs. zs.

    zs. ustep PC_IT_TRAP. zs. zs. ustep PC_IT_TRAP. zs. zs. zs. zs. zs. zs. if_false. zs. ustep PC_IT_TRAP. zs. zs. zs.
    zs. if_true. zs. zs. if_true. ustep PC_IT_TRAP.
    eapply itab_init; [| rewrite EC; reflexivity| exact XO'| exact XR| exact IST0| exact Rroot| exact Rmax| exact Rmin| exact Rtab| exact TYC| exact LC| exact TYT| exact LT| exact TYW| exact LW| exact OK| exact L29| exact CALL].
    split; [| exact OFS| exact CNT| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM].
    unfold it_loc, tx_match, tx_extraA, tx_baseA, tx_fLD, tx_tabSh. rewrite TY. cbn [it_match]. eassumption.
  -
    assert (EN : it_not_enough (tx_ty X) (2 ^ root) = (9 <? root)) by (rewrite TY; unfold it_not_enough, ENOUGH_LENS; exact ER1). rewrite EN in NOSP, LP.
    zs. zs. if_false. zs. zs. zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    zs. ustep PC_IT_TRAP. zs. zs. ustep PC_IT_TRAP. zs. zs. zs. zs. zs. zs. if_false. zs. ustep PC_IT_TRAP. zs. zs. zs.
    zs. if_false. zs. zs. br_cases K.
    {
      specialize (NOSP ltac:(apply Z.ltb_lt; lia)).
      eapply (itab_ret_exit X); [split; [eassumption| exact OFS| exact CNT| exact Gw| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM]
        | exact XO'| exact IST0| exact LW| exact LT| exact NOSP| reflexivity]. }
    destruct (LP ltac:(apply Z.ltb_ge; lia)) as [OK [L29 CALL]].
    zs. zs. if_true. ustep PC_IT_TRAP.
    eapply itab_init; [| rewrite EC; reflexivity| exact XO'| exact XR| exact IST0| exact Rroot| exact Rmax| exact Rmin| exact Rtab| exact TYC| exact LC| exact TYT| exact LT| exact TYW| exact LW| exact OK| exact L29| exact CALL].
    split; [| exact OFS| exact CNT| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM].
    unfold it_loc, tx_match, tx_extraA, tx_baseA, tx_fLD, tx_tabSh, Z_LEXT, Z_LBASE. rewrite TY. cbn [it_match]. eassumption.
  -
    assert (EN : it_not_enough (tx_ty X) (2 ^ root) = (9 <? root)) by (rewrite TY; unfold it_not_enough, ENOUGH_DISTS; exact ER2). rewrite EN in NOSP, LP.
    zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
    zs. ustep PC_IT_TRAP. zs. zs. ustep PC_IT_TRAP. zs. zs. zs. zs. zs. zs. if_false. zs. ustep PC_IT_TRAP. zs. zs. zs.
    zs. if_true. zs. zs. if_false. zs. zs. br_cases K.
    + specialize (NOSP ltac:(apply Z.ltb_lt; lia)).
      eapply (itab_ret_exit X); [split; [eassumption| exact OFS| exact CNT| exact Gw| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM]
        | exact XO'| exact IST0| exact LW| exact LT| exact NOSP| reflexivity].
    + destruct (LP ltac:(apply Z.ltb_ge; lia)) as [OK [L29 CALL]].
      ustep PC_IT_TRAP.
      eapply itab_init; [| rewrite EC; reflexivity| exact XO'| exact XR| exact IST0| exact Rroot| exact Rmax| exact Rmin| exact Rtab| exact TYC| exact LC| exact TYT| exact LT| exact TYW| exact LW| exact OK| exact L29| exact CALL].
      split; [| exact OFS| exact CNT| split; [exact (proj1 Gw)| exact (proj2 Gw)]| exact Gc| exact ZC| exact ZO| exact MI| unfold tx_W1; exact MU| exact WM].
      unfold it_loc, tx_match, tx_extraA, tx_baseA, tx_fLD, tx_tabSh, Z_DEXT, Z_DBASE. rewrite TY. cbn [it_match]. eassumption.
Qed.
End INIT.
