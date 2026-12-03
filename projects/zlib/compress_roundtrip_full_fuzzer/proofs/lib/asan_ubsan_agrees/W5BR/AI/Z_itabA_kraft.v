(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                       md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_kraft.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_kraft.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_kraft.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sub.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_offs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.   (* [N4a]         P4: as the W5A twin *)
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

Lemma kraft_flagA : forall ty (max : Z),
  Z.land (Z.b2z (0 <? ity_code ty)) (if max =? 1 then 1 else 0) = Z.b2z (negb (codetype_eqb ty CODES || negb (max =? 1))).
Proof. intros [| |] max; destruct (max =? 1); reflexivity. Qed.
Lemma beq_b2z : forall b, bv_eqb (wz (Z.b2z b)) (wz 0) = negb b.
Proof. intros [|]; reflexivity. Qed.

Section KRAFT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Ltac kst LCK FAIL cnt k k' :=
  lazymatch type of LCK with _ = left_rec _ _ _ ?Ep =>
    zs; rewrite zx16_small by lia; zs; rewrite shl1; zstep; try rewrite (bv_swrap32_id (2 * Ep - arr_get cnt k)) by lia;
    zs; lazymatch goal with |- context [bv_lts (wz ?e) (wz 0)] =>
      rewrite (sltz_small e) by lia; let K := fresh "K" in destruct (Z.ltb_spec e 0) as [K|K];
      [ apply FAIL; rewrite (lc_stop _ cnt _ k Ep e LCK ltac:(lia) ltac:(lia) K); apply reject_none
      | let L := fresh "LCK" in pose proof (lc_next _ cnt _ k k' Ep e LCK ltac:(lia) ltac:(lia) ltac:(lia) K) as L; clear LCK; rename L into LCK ] end end.

Lemma itab_kraft : forall X loc cnt wk tb (m : mem) o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 (max min root : Z)
    (x1 x5 x6 x7 x10 x16 x17 x28 x29 x30 x31 : word),
  ITCM X loc (ofs_junk o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15) cnt wk tb m -> Z.of_nat (cells_size loc) = 112 ->   (* [B14]             14 cells at 1.4 (it_loc gains c16) *)
  itx_okA X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) -> ty16 cnt -> arr_len cnt = 16 -> arr_len wk = 288 -> arr_len tb = 1444 ->
  (itm_reject (tx_ty X) max (it_left_check cnt) = true -> tx_call X = (-1, tb, tx_table X, tx_bits X, wk)) ->
  (itm_reject (tx_ty X) max (it_left_check cnt) = false -> forall x10' x11' x16' x17' : word,
     evt bsegs (itab_postA X)
       (MS (mx_regs X x1 x5 x6 x7 x10' x11' (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) x16' x17' x28 x29 x30 x31) (tx_F X) (wz PC_IT_OFFS) (tx_fc X) None m (seg_rom bsegs))) ->
  evt bsegs (itab_postA X)
    (MS (mx_regs X x1 x5 x6 x7 x10 (wz (if max =? 1 then 1 else 0)) (wz min) (wz (tx_bitsSh X)) (wz root) (wz max) x16 x17 x28 x29 x30 x31)
        (tx_F X) (wz PC_IT_KRAFT) (tx_fc X) None m (seg_rom bsegs)).
Proof.
  intros until x31; intros CM SZ XO IST0 TYC LC LW LT REJ K.
  pose proof XO as XO'. destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold mx_regs in *.
  pose proof CM as [LOC OFSC CNT Gw Gc Gl ZC ZO MI MU WM].
  pose proof (cnt_cells_of_arr _ _ _ CNT) as CC. unfold cnt_cells in CC.
  pose proof (TYC 1) as R1. pose proof (TYC 2) as R2. pose proof (TYC 3) as R3. pose proof (TYC 4) as R4. pose proof (TYC 5) as R5.
  pose proof (TYC 6) as R6. pose proof (TYC 7) as R7. pose proof (TYC 8) as R8. pose proof (TYC 9) as R9. pose proof (TYC 10) as R10.
  pose proof (TYC 11) as R11. pose proof (TYC 12) as R12. pose proof (TYC 13) as R13. pose proof (TYC 14) as R14. pose proof (TYC 15) as R15.
  pose proof (it_left_check_rec cnt) as LCK. pose proof (ity_code_range (tx_ty X)) as Rity.
  assert (FAIL : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word),
    itm_reject (tx_ty X) max (it_left_check cnt) = true ->
    evt bsegs (itab_postA X) (MS (mkR x1 (wz (tx_spa X)) (tx_gp X) (tx_tp X) x5 x6 x7 (wz (tx_usp X)) (wz (tx_spa X)) (wz (-1)) x11 x12 x13 x14 x15 x16 x17
                                  (wz (tx_Fr X)) x19 x20 x21 x22 x23 x24 x25 (wz (shad (tx_Fr X))) (wz (tx_Fr X)) x28 x29 x30 x31) (tx_F X) (wz PC_IT_EPI) (tx_fc X) None m (seg_rom bsegs))).
  { intros; eapply (itab_ret_exit' X); [exact Gw| exact Gc| exact MI| exact MU| exact WM| exact XO'| exact IST0| exact LW| exact LT| apply REJ; assumption| reflexivity]. }
  unfold PC_IT_EPI in FAIL.
  unfold PC_IT_KRAFT. zs. rewrite zx16_small by lia. zs. zs. zs. br_cases K1.
  {
    apply FAIL. rewrite (lc_stop _ cnt _ 1 1 (2 - arr_get cnt 1) LCK ltac:(lia) ltac:(lia) ltac:(lia)). apply reject_none. }
  pose proof (lc_next _ cnt _ 1 2 1 (2 - arr_get cnt 1) LCK ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as LCK1. clear LCK; rename LCK1 into LCK.

  zs. zs. rewrite srliw_small, shr30_small by lia. zs. br_false.

  zs. rewrite zx16_small by lia. zs. rewrite shl1. zs.
  zs. lazymatch goal with |- context [bv_lts (wz ?e) (wz 0)] =>
      rewrite (sltz_small e) by lia; destruct (Z.ltb_spec e 0) as [K2|K2];
      [ apply FAIL; rewrite (lc_stop _ cnt _ 2 (2 - arr_get cnt 1) e LCK ltac:(lia) ltac:(lia) K2); apply reject_none
      | pose proof (lc_next _ cnt _ 2 3 (2 - arr_get cnt 1) e LCK ltac:(lia) ltac:(lia) ltac:(lia) K2) as LCK1; clear LCK; rename LCK1 into LCK ] end.
  kst LCK FAIL cnt 3 4. kst LCK FAIL cnt 4 5. kst LCK FAIL cnt 5 6. kst LCK FAIL cnt 6 7. kst LCK FAIL cnt 7 8. kst LCK FAIL cnt 8 9.
  kst LCK FAIL cnt 9 10. kst LCK FAIL cnt 10 11. kst LCK FAIL cnt 11 12. kst LCK FAIL cnt 12 13. kst LCK FAIL cnt 13 14. kst LCK FAIL cnt 14 15.

  lazymatch type of LCK with _ = left_rec _ _ _ ?Ep =>
    zs; rewrite zx16_small by lia; zs; rewrite shl1, bv_swrap32_id by lia; zs; br_cases K15;
    [ apply FAIL; rewrite (lc_stop _ cnt _ 15 Ep (2 * Ep - arr_get cnt 15) LCK ltac:(lia) ltac:(lia) ltac:(lia)); apply reject_none
    | pose proof (lc_next _ cnt _ 15 16 Ep (2 * Ep - arr_get cnt 15) LCK ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as LCK1; clear LCK;
      lazymatch type of LCK1 with _ = left_rec cnt 1 16 ?e => assert (LCK : it_left_check cnt = Some e) by (rewrite LCK1; reflexivity); clear LCK1 end ] end.
  zs. br_cases K16.
  {   unfold PC_IT_OFFS in K. apply K. rewrite LCK. unfold itm_reject.
    lazymatch goal with |- context [0 <? ?e] => replace (0 <? e) with false by (symmetry; apply Z.ltb_ge; lia) end. reflexivity. }
  zs. zs. rewrite kraft_flagA. zs. if_cases K17; rewrite beq_b2z in K17.
  { apply FAIL. rewrite LCK. unfold itm_reject. rewrite Bool.negb_involutive in K17. rewrite K17.
    lazymatch goal with |- context [0 <? ?e] => replace (0 <? e) with true by (symmetry; apply Z.ltb_lt; lia) end. reflexivity. }
  unfold PC_IT_OFFS in K. apply K. rewrite LCK. unfold itm_reject. rewrite Bool.negb_involutive in K17. rewrite K17.
  lazymatch goal with |- context [0 <? ?e] => replace (0 <? e) with true by (symmetry; apply Z.ltb_lt; lia) end. reflexivity.
Qed.
End KRAFT.
