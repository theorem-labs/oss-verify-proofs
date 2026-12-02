(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                      md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_body.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (11) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_body.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_body.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_offs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_sort.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_init.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_kraft.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_max.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_nosym.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_itab_loop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableModel2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.ItableModel3.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sort.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_offs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_kraft.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_nosym.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_next.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_sub.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_trip.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.ZA_itab_safe29.   (* [B14]             the lext (B) loop bounds, as the ASan 1.4 body *)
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

Definition loc_junk (X : itxA) (j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 : list byte) : list cell :=
  it_loc (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) (CB 8 j72) (CB 8 j80) (CB 8 j88) (CB 8 j96) (CB 8 j104) (CB 8 j112) X.

Section BODY.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Section Phases.
Variables (X : itxA) (j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 : list byte) (cnt : arr) (m : mem).
Hypothesis CM : ITCM X (loc_junk X j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112) (ofs_junk o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15) cnt (is_work (tx_s X)) (is_codes (tx_s X)) m.
Hypothesis XO : itx_okA X.
Hypothesis XR : itx_rtA RT Σ X.
Hypothesis IST0 : IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X).
Hypothesis Ecnt : cnt = itm_count (tx_lens X) (tx_lofs X) (tx_codes X).
Hypothesis SAFE : it_safe (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)) = true.
(* [B14]            (as g-residue's ASan 1.4 body, lext ruling (B)) *)
Hypothesis SAFE29 : ZA_itab_safe29.it_safe29 (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)) = true.
Hypothesis ATY0 : ATY (tx_s X).
Hypothesis L15 : forall i, 0 <= i < tx_codes X -> arr_get (tx_lens X) (tx_lofs X + i) <= 15.
Hypothesis Rtab : 0 <= tx_table X <= 1444.
Hypothesis Rb : 0 <= tx_bits X <= 15.

Lemma cnt_ty16 : ty16 cnt.
Proof. intros i. rewrite Ecnt, itm_count_eq. apply itm_count_k_range. Qed.
Lemma cnt_len : arr_len cnt = 16.
Proof. rewrite Ecnt, itm_count_eq. apply itm_count_k_len. Qed.
Lemma cnt_le : forall i, arr_get cnt i < 32768.
Proof. intros i. pose proof (xo_codes X XO). rewrite Ecnt, itm_count_eq. pose proof (itm_count_k_le (tx_lens X) (tx_lofs X) (tx_codes X) i ltac:(lia)). lia. Qed.

Lemma itab_KN : nosym_K X cnt m.
Proof using AF CM XO XR IST0 Ecnt SAFE ATY0 Rtab.
  unfold nosym_K. intros until x31; intros EM0.
  pose proof (xo_arrs X XO) as (LL & LW & LT & _). destruct ATY0 as (TYL & TYW & TYT).
  pose proof (it_safe_max0 _ _ _ _ _ _ _ _ SAFE) as SM. cbv zeta in SM. rewrite <- Ecnt in SM. specialize (SM EM0).
  eapply (itab_nosym RT AF Σ X); [exact CM| exact XO| exact XR| exact IST0| exact LW| exact LT| exact TYT| lia| lia|].
  unfold tx_call. apply inflate_table_eq_max0. rewrite <- Ecnt. exact EM0.
Qed.

Lemma itab_KR : kraft_K X cnt m.
Proof using AF CM XO XR IST0 Ecnt SAFE SAFE29 ATY0 L15 Rtab Rb.
  unfold kraft_K. intros until x31; intros EM EMIN ER Rmax Rmin Rroot.
  pose proof (xo_arrs X XO) as (LL & LW & LT & _). destruct ATY0 as (TYL & TYW & TYT).
  assert (NZ : itm_max (itm_count (tx_lens X) (tx_lofs X) (tx_codes X)) <> 0) by (rewrite <- Ecnt; lia).
  eapply (itab_kraft X); [exact CM| reflexivity| exact XO| exact IST0| apply cnt_ty16| apply cnt_len| exact LW| exact LT| |].
  -
    intros R. unfold tx_call. apply inflate_table_eq_reject; [exact NZ|]. rewrite <- Ecnt, EM. exact R.
  - intros NR x10' x11' x16' x17'.
    pose proof (it_safe_sort _ _ _ _ _ _ _ _ SAFE NZ) as SS. cbv zeta in SS. rewrite <- Ecnt, EM, EMIN, ER, LW, LT in SS.
    unfold tx_lens in SS at 2. rewrite LL in SS. specialize (SS NR). destruct SS as [SOK LP].
    eapply evt_cut; [eapply (itab_offs X); [exact CM| reflexivity| exact XO| apply cnt_ty16| apply cnt_le| apply cnt_len| exact LW| exact LT]|].
    intros ms' (y5 & y10 & y11 & y17 & m' & -> & SM).
    eapply evt_cut; [eapply (itab_sort RT AF Σ X); [exact SM| reflexivity| exact XO| exact XR| intros i; rewrite itm_offs_eq; apply itm_offs_k_range| rewrite itm_offs_eq; apply itm_offs_k_len
      | exact TYW| exact LW| exact TYL| exact L15| rewrite <- it_sort_ok_eq; exact SOK]|].
    intros ms'' (z1 & z5 & z6 & z7 & z10 & z11 & z16 & z17 & z25 & z28 & z29 & z30 & z31 & m'' & -> & SM').
    pose proof (itm_sort_k_len (tx_lens X) (tx_lofs X) (tx_codes X) (itm_offs cnt) (is_work (tx_s X))) as [_ LW1]. rewrite LW in LW1.
    rewrite itm_work_eq in LP.
    pose proof SM' as [LOC' _ _ _ _ _ _ _ _ _ _]. unfold loc_junk in SM'.
    eapply (itab_type RT AF Σ X); [apply ITSM_ITM; exact SM'| exact XO| exact XR| exact IST0| exact Rroot| exact Rmax| exact Rmin| lia| apply cnt_ty16| apply cnt_len| exact TYT| exact LT
      | intros i; apply itm_sort_k_work_range; exact TYW| exact LW1| |].
    + intros NE. unfold tx_call. rewrite (inflate_table_eq_nospace (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)) NZ);
        rewrite <- ?Ecnt, ?EM, ?EMIN, ?ER; [rewrite itm_work_eq; reflexivity| exact NR| exact NE].
    + intros NE. destruct (LP NE) as (_ & _ & OK). split; [exact OK|]. split.
      { (* [B14] lext (B): the loop's LENS and CODES bounds, from SAFE29 (ZA_itab_safe29) *)
        destruct (codetype_eqb (tx_ty X) DISTS) eqn:EDS.
        - apply ZA_itab_safe29.it_loop29_dists. cbn [x_ty itm_ctx]. destruct (tx_ty X); cbn in EDS; congruence.
        - assert (ND : tx_ty X <> DISTS) by (intros E; rewrite E in EDS; cbn in EDS; discriminate EDS).
          pose proof (ZA_itab_safe29.it_safe29_loop _ _ _ _ _ _ _ _ SAFE29 ND NZ) as S29. cbv zeta in S29.
          rewrite <- Ecnt, EM, EMIN, ER in S29. rewrite itm_work_eq in S29. exact (S29 NR NE). }
      unfold tx_call. rewrite (inflate_table_eq_loop (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)) NZ);
        rewrite <- ?Ecnt, ?EM, ?EMIN, ?ER; [rewrite itm_work_eq; reflexivity| exact NR| exact NE].
Qed.
End Phases.

Definition body_regs (X : itxA) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mx_regs X x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31.

Lemma itab_body : forall X j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  ITCM X (loc_junk X j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112) (ofs_junk o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15)
         (itm_count_k (tx_lens X) (tx_lofs X) 0) (is_work (tx_s X)) (is_codes (tx_s X)) (tx_m0 X) ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII bsegs (tx_m0 X) (tx_L X) (tx_s X) ->
  0 <= tx_table X <= 1444 -> 0 <= tx_bits X <= 15 ->
  it_safe (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)) = true ->
  ZA_itab_safe29.it_safe29 (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)) = true ->
  ATY (tx_s X) -> (forall i, 0 <= i < tx_codes X -> arr_get (tx_lens X) (tx_lofs X + i) <= 15) ->
  evt bsegs (itab_postA X)
    (MS (body_regs X x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) (tx_F X) (wz PC_IT_CNT0) (tx_fc X) None (tx_m0 X) (seg_rom bsegs)).
Proof using AF.
  intros until x31; intros CM XO XR IST0 Rtab Rb SAFE SAFE29 ATY0 L15. pose proof XO as XO'.
  destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold body_regs, mx_regs.
  pose proof ARRS as (LL & LW & LT & _). pose proof ATY0 as (TYL & TYW & TYT). change (is_lens (tx_s X)) with (tx_lens X) in TYL.
  assert (ELA : tx_lensA X = il_As (tx_L X) + 168 + 2 * tx_lofs X) by reflexivity.
  unfold PC_IT_CNT0. zs. br_cases K.
  -
    assert (Ecnt : itm_count_k (tx_lens X) (tx_lofs X) 0 = itm_count (tx_lens X) (tx_lofs X) (tx_codes X)) by (rewrite itm_count_eq, K; reflexivity).
    eapply (itab_max0 RT AF Σ X _ _ _ _ _ _ CM XO' XR IST0 ltac:(intros i; apply itm_count_k_range) (itm_count_k_len _ _ _) Rb);
      [ eapply itab_KR; eassumption| eapply itab_KN; eassumption].
  -
    ustep PC_IT_TRAP. zs. zs. rewrite (zb_lxor_ones (tx_Fr X + 32)) by lia. zs. al2 (tx_lensA X). zs. rewrite (zb_lxor_ones (tx_lensA X)) by lia.
    zs. rewrite shl_32. zs. rewrite mul32_shr31 by lia. zs. zs. zs.
    eapply evt_eq; [| eapply evt_cut; [eapply (itab_count_loop RT AF Σ (Z.to_nat (tx_codes X)) X _ _ _ _ _ _ 0);
      [exact CM| reflexivity| reflexivity| reflexivity| exact XO'| exact XR| exact TYL| exact L15| lia| lia| exact LW| exact LT]| intros ms' (y6 & y11 & m' & -> & CM')]].
    { unfold cnt_regs, cpl, mkR. repeat first [ reflexivity | progress f_equal ]. all: treg. }
    eapply (itab_max0 RT AF Σ X _ _ _ _ _ _ CM' XO' XR IST0 ltac:(intros i; apply itm_count_k_range) (itm_count_k_len _ _ _) Rb);
      [ eapply itab_KR; try eassumption; symmetry; apply itm_count_eq| eapply itab_KN; try eassumption; symmetry; apply itm_count_eq].
Qed.
End BODY.
