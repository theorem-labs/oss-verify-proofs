(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_body.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (11) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_body.v,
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_offs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_sort.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_kraft.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_max.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_nosym.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ItableModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.ItableModel2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.ItableModel3.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_cnt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_trip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_sort.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_max.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_offs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_kraft.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_nosym.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5A.A.ZA_itab_safe29.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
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

Definition loc_junk (X : itxA) (j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 : list byte) : list cell :=
  it_loc (CB 8 j8) (CB 8 j16) (CB 8 j24) (CB 8 j32) (CB 8 j40) (CB 8 j48) (CB 8 j56) (CB 8 j64) (CB 8 j72) (CB 8 j80) X.

Section BODY.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Section Phases.
Variables (X : itxA) (j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 : list byte) (cnt : arr) (m : mem).
Hypothesis CM : ITCM X (loc_junk X j8 j16 j24 j32 j40 j48 j56 j64 j72 j80) (ofs_junk o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15) cnt (is_work (tx_s X)) (is_codes (tx_s X)) m.
Hypothesis XO : itx_okA X.
Hypothesis XR : itx_rtA RT Σ X.
Hypothesis IST0 : IST haII asegs (tx_m0 X) (tx_L X) (tx_s X).
Hypothesis Ecnt : cnt = itm_count (tx_lens X) (tx_lofs X) (tx_codes X).
Hypothesis SAFE : it_safe (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)) = true.
(* [A14] g-residue 11-11 (lext ruling (B)) *)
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
  - intros NR x5' x10' x11' x16' x17'.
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
      { (* [A14] lext (B): the loop's LENS and CODES bounds, from SAFE29 (ZA_itab_safe29) *)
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

Lemma itab_body : forall X j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  ITCM X (loc_junk X j8 j16 j24 j32 j40 j48 j56 j64 j72 j80) (ofs_junk o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15)
         (itm_count_k (tx_lens X) (tx_lofs X) 0) (is_work (tx_s X)) (is_codes (tx_s X)) (tx_m0 X) ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) ->
  0 <= tx_table X <= 1444 -> 0 <= tx_bits X <= 15 ->
  it_safe (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)) = true ->
  ZA_itab_safe29.it_safe29 (tx_ty X) (tx_lens X) (tx_lofs X) (tx_codes X) (is_codes (tx_s X)) (tx_table X) (tx_bits X) (is_work (tx_s X)) = true ->
  ATY (tx_s X) -> (forall i, 0 <= i < tx_codes X -> arr_get (tx_lens X) (tx_lofs X + i) <= 15) ->
  evt asegs (itab_postA X)
    (MS (body_regs X x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) (tx_F X) (wz PC_IT_CNT0) (tx_fc X) None (tx_m0 X) (seg_rom asegs)).
Proof using AF.
  intros until x31; intros CM XO XR IST0 Rtab Rb SAFE SAFE29 ATY0 L15. pose proof XO as XO'.
  destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. unfold body_regs, mx_regs.
  pose proof ARRS as (LL & LW & LT & _). pose proof ATY0 as (TYL & TYW & TYT). change (is_lens (tx_s X)) with (tx_lens X) in TYL.
  assert (ELA : tx_lensA X = il_As (tx_L X) + 168 + 2 * tx_lofs X) by reflexivity.
  unfold PC_IT_CNT0. zs. br_cases K.
  -
    assert (Ecnt : itm_count_k (tx_lens X) (tx_lofs X) 0 = itm_count (tx_lens X) (tx_lofs X) (tx_codes X)) by (rewrite itm_count_eq, K; reflexivity).
    eapply (itab_max0 (ALLOC := ALLOC) RT AF Σ X _ _ _ _ _ _ CM XO' XR IST0 ltac:(intros i; apply itm_count_k_range)
      (itm_count_k_len _ _ _) Rb);
      [ eapply itab_KR; eassumption| eapply itab_KN; eassumption].
  -
    zs. zs. rewrite ?land_ones32 by lia. zs. zs.
    replace (wz (tx_lensA X)) with (wz (tx_lensA X + 2 * 0)) at 1 2 by (f_equal; lia). replace (wz (tx_codes X)) with (wz (tx_codes X - 0)) at 2 by (f_equal; lia).
    eapply evt_cut; [eapply (itab_count_loop RT AF Σ (Z.to_nat (tx_codes X)) X _ _ _ _ _ _ 0);
      [exact CM| reflexivity| reflexivity| reflexivity| exact XO'| exact XR| exact TYL| exact L15| lia| lia| exact LW| exact LT]|].
    intros ms' (y11 & y14 & m' & -> & CM').
    eapply (itab_max0 (ALLOC := ALLOC) RT AF Σ X _ _ _ _ _ _ CM' XO' XR IST0 ltac:(intros i; apply itm_count_k_range)
      (itm_count_k_len _ _ _) Rb);
      [ eapply itab_KR; try eassumption; symmetry; apply itm_count_eq| eapply itab_KN; try eassumption; symmetry; apply itm_count_eq].
Qed.
End BODY.
