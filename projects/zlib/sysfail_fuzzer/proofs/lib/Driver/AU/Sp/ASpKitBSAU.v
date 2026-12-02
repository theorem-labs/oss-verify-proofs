(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.



Definition up_ctxSAU (F : actxA) : actxA :=
  ACTXA (ac_sp F + 128) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (ac_fk F) (ac_pay F) (ac_cfg F) (ac_lo F)
        (ac_ab F) (ac_L F).

Section SlotsSAU.
Context {rc : runConstT}.

Lemma rw_cells_skipSAU : forall m A cs n, rw_cells psegsAUS m A cs ->
  rw_cells psegsAUS m (A + Z.of_nat (cells_size (firstn n cs))) (skipn n cs).
Proof. intros m A cs n H. rewrite <- (firstn_skipn n cs) in H. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H. exact (proj2 H). Qed.
Lemma rw_cells_takeSAU : forall m A cs n, rw_cells psegsAUS m A cs -> rw_cells psegsAUS m A (firstn n cs).
Proof. intros m A cs n H. rewrite <- (firstn_skipn n cs) in H. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H. exact (proj1 H). Qed.

#[local] Ltac slcbnSAU H := unfold slotsSAU_cells, slotsSAU_list in H;
  cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.

 
Definition set_afSAU (s : trslotsSAU) (af : Z) : trslotsSAU :=
  TRSSAU (ta_vp96 s) (ta_nvh s) (ta_vp80 s) (ta_fr s) (ta_fkr s) (ta_shv s) af (ta_fmt_snap s) (ta_fmt_allocs s)
         (ta_cfg s) (ta_ihdr s) (ta_vpc s) (ta_step_max s) (ta_terse s) (ta_repeats s) (ta_pay s) (ta_pay_len s)
         (ta_rng s) (ta_rep_last s) (ta_cfg_len s) (ta_vp104 s) (ta_vp88 s) (ta_line s) (ta_fmt_short s)
         (ta_varena s) (ta_scw s) (ta_scd s) (ta_sco s) (ta_sci s) (ta_str_trunc s) (ta_rep s) (ta_fnvp s)
         (ta_fnvb s).
Lemma set_afSAU_inv : forall F K s af, slots_invSAU F K s -> slots_invSAU F K (set_afSAU s af).
Proof. intros F K s af H. exact H. Qed.
Lemma set_afSAU_af : forall s af, ta_any_failed (set_afSAU s af) = af.
Proof. reflexivity. Qed.
Lemma set_afSAU_rep : forall s af, ta_rep (set_afSAU s af) = ta_rep s.
Proof. reflexivity. Qed.

 
Lemma slots_reSAU : forall m A s,
  rw_cells psegsAUS m (A + SAU_SLOT_OFF) (slotsSAU_cells s) ->
  rw_cells psegsAUS m (A + 72) [C8 (Z_to_bv 64 (ta_any_failed s))]
  /\ rw_cells psegsAUS m (A + 168) [C8 (Z_to_bv 64 (ta_rep_last s))]
  /\ rw_cells psegsAUS m (A + 264) [C8 (Z_to_bv 64 (ta_rep s))].
Proof.
  intros m A s H. unfold SAU_SLOT_OFF in H. split; [| split].
  - pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 6 H)) as H1. slcbnSAU H1.
    replace (A + 24 + 48) with (A + 72) in H1 by lia. exact H1.
  - pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 18 H)) as H1. slcbnSAU H1.
    replace (A + 24 + 144) with (A + 168) in H1 by lia. exact H1.
  - pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 30 H)) as H1. slcbnSAU H1.
    replace (A + 24 + 240) with (A + 264) in H1 by lia. exact H1.
Qed.

 
Lemma slots_set_afSAU : forall m m' A s af' W,
  rw_cells psegsAUS m (A + SAU_SLOT_OFF) (slotsSAU_cells s) -> munch W m m' ->
  win_in (A + 72) (A + 80) W -> rw_cells psegsAUS m' (A + 72) [C8 (Z_to_bv 64 af')] ->
  rw_cells psegsAUS m' (A + SAU_SLOT_OFF) (slotsSAU_cells (set_afSAU s af')).
Proof.
  intros m m' A s af' W H MU HW HN. unfold SAU_SLOT_OFF in *.
  pose proof (rw_cells_takeSAU _ _ _ 6 H) as HPRE. pose proof (rw_cells_skipSAU _ _ _ 7 H) as HPOST.
  slcbnSAU HPRE. slcbnSAU HPOST.
  assert (P1 : rw_cells psegsAUS m' (A + 24) (firstn 6 (slotsSAU_cells s))).
  { unfold slotsSAU_cells, slotsSAU_list. cbn [map firstn]. eapply rw_cells_munchD; [exact HPRE| exact MU|].
    eapply disjoint_from_in; [exact HW|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
  assert (P2 : rw_cells psegsAUS m' (A + 24 + 56) (skipn 7 (slotsSAU_cells s))).
  { unfold slotsSAU_cells, slotsSAU_list. cbn [map skipn]. eapply rw_cells_munchD; [exact HPOST| exact MU|].
    eapply disjoint_from_in; [exact HW|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
  change (slotsSAU_cells (set_afSAU s af')) with
    (firstn 6 (slotsSAU_cells s) ++ [C8 (Z_to_bv 64 af')] ++ skipn 7 (slotsSAU_cells s)).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app. split; [exact P1|].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app.
  unfold slotsSAU_cells, slotsSAU_list. cbn [map firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
  split; [replace (A + 24 + 48) with (A + 72) by lia; exact HN|].
  replace (A + 24 + 48 + 8) with (A + 24 + 56) by lia.
  unfold slotsSAU_cells, slotsSAU_list in P2. cbn [map skipn] in P2. exact P2.
Qed.
End SlotsSAU.

Section KitBSAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  Lemma up_ctx_siteSAU : forall F K SPE, spctx_okSAU F K SPE -> actx_siteA (up_ctxSAU F).
  Proof.
    intros F K SPE SP. pose proof (al_top_speSAU F K SPE SP) as ATS. close_ctxSAU F K SPE SP.
    pose proof SP as (_ & _ & _ & _ & _ & SAB & _).
    destruct (actx_okA_site F AOK) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17).
    unfold actx_siteA, up_ctxSAU, V_A in *. cbn [ac_sp ac_lo ac_ab ac_fr ac_buf ac_lb ac_L ac_fk].
    refine (conj _ (conj B2 (conj _ (conj _ (conj B5 (conj B6 (conj B7 (conj _ (conj B9 (conj B10 (conj B11 (conj B12
              (conj B13 (conj B14 (conj B15 (conj B16 B17)))))))))))))))).
    - Z.div_mod_to_equations. lia.
    - lia.
    - lia.
    - lia.
  Qed.

   
  Lemma warm_rfSAU : forall F K SPE lo hi W, spctx_okSAU F K SPE -> win_in lo hi W -> ac_sp F <= lo -> hi <= ac_sp F + 128 ->
    warmA (up_ctxSAU F) W [].
  Proof.
    intros F K SPE lo hi W SP HW L1 L2. close_ctxSAU F K SPE SP.
    unfold warmA, warmGA. eapply Forall_impl; [| exact HW].
    intros [l h] X. cbn [fst snd] in X. unfold warm_bodyA, warm_baseA. cbn [fst snd]. left.
    unfold up_ctxSAU. cbn [ac_lo ac_sp]. unfold ARM_STACK_A in ALS. lia.
  Qed.

  

  Lemma aclient_upSAU : forall F K SPE a, spctx_okSAU F K SPE -> aclientA AI F (winFSAU F SPE) a ->
    aclientA AI (up_ctxSAU F) (winVA (up_ctxSAU F)) a.
  Proof.
    intros F K SPE a SP HC. close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO.
    unfold aclientA in *. unfold up_ctxSAU. cbn [ac_sp ac_lb ac_fk].
    destruct HC as [[H1 H2]|[H|[(b & Hb & Hr & NW)|[H|(a' & Ha' & NW & E)]]]].
    - left. unfold winFSAU in H2. split; [lia|]. unfold winVA, V_A, SAU_V_SIZE in *. cbn [ac_fr]. unfold ARM_STACK_A in ALS. lia.
    - right. left. exact H.
    - right. right. left. exists b. split; [exact Hb|]. split; [exact Hr|].
      intros WV. exact (NW (winVA_winFSAU F SPE a WV)).
    - right. right. right. left. exact H.
    - right. right. right. right. exists a'. split; [| split; [| exact E]].
      + destruct Ha' as [X|X]; [left| right; exact X]. unfold winFSAU in NW. lia.
      + intros WV. exact (NW (winVA_winFSAU F SPE a' WV)).
  Qed.

   
  Lemma presFA_rfSAU : forall F K SPE RNG (st : PStateA) m m' W lo hi,
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegsAUS m m' -> win_in lo hi W -> ac_sp F <= lo -> hi <= ac_sp F + 128 ->
    presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F K SPE RNG st m m' W lo hi SP HP MU WM HW L1 L2.
    assert (HP' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L (up_ctxSAU F)) RNG (psa_m st)
                    (map to_ablock (ac_lb (up_ctxSAU F) ++ [] ++ []) ++ ac_fk (up_ctxSAU F)) m).
    { unfold up_ctxSAU. cbn [ac_L ac_lb ac_fk]. rewrite !app_nil_r. exact HP. }
    assert (SI : scr_ivsA [] []) by (intros iv []).
    pose proof (presF_armA AI (up_ctxSAU F) RNG st [] [] m m' W [] HP' (up_ctx_siteSAU F K SPE SP) MU WM
                  (warm_rfSAU F K SPE lo hi W SP HW L1 L2) SI) as PR.
    intros a Ha HC. exact (PR a Ha (aclient_upSAU F K SPE a SP HC)).
  Qed.

   
  Lemma statics0SAU_munch_rf : forall F K SPE m m' W lo hi, spctx_okSAU F K SPE -> statics0SAU m -> munch W m m' ->
    win_in lo hi W -> ac_sp F <= lo -> statics0SAU m'.
  Proof.
    intros F K SPE m m' W lo hi SP ((ar & RA & S1) & S2 & S3 & S4 & S5 & S6 & S7) MU HW L1.
    close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
    assert (DL : forall A n, A + n <= V_A F -> disjoint_from W A n).
    { intros A n H. eapply disjoint_from_in; [exact HW| left; lia]. }
    assert (T : forall A cs, rw_cells psegsAUS m A cs -> A + Z.of_nat (cells_size cs) <= V_A F -> rw_cells psegsAUS m' A cs).
    { intros A cs H HB. eapply rw_cells_munchD; [exact H| exact MU| apply DL; exact HB]. }
    unfold statics0SAU.
    split; [exists ar; split; [exact RA|]; eapply T; [exact S1|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SAU_V_OFF; lia|].
    split; [eapply T; [exact S2|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SAU_V_OFF; lia|].
    split; [eapply T; [exact S3|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SAU_V_OFF; lia|].
    split; [eapply T; [exact S4|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SAU_V_OFF; lia|].
    split; [eapply T; [exact S5|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SAU_V_OFF; lia|].
    split; [eapply T; [exact S6|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SAU_V_OFF; lia|].
    eapply T; [exact S7|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold V_A, SAU_V_OFF. lia.
  Qed.

   
  #[local] Ltac rfpSAU WA HP' SI AOK' MU WM :=
    first [exact WA | exact HP' | exact SI | exact AOK' | exact MU | exact WM | (intros X; discriminate X) | exact 0 | eassumption].

   
  Lemma AHEAP_munch_rf : forall F K SPE RNG (st : PStateA) m m' W lo hi,
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegsAUS m m' -> win_in lo hi W -> ac_sp F <= lo -> hi <= ac_sp F + 128 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m'.
  Proof.
    intros F K SPE RNG st m m' W lo hi SP HP MU WM HW L1 L2.
    pose proof (up_ctx_siteSAU F K SPE SP) as AOK'.
    pose proof (warm_rfSAU F K SPE lo hi W SP HW L1 L2) as WA.
    assert (SI : scr_ivsA [] []) by (intros iv []).
    assert (HP' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L (up_ctxSAU F)) RNG (psa_m st) (LBa (up_ctxSAU F) [] []) m).
    { unfold LBa, up_ctxSAU. cbn [ac_L ac_lb ac_fk]. rewrite !app_nil_r. exact HP. }
    assert (HQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L (up_ctxSAU F)) RNG (psa_m st) (LBa (up_ctxSAU F) [] []) m').
    { eapply AHEAP_frame_armA with (F := up_ctxSAU F); rfpSAU WA HP' SI AOK' MU WM. }
    unfold LBa, up_ctxSAU in HQ. cbn [ac_L ac_lb ac_fk] in HQ. rewrite !app_nil_r in HQ. exact HQ.
  Qed.

   
  Lemma BaseSAU_munch_rf : forall F K SPE RNG d (st : PStateA) m m' W lo hi,
    spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    BaseSAU F RNG d st m -> munch W m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    win_in lo hi W -> ac_sp F <= lo -> hi <= ac_sp F + 128 ->
    BaseSAU F RNG d st m'.
  Proof.
    intros F K SPE RNG d st m m' W lo hi SP HP BASE MU WM MI' HW L1 L2.
    pose proof (up_ctx_siteSAU F K SPE SP) as AOK'.
    pose proof (warm_rfSAU F K SPE lo hi W SP HW L1 L2) as WA.
    assert (SI : scr_ivsA [] []) by (intros iv []).
    assert (HP' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L (up_ctxSAU F)) RNG (psa_m st) (LBa (up_ctxSAU F) [] []) m).
    { unfold LBa, up_ctxSAU. cbn [ac_L ac_lb ac_fk]. rewrite !app_nil_r. exact HP. }
    close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO.
    destruct BASE as (errv & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & (PM & PR) & BEV & B18 & B19).
    assert (DL : forall A n, A + n <= ac_sp F -> disjoint_from W A n).
    { intros A n H. eapply disjoint_from_in; [exact HW| left; lia]. }
    assert (HA : win_amem W).
    { unfold win_amem. eapply Forall_impl; [| exact HW]. intros [l h] X. cbn [fst snd] in *.
      unfold amem_rng, HIGHMEM_LO. unfold ARM_STACK_A in ALS. lia. }
    assert (INB' : In (ac_buf F) (ac_lb (up_ctxSAU F) ++ lib_arenaA [] ++ [])).
    { unfold up_ctxSAU. cbn [ac_lb]. apply in_or_app. left. exact INB. }
    pose proof (Zle_0_nat (length (d_prog d))) as LP0. pose proof (Zle_0_nat (length (d_cfg d))) as LC0.
    unfold Prelim.zlength in B5, B6, B7.
    unfold BaseSAU. exists errv.
    split; [eapply aef_cells_frame_armA with (F := up_ctxSAU F); rfpSAU WA HP' SI AOK' MU WM|].
    split; [eapply stdout_file_munchA; [exact B2| exact MU| apply DL; unfold ARM_STACK_A in ALS; lia| apply DL; unfold ARM_STACK_A in ALS; lia]|].
    split; [eapply bytes_at_blk_frame_armA with (F := up_ctxSAU F) (b := ac_buf F);
            first [exact INB' | exact B3 | (unfold Prelim.zlength, to_bytes; rewrite ?length_map; lia) | rfpSAU WA HP' SI AOK' MU WM]|].
    split; [eapply bytes_at_blk_frame_armA with (F := up_ctxSAU F) (b := ac_buf F);
            first [exact INB' | exact B4 | (unfold Prelim.zlength, to_bytes; rewrite ?length_map; lia) | rfpSAU WA HP' SI AOK' MU WM]|].
    unfold Prelim.zlength.
    split; [exact B5|]. split; [exact B6|]. split; [exact B7|].
    split; [eapply errno_frame_armA with (F := up_ctxSAU F); rfpSAU WA HP' SI AOK' MU WM|].
    split; [eapply astdout_ptr_cells_frame_armA with (F := up_ctxSAU F); rfpSAU WA HP' SI AOK' MU WM|].
    split; [exact MI'|].
    split; [eapply stk_munchA; [exact B11| exact MU| exact WM| apply DL; lia]|].
    split; [eapply rauxv_ok_frame_armA with (F := up_ctxSAU F); rfpSAU WA HP' SI AOK' MU WM|].
    split; [eapply rt_cells_frame_armA with (F := up_ctxSAU F); rfpSAU WA HP' SI AOK' MU WM|].
    split; [unfold stk_shz0 in *; eapply shz0_munch_band; [exact B14| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia|].
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact B15| exact WM]|].
    split; [eapply glob_shz_frame_armA with (F := up_ctxSAU F); rfpSAU WA HP' SI AOK' MU WM|].
    split; [split; [eapply penvA_m_frame_armA with (F := up_ctxSAU F); rfpSAU WA HP' SI AOK' MU WM| exact PR]|].
    split; [exact BEV|].
    split; [eapply sys_cells_imgSAU; [exact B18| exact MU| apply DL; unfold ARM_STACK_A in ALS; lia]|].
    eapply sbufs_cellsA_img; [exact B19| exact MU| apply DL; unfold ARM_STACK_A in ALS; lia].
  Qed.
   
  #[local] Ltac cszgSAU :=
    repeat match goal with
           | |- context [cells_size ?cs] => let n := eval vm_compute in (cells_size cs) in change (cells_size cs) with n
           end.

  #[local] Ltac zcSAU c := let v := eval vm_compute in c in change c with v in *.

   
  Lemma sprivSAU_set_afSAU : forall F K SPE s sv m m' W af',
    spctx_okSAU F K SPE -> sprivSAU F SPE s sv m -> munch W m m' -> wmono psegsAUS m m' ->
    win_in (ac_sp F + 72) (ac_sp F + 80) W -> rw_cells psegsAUS m' (ac_sp F + 72) [C8 (Z_to_bv 64 af')] ->
    sprivSAU F SPE (set_afSAU s af') sv m'.
  Proof.
    intros F K SPE s sv m m' W af' SP ((j1 & S1) & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & ST & SW)
           MU WM HW HN.
    close_ctxSAU F K SPE SP. unfold SAU_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
    pose proof fk_fsize_trSAU as EFS. pose proof (div8_bounds (ac_fr F)) as DF.
    assert (HA : win_amem W).
    { unfold win_amem. eapply Forall_impl; [| exact HW]. intros [l h] X0. cbn [fst snd] in *.
      unfold amem_rng, HIGHMEM_LO. lia. }
    assert (DB : forall A n, A + n <= ac_sp F + 72 -> disjoint_from W A n).
    { intros A n H. eapply disjoint_from_in; [exact HW| left; lia]. }
    assert (DA : forall A n, ac_sp F + 80 <= A -> disjoint_from W A n).
    { intros A n H. eapply disjoint_from_in; [exact HW| right; lia]. }
    assert (T : forall A cs, rw_cells psegsAUS m A cs -> disjoint_from W A (Z.of_nat (cells_size cs)) ->
                rw_cells psegsAUS m' A cs).
    { intros A cs H D. eapply rw_cells_munchD; [exact H| exact MU| exact D]. }
    destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
    pose proof (sv_cellsSAU_size sv) as E6.
    unfold sprivSAU, fkprivSAU. unfold V_A in *.
    zcSAU SAU_SLOT_OFF. zcSAU SAU_GAP_OFF. zcSAU SAU_SLOT_FR2. zcSAU SAU_S_OFF. zcSAU SAU_TR_SAVES.
    zcSAU SAU_V_OFF. zcSAU SAU_TR_MID. zcSAU SAU_TR_LINE. zcSAU SAU_TR_RZ. zcSAU SAU_TR_FLAGW.
    split; [exists j1; apply (T _ _ S1); apply DB; cszgSAU; lia|].
    split; [eapply (slots_set_afSAU m m' (ac_sp F) s af' W); [exact S2| exact MU| exact HW| exact HN]|].
    split; [exists j3; apply (T _ _ S3); apply DA; lia|].
    split; [apply (T _ _ S4); apply DA; lia|].
    split; [exists j5; apply (T _ _ S5); apply DA; lia|].
    split; [apply (T _ _ S6); apply DA; lia|].
    split.
    { split; [apply (T _ _ K1); apply DB; cszgSAU; lia|].
      split; [exists j2; apply (T _ _ K2); apply DB; cszgSAU; lia|].
      split; [exists ln; apply (T _ _ K3); apply DB; cszgSAU; lia|].
      split; [exists j4; apply (T _ _ K4); apply DB; cszgSAU; lia|].
      split; [apply (T _ _ K5); apply DB; cszgSAU; lia|].
      split; [apply (T _ _ K6); apply disjoint_from_band; [exact HA| |]; rewrite ?shadow_of_div; cszgSAU;
              unfold SHB, HIGHMEM_LO; lia|].
      apply (T _ _ K7). apply disjoint_from_band; [exact HA| |]; rewrite ?shadow_of_div; cszgSAU;
        unfold SAU_TR_SH_TAIL_OFF, SHB, HIGHMEM_LO; lia. }
    split; [eapply shz0_munch_band; [exact SZ| exact MU| exact HA| lia| lia| lia]|].
    split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.stk_wmonoA; [exact ST| lia| exact WM]|].
    unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
  Qed.
End KitBSAU.
