(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA A_minvA ASpKitSA ASpKitFSA ASpCloseSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size.



Definition up_ctxSA (F : actxA) : actxA :=
  ACTXA (ac_sp F + 128) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (ac_fk F) (ac_pay F) (ac_cfg F) (ac_lo F)
        (ac_ab F) (ac_L F).

Section SlotsSA.
Context {rc : runConstT}.

Lemma rw_cells_skipSA : forall m A cs n, rw_cells psegsAS m A cs ->
  rw_cells psegsAS m (A + Z.of_nat (cells_size (firstn n cs))) (skipn n cs).
Proof. intros m A cs n H. rewrite <- (firstn_skipn n cs) in H. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H. exact (proj2 H). Qed.
Lemma rw_cells_takeSA : forall m A cs n, rw_cells psegsAS m A cs -> rw_cells psegsAS m A (firstn n cs).
Proof. intros m A cs n H. rewrite <- (firstn_skipn n cs) in H. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in H. exact (proj1 H). Qed.

#[local] Ltac slcbnSA H := unfold sa_tr_slot_cells in H;
  cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H.

 
Lemma slots_reSA : forall m A FK SHF SM k af rep X sh sn st pad,
  rw_cells psegsAS m A (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad) ->
  rw_cells psegsAS m (A + 112) [C8 (Z_to_bv 64 af)]
  /\ rw_cells psegsAS m (A + 232) [C8 (Z_to_bv 64 (Z.land (pk_c0 k) 3))]
  /\ rw_cells psegsAS m (A + 320) [C8 (Z_to_bv 64 rep)].
Proof.
  intros m A FK SHF SM k af rep X sh sn st pad H. split; [| split].
  - pose proof (rw_cells_takeSA _ _ _ 1 (rw_cells_skipSA _ _ _ 14 H)) as H1. slcbnSA H1. exact H1.
  - pose proof (rw_cells_takeSA _ _ _ 1 (rw_cells_skipSA _ _ _ 29 H)) as H1. slcbnSA H1. exact H1.
  - pose proof (rw_cells_takeSA _ _ _ 1 (rw_cells_skipSA _ _ _ 40 H)) as H1. slcbnSA H1. exact H1.
Qed.

 
Lemma slots_set_afSA : forall m m' A FK SHF SM k af rep X sh sn st pad af' W,
  rw_cells psegsAS m A (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad) -> munch W m m' ->
  win_in (A + 112) (A + 120) W -> rw_cells psegsAS m' (A + 112) [C8 (Z_to_bv 64 af')] ->
  rw_cells psegsAS m' A (sa_tr_slot_cells FK SHF SM k af' rep X sh sn st pad).
Proof.
  intros m m' A FK SHF SM k af rep X sh sn st pad af' W H MU HW HN.
  pose proof (rw_cells_takeSA _ _ _ 14 H) as HPRE. pose proof (rw_cells_skipSA _ _ _ 15 H) as HPOST.
  slcbnSA HPRE. slcbnSA HPOST.
  assert (P1 : rw_cells psegsAS m' A (firstn 14 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad))).
  { unfold sa_tr_slot_cells. cbn [firstn]. eapply rw_cells_munchD; [exact HPRE| exact MU|].
    eapply disjoint_from_in; [exact HW|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
  assert (P2 : rw_cells psegsAS m' (A + 120) (skipn 15 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad))).
  { unfold sa_tr_slot_cells. cbn [skipn]. eapply rw_cells_munchD; [exact HPOST| exact MU|].
    eapply disjoint_from_in; [exact HW|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
  change (sa_tr_slot_cells FK SHF SM k af' rep X sh sn st pad) with
    (firstn 14 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad) ++ [C8 (Z_to_bv 64 af')]
     ++ skipn 15 (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad)).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app. split; [exact P1|].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app.
  unfold sa_tr_slot_cells. cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
  split; [exact HN|]. replace (A + 112 + 8) with (A + 120) by lia.
  unfold sa_tr_slot_cells in P2. cbn [skipn] in P2. exact P2.
Qed.
End SlotsSA.

Section KitBSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  Lemma up_ctx_siteSA : forall F K SPE, spctx_okSA F K SPE -> actx_siteA (up_ctxSA F).
  Proof.
    intros F K SPE SP. pose proof (al_top_speSA F K SPE SP) as ATS. close_ctxSA F K SPE SP.
    pose proof SP as (_ & _ & _ & _ & _ & SAB & _).
    destruct (actx_okA_site F AOK) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17).
    unfold actx_siteA, up_ctxSA, V_A in *. cbn [ac_sp ac_lo ac_ab ac_fr ac_buf ac_lb ac_L ac_fk].
    refine (conj _ (conj B2 (conj _ (conj _ (conj B5 (conj B6 (conj B7 (conj _ (conj B9 (conj B10 (conj B11 (conj B12
              (conj B13 (conj B14 (conj B15 (conj B16 B17)))))))))))))))).
    - Z.div_mod_to_equations. lia.
    - lia.
    - lia.
    - lia.
  Qed.

   
  Lemma warm_rfSA : forall F K SPE lo hi W, spctx_okSA F K SPE -> win_in lo hi W -> ac_sp F <= lo -> hi <= ac_sp F + 128 ->
    warmA (up_ctxSA F) W [].
  Proof.
    intros F K SPE lo hi W SP HW L1 L2. close_ctxSA F K SPE SP.
    unfold warmA, warmGA. eapply Forall_impl; [| exact HW].
    intros [l h] X. cbn [fst snd] in X. unfold warm_bodyA, warm_baseA. cbn [fst snd]. left.
    unfold up_ctxSA. cbn [ac_lo ac_sp]. unfold ARM_STACK_A in ALS. lia.
  Qed.

  

  Lemma aclient_upSA : forall F K SPE a, spctx_okSA F K SPE -> aclientA AI F (winFSA F SPE) a ->
    aclientA AI (up_ctxSA F) (winVA (up_ctxSA F)) a.
  Proof.
    intros F K SPE a SP HC. close_ctxSA F K SPE SP. unfold SA_V_SIZE in VLO.
    unfold aclientA in *. unfold up_ctxSA. cbn [ac_sp ac_lb ac_fk].
    destruct HC as [[H1 H2]|[H|[(b & Hb & Hr & NW)|[H|(a' & Ha' & NW & E)]]]].
    - left. unfold winFSA in H2. split; [lia|]. unfold winVA, V_A, SA_V_SIZE in *. cbn [ac_fr]. unfold ARM_STACK_A in ALS. lia.
    - right. left. exact H.
    - right. right. left. exists b. split; [exact Hb|]. split; [exact Hr|].
      intros WV. exact (NW (winVA_winFSA F SPE a WV)).
    - right. right. right. left. exact H.
    - right. right. right. right. exists a'. split; [| split; [| exact E]].
      + destruct Ha' as [X|X]; [left| right; exact X]. unfold winFSA in NW. lia.
      + intros WV. exact (NW (winVA_winFSA F SPE a' WV)).
  Qed.

   
  Lemma presFA_rfSA : forall F K SPE RNG (st : PStateA) m m' W lo hi,
    spctx_okSA F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegsAS m m' -> win_in lo hi W -> ac_sp F <= lo -> hi <= ac_sp F + 128 ->
    presFA AI F (winFSA F SPE) m m'.
  Proof.
    intros F K SPE RNG st m m' W lo hi SP HP MU WM HW L1 L2.
    assert (HP' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L (up_ctxSA F)) RNG (psa_m st)
                    (map to_ablock (ac_lb (up_ctxSA F) ++ [] ++ []) ++ ac_fk (up_ctxSA F)) m).
    { unfold up_ctxSA. cbn [ac_L ac_lb ac_fk]. rewrite !app_nil_r. exact HP. }
    assert (SI : scr_ivsA [] []) by (intros iv []).
    pose proof (presF_armA AI (up_ctxSA F) RNG st [] [] m m' W [] HP' (up_ctx_siteSA F K SPE SP) MU WM
                  (warm_rfSA F K SPE lo hi W SP HW L1 L2) SI) as PR.
    intros a Ha HC. exact (PR a Ha (aclient_upSA F K SPE a SP HC)).
  Qed.

   
  Lemma statics0SA_munch_rf : forall F K SPE m m' W lo hi, spctx_okSA F K SPE -> statics0SA m -> munch W m m' ->
    win_in lo hi W -> ac_sp F <= lo -> statics0SA m'.
  Proof.
    intros F K SPE m m' W lo hi SP ((ar & RA & S1) & S2 & S3 & S4 & S5 & S6 & S7) MU HW L1.
    close_ctxSA F K SPE SP. unfold SA_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
    assert (DL : forall A n, A + n <= V_A F -> disjoint_from W A n).
    { intros A n H. eapply disjoint_from_in; [exact HW| left; lia]. }
    assert (T : forall A cs, rw_cells psegsAS m A cs -> A + Z.of_nat (cells_size cs) <= V_A F -> rw_cells psegsAS m' A cs).
    { intros A cs H HB. eapply rw_cells_munchD; [exact H| exact MU| apply DL; exact HB]. }
    unfold statics0SA.
    split; [exists ar; split; [exact RA|]; eapply T; [exact S1|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SA_V_OFF; lia|].
    split; [eapply T; [exact S2|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SA_V_OFF; lia|].
    split; [eapply T; [exact S3|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SA_V_OFF; lia|].
    split; [eapply T; [exact S4|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SA_V_OFF; lia|].
    split; [eapply T; [exact S5|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SA_V_OFF; lia|].
    split; [eapply T; [exact S6|]; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold V_A, SA_V_OFF; lia|].
    eapply T; [exact S7|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. unfold V_A, SA_V_OFF. lia.
  Qed.

   
  #[local] Ltac rfpSA WA HP' SI AOK' MU WM :=
    first [exact WA | exact HP' | exact SI | exact AOK' | exact MU | exact WM | (intros X; discriminate X) | exact 0 | eassumption].

   
  Lemma AHEAP_munch_rf : forall F K SPE RNG (st : PStateA) m m' W lo hi,
    spctx_okSA F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegsAS m m' -> win_in lo hi W -> ac_sp F <= lo -> hi <= ac_sp F + 128 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m'.
  Proof.
    intros F K SPE RNG st m m' W lo hi SP HP MU WM HW L1 L2.
    pose proof (up_ctx_siteSA F K SPE SP) as AOK'.
    pose proof (warm_rfSA F K SPE lo hi W SP HW L1 L2) as WA.
    assert (SI : scr_ivsA [] []) by (intros iv []).
    assert (HP' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L (up_ctxSA F)) RNG (psa_m st) (LBa (up_ctxSA F) [] []) m).
    { unfold LBa, up_ctxSA. cbn [ac_L ac_lb ac_fk]. rewrite !app_nil_r. exact HP. }
    assert (HQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L (up_ctxSA F)) RNG (psa_m st) (LBa (up_ctxSA F) [] []) m').
    { eapply AHEAP_frame_armA with (F := up_ctxSA F); rfpSA WA HP' SI AOK' MU WM. }
    unfold LBa, up_ctxSA in HQ. cbn [ac_L ac_lb ac_fk] in HQ. rewrite !app_nil_r in HQ. exact HQ.
  Qed.

   
  Lemma BaseSA_munch_rf : forall F K SPE RNG d (st : PStateA) m m' W lo hi,
    spctx_okSA F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    BaseSA F RNG d st m -> munch W m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    win_in lo hi W -> ac_sp F <= lo -> hi <= ac_sp F + 128 ->
    BaseSA F RNG d st m'.
  Proof.
    intros F K SPE RNG d st m m' W lo hi SP HP BASE MU WM MI' HW L1 L2.
    pose proof (up_ctx_siteSA F K SPE SP) as AOK'.
    pose proof (warm_rfSA F K SPE lo hi W SP HW L1 L2) as WA.
    assert (SI : scr_ivsA [] []) by (intros iv []).
    assert (HP' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L (up_ctxSA F)) RNG (psa_m st) (LBa (up_ctxSA F) [] []) m).
    { unfold LBa, up_ctxSA. cbn [ac_L ac_lb ac_fk]. rewrite !app_nil_r. exact HP. }
    close_ctxSA F K SPE SP. unfold SA_V_SIZE in VLO.
    destruct BASE as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & (PM & PR) & B18 & B19).
    assert (DL : forall A n, A + n <= ac_sp F -> disjoint_from W A n).
    { intros A n H. eapply disjoint_from_in; [exact HW| left; lia]. }
    assert (HA : win_amem W).
    { unfold win_amem. eapply Forall_impl; [| exact HW]. intros [l h] X. cbn [fst snd] in *.
      unfold amem_rng, HIGHMEM_LO. unfold ARM_STACK_A in ALS. lia. }
    assert (INB' : In (ac_buf F) (ac_lb (up_ctxSA F) ++ lib_arenaA [] ++ [])).
    { unfold up_ctxSA. cbn [ac_lb]. apply in_or_app. left. exact INB. }
    pose proof (Zle_0_nat (length (d_prog d))) as LP0. pose proof (Zle_0_nat (length (d_cfg d))) as LC0.
    unfold Prelim.zlength in B5, B6, B7.
    unfold BaseSA.
    split; [eapply aef_cells_frame_armA with (F := up_ctxSA F); rfpSA WA HP' SI AOK' MU WM|].
    split; [eapply stdout_file_munchA; [exact B2| exact MU| apply DL; unfold ARM_STACK_A in ALS; lia| apply DL; unfold ARM_STACK_A in ALS; lia]|].
    split; [eapply bytes_at_blk_frame_armA with (F := up_ctxSA F) (b := ac_buf F);
            first [exact INB' | exact B3 | (unfold Prelim.zlength, to_bytes; rewrite ?length_map; lia) | rfpSA WA HP' SI AOK' MU WM]|].
    split; [eapply bytes_at_blk_frame_armA with (F := up_ctxSA F) (b := ac_buf F);
            first [exact INB' | exact B4 | (unfold Prelim.zlength, to_bytes; rewrite ?length_map; lia) | rfpSA WA HP' SI AOK' MU WM]|].
    unfold Prelim.zlength.
    split; [exact B5|]. split; [exact B6|]. split; [exact B7|].
    split; [eapply errno_frame_armA with (F := up_ctxSA F); rfpSA WA HP' SI AOK' MU WM|].
    split; [eapply astdout_ptr_cells_frame_armA with (F := up_ctxSA F); rfpSA WA HP' SI AOK' MU WM|].
    split; [exact MI'|].
    split; [eapply stk_munchA; [exact B11| exact MU| exact WM| apply DL; lia]|].
    split; [eapply rauxv_ok_frame_armA with (F := up_ctxSA F); rfpSA WA HP' SI AOK' MU WM|].
    split; [eapply rt_cells_frame_armA with (F := up_ctxSA F); rfpSA WA HP' SI AOK' MU WM|].
    split; [unfold stk_shz0 in *; eapply shz0_munch_band; [exact B14| exact MU| exact HA| | |]; unfold ARM_STACK_A in *; lia|].
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact B15| exact WM]|].
    split; [eapply glob_shz_frame_armA with (F := up_ctxSA F); rfpSA WA HP' SI AOK' MU WM|].
    split; [split; [eapply penvA_m_frame_armA with (F := up_ctxSA F); rfpSA WA HP' SI AOK' MU WM| exact PR]|].
    split; [eapply sys_cells_imgSA; [exact B18| exact MU| apply DL; unfold ARM_STACK_A in ALS; lia]|].
    eapply sbufs_cellsA_img; [exact B19| exact MU| apply DL; unfold ARM_STACK_A in ALS; lia].
  Qed.
   
  #[local] Ltac cszgSA :=
    repeat match goal with
           | |- context [cells_size ?cs] => let n := eval vm_compute in (cells_size cs) in change (cells_size cs) with n
           end.

   
  Lemma sprivSA_set_afSA : forall F K SPE k s sv m m' W af',
    spctx_okSA F K SPE -> sprivSA F SPE k s sv m -> munch W m m' -> wmono psegsAS m m' ->
    win_in (ac_sp F + 112) (ac_sp F + 120) W -> rw_cells psegsAS m' (ac_sp F + 112) [C8 (Z_to_bv 64 af')] ->
    sprivSA F SPE k (PSLSA af' (ps_rep s)) sv m'.
  Proof.
    intros F K SPE k s sv m m' W af' SP ((X & sh & sn & stw & pad & S1) & (padc & EP & S2) & FK & SZ & SW) MU WM HW HN.
    close_ctxSA F K SPE SP. unfold SA_V_SIZE in VLO. unfold ARM_STACK_A in ALS.
    pose proof fk_fsize_trSA as EFS. pose proof (div8_bounds (ac_fr F)) as DF.
    assert (P0 : 0 <= Z.of_nat (cells_size padc)) by lia.
    assert (HA : win_amem W).
    { unfold win_amem. eapply Forall_impl; [| exact HW]. intros [l h] X0. cbn [fst snd] in *.
      unfold amem_rng, HIGHMEM_LO. lia. }
    assert (DB : forall A n, A + n <= ac_sp F + 112 -> disjoint_from W A n).
    { intros A n H. eapply disjoint_from_in; [exact HW| left; lia]. }
    assert (DA : forall A n, ac_sp F + 120 <= A -> disjoint_from W A n).
    { intros A n H. eapply disjoint_from_in; [exact HW| right; lia]. }
    assert (T : forall A cs, rw_cells psegsAS m A cs -> disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells psegsAS m' A cs).
    { intros A cs H D. eapply rw_cells_munchD; [exact H| exact MU| exact D]. }
    unfold sprivSA. cbn [ps_af ps_rep].
    split; [exists X, sh, sn, stw, pad; eapply slots_set_afSA; [exact S1| exact MU| exact HW| exact HN]|].
    split; [exists padc; split; [exact EP|]; apply (T _ _ S2); apply DA; unfold SA_TR_FRAME, SA_TR_SAVES; lia|].
    split.
    { destruct FK as (K1 & (j1 & K2) & (j2 & K3) & (ln & K4) & (j3 & K5) & K6 & K7 & K8). unfold fkprivSA.
      split; [apply (T _ _ K1); apply DB; cszgSA; unfold V_A, SA_V_OFF in VLO; lia|].
      split; [exists j1; apply (T _ _ K2); apply DB; cszgSA; unfold V_A, SA_V_OFF in VLO; lia|].
      split; [exists j2; apply (T _ _ K3); apply DB; cszgSA; unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia|].
      split; [exists ln; apply (T _ _ K4); apply DB; cszgSA; unfold V_A, SA_V_OFF, SA_TR_LINE in *; lia|].
      split; [exists j3; apply (T _ _ K5); apply DB; cszgSA; unfold V_A, SA_V_OFF, SA_TR_LINE, SA_TR_LINE_SZ in *; lia|].
      split; [apply (T _ _ K6); apply DB; cszgSA; unfold V_A, SA_V_OFF in VLO; lia|].
      split; [apply (T _ _ K7); apply disjoint_from_band; [exact HA| |]; rewrite ?shadow_of_div; cszgSA; unfold SHB, HIGHMEM_LO; lia|].
      apply (T _ _ K8). apply disjoint_from_band; [exact HA| |]; rewrite ?shadow_of_div; cszgSA; unfold SA_TR_SH_TL, SHB, HIGHMEM_LO; lia. }
    split; [eapply shz0_munch_band; [exact SZ| exact MU| exact HA| lia| lia| lia]|].
    unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
  Qed.
End KitBSA.
