(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr FP RunConst Frame MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA ASpKitFSAU ASpKitSSAU ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpKitSAU ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_ser_callS.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
#[local] Ltac cszSA_in H :=
  repeat match type of H with
         | context [cells_size ?cs] => let n := eval vm_compute in (cells_size cs) in change (cells_size cs) with n in H
         end.

#[local] Ltac zcSSAU c := let v := eval vm_compute in c in change c with v in *.

Lemma K_valsSAU : K_RAW = 1 /\ K_ZBUF = 2 /\ K_DEF = 3 /\ K_INF = 4 /\ K_GZ = 5 /\ K_FD = 6.
Proof. repeat split; reflexivity. Qed.

 
Lemma pws_nthSAU : forall c i kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> 0 <= i -> nthN (Z.to_N i) (pws c) 0 = p.
Proof.
  intros c i kd p n E Hi. unfold pws. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
  apply nth_error_nth. rewrite nth_error_map, E. reflexivity.
Qed.

 
Lemma winSer_winFSAU {rc : runConstT} : forall F K SPE, spctx_okSAU F K SPE -> forall a, winSerSAU F a -> winFSAU F SPE a.
Proof.
  intros F K SPE SP a [Ha|Ha].
  - right. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.fk_fsize_trSAU as EFS.
    unfold winVA, V_A, SAU_V_OFF, SAU_V_SIZE in Ha. rewrite EFS. lia.
  - left. OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpCloseSAU.close_ctxSAU F K SPE SP. unfold SAU_S_OFF in Ha. lia.
Qed.

Lemma winV_winFSAU {rc : runConstT} : forall F K SPE, spctx_okSAU F K SPE -> forall a, winVA F a -> winFSAU F SPE a.
Proof. intros F K SPE SP a Ha. exact (winSer_winFSAU F K SPE SP a (or_introl Ha)). Qed.

 
Lemma spriv_S0SAU {rc : runConstT} : forall F K SPE s sv m, spctx_okSAU F K SPE -> sprivSAU F SPE s sv m ->
  shz0 psegsAUS m (ac_sp F + SAU_S_OFF) 20.
Proof.
  intros F K SPE s sv m SP (_ & _ & _ & _ & _ & _ & _ & SZ & _).
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpCloseSAU.close_ctxSAU F K SPE SP.
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub with (P := ac_sp F) (len := SPE - ac_sp F);
    [ | | | | | exact SZ]; unfold SAU_S_OFF; lia.
Qed.



Lemma sprivSAU_after_serSAU {rc : runConstT} (AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface) :
  forall F K SPE s sv m m' stream, spctx_okSAU F K SPE -> sprivSAU F SPE s sv m -> PS_cellsNSAU m' F stream ->
    presFA AI F (winSerSAU F) m m' ->
    (forall a, ac_sp F + SAU_S_OFF <= a < ac_sp F + SAU_S_OFF + 20 ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    sprivSAU F SPE s sv m'.
Proof.
  intros F K SPE s sv m m' stream SP ((j1 & S1) & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & ST & SW) PSN PR SHS.
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpCloseSAU.close_ctxSAU F K SPE SP.
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  pose proof fk_fsize_trSAU as EFS.
  pose proof (slotsSAU_cells_size s) as E1.
  pose proof (sv_cellsSAU_size sv) as E2.
  pose proof (div8_bounds (ac_fr F)) as DF. pose proof (div8_bounds (ac_sp F)) as DS8.
  unfold SAU_TR_FRAME, SAU_TR_SAVES in *.
   
  assert (KR : forall a, ac_sp F <= a < SPE -> ~ (ac_sp F + SAU_S_OFF <= a < ac_sp F + SAU_S_OFF + 20) -> eqon m m' a).
  { intros a Ha NS. unfold eqon. apply PR; [lia|]. left. split; [lia|].
    intros [Wa|Wa]; [| exact (NS Wa)]. unfold winVA in Wa. unfold ARM_STACK_A in ALS. lia. }
   
  assert (KF : forall a, ac_fr F <= a < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC ->
                 ~ winVA F a -> eqon m m' a).
  { intros a Ha NV. unfold eqon. apply PR; [lia|]. right. right. left.
    eexists. split; [exact FK5|].
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
    split; [exact Ha|].
    intros [Wa|Wa]; [exact (NV Wa)|]. unfold SAU_S_OFF in Wa. unfold ARM_STACK_A in ALS. lia. }
   
  assert (KS : forall a, SHB <= a ->
                 (ac_sp F <= 8 * (a - SHB) < 2^47
                  \/ (ac_fr F <= 8 * (a - SHB) < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC
                      /\ ~ winVA F (8 * (a - SHB))))
                 -> eqon m m' a).
  { intros a HS Ha. unfold eqon. rewrite <- (shadow_of_granule a HS).
    destruct (Z.le_gt_cases (ac_sp F + SAU_S_OFF) (8 * (a - SHB))) as [G1|G1];
      [destruct (Z.lt_ge_cases (8 * (a - SHB)) (ac_sp F + SAU_S_OFF + 20)) as [G2|G2]|];
      [exact (SHS _ (conj G1 G2))| |];
      (apply PR;
       [ rewrite shadow_of_granule by exact HS; unfold SHB in *; lia
       | right; right; right; right; exists (8 * (a - SHB)); split; [| split; [| reflexivity]];
         [ destruct Ha as [H|[H NV]];
           [ left; lia
           | right; eexists; split; [exact FK5|];
             cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size];
             exact H ]
         | intros [Wa|Wa]; [| lia]; destruct Ha as [H|[H NV]]; [| exact (NV Wa)];
           unfold winVA in Wa; unfold ARM_STACK_A in ALS; lia ] ]). }
   
  unfold PS_cellsNSAU in PSN. cbv zeta in PSN.
  match type of PSN with rw_cells _ _ _ ?cs => set (ps := cs) in PSN end.
  assert (CSZ : Z.of_nat (cells_size ps) = 20) by (subst ps; reflexivity).
   
  assert (S5' : exists j, rw_cells psegsAUS m' (ac_sp F + SAU_S_OFF) [CB 24 j]).
  { pose proof S5 as ((LW & _) & _). cbn [cells_wf cell_wf] in LW. destruct LW as [LL _].
    assert (L2 : rw_cells psegsAUS m (ac_sp F + SAU_S_OFF) ([CB 20 (firstn 20 j5)] ++ [CB 4 (skipn 20 j5)])).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact S5| | |].
      - cbn [app cells_wf cell_wf]. rewrite length_firstn, length_skipn, LL. repeat split.
      - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. apply firstn_skipn.
      - reflexivity. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.rw_cells_app in L2. destruct L2 as [_ T].
    change (Z.of_nat (cells_size [CB 20 (firstn 20 j5)])) with 20 in T.
    assert (T' : rw_cells psegsAUS m' (ac_sp F + SAU_S_OFF + 20) [CB 4 (skipn 20 j5)]).
    { eapply rw_cells_eqon; [exact T|]. intros a Ha. change (Z.of_nat (cells_size [CB 4 (skipn 20 j5)])) with 4 in Ha.
      apply KR; unfold SAU_S_OFF in *; lia. }
    assert (J : rw_cells psegsAUS m' (ac_sp F + SAU_S_OFF) (ps ++ [CB 4 (skipn 20 j5)])).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.rw_cells_app. split; [exact PSN|]. rewrite CSZ. exact T'. }
    exists (cells_bytes ps ++ skipn 20 j5).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.InitMem.rw_cells_recast; [exact J| | |].
    + cbn [cells_wf cell_wf]. split; [| exact I]. rewrite length_app, length_skipn, LL.
      rewrite (cells_bytes_length ps) by (subst ps; cbn; tauto). subst ps. reflexivity.
    + rewrite cells_bytes_app. cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    + subst ps. reflexivity. }
   
  assert (ST' : stk psegsAUS m' (ac_sp F) SPE).
  { destruct (stk_split psegsAUS m (ac_sp F) (ac_sp F + SAU_S_OFF) SPE ST ltac:(unfold SAU_S_OFF; lia)) as [STa STb].
    destruct (stk_split psegsAUS m (ac_sp F + SAU_S_OFF) (ac_sp F + SAU_S_OFF + 20) SPE STb ltac:(unfold SAU_S_OFF; lia))
      as [_ STc].
    pose proof (stk_of_rw_cells psegsAUS m' _ _ PSN) as STs. rewrite CSZ in STs.
    apply (stk_merge psegsAUS m' (ac_sp F) (ac_sp F + SAU_S_OFF) SPE); [| | unfold SAU_S_OFF; lia].
    - eapply stk_eqon; [exact STa|]. intros a Ha. apply KR; unfold SAU_S_OFF in *; lia.
    - apply (stk_merge psegsAUS m' (ac_sp F + SAU_S_OFF) (ac_sp F + SAU_S_OFF + 20) SPE); [exact STs| | unfold SAU_S_OFF; lia].
      eapply stk_eqon; [exact STc|]. intros a Ha. apply KR; unfold SAU_S_OFF in *; lia. }
  destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
  unfold sprivSAU, fkprivSAU.
  zcSSAU SAU_SLOT_OFF. zcSSAU SAU_GAP_OFF. zcSSAU SAU_SLOT_FR2. zcSSAU SAU_S_OFF. zcSSAU SAU_TR_SAVES.
  zcSSAU SAU_TR_MID. zcSSAU SAU_TR_LINE. zcSSAU SAU_TR_RZ. zcSSAU SAU_TR_FLAGW. zcSSAU SAU_TR_SH_TAIL_OFF.
  split; [exists j1; eapply rw_cells_eqon; [exact S1|]; intros a Ha; cszSA_in Ha; apply KR; lia|].
  split; [eapply rw_cells_eqon; [exact S2|]; intros a Ha; apply KR; lia|].
  split; [exists j3; eapply rw_cells_eqon; [exact S3|]; intros a Ha; cszSA_in Ha; apply KR; lia|].
  split; [eapply rw_cells_eqon; [exact S4|]; intros a Ha; cszSA_in Ha; apply KR; lia|].
  split; [exact S5'|].
  split; [eapply rw_cells_eqon; [exact S6|]; intros a Ha; apply KR; lia|].
  split.
  { split; [eapply rw_cells_eqon; [exact K1|]; intros a Ha; cszSA_in Ha; apply KF; [lia| unfold winVA, V_A, SAU_V_OFF, SAU_V_SIZE; lia]|].
    split; [exists j2; eapply rw_cells_eqon; [exact K2|]; intros a Ha; cszSA_in Ha; apply KF; [lia| unfold winVA, V_A, SAU_V_OFF, SAU_V_SIZE; lia]|].
    split; [exists ln; eapply rw_cells_eqon; [exact K3|]; intros a Ha; cszSA_in Ha; apply KF; [lia| unfold winVA, V_A, SAU_V_OFF, SAU_V_SIZE; lia]|].
    split; [exists j4; eapply rw_cells_eqon; [exact K4|]; intros a Ha; cszSA_in Ha; apply KF; [lia| unfold winVA, V_A, SAU_V_OFF, SAU_V_SIZE; lia]|].
    split; [eapply rw_cells_eqon; [exact K5|]; intros a Ha; cszSA_in Ha; apply KF; [lia| unfold winVA, V_A, SAU_V_OFF, SAU_V_SIZE; lia]|].
    split.
    - eapply rw_cells_eqon; [exact K6|]. intros a Ha. cszSA_in Ha. rewrite shadow_of_div in Ha.
      apply KS; [unfold SHB in *; lia|]. right.
      unfold winVA, V_A, SAU_V_OFF, SAU_V_SIZE, SHB in *. split; [Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia].
    - eapply rw_cells_eqon; [exact K7|]. intros a Ha. cszSA_in Ha. rewrite shadow_of_div in Ha.
      apply KS; [unfold SHB in *; lia|]. right.
      unfold winVA, V_A, SAU_V_OFF, SAU_V_SIZE, SHB in *. split; [Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia]. }
  split.
  { eapply shz0_eqon; [exact SZ|]. intros a Ha. rewrite nshz_val in Ha by lia. rewrite shadow_of_div in Ha.
    pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
    apply KS; [unfold SHB in *; lia|]. left. unfold SHB in *. Z.div_mod_to_equations. lia. }
  split; [exact ST'|].
  eapply shw_eqon; [exact SW|]. intros a Ha. rewrite nshz_val in Ha by lia. rewrite shadow_of_div in Ha.
  pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
  apply KS; [unfold SHB in *; lia|]. left. unfold SHB in *. Z.div_mod_to_equations. lia.
Qed.

Section SerCallSAUProof.
  Context {rc : runConstT}.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Variable AI        : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LAWS : ser_lawsSAU zser_def zser_inf zser_gz zser_fd gz_defrep gz_infrep gz_rhinv gz_whinv librep hp AI.

   
  Lemma presFA_monoSAU : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presFA AI F W m m' -> presFA AI F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|]. unfold aclientA in *.
    destruct HC as [[H1 H2]|[H|[(b & Hb & H1 & H2)|[H|(a' & H1 & H2 & H3)]]]].
    - left. split; [exact H1| intro X; apply H2, HW, X].
    - right; left; exact H.
    - right; right; left. exists b. split; [exact Hb|]. split; [exact H1| intro X; apply H2, HW, X].
    - right; right; right; left; exact H.
    - right; right; right; right. exists a'. split; [exact H1|]. split; [intro X; apply H2, HW, X| exact H3].
  Qed.

  Lemma hs_rel_nth_errorSAU : forall hs cs i kd p n,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.hs_rel_nth; [exact R| lia].
  Qed.

   
  Lemma slot_factsLSAU : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ 0 <= kd <= 64.
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_errorSAU _ _ _ _ _ _ HS E) as HR.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity| exact KR]|]). exact KR.
  Qed.

   
  Lemma ser_ok_genSAU : forall kind streamf, ser_stmtSAU librep hp AI kind streamf ->
    forall F K SPE RNG (d : DS) st m s sv c (i : N) o n p stream
      (ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c -> sprivSAU F SPE s sv m -> dinv d ->
    PS_cells0SAU m F -> (i < 16)%N ->
    nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream -> nthN i (pws c) 0 = p ->
    (ra = wz SAU_SER_RA_P1 \/ ra = wz SAU_SER_RA_P2) -> frm0 fc ->
    ExecF.evtF psegsAUS RNG
      (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
         ms' = MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0' t1' t2' s0 s1 (wz 0) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
         /\ frm0 fc' /\ MemInvA librep hp AI F RNG d st m' /\ sprivSAU F SPE s sv m' /\ presFA AI F (winFSAU F SPE) m m'
         /\ presFA AI F (winSerSAU F) m m' /\ PS_cellsNSAU m' F stream)
      (MS (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz kind) (wz p) (wz n) (wz (ac_sp F + SAU_S_OFF))
               a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz SAU_DSL_SERIALIZE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros kind streamf H. intros until fc. intros SP FP MC SPR DI PS0 IR EE ES EPW HRA FRM.
    pose proof (spriv_S0SAU F K SPE s sv m SP SPR) as S0.
    eapply ExecF.evtF_mono.
    { exact (H F K SPE RNG d st c i o n stream ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz kind) (wz p) (wz n)
               (wz (ac_sp F + SAU_S_OFF)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m SP FP MC DI PS0 S0 IR EE ES
               eq_refl eq_refl eq_refl HRA eq_refl ltac:(rewrite EPW; reflexivity) eq_refl eq_refl FRM). }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI'
                & PSN & PR & SHS).
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|].
    split; [exact (sprivSAU_after_serSAU AI F K SPE s sv m m' stream SP SPR PSN PR SHS)|].
    split; [exact (presFA_monoSAU F (winSerSAU F) (winFSAU F SPE) m m' (winSer_winFSAU F K SPE SP) PR)|].
    split; [exact PR| exact PSN].
  Qed.

   
  Lemma ser_callSAU : ser_callSAU_stmt zser_def zser_inf zser_gz zser_fd librep hp AI.
  Proof.
    destruct LAWS as (LR_KINDS & LR_SLOTX & SER_DEF & SER_INF & SER_RAW & SER_ZBUF & SER_GZ & SER_FD & SER_BAD).
    unfold ser_callSAU_stmt.
    intros until fc. intros SP FP MC SPR DI FRM IR NTH KNZ HS0 HRA.
    pose proof MC as (LA & LBL & errv & VT & REL & WF & CH & SCR & HPa & LR & _).
    destruct (slot_factsLSAU F d c m (pws c) LA LBL i REL WF LR IR) as (kd' & p' & n' & NTH' & EKD & HPP & PRG & EN & KDR).
    rewrite NTH in NTH'. injection NTH' as <- <- <-.
    set (e := nthN (Z.to_N i) (d_h d) h_empty) in *.
    assert (IN : In e (d_h d)).
    { subst e. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.nthN_nth. apply nth_In. pose proof (vw_h_len _ WF) as DL. lia. }
    pose proof (LR_KINDS m d (pws c) LA LBL LR e IN) as (KD & KI & K0 & _ & KR & KZ & KG & KF).
    pose proof (pws_nthSAU c i kd p n NTH ltac:(lia)) as EPW.
    assert (IRN : (Z.to_N i < 16)%N) by lia.
    assert (EE : forall kind o, h_kind e = kind -> h_p e = Some o ->
                 nthN (Z.to_N i) (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |}).
    { intros kind o Ek Ep. fold e. destruct e as [hk hpp hn]. cbn in *. subst. reflexivity. }
    Local Ltac ok_caseSAU SERK HK EK EP EE SP FP MC SPR DI HS0 IRN EPW HRA FRM EN :=
      rewrite EK; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono;
      [ eapply (ser_ok_genSAU _ _ SERK);
        [exact SP| exact FP| exact MC| exact SPR| exact DI| exact HS0| exact IRN| apply EE; [exact HK| first [exact EP| reflexivity]]
        | reflexivity| exact EPW| exact HRA| exact FRM]
      | intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI'
                    & SPR' & PRF & PRS & PSN);
        exists 0, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m';
        split; [reflexivity|]; split; [exact FRM'|]; split; [exact MI'|]; split; [exact SPR'|]; split; [exact PRF|];
        try rewrite EP; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.ser_valSA]; try rewrite <- EN;
        split; [reflexivity| split; [exact PRS| exact PSN]] ].
    destruct (h_p e) as [o|] eqn:EP.
    - destruct o as [bs|bs|z ds|z st'|g|fd].
      + assert (HK : h_kind e = K_RAW) by (apply (proj2 KR); eauto). assert (EK : kd = K_RAW) by (rewrite EKD; exact HK).
        ok_caseSAU SER_RAW HK EK EP EE SP FP MC SPR DI HS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_ZBUF) by (apply (proj2 KZ); eauto). assert (EK : kd = K_ZBUF) by (rewrite EKD; exact HK).
        ok_caseSAU SER_ZBUF HK EK EP EE SP FP MC SPR DI HS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_DEF) by (apply (proj2 KD); eauto). assert (EK : kd = K_DEF) by (rewrite EKD; exact HK).
        ok_caseSAU SER_DEF HK EK EP EE SP FP MC SPR DI HS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_INF) by (apply (proj2 KI); eauto). assert (EK : kd = K_INF) by (rewrite EKD; exact HK).
        ok_caseSAU SER_INF HK EK EP EE SP FP MC SPR DI HS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_GZ) by (apply (proj2 KG); eauto). assert (EK : kd = K_GZ) by (rewrite EKD; exact HK).
        ok_caseSAU SER_GZ HK EK EP EE SP FP MC SPR DI HS0 IRN EPW HRA FRM EN.
      + assert (HK : h_kind e = K_FD) by (apply (proj2 KF); eauto). assert (EK : kd = K_FD) by (rewrite EKD; exact HK).
        ok_caseSAU SER_FD HK EK EP EE SP FP MC SPR DI HS0 IRN EPW HRA FRM EN.
    -  
      assert (NK : ~ (1 <= kd <= 6)).
      { intros Hk. destruct K_valsSAU as (E1 & E2 & E3 & E4 & E5 & E6).
        assert (KC : kd = K_RAW \/ kd = K_ZBUF \/ kd = K_DEF \/ kd = K_INF \/ kd = K_GZ \/ kd = K_FD) by lia.
        rewrite EKD in KC.
        destruct KC as [X|[X|[X|[X|[X|X]]]]];
          [ destruct (proj1 KR X) as (? & Y)| destruct (proj1 KZ X) as (? & Y)| destruct (proj1 KD X) as (? & ? & Y)
          | destruct (proj1 KI X) as (? & ? & Y)| destruct (proj1 KG X) as (? & Y)| destruct (proj1 KF X) as (? & Y)]; congruence. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
      { exact (SER_BAD F K SPE RNG d st c kd ra (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz kd) (wz p) (wz n)
                 (wz (ac_sp F + SAU_S_OFF)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m SP FP MC ltac:(lia) NK
                 eq_refl eq_refl eq_refl HRA eq_refl FRM). }
      intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & -> & FRM' & MI' & PR').
      exists 1, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m'.
      split; [reflexivity|]. split; [exact FRM'|]. split; [exact MI'|].
      split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSSAU.sprivSAU_presFA AI F K SPE (winVA F) s sv m m' SP SPR PR'
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSSAU.win_privSAU_winVA F K SPE SP))|].
      split; [exact (presFA_monoSAU F (winVA F) (winFSAU F SPE) m m' (winV_winFSAU F K SPE SP) PR')|].
      try rewrite EP. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.ser_valSA]. reflexivity.
  Qed.
End SerCallSAUProof.
