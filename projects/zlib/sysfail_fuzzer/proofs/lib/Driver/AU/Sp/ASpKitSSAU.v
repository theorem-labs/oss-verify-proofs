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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk.
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.

 
#[local] Ltac cszSA_in H :=
  repeat match type of H with
         | context [cells_size ?cs] => let n := eval vm_compute in (cells_size cs) in change (cells_size cs) with n in H
         end.

#[local] Ltac zcSSAU c := let v := eval vm_compute in c in change c with v in *.

Section KitSSAU.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.



Definition win_privSAU (F : actxA) (W : Z -> Prop) : Prop :=
  forall a, W a -> a < ac_sp F /\ (a < ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC <= a \/ winVA F a).

Lemma win_privSAU_winVA : forall F K SPE, spctx_okSAU F K SPE -> win_privSAU F (winVA F).
Proof.
  intros F K SPE SP a Wa. close_ctxSAU F K SPE SP. split; [| right; right; exact Wa].
  unfold winVA in Wa. unfold ARM_STACK_A in ALS. lia.
Qed.



Lemma win_privSAU_winArmSAU : forall F K SPE FB, spctx_okSAU F K SPE ->
  FB + SAU_DS_FKN <= ac_sp F ->
  (FB + SAU_DS_FKN <= ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC <= FB + SAU_DS_LOC) ->
  win_privSAU F (winArmSAU F FB).
Proof.
  intros F K SPE FB SP HS HA a [H|H]; [| exact (win_privSAU_winVA F K SPE SP a H)].
  split; [lia|]. destruct HA as [L|L]; [left; lia| right; left; lia].
Qed.

 
Lemma sprivSAU_presFA : forall F K SPE (W : Z -> Prop) s sv m m',
  spctx_okSAU F K SPE -> sprivSAU F SPE s sv m -> presFA AI F W m m' -> win_privSAU F W ->
  sprivSAU F SPE s sv m'.
Proof.
  intros F K SPE W s sv m m' SP ((j1 & S1) & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & ST & SW) PR HW.
  close_ctxSAU F K SPE SP.
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  pose proof fk_fsize_trSAU as EFS.
  pose proof (slotsSAU_cells_size s) as E1.
  pose proof (sv_cellsSAU_size sv) as E2.
  pose proof (div8_bounds (ac_fr F)) as DF. pose proof (div8_bounds (ac_sp F)) as DS8.
  unfold SAU_TR_FRAME, SAU_TR_SAVES in *.
   
  assert (KR : forall a, ac_sp F <= a < SPE -> eqon m m' a).
  { intros a Ha. unfold eqon. apply PR; [lia|]. left. split; [lia|]. intros Wa. destruct (HW a Wa) as [L _]. lia. }
  assert (KF : forall a, ac_fr F <= a < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC -> ~ winVA F a -> eqon m m' a).
  { intros a Ha NV. unfold eqon. apply PR; [lia|]. right. right. left.
    eexists. split; [exact FK5|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. split; [exact Ha|].
    intros Wa. destruct (HW a Wa) as [_ [L|[L|L]]]; [lia| lia| exact (NV L)]. }
  assert (KS : forall a, SHB <= a ->
                 (ac_sp F <= 8 * (a - SHB) < 2^47
                  \/ (ac_fr F <= 8 * (a - SHB) < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC /\ ~ winVA F (8 * (a - SHB))))
                 -> eqon m m' a).
  { intros a HS Ha. unfold eqon. rewrite <- (shadow_of_granule a HS). apply PR.
    { rewrite shadow_of_granule by exact HS. unfold SHB in *. lia. }
    right. right. right. right. exists (8 * (a - SHB)). split; [| split; [| reflexivity]].
    - destruct Ha as [H|[H NV]]; [left; lia| right].
      eexists. split; [exact FK5|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size]. exact H.
    - intros Wa. destruct (HW _ Wa) as [L1 L2]. destruct Ha as [H|[H NV]]; [lia|].
      destruct L2 as [L|[L|L]]; [lia| lia| exact (NV L)]. }
  destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
  unfold sprivSAU, fkprivSAU.
  zcSSAU SAU_SLOT_OFF. zcSSAU SAU_GAP_OFF. zcSSAU SAU_SLOT_FR2. zcSSAU SAU_S_OFF. zcSSAU SAU_TR_SAVES.
  zcSSAU SAU_TR_MID. zcSSAU SAU_TR_LINE. zcSSAU SAU_TR_RZ. zcSSAU SAU_TR_FLAGW. zcSSAU SAU_TR_SH_TAIL_OFF.
  split; [exists j1; eapply rw_cells_eqon; [exact S1|]; intros a Ha; cszSA_in Ha; apply KR; lia|].
  split; [eapply rw_cells_eqon; [exact S2|]; intros a Ha; apply KR; lia|].
  split; [exists j3; eapply rw_cells_eqon; [exact S3|]; intros a Ha; cszSA_in Ha; apply KR; lia|].
  split; [eapply rw_cells_eqon; [exact S4|]; intros a Ha; cszSA_in Ha; apply KR; lia|].
  split; [exists j5; eapply rw_cells_eqon; [exact S5|]; intros a Ha; cszSA_in Ha; apply KR; lia|].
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
  split; [eapply stk_eqon; [exact ST|]; intros a Ha; apply KR; lia|].
  eapply shw_eqon; [exact SW|]. intros a Ha. rewrite nshz_val in Ha by lia. rewrite shadow_of_div in Ha.
  pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
  apply KS; [unfold SHB in *; lia|]. left. unfold SHB in *. Z.div_mod_to_equations. lia.
Qed.
End KitSSAU.
