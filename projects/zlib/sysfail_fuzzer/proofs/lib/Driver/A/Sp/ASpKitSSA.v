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

 
#[local] Ltac cszSA_in H :=
  repeat match type of H with
         | context [cells_size ?cs] => let n := eval vm_compute in (cells_size cs) in change (cells_size cs) with n in H
         end.

Section KitSSA.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.



Definition win_privSA (F : actxA) (W : Z -> Prop) : Prop :=
  forall a, W a -> a < ac_sp F /\ (a < ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC <= a \/ winVA F a).

Lemma win_privSA_winVA : forall F K SPE, spctx_okSA F K SPE -> win_privSA F (winVA F).
Proof.
  intros F K SPE SP a Wa. close_ctxSA F K SPE SP. split; [| right; right; exact Wa].
  unfold winVA in Wa. unfold ARM_STACK_A in ALS. lia.
Qed.



Lemma win_privSA_winArmSA : forall F K SPE FB, spctx_okSA F K SPE ->
  FB + SA_DS_FKN <= ac_sp F ->
  (FB + SA_DS_FKN <= ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC <= FB + SA_DS_LOC) ->
  win_privSA F (winArmSA F FB).
Proof.
  intros F K SPE FB SP HS HA a [H|H]; [| exact (win_privSA_winVA F K SPE SP a H)].
  split; [lia|]. destruct HA as [L|L]; [left; lia| right; left; lia].
Qed.

 
Lemma sprivSA_presFA : forall F K SPE (W : Z -> Prop) k s sv m m',
  spctx_okSA F K SPE -> sprivSA F SPE k s sv m -> presFA AI F W m m' -> win_privSA F W ->
  sprivSA F SPE k s sv m'.
Proof.
  intros F K SPE W k s sv m m' SP ((X & sh & sn & st & pad & S1) & (padc & EP & S2) & FK & SZ & SW) PR HW.
  close_ctxSA F K SPE SP.
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  pose proof fk_fsize_trSA as EFS.
  pose proof (sa_tr_slot_cells_size (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X sh sn st pad) as E1.
  pose proof (sa_saves_cells_size (sv27 sv) (sv26 sv) (sv25 sv) (sv24 sv) (sv23 sv) (sv22 sv) (sv21 sv) (sv20 sv)
                (sv19 sv) (sv18 sv) (sv9 sv) (sv8 sv) (sv1 sv)) as E2.
  assert (P0 : 0 <= Z.of_nat (cells_size padc)) by lia.
  pose proof (div8_bounds (ac_fr F)) as DF. pose proof (div8_bounds (ac_sp F)) as DS8.
  unfold SA_TR_FRAME, SA_TR_SAVES in *.
   
  assert (KR : forall a, ac_sp F <= a < SPE -> eqon m m' a).
  { intros a Ha. unfold eqon. apply PR; [lia|]. left. split; [lia|]. intros Wa. destruct (HW a Wa) as [L _]. lia. }
  assert (KF : forall a, ac_fr F <= a < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC -> ~ winVA F a -> eqon m m' a).
  { intros a Ha NV. unfold eqon. apply PR; [lia|]. right. right. left.
    eexists. split; [exact FK5|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]. split; [exact Ha|].
    intros Wa. destruct (HW a Wa) as [_ [L|[L|L]]]; [lia| lia| exact (NV L)]. }
  assert (KS : forall a, SHB <= a ->
                 (ac_sp F <= 8 * (a - SHB) < 2^47
                  \/ (ac_fr F <= 8 * (a - SHB) < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC /\ ~ winVA F (8 * (a - SHB))))
                 -> eqon m m' a).
  { intros a HS Ha. unfold eqon. rewrite <- (shadow_of_granule a HS). apply PR.
    { rewrite shadow_of_granule by exact HS. unfold SHB in *. lia. }
    right. right. right. right. exists (8 * (a - SHB)). split; [| split; [| reflexivity]].
    - destruct Ha as [H|[H NV]]; [left; lia| right].
      eexists. split; [exact FK5|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]. exact H.
    - intros Wa. destruct (HW _ Wa) as [L1 L2]. destruct Ha as [H|[H NV]]; [lia|].
      destruct L2 as [L|[L|L]]; [lia| lia| exact (NV L)]. }
  unfold sprivSA. split; [| split; [| split; [| split]]].
  - exists X, sh, sn, st, pad. eapply rw_cells_eqon; [exact S1|]. intros a Ha. apply KR. lia.
  - exists padc. split; [exact EP|]. eapply rw_cells_eqon; [exact S2|]. intros a Ha.
    rewrite cells_size_app, Nat2Z.inj_add in Ha. unfold sv_cellsSA, SA_TR_FRAME, SA_TR_SAVES in Ha. apply KR. lia.
  - destruct FK as (K1 & (j1 & K2) & (j2 & K3) & (ln & K4) & (j3 & K5) & K6 & K7 & K8).
    unfold fkprivSA.
    split; [eapply rw_cells_eqon; [exact K1|]; intros a Ha; cszSA_in Ha; apply KF;
            [lia| unfold winVA, V_A, SA_V_OFF, SA_V_SIZE; lia]|].
    split; [exists j1; eapply rw_cells_eqon; [exact K2|]; intros a Ha; cszSA_in Ha; apply KF;
            [lia| unfold winVA, V_A, SA_V_OFF, SA_V_SIZE; lia]|].
    split; [exists j2; eapply rw_cells_eqon; [exact K3|]; intros a Ha; cszSA_in Ha; unfold SA_V_OFF, SA_V_SIZE in Ha; apply KF;
            [lia| unfold winVA, V_A, SA_V_OFF, SA_V_SIZE; lia]|].
    split; [exists ln; eapply rw_cells_eqon; [exact K4|]; intros a Ha; cszSA_in Ha; unfold SA_TR_LINE in Ha; apply KF;
            [lia| unfold winVA, V_A, SA_V_OFF, SA_V_SIZE; lia]|].
    split; [exists j3; eapply rw_cells_eqon; [exact K5|]; intros a Ha; cszSA_in Ha; unfold SA_TR_LINE, SA_TR_LINE_SZ in Ha; apply KF;
            [lia| unfold winVA, V_A, SA_V_OFF, SA_V_SIZE; lia]|].
    split; [eapply rw_cells_eqon; [exact K6|]; intros a Ha; cszSA_in Ha; apply KF;
            [lia| unfold winVA, V_A, SA_V_OFF, SA_V_SIZE; lia]|].
    split.
    + eapply rw_cells_eqon; [exact K7|]. intros a Ha. cszSA_in Ha. rewrite shadow_of_div in Ha.
      apply KS; [unfold SHB in *; lia|]. right.
      unfold winVA, V_A, SA_V_OFF, SA_V_SIZE, SHB in *. split; [Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia].
    + eapply rw_cells_eqon; [exact K8|]. intros a Ha. cszSA_in Ha. rewrite shadow_of_div in Ha. unfold SA_TR_SH_TL in Ha.
      apply KS; [unfold SHB in *; lia|]. right.
      unfold winVA, V_A, SA_V_OFF, SA_V_SIZE, SHB in *. split; [Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia].
  - eapply shz0_eqon; [exact SZ|]. intros a Ha. rewrite nshz_val in Ha by lia. rewrite shadow_of_div in Ha.
    pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
    apply KS; [unfold SHB in *; lia|]. left. unfold SHB in *. Z.div_mod_to_equations. lia.
  - eapply shw_eqon; [exact SW|]. intros a Ha. rewrite nshz_val in Ha by lia. rewrite shadow_of_div in Ha.
    pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
    apply KS; [unfold SHB in *; lia|]. left. unfold SHB in *. Z.div_mod_to_equations. lia.
Qed.
End KitSSA.
