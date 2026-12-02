(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Gap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ASpKitSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section KitF.
Context {rc : runConstT}.

 
Lemma spctx_speSAU : forall F K SPE, spctx_okSAU F K SPE -> SAU_TR_FRAME <= SPE /\ SPE mod 16 = 0 /\ SPE <= 2^47.
Proof.
  intros F K SPE SP.
  pose proof (spctx_tr_stackSAU F K SPE SP) as TS.
  destruct SP as (AO & _ & _ & ES & S16 & SAB & _).
  destruct AO as (_ & A2 & A3 & A4 & A5 & _).
  pose proof ATOP_range as [TP _]. unfold ATOP_MIN in TP.
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  unfold TR_STACK_SAU in TS. split; [lia|]. split; [exact S16| lia].
Qed.

 
Lemma spctx_s1SAU : forall F K SPE, spctx_okSAU F K SPE ->
  (ac_sp F = SPE - 448 \/ ac_sp F = SPE - 464) /\ ac_sp F mod 32 = 0.
Proof.
  intros F K SPE SP.
  destruct (spctx_speSAU F K SPE SP) as (HFR & S16 & _).
  destruct SP as (_ & _ & _ & ES & _).
  rewrite ES. unfold SAU_TR_FRAME in HFR. exact (sau_tr_s1_cases SPE HFR S16).
Qed.

 
Lemma spctx_s0_topSAU : forall F K SPE, spctx_okSAU F K SPE -> ac_sp F <= bv_unsigned (Z_to_bv 64 SPE).
Proof.
  intros F K SPE SP.
  destruct (spctx_speSAU F K SPE SP) as (HFR & _ & S47).
  destruct (spctx_s1SAU F K SPE SP) as (C & _).
  unfold SAU_TR_FRAME in HFR. rewrite unsigned_lit by lia. lia.
Qed.

 
Lemma fk_fsize_trSAU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC = 2048.
Proof. vm_compute. reflexivity. Qed.

 
Lemma winVA_winFSAU : forall F SPE a, winVA F a -> winFSAU F SPE a.
Proof.
  intros F SPE a H. right. unfold winVA, V_A, SAU_V_OFF, SAU_V_SIZE in H. rewrite fk_fsize_trSAU. lia.
Qed.



Local Ltac zc c := let v := eval vm_compute in c in change c with v in *.
Local Ltac zsz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.
Lemma sprivSAU_frame : forall F K SPE s sv m m' W,
  spctx_okSAU F K SPE ->
  sprivSAU F SPE s sv m -> munch W m m' -> wmono psegsAUS m m' ->
  disjoint_from W (ac_sp F) (SPE - ac_sp F) ->
  disjoint_from W (ac_fr F) SAU_V_OFF ->
  disjoint_from W (ac_fr F + SAU_V_OFF + SAU_V_SIZE)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC - SAU_V_OFF - SAU_V_SIZE) ->
  disjoint_from W (shadow_of (ac_sp F)) (Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F))) ->
  disjoint_from W (shadow_of (ac_fr F)) (Z.of_nat (cells_size (shcellsSAU SAU_TR_SH_LEFT))) ->
  disjoint_from W (shadow_of (ac_fr F) + SAU_TR_SH_TAIL_OFF) (Z.of_nat (cells_size (shcellsSAU SAU_TR_SH_TAIL))) ->
  sprivSAU F SPE s sv m'.
Proof.
  intros F K SPE s sv m m' W SP ((j1 & S1) & S2 & (j3 & S3) & S4 & (j5 & S5) & S6 & FK & SZ & ST & SW)
         MU WM D1 D2 D3 D4 D5 D6.
  destruct (spctx_s1SAU F K SPE SP) as (ES & _).
  rewrite fk_fsize_trSAU in D3.
  assert (T : forall A cs a n, rw_cells psegsAUS m A cs -> disjoint_from W a n -> a <= A ->
              A + Z.of_nat (cells_size cs) <= a + n -> rw_cells psegsAUS m' A cs).
  { intros A cs a n R D LE HI. eapply rw_cells_transport; [exact R| exact MU| exact WM|].
    eapply disjoint_from_sub; [exact D| exact LE| exact HI]. }
  pose proof (sv_cellsSAU_size sv) as E6.
  unfold sprivSAU, fkprivSAU.
  zc SAU_SLOT_OFF. zc SAU_GAP_OFF. zc SAU_SLOT_FR2. zc SAU_S_OFF. zc SAU_TR_SAVES.
  zc SAU_V_OFF. zc SAU_V_SIZE. zc SAU_TR_MID. zc SAU_TR_LINE. zc SAU_TR_RZ. zc SAU_TR_FLAGW.
  split; [exists j1; eapply T; [exact S1| exact D1| lia| zsz; lia]|].
  split; [eapply T; [exact S2| exact D1| lia| zsz; lia]|].
  split; [exists j3; eapply T; [exact S3| exact D1| lia| zsz; lia]|].
  split; [eapply T; [exact S4| exact D1| lia| zsz; lia]|].
  split; [exists j5; eapply T; [exact S5| exact D1| lia| zsz; lia]|].
  split; [eapply T; [exact S6| exact D1| lia| lia]|].
  split.
  { destruct FK as (K1 & (j2 & K2) & (ln & K3) & (j4 & K4) & K5 & K6 & K7).
    split; [eapply T; [exact K1| exact D2| lia| zsz; lia]|].
    split; [exists j2; eapply T; [exact K2| exact D3| lia| zsz; lia]|].
    split; [exists ln; eapply T; [exact K3| exact D3| lia| zsz; lia]|].
    split; [exists j4; eapply T; [exact K4| exact D3| lia| zsz; lia]|].
    split; [eapply T; [exact K5| exact D3| lia| zsz; lia]|].
    split; [eapply T; [exact K6| exact D5| lia| lia]|].
    eapply T; [exact K7| exact D6| lia| lia]. }
  split; [eapply shz0_munchA; [exact SZ| exact MU| exact D4]|].
  split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| exact D1]|].
  unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
Qed.

Section KitFP.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma presFA_winVA_winFSAU : forall F SPE m m', presFA AI F (winVA F) m m' -> presFA AI F (winFSAU F SPE) m m'.
  Proof.
    intros F SPE m m' H. eapply presFA_weaken; [exact H|]. intros a Ha. apply winVA_winFSAU. exact Ha.
  Qed.

   
  Lemma presFA_none_winFSAU : forall F SPE m m', presFA AI F (fun _ => False) m m' -> presFA AI F (winFSAU F SPE) m m'.
  Proof. intros F SPE m m' H. eapply presFA_weaken; [exact H|]. intros a []. Qed.
End KitFP.



Lemma al_top_speSAU : forall F K SPE, spctx_okSAU F K SPE ->
  SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F).
Proof.
  intros F K SPE SP.
  destruct SP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E0).
  unfold SAU_START_OFF in E0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
  match goal with |- _ <= ?f ?x => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Gap.page_round_up_Z_bounds x) as B end.
  lia.
Qed.



Lemma frame_ctxSAU : forall F K SPE RNG, spctx_okSAU F K SPE -> fpA F RNG ->
  ac_lo F + TR_STACK_SAU <= SPE /\ SPE <= 2^47
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_sp F) (SPE - 32 - ac_sp F).
Proof.
  intros F K SPE RNG SP FP.
  pose proof (spctx_tr_stackSAU F K SPE SP) as TS.
  destruct (spctx_speSAU F K SPE SP) as (_ & _ & S47).
  pose proof (al_top_speSAU F K SPE SP) as AT.
  destruct FP as (R1 & _).
  destruct SP as (AO & _).
  destruct AO as (_ & _ & A3 & _).
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  split; [exact TS|]. split; [exact S47|].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact R1| lia| lia].
Qed.
End KitF.
