(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Gap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA ASpKitSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section KitF.
Context {rc : runConstT}.

 
Lemma spctx_speSA : forall F K SPE, spctx_okSA F K SPE -> SA_TR_FRAME <= SPE /\ SPE mod 16 = 0 /\ SPE <= 2^47.
Proof.
  intros F K SPE SP.
  pose proof (spctx_tr_stackSA F K SPE SP) as TS.
  destruct SP as (AO & _ & _ & ES & S16 & SAB & _).
  destruct AO as (_ & A2 & A3 & A4 & A5 & _).
  pose proof ATOP_range as [TP _]. unfold ATOP_MIN in TP.
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  unfold TR_STACK_SA in TS. split; [lia|]. split; [exact S16| lia].
Qed.

 
Lemma spctx_s1SA : forall F K SPE, spctx_okSA F K SPE ->
  (ac_sp F = SPE - 512 \/ ac_sp F = SPE - 528) /\ ac_sp F mod 32 = 0.
Proof.
  intros F K SPE SP.
  destruct (spctx_speSA F K SPE SP) as (H512 & S16 & _).
  destruct SP as (_ & _ & _ & ES & _).
  rewrite ES. unfold SA_TR_FRAME in H512. exact (sa_tr_s1_cases SPE H512 S16).
Qed.

 
Lemma spctx_s0_topSA : forall F K SPE, spctx_okSA F K SPE -> ac_sp F <= bv_unsigned (Z_to_bv 64 SPE).
Proof.
  intros F K SPE SP.
  destruct (spctx_speSA F K SPE SP) as (H512 & _ & S47).
  destruct (spctx_s1SA F K SPE SP) as (C & _).
  unfold SA_TR_FRAME in H512. rewrite unsigned_lit by lia. lia.
Qed.

 
Lemma fk_fsize_trSA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC = 2048.
Proof. vm_compute. reflexivity. Qed.

 
Lemma winVA_winFSA : forall F SPE a, winVA F a -> winFSA F SPE a.
Proof.
  intros F SPE a H. right. unfold winVA, V_A, SA_V_OFF, SA_V_SIZE in H. rewrite fk_fsize_trSA. lia.
Qed.



Lemma sprivSA_frame : forall F SPE k s sv m m' W,
  sprivSA F SPE k s sv m -> munch W m m' -> wmono psegsAS m m' ->
  disjoint_from W (ac_sp F) (SPE - ac_sp F) ->
  disjoint_from W (ac_fr F) SA_V_OFF ->
  disjoint_from W (ac_fr F + SA_V_OFF + SA_V_SIZE)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC - SA_V_OFF - SA_V_SIZE) ->
  disjoint_from W (shadow_of (ac_sp F)) (Z.of_nat (nshz (ac_sp F) (SPE - ac_sp F))) ->
  disjoint_from W (shadow_of (ac_fr F)) SA_TR_SH_V ->
  disjoint_from W (shadow_of (ac_fr F) + SA_TR_SH_TL) (Z.of_nat (cells_size sa_tr_sh_tl_cells)) ->
  sprivSA F SPE k s sv m'.
Proof.
  intros F SPE k s sv m m' W ((X & sh & sn & st & pad & S1) & (padc & EP & S2) & FK & SZ & SW) MU WM D1 D2 D3 D4 D5 D6.
  rewrite fk_fsize_trSA in D3.
  assert (T : forall A cs a n, rw_cells psegsAS m A cs -> disjoint_from W a n -> a <= A ->
              A + Z.of_nat (cells_size cs) <= a + n -> rw_cells psegsAS m' A cs).
  { intros A cs a n R D LE HI. eapply rw_cells_transport; [exact R| exact MU| exact WM|].
    eapply disjoint_from_sub; [exact D| exact LE| exact HI]. }
  pose proof (sa_tr_slot_cells_size (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X sh sn st pad) as E1.
  pose proof (sa_saves_cells_size (sv27 sv) (sv26 sv) (sv25 sv) (sv24 sv) (sv23 sv) (sv22 sv) (sv21 sv) (sv20 sv)
                (sv19 sv) (sv18 sv) (sv9 sv) (sv8 sv) (sv1 sv)) as E2.
  assert (P0 : 0 <= Z.of_nat (cells_size padc)) by lia.
  unfold SA_TR_FRAME, SA_TR_SAVES in *.
  unfold sprivSA. split; [| split; [| split; [| split]]].
  - exists X, sh, sn, st, pad. eapply T; [exact S1| exact D1| lia| lia].
  - exists padc. split; [exact EP|]. unfold SA_TR_FRAME, SA_TR_SAVES.
    eapply T; [exact S2| exact D1| lia|]. rewrite cells_size_app, Nat2Z.inj_add. unfold sv_cellsSA. lia.
  - destruct FK as (K1 & (j1 & K2) & (j2 & K3) & (ln & K4) & (j3 & K5) & K6 & K7 & K8).
    unfold fkprivSA. rewrite fk_fsize_trSA in *.
    unfold SA_V_OFF, SA_V_SIZE, SA_TR_LINE, SA_TR_LINE_SZ, SA_TR_SH_TL, SA_TR_SH_V in *.
    split; [eapply T; [exact K1| exact D2| lia| vm_compute (cells_size _); lia]|].
    split; [exists j1; eapply T; [exact K2| exact D2| lia| vm_compute (cells_size _); lia]|].
    split; [exists j2; eapply T; [exact K3| exact D3| lia| vm_compute (cells_size _); lia]|].
    split; [exists ln; eapply T; [exact K4| exact D3| lia| vm_compute (cells_size _); lia]|].
    split; [exists j3; eapply T; [exact K5| exact D3| lia| vm_compute (cells_size _); lia]|].
    split; [eapply T; [exact K6| exact D3| lia| vm_compute (cells_size _); lia]|].
    split; [eapply T; [exact K7| exact D5| lia| vm_compute (cells_size _); lia]|].
    eapply T; [exact K8| exact D6| lia| lia].
  - eapply shz0_munchA; [exact SZ| exact MU| exact D4].
  - unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
Qed.

Section KitFP.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma presFA_winVA_winFSA : forall F SPE m m', presFA AI F (winVA F) m m' -> presFA AI F (winSpSA F SPE) m m'.
  Proof.
    intros F SPE m m' H. eapply presFA_weaken; [exact H|]. intros a Ha. unfold winSpSA. apply winVA_winFSA. exact Ha.
  Qed.

   
  Lemma presFA_none_winFSA : forall F SPE m m', presFA AI F (fun _ => False) m m' -> presFA AI F (winSpSA F SPE) m m'.
  Proof. intros F SPE m m' H. eapply presFA_weaken; [exact H|]. intros a []. Qed.
End KitFP.



Lemma al_top_speSA : forall F K SPE, spctx_okSA F K SPE ->
  SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F).
Proof.
  intros F K SPE SP.
  destruct SP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E0 & _).
  unfold SA_START_OFF in E0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
  match goal with |- _ <= ?f ?x => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Gap.page_round_up_Z_bounds x) as B end.
  lia.
Qed.



Lemma frame_ctxSA : forall F K SPE RNG, spctx_okSA F K SPE -> fpA F RNG ->
  ac_lo F + TR_STACK_SA <= SPE /\ SPE <= 2^47
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_sp F) (SPE - 32 - ac_sp F).
Proof.
  intros F K SPE RNG SP FP.
  pose proof (spctx_tr_stackSA F K SPE SP) as TS.
  destruct (spctx_speSA F K SPE SP) as (_ & _ & S47).
  pose proof (al_top_speSA F K SPE SP) as AT.
  destruct FP as (R1 & _).
  destruct SP as (AO & _).
  destruct AO as (_ & _ & A3 & _).
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  split; [exact TS|]. split; [exact S47|].
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact R1| lia| lia].
Qed.
End KitF.
