(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ArmKit25SA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).

Tactic Notation "dbgL" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
 
 
 
Definition u16DA (d : DS) : Z * DS := let '(a, d1) := u8DA d in let '(b, d2) := u8DA d1 in (a + 256 * b, d2).

Section RunSA.
  Context {St : Type}.
  #[local] Abbreviation MDS := (MD St aptrA DslZlibS.zt DslZlibS.zobj).

  Local Ltac take_run H := unfold bindD at 1; unfold Monad.mbind at 1;
    rewrite H; cbv beta iota zeta delta [Monad.mret ITree.ebind ITree.bind].

  Lemma dsl_u8_runA : forall (d : DS) (st : St), (DslPrimD.dsl_u8 : MDS Z) d st = mret (u8DA d) st.
  Proof.
    intros d st. unfold DslPrimD.dsl_u8, pureD, u8DA.
    first [ destruct (d_fe d <=? d_pc d); reflexivity | dbgL "U8RUN"; fail 1 ].
  Qed.

  Lemma dsl_choice_runA : forall (n : N) (d : DS) (st : St),
    (DslPrimD.dsl_choice n : MDS N) d st = mret (choiceDA n d) st.
  Proof.
    intros n d st. unfold DslPrimD.dsl_choice. take_run dsl_u8_runA.
    unfold choiceDA.
    first [ destruct (u8DA d) as [b d1]; reflexivity | dbgL "CHOICERUN"; fail 1 ].
  Qed.

  Lemma dsl_u16_runA : forall (d : DS) (st : St), (DslPrimD.dsl_u16 : MDS Z) d st = mret (u16DA d) st.
  Proof.
    intros d st. unfold DslPrimD.dsl_u16. take_run dsl_u8_runA. take_run dsl_u8_runA.
    unfold u16DA.
    first [ destruct (u8DA d) as [a d1]; cbn [fst snd]; destruct (u8DA d1) as [b d2]; reflexivity
          | dbgL "U16RUN"; fail 1 ].
  Qed.
End RunSA.

 
Lemma choiceDA_u8 : forall (n : N) (d : DS), (n <> 0)%N ->
  choiceDA n d = ((Z.to_N (fst (u8DA d)) mod n)%N, snd (u8DA d)).
Proof.
  intros n d NZ. unfold choiceDA. destruct (u8DA d) as [b d1]. cbn [fst snd].
  destruct (N.eqb_spec n 0) as [E|_]; [contradiction| reflexivity].
Qed.

 
Lemma u16DA_snd : forall d : DS, snd (u16DA d) = snd (u8DA (snd (u8DA d))).
Proof. intros d. unfold u16DA. destruct (u8DA d) as [a d1]. cbn [snd]. destruct (u8DA d1) as [b d2]. reflexivity. Qed.

 
 
 
Lemma mf_plus0A : forall k (d d1 d2 : DS),
  ArmKitPA.mfSA k d d1 -> ArmKitPA.mfSA 0 d1 d2 -> 0 <= k -> ArmKitPA.mfSA k d d2.
Proof.
  intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia.
  eapply ArmKitPA.mf_transA; [exact M1| exact M2| exact K0| lia].
Qed.

Lemma prstep_stepsA : forall d1 d2 : DS, prstep d1 d2 -> d_steps d2 = d_steps d1.
Proof. intros d1 d2 (p & r & -> & _ & _). destruct d1; reflexivity. Qed.

Lemma prstep_mfA : forall d d' : DS, prstep d d' -> d_pc d <= d_fe d -> ArmKitPA.mfSA 0 d d'.
Proof.
  intros d d' (p & r & -> & B & R) LE. unfold upd_pr.
  first [ destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity); try apply N.le_refl
        | dbgL "PRSTEPMF"; fail 1 ].
Qed.

Lemma set_pc2A : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

 
Lemma u16_simA : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (u16DA d) = H_u16.u16_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (u16DA d)) (set_pc c (H_u16.u16_pc c (to_bytes (d_prog d))))
  /\ vm_wf (snd (u16DA d)) /\ dkeepA d (snd (u16DA d)) /\ prstep d (snd (u16DA d)).
Proof.
  intros hp PAY CFG d c R WF.
  pose proof (u8_simA hp PAY CFG d c R WF) as (U1 & R1 & W1 & K1).
  pose proof (u8D_prstep d) as S1.
  unfold u16DA. destruct (u8DA d) as [a d1] eqn:E1. cbn [fst snd] in U1, R1, W1, K1, S1.
  pose proof (u8_simA hp PAY CFG d1 _ R1 W1) as (U2 & R2 & W2 & K2).
  pose proof (u8D_prstep d1) as S2.
  destruct (u8DA d1) as [b d2] eqn:E2. cbn [fst snd] in U2, R2, W2, K2, S2 |- *.
  pose proof K1 as (P1 & _). rewrite P1 in U2.
  set (P := to_bytes (d_prog d)) in *.
  assert (OB : forall (c0 : vmc), U_u32.obyte (mv_frame_end c0) P (mv_pc c0) = (U_u8.u8_val c0 P, U_u8.u8_pc c0)).
  { intros c0. rewrite (U_u32.u8_val_obyte c0 P), (U_u32.u8_pc_obyte c0 P).
    destruct (U_u32.obyte _ _ _); reflexivity. }
  assert (FE : forall (c0 : vmc) p, mv_frame_end (set_pc c0 p) = mv_frame_end c0) by (intros [] p; reflexivity).
  assert (PC : forall (c0 : vmc) p, mv_pc (set_pc c0 p) = p) by (intros [] p; reflexivity).
  change (a = U_u8.u8_val c P) in U1. change (b = U_u8.u8_val (set_pc c (U_u8.u8_pc c)) P) in U2.
  pose proof (OB c) as O1. rewrite <- U1 in O1.
  pose proof (OB (set_pc c (U_u8.u8_pc c))) as O2. rewrite <- U2, FE, PC in O2.
  rewrite set_pc2A in R2.
  unfold H_u16.u16_val, H_u16.u16_pc, H_u16.u16_fun.
  rewrite O1. cbn beta iota. rewrite O2. cbn [fst snd].
  first [ split; [reflexivity|]; split; [exact R2|]; split; [exact W2|]; split;
          [ eapply dkeepA_trans; [exact K1| exact K2] | eapply prstep_trans; [exact S1| exact S2] ]
        | dbgL "U16SIM"; fail 1 ].
Qed.
