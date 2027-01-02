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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ArmKit25SA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).

Tactic Notation "dbgR" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

 
Lemma rd_model50 : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (n : N) (d : DS) c,
  (n <> 0)%N -> vm_rel hp PAY CFG d c -> vm_wf d ->
  0 <= U_u8.u8_val c (to_bytes (d_prog d)) < 256
  /\ fst (choiceDA n d) = (Z.to_N (U_u8.u8_val c (to_bytes (d_prog d))) mod n)%N
  /\ vm_rel hp PAY CFG (snd (choiceDA n d)) (set_pc c (U_u8.u8_pc c))
  /\ vm_wf (snd (choiceDA n d)) /\ dkeepA d (snd (choiceDA n d)) /\ prstep d (snd (choiceDA n d)).
Proof.
  intros hp PAY CFG n d c NZ R WF.
  pose proof (u8_simA hp PAY CFG d c R WF) as (U1 & R1 & W1 & K1).
  pose proof (u8D_prstep d) as S1.
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.choiceDA_u8 n d NZ). cbn [fst snd].
  split; [apply U_u8.u8_val_range|].
  first [ split; [rewrite U1; reflexivity|]; split; [exact R1|]; split; [exact W1|]; split; [exact K1| exact S1]
        | dbgR "RDMODEL50"; fail 1 ].
Qed.

 
Lemma rd_h50 : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (n : N) (d : DS) c,
  (n <> 0)%N -> vm_rel hp PAY CFG d c -> vm_wf d -> d_h (snd (choiceDA n d)) = d_h d.
Proof.
  intros hp PAY CFG n d c NZ R WF.
  pose proof (rd_model50 hp PAY CFG n d c NZ R WF) as (_ & _ & _ & _ & K & _).
  first [ exact (proj1 (proj2 (proj2 (proj2 K)))) | dbgR "RDH50"; fail 1 ].
Qed.

 
Lemma rd_fe50 : forall (c : vmc) (p : Z), mv_frame_end (set_pc c p) = mv_frame_end c.
Proof. intros [] p; reflexivity. Qed.
Lemma rd_mvh50 : forall (c : vmc) (p : Z), mv_h (set_pc c p) = mv_h c.
Proof. intros [] p; reflexivity. Qed.

 
Lemma rd_mf50 : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (n : N) (k : Z) (d0 d : DS) c,
  (n <> 0)%N -> vm_rel hp PAY CFG d c -> vm_wf d ->
  ArmKitPA.mfSA k d0 d -> 0 <= k -> ArmKitPA.mfSA k d0 (snd (choiceDA n d)).
Proof.
  intros hp PAY CFG n k d0 d c NZ R WF M K0.
  pose proof (rd_model50 hp PAY CFG n d c NZ R WF) as (_ & _ & _ & _ & _ & PR).
  assert (LE : d_pc d <= d_fe d) by (first [ destruct M; lia | dbgR "RDMF50_LE"; fail 1 ]).
  first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.mf_plus0A k d0 d _ M
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_lib.prstep_mfA d _ PR LE) K0)
        | dbgR "RDMF50"; fail 1 ].
Qed.
