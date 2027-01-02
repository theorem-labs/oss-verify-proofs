(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzReadM GzWriteRun LibBlkMap.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma nd_app_l : forall {A : Type} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l1.
Proof.
  intros A l1 l2. induction l1 as [|a l1 IH]; intros H; [constructor|].
  cbn [app] in H. apply NoDup_cons_iff in H as [Ha H]. constructor; [| exact (IH H)].
  intros Hin. apply Ha. apply in_or_app. left. exact Hin.
Qed.

Lemma nd_app_r : forall {A : Type} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof.
  intros A l1 l2. induction l1 as [|a l1 IH]; intros H; [exact H|].
  cbn [app] in H. apply NoDup_cons_iff in H as [_ H]. exact (IH H).
Qed.

Lemma nd_flat_map_in : forall {A B : Type} (f : A -> list B) (l : list A) (x : A),
  List.NoDup (flat_map f l) -> In x l -> List.NoDup (f x).
Proof.
  intros A B f l x. induction l as [|y l IH]; intros ND Hin; [destruct Hin|].
  cbn [flat_map] in ND. destruct Hin as [<-|Hin]; [exact (nd_app_l _ _ ND)| exact (IH (nd_app_r _ _ ND) Hin)].
Qed.

 
Lemma nthN_in : forall {A : Type} (l : list A) (n : N) (dflt : A), nthN n l dflt <> dflt -> In (nthN n l dflt) l.
Proof.
  intros A l. induction l as [|y l IH]; intros n dflt H; cbn [nthN] in *; [contradiction|].
  destruct (n =? 0)%N; [left; reflexivity| right; apply IH; exact H].
Qed.

Section GzOIBridgeSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_KINDS : LR_KINDS_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.

   
  Lemma OI_GZ_of_laws : forall F (d : DS) st (m : mem) c (i : N) g, MemInvSUc librep hp F d st m c -> dinv d ->
    (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> OIdef.OI_D (ZO_gz g).
  Proof using LR_KINDS LR_BLKS.
    intros F d st m c i g MI DI Hi Hg.
    destruct MI as (LA & LBL & _ & _ & _ & _ & _ & _ & _ & LR & _).
    destruct (LR_KINDS _ _ _ _ _ LR) as (_ & GZH & _).
    destruct (GZH i g Hi Hg) as (GR & RD & WR).
    destruct (LR_BLKS _ _ _ _ _ LR) as [PM _].
    destruct (di_ids d DI) as [_ ND].
    assert (NDs : List.NoDup (LibInvD.slots_blks (d_h d))) by (eapply Permutation_NoDup; [exact PM | exact ND]).
    assert (IN : In (nthN i (d_h d) h_empty) (d_h d)).
    { apply nthN_in. intros E. rewrite E in Hg. discriminate Hg. }
    assert (NDg : List.NoDup (GzStateS.gz_blks g)).
    { pose proof (nd_flat_map_in (fun e => LibInvD.obj_blks (h_p e)) (d_h d) _ NDs IN) as H.
      cbv beta in H. rewrite Hg in H. exact H. }
    destruct GR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    _ & _ & _ & _ & _ & _ & _ & (_ & _ & HMSG & _ & _) & _ & HM & _).
    apply (proj2 (OIdef.OI_D_gz g)). split; [exact NDg|]. split.
    - destruct HM as [MR|MW].
      + left. destruct (RD MR) as (R1 & R2 & R3 & R4 & R5 & R6 & _).
        exact (conj MR (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 R6)))))).
      + right. destruct (WR MW) as (H0 & W1 & _). exact (conj MW (conj W1 H0)).
    - intros E. unfold GzStateP.msg_ok in HMSG.
      destruct (GzStateS.gz_msg g) as [|b s]; [reflexivity|].
      exfalso. destruct HMSG as (HE & _). apply HE. exact E.
  Qed.
End GzOIBridgeSU.
