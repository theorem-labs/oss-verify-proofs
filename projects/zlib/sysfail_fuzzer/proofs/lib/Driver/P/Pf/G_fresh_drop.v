(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzBmapLawsP GzRpresFreshP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma in_blocks_dec : forall (L : list block) (a : Z),
  (exists k, In k L /\ blk_addr k <= a < blk_addr k + blk_size k)
  \/ (forall k, In k L -> ~ (blk_addr k <= a < blk_addr k + blk_size k)).
Proof.
  intros L a. induction L as [|k0 l IH]; [right; intros k [] |].
  destruct IH as [(k & I & R)|NI]; [left; exists k; split; [right; exact I| exact R]|].
  destruct (Z.le_gt_cases (blk_addr k0) a) as [L1|G1].
  - destruct (Z.lt_ge_cases a (blk_addr k0 + blk_size k0)) as [L2|G2].
    + left. exists k0. split; [left; reflexivity| lia].
    + right. intros k [Ek|I]; [subst k; lia| exact (NI k I)].
  - right. intros k [Ek|I]; [subst k; lia| exact (NI k I)].
Qed.

 
Lemma nodup_map_eq : forall (l : list block) (b k : block),
  List.NoDup (map blk_id l) -> In b l -> In k l -> blk_id b = blk_id k -> b = k.
Proof.
  induction l as [|x l IH]; intros b k ND Ib Ik E; [destruct Ib|].
  cbn [map] in ND. inversion ND as [|y l' NI ND' Ey]; subst.
  destruct Ib as [<-|Ib]; destruct Ik as [<-|Ik].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Ik.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Ib.
  - exact (IH b k ND' Ib Ik E).
Qed.

Section FreshDrop.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Hypothesis RLS : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCF : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Hypothesis RHB : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  Lemma rpres_drop_fresh : forall (st : PState) (LBo LBn : list block) (sp : Z) (X Y : Z -> Prop) (m m' mh : mem),
    ATOP <= sp -> RHEAP st LBn mh ->
    (forall k, In k LBo -> In k LBn \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    (forall a, Y a -> X a \/ exists k, In k LBn /\ ~ In k LBo /\ blk_addr k <= a < blk_addr k + blk_size k) ->
    rpresS LBn sp (fun a => X a \/ Y a) m m' -> rpresS LBo sp X m m'.
  Proof using RLS RRS RCF RHB DISJ NODUP.
    intros st LBo LBn sp X Y m m' mh HSP HR HL HY HP.
    apply (RRS LBo sp (fun a => X a \/ Y a) X m m').
    - apply (RLS LBn LBo sp _ m m' HP). intros b Hb.
      destruct (HL b Hb) as [I|W]; [left; exact I | right; intros a Ha; left; exact (W a Ha)].
    - intros a [Xa|Ya] CL; [exact Xa |].
      destruct (HY a Ya) as [Xa|(k & Ik & NIk & Rk)]; [exact Xa |].
      destruct (in_blocks_dec LBo a) as [(b & Ib & Rb)|NIN].
      + destruct (HL b Ib) as [IbN|W]; [| exact (W a Rb)].
        exfalso.
        assert (Eid : blk_id b <> blk_id k).
        { intros E. apply NIk. rewrite <- (nodup_map_eq LBn b k (NODUP st LBn mh HR) IbN Ik E). exact Ib. }
        destruct (DISJ st LBn mh b k HR IbN Ik Eid); lia.
      + exfalso.
        pose proof (RHB st LBn mh k HR Ik) as (_ & _ & BK).
        apply (RCF st LBo LBn mh sp a HR); [exists k; split; [exact Ik | exact Rk] | | lia | exact CL].
        intros (b & Ib & Rb). exact (NIN b Ib Rb).
  Qed.
End FreshDrop.
