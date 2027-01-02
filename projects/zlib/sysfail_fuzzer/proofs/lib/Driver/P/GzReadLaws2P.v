(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMalloc_ifaceP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzReadLaws2.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  

  Definition GZ_FRESH_DROP : Prop :=
    forall (st : PState) (LB LBL LBL1 : list block) (m : mem) (SP : Z) (X : Z -> Prop) (k : block) (a : Z),
      RHEAP st (LB ++ LBL1) m -> In k LBL1 ->
      (forall k', In k' LBL -> In k' LBL1 -> blk_id k <> blk_id k') ->
      (forall k', In k' LBL -> In k' LBL1 \/ (forall x, blk_addr k' <= x < blk_addr k' + blk_size k' -> X x)) ->
      ATOP <= SP -> blk_addr k <= a < blk_addr k + blk_size k ->
      X a \/ (~ rclientS (LB ++ LBL) SP a /\ ~ GzCallP.gz_in_blks LBL a).
End GzReadLaws2.

 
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

 
Lemma nodup_app_apart : forall {A : Type} (l1 l2 : list A) (x : A), List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros A l1. induction l1 as [|y l1 IH]; intros l2 x ND I1 I2; [destruct I1|].
  inversion ND as [|y' l' NI ND' Ey]; subst.
  destruct I1 as [Ex|I1].
  - subst y. apply NI. apply in_or_app. right. exact I2.
  - exact (IH l2 x ND' I1 I2).
Qed.

Section GzReadLaws2P.
  Context {rc : runConstT}.

   
  Lemma gz_fresh_drop_P :
    GZ_FRESH_DROP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr.
  Proof.
    intros st LB LBL LBL1 m SP X k a HR Hk HID HL HSP Ha.
    assert (Ik : In k (LB ++ LBL1)) by (apply in_or_app; right; exact Hk).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL1) m k HR Ik)
      as (A0 & _ & N0 & AT & IM).
    destruct (in_blocks_dec LBL a) as [(k' & I' & R')|NIN].
    - destruct (HL k' I') as [I1|WX]; [| left; exact (WX a R')].
      exfalso.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st (LB ++ LBL1) m k k'
                  HR Ik ltac:(apply in_or_app; right; exact I1) (HID k' I' I1)); lia.
    - right. split.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr.
        intros [RC|[((RC1 & RC2) & _)|(b & Ib & Rb)]].
        * lia.
        * destruct IM as [IM|IM]; lia.
        * apply in_app_or in Ib. destruct Ib as [Ib|Ib]; [| exact (NIN b Ib Rb)].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof st (LB ++ LBL1) m HR)
            as ND.
          rewrite map_app in ND.
          assert (Eid : blk_id b <> blk_id k).
          { intros E. apply (nodup_app_apart (map blk_id LB) (map blk_id LBL1) (blk_id b) ND); [apply in_map; exact Ib|].
            rewrite E. apply in_map. exact Hk. }
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st (LB ++ LBL1) m b k
                      HR ltac:(apply in_or_app; left; exact Ib) Ik Eid); lia.
      + intros (b & Ib & Rb). exact (NIN b Ib Rb).
  Qed.
End GzReadLaws2P.
