(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzRclientNotLblS to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Spec/LB_Cnt.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl KInv MI_Tree MI_Inv MI_Kit MI_Geom.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocFacts_inv MallocFacts_inv2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Definition GZ_RCLIENT_NOT_LBL {rc : runConstT} (RHEAP : PState -> list block -> mem -> Prop)
    (rclientS : list block -> Z -> Z -> Prop) : Prop :=
  forall (st : PState) (LB LBL : list block) (m : mem) (sp a : Z),
    RHEAP st (LB ++ LBL) m -> ATOP <= sp -> rclientS LB sp a ->
    ~ (GzCallP.gz_in_blks LBL a
       \/ exists k, In k (LB ++ LBL) /\ (a = blk_addr k + blk_size k \/ a = blk_addr k - 1)).

 
Lemma blk_gap_IB {rc : runConstT} : forall (resv : list (Z * Z)) (st : mstate) (LB : list block),
  AREACH_from resv st LB ->
  forall b1 b2, In b1 LB -> In b2 LB -> fst (blk_slot b1) = fst (blk_slot b2) -> blk_slot b1 <> blk_slot b2 ->
    blk_addr b1 + blk_size b1 + IB <= blk_addr b2 \/ blk_addr b2 + blk_size b2 + IB <= blk_addr b1.
Proof.
  intros resv st LB AR. destruct (MallocFacts_inv.areach_inv resv st LB AR) as (L & LS & BL & INV & _ & _ & _ & CR).
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  intros b1 b2 H1 H2 Hf NE.
  destruct (MallocFacts_inv2.LB_geo _ _ _ _ _ INV _ CR _ H1)
    as (c1 & o1 & n1 & m1 & bm1 & i1 & r1 & K1 & C1 & S1 & Hm1 & Hi1 & E1 & N1 & R1 & _ & A1 & O1 & P1 & F1).
  destruct (MallocFacts_inv2.LB_geo _ _ _ _ _ INV _ CR _ H2)
    as (c2 & o2 & n2 & m2 & bm2 & i2 & r2 & K2 & C2 & S2 & Hm2 & Hi2 & E2 & N2 & R2 & _ & A2 & O2 & P2 & F2).
  rewrite C1, C2, E1, E2 in Hf. cbn [fst] in Hf. rewrite Hf, R2 in R1. inversion R1; subst r2.
  rewrite A1, A2, S1, S2. pose proof (sstart_succ st m1 i1). pose proof (sstart_succ st m2 i2).
  assert (NE' : m2 <> m1 \/ i2 <> i1).
  { destruct (aptr_eq_dec m2 m1) as [->|]; [right| now left]. intros ->. apply NE. rewrite C1, C2, E1, E2, Hf. reflexivity. }
  rewrite E1 in N1. rewrite E2 in N2.
  destruct (sep_ext _ _ _ _ IM IG IS m1 bm1 i1 Hm1 Hi1 N1 m2 bm2 i2 Hm2 ltac:(symmetry; exact Hf) Hi2 NE' N2) as [A|A];
    unfold UNIT, IB in *; lia.
Qed.

 
Lemma nl_nodup_app_both {A} (l1 l2 : list A) x : List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; cbn; [tauto|].
  intros ND [<-|H1] H2; inversion ND as [|? ? NI ND']; subst.
  - apply NI. apply in_or_app. right. exact H2.
  - exact (IH ND' H1 H2).
Qed.

Lemma nl_nodup_map_eq {A B} (f : A -> B) (l : list A) x y : List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  induction l as [|z l IH]; cbn; [tauto|].
  intros ND Hx Hy E. inversion ND as [|? ? NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; auto.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
Qed.

 
Lemma nl_id_split : forall (LB LBL : list block) b, List.NoDup (map blk_id (LB ++ LBL)) -> In b LB -> In b LBL -> False.
Proof.
  intros LB LBL b ND H1 H2. rewrite map_app in ND.
  exact (nl_nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ H1) (in_map _ _ _ H2)).
Qed.
