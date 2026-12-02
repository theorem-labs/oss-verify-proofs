(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzRheapGapP to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Plain/RMalloc_ifaceP.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl KInv MI_Tree MI_Inv MI_Kit MI_Geom.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocRep MallocTree MallocBlocks MallocFacts_A MallocFacts_inv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Section GapLaw.
  Variable RHEAPv : PState -> list block -> (word -> option byte) -> Prop.
  Definition GZ_RHEAP_GAP : Prop :=
    forall (st : PState) (LB : list block) (m : word -> option byte) (k1 k2 : block),
      RHEAPv st LB m -> In k1 LB -> In k2 LB -> blk_id k1 <> blk_id k2 ->
      blk_addr k1 + blk_size k1 < blk_addr k2 \/ blk_addr k2 + blk_size k2 < blk_addr k1.
End GapLaw.

 
Section GapP. Context {rc : runConstT}.

 
Local Ltac geo INV CR b Hb G :=
  first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocFacts_inv2.LB_geo _ _ _ _ _ INV _ CR b Hb) as G
        | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocFacts_inv2.LB_geo _ _ _ _ _ INV eq_refl _ CR b Hb) as G
        | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocFacts_inv2.LB_geo _ _ _ _ _ INV eq_refl eq_refl _ CR b Hb) as G ].
Local Ltac gir INV bm m Hm G :=
  first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocFacts_inv2.group_in_region _ _ _ _ _ INV bm m Hm) as G
        | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocFacts_inv2.group_in_region _ _ _ _ _ INV eq_refl bm m Hm) as G
        | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocFacts_inv2.group_in_region _ _ _ _ _ INV eq_refl eq_refl bm m Hm) as G ].

 
Lemma areach_blocks_gap : forall resv (st : mstate) (LB : list block), AREACH_from resv st LB ->
  forall b1 b2, In b1 LB -> In b2 LB -> fst (blk_slot b1) = fst (blk_slot b2) -> blk_slot b1 <> blk_slot b2 ->
    blk_addr b1 + blk_size b1 < blk_addr b2 \/ blk_addr b2 + blk_size b2 < blk_addr b1.
Proof.
  intros resv st LB AR b1 b2 H1 H2 Hf NE.
  destruct (areach_inv resv st LB AR) as (L & LS & BL & INV & _ & _ & _ & CR).
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  geo INV CR b1 H1 G1. geo INV CR b2 H2 G2.
  destruct G1 as (c1 & o1 & n1 & m1 & bm1 & i1 & r1 & K1 & C1 & S1 & Hm1 & Hi1 & E1 & N1 & R1 & _ & A1 & O1 & P1 & F1).
  destruct G2 as (c2 & o2 & n2 & m2 & bm2 & i2 & r2 & K2 & C2 & S2 & Hm2 & Hi2 & E2 & N2 & R2 & _ & A2 & O2 & P2 & F2).
  rewrite C1, C2, E1, E2 in Hf. cbn [fst] in Hf. rewrite Hf, R2 in R1. inversion R1; subst r2.
  rewrite A1, A2, S1, S2. pose proof (sstart_succ st m1 i1). pose proof (sstart_succ st m2 i2).
  assert (NE' : m2 <> m1 \/ i2 <> i1).
  { destruct (aptr_eq_dec m2 m1) as [->|]; [right| now left]. intros ->. apply NE. rewrite C1, C2, E1, E2, Hf. reflexivity. }
  rewrite E1 in N1. rewrite E2 in N2.
  destruct (sep_ext _ _ _ _ IM IG IS m1 bm1 i1 Hm1 Hi1 N1 m2 bm2 i2 Hm2 ltac:(symmetry; exact Hf) Hi2 NE' N2) as [A|A];
    unfold UNIT, IB in *; lia.
Qed.

 
Lemma areach_block_below_end : forall resv (st : mstate) (LB : list block), AREACH_from resv st LB ->
  forall b r, In b LB -> (s_regions st) !! (fst (blk_slot b)) = Some r ->
    blk_addr b + blk_size b + IB <= r_base r + round_up_pg (r_len r).
Proof.
  intros resv st LB AR b r Hb Hr.
  destruct (areach_inv resv st LB AR) as (L & LS & BL & INV & _ & _ & _ & CR).
  pose proof INV as (IR & IA & IM & IL & IG & IS & ISH).
  geo INV CR b Hb G.
  destruct G as (c & o & n & m & bm & i & r' & K & C & S & Hm & Hi & E & N & R' & _ & A & O & P & F).
  rewrite C, E in Hr. cbn [fst] in Hr. rewrite Hr in R'. inversion R'; subst r'.
  gir INV bm m Hm GI. destruct GI as (r2 & Hr2 & _ & _ & GE). rewrite Hr in Hr2. inversion Hr2; subst r2.
  pose proof (sstart_mono _ _ _ IG _ _ (i + 1) (m_last_idx (MR st m) + 1) Hm ltac:(lia)) as SM.
  pose proof (sstart_succ st m i). unfold gend, cnt_of in GE.
  rewrite A, S. unfold UNIT, IB in *. lia.
Qed.

Lemma GZ_RHEAP_GAP_P : GZ_RHEAP_GAP RHEAP.
Proof.
  intros s LB m b1 b2 (st & LB0 & HP & _ & RM & [_ AR]) I1 I2 NE.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  assert (IN1 : In b1 LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact I1]).
  assert (IN2 : In b2 LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact I2]).
  destruct (decide (blk_slot b1 = blk_slot b2)) as [ES|NS].
  - exfalso. apply NE. pose proof (mf_nodup _ _ MF) as ND.
    clear -ND IN1 IN2 ES. induction LB0 as [|b LB0 IH]; [destruct IN1|]. cbn in ND. inversion ND; subst.
    destruct IN1 as [->|IN1], IN2 as [->|IN2]; [reflexivity| | | apply IH; assumption].
    + exfalso. apply H1. rewrite ES. apply in_map_iff. exists b2; auto.
    + exfalso. apply H1. rewrite <- ES. apply in_map_iff. exists b1; auto.
  - destruct (N.eq_dec (fst (blk_slot b1)) (fst (blk_slot b2))) as [EF|NF].
    + exact (areach_blocks_gap _ _ _ AR b1 b2 IN1 IN2 EF NS).
    + destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.rblock_inside st LB0 m b1 MF RM IN1) as (r1 & g1 & i1 & Hr1 & Hk1 & _ & LO1 & HI1 & _).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.rblock_inside st LB0 m b2 MF RM IN2) as (r2 & g2 & i2 & Hr2 & Hk2 & _ & LO2 & HI2 & _).
      pose proof (areach_block_below_end _ _ _ AR b1 r1 IN1 Hr1) as T1.
      pose proof (areach_block_below_end _ _ _ AR b2 r2 IN2 Hr2) as T2.
      pose proof RM as (WF & _). pose proof WF as (_ & _ & DJ & _).
      pose proof (lr_lo_group r1 Hk1). pose proof (lr_lo_group r2 Hk2).
      unfold IB in T1, T2.
      destruct (DJ _ _ _ _ Hr1 Hr2 NF); lia.
Qed.
End GapP.
