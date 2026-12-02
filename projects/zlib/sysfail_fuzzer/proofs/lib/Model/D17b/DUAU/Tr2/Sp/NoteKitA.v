(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ArmStmtA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
 
 

 
Lemma outside_decA : forall W x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|(l & h & IN & R)].
  - destruct (Z.lt_ge_cases x lo); [left; split; [lia| exact O]|].
    destruct (Z.lt_ge_cases x hi); [right; exists lo, hi; split; [left; reflexivity| lia]| left; split; [lia| exact O]].
  - right. exists l, h. split; [right; exact IN| exact R].
Qed.

 
Lemma rw_cells_agreeA : forall (m m' : word -> option byte) A cs, rw_cells psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    assert (E : m' (Mem.wa (A + i)) = m (Mem.wa (A + i))) by (apply EQ; lia).
    specialize (WW i Hi). unfold wview in *. rewrite E. exact WW.
Qed.

 
Lemma cells_someA : forall (m : word -> option byte) A cs, rw_cells psegs m A cs -> AddrAU.img_hi <= A ->
  forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m x <> None.
Proof.
  intros m A cs [[Hwf (H0 & H1 & HB)] _] HA x Hx. pose proof (cells_bytes_length cs Hwf) as CL.
  pose proof (bv_unsigned_in_range 64 x) as XR.
  set (i := Z.to_nat (bv_unsigned x - A)).
  assert (Hi : (i < length (cells_bytes cs))%nat) by (subst i; rewrite CL; lia).
  pose proof (HB i Hi) as E.
  assert (Ex : Mem.wa (A + Z.of_nat i) = x).
  { apply bv_eq. rewrite Mem.wa_unsigned by (subst i; lia). subst i. rewrite Z2Nat.id by lia. lia. }
  rewrite Ex in E. rewrite ref_mrd_overlay in E by lia.
  destruct (nth_error (cells_bytes cs) i) eqn:EN; [| apply nth_error_None in EN; lia].
  rewrite E. discriminate.
Qed.

 
 
 
Section EntryKit.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Definition lb_ablk (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock) : Prop :=
  forall b, In b LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                          + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_size b).

Section WithSegs.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.
Local Open Scope Z_scope.    
Variable segs : list Segment.



Lemma rw_cells_app : forall m A cs1 cs2,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m A (cs1 ++ cs2) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m A cs1
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells segs m (A + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 ((WF & B0 & B1 & BA) & (W0 & W1 & WR)).
  apply cells_wf_app in WF. destruct WF as (WF1 & WF2).
  rewrite cells_bytes_app in B1, BA. rewrite cells_size_app in W1, WR. rewrite length_app in B1.
  pose proof (cells_bytes_length cs1 WF1) as L1. pose proof (cells_bytes_length cs2 WF2) as L2.
  split.
  - split; [split; [exact WF1|]|].
    + split; [exact B0|]. split; [lia|]. intros i Hi.
      rewrite (BA i ltac:(rewrite length_app; lia)). apply nth_error_app1. exact Hi.
    + split; [exact W0|]. split; [lia|]. intros i Hi. apply WR. lia.
  - split; [split; [exact WF2|]|].
    + split; [lia|]. split; [lia|]. intros i Hi.
      specialize (BA (length (cells_bytes cs1) + i)%nat ltac:(rewrite length_app; lia)).
      rewrite nth_error_app2 in BA by lia. replace (length (cells_bytes cs1) + i - length (cells_bytes cs1))%nat with i in BA by lia.
      rewrite <- BA. f_equal. f_equal. rewrite L1. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply WR. lia.
Qed.
End WithSegs.
End EntryKit.

 
 
 
Section ArmFrameA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

   
  Lemma lb_ablk_LBa : forall L RNG st F LA LBL m,
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m ->
    (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) ->
    lb_ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL).
  Proof.
    intros L RNG st F LA LBL m HP FKA b Hb. pose proof Hb as Hb0. unfold LBa in Hb. apply in_app_or in Hb.
    destruct Hb as [Hb|Hb]; [| exact (FKA b Hb)].
    apply in_map_iff in Hb. destruct Hb as ([[p A] n] & <- & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP Hb0)
      as (_ & (ABK & _) & _). exact ABK.
  Qed.

   
  Lemma sm_free_LBa : forall F LA LBL c,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_fk F) c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.ac_L F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) c.
  Proof.
    intros F LA LBL c (pos & P & NI). exists pos. split; [exact P|]. intros H. unfold LBa in H.
    apply in_app_or in H. destruct H as [H|H]; [| exact (NI H)].
    apply in_map_iff in H. destruct H as ([[p A] n] & E & _). unfold to_ablock in E. discriminate E.
  Qed.
End ArmFrameA.

 
 
 


Lemma sm_free2A_free : forall L LB c,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ArmStmtA.sm_free2A L LB c ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB c.
Proof.
  intros L LB c (p1 & p2 & H1 & H2 & NE & N1 & N2). exists p1. split; [exact H1| exact N1].
Qed.
