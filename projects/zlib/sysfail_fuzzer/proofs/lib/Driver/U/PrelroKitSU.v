(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge MState RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg RDriver_iface ArmStmtSU RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.    
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

 
Definition prelro_avoid (W : Z -> Prop) : Prop :=
  forall a, RDriver_iface.PRELRO_LO <= a < RDriver_iface.PRELRO_HI -> ~ W a.

 
Lemma prelro_layout :
  0 <= RDriver_iface.PRELRO_LO /\ RDriver_iface.PRELRO_HI <= 2 ^ 64
  /\ AddrUS.img_lo <= RDriver_iface.PRELRO_LO /\ RDriver_iface.PRELRO_HI <= AddrUS.img_hi
  /\ RDriver_iface.PRELRO_HI <= AddrUS.d_sc_io /\ RDriver_iface.PRELRO_HI <= ATOP_MIN.
Proof.
  repeat split; apply Z.leb_le; vm_compute; reflexivity.
Qed.

 
Lemma prelro_frame : forall (W : Z -> Prop), prelro_avoid W ->
  forall m m1 : mem, ArmStmtSU.prelro_cells0 m -> (forall x : word, ~ W (bv_unsigned x) -> m1 x = m x) ->
  ArmStmtSU.prelro_cells0 m1.
Proof.
  intros W HW m m1 H0 Hm a Ha. pose proof prelro_layout as (L0 & L1 & _).
  rewrite Hm; [exact (H0 a Ha)|].
  unfold MallocRep.wz. rewrite unsigned_lit by lia. exact (HW a Ha).
Qed.
Lemma prelro_premise : forall (W : Z -> Prop), prelro_avoid W ->
  forall m1 m2 : mem, ArmStmtSU.prelro_cells0 m1 -> (forall x : word, ~ W (bv_unsigned x) -> m2 x = m1 x) ->
  ArmStmtSU.prelro_cells0 m2.
Proof. intros W HW m1 m2. exact (prelro_frame W HW m1 m2). Qed.
 
Lemma prelro_premise_w : forall (W : Z -> Prop), prelro_avoid W ->
  forall m m1 : mem, ArmStmtSU.prelro_cells0 m -> (forall x : word, ~ W (bv_unsigned x) -> m1 x = m x) ->
  Frame.wmono DUSImg.psegsUS m m1 -> ArmStmtSU.prelro_cells0 m1.
Proof. intros W HW m m1 H0 Hm _. exact (prelro_frame W HW m m1 H0 Hm). Qed.

 
Lemma prelro_avoid_above : forall (lo : Z) (W : Z -> Prop), RDriver_iface.PRELRO_HI <= lo ->
  (forall a, W a -> lo <= a) -> prelro_avoid W.
Proof. intros lo W Hlo HW a Ha Wa. specialize (HW a Wa). lia. Qed.
Lemma prelro_avoid_sc_io : forall n, prelro_avoid (GzReadP.in_buf AddrUS.d_sc_io n).
Proof.
  intros n. pose proof prelro_layout as (_ & _ & _ & _ & LS & _).
  apply (prelro_avoid_above AddrUS.d_sc_io); [exact LS|]. intros a (H1 & _). exact H1.
Qed.

 
Section PrelroKitRc.
  Context {rc : runConstT}.
  Lemma prelro_avoid_stack : forall (W : Z -> Prop), (forall a, W a -> ATOP <= a) -> prelro_avoid W.
  Proof.
    intros W HW a Ha Wa. pose proof prelro_layout as (_ & _ & _ & _ & _ & LT). pose proof (@ATOP_range rc) as (AL & _).
    specialize (HW a Wa). lia.
  Qed.
   
  Lemma gzc_prelro_above : forall m1 m2 : mem, ArmStmtSU.prelro_cells0 m1 ->
    (forall x : word, bv_unsigned x < ATOP -> m2 x = m1 x) -> ArmStmtSU.prelro_cells0 m2.
  Proof.
    intros m1 m2 H0 Hm. refine (prelro_frame (fun a => ATOP <= a) _ m1 m2 H0 _).
    - apply prelro_avoid_stack; tauto.
    - intros x Hx. apply Hm. lia.
  Qed.
  Lemma prelro_avoid_heap : forall (st : PState) (LB : list block) (m : mem) (k : block) (W : Z -> Prop),
    RMalloc_iface.RHEAP st LB m -> In k LB -> (forall a, W a -> blk_addr k <= a < blk_addr k + blk_size k) ->
    prelro_avoid W.
  Proof.
    intros st LB m k W H Hin HW a Ha Wa.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ H Hin) as (_ & _ & _ & _ & IMG).
    pose proof prelro_layout as (_ & _ & LI & HI & _). unfold RDriver_iface.PRELRO_LO in *.
    specialize (HW a Wa). lia.
  Qed.
End PrelroKitRc.
