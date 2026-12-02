(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmReadLemA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitSA A_hclearA.
Import -(notations) DslState DslZlibS.
Import ListNotations. Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation ablk3 := (AsanCtrl.aptr * Z * Z)%type.

Lemma sa34_scan_wf {rc : runConstT}
    (librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) hp AI F RNG d s m c LA LBL errv :
    In (ac_buf F) (ac_lb F) -> MemInvAo librep hp AI F RNG d s m c LA LBL errv -> vmc_wf c.
Proof.
  intros INB (V & REL & WF & CH & _ & HEAP & _ & _ & _ & _ & _ & IB1 & IB2 & IB3 & _).
  pose proof (@ATOP_hi rc) as AH.
  assert (AR : 0 <= mv_arena c < 2^64).
  { clear - CH HEAP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
    destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
    destruct CH as (_ & _ & -> & A0P & _ & _).
    assert (INA : In (ABase.mkABlock (ABase.ABHeap b') A0 sz) (LBa F ((b',A0,sz)::LA') LBL)).
    { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (b',A0,sz). split; [reflexivity|].
      apply in_or_app. right. apply in_or_app. left. now left. }
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HEAP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
  pose proof (proj1 (VAT_lengthsA _ _ _ V)) as SL.
  destruct (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HEAP ltac:(apply in_or_app; left; exact INB)) as (BK & B1 & B2).
  pose proof (ABase.ablk_lin _ _ BK). pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
  eapply (vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR; try exact SL; unfold Prelim.zlength in *; lia.
Qed.

Lemma sa34_scan_shadow P len : 0 <= P -> 0 < len -> P+len <= 2^47 ->
  SHB <= shadow_of P /\ shadow_of P + Z.of_nat (nshz P len) <= HIGHMEM_LO.
Proof.
  intros. pose proof (ASpKitSA.shadow_band P ltac:(lia)).
  pose proof (ASpKitSA.shadow_band (P+len-1) ltac:(lia)).
  rewrite nshz_val by lia. rewrite !shadow_of_div in *. lia.
Qed.

Lemma sa34_scan_static x : A_hclearA.A_rt_pages x -> x < AddrAS.img_hi.
Proof.
  unfold A_hclearA.A_rt_pages; intros [H|[H|[H|[H|[H|H]]]]].
  all: destruct H as [_ H]; eapply Z.lt_le_trans; [exact H|vm_compute; discriminate].
Qed.
