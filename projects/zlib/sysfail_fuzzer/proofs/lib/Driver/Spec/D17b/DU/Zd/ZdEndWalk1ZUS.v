(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import ZiEndWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require HookUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Sp Require A_closeL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdModelU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdEndWalkZU.
Import ListNotations.
Import ITree.Exc.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdEndWalk1ZU ZdEndWalkZUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require HookUProofS.

#[local] Abbreviation DS := (dstate bptr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

Lemma de_stage : forall (d : DS) LBo L (ob : option N) P (p0 : bptr),
  lbl_rel (d_blocks d) L -> List.NoDup (map fst (d_blocks d)) -> List.NoDup (map blk_id (LBo ++ L)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalk1ZU.dptr (d_blocks d) L ob P ->
  exists p A n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkZUS.de_slot d (LBo ++ L) ob p A n P
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkZU.de_lb (LBo ++ L) ob p = LBo ++ lrems (oblk ob) (d_blocks d) L
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkZUS.de_d d ob = sd_blocks d (brems (oblk ob) (d_blocks d))
    /\ (forall b, ob = Some b -> bmap (d_blocks d) L b = Some (p, A, n)).
Proof.
  intros d LBo L ob P p0 LR NDB NDL DP. destruct ob as [b|]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalk1ZU.dptr oblk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkZUS.de_slot OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkZU.de_lb OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalkZUS.de_d lrems brems] in *.
  - destruct DP as (blk & BM & EP). destruct blk as [[p A] n].
    destruct (HookUProof.bmap_facts _ _ _ _ LR BM) as [LKb INb]. cbn [blk_id blk_size] in LKb.
    exists p, A, n. split; [split; [exact LKb|]; split; [apply in_or_app; right; exact INb| exact EP]|].
    rewrite map_app in NDL. apply HookUProof.nodup_app_split in NDL. destruct NDL as [NDL DJ].
    split.
    + rewrite HookUProof.lb_remove_app.
      rewrite (HookUProof.lb_remove_notin' p LBo).
      2: { intros Hp. apply (DJ p Hp). apply in_map_iff. exists (p, A, n). split; [reflexivity| exact INb]. }
      f_equal. rewrite (A_closeL.lrem_lb_remove b (d_blocks d) L (p, A, n) LR BM NDL). reflexivity.
    + split; [rewrite brem_remove; reflexivity|].
      intros b' E. injection E as <-. exact BM.
  - exists p0, 0, 0. split; [exact DP|]. split; [reflexivity|].
    split; [rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi.HookUProofS.sd_blocks_id; reflexivity| intros b' E; discriminate E].
Qed.
