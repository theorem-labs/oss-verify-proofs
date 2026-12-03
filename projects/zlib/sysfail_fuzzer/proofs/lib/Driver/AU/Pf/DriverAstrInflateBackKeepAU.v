(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackNativeFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateBackFrameAU DriverAstrInflateBackNativeFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

Lemma apart_inside (W : list ivl) a n p k :
  a <= p -> p+k <= a+n -> disjoint_from W a n -> disjoint_from W p k.
Proof. intros low high. induction W as [|[lo hi] tail IH]; cbn; intuition lia. Qed.

Section Keep.
Context {rc : runConstT}.
Context {rep:mem->DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj->list Z->list (AsanCtrl.aptr*Z*Z)%type->list (AsanCtrl.aptr*Z*Z)%type->Prop}.
Lemma preserve F fb R R' d d' s s' m m' c c' sv cl tag W :
  Z.of_nat (cells_size cl) = 192 -> DriverAstrInflateBackNativeFrameAU.frame F fb sv rep R d s m c cl tag ->
  fpA F R' -> MemInvAc rep HP AI (arm_ctxA F fb) R' d' s' m' c' ->
  (exists lo mid, dframeA F fb lo mid sv m') ->
  munch W m m' -> wmono psegsAUS m m' -> disjoint_from W fb 864 -> disjoint_from W (shadow_of fb) 108 ->
  DriverAstrInflateBackNativeFrameAU.frame F fb sv rep R' d' s' m' c' cl tag.
Proof.
  intros size (_ & _ & _ & (header & [prefix left] & [suffix right] & left_sh & right_sh) & locals & tags)
         footprint state stack keep mono body sh.
  unfold DriverAstrInflateBackNativeFrameAU.frame, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA. split; [exact footprint|]. split; [exact state|].
  split; [exact stack|]. split.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.dfk_rest2A. rewrite size. change (length (DriverAstrInflateBackFrameAU.shadow tag)) with 24%nat in *.
    rewrite size in right. split.
    + eapply rw_cells_transport; [exact header|exact keep|exact mono|].
      eapply (apart_inside _ fb 864); [lia|cbn;lia|exact body].
    + split.
      * exists prefix. eapply rw_cells_transport; [exact left|exact keep|exact mono|].
        eapply (apart_inside _ fb 864); [change (fb<=fb+32);lia|change (fb+32+512<=fb+864);lia|exact body].
      * split.
        -- exists suffix. eapply rw_cells_transport; [exact right|exact keep|exact mono|].
           eapply (apart_inside _ fb 864); [change (fb<=fb+544+192);lia|change (fb+544+192+128<=fb+864);lia|exact body].
        -- split.
           ++ eapply rw_cells_transport; [exact left_sh|exact keep|exact mono|].
              eapply (apart_inside _ (shadow_of fb) 108); [lia|change (shadow_of fb+68<=shadow_of fb+108);lia|exact sh].
           ++ eapply rw_cells_transport; [exact right_sh|exact keep|exact mono|].
              eapply (apart_inside _ (shadow_of fb) 108); [change (shadow_of fb<=shadow_of fb+68+24);lia|change (shadow_of fb+68+24+16<=shadow_of fb+108);lia|exact sh].
  - split.
    + eapply rw_cells_transport; [exact locals|exact keep|exact mono|].
      eapply (apart_inside _ fb 864); [lia|rewrite size;lia|exact body].
    + eapply rw_cells_transport; [exact tags|exact keep|exact mono|].
      eapply (apart_inside _ (shadow_of fb) 108); [lia|change (Z.of_nat (cells_size (map C1 (DriverAstrInflateBackFrameAU.shadow tag)))) with 24;lia|exact sh].
Qed.
End Keep.
