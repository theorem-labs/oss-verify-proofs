(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA A_hsiteS A_hinsRawPendA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Section Close27.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
   
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

   
  Lemma minvo_view27A : forall (P Q : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) (F : actxA) RNG (d : DS) s
      (m : mem) (c : vmc) (LA LBL : list ablk3) errv,
    A_minvA.MemInvAo P hp AI F RNG d s m c LA LBL errv -> Q m d (pws c) LA LBL ->
    A_minvA.MemInvAo Q hp AI F RNG d s m c LA LBL errv.
  Proof.
    intros P Q F RNG d s m c LA LBL errv MO HQ. unfold A_minvA.MemInvAo in *.
    destruct MO as (V & REL & WF & CH & SCR & HP & _ & R).
    exact (conj V (conj REL (conj WF (conj CH (conj SCR (conj HP (conj HQ R))))))).
  Qed.

   
  Lemma head_neq27c : forall (l0 l1 l2 : list ablk3) (fk : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) (h b : ablk3),
    List.NoDup (map to_ablock (l0 ++ h :: l1 ++ l2) ++ fk) -> In b (l1 ++ l2) -> to_ablock b <> to_ablock h.
  Proof.
    intros l0 l1 l2 fk h b ND IB E.
    first [ solve [
      rewrite map_app in ND; cbn [map] in ND; rewrite <- app_assoc in ND; cbn [app] in ND;
      apply List.NoDup_remove_2 in ND; apply ND;
      apply in_or_app; right; apply in_or_app; left; rewrite <- E; apply in_map; exact IB ] ].
  Qed.

  

  Lemma keep_view27A : forall (copy' : list Z) (F : actxA) RNG st (p : aptrA) (A n : Z) (LA0 LBL : list ablk3)
      (d b : DS) (ps : list Z) (m : mem),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena b ->
    d_h d = d_h b ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t b ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks b ->
    librep m b ps LA0 LBL -> (4 <= length LA0)%nat -> 16 + zlength copy' <= n ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at psegsAS m (A + 16) (to_bytes copy') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (A_minvA.LBa F ((p, A, n) :: LA0) LBL) m ->
    (forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> A + 16) ->
    A_hinsRawPendA.keep_viewA librep copy' (A + 16) m d ps ((p, A, n) :: LA0) LBL.
  Proof.
    intros copy' F RNG st p A n LA0 LBL d b ps m EA EH ET EB LR L4 LN BA HA SW.
    unfold A_hinsRawPendA.keep_viewA.
    exists p, A, n, LA0, b.
    split; [reflexivity|]. split; [exact EA|]. split; [exact EH|]. split; [exact ET|]. split; [exact EB|]. split; [exact LR|].
    split.
    { first [ solve [ unfold A_hsiteS.pay_arenaA; cbn [length];
                      replace (S (length LA0) - 4)%nat with (S (length LA0 - 4)) by lia; cbn [firstn]; left; reflexivity ] ]. }
    split; [reflexivity|]. split; [exact LN|]. split; [exact BA|].
    assert (INH : In (to_ablock (p, A, n)) (A_minvA.LBa F ((p, A, n) :: LA0) LBL)).
    { unfold A_minvA.LBa. apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HA INH)
      as (NR & (BK & B0 & BT & BM) & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    split; [| exact SW].
    intros a Ha. split.
    - first [ solve [ destruct ACI_DSLC as (iv & IN & L & H);
                      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HI;
                      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI; lia ]
            | solve [ unfold A_DSLC_LO, A_DSLC_HI; lia ] ].
    - intros (b0 & Hb0 & Hr).
      first [ solve [
        apply A_minvA.In_lib_arenaA in Hb0;
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND;
        unfold A_minvA.LBa in ND;
        pose proof (head_neq27c (ac_lb F) LA0 LBL (ac_fk F) (p, A, n) b0 ND ltac:(apply in_or_app; left; exact Hb0)) as NE;
        assert (INB : In (to_ablock b0) (A_minvA.LBa F ((p, A, n) :: LA0) LBL))
          by (unfold A_minvA.LBa; apply in_or_app; left; apply in_map; apply in_or_app; right; right; apply in_or_app; left; exact Hb0);
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA INB INH NE) as DJ;
        destruct b0 as [[pb Ab] nb]; cbn in DJ; unfold ab3_addr, ab3_size in Hr; cbn in Hr; lia ] ].
  Qed.
End Close27.
