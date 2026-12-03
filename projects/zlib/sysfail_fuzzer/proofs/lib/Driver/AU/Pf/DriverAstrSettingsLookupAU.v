(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrQueryAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Cells Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_nsiteS ArmFrameKitSA ASpPresSAU AFpZoneSAU LawsGlueA A_sitesA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_sites.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSettingsBranchAU HgetCallAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Module B := GzipSettingsBranchAU.

Section Get.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Definition post F FB R0 d0 m0 sv s6 s7 s8 s9 s10 s11 (r : option (N * handle zobj) * DS) s R ms :=
    exists pv fc m c, ret53 F FB (wz 2) B.lookup_return (wz pv) s6 s7 s8 s9 s10 s11 fc m ms /\
      frm0 fc /\ carry44 librep hp AI F FB R0 d0 m0 sv (fst r) pv R (snd r) s m c.

  Theorem lookup : forall F FB R d s m sv a0 s6 s7 s8 s9 s10  fc ms,
    ctx53 RESV F FB sv -> st53 librep hp AI F FB R d s m sv -> room53 d 0 d -> frm0 fc ->
    ret53 F FB (wz 2) (SAU_ARM_ENTRY 38) a0 s6 s7 s8 s9 s10 (wz (V_A F)) fc m ms ->
    implMDA R (DslPrimD.dsl_hget Lz K_GZ d) s
      (post F FB R d m sv s6 s7 s8 s9 s10 (wz (V_A F))) ms.
  Proof.
    intros until ms. intros (OK & ESP & BK & NS & RSV) (c & FP & MC & (lo & mid & DF) & DK)
      (AR & GR & MF & DI) FC (ra & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & ->).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply B.enter. apply ExecF.evtF_done. unfold arm_regsSAU.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - eapply (DriverAstrQueryAU.handle (arm_ctxA F FB) R d s m c K_GZ (ac_s1 F));
        [exact SITE|exact FP|exact MC|exact (proj2 AR)|cbn; tauto| |];
        change (ac_sp (arm_ctxA F FB)) with (ac_sp F); unfold ARM_STACK_A, SAU_DS_FRAME in *; lia.
    - intros [w dx] sx Rx msx (FK & ra' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & EQ & ES & ED & MCx & BND & FOUND & MU & WM & PR).
      cbn [fst snd] in *. subst msx sx dx.
      set (n := if d_pc d <? d_fe d then d_pc d + 1 else d_pc d) in *.
      set (dx := sd_pc d n) in *. set (cx := set_pc c n) in *.
      set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
      exists pv, fc, mx, cx. split.
      { exists ra', t0, t1, t2, b1, b2, b3, b4, b5, b6, b7, t3, t4, t5, t6, FR.
        assert (RET : ret_pc (wz B.lookup_return) = wz B.lookup_return) by (apply bv_eq; vm_compute; reflexivity).
        rewrite RET. reflexivity. }
      split; [exact FC|]. split; [exact FK|]. split.
      { split; [exact (AFpZoneSAU.fpA_fpk_minvc AI librep hp (arm_ctxA F FB) R Rx R d s m c SITE MC FK FP)|].
        split; [exact MCx|]. split.
        - exists lo, mid. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA; [exact NS|exact DF|exact MU|exact WM|].
          destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA0 & LB0 & err0 & _ & _ & _ & _ & _ & HP0 & _).
          assert (VT : V_A (arm_ctxA F FB) + SAU_V_SIZE <= ATOP) by (eapply A_sitesA.zV_top; eassumption).
          pose proof OK as (_ & L0 & LS & _). cbn [disjoint_from fst snd]. unfold SAU_V_SIZE, ARM_STACK_A, SAU_DS_FRAME in *. lia.
        - exact (SAU_A53_sites.site_dfk53 librep hp AI F FB R d s m c mx OK MC DK PR). }
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA; [|exact PR]; intros x X; right; exact X|].
      assert (PC : d_pc d <= n <= d_fe d).
      { pose proof (ArmKitPA.mf_pcA _ _ _ MF). unfold n. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
      split.
      { split; [exact AR|]. split; [exact GR|]. split.
        - unfold dx. constructor; try reflexivity; try (exists []; reflexivity); cbn -[Z.max Z.add]; try lia.
        - destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MCx) as (ax & bx & ex & _ & _ & WF & _). destruct DI; constructor; assumption. }
      split; [reflexivity|]. destruct w as [[slot e]|]; [|reflexivity].
      destruct FOUND as (SL & EE & HK & _ & _ & POS).
      destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MCx) as (LA & LBL & err & _ & _ & _ & _ & _ & _ & LR & _).
      assert (IN : In e (d_h dx)).
      { change (In e (d_h d)). rewrite EE, nthN_nth. apply nth_In. pose proof (vw_h_len _ (di_wf _ DI)); lia. }
      destruct (DriverAstrRepAU.kinds mx dx (pws cx) LA LBL e LR IN) as (_ & _ & _ & _ & _ & _ & KG & _).
      destruct (proj1 KG HK) as (g & HG). exists g. split; [exact HG|]. split; [exact EE|]. split; [exact HK|].
      split; [cbn in BND; unfold pv; lia|]. split; [exact SL|]. split; [change (h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)); now rewrite <- EE|reflexivity].
  Qed.
End Get.
