(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmReadLemA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAUx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA A_zsiteSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmReadA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NewStreamPostAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require NewStreamWalkAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RelroLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation zgrantA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.zgrantA.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_sitesA.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require NewStreamSiteAU.



#[local] Abbreviation ns_streamA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.NewStreamSiteAU.ns_streamA.

Section SitesNSA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
   
  Hypothesis MSETF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI)
        \/ (exists a', (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAUx.in_ablk3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_arena b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t b ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis GS_ACI : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv.
  

  Hypothesis LR_FAR : forall m d ps LA LBL, librep m d ps LA LBL ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)].

  

  #[local] Abbreviation newstreamA_siteA_post :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.NewStreamSiteAU.newstreamA_siteA_post librep hp AI).

  

  Lemma new_stream_siteA : forall F RNG (d : DS) s m c LA LBL errv (sp : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.actx_siteA F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_L F) RESV ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_lo F) sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_lo F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.NEW_STREAM_STACK_A <= sp ->
    sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ac_sp F - 32 -> sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m sp OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.NEW_STREAM_STACK_A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz (Z.to_N 112) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
         /\ newstreamA_siteA_post F d s c LA LBL m sp errv x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1
              r s' RNG' ms')
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) x3 (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) x5 x6 x7 x8 x9 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.V_A F)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.A_NEW_STREAMF) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until x31. intros AOK FP MI0 RSV ST LOZ SPS SP16 SZS.
    assert (LO4 : ATOP + 4096 <= ac_lo F) by (pose proof AOK as (_ & H & _); exact H).
    pose proof MI0 as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                       & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (AR : 0 <= mv_arena c < 2^64).
    { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
      destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
      destruct CH as (_ & _ & -> & A0P & _ & _).
      assert (INA : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap b') A0 sz)
                       (LBa F ((b', A0, sz) :: LA') LBL)).
      { apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|]. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB). cbn in BS, BB. lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadA.VAT_lengthsA librep _ _ _ V) as (SL & _).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_live _ WF) as RL.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELIVE & _).
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP
                  (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
    assert (WFC : vmc_wf c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadLemA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try (unfold Prelim.zlength in *; lia); try exact AR; exact SL. }
     
    assert (VINF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.v_in_fake (LBa F LA LBL) (V_A F)).
    { destruct VFK as (cf & INF & VSZ). exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
      split; [apply in_or_app; right; exact INF|]. unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *. lia. }
     
    pose proof (LR_FAR m d (pws c) LA LBL LR) as FAR.
    assert (FARI : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready
                              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready + 1 <= snd iv).
    { destruct ACI_DSLC as (iv & IN & L1 & L2). exists iv. split; [exact IN|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_LO,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_DSLC_HI in L1, L2. lia. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamWalkAU.new_stream_specA AI MSETF RESV RNG (ac_L F) sp
                (V_A F) (ac_lo F) c d s (LBa F LA LBL) m FR fc); try eassumption; try lia.
      all: try (unfold V_A, SAU_V_OFF in *; lia).
      all: try (unfold SAU_V_SIZE, VSIZE in *; assumption).
      all: try (eapply rng_sub; [exact FSTK| lia| lia]). clear - FR32. unfold V_A, SAU_V_OFF. Z.div_mod_to_equations; lia. }
    cbv beta. intros [b d'] s' RNG' ms' [FPLE PO]. split; [exact FPLE|].
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & SOE
                    & RT' & SZV' & ZP & CASE).
    assert (SPL : ac_lo F <= sp)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NewStreamPostAU.NEW_STREAM_STACK_A,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK in LOZ; lia).
     
    assert (HPM : exists LB', AHEAPa (ac_L F) RNG' (psa_m s') LB' m' /\ incl (LBa F LA LBL) LB').
    { destruct b.
      - destruct CASE as (p & A & _ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; right; exact Hx].
      - destruct CASE as (_ & _ & _ & _ & HEAP' & _). eexists. split; [exact HEAP'| intros x Hx; exact Hx]. }
    destruct HPM as (LB' & HP' & INC).
     
    assert (SPS0 : sp <= ac_sp F) by lia.
    destruct (zkeep_minvA librep hp AI LR_FRAMEc GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                F RNG RNG' d s s' m m' c LA LBL errv sp LB' AOK MI0 SPL SPS0 FPLE MI' ST' SOE RT' SZV' ZP HP' INC)
      as (COMMON & VH' & CH' & SCR' & LR').
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
    split; [reflexivity|]. split; [exact COMMON|]. split; [exact VH'|].
    destruct b.
    -  
      destruct CASE as (p & A & Ed & Ea0 & BR & LOK & HEAP' & BLK & V' & FA & FAS). subst d'.
      pose proof BR as (BA1 & BA2 & BA3 & BA4).
      apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app psegsAUS m' A
                      [C8 (wz (mv_arena c)); C8 (wz (16 + 112))] ns_streamA)) in BLK.
      destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BA1.
      pose proof (zgrantA_fields d p (16 + 112)) as (EA & EH & ET & EB & EP & EC & EL).
      exists p, A. split; [reflexivity|]. split; [exact Ea0|]. split; [exact BR|]. split; [rewrite <- ELIVE; exact LOK|].
      split; [exact V'|].
      split; [apply zgrowA_rel; exact REL|].
      split; [apply zgrowA_wf; [exact WF| lia| rewrite <- ELIVE; exact LOK]|].
      split.
      { rewrite EA. cbn [arena_chain]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact BH| exact CH']. }
      split; [apply (scratch_okA_grow m' d); [exact SCR'| exact ET]|].
      split.
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm AI); [| exact HEAP'].
        unfold LBa. rewrite !map_app. cbn [map to_ablock fst snd]. rewrite <- !app_assoc. apply Permutation_middle. }
      split; [exact LR'|].
      split; [exact BP|]. split; [exact FA| exact FAS].
    -  
      destruct CASE as (WHY & Ed & Ea0 & Es & HEAP' & V'). subst d' s'.
      split; [reflexivity|]. split; [exact Ea0|]. split; [exact V'|]. split; [exact CH'|].
      split; [exact SCR'|]. split; [exact HEAP'| exact LR'].
  Qed.
End SitesNSA.
