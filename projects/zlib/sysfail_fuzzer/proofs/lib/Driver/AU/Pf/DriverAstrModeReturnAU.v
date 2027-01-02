(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CloseReturnAU DriverAstrCallsAU DriverAstrRepAU GzipCallAstrAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzCloseM GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU SchedRepSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverClosePreA DriverRuntimeKitA DriverCloseDepthA LibRepA LblNoDupA GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAUx GzCallInstSAU GzCloseFullSAU GzRepsCAU LibRepFullA LocPin0SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From stdpp Require base.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipCloseOutcome GzipCloseTables GzipCloseBlocks ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverCloseEntryA DriverCloseLibraryA DriverCloseReturnA KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU GlobalShadowAU GzHeapCloseAU DriverClosePostA GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.

Section Return.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Local Notation wz := (Z_to_bv 64).
  Local Notation AI := (@AInstanceFSAU.AI_SA rc).
  Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  Local Notation depth := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth.
  Local Notation emptyrep := (fun (_ : mem) (_ : DS) (_ : list Z) (_ _ : list ablk3) => True).
  #[local] Abbreviation ws g d lbl p := (fun a => GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lbl) p g a \/
                                     GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA (d_blocks d) lbl) [GzStateS.gz_self g] a).
  Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.

  Definition pending F RNG d s m c LA LBL i :=
    CloseReturnAU.pending F RNG d s m c LA LBL i /\ KeepDefsSAU.astr_okSAU m.
  Theorem from_call F RNG i pv g (d : DS) s m c LA LBL ra sp fc gh ps a s' RNG' ms'
    gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
    actx_siteA F -> fpA F RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI F RNG d s m c LA LBL (wz (zt_errno (d_t d))) ->
    dinv d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    ac_sp F - ARM_STACK_A + depth <= bv_unsigned sp <= ac_sp F -> tp = wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP ->
    DriverCloseEntryA.close_pre resv (ac_L F) RNG m s d (ac_lb F ++ LA) LBL (ac_fk F) pv g ra sp tp fc (ac_lo F) (ac_ab F) ->
    KeepDefsSAU.astr_okSAU m ->
    let d' := GzipCloseOutcome.after gh d ps in
    d_blocks d' = LibBlkMapA.bremsA (GzStateS.gz_blks g) (d_blocks d) ->
    0 <= d_alloc_n d' < 2^31 -> ZtInvU.ztinv (hclr i d') -> psa_so s' = psa_so s ->
    GzCloseFullSAU.gzclose_post_sA (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
      GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
      GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA depth
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (ac_L F) RNG (ac_lb F ++ LA) LBL (ac_fk F) (ac_lo F) m
      (LibBlkMapA.bmapA (d_blocks d) LBL) pv g (ac_ab F) (a,d') s' RNG' ms' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG RNG' /\
    exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc' m' LBL',
     ms'=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      FR (ret_pc ra) fc' None m' (seg_rom psegsAUS) /\
     frm0 fc' /\ pending F RNG' d' s' m' c LA LBL' i /\
     presFA AI F (fun _=>False) m m' /\
     (forall x,bv_unsigned sp<=x<2^47 -> m' (wa x)=m (wa x)) /\ dinv d'.
  Proof.
    intros site fp mo di slot stack -> pre buffer d' released bounded zt stdout got.
    pose proof (DriverCloseEntryA.owned_window resv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre) as window.
    pose proof (GzHeapCloseAU.change_rep LR emptyrep _ _ _ _ _ _ _ _ _ mo I) as opened.
    pose proof mo as (_ & rel & _ & _ & _ & heap & (HA & lr) & _).
    pose proof lr as (_ & _ & lrel & _ & _ & _ & h16 & _).
    assert (index : (N.to_nat i < 16)%nat).
    { rewrite nthN_nth in slot. destruct (Nat.lt_ge_cases (N.to_nat i) 16); [assumption|].
      rewrite nth_overflow in slot by lia. discriminate. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb F) LA LBL (ac_fk F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ heap)) as ptrs.
    pose proof (proj2 (di_ids _ di)) as ids.
    destruct got as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR & fc' & m' & lbl' &
                     machine & cpost & keep).
    pose proof cpost as ((fpk & _ & _ & _ & heap' & lrel' & _) & _).
    rewrite GzArmCallSAU.gz_blocks_armA in heap'. rewrite released in lrel'.
    assert (ptrs' : List.NoDup (map (fun k : ablk3 => fst (fst k)) lbl')).
    { apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb F) LA lbl' (ac_fk F)).
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ heap'). }
    pose proof (GzipCloseTables.lbl_after_closeK (GzStateS.gz_blks g) (d_blocks d) LBL lbl' lrel ids ptrs lrel' ptrs' keep) as removed.
    assert (off : forall x, LibBlkMapA.in_ablk3 lbl' x -> ~ ws g d LBL pv x).
    { rewrite removed. eapply GzipCloseBlocks.outside_survivors; [exact lrel|exact ids|exact ptrs| |exact window].
      intros b k hb hk different.
      assert (in_old : forall z, In z LBL -> In (to_ablock z) (LBa F LA LBL)).
      { intros z hz. apply in_or_app; left; apply in_map; apply in_or_app; right; apply in_or_app; now right. }
      eapply (blkA_disjoint AI _ _ _ F LA LBL m (to_ablock b) (to_ablock k) heap (in_old b hb) (in_old k hk)).
      destruct b as [[? ?] ?], k as [[? ?] ?]. intros eq. injection eq. congruence. }
    assert (n0 : 0 < depth) by exact (proj1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.room).
    replace sp with (Z_to_bv 64 (bv_unsigned sp)) in cpost by apply Z_to_bv_bv_unsigned.
    destruct (DriverCloseReturnA.post F RNG RNG' d d' s s' m m' c LA LBL lbl' (ws g d LBL pv) (bv_unsigned sp) depth fc' 0
      site fp n0 (proj1 stack) (proj2 stack) opened cpost
      ltac:(intros x hx; destruct (window x hx) as (b & k & _ & e & r); left; exists k; split; [exact (LibBlkMapA.bmapA_In _ _ _ _ e)|exact r])
      ltac:(lia) (DriverCloseReturnA.output_buffer m') ltac:(unfold GzArmCallSAU.zlift_exitA,d',GzipCloseOutcome.after;destruct gh,d;reflexivity) bounded stdout I)
      as (opened' & preserved & above & arena & lib & round & _ & after_ids).
    assert (library : LR m' (hclr i d') (set_nthN i (pws c) 0) LA lbl').
    { exists HA.
      pose proof (DriverCloseLibraryA.drop HA m m' d (hclr i d') (pws c) LA LBL i g
        (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) lr ltac:(lia) slot eq_refl eq_refl released ids zt) as drop.
      change (lbl'=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA (GzStateS.gz_blks g) (d_blocks d) LBL) in removed.
      rewrite <-removed in drop. apply drop. apply lib;[rewrite removed; intros k hk; exact (GzipCloseTables.in_lremsK (GzStateS.gz_blks g) (d_blocks d) LBL k hk)|exact off]. }
    split;[exact fpk|]. exists t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,FR,fc',m',lbl'.
    split;[exact machine|]. split;[exact round|]. split.
    { split; [exact (conj opened' library)|]. eapply SAU_fr_RK.astr_ok_keepSAU; [|exact buffer].
      eapply GzipCallAstrAU.keep.
      - destruct cpost as ((_ & _ & _ & _ & _ & _ & covered & _) & _). exact covered.
      - intros x inside changed. destruct (window x changed) as (b & k & _ & mapped & range).
        eapply (GzipCallAstrAU.blocks_apart _ _ _ _ _ heap x inside). exists (to_ablock k). split.
        + unfold LBa. apply in_or_app;left. apply in_map. repeat (apply in_or_app;right).
          eapply LibBlkMapA.bmapA_In;eassumption.
        + exact range. } split;[exact preserved|]. split;[exact above|].
    constructor;[exact (proj1 (proj2 (proj2 opened')))|exact (di_live _ di)|exact (di_arena _ di)|exact (di_h0 _ di)|exact (di_bytes _ di)|exact after_ids].
  Qed.
End Return.
