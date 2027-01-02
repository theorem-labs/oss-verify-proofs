(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA SchedRepSA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzArmCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzArmCallSAf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibLawsSlotOpenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation rt := RtCellsA.rt_cellsA.
Local Notation footprint := ExecF.footprint.
Local Notation ivl := Frame.ivl.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA ZtRepA GzStateA GzCallA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA GzRhinvCA LibRepAP LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA GzHeapWriteA GzRefileMachSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation wh := (GzCallA.gz_whinvA psegsAS).
Local Notation emptyrep := (fun (_ : mem) (_ : DS) (_ : list Z) (_ _ : list ablk3) => True).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzHeapCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LblNoDupA.
Section Refile.
  Context {rc : runConstT}.
  Lemma store (F : actxA) (FB : Z) RNG RNG' (d d' : DS) (s s' : PStateA) (m m' : mem)
      (c : vmc) (LA LBL LBL' : list ablk3) er i g g' p D sp fc X n nw :
    MemInvAo LR HP AI (arm_ctxA F FB) RNG d s m c LA LBL er -> dinv d -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> nthN i (pws c) 0 = p ->
    GzStateBlkA.blk_isA (LibBlkMapA.bmapA (d_blocks d) LBL) (gz_self g) p 248 ->
    ZliftSRefileA.gz_refile_facts d d' i g g' n -> GzArmCallSA.zlift_exitA d d' ->
    ZtInvU.ztinv (GzSlotUpdatesA.store d' i g') ->
    GzStateA.gz_handle_invA gd gi rh wh m' (LibBlkMapA.bmapA (d_blocks d') LBL') p g' ->
    GzCallA.gz_lkeepA d d' LBL LBL' ->
    (forall a, X a -> GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) p g a \/
                      AddrAS.d_sc_io <= a < AddrAS.d_sc_io+nw) -> 0 <= nw <= 32769 ->
    GzHeapWriteA.call_post D sp (Z_to_bv 64 ABase.ATP) (ac_L F) RNG (ac_lb F ++ LA) LBL
      (ac_fk (arm_ctxA F FB)) X (ac_lo F) m s' d' m' LBL' fc (ac_ab F) RNG' ->
    LR m' (GzSlotUpdatesA.store d' i g') (pws c) LA LBL'.
  Proof.
    intros MO DI SL HG PW SELF RF ZE ZT HI KEEP XW NW POST.
    pose proof MO as (_ & REL & WF & _ & _ & HEAP & OLD & _).
    pose proof (LibLawsStateA.LR_BLKS_lawA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA gd gi rh _ _ _ _ _ OLD) as (PB & LB).
    pose proof (proj2 (di_ids _ DI)) as ND.
    destruct (GzHeapCloseA.machine_refile (arm_ctxA F FB) RNG RNG' d d' s s' m m' c LA LBL LBL' er X D sp (ac_lo F) (ac_ab F) fc i g g' p n nw MO POST XW NW SELF SL HG PB ND LB RF) as (M2 & M3).
    destruct RF as (del & add & INC & DB & DH & PB' & ND' & _).
    pose proof POST as ((_ & _ & _ & _ & HH & LB' & _) & _).
    rewrite GzArmCallSA.gz_blocks_armA in HH.
    pose proof (LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL' (ac_fk (arm_ctxA F FB))
      (AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HH)) as NDP.
    destruct (ZliftSRefileA.refile_lbl d d' del add LBL LBL' DB LB LB' ND ND' NDP KEEP) as (new & LBL_EQ & NEW).
    pose proof (f_equal d_t ZE) as T. pose proof (f_equal d_arena ZE) as AR.
    assert (NE : (forall b t, gz_in g' = Some (b,t) -> t <> []) /\ (forall b t, gz_out g' = Some (b,t) -> t <> [])).
    { pose proof HI as (REP & RI & WI). destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao &
        p1 & p2 & z1 & z2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _).
      destruct MD as [R|W].
      - apply LibRepAP.bufs_neA_rhinv. exact (proj1 (RI R)).
      - apply LibRepAP.bufs_neA_wok. exact (proj1 (proj1 (proj2 (WI W)))). }
    refine (LibRepAP.LR_REFILE_GZ_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA gd gi rh
       LibRepFullA.rep_lawsA_full m m' d (GzSlotUpdatesA.store d' i g') (pws c) LA LBL LBL' i g g'
       (zt_sys (d_t d')) (zt_errno (d_t d')) del add new OLD SL HG _ T AR INC DB LBL_EQ NEW ND ND' _ ZT _ NE M2 M3).
    - unfold GzSlotUpdatesA.store, ZliftSRefileA.gz_refile_h. cbn [sd_h d_h]. now rewrite DH.
    - rewrite LibLawsStateA.slots_blksA_LibInvD. unfold GzSlotUpdatesA.store, ZliftSRefileA.gz_refile_h.
      cbn [sd_h d_h d_blocks]. now rewrite DH.
    - now rewrite PW.
  Qed.
End Refile.
