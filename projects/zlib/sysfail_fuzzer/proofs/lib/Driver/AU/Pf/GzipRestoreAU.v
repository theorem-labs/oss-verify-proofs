(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Local Notation footprint := ExecF.footprint.
Local Notation ivl := Frame.ivl.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU ZtRepA GzStateAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepAP LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapWriteAU GzRefileMachSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wh := (GzCallAU.gz_whinvA psegsAUS).
Local Notation emptyrep := (fun (_ : mem) (_ : DS) (_ : list Z) (_ _ : list ablk3) => True).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StrongGzipPostAU GzipRefileAU SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Restore.
  Context {rc : runConstT}.
  Lemma strong_post : StrongGzipPostAU.minv_of_gz_call_post_stmtA emptyrep HP AI rt.
  Proof.
    apply StrongGzipPostAU.minv_of_gz_call_postA; first [exact (fun m (H : rt m) => H)
      |operation_frame |operation_cell |apply GzHeapCloseAU.covered; rewrite AInstanceFSAU.AI_SA_aci; vm_compute; reflexivity].
  Qed.

  Lemma entry resv : GzArmCallSAU.minv_gz_call_pre_stmtA resv LR HP AI rt.
  Proof. apply GzArmCallSAU.minv_gz_call_preA. exact (fun m (H : rt m) => H). Qed.

  Lemma model_exit (d d' : DS) : GzArmCallSAU.zlift_exitA d d' ->
    vm_wf d' -> GzCallAU.gz_ids_okA (d_blocks d') (d_alloc_n d') -> dinv d -> dinv d'.
  Proof.
    intros ZE WF IDS DI. constructor; [exact WF| | | | |exact IDS]; rewrite ZE;
      first [exact (di_live _ DI) |exact (di_arena _ DI) |exact (di_h0 _ DI) |exact (di_bytes _ DI)].
  Qed.
  Lemma target_exit (d d' : DS) : GzArmCallSAU.zlift_exitA d d' ->
    ZtInvU.ztinv d -> ZtInvU.ZT_ERRNO_RANGE d' -> ZtInvU.ztinv d'.
  Proof.
    intros ZE (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _) ER.
    unfold ZtInvU.ztinv. do 12 (split; [rewrite ZE; assumption|]). exact ER.
  Qed.
  Lemma model_frame (d d' : DS) hs n : GzArmCallSAU.zlift_exitA d d' ->
    d_alloc_n d <= d_alloc_n d' <= d_alloc_n d+n -> d_pc d<=d_fe d -> 0<=n ->
    ArmKitPA.mfSA n d (sd_h d' hs).
  Proof.
    intros ZE AN PC NN. rewrite ZE. destruct d.
    constructor;cbn in *;try reflexivity;try lia;exists [];reflexivity.
  Qed.
  Lemma restore (F : actxA) (FB : Z) RNG RNG' (d d' : DS) (s s' : PStateA) (m m' : mem)
      (c : vmc) (LA LBL LBL' : list ablk3) i g g' p D fc X n nw sv :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
    fpA F RNG -> length sv=13%nat -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
    MemInvAo LR HP AI (arm_ctxA F FB) RNG d s m c LA LBL (Z_to_bv 64 (zt_errno (d_t d))) ->
    dinv d -> (i < 16)%N -> h_kind (nthN i (d_h d) h_empty)=K_GZ ->
    h_p (nthN i (d_h d) h_empty)=Some (ZO_gz g) -> nthN i (pws c) 0=p ->
    GzStateBlkA.blk_isA (LibBlkMapA.bmapA (d_blocks d) LBL) (gz_self g) p 248 ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks d) LBL) g LBL ->
    ZliftSRefileA.gz_refile_facts d d' i g g' n -> GzArmCallSAU.zlift_exitA d d' ->
    0<=d_alloc_n d'<2^31 -> psa_so s'=psa_so s -> ZtInvU.ZT_ERRNO_RANGE d' ->
    gz_mode g'=gz_mode g -> GzBoundS.gz_runU (d_steps d') g' ->
    GzStateAU.gz_handle_invA gd gi rh wh m' (LibBlkMapA.bmapA (d_blocks d') LBL') p g' ->
    GzCallAU.gz_lkeepA d d' LBL LBL' ->
    (forall a, X a -> GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) p g a \/
                      AddrAUS.d_sc_io <= a < AddrAUS.d_sc_io+nw) -> 0 <= nw <= 32769 ->
    (exists b,rw_cells psegsAUS m' AddrAUS.d_sc_io [CB (Z.to_nat nw) b]) ->
    0<D -> ac_sp F-ARM_STACK_A+D<=ac_s1 F ->
    GzHeapWriteAU.call_post D (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) (ac_L F) RNG (ac_lb F ++ LA) LBL
      (ac_fk (arm_ctxA F FB)) X (ac_lo F) m s' d' m' LBL' fc (ac_ab F) RNG' ->
    let d4:=GzSlotUpdatesA.store d' i g' in
    fpA F RNG' /\ MemInvAc LR HP AI (arm_ctxA F FB) RNG' d4 s' m' c
    /\ (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m'
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ dinv d4 /\ dinv d'.
  Proof.
    intros OK ESP BK FP LEN (lo & mid & DF) DK MO DI SL HK HG PW SELF IH RF ZE
      AN SO ER GM BD HI KEEP XW NW WIO DP DR POST. cbv zeta.
    pose proof (GzHeapCloseAU.change_rep LR emptyrep _ _ _ _ _ _ _ _ _ MO I) as MO0.
    pose proof (strong_post F FB RNG RNG' d d' s s' m m' c LA LBL LBL' X (ac_s1 F) D fc nw
      OK ESP BK FP DP DR ltac:(lia) MO0 POST) as OPEN.
    assert (XIN : forall a, X a -> (exists k,In k LBL /\ ab3_addr k<=a<ab3_addr k+ab3_size k) \/
                       AddrAUS.d_sc_io<=a<AddrAUS.d_sc_io+nw).
    { intros a H. destruct (XW a H) as [[A|(b & k & BI & _ & E & R)]|Y]; [left|left|now right].
      - destruct SELF as (k & E & KP & KN). exists k.
        split;[exact (LibBlkMapA.bmapA_In _ _ _ _ E)|change (LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k);lia].
      - exists k. exact (conj (LibBlkMapA.bmapA_In _ _ _ _ E) R). }
    destruct (OPEN XIN NW WIO ZE AN SO I) as (MO' & FP' & PF & ST & FC & ND & IDS).
    pose proof MO' as (_ & REL & WF & _). pose proof MO as (_ & _ & _ & _ & _ & HH & OLD & _).
    pose proof (model_exit d d' ZE WF IDS DI) as DI'.
    pose proof (f_equal d_h ZE) as DH. cbn [sd_alloc_n sd_t sd_blocks d_h] in DH.
    pose proof HG as HG'. pose proof HK as HK'. rewrite <-DH in HG',HK'.
    pose proof (GzSlotUpdatesA.state_rel _ c _ _ i g g' DI' REL SL HK' HG') as (DI4 & REL4).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_ZTINV_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA gd gi rh _ _ _ _ _ OLD) as ZTO.
    pose proof (GzSlotUpdatesA.stored_ztinv _ i g g' DI' (target_exit _ _ ZE ZTO ER) SL HG' GM) as ZT4.
    pose proof (GzipRefileAU.store F FB RNG RNG' d d' s s' m m' c LA LBL LBL' _ i g g' p D _ fc X n nw
      MO DI SL HG PW SELF RF ZE ZT4 HI KEEP XW NW POST) as LR4.
    assert (GB : forall j z, (j<16)%N -> h_p (nthN j (d_h d') h_empty)=Some (ZO_gz z) -> GzBoundS.gz_runU (d_steps d') z).
    { unfold MemInvAo in MO'. tauto. }
    pose proof (GzHeapCloseAU.apply_store emptyrep LR _ _ _ _ _ _ _ _ _ _ MO' REL4 (di_wf _ DI4) LR4
        (GzSlotUpdatesA.stored_bound _ i g g' DI' SL HG' BD GB)) as MO4.
    split;[exact FP'|]. split;[apply MemInvAc_iff;exists LA,LBL',(Z_to_bv 64 (zt_errno (d_t d')));exact MO4|].
    split.
    { exists lo,mid. unfold dframeA in DF |- *. eapply RtCellsHeapA.rw_cells_keep;[exact DF|].
      do 13 (destruct sv as [|? sv];[discriminate LEN|]). destruct sv;[|discriminate LEN].
      intros a H. ArmNoteRetSA.nr_size H. apply ST. pose proof OK as (_ & _ & _ & SP & AB & _).
      unfold SAU_DS_FRAME in ESP. lia. }
    split.
    { eapply (SAU_A54_cl.dfk_client54 LR HP AI F FB RNG d s m m' c);[exact OK|exact BK|apply MemInvAc_iff; eauto 7|exact DK|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact PF]. tauto. }
    split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact PF];tauto|exact (conj DI4 DI')].
  Qed.
End Restore.
