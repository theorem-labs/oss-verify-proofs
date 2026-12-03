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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StrongGzipPostA GzipRefileA SA_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmFrameKitSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRestoreA.
Section Restore.
  Context {rc : runConstT}.
  Lemma held (F : actxA) (FB : Z) RNG RNG' (d d' : DS) (s s' : PStateA) (m m' : mem)
      (c : vmc) (LA LBL LBL' : list ablk3) i g g' p D fc X n nw sv (zw:word) :
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME -> ABase.ablk FB (FB+1024) ->
    fpA F RNG -> length sv=13%nat -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
    MemInvAo LR HP AI (arm_ctxA F FB) RNG d s m c LA LBL (Z_to_bv 64 (zt_errno (d_t d))) ->
    dinv d -> (i < 16)%N -> h_kind (nthN i (d_h d) h_empty)=K_GZ ->
    h_p (nthN i (d_h d) h_empty)=Some (ZO_gz g) -> nthN i (pws c) 0=p ->
    GzStateBlkA.blk_isA (LibBlkMapA.bmapA (d_blocks d) LBL) (gz_self g) p 248 ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks d) LBL) g LBL ->
    ZliftSRefileA.gz_refile_facts d d' i g g' n -> GzArmCallSA.zlift_exitA d d' ->
    0<=d_alloc_n d'<2^31 -> psa_so s'=psa_so s -> ZtInvU.ZT_ERRNO_RANGE d' ->
    gz_mode g'=gz_mode g -> GzBoundS.gz_runU (d_steps d') g' ->
    GzStateA.gz_handle_invA gd gi rh wh m' (LibBlkMapA.bmapA (d_blocks d') LBL') p g' ->
    GzCallA.gz_lkeepA d d' LBL LBL' ->
    (forall a, X a -> GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) p g a \/
                      AddrAS.d_sc_io <= a < AddrAS.d_sc_io+nw) -> 0 <= nw <= 32769 ->
    (exists b,rw_cells psegsAS m' AddrAS.d_sc_io [CB (Z.to_nat nw) b]) ->
    0<D -> ac_sp F-ARM_STACK_A+D<=ac_s1 F ->
    GzHeapWriteA.call_post D (Z_to_bv 64 (ac_s1 F)) (Z_to_bv 64 ABase.ATP) (ac_L F) RNG (ac_lb F ++ LA) LBL
      (ac_fk (arm_ctxA F FB)) X (ac_lo F) m s' d' m' LBL' fc (ac_ab F) RNG' ->
    rw_cells psegsAS m (ac_s1 F+80) [C8 zw] -> rw_cells psegsAS m' (ac_s1 F+80) [C8 zw].
  Proof.
    intros OK ESP BK FP LEN (lo & mid & DF) DK MO DI SL HK HG PW SELF IH RF ZE
      AN SO ER GM BD HI KEEP XW NW WIO DP DR POST. cbv zeta.
    pose proof (GzHeapCloseA.change_rep LR emptyrep _ _ _ _ _ _ _ _ _ MO I) as MO0.
    pose proof (GzipRestoreA.strong_post F FB RNG RNG' d d' s s' m m' c LA LBL LBL' X (ac_s1 F) D fc nw
      OK ESP BK FP DP DR ltac:(lia) MO0 POST) as OPEN.
    assert (XIN : forall a, X a -> (exists k,In k LBL /\ ab3_addr k<=a<ab3_addr k+ab3_size k) \/
                       AddrAS.d_sc_io<=a<AddrAS.d_sc_io+nw).
    { intros a H. destruct (XW a H) as [[A|(b & k & BI & _ & E & R)]|Y]; [left|left|now right].
      - destruct SELF as (k & E & KP & KN). exists k.
        split;[exact (LibBlkMapA.bmapA_In _ _ _ _ E)|change (LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k);lia].
      - exists k. exact (conj (LibBlkMapA.bmapA_In _ _ _ _ E) R). }
    destruct (OPEN XIN NW WIO ZE AN SO I) as (MO' & FP' & PF & ST & FC & ND & IDS).
    intros CELL. eapply RtCellsHeapA.rw_cells_keep;[exact CELL|].
    intros a H. apply ST. change (ac_s1 F+80 <= a < ac_s1 F+80+8) in H.
    pose proof OK as (_ & _ & _ & SP & AB & _).
    unfold SA_DS_FRAME in ESP;lia.
  Qed.
End Restore.
