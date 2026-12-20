(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A15_lib.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation wz := (Z_to_bv 64).
Section Post.
  Context {rc : runConstT}.
  Lemma keep_fake F FB RNG (s : PStateA) LA LBL m m' (k : ablk3) p :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI (ac_L (arm_ctxA F FB)) RNG (psa_m s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa (arm_ctxA F FB) LA LBL) m ->
    In k (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) -> ab3_addr k = p -> 248 <= ab3_size k ->
    munch [(p+44,p+48);(ac_s1 F-16,ac_s1 F)] m m' -> wmono psegsAUS m m' ->
    dfkA FB m -> dfkA FB m'.
  Proof.
    intros AOK ESP BK HH IN P SIZE MU WM FK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_bandsA FB BK) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HH IN) as (BK' & HR & TOP).
    assert (FKIN : In (ds_fkblkA FB) (LBa (arm_ctxA F FB) LA LBL)).
    { apply In_LBa_fk. left. reflexivity. }
    pose proof (In_LBa_l _ _ _ _ IN) as BIN.
    assert (NE : ds_fkblkA FB <> to_ablock k) by (destruct k as [[kp ka] kn]; discriminate).
    pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HH FKIN BIN NE) as DJ.
    destruct k as [[kp ka] kn]. cbn [ab3_addr ab3_size fst snd] in *.
    change (FB+1024<=ka \/ ka+kn<=FB) in DJ.
    destruct AOK as (_ & ALO & ROOM & _).
    unfold SAU_DS_FRAME, ARM_STACK_A in *. change ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= ka /\ ka+kn <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS) \/ (HIGHMEM_LO<=ka /\ ka+kn<=ATOP)) in BK'.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dfkA_keepSA; [exact FK|exact MU|exact WM| |];
      cbn [disjoint_from]; repeat split; first [exact I|lia].
  Qed.

  Lemma restore (F : actxA) (FB : Z) RNG (d0 d : DS) (s : PStateA) (m m' : mem) (c : vmc) (sv : list word)
      (LA LBL : list ablk3) er i e g g' p fc :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
    fpA F RNG -> MemInvAo LR HP AI (arm_ctxA F FB) RNG d s m c LA LBL er ->
    (exists lo mid, dframeA F FB lo mid sv m) -> dfkA FB m ->
    d_alloc_n d0 + ARM_TICKS_MAX < 2^31 -> ArmKitPA.mfSA 0 d0 d -> dinv d ->
    ShadowGzipHandle.source d c i e g p ->
    gz_mode g' = gz_mode g -> gz_blks g'=gz_blks g -> GzBoundS.gz_runU (d_steps d) g' ->
    GzStateAU.gz_handle_invA gd gi rh wh m' (LibBlkMapA.bmapA (d_blocks d) LBL) p g' ->
    GzStateBlkA.blk_isA (LibBlkMapA.bmapA (d_blocks d) LBL) (gz_self g) p 248 ->
    GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (d_blocks d) LBL) g LBL ->
    munch [(p+44,p+48);(ac_s1 F-16,ac_s1 F)] m m' -> wmono psegsAUS m m' ->
    mem_inv psegsAUS m' -> stk psegsAUS m' (ac_lo F) (ac_s1 F) -> frm0 fc ->
    (fpA F RNG /\ MemInvAc LR HP AI (arm_ctxA F FB) RNG (ShadowGzipHandle.store i (h_n e) g' d) s m' c
     /\ (exists lo mid, dframeA F FB lo mid sv m') /\ dfkA FB m')
    /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
    /\ ArmKitPA.mfSA 0 d0 (ShadowGzipHandle.store i (h_n e) g' d)
    /\ dinv (ShadowGzipHandle.store i (h_n e) g' d)
    /\ ShadowGzipHandle.source (ShadowGzipHandle.store i (h_n e) g' d) c i
       {|h_kind := K_GZ; h_p:=Some (ZO_gz g'); h_n:=h_n e |} g' p.
  Proof.
    intros AOK ESP BK LEN FP MO FRAME FAKE AC MF DI (PV & SL & HN & HK & HG & HE & PW)
      GM GB BND HI SELF IH MU WM MI' ST' FC.
    assert (STA : ShadowGzipHandle.store i (h_n e) g' d = GzSlotUpdatesA.store d i g')
      by (unfold ShadowGzipHandle.store, GzSlotUpdatesA.store, ZliftSRefileA.gz_refile_h; rewrite HE; reflexivity).
    rewrite STA. rewrite <- HE in HK,HG.
    pose proof MO as (_ & REL & WF & _ & _ & HH & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EER & _ & _ & GZB).
    subst er.
    pose proof AOK as (_ & ALO & AROOM & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. unfold ATOP_MIN in AL.
    assert (SP : ac_lo F+16 <= ac_s1 F /\ ac_sp F-ARM_STACK_A+16 <= ac_s1 F /\ 0<=ac_s1 F<2^64)
      by (unfold ARM_STACK_A, SAU_DS_FRAME in *;lia). destruct SP as (SL1 & SL2 & SR).
    assert (US : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by (apply wa_unsigned;lia).
    pose proof (GzHeapWriteAU.make_pre F FB RNG d s m c LA LBL _ (ac_s1 F) 16 AOK ESP FP MO DI ltac:(lia) SL2 ltac:(lia)) as PRE.
    pose proof SELF as (k & EK & KP & SZ).
    pose proof (GzStateAU.gz_in_heapA_blk _ g LBL _ k IH (or_introl eq_refl) EK) as KIN.
    assert (IN : In k (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; right; exact KIN).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HH IN) as (_ & _ & TOP).
    set (X := fun a : Z => p+44<=a<p+48).
    set (W := [(p+44,p+48);(ac_s1 F-16,ac_s1 F)]).
    pose proof (GzHeapWriteAU.write_post 16 _ _ m m' s d _ LBL _ _ fc _ _ X W PRE AB47 FC (di_ids _ DI) MU WM) as MK.
    rewrite US in MK. assert (WR : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB))) (ac_lo F) (ac_s1 F) W).
    { constructor; [right; exists k; split; [apply in_or_app;left;apply in_map;apply in_or_app;right;exact KIN|cbn;lia]|].
      constructor; [left;cbn;lia|constructor]. }
    specialize (MK WR ltac:(constructor; [right;cbn;unfold X;tauto|constructor;[left;cbn;lia|constructor]]) MI' ST').
    pose proof (GzHeapCloseAU.library_store F FB RNG d s m m' c LA LBL _ i g g' p 16 _ fc MO DI SL HG PW SELF GM GB HI MK) as LR'.
    pose proof (GzSlotUpdatesA.state_rel d c _ _ i g g' DI REL SL HK HG) as (DI' & REL').
    pose proof (GzHeapCloseAU.change_rep LR emptyrep _ _ _ _ _ _ _ _ _ MO I) as MO0.
    pose proof (GzHeapCloseAU.open_post F FB RNG RNG d d s s m m' c LA LBL LBL X (ac_s1 F) 16 fc 0
       AOK ESP BK FP ltac:(lia) SL2 ltac:(lia) MO0 MK) as OPEN.
    assert (WIO : exists bs, rw_cells psegsAUS m' AddrAUS.d_sc_io [CB 0 bs]).
    { exists []. split;[split;[cbn;tauto|apply bytes_at_nil; lia]|].
      unfold wr_at. split; [lia|]. split; [cbn;lia|intros j Hj;cbn in Hj;lia]. }
    assert (ZE : GzArmCallSAU.zlift_exitA d d) by (destruct d; unfold GzArmCallSAU.zlift_exitA; cbn; match goal with t : zt |- _ => destruct t; reflexivity end).
    pose proof (ArmKitPA.mf_alloc_nA _ _ _ MF) as MA.
    pose proof (vw_alloc_n _ WF) as WA.
    destruct (OPEN ltac:(intros a Ha;left;exists k;split;[exact KIN|change (LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k); unfold X in Ha;cbv beta in Ha;lia]) ltac:(lia) WIO ZE
          ltac:(unfold ARM_TICKS_MAX in AC;lia) eq_refl I) as (MO' & FP' & PR & _).
    pose proof (GzHeapCloseAU.apply_store emptyrep LR _ _ _ _ _ _ _ _ _ _ MO' REL' (di_wf _ DI') LR'
       (GzSlotUpdatesA.stored_bound d i g g' DI SL HG BND GZB)) as MS'.
    split.
    { split; [exact FP'|]. split; [apply MemInvAc_iff; exists LA, LBL, (wz (zt_errno (d_t d))); exact MS'|].
      split.
      - destruct FRAME as (lo & mid & DF). exists lo, mid.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.dframeA_keepSA; [exact LEN|exact DF|exact MU|exact WM|].
        cbn [disjoint_from]. change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in TOP. repeat split; first [exact I|lia].
      - eapply keep_fake; eassumption. }
    split; [exact PR|]. split.
    { exact (ArmKitPA.mf_transA 0 0 _ _ _ MF (SA_A15_lib.hstore_mf0SA 0 d0 d _ MF) ltac:(lia) ltac:(lia)). }
    split; [exact DI'|].
    split; [exact PV|]. split; [exact SL|]. split; [exact HN|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite (GzSlotUpdatesA.get_stored _ _ _ DI SL), HE;reflexivity|exact PW].
  Qed.
End Post.
