(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA ShadowA StackA LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA A_nsiteS ArmFrameKitSA ASpPresSA AFpZoneSA LawsGlueA A_zsiteSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A44_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A53_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitSimSA ASpKitSA ASpCloseSA ArmFrameEntSA A_dflagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

Definition flagW44 (F : actxA) :=
  [(V_A F+16,V_A F+24);(V_A F+576,V_A F+584);(ac_s1 F-8,ac_s1 F)].

Section Close.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Lemma flag_close44 : forall F FB R0 d0 m0 sv w pv R d s m c bs mx,
    ctx53 RESV F FB sv -> carry44 librep hp AI F FB R0 d0 m0 sv w pv R d s m c -> IO44 F R m bs ->
    let dx := snd (ArmKitSimSA.flagDA d) in let cx := flag_vmc c (to_bytes (d_prog d)) in
    munch (flagW44 F) m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
    VAT psegsAS mx (V_A F) cx -> stk psegsAS mx (ac_lo F) (ac_s1 F) ->
    carry44 librep hp AI F FB R0 d0 m0 sv w pv R dx s mx cx /\ IO44 F R mx bs.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB R0 d0 m0 sv w pv R d s m c bs mx (OK & ESP & BK & NS & RSV)
      (FK & (FP & MC & (lo & mid & DF) & DK) & PR & (AR & GR & MF & DI) & DH & H) (BA & BY & LEN)
      dx cx MU WM MI V ST.
    set (G := arm_ctxA F FB).
    destruct (proj1 (A_minvA.MemInvAc_iff librep hp AI G R d s m c) MC) as (LA & LBL & err & MO).
    pose proof MO as (V0 & REL & WF & _ & SCR & HP & _ & _ & SO & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _ & _ & SZ & _).
    destruct (ArmKitSimSA.flag_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (FV & RELx & WFx & KEEP).
    fold dx cx in RELx, WFx, KEEP.
    destruct KEEP as (EP & EC & EFE & EH & ET & EA & EB & ES & EN & _).
    assert (CH : mv_h cx = mv_h c) by (unfold cx,flag_vmc; reflexivity).
    assert (CA : mv_arena cx = mv_arena c) by (unfold cx,flag_vmc; reflexivity).
    pose proof (vw_cur _ WF) as CUR.
    pose proof (ArmKitSimSA.flagDA_mf d ltac:(lia)) as MFx. fold dx in MFx.
    pose proof (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BK)) as SITE. fold G in SITE.
    pose proof OK as (_ & LOW & SZF & UAB & UP & _).
    assert (VT : V_A F + SA_V_SIZE <= ATOP).
    { change (V_A G + SA_V_SIZE <= ATOP). eapply A_zsiteSA.zV_topSA; eassumption. }
    assert (VR : amem_rng (V_A F) SA_V_SIZE) by (unfold actx_okA in OK; tauto).
    assert (VI : AddrAS.img_hi <= V_A F) by (unfold actx_okA in OK; tauto).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HW : ASpKitSA.win_vs G (ac_s1 F-8) (flagW44 F)).
    { unfold ASpKitSA.win_vs,flagW44. apply Forall_cons; [left; cbn [fst snd]; change (V_A G) with (V_A F); unfold SA_V_SIZE; lia|].
      apply Forall_cons; [left; cbn [fst snd]; change (V_A G) with (V_A F); unfold SA_V_SIZE; lia|].
      apply Forall_cons; [right; cbn [fst snd]; change (ac_sp G) with (ac_sp F); unfold SA_DS_FRAME in ESP; lia|constructor]. }
    assert (HA : ASpKitSA.win_amem (flagW44 F)).
    { eapply ASpKitSA.win_vs_amem; [exact HW|exact VR|unfold HIGHMEM_LO, ARM_STACK_A, SA_DS_FRAME in *; lia|change (ac_sp F <= 2^47); lia]. }
    assert (WA : warmA G (flagW44 F) []) by (eapply ASpCloseSA.warmA_of_vsSA; [exact HW|change (ac_lo F + 4096 <= ac_s1 F-8); unfold ARM_STACK_A, SA_DS_FRAME in *; lia]).
    assert (DIIMG : forall A n, A+n <= AddrAS.img_hi -> disjoint_from (flagW44 F) A n).
    { intros A n U. eapply ASpKitSA.disjoint_from_vs; [exact HW|left; change (A+n <= V_A F); lia|left; unfold SA_DS_FRAME,ARM_STACK_A,SA_V_SIZE in *; lia]. }
    assert (REAL : disjoint_from (flagW44 F) (ac_s1 F) 224).
    { unfold flagW44; cbn [disjoint_from fst snd]. unfold ARM_STACK_A,SA_DS_FRAME,SA_V_SIZE in *. lia. }
    assert (FAKE : disjoint_from (flagW44 F) FB 864).
    { destruct (ArmFrameKitSA.arm_fb_apartSA librep hp AI F FB R d s m c LA LBL err OK MO) as (_ & AP).
      pose proof (ABase.ablk_lin _ _ BK) as (_ & _ & FBT & _). change (FB+1024 <= ATOP) in FBT.
      eapply ASpKitSA.disjoint_from_vs; [exact HW|change (FB+864 <= V_A F \/ V_A F+SA_V_SIZE <= FB); lia|left; unfold ARM_STACK_A,SA_DS_FRAME in *; lia]. }
    assert (SH : disjoint_from (flagW44 F) (shadow_of FB) 108).
    { pose proof (ABase.ablk_lin _ _ BK) as (_ & FB0 & _ & FB47). change (FB+1024+8 <= 2^47) in FB47.
      eapply ASpKitSA.disjoint_from_band; [exact HA| |]; rewrite ShzArithA.shadow_of_div;
        pose proof (ShzArithA.div8_bounds FB); unfold SHB,HIGHMEM_LO; lia. }
    assert (STx : stk psegsAS mx (ac_lo F) (ac_sp F)).
    { assert (SP : ac_lo F <= ac_s1 F <= ac_sp F) by (unfold ARM_STACK_A,SA_DS_FRAME in *; lia).
      eapply stk_merge; [exact ST| |exact SP]. eapply ASpPresSA.stk_munchA; [exact (proj2 (stk_split psegsAS m _ _ _ ST0 SP))|exact MU|exact WM|].
      replace (ac_sp F - ac_s1 F) with 224 by (unfold SA_DS_FRAME in ESP; lia); exact REAL. }
    assert (SOx : stdout_file mx (psa_so s)).
    { eapply ASpPresSA.stdout_file_munchA; [exact SO|exact MU|apply DIIMG|apply DIIMG]; vm_compute; congruence. }
    assert (SZx : stk_shz0 psegsAS mx (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. eapply ASpKitSA.shz0_munch_band; [exact SZ|exact MU|exact HA| | |]; unfold ARM_STACK_A in *; lia. }
    assert (SCx : scratch_okA mx dx LA).
    { eapply ASpKitSA.scratch_okA_munchD; [exact SCR|exact ET|exact MU|apply DIIMG; vm_compute; congruence ..|].
      intros b Hb. assert (IN : In b (ac_lb G ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; auto).
      pose proof (A_minvA.V_apart_blk AI G 0 R s LA LBL m HP SITE b IN) as AP.
      pose proof (A_minvA.blkA_range AI (ac_L G) R (psa_m s) G LA LBL m b HP IN) as (_ & _ & BT).
      eapply ASpKitSA.disjoint_from_vs; [exact HW|exact AP|left; unfold ARM_STACK_A,SA_DS_FRAME in *; lia]. }
    assert (OUT : forall x, 0 <= x < ABase.AIMG_HI -> outside (flagW44 F) x).
    { intros x HX. eapply ASpPresSA.disjoint_outside'; [apply (DIIMG 0 AddrAS.img_hi); lia|change (0<=x<AddrAS.img_hi) in HX; lia]. }
    assert (GZX : forall i g, (i<16)%N -> h_p (nthN i (d_h dx) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps dx) g).
    { rewrite EH, (ArmKitPA.mf_stepsA _ _ _ MFx). unfold A_minvA.MemInvAo in MO. tauto. }
    destruct (ArmFrameKitSA.arm_close_warm_imgSA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
      F FB R d dx s s m mx (flagW44 F) [] c cx LA LBL err lo mid sv OK BK MO NS DF DK MU WM WA
      ltac:(intros iv []) REAL FAKE SH MI STx SOx eq_refl SZx SCx V RELx WFx CA CH EA EH ET EB EP EC ES EN OUT GZX)
      as (MCx & DFx & DKx & PRx).
    split.
    - split; [exact FK|]. split; [exact (conj FP (conj MCx (conj (ex_intro _ lo (ex_intro _ mid DFx)) DKx)))|].
      split; [eapply ASpPresSA.presFA_trans; eassumption|]. split.
      + split; [exact AR|]. split; [exact GR|]. split.
        * change 0 with (0+0). eapply ArmKitPA.mf_transA; [exact MF|exact MFx|lia|lia].
        * apply ArmKitSimSA.flagDA_dinv; [exact DI|lia].
      + split; [now rewrite EH|]. eapply keep_handle44; eassumption.
    - split; [|exact (conj BY LEN)]. eapply ASpPresSA.bytes_at_munchD; [exact BA|exact MU|].
      apply DIIMG. unfold to_bytes. rewrite length_map.
      assert (B : AddrAS.d_sc_io+32768 <= AddrAS.img_hi) by (vm_compute; congruence). lia.
  Qed.
End Close.
