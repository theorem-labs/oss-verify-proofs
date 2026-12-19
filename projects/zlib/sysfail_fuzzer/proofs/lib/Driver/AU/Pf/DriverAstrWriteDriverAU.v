(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPublic Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWriteCallAU DriverAstrWriteFileAU DriverAstrWriteFlagAU DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require LiteralDataAU LiteralNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzqS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU SAU_A53_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_io SAU_A44_branch SAU_A44_front_hget SAU_A44_front_stage DriverAstrWriteFlagAU DriverAstrWriteCallAU DriverAstrWriteFileAU SAU_A44_finish.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A44_write_defs SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LawsGlueA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU DispatchSAU stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk DslZlibDSA GzBoundS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU LibRepFullA LocPin0InstSAU LocPin0SAU PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepA DriverRuntimeKitA DriverDispatchA SAU_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA StdioFilesA ArmStmtSAU.
Section Core44.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  #[local] Abbreviation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
  #[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation gz_defrep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA.
  #[local] Abbreviation gz_infrep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.
  #[local] Abbreviation gr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA.
  #[local] Abbreviation exit_kitA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
  Hypothesis LR_GZ53 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A53_slot.slot_rep53_law librep gr gz_defrep gz_infrep.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Hypothesis HGET0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.hget0_siteSAU.hget0_siteSAU_stmt librep hp AI.
  Hypothesis LR_KINDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LawsGlueA.LR_KINDS_lawA librep hp.
  Hypothesis STAGE_IO44 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.stage_siteSA_stmt.stage_siteSA_io_stmt librep hp AI.
  Hypothesis NOTE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LiteralNoteAU.note_site_literal librep hp AI.
  Hypothesis GZWRITE44 : GzipPublic.Spec.contract (GzipPublic.Combined.image RESV).
  Hypothesis LR_BLOCKS44 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A44_write_defs.write_blocks44 librep.
  Local Lemma READ_WANT44 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A44_write_pre.write_rwant44 gr.
  Proof.
    intros m L p g [INV _] _ _. destruct (GzReadM.gz_rhinv_want g INV) as [[_ HW] _].
    change (2*GzStateS.gz_want g <= 536805376). lia.
  Qed.
  Hypothesis ACI_DSLC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A44_write_pre.write_aci44 AI.
  Hypothesis Z44S : zstepS 44%N = GzWriteArmS.op_gz_write (amallocD RESV) afreeD psa_so set_so_psa
    (@ZArmsD.stageD PStateA aptrA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io.

  Theorem sa44_armx : arm_stmtSAUx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 44%N.
  Proof.
    unfold arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
      AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM FS GZR XK.
    assert (F64:FB mod 64=0) by (destruct MI as (c & MC);exact (FrameAlignment.AU.arm_frame_aligned librep hp F FB RNG d s m c MC)).
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.dtD_step
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_stepS.
    cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    try (replace ((28 <=? 44)%N) with true by reflexivity).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind RNG _ (fun d0 : DS => (d_t d0, d0)));
      [intros s0; reflexivity|].
    cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (FS ltac:(lia))).
    rewrite Z44S. unfold GzWriteArmS.op_gz_write.
    rewrite sa44_entry_arm.
    assert (CTX : ctx53 RESV F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    assert (S0 : st53 librep hp AI F FB RNG d s m sv).
    { destruct MI as (c0 & MC0). exists c0. exact (conj FPA (conj MC0 (conj (ex_intro _ lo (ex_intro _ mid DF)) DK))). }
    assert (RM0 : room53 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
    eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (sa44_get RESV librep hp AI HGET0 LR_KINDS F FB RNG d s m sv a0 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) fc);
        [exact CTX|exact S0|exact RM0|exact FRM|].
      exists ra,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,FR. reflexivity. }
    cbv beta. intros w d2 s2 R2 ms2 PO2. cbn [fst snd] in PO2.
    destruct PO2 as (pv & fc2 & m2 & c2 & RT2 & FC2 & C2).
    eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (sa44_bytes RESV librep hp AI STAGE_IO44 F FB RNG d m sv w pv R2 d2 s2 m2 c2);
        [exact CTX|exact C2|exact FC2|exact RT2]. }
    cbv beta. intros bs d3 s3 R3 ms3 PO3. cbn [fst snd] in PO3.
    destruct PO3 as (fc3 & m3 & c3 & RT3 & FC3 & C3 & IO3).
    eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (DriverAstrWriteFlagAU.sa44_sent RESV F FB RNG d m sv w pv R3 d3 s3 m3 c3 bs);
        [exact CTX|exact C3|exact IO3|exact FC3|exact RT3]. }
    cbv beta. intros sent d4 s4 R4 ms4 PO4. cbn [fst snd] in PO4.
    destruct PO4 as (fc4 & m4 & c4 & RT4 & FC4 & (FK4 & ST4 & PR4 & RM4 & DH4 & H4) & IO4).
    set (n := zlength bs) in *.
    assert (NR : 0 <= n <= 2^15) by (pose proof (proj2 (proj2 IO4)); unfold n,zlength; lia).
    assert (BF : 0 <= Z.b2z sent <= 1) by (destruct sent; cbn; lia).
    destruct w as [[slot e]|].
    2: { change (pv = 0) in H4. subst pv. cbn [GzWriteArmS.gzw_of].
         eapply (sa44_skip RESV librep hp AI F FB RNG R4 d d4 s4 m m4 c4 sv n (Z.b2z sent) fc4);
           [exact CTX|exact ST4|exact RM4|exact FC4|exact FK4|exact PR4|exact NR|exact BF|exact RT4]. }
    destruct H4 as (g & HE & EE & HK & SLOT). cbn [GzWriteArmS.gzw_of]; rewrite HE. cbv beta iota zeta.
    pose proof ST4 as (FP4 & MC4 & _). pose proof (proj1 SLOT) as PV.
    pose proof (sa44_gz_room d d4 RM4 DH4) as GR4.
    assert (RUN4 : GzBoundS.gz_runU (d_steps d4-1) g).
    { destruct SLOT as (_ & SI & PG & _). exact (proj2 GR4 slot g SI PG). }
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC4) as (LA & LBL & err & MO).
    assert (KIT0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m4).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact XK|exact PR4|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto. }
    pose proof (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ KIT0)) as PIN.
    pose proof MO as (_ & _ & _ & _ & _ & HEAP4 & _).
    assert (RUNTIME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallInstSAU.gzc_rt_cellsA m4).
    { 
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto. }
    assert (PE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA R4 m4) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_s0kit.pfx_of_penv R4 m4 (proj1 PE) (proj2 PE))) as PREFIX.
    destruct RT4 as (ra4 & v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & FR4 & ->).
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024)) in BK. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BK) as (_ & FB0 & _ & FB1).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU. eapply (sa44_flag _ R4 FB pv (Z.b2z sent) n);
      [lia|lia|lia|exact BF|exact NR|intros; exfalso; lia|].
    intros PNZ. apply ExecF.evtF_done. eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (DriverAstrWriteCallAU.sa44_write_call RESV GZWRITE44 LR_GZ53 LR_BLOCKS44 ACI_DSLC READ_WANT44
        F FB R4 d d4 s4 m4 c4 LA LBL err sv slot g pv bs sent);
        [exact CTX|exact FP4|exact MO|exact RM4|exact SLOT|exact RUN4|exact IO4|exact (proj2 KIT0)|exact PREFIX|exact PIN|exact RUNTIME|exact FC4]. }
    cbv beta. intros [r g'] d5 s5 R5 ms5 WP. cbn [fst snd] in WP.
    destruct (DriverAstrWriteFileAU.sa44_refile RESV LR_GZ53
      F FB RNG R4 d d4 s4 m m4 c4 sv LA LBL err slot e g pv n sent s9 (wz SHB) (wz (V_A F)) r g' d5 s5 R5 ms5
      CTX ST4 MO RM4 GR4 EE HK SLOT FK4 PR4 WP)
      as (m5 & fc5 & RT5 & FC5 & ST5 & RM5 & SLOT5 & RR & FK5 & PR5).
    set (d6 := SAU_A44_store.slot_store44 d5 slot e g') in *.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind R5 _ (fun dx : DS => (tt, sd_h dx (set_nthN slot (d_h dx)
      {|h_kind:=K_GZ; h_p:=Some (ZO_gz g'); h_n:=h_n e|})))); [intros; reflexivity|].
    cbn [fst snd].
    eapply (sa44_finish RESV librep hp AI gr gz_defrep gz_infrep LR_GZ53 LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF NOTE
      F FB RNG R5 d d6 s5 m m5 c4 sv slot g' pv n sent r fc5 s9 (wz SHB) (wz (V_A F)) ms5 8);
      [exact CTX|exact F64|exact ST5|exact SLOT5|exact RM5|lia|exact FC5|exact NR|exact RR|exact FK5|exact PR5|exact RT5].
  Qed.
End Core44.
