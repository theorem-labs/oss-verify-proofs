(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require WriteCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ItemWriteCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipFwrite Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrItemChoiceAU DriverAstrItemFinishAU DriverAstrItemFlagAU DriverAstrItemGzipSiteAU DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrDeflateNewSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ItemInputPostsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ItemGetAU ItemStageAU DriverAstrItemChoiceAU DriverAstrItemFlagAU ItemWalkFrontAU DriverAstrItemGzipSiteAU DriverAstrItemFinishAU DriverAstrDeflateNewSpillAU GzipErrorResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteCallAU GzipPrintShadowAU.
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
  Variable compress:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PinnedGzipCloseAU.compress RESV.
  Variable initialize:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PinnedGzipCloseAU.initialize RESV.
  Variable errors:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipErrorResultAU.either_allocation RESV.
  Hypothesis Z45S:zstepS 45%N=GzPutArmsS.op_gz_fwrite (amallocD RESV) afreeD psa_so set_so_psa
    (@ZArmsD.stageD PStateA aptrA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io.
  Theorem arm : arm_stmtSAUx RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA 45%N.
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
    try (replace ((28 <=? 45)%N) with true by reflexivity).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind RNG _ (fun d0 : DS => (d_t d0, d0)));
      [intros s0; reflexivity|].
    cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (FS ltac:(lia))).
    rewrite Z45S. unfold GzPutArmsS.op_gz_fwrite.
    rewrite ItemWalkReadAU.entry.
    assert (CTX : ctx53 RESV F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    assert (S0 : st53 librep hp AI F FB RNG d s m sv).
    { destruct MI as (c0 & MC0). exists c0. exact (conj FPA (conj MC0 (conj (ex_intro _ lo (ex_intro _ mid DF)) DK))). }
    assert (RM0 : room53 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
    eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemGetAU.get RESV librep hp AI HGET0 LR_KINDS F FB RNG d s m sv a0 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) fc);
        [exact CTX|exact S0|exact RM0|exact FRM|].
      exists ra,t0,t1,t2,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,FR. reflexivity. }
    cbv beta. intros w d2 s2 R2 ms2 PO2. cbn [fst snd] in PO2.
    destruct PO2 as (pv & fc2 & m2 & c2 & RT2 & FC2 & C2).
    eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemStageAU.stage RESV librep hp AI STAGE_IO44 F FB RNG d m sv w pv R2 d2 s2 m2 c2);
        [exact CTX|exact C2|exact FC2|exact RT2]. }
    cbv beta. intros bs d3 s3 R3 ms3 PO3. cbn [fst snd] in PO3.
    destruct PO3 as (fc3 & m3 & c3 & RT3 & FC3 & C3 & IO3).
    eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (DriverAstrItemChoiceAU.choice RESV F FB RNG d m sv w pv R3 d3 s3 m3 c3 bs);[exact CTX|exact C3|exact IO3|exact FC3|exact RT3]. }
    cbv beta. intros choice d4 s4 R4 ms4 PO4. cbn [fst snd] in PO4.
    destruct PO4 as (b & fc4 & m4 & c4 & RT4 & FC4 & C4 & IO4 & BR & ECHO).
    eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (DriverAstrItemFlagAU.flag RESV F FB RNG d m sv w pv R4 d4 s4 m4 c4 bs b);[exact CTX|exact C4|exact IO4|exact BR|exact FC4|exact RT4]. }
    cbv beta. intros ov d5 s5 R5 ms5 PO5. cbn [fst snd] in PO5. cbv zeta. rewrite ECHO.
    destruct PO5 as (fc5 & m5 & c5 & RT5 & FC5 & (FK & ST & PR & RM & DH & HD) & IO).
    set (sz:=b mod 17) in *. set (n:=Z.of_nat (length bs)) in *. set (ni:=if sz=?0 then n else n/sz) in *.
    assert (SR:0<=sz<17) by (unfold sz;apply Z.mod_pos_bound;lia).
    assert (NR:0<=n<=32768) by (pose proof (proj2 (proj2 IO));unfold n;lia).
    assert (IR:0<=ni<=32768). { unfold ni. destruct (Z.eqb_spec sz 0);[exact NR|].
      split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]. }
    assert (BF:0<=Z.b2z ov<=1) by (destruct ov;cbn;lia).
    destruct RT5 as (ra5 & t05 & t15 & t25 & a15 & a25 & a35 & a45 & a55 & a65 & a75 & t35 & t45 & t55 & t65 & FR5 & ->).
    destruct w as [[slot e]|].
    2: { change (pv=0) in HD. subst pv. cbn [GzPutArmsS.gz_of].
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run R5 _ (fun dx:DS=>(DSL_SKIP,dx)));[intros;reflexivity|].
      unfold arm_regsSAU. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkFrontAU.count _ R5 n sz);[lia|exact SR|].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkFrontAU.branch _ R5 0);[lia|intros _|intros NN;lia].
      apply ExecF.evtF_done. eapply (post53 librep hp AI F FB RNG R5 d d5 s5 m m5 sv _ _ DSL_SKIP 0);
        [exact FK|exists c5;exact ST|exact FC5|unfold DSL_SKIP;lia|exact PR|exact RM|lia]. }
    destruct HD as (g & HE & EE & HK & SLOT). cbn [GzPutArmsS.gz_of];rewrite HE. cbv beta iota zeta.
    pose proof ST as (FP5 & MC5 & _). pose proof SLOT as (PV & SL & HG & PW).
    pose proof (sa44_gz_room d d5 RM DH) as GR5. pose proof (proj2 GR5 _ _ SL HG) as RUN.
    pose proof CTX as (OK & SP & BK0 & NS & RSV0).
    assert (DE:DriverAstrDeflateNewSpillAU.ctx F FB sv) by exact (conj OK (conj SP (conj BK0 NS))).
    destruct (DriverAstrDeflateNewSpillAU.cell F FB R5 d5 s5 m5 c5 sv 88 DE ST ltac:(lia)) as (SB & SA & MI5 & WR & RG & _).
    destruct (DriverAstrDeflateNewSpillAU.store F FB R5 d5 s5 m5 c5 sv 88 (wz (V_A F)) DE ST ltac:(lia)) as (STx & PRx & VMx & MUx & WMx).
    set (mx:=write_to_mem m5 (wa (ac_s1 F+88)) (le8 (wz (V_A F)))) in *.
    assert (IOx:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A44_io.IO44 F R5 mx bs).
    { destruct IO as (BT & BB & BL). split;[|exact (conj BB BL)]. eapply ASpPresSAU.bytes_at_munchD;[exact BT|exact MUx|].
      unfold to_bytes;rewrite length_map;cbn [disjoint_from fst snd].
      assert (D:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_io+32768<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi) by (vm_compute;congruence).
      assert (V:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi<=V_A F) by (unfold actx_okA in OK;tauto).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.v_belowA F (actx_okA_site F OK)) as VL. pose proof OK as (_ & _ & DEP & _).
      unfold ARM_STACK_A,SAU_DS_FRAME,SAU_V_SIZE in *. intuition lia. }
    pose proof (ASpPresSAU.presFA_trans AI _ _ _ _ _ PR PRx) as PRE.
    assert (KIT:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact XK|exact PRE|].
      destruct STx as (_ & INVX & _).
      destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) INVX) as (la & lb & err & MO);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto. }
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. unfold arm_regsSAU.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkFrontAU.count _ R5 n sz);[lia|exact SR|]. fold ni. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkFrontAU.branch _ R5 pv);[lia|intros;exfalso;lia|intros PNZ].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkFrontAU.save;[exact SB|exact SA|exact MI5|exact WR|exact RG|]. fold mx.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWalkFrontAU.write _ R5 FB pv (Z.b2z ov) sz ni);[exact BF|]. apply ExecF.evtF_done.
    eapply ASpKitTDSAU.implMDA_bindDA.
    { eapply (DriverAstrItemGzipSiteAU.run RESV
        (GzipFwrite.Combined.lift RESV (ItemWriteCallAU.call RESV (WriteCombined.verified RESV compress initialize) errors)) F FB R5 d d5 s5 mx c5 sv bs slot e g pv sz ni);[exact CTX|exact STx|exact IOx|exact RM|exact SLOT|exact HK|exact EE|exact RUN|exact VMx|exact SR|reflexivity|
        destruct ov;reflexivity|destruct ov;reflexivity|exact KIT|exact FC5]. }
    cbv beta. intros [r g'] d6 s6' R6 ms6 W. cbn [fst snd] in W.
    destruct W as (FK6 & fc6 & m6 & RT6 & FC6 & RC & PR6 & ST6 & RM6 & SL6 & VM6 & STORE).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind R6 _ (fun dx:DS=>(tt,sd_h dx (set_nthN slot (d_h dx)
      {|h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|}))));[intros;reflexivity|]. cbn [fst snd]. rewrite STORE.
    eapply (DriverAstrItemFinishAU.finish RESV gr gz_defrep gz_infrep LR_GZ53 LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF NOTE
       F FB RNG R6 d _ s6' m m6 c5 sv slot g' pv sz ni ov r fc6 (wz SHB) ms6 8);
        [exact CTX|exact F64|exact ST6|exact SL6|exact RM6|lia|exact FC6|exact SR|exact IR|exact RC|
         eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact FK|exact FK6]|eapply ASpPresSAU.presFA_trans;[exact PRE|exact PR6]|exact VM6|exact RT6].
  Qed.
End Core44.
