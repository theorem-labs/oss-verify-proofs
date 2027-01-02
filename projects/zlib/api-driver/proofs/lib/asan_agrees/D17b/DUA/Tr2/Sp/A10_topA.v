(*                   (G2 piece 4, the ASan ORIGINAL image, dsl_step inlined in target_run): ARM 10's TOP
   (op_def_push):       's contract statement ArmStmtAS.arm_stmtAxTS at k = 10. UNREAD. SPECULATIVE until the
   delivered program's ASan image is known (the board         the driver is the issued program + patch 17).
   THE COMPOSITION: A_tr_closeA.implMDA_bindDA splits the arm's action at the clamp entry;
   the walk to it is three texts: A10_topZA.arm10_headA (the entry to A10_K3: want_def, the scratch, stage_bytes,
   the three inlined reads), A10_topCA.p10o_callA (the cursors, deflate, the re-file, the inlined dsl_hset: to the
   tail), A10_topTA.p10o_tailA (the notes, the report, the counters, the message, keep, the clears: to the clamp
   entry); the close is A_tr_closeA.arm_clampQ_closeA (the accounting).
   NO REFUSAL SITE: the original has no guard before deflate (driver patch 14 is not in the delivered program); the
   model's guard never fires on a represented stream (ZdNoGuardU.rdi_deflate_bad_false, cited in A10_topCA).
   Section hypotheses: the arm-family equation, the shadow law in the contract's form, the sites not yet proved in the
   Orig world (want_def, stage_bytes, the two re-files, deflate, the notes, the report, the message, keep), the image
   facts (the three shadow tables, the z_errmsg texts, the frame laws). *)
(*                           (row A_A10 OWNER,                     ;                   /        rulings): the r2 PORT of
          's             (                      , replay-free), after          's placed r2 twin A20_topA. Symbol plus
   offset only. CHANGED, and only where r2 forces it:
   - THE STATEMENTS (A20_topA's r2 form): arm10_A at r2's ArmStmtA.arm_stmtA 10 (its register file arm_regsA: the op
     word in s4, fixed by the premise s4 = wz 10, s5 free, s6 .. s11 fixed; the clamp post A_tr_closeA.arm_clampQA
     without the 11-15 s10 binder), arm10_Ax / arm10_AxT by ArmStmtA's two lifts, and        's defpush10_A
     (ArmStmtAS.arm_stmtAxTS 10, its statement unchanged) by ArmStmtAS.arm_stmtAxTS_of;
   - the concrete library's frame / VM laws are A_libfullA's (lr_frame_full / lr_vm_full, as A20_topA), no longer
     Section hypotheses;
   - the head is my r2 A10_topZA (s2 s3 s5 free at the entry), the call             's r2 A10_topCA          (its closed
     form:        's Section hypotheses), the tail             's r2 A10_topTA (no s10 binder, a4 free); the r2
     registers between them: at A10_K3 s2 / s5 free, s4 = 10, s7 = the frame's shadow,
     s8 = 2, s9 = V + 576, s11 = V + 192; at A10_T a1 = hn | 256 (topCA's continuation), ra = A10_RET_DEFL.
   Every other statement and proof step is        's. No admitted proof, no axiom, no parameter. *)
(* EDITION 2 (                         ,                  ; SUPERSEDES         ): r2's OP: Z10 names
   ZArmsGen.op_def_push_r2 (r2's z_stepD_all at 10), the head / call are A10_topZA / A10_topCA editions 2 at the r2
   model pieces (A10_modelA2). Nothing else changed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameShA FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit Callee6a FrameA Segs6a FrameOccA DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_notecntL A10_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_nsiteSo A_rsiteSo A_notemsgS A_kcurDS RelroLawsA A10_segA A_zallocA A_hsiteS A_hsiteA A_nsiteS A_rsiteS A_kcurS ArmFrameA A_copyTA A8_tailA A_libfullA ArmKit25A A_ksiteA A_refileA A_noteKeepA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA ASegKitA A_tr_tailA A_tr_closeA ASpKitS ASpPres AFrameWA A10_topCA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A_stageSo A_refileS A_refileOS A10_topZA A10_topTA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.

Section DefPush10A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  (* the concrete representation's frame / VM laws (A_libfullA's, as A20_topA) *)
  #[local] Abbreviation LR_FRAMEc := A_libfullA.lr_frame_full.
  #[local] Abbreviation LR_VM := A_libfullA.lr_vm_full.

  (** the arm-family equation, at the ASan allocator and stdout *)
  Hypothesis Z10 : zstepD 10%N = ZArmsGen.op_def_push_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the shadow law and the image ranges the closes and the calls read *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the head's sites: want_def, stage_bytes *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  (** the call's: the two re-files, deflate() at the dsl's hook kind, its heap / image premises, the flushes table *)
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA
                        AI glob_shzA.
  Hypothesis REFILEO : A_refileOS.refile_def_outA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA
                         LibRepA.hpA AI glob_shzA.
  Hypothesis DEFL : ZdDeflW4A.deflate_hkGA AI ZRepA.HKA_FA.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis GS_FL10 : forall m, glob_shzA m -> shz psegs m A10_segA.A_FLUSHES10 28.
  (** the tail's: the notes, the report, the message, keep; the z_errmsg texts; the result's switch table *)
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis RSITE : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis MSITE : A_notemsgS.note_msg_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KCUR : A_kcurDS.keep_cur_defA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  Hypothesis ZERRA : forall (m : mem) err p, mem_inv psegs m -> glob_shzA m -> -6 <= err <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
      (AddrA.d_z_errmsg + 8 * (2 - err)) 8 p ->
    0 < p mod 2^64 /\ A_notemsgS.msg_strA m (p mod 2^64) (ZApiMisc.zmsg (MSG_ERR err)).
  Hypothesis GS_SW10 : forall m, glob_shzA m -> shz psegs m A10_segA.A10_SWTAB 28.

  (** THE STATEMENT: the contract's arm_stmtA at k = 10 *)
  Theorem arm10_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB LibRepA.hpA AI glob_shzA 10%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP MCx FSV AF AK DI RP BOK BLE BSK NB0 ARS -> -> -> FRM.
    pose proof RP as [ROOM PLP].
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG 10%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A)
                 s0)).
    2: { intros a d' s' RNG' ms' HQ.
         eapply (A_tr_closeA.arm_clampQ_closeA LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF);
           [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ]. }
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 10%N d) with (zstepD 10%N d).
    (* ==== the head: the entry to A10_K3 (A10_topZA.arm10_headA) ==== *)
    eapply (@A10_topZA.arm10_headA rc RESV zstepD ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI
              glob_shzA exit_kitA Z10 LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF WSITE STAGE
              F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m);
      [ exact AOK | exact ESP | exact FP | exact MCx | exact FSV | exact AF | exact AK | exact DI | exact RP | exact ARS
      | exact FRM | ].
    intros RNG1 RNG3 d1 d3 s1 mZ m3 c1 c3 LA LBL errv slot hn z ds pv inb b0 b1 bb LA0 p1 p2 p3 p4 A1 A2 A3 A4 FR3 fc3
           y1 y5 y6 y7 y10 y13 y14 y16 y28 y29 y30 y31
           FP1 FP3 PRZ AKZ MF6 DI1 AX SLT NTH PWSL PVR HNR ELA INL INB BYI B0R B1R BBR FC3 MVH.
    pose proof AX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF3 & _).
    assert (MFA6 : mfA 6 d d1) by exact (A_libfullA.mfA_of_mf8 6 d d1 MF6).
    assert (PLP3 : 0 < zlength (d_prog d3)) by (rewrite (mfa_prog _ _ _ MF3), (mfa_prog _ _ _ MFA6); exact PLP).
    assert (ELA' : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2 + 16 - 16, 16400); (p1, A1 + 16 - 16, 8208)]).
    { replace (A2 + 16 - 16) with A2 by lia. replace (A1 + 16 - 16) with A1 by lia. exact ELA. }
    (* the two later pieces name the arm's stack pointer ac_sp F - 704 *)
    assert (ES1 : ac_s1 F = ac_sp F - 704) by (unfold A_TRF_SIZE in ESP; lia).
    rewrite ES1 in AX. rewrite ES1.
    (* ==== the call: A10_K3 to the tail (A10_topCA.p10o_callA) ==== *)
    eapply (@A10_topCA.p10o_callA rc AI glob_shzA RESV GS_FRAME ACI_FILE ACI_BUF REFILE REFILEO DEFL FHB FGEO GS_TT GS_CK
              GS_FL10
              F RNG RNG3 mZ d1 d1 LA LBL (pws c1) 0 d3 s1 m3 c3 errv slot hn z ds pv inb b0 b1 bb (A1 + 16) (A2 + 16)
              LA0 p1 p2 p3 p4 A3 A4 T X sn st h2 fsv FR3 fc3
              y1 y5 y6 y7 s0 y10 y13 y14 y16 s2 (wz (Z.of_N 10%N)) s5 (wz (shadow_of (ac_fr F))) (wz 2)
              (wz (V_A F + 576)) (wz (V_A F + 192)) y28 y29 y30 y31 _);
      [ exact AOK | exact FP | fptr; [exact FP1| exact FP3] | exact FSV | exact AX | lia | exact SLT | exact NTH
      | exact PWSL | exact HNR | exact ELA' | exact INL | exact INB | exact BYI | exact B0R | exact B1R | exact BBR
      | exact FC3 | exact PLP3 | ].
    intros ds' zr s' RNG' m' c' LA2' LBL' errv' LA0' p1' p2' p3' p4' A3' A4' t0' t1' t2' w10 w12 w13 w14 w15 w17
           t3' t4' t5' t6' FR' fc' junk d4 cap fl FPc FC' MF0 ELA2 AX' RCR CUR OUT ZCR ZOR OUTB.
    pose proof AX' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DI4 & _).
    assert (MFT : mfA (6 + 0 + 0) d d4).
    { eapply A8_axA.mfA_trans; [| exact MF0| lia| lia]. eapply A8_axA.mfA_trans; [exact MFA6| exact MF3| lia| lia]. }
    assert (NTH4 : nthN slot (d_h d4) h_empty
                   = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hn 256 |}).
    { pose proof (vw_h_len _ (di_wf _ DI4)) as HL.
      unfold d4, A_refileS.refile_dA in HL |- *. rewrite A_hsiteA.d_h_sd_hA in HL |- *.
      rewrite length_set_nthN in HL. apply A_hsiteA.nthN_set_nthN_sameA. lia. }
    (* ==== the tail: to the clamp entry (A10_topTA.p10o_tailA) ==== *)
    eapply (@A10_topTA.p10o_tailA rc AI glob_shzA RESV GS_FRAME ACI_FILE ACI_BUF NSITE RSITE MSITE KCUR ZERRA GS_SW10 FHB
              F RNG RNG' m mZ d d1 d4 LA2' LBL' (pws c1) 0 (6 + 0 + 0) s' m' c' errv' slot hn ds' zr pv inb b0 b1 bb
              (A1 + 16) (A2 + 16) LA0' p1' p2' p3' p4' A3' A4' T X sn st h2 fsv s0
              (wz A10_segA.A10_RET_DEFL) t0' t1' t2' w10 (wz (Z.lor hn 256)) w12 w13 w14 w15 w17 t3' t4' t5' t6' FR' fc'
              junk);
      [ exact AOK | exact ESP | exact FP | fptr; [fptr; [exact FP1| exact FP3]| exact FPc] | exact FSV | exact AX'
      | exact PRZ | exact AKZ | exact MFT | lia | exact ROOM | exact PLP | exact ARS | exact SLT | exact NTH4
      | exact PWSL | exact HNR | exact ELA2 | exact RCR | exact CUR | exact OUT | exact ZCR | exact ZOR | exact OUTB
      | exact INL | exact B0R | exact B1R | exact BBR | exact FC' ].
  Qed.

  Theorem arm10_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB LibRepA.hpA AI glob_shzA exit_kitA 10%N.
  Proof. apply arm_stmtAx_of. exact arm10_A. Qed.
  Theorem arm10_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB LibRepA.hpA AI glob_shzA exit_kitA 10%N.
  Proof. apply arm_stmtAxT_of. exact arm10_Ax. Qed.

  (**        's statement:       's ArmStmtAS.arm_stmtAxTS at k = 10 (the contract's arm_stmtAxT 10 plus the last
      premise `ac_sp F <= bv_unsigned s0`) *)
  Theorem defpush10_A :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB LibRepA.hpA AI glob_shzA exit_kitA 10%N.
  Proof. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS_of. exact arm10_AxT. Qed.
End DefPush10A.
