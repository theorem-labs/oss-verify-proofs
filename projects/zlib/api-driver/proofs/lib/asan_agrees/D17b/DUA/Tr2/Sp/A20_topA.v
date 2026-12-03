(*                      (row A_A20;    ): the r2 text, from           's e11 base of         D17b/DUA/Sp/A20_topA.v: THE
   TOP at r2's ArmStmtA.arm_stmtA 20 (its register file arm_regsA: the op word in s4, fixed by the statement's premise
   s4 = wz 20, s5 free, s6 .. s11 fixed; the clamp post A_tr_closeA.arm_clampQA without the 11-15 s10 binder), composed
   of my r2 A20_topZA (the head, to A_tr_20A.A20_ZS), A20_topCA (the call) and A20_topTA (the tail), the inlined
   report_ihdr by my r2 A20_rihA. The concrete library's laws are A_libfullA's (11-15: re-exported by A8_tailA); MSGS
   is at MsgsTopA.msgs_lawA (         's r2 MsgsTopA         ;            ).
   Everything else as the 11-15 text. *)
(*                   (            's lane): ARM 20 [inf_push] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in
   target_run): THE TOP, at the contract's statement `arm_stmtA .. 20` word for word. UNREAD. Nothing is called proved.
   THE COMPOSITION (      's A10_topA form): A_tr_closeA.implMDA_bindDA splits the arm's action at the clamp entry
   (target_run + 0x58e8); the walk to it is my three texts: A20_topZA.arm20_headA (the entry to A20_K3: want_inf, the
   scratch test, stage_bytes, the three inlined reads; the SKIP exit closed there), A20_topCA.p20o_callA (the
   cursors, inflate, the re-file, hd_get / hd_put_sync and the hstore: to inflate's return), A20_topTA.p20o_tailA (the
   notes, the report, the counters, the message, the inlined report_ihdr, keep, the clears: to the clamp entry); the
   close is A_tr_closeA.arm_clampQ_closeA (the accounting).
   Section hypotheses: the arm-family equation, the shadow law and the image ranges, the sites not yet proved in the
   Orig world (want_inf, stage_bytes, inflate, the re-file after it, the notes, the report, the message, keep), the
   image facts (the flushes table, inflate's and crc32's tables, the hook's cells, the message texts, the frame laws),
   r2: arm 20's inlined report_ihdr is NO LONGER a hypothesis: my A20_rihA.rih20o proves my A20_rihT statement from
   the same note and report sites, taken here at the concrete representation.
   Every proof is closed; nothing is assumed beyond the named Section hypotheses. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameShA FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_infwStmt A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit Callee6a FrameA Segs6a FrameOccA DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_nsiteSo A_rsiteSo A_notemsgS A_kcurS RelroLawsA A_zallocA A_hsiteS A_hsiteA A_nsiteS A_rsiteS ArmFrameA A_copyTA A_libfullA ArmKit25A A_ksiteA A_refileIS A_refileIPS A_wisiteS A_stageSo ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A_ipushMA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA ASegKitA A_tr_tailA A_tr_closeA ASpKitS ASpPres A_tr_20A A20_rihT A20_rihA A20_topZA A20_topCA A20_topTA MsgsTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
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
Local Notation wz z := (Z_to_bv 64 z).

Section InfPush20A.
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
  #[local] Abbreviation hp := LibRepA.hpA.
  (* the concrete representation's frame / VM laws (A_libfullA's; 11-15: re-exported by A8_tailA) *)
  #[local] Abbreviation LR_FRAMEc := A_libfullA.lr_frame_full.
  #[local] Abbreviation LR_VM := A_libfullA.lr_vm_full.

  (** the arm family has op_inf_push at index 20: THE SAME MODEL as the patched arm's *)
  Hypothesis Z20 : zstepD 20%N = ZArmsGen.op_inf_push (amallocD RESV) afreeD psa_so set_so_psa.
  (** the shadow law and the image ranges the closes and the calls read *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the head's sites: want_inf, stage_bytes *)
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB hp AI glob_shzA.
  (** the call's: the hook's cells, inflate(), the slot's re-file after it, the tables a call reads *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis INFW : A_infwStmt.inflate_stmtA AI RESV.
  Hypothesis REFILE_P : A_refileIPS.refile_infPA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA hp AI
                          glob_shzA.
  Hypothesis GS_FL20 : forall m, glob_shzA m -> shz psegs m A_tr_20A.A_FLUSHES20 20.
  Hypothesis GS_INF : forall m, glob_shzA m ->
    shz0 psegs m A_infwStmt.INF_LENFIX_A 2048 /\ shz0 psegs m A_infwStmt.INF_DISTFIX_A 128
    /\ shz psegs m A_infwStmt.INF_ORDER_A 38.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis GS_IT : forall m, glob_shzA m ->
    shz psegs m AddrA.d_inflate_table__lbase 62 /\ shz psegs m AddrA.d_inflate_table__lext 62 /\ shz0 psegs m AddrA.d_inflate_table__dbase 64 /\ shz0 psegs m AddrA.d_inflate_table__dext 64.
  (** the tail's: the notes, the report, the message, keep; the inlined report_ihdr; the message texts; FrameShA *)
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis RSITE : A_rsiteSo.report_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis MSITE : A_notemsgS.note_msg_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis KCUR : A_kcurS.keep_cur_infA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis MSGB_A : forall m msg p, mem_inv psegs m -> 10 <= msg <= 27 -> In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.MsgA.msgA_addrs msg) ->
    0 < p /\ (shz psegs m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m p (zlength (ZApiMisc.zmsg msg) + 1) ->
              A_notemsgS.msg_strA m p (ZApiMisc.zmsg msg)).
  Hypothesis MSGS : MsgsTopA.msgs_lawA glob_shzA.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.

  (** THE STATEMENT: the contract's arm_stmtA at k = 20 *)
  Theorem arm20_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 20%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP MCx FSV AF AK DI RP BOK BLE BSK NB0 ARS -> -> -> FRM.
    pose proof RP as [ROOM PLP].
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 20%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A)
                 s0)).
    2: { intros a d' s' RNG' ms' HQ.
         eapply (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF);
           [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ]. }
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 20%N d) with (zstepD 20%N d).
    (* ==== the head: the entry to A20_K3 (A20_topZA.arm20_headA) ==== *)
    eapply (@A20_topZA.arm20_headA rc RESV zstepD ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA hp AI
              glob_shzA Z20 LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF WSITE STAGE
              F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m);
      [ exact AOK | exact ESP | exact FP | exact MCx | exact FSV | exact AF | exact AK | exact DI | exact RP | exact ARS
      | exact FRM | ].
    intros RNG1 RNG3 d1 d3 s1 mZ m3 c1 c3 LA LBL errv slot hn z ist pv inb b0 b1 bb LA0 p1 p2 p3 p4 A1 A2 A3 A4 FR3 fc3
           y1 y6 y7 y10 y13 y14 y16 y17 y28 y29 y30 y31
           FP1 FP3 PRZ AKZ MF1 DI1 AX SLT NTH PWSL PVR HNR ELA INL INB BYI B0R B1R BBR FC3 MVH.
    pose proof AX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF3 & _).
    assert (MFA1 : mfA 1 d d1) by exact (A_libfullA.mfA_of_mf8 1 d d1 MF1).
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (AL3 : d_alloc_n d3 + 1 < 2^31).
    { pose proof (mfa_alloc_n _ _ _ MF3). pose proof (mfa_alloc_n _ _ _ MFA1).
      unfold ARM_TICKS_MAX in RM2. lia. }
    assert (ELA' : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2 + 16 - 16, 16400); (p1, A1 + 16 - 16, 8208)]).
    { replace (A2 + 16 - 16) with A2 by lia. replace (A1 + 16 - 16) with A1 by lia. exact ELA. }
    (* the two later pieces name the arm's stack pointer ac_sp F - 704 *)
    assert (ES1 : ac_s1 F = ac_sp F - 704) by (unfold A_TRF_SIZE in ESP; lia).
    rewrite ES1 in AX. rewrite ES1.
    (* ==== the call: A20_K3 to inflate's return (A20_topCA.p20o_callA) ==== *)
    eapply (@A20_topCA.p20o_callA rc AI glob_shzA RESV GS_FRAME ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC
              ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG HCI INFW REFILE_P GS_FL20 GS_INF GS_CK GS_IT
              F RNG RNG3 mZ d1 d1 LA LBL (pws c1) 0 d3 s1 m3 c3 errv slot hn z ist pv inb b0 b1 bb (A1 + 16) (A2 + 16)
              LA0 p1 p2 p3 p4 A3 A4 T X sn st h2 fsv FR3 fc3
              y1 y6 y7 s0 y10 y13 y14 y16 y17 s2 s3 (wz (Z.of_N 20%N)) (wz (shadow_of (ac_fr F))) (wz 2)
              (wz (V_A F + 576)) (wz (V_A F + 192)) y28 y29 y30 y31 _);
      [ exact AOK | exact FP | fptr; [exact FP1| exact FP3] | exact FSV | exact AX | lia | exact ARS | exact AL3 | exact SLT
      | exact NTH | exact PWSL | exact HNR | exact ELA' | exact INL | exact INB | exact BYI | exact B0R | exact B1R
      | exact BBR | exact FC3 | ].
    intros ist' zr hd' d' s' RNG' m' NL t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' d4 cap fl
           FPc FC' MF0 AX' RCR CUR OUT ZCR ZOR OUTB.
    pose proof AX' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DI4 & _).
    assert (MFT : mfA (1 + 0 + 1) d d4).
    { eapply A8_axA.mfA_trans; [| exact MF0| lia| lia]. eapply A8_axA.mfA_trans; [exact MFA1| exact MF3| lia| lia]. }
    assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hn |}).
    { pose proof (vw_h_len _ (di_wf _ DI4)) as HL.
      unfold d4, A_refileIS.refile_iA in HL |- *. rewrite A_hsiteA.d_h_sd_hA in HL |- *.
      rewrite length_set_nthN in HL. apply A_hsiteA.nthN_set_nthN_sameA. lia. }
    destruct OUT as (junk & OUTc).
    (* ==== the tail: to the clamp entry (A20_topTA.p20o_tailA) ==== *)
    (* arm 20's inlined report_ihdr: my A20_rihA, at the concrete representation *)
    pose proof (@A20_rihA.rih20o rc LIB hp AI glob_shzA LR_FRAMEc LR_VM A_libfullA.lr_arena_full GS_FRAME ACI_FILE ACI_BUF
                  NSITE RSITE FHB FGEO) as RIH20.
    eapply (@A20_topTA.p20o_tailA rc AI glob_shzA RESV GS_FRAME ACI_FILE ACI_BUF NSITE RSITE MSITE KCUR RIH20 MSGB_A MSGS
              FHB F RNG RNG' m mZ d d1 d4 LA (NL ++ LBL) (pws c1) (0 + 1) (1 + 0 + 1) s' m' c3 errv slot hn ist ist'
              zr pv inb b0 b1 bb (A1 + 16) (A2 + 16) LA0 p1 p2 p3 p4 A3 A4 T X sn st h2 fsv s0
              (wz A_tr_20A.A20_RET_INF) t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' junk);
      [ exact AOK | exact ESP | exact FP | fptr; [fptr; [exact FP1| exact FP3]| exact FPc] | exact FSV | exact AX'
      | exact PRZ | exact AKZ | exact MFT | lia | exact ROOM | exact PLP | exact ARS | exact SLT | exact NTH4
      | exact PWSL | exact HNR | exact ELA' | exact RCR | exact CUR | exact OUTc | exact ZCR | exact ZOR | exact OUTB
      | exact INL | exact B0R | exact B1R | exact BBR | exact FC' ].
  Qed.

  Theorem arm20_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 20%N.
  Proof. apply arm_stmtAx_of. exact arm20_A. Qed.
  Theorem arm20_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 20%N.
  Proof. apply arm_stmtAxT_of. exact arm20_Ax. Qed.
End InfPush20A.
