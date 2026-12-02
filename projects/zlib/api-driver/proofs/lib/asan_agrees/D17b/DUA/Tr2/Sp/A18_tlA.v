(*        (                ),            (G2, the ASan ORIGINAL image; arm 18 [inf_header], MINE). UNREAD. Nothing
   is called proved. DRAFT r2 (r1 + two disjointness sides; r0 was never laid: two needless [change] lines and one [clear] dropped).
   Orig/DUA/Sp/A18_tlA.v: ARM 18's TAIL AT THE ORIGINAL IMAGE: from the header's fill target_run + 0x57a0
   (A18_segA.A18_FILL), at       's phase invariant with the three buffers decided, to the arm's post at the clamp
   entry + 0x58e8: the gz_header's six fields (a18A_fill) ; the model's hd_new (A18_nhA.a18A_newheadA files the
   record over the grown arena) and ib_put ; inflateGetHeader (the whole call, ZI_GH) ; the model's hd_put (the
   record already filed) and the slot re-filed at the new header id (REFILE_H) ; the note's arguments (a18A_gh) and
   the note (NSITE_H at the header map) ; then (a18A_noted) rc != 0: DSL_LIBERR | rc = 0: dsl.c's ihdr record
   written (A18_nhA.lrx_ihdrA, A18_ihA.minvo_ihdrA), DSL_OK ; the op index and the shadow base back from the frame ;
   the clamp entry (A_tr_closeA.arm_clampQ_introA + A38_kitA.endR38).
   THE PATCHED TEXT'S LINES RESTATED OVER THE ORIGINAL's CODE:        's Orig/DUA/Sp/A_hdrX2A.h18A_tailA (l.160-839,
   9e93d08f): its model and representation steps are kept line for line (module paths: A8_tailA / A_hdrTA / A_hdrXA
   -> A8_nhA / A18_nhA / A18_ihA) ; its machine steps tr_H11A / tr_H12A / tr_H13A are       's a18A_fill / a18A_gh /
   a18A_noted ; its frame (dsl_step's 224 bytes and the fake frame F') is target_run's 704 bytes at sp = s1 (the
   frame's words 224 / 240 hold the name / the extra pointer, 496 the op index, 568 the out slot) ; its exit
   (A_copyTA.exit_frameA) is       's closing (Orig/DUA/Sp/A8_tlA l.513-524).
   Section hypotheses (a call statement, a site, an image range or a law of the representation; none about the
   arm's own state): GS_ACI, ACI_FILE, ACI_BUF, ACI_DSLC ; NEW_HEAD (ZtLawsA.LU_NEW_HEAD_A) ; ZI_GH
   (A_ighStmt.inflateGetHeader_stmtA) ; REFILE_H (A_refileIS.refile_infHA_stmt) ; NSITE_H (the note at a header map).
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": the six shadow checks of the header's fill (a18A_fill walks their
   report branches as not taken: the node's shadow bytes are zero). Nothing else.
   No watched word. *)
(*                     (row A_A18; r2 ASan pin         ):         D17b/DUA/Sp/A18_tlA through relabel_a1 + repath_a1
   (               ; one decimal, the 131072-byte stack span, is not an address) and                     (U_header ->
   A18_uhdrA + D17b.DU.Tr2.Sp.ZtLawsPfU; LibRepU -> D17b.DU.Tr2.LibRepP), then RE-LAID ON MY r2 WALK (A18_segA:
   a18A_fill / a18A_gh / a18A_noted / a18A_x), in the shape of          's placed r2 A8_tlA. [tail18A] is an r2
   RESTATEMENT (          's          ):
   - the frame premises ax_224 X = np / ax_240 X = ep / ax_496 X = 18 -> ax_168 X = np / ax_176 X = ep / ax_424 X = 18,
     plus ax_248 X = pv (r2 parks the stream pointer in the word 248; 11-15 kept it in s2);
   - the register file at A18_FILL is r2's: a4 em, a5 nm, a6 np, a7 cp, s3 ep, s4 the node, s5 SHB, s7 shadow_of fr,
     s8 cm, s9 V + 576, s10 V, s11 V + 192 (the last four as arm_regs8A fixes them at the clamp);
   - the post A_tr_closeA.arm_clampQA has no s10 (r2's).
   PROOF CHANGES: a18A_fill reads the stream from the word 248 (11-15: 512); a18A_noted reads 176 / 168 / 456 (11-15:
   240 / 224 / 512); on both exits a18A_x reloads the op index from the word 424 before the clamp entry (11-15's noted
   ended at the clamp); the note's format is r2's .str.59 (A18_segA.A_FMT59; 11-15 .str.60); layout38A's bound is
   unfolded (ARM_STACK_A) as A8_tlA does.      the inherited lias over the full context cut by `clear - <facts>`
   (89.9 -> 31.9 s u in total; the slowest sentence 2.1 s, an `eapply KA` with closed-term lias). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2 GzHeader InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiHdKept.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA ZtLawsA ZtLawsPfA LibRepFullA LuNewHeadA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_ighStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A18_uhdrA.   (*               helper for         U_header (                 ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require ZtLawsPfU.   (*           ib_lookup_update_same (placed) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require LibRepP.   (*                 , the UBSan-domain LibRepU ->       's r2 DU twin, as A_hdrKA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileIS A_nsiteS A_copyTA ArmKit25A ArmFrameA A_armexitA ShadowKitA RelroLawsA A8_tailA A_ksiteA ASegKitA AFrameWA ASpPres ASpKitS AFpZoneA A38_kitA A_tr_closeA A8_b1A A8_nhA A18_segA A18_nhA A18_ihA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A_hdrMA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hdrKA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepQ.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation zeros n := (repeat (Z_to_bv 8 0) n).
#[local] Abbreviation obuf_of := (fun (ok : bool) (n : N) => if ok then Some (repeatN n 0) else None).
#[local] Abbreviation cap_of := (fun (ok : bool) (n : N) => if ok then Z.of_N n else 0).
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation fpk_trans := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation rw_app := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.

(** target_run's out slot (the frame's word 568) *)
Lemma aframe_out18 : forall {rc : runConstT} F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
  rw_cells psegs m (ac_s1 F + 568) [C8 hv].
Proof.
  intros rc F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
  pose proof (proj1 (rw_app psegs m (ac_s1 F) (aflo_cells (ac_fr F) T X) ([C8 hv] ++ afhi_cells sn st h2 fsv)) H) as [_ H1].
  change (Z.of_nat (cells_size (aflo_cells (ac_fr F) T X))) with 568 in H1.
  exact (proj1 (proj1 (rw_app psegs m (ac_s1 F + 568) [C8 hv] (afhi_cells sn st h2 fsv)) H1)).
Qed.

Section Arm18TlA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation LR_ARENA := A8_tailA.lr_arena_full.
  #[local] Abbreviation AX8 := (ax8A LIB hp AI glob_shzA).
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis NEW_HEAD : ZtLawsA.LU_NEW_HEAD_A ZdRepA.srep_defA ZiRepA.srep_infA.
  Hypothesis ZI_GH : A_ighStmt.inflateGetHeader_stmtA AI.
  Hypothesis REFILE_H : A_refileIS.refile_infHA_stmt SD SI ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA.
  Hypothesis NSITE_H : forall HA, A_nsiteS.note_siteA_stmt (LibRepA.librepAH SD SI ZtRepA.trepA ZtRepA.tfpA HA) LibRepA.hpA AI glob_shzA.

  (** THE TAIL *)
  Lemma tail18A : forall (F : actxA) (RNG0 RNG : footprint) (m00 m0 : mem) (d00 d0 d2 : DS) (LA2 LBL : list ablk3)
      (ps : list Z) (T : atrsA) (X : ascrA) (sn st h2 : word) (fsv : list cell) (K : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (qe qn qc : list ablk3) (errv : word) (p : aptrA) (A : Z) (slot : N)
      (hn : Z) (z : zstrm) (ist : inflate_state) (pv KT : Z) (eok nok cok : bool) (em nm cm : N) (ep np cp : Z)
      (s0 : word) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x18 x22 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 -> fpk (ac_L F) RNG0 RNG ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) K d s m c
      (qc ++ qn ++ qe ++ [(p, A, 96)]) errv ->
    ax_168 X = np -> ax_176 X = ep -> ax_424 X = 18 -> ax_248 X = pv ->
    cells_size fsv = 104%nat -> (4 <= length LA2)%nat ->
    presFA AI F (winVA F) m00 m0 -> afkA F m0 ->
    mfA KT d00 d -> 0 <= KT -> 239 * (KT + 1) <= ARM_OUT_MAX -> arm_room d00 ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} ->
    nthN slot ps 0 = pv -> 0 <= hn < 2^64 ->
    rw_cells psegs m (A + 16) [CB 80 (zeros 80)] ->
    obufA qe (obuf_of eok em) ep m -> obufA qn (obuf_of nok nm) np m -> obufA qc (obuf_of cok cm) cp m ->
    (eok = true -> em <> 0%N) -> (nok = true -> nm <> 0%N) -> (cok = true -> cm <> 0%N) ->
    0 <= ep < 2^64 -> 0 <= np < 2^64 -> 0 <= cp < 2^64 ->
    (em <= 256)%N -> (nm <= 128)%N -> (cm <= 128)%N -> frm0 fc ->
    implMDA RNG (A_hdrMA.h18A_tailM slot hn z ist eok nok cok em nm cm d) s
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG0 18%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13
               (wz (Z.of_N em)) (wz (Z.of_N nm)) (wz np) (wz cp) x18 (wz ep) (wz A) (wz SHB) x22
               (wz (shadow_of (ac_fr F))) (wz (Z.of_N cm)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
               x28 x29 x30 x31)
          FR (wz A18_segA.A18_FILL) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m0 d00 d0 d2 LA2 LBL ps T X sn st h2 fsv K d s m c qe qn qc errv p A slot hn z ist pv KT
           eok nok cok em nm cm ep np cp s0 FR fc
           x1 x5 x6 x7 x10 x11 x12 x13 x18 x22 x28 x29 x30 x31
           AOK ESP FP FPLE AX E168 E176 E424 E248 FSV L4 PR00 AK0 MFT KT0 KTB ROOM SLT NTH PWSL HNR HC OE ON OC PE PN PC
           EPR NPR CPR EMB NMB CMB FC.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.   (* r2, as A8_tlA *)
    set (pre := qc ++ qn ++ qe ++ [(p, A, 96)]) in *.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    assert (FP2 : fpA F RNG)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG0 RNG RNG _ _ m AOKs HP FPLE FP).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FAKR2 & FV2 & FVS2 & FFR2 & FFRS2).
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (S0' : 0 <= ac_s1 F) by (clear - S1R; lia).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP2) as (RSo & RIMG).
    assert (INH : In (p, A, 96) pre)
      by (unfold pre; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    destruct (hdr_factsA AI F RNG s pre LA2 LBL m p A HP INH) as (HA16 & HTOP & H16 & HSH & HRNG & HRNGS & HSHZ).
    destruct (pre_infoA AI F RNG s pre LA2 LBL m p A 96 HP INH) as (BRH & R1H & R2H & SBH).
    pose proof BRH as (BKH & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKH.
    destruct (A8_b1A.hdr8_factsA AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps _ _ K d s m c _ errv p A AX INH AOK ESP)
      as (AMR & PS1 & VP & SHV & HR & HRS).
    assert (AFm : aframeA F T X (wz hn) sn st h2 fsv m) by exact FRM.
    assert (USP : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by (apply unsigned_lit; clear - S1R; lia).
    assert (EMZ : 0 <= Z.of_N em <= 256) by (clear - EMB; lia).
    assert (NMZ : 0 <= Z.of_N nm <= 128) by (clear - NMB; lia).
    assert (CMZ : 0 <= Z.of_N cm <= 128) by (clear - CMB; lia).
    (* ==== FILL: the six fields ; inflateGetHeader's entry (a18A_fill) ==== *)
    pose proof (A18_nhA.h18A_fill_preA m (A + 16) HC) as HC0.
    pose proof (proj1 (rw_app psegs m (A + 16) [CB 24 (zeros 24)] _) HC0) as [HCa HCr].
    change (Z.of_nat (cells_size [CB 24 (zeros 24)])) with 24 in HCr.
    replace (A + 16 + 24) with (A + 40) in HCr by lia.
    pose proof (proj1 (rw_app psegs m (A + 40)
                         [C8 (wz 0); CB 4 (zeros 4); C4 (wz 0); C8 (wz 0); C4 (wz 0); CB 4 (zeros 4); C8 (wz 0); C4 (wz 0)]
                         [CB 12 (zeros 12)]) HCr) as [HCm HCz].
    change (Z.of_nat (cells_size [C8 (wz 0); CB 4 (zeros 4); C4 (wz 0); C8 (wz 0); C4 (wz 0); CB 4 (zeros 4); C8 (wz 0);
                                  C4 (wz 0)])) with 44 in HCz.
    replace (A + 40 + 44) with (A + 84) in HCz by lia.
    (*          r2: a18A_fill reads the stream pointer from the frame's word 248 (ax_248 X = pv); 11-15 read 512 *)
    assert (C248 : rw_cells psegs m (ac_s1 F + 248) [C8 (wz pv)])
      by (rewrite <- E248; exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m 31%nat ltac:(lia) AFm)).
    apply im_prefix.
    eapply (A18_segA.a18A_fill FR fc (ac_s1 F) (V_A F) _ RNG m A (Z.of_N em) (Z.of_N nm) (Z.of_N cm) ep np cp (wz pv)
              (zeros 4) (zeros 4) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0));
      [ exact AMR | clear - EMZ; lia | clear - NMZ; lia | clear - CMZ; lia | exact EPR | exact NPR | exact CPR
      | exact S32 | exact S47 | exact PS1 | exact MI
      | exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AX INH 40 ltac:(lia))
      | exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AX INH 52 ltac:(lia))
      | exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AX INH 56 ltac:(lia))
      | exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AX INH 64 ltac:(lia))
      | exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AX INH 72 ltac:(lia))
      | exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AX INH 80 ltac:(lia))
      | exact C248 | exact HCm
      | exact (HRS 40 ltac:(lia)) | exact (HRS 52 ltac:(lia)) | exact (HRS 56 ltac:(lia)) | exact (HRS 64 ltac:(lia))
      | exact (HRS 72 ltac:(lia)) | exact (HRS 80 ltac:(lia)) | apply RSo; lia
      | exact (HR 40 44 ltac:(lia) ltac:(lia) ltac:(lia)) | ].
    intros m1 MU1 WM1 MI1 CN1.
    (* ---- the invariant at m1 (the header's fields in a new block; the frame untouched) ---- *)
    assert (AF1 : aframeA F T X (wz hn) sn st h2 fsv m1).
    { apply (AFrameWA.aframe_keepA F T X (wz hn) sn st h2 fsv [(A + 40, A + 84)] m m1 FSV AFm MU1 WM1).
      cbn [disjoint_from]. split; [right; clear - PS1; lia| exact I]. }
    assert (AX1 : AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) K d s m1 c
                    pre errv).
    { eapply (ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ _ K d s m m1 c pre errv _ [(A + 40, A + 84)]);
        [exact AX| exact AOKs| exact L4| exact MU1| exact WM1| exact MI1| | | exact AF1| reflexivity].
      - constructor; [right; left; reflexivity| constructor].
      - intros iv [<-|[]]. exists (p, A, 96). split; [exact INH|]. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    (* ---- the buffers: none, or one new block each; apart from the header block ---- *)
    assert (EPRE : pre = (qc ++ qn ++ qe) ++ [(p, A, 96)]) by (unfold pre; rewrite <- !app_assoc; reflexivity).
    assert (HPq : AHEAPa (ac_L F) RNG (psa_m s) (LBa F (((qc ++ qn ++ qe) ++ [(p, A, 96)]) ++ LA2) LBL) m)
      by (rewrite <- EPRE; exact HP).
    assert (SUBq : forall b, In b (qc ++ qn ++ qe) -> In b pre) by (intros b Hb; rewrite EPRE; apply in_or_app; left; exact Hb).
    assert (SUBE : forall b, In b qe -> In b (qc ++ qn ++ qe)) by (intros b Hb; apply in_or_app; right; apply in_or_app; right; exact Hb).
    assert (SUBN : forall b, In b qn -> In b (qc ++ qn ++ qe)) by (intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SUBC : forall b, In b qc -> In b (qc ++ qn ++ qe)) by (intros b Hb; apply in_or_app; left; exact Hb).
    assert (NK1 : nkeepA (qc ++ qn ++ qe) m m1).
    { apply (nkeep_munchA _ _ m m1 MU1 WM1). intros b Hb.
      destruct (pre_blkA AI F RNG s pre LA2 LBL m b AOKs HP (SUBq b Hb)) as (B0 & BT & _).
      pose proof (pre_last_neA AI F RNG s (qc ++ qn ++ qe) (p, A, 96) LA2 LBL m b HPq Hb) as NE.
      pose proof (pre_distinctA AI F RNG s pre LA2 LBL m b (p, A, 96) HP (SUBq b Hb) INH NE) as D.
      destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
      split; [lia|]. split; [lia|]. cbn [disjoint_from]. repeat split; lia. }
    assert (NZB : forall q (ok : bool) n a, (forall b, In b q -> In b pre) -> obufA q (obuf_of ok n) a m -> ok = true -> a <> 0).
    { intros q [|] n a SUB OB E; [| discriminate E].
      destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m q _ a HP AOKs SUB OB ltac:(discriminate))
        as (b & _ & _ & -> & _ & B0 & _). lia. }
    pose proof (A18_nhA.cap_if_obufA _ _ _ _ _ OE (NZB _ _ _ _ (fun b Hb => SUBq b (SUBE b Hb)) OE)) as CAPE.
    pose proof (A18_nhA.cap_if_obufA _ _ _ _ _ ON (NZB _ _ _ _ (fun b Hb => SUBq b (SUBN b Hb)) ON)) as CAPN.
    pose proof (A18_nhA.cap_if_obufA _ _ _ _ _ OC (NZB _ _ _ _ (fun b Hb => SUBq b (SUBC b Hb)) OC)) as CAPC.
    rewrite CAPE, CAPN, CAPC in CN1.
    assert (HC1 : rw_cells psegs m1 (A + 16)
                    [CB 24 (zeros 24); C8 (wz ep); CB 4 (zeros 4); C4 (wz (cap_of eok em)); C8 (wz np);
                     C4 (wz (cap_of nok nm)); CB 4 (zeros 4); C8 (wz cp); C4 (wz (cap_of cok cm)); CB 12 (zeros 12)]).
    { apply (proj2 (rw_app psegs m1 (A + 16) [CB 24 (zeros 24)] _)). split.
      - eapply rw_cells_transport; [exact HCa| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add].
        split; [left; lia| exact I].
      - change (Z.of_nat (cells_size [CB 24 (zeros 24)])) with 24. replace (A + 16 + 24) with (A + 40) by lia.
        apply (proj2 (rw_app psegs m1 (A + 40)
                        [C8 (wz ep); CB 4 (zeros 4); C4 (wz (cap_of eok em)); C8 (wz np); C4 (wz (cap_of nok nm));
                         CB 4 (zeros 4); C8 (wz cp); C4 (wz (cap_of cok cm))] [CB 12 (zeros 12)])).
        split; [exact CN1|].
        change (Z.of_nat (cells_size [C8 (wz ep); CB 4 (zeros 4); C4 (wz (cap_of eok em)); C8 (wz np);
                                      C4 (wz (cap_of nok nm)); CB 4 (zeros 4); C8 (wz cp); C4 (wz (cap_of cok cm))]))
          with 44.
        replace (A + 40 + 44) with (A + 84) by lia.
        eapply rw_cells_transport; [exact HCz| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add].
        split; [right; lia| exact I]. }
    pose proof (A18_nhA.h18A_fill_postA m1 (A + 16) ep (cap_of eok em) np (cap_of nok nm) cp (cap_of cok cm) HC1) as HC2.
    assert (OE1 : obufA qe (obuf_of eok em) ep m1) by (eapply A_hdrKA.obufA_nkeepA; [exact SUBE| exact NK1| exact OE]).
    assert (ON1 : obufA qn (obuf_of nok nm) np m1) by (eapply A_hdrKA.obufA_nkeepA; [exact SUBN| exact NK1| exact ON]).
    assert (OC1 : obufA qc (obuf_of cok cm) cp m1) by (eapply A_hdrKA.obufA_nkeepA; [exact SUBC| exact NK1| exact OC]).
    rewrite CAPE, CAPN, CAPC.
    apply evt_done.
    (* ==== the model: hd_new, the new record over the grown arena (a18A_newheadA) ==== *)
    unfold A_hdrMA.h18A_tailM. cbv zeta. rewrite A_hdrMA.h18A_gzh_eq.
    apply A8_nhA.implMDA_hd_newA.
    assert (BUFS1 : a8A_bufsA pre (p, A, 96) m1 (obuf_of eok em) (obuf_of nok nm) (obuf_of cok cm) ep np cp)
      by (exists qe, qn, qc; split; [reflexivity| auto]).
    destruct (A18_nhA.a18A_newheadA AI glob_shzA NEW_HEAD F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m1 c pre errv p A
                eok nok cok em nm cm ep np cp AX1 AOKs L4 BUFS1 HC2 EMB NMB CMB)
      as (HA' & HA'0 & HID0 & OBP1 & OBP2 & OBP3 & LXa & HD1 & NIH & NIB).
    set (gh := A_hdrMA.h18A_gzh eok nok cok em nm cm) in *.
    set (hid := zt_next_hid (d_t d)) in *.
    set (tn1 := snd (zt_new_head (d_t d) gh)) in *.
    (* ==== the model: ib_put, the driver's view of the new header ==== *)
    apply A_hdrKA.implMDA_ib_putA.
    change (d_t (sd_t d tn1)) with tn1.
    set (ibv := {| ib_extra := gzh_extra gh; ib_name := gzh_name gh; ib_comm := gzh_comment gh |}) in *.
    set (tn2 := zt_set_ibufs tn1 (ib_update (zt_ibufs tn1) hid ibv)) in *.
    set (D2 := sd_t (sd_t d tn1) tn2) in *.
    pose proof LR2 as (HA2 & LX2).
    pose proof LX2 as (_ & (_ & SL2) & _ & _ & _ & _ & H16d & _ & _ & ZI2 & _).
    pose proof ZI2 as ((HF2 & N12) & IB2' & DG2 & IH2 & IV2 & _).
    assert (NIB1 : ~ In hid (map fst (zt_ibufs tn1))) by exact NIB.
    assert (HG1 : hd_lookup (zt_heads tn1) hid = gh) by (rewrite HD1; apply A8_nhA.hd_lookup_snocA; exact NIH).
    pose proof LXa as (_ & (TR1 & _) & _ & _ & _ & _ & _ & _ & _ & ZI1 & _).
    assert (IHN : zt_ihdr tn1 <> hid).
    { change (zt_ihdr tn1) with (zt_ihdr (d_t d)). rewrite ET. intros E.
      destruct (Z.eq_dec (zt_ihdr (d_t d2)) 0) as [E0|NE0]; [rewrite E0 in E; lia|].
      apply NIB. rewrite ET. rewrite <- E. apply IV2. exact NE0. }
    assert (TR2 : ZtRepA.trepA m1 tn2 (pre ++ LA2) HA').
    { apply (ZtLawsPfA.trepA_ibuf_put_ok m1 tn1 (pre ++ LA2) HA' hid ibv TR1 HID0 IHN). cbv zeta. rewrite HG1.
      unfold ibv. cbn [ib_extra ib_name ib_comm].
      split; [intros l X0; exact X0|]. split; [intros l X0; exact X0|]. split; [intros l X0; exact X0|].
      split; [intros X0; exact X0|]. split; [intros X0; exact X0| intros X0; exact X0]. }
    assert (ZID2 : ZtInvU.ztinv D2).
    { apply A_hdrKA.ztinvA_ibuf_put; [exact ZI1| rewrite HD1, map_app, in_app_iff; right; left; reflexivity|].
      intros e0 z0 ds0 Hin0 Hp0 E0. change (d_h (sd_t d tn1)) with (d_h d) in Hin0. rewrite EH in Hin0.
      destruct (DG2 e0 z0 ds0 Hin0 Hp0) as [G0|[Gin _]]; [rewrite E0 in G0; subst hid; lia|].
      apply NIH. rewrite <- E0. rewrite ET. exact Gin. }
    assert (LXb : LIBX m1 D2 (pws c) (pre ++ LA2) LBL HA').
    { apply (A18_nhA.lrx_tA m1 (sd_t d tn1) (pws c) (pre ++ LA2) LBL HA' tn2); [rewrite PWS; exact LXa| exact TR2| | exact ZID2].
      apply (A18_nhA.tfp_ibuf_put_freshA tn1 (pre ++ LA2) HA' hid gh ibv NIB1 HG1); reflexivity. }
    (* ---- inflateGetHeader's model ---- *)
    destruct (InflateApi2.inflateGetHeader_m ist hid gh) as [[st' rcv] gh'] eqn:EGH. cbv beta iota.
    pose proof (A18_uhdrA.igh_facts _ _ _ _ _ _ EGH) as (_ & GHE & RCV & RHID & RST).
    assert (GH' : gh' = gh) by (destruct GHE as [->| ->]; [reflexivity| unfold gh, A_hdrMA.h18A_gzh; reflexivity]).
    subst gh'.
    (* ---- the call's premises: the invariant at m1, the stream's block (in the old arena), its representation ---- *)
    pose proof AX1 as (MO1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & HP1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK1 & _ & RT1 & SZS1 & _).
    fold (LBa F (pre ++ LA2) LBL) in HP1.
    destruct (hdr_factsA AI F RNG s pre LA2 LBL m1 p A HP1 INH) as (_ & _ & _ & _ & _ & _ & HSHZ1).
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NTH2 : nth (N.to_nat slot) (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |})
      by (rewrite <- nthN_nth; exact NTH).
    assert (PWS2 : nth (N.to_nat slot) ps 0 = pv) by (rewrite <- nthN_nth; exact PWSL).
    pose proof (SL2 (N.to_nat slot) SLT') as SR2. rewrite NTH2, PWS2 in SR2.
    destruct SR2 as (_ & _ & ((blk2 & Hblk2 & Epv & Hsz2) & _)).
    apply LuNewHeadA.pay_arena_InLA in Hblk2.
    assert (Hblk2L : In blk2 (ac_lb F ++ (pre ++ LA2) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; exact Hblk2).
    pose proof LXb as (_ & (_ & SLb) & _).
    pose proof (SLb (N.to_nat slot) SLT') as SRb.
    change (d_h D2) with (d_h d) in SRb. rewrite EH, NTH2, PWS, PWS2 in SRb.
    destruct SRb as (_ & _ & (_ & SRI)).
    change (d_blocks D2) with (d_blocks d) in SRI.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HC2 14 _ _ eq_refl) as DONE1.
    cbn [firstn A18_nhA.h18A_hcells cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in DONE1.
    destruct blk2 as [[p2 A2] k2]. unfold ab3_addr, ab3_size in Epv, Hsz2. cbn [fst snd] in Epv, Hsz2.
    pose proof (A8_nhA.pre_old_apartA AI F RNG s pre LA2 LBL m1 (p, A, 96) (p2, A2, k2) HP1 INH Hblk2) as DSH.
    unfold ab3_addr, ab3_size in DSH. cbn [fst snd] in DSH.
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m1 p2 A2 k2 pv 112 HP1 (In_LBa_l _ _ _ _ Hblk2L)
                ltac:(clear - Epv Hsz2; lia) ltac:(clear - Epv Hsz2; lia) ltac:(clear; lia))
      as (_ & _ & RPV & WPV).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m1 _ HP1 Hblk2L) as (BK2 & _ & BT2).
    unfold ab3_addr, ab3_size in BK2, BT2. cbn [fst snd] in BK2, BT2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK2.
    assert (PV0 : 0 <= pv) by (clear - BK2 Epv; lia).
    (* ==== inflateGetHeader(pv, hb) ==== *)
    apply im_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (ZI_GH (ac_L F) RNG s (ac_lb F ++ (pre ++ LA2) ++ LBL) (ac_fk F) (LibRepA.bmapA (d_blocks d) LBL) HA' m1)
        with (lo := ac_lo F) (pv := pv) (hp := A + 16) (hid := hid) (z := z) (ist := ist) (h := gh) (dn := wz 0).
      all: try rewrite USP.
      - exact HP1.
      - exact MI1.
      - exact RT1.
      - destruct (stk_split psegs m1 (ac_lo F) (ac_s1 F) (ac_sp F) STK1
                    ltac:(unfold ARM_STACK_A in *; clear - ALS ESPn; lia)) as [STL1 _].
        exact STL1.
      - exact ALO.
      - clear - ALO AL AH S1R. unfold HIGHMEM_LO. lia.
      - clear - ALS ESPn. unfold ARM_STACK_A, A_ighStmt.IGH_STACK_A in *. lia.
      - clear - TOP ESPn. lia.
      - clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - unfold stk_shz0 in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - 131072) 131072);
          [| | | | | exact SZS1]; clear - ALO ALS AL AH AB47 AAB ESPn; unfold ARM_STACK_A, A_ighStmt.IGH_STACK_A in *; lia.
      - reflexivity.
      - vm_compute. reflexivity.
      - exact FC.
      - exact SRI.
      - intros b blk E. apply in_or_app; right. apply in_or_app; right.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In; exact E.
      - exists (p2, A2, k2). split; [exact Hblk2L|]. unfold ab3_addr, ab3_size. cbn [fst snd]. clear - Epv Hsz2; lia.
      - left. clear - BT2 Epv Hsz2 ALO AL. lia.
      - lia.
      - exact HA'0.
      - lia.
      - exact DONE1.
      - exact (HSHZ1 72 ltac:(lia)).
      - unfold amem_rng, HIGHMEM_LO, SHB in *. lia.
      - lia.
      - left. clear - HTOP ALO ALS AL AH ESPn S1R. unfold ARM_STACK_A, A_ighStmt.IGH_STACK_A in *. lia.
      - exists (p, A, 96). split; [apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact INH|].
        unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - intros a Ha. split.
        + unfold LibRepA.fp_strmA. clear - Ha DSH Epv Hsz2; lia.
        + intros (b & blk & Hb & HL & Ra). pose proof (LibRepAP.bmapA_In _ _ _ _ HL) as Hblk.
          pose proof (A8_nhA.pre_lbl_apartA AI F RNG s pre LA2 LBL m1 (p, A, 96) blk HP1 INH Hblk) as D3.
          destruct blk as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *. clear - D3 Ra Ha. lia.
      - exact FSTK2.
      - exact FSTKS2.
      - exact FIMG2.
      - exact FIMGS2.
      - exact RPV.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPV.
        rewrite (nshz_val pv 112 PV0 ltac:(lia)).
        eapply rng_sub; [exact WPV| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
            shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV0; Z.div_mod_to_equations; lia.
      - intros a (b & blk & Hb & HL & Ra). pose proof (LibRepAP.bmapA_In _ _ _ _ HL) as Hblk.
        assert (HblkL : In blk (ac_lb F ++ (pre ++ LA2) ++ LBL))
          by (apply in_or_app; right; apply in_or_app; right; exact Hblk).
        destruct blk as [[pb Ab] kb]. unfold ab3_addr, ab3_size in Ra. cbn [fst snd] in Ra.
        destruct (A_ksiteA.blk_factsK AI _ _ _ _ m1 pb Ab kb a 1 HP1 (In_LBa_l _ _ _ _ HblkL) ltac:(clear - Ra; lia)
                    ltac:(clear - Ra; lia) ltac:(clear; lia)) as (_ & _ & RA & WS).
        split; [exact RA|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WS.
        eapply rng_sub; [exact WS| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
            shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by (clear; lia); change (2 ^ 3) with 8; clear - Ra;
          Z.div_mod_to_equations; lia.
      - exact (HRNG 72 4 ltac:(lia) ltac:(lia) ltac:(lia)).
      - exact (HRNGS 72 ltac:(lia)). }
    intros ms2 PO. unfold A_ighStmt.igh_postA in PO. rewrite EGH in PO.
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FC2 & HP2
                    & MI2 & RT2 & ST2 & SZ2 & KEEP2 & RCR & SRI2 & IBL2 & DOK & DERR).
    rewrite USP in ST2, SZ2, KEEP2.
    (* ---- what the call kept: every client address of the arm outside the stream and the done field ---- *)
    assert (KP2 : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F (pre ++ LA2) LBL) (ac_s1 F) a ->
                  ~ (A_refileIS.strm_XIA (LibRepA.bmapA (d_blocks d) LBL) pv ist a \/ A_refileIS.hdone_XA (A + 16) a) ->
                  m2 (Mem.wa a) = m1 (Mem.wa a)
                  /\ (wview psegs m1 (Mem.wa a) <> None -> wview psegs m2 (Mem.wa a) <> None)).
    { intros a Ra Hc NX. apply KEEP2; [exact Ra| exact Hc|].
      intros [X0|[X0|X0]]; apply NX; [left; left; exact X0| left; right; exact X0| right; exact X0]. }
    (* ---- the invariant at D2 (the tables changed, nothing else) ---- *)
    pose proof MO1 as (V1 & REL1 & WF1 & CH1 & SCR1 & HP1' & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1
                       & SPC1 & MI1' & STK1' & AUX1 & RT1' & SZS1' & SW1 & SZV1 & GS1 & VH1 & PEN1).
    assert (WFD2 : vm_wf D2) by (destruct WF1; constructor; assumption).
    assert (MOD2 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG D2 s m1 c (pre ++ LA2) LBL errv).
    { split; [exact V1|]. split; [exact REL1|]. split; [exact WFD2|]. split; [exact CH1|]. split; [exact SCR1|].
      split; [exact HP1'|]. split; [exists HA'; exact LXb|]. split; [exact AEF1|]. split; [exact SO1|].
      split; [exact PAY1|]. split; [exact CFG1|]. split; [exact IB11|]. split; [exact IB21|]. split; [exact IB31|].
      split; [exact ERR1|]. split; [exact SPC1|]. split; [exact MI1'|]. split; [exact STK1'|]. split; [exact AUX1|].
      split; [exact RT1'|]. split; [exact SZS1'|]. split; [exact SW1|]. split; [exact SZV1|]. split; [exact GS1|].
      split; [exact VH1| exact PEN1]. }
    pose proof AX1 as (_ & _ & _ & _ & PR01 & _ & _ & _ & _ & _ & DI1 & _).
    assert (DID2 : dinv D2).
    { destruct DI1 as [DW DL DA DH0 DB DIDS]. constructor; [exact WFD2| exact DL| exact DA| exact DH0| exact DB| exact DIDS]. }
    (* ---- the slot's new entry agrees with the table: the header id is hid on Z_OK, else unchanged ---- *)
    pose proof (A_copyTA.ztinv_slotA d2 (N.to_nat slot) ZI2 ltac:(rewrite H16d; lia)) as OK2.
    rewrite NTH2 in OK2. unfold LibRepA.zt_slot_okA in OK2. cbn [h_p] in OK2. destruct OK2 as (HD2 & CAR2).
    assert (HFG : ZiHdKept.hfit gh).
    { unfold gh, A_hdrMA.h18A_gzh, ZiHdKept.hfit, ZiHdKept.bfit.
      cbn [gzh_extra gzh_extra_max gzh_name gzh_name_max gzh_comment gzh_comm_max].
      split; [| split]; [destruct eok| destruct nok| destruct cok]; try exact I;
        rewrite repeatN_repeat, repeat_length; [pose proof (PE eq_refl)| pose proof (PN eq_refl)| pose proof (PC eq_refl)]; lia. }
    assert (ZOK : LibRepA.zt_slot_okA (d_t D2) {| h_kind := K_INF; h_p := Some (ZO_inf z st'); h_n := hn |}).
    { unfold LibRepA.zt_slot_okA. cbn [h_p]. change (d_t D2) with tn2. split.
      - destruct (Z.eq_dec rcv Z_OK) as [OK|NOK].
        + rewrite (RHID OK). right. split.
          * unfold tn2. cbn [zt_ibufs zt_set_ibufs]. apply DU.Tr2.LibRepP.zi_ib_update_key.
          * change (zt_heads tn2) with (zt_heads tn1). rewrite HG1. exact HFG.
        + rewrite (RST NOK). destruct HD2 as [Z0|(Gv & GF)]; [left; exact Z0| right].
          assert (NEH : is_head ist <> hid) by (intros E; apply NIB; rewrite ET, <- E; exact Gv).
          split.
          * unfold tn2. cbn [zt_ibufs zt_set_ibufs]. apply DU.Tr2.LibRepP.zi_ib_update_keys_in.
            change (zt_ibufs tn1) with (zt_ibufs (d_t d)). rewrite ET. exact Gv.
          * change (zt_heads tn2) with (zt_heads tn1). rewrite HD1, LuNewHeadA.hd_lookup_snoc_otherLA by exact NEH.
            rewrite ET. exact GF.
      - destruct (Z.eq_dec rcv Z_OK) as [OK|NOK];
          [ exact (LibRepA.cars_step _ _ (InflateCarrier.car_getheader _ _ _ _ _ _ EGH)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.igetheader_carq _ _ _ _ _ _ EGH)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.igetheader_carw _ _ _ _ _ _ EGH) CAR2)
          | rewrite (RST NOK); exact CAR2]. }
    (* ----           at m2: dsl.c's statics, client image data outside the call's footprint ---- *)
    assert (KA : forall A0 cs, A_DSLC_LO <= A0 -> A0 + Z.of_nat (cells_size cs) <= A_DSLC_HI -> rw_cells psegs m1 A0 cs ->
                   rw_cells psegs m2 A0 cs).
    { intros A0 cs L1 L2 RC. eapply LibRepAP.rw_cells_keepA; [exact RC|]. intros x Rx Hx.
      apply KP2; [exact Rx| |].
      - right; left. destruct ACI_DSLC as (iv & I1 & I2 & I3). exists iv. split; [exact I1| clear - I2 I3 L1 L2 Hx; lia].
      - intros [[X0|X0]|X0].
        + unfold LibRepA.fp_strmA in X0. unfold A_DSLC_HI in *. clear - X0 L2 Hx BK2 Epv. lia.
        + destruct X0 as (b & blk & Hb & HL & Rb). pose proof (LibRepAP.bmapA_In _ _ _ _ HL) as Hblk.
          assert (HblkL : In blk (ac_lb F ++ (pre ++ LA2) ++ LBL))
            by (apply in_or_app; right; apply in_or_app; right; exact Hblk).
          pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m1 _ HP1 HblkL) as (BKb & _ & _).
          destruct blk as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, A_DSLC_HI in *. clear - BKb Rb Hx L2. lia.
        + unfold A_refileIS.hdone_XA in X0. assert (AH0 : AddrA.img_hi <= A) by (clear - BKH; unfold HIGHMEM_LO in BKH; lia).
          unfold A_DSLC_HI in L2. clear - X0 L2 Hx AH0. lia. }
    assert (AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 D2).
    { destruct AEF1 as (Q1 & Q2 & Q3 & (rest & LRr & Q4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply KA; [unfold A_DSLC_LO; lia| cbn [cells_size csize Nat.add]; unfold A_DSLC_HI; lia| exact Q1].
      - eapply KA; [unfold A_DSLC_LO; lia| cbn [cells_size csize Nat.add]; unfold A_DSLC_HI; lia| exact Q2].
      - eapply KA; [unfold A_DSLC_LO; lia| cbn [cells_size csize Nat.add]; unfold A_DSLC_HI; lia| exact Q3].
      - exists rest. split; [exact LRr|].
        eapply KA; [unfold A_DSLC_LO; lia| cbn [cells_size csize Nat.add]; unfold A_DSLC_HI; lia| exact Q4]. }
    assert (DONE2 : rw_cells psegs m2 (A + 16 + 72) [C4 (wz 0)]).
    { destruct (Z.eq_dec rcv Z_OK) as [OK|NOK]; [exact (DOK OK)| exact (proj2 (DERR NOK))]. }
    (* ==== the slot re-filed at the new header id ==== *)
    destruct (REFILE_H F RNG D2 s m1 m2 c (pre ++ LA2) LBL errv HA' slot z z ist st' hn pv (ac_s1 F) (A + 16) (wz 0)
                AOKs MOD2 LXb DID2 SLT ltac:(change (d_h D2) with (d_h d); rewrite EH; exact NTH)
                ltac:(rewrite PWS; exact PWSL) ltac:(unfold ARM_STACK_A in *; clear - ALS ESPn; lia)
                ltac:(clear - ESPn; lia) KP2 DONE1 DONE2
                ltac:(clear - BKH; unfold HIGHMEM_LO in BKH; lia)
                HP2 AEF2 MI2 RT2 ST2 SRI2 IBL2 ZOK)
      as (MO3 & PR3 & DI3 & LX3).
    set (D3 := A_refileIS.refile_iA D2 slot z st' hn) in *.
    (* ---- the frame rode through the call (client stack at or above sp) ---- *)
    pose proof AX1 as (_ & _ & FSZ1 & _).
    assert (AF2 : aframeA F T X (wz hn) sn st h2 fsv m2).
    { unfold aframeA. eapply LibRepAP.rw_cells_keepA; [exact AF1|]. intros x Rx Hx. rewrite FSZ1 in Hx.
      apply KP2; [exact Rx| left; clear - Hx AAB AB47; lia|].
      intros [[X0|X0]|X0].
      - unfold LibRepA.fp_strmA in X0. unfold ARM_STACK_A in *. clear - X0 Hx BT2 Epv Hsz2 ALO ALS AL ESPn. lia.
      - destruct X0 as (b & blk & Hb & HL & Rb). pose proof (LibRepAP.bmapA_In _ _ _ _ HL) as Hblk.
        assert (HblkL : In blk (ac_lb F ++ (pre ++ LA2) ++ LBL))
          by (apply in_or_app; right; apply in_or_app; right; exact Hblk).
        pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m1 _ HP1 HblkL) as (_ & _ & BTb).
        destruct blk as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
        unfold ARM_STACK_A in *. clear - Rb BTb Hx ALO ALS AL ESPn. lia.
      - unfold A_refileIS.hdone_XA in X0. unfold ARM_STACK_A in *. clear - X0 Hx HTOP ALO ALS AL ESPn. lia. }
    pose proof (aframe_out18 F T X (wz hn) sn st h2 fsv m2 AF2) as C568.
    (* ==== a18A_gh: s2 = rc ; the note's arguments ; dsl_note ==== *)
    assert (CRE : 0 <= cap_of eok em < 2^31) by (destruct eok; lia).
    assert (CRN : 0 <= cap_of nok nm < 2^31) by (destruct nok; lia).
    assert (CRC : 0 <= cap_of cok cm < 2^31) by (destruct cok; lia).
    eapply (A18_segA.a18A_gh FR2 fc2 (ac_s1 F) (V_A F) _ RNG m2 hn (cap_of eok em) (cap_of nok nm) (cap_of cok cm) (wz rcv));
      [ exact HNR | exact CRE | exact CRN | exact CRC | exact MI2 | exact C568 | exact S0' | exact S47 | apply RSo; lia | ].
    apply evt_done.
    (* ==== the model: hd_put (the record already filed: the table is unchanged), hstore (the re-filed slot) ==== *)
    apply A_hdrKA.implMDA_hd_putA.
    assert (HPE : sd_t D2 (zt_set_heads (d_t D2) (hd_update (zt_heads (d_t D2)) hid gh)) = D2).
    { change (d_t D2) with tn2.
      assert (E1 : hd_update (zt_heads tn2) hid gh = zt_heads tn2)
        by (change (zt_heads tn2) with (zt_heads tn1); rewrite HD1; apply A_hdrKA.hd_update_snoc_sameA; exact NIH).
      rewrite E1, A_hdrKA.zt_set_heads_idA. unfold D2. destruct d; reflexivity. }
    rewrite HPE.
    unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind.
    change (sd_h D2 (set_nthN slot (d_h D2) {| h_kind := K_INF; h_p := Some (ZO_inf z st'); h_n := hn |})) with D3.
    (* ==== the note ==== *)
    set (line := A18_uhdrA.header_line (WB_OF hn) (cap_of eok em) (cap_of nok nm) (cap_of cok cm) rcv).
    change (DslBytes.s "inf_header wb=" ++ sdecZ (WB_OF hn) ++ DslBytes.s " emax=" ++ udecZ (cap_of eok em)
            ++ DslBytes.s " nmax=" ++ udecZ (cap_of nok nm) ++ DslBytes.s " cmax=" ++ udecZ (cap_of cok cm)
            ++ DslBytes.s " rc=" ++ sdecZ rcv ++ nl) with line.
    apply A_hsiteA.implMDA_bindD_cps.
    assert (WBR : -2^31 <= WB_OF hn < 2^31).
    { unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hn (2^8) ltac:(lia)). lia. }
    assert (RCR' : -2^31 <= rcv < 2^31) by (destruct RCV as [-> | ->]; unfold Z_OK, Z_STREAM_ERROR; lia).
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (OB3 : d_out_bytes D3 + 239 < 2^63).
    { change (d_out_bytes D3) with (d_out_bytes d). pose proof (mfa_out_bytes _ _ _ MFT) as X0.
      clear - X0 KTB KT0 RM1 RM2 RM3. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    assert (MC3 : MemInvAc (LibRepA.librepAH SD SI ZtRepA.trepA ZtRepA.tfpA HA') LibRepA.hpA AI glob_shzA F RNG D3 s m2 c).
    { apply (proj2 (MemInvAc_iff _ LibRepA.hpA AI glob_shzA F RNG D3 s m2 c)). exists (pre ++ LA2), LBL, errv.
      pose proof MO3 as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & _ & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15 & Y16 & Y17 & Y18 & Y19
                         & Y20 & Y21 & Y22 & Y23 & Y24 & Y25 & Y26).
      split; [exact Y1|]. split; [exact Y2|]. split; [exact Y3|]. split; [exact Y4|]. split; [exact Y5|].
      split; [exact Y6|]. split; [exact LX3|]. split; [exact Y8|]. split; [exact Y9|]. split; [exact Y10|].
      split; [exact Y11|]. split; [exact Y12|]. split; [exact Y13|]. split; [exact Y14|]. split; [exact Y15|].
      split; [exact Y16|]. split; [exact Y17|]. split; [exact Y18|]. split; [exact Y19|]. split; [exact Y20|].
      split; [exact Y21|]. split; [exact Y22|]. split; [exact Y23|]. split; [exact Y24|]. split; [exact Y25| exact Y26]. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE_H HA' F RNG D3 s m2 c ZF_inf_header_wb line
                [PA_i (WB_OF hn); PA_u (cap_of eok em); PA_u (cap_of nok nm); PA_u (cap_of cok cm); PA_i rcv]
                A18_segA.A_FMT59 (ac_s1 F) []).   (* r2: the format is .str.59 (11-15 .str.60) *)
      - exact AOKs.
      - exact FP2.
      - exact MC3.
      - exact SMF0.
      - exact SMF3.
      - clear - ALS ESPn. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - unfold zlength. cbn [length Z.of_nat]. clear - ESPn. lia.
      - clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [lia| split; [cbn [length Z.of_nat]; lia| intros i Hi; cbn [length] in Hi; lia]].
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA app].
        split; [apply A8_tailA.arg_iA; [exact WBR| reflexivity]|].
        split; [apply A8_tailA.arg_uA; lia|]. split; [apply A8_tailA.arg_uA; lia|]. split; [apply A8_tailA.arg_uA; lia|].
        split; [apply A8_tailA.arg_iA; [exact RCR'| reflexivity]| exact I].
      - unfold line, A18_uhdrA.header_line, nl. apply A18_uhdrA.zline_inf_header; [exact WBR| lia| lia| lia| exact RCR'].
      - vm_compute. reflexivity.
      - exact (A18_uhdrA.header_line_len _ _ _ _ _).
      - exact (A18_uhdrA.header_line_bytes _ _ _ _ _).
      - exact OB3.
      - exact FC2. }
    cbv beta. intros [u d4] sN RNG4 ms4 (FPLE4 & PO4).
    destruct PO4 as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FR4 & fc4 & m4 & ->
                     & FC4 & ED4 & MC4 & PR34 & MU34 & WM34 & KP34).
    cbn [snd] in ED4. subst d4. cbn [fst snd].
    set (D4 := A_nsiteS.vnote_dA true line D3) in *.
    destruct (proj1 (MemInvAc_iff _ _ AI glob_shzA F RNG4 D4 sN m4 _) MC4) as (LA4 & LBL4 & errv4 & MO4H).
    pose proof MO4H as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LX4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4
                        & SPC4 & MI4 & STK4 & AUX4 & RT4 & SZS4 & SW4 & SZV4 & GS4 & VH4 & PEN4).
    fold (LBa F LA4 LBL4) in HP4.
    match type of V4 with VAT _ _ _ ?cc => set (c4 := cc) in * end.
    assert (MO4 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG4 D4 sN m4 c4 LA4 LBL4 errv4).
    { split; [exact V4|]. split; [exact REL4|]. split; [exact WF4|]. split; [exact CH4|]. split; [exact SCR4|].
      split; [exact HP4|]. split; [exists HA'; exact LX4|]. split; [exact AEF4|]. split; [exact SO4|].
      split; [exact PAY4|]. split; [exact CFG4|]. split; [exact IB14|]. split; [exact IB24|]. split; [exact IB34|].
      split; [exact ERR4|]. split; [exact SPC4|]. split; [exact MI4|]. split; [exact STK4|]. split; [exact AUX4|].
      split; [exact RT4|]. split; [exact SZS4|]. split; [exact SW4|]. split; [exact SZV4|]. split; [exact GS4|].
      split; [exact VH4| exact PEN4]. }
    (* ---- the frame at m4 (every byte at or above sp kept by the note) ---- *)
    assert (AF4 : aframeA F T X (wz hn) sn st h2 fsv m4).
    { unfold aframeA. eapply A_armexitA.rw_cells_agreeA; [exact AF2|]. intros a Ha. apply KP34. rewrite FSZ1 in Ha.
      clear - Ha AAB AB47. lia. }
    (* ---- dsl.c's ihdr record at m4 (the table's ihdr_repA) ---- *)
    pose proof LX4 as (_ & (TR4 & _) & _).
    pose proof TR4 as ((ih & ie & inn & ic & iem & inm & icm & ipad & IHC & IPL & _) & _).
    pose proof (A18_ihA.ihdr_cells_C4A m4 ih ie inn ic iem inm icm ipad IPL IHC) as IHC4.
    (* ---- the preservation, the footprint, the model frame at m4 ---- *)
    assert (PR04 : presFA AI F (winVA F) m00 m4).
    { eapply (A_hsiteA.presFA_transA AI F); [exact PR00|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR01|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR3| exact PR34]. }
    assert (PRm04 : presFA AI F (winVA F) m0 m4).
    { eapply (A_hsiteA.presFA_transA AI F); [exact PR01|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR3| exact PR34]. }
    assert (AK4 : afkA F m4) by exact (ASpKitS.afk_keepVA AI F m0 m4 AOK PRm04 AK0).
    assert (FPK04 : fpk (ac_L F) RNG0 RNG4) by (eapply fpk_trans; [exact FPLE| exact FPLE4]).
    assert (FP4 : fpA F RNG4)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG4 RNG _ _ m AOKs HP FPLE4 FP2).
    destruct (A38_kitA.frame_rngs38A F RNG4 AOK ESP FP4) as (RSo4 & _).
    pose proof FP4 as (_ & _ & FIMG4 & _).
    assert (PC0 : d_pc d <= d_fe d)
      by (pose proof (mfa_pc _ _ _ MFT) as Y1; pose proof (mfa_fe _ _ _ MFT) as Y2; clear - Y1 Y2; lia).
    assert (LL : zlength line <= 239) by exact (proj2 (A18_uhdrA.header_line_len _ _ _ _ _)).
    assert (MT4 : mfA (KT + 1) d00 D4).
    { assert (M1 : mfA 0 d (sd_t d tn1)) by (apply A8_tailA.mfA_tputA; exact PC0).
      assert (M2 : mfA 0 (sd_t d tn1) D2) by (apply A8_tailA.mfA_tputA; exact PC0).
      assert (M3 : mfA 0 D2 D3) by (apply A8_tailA.mfA_hputA; exact PC0).
      assert (M4 : mfA 1 D3 D4)
        by (apply A8_tailA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true line D3 LL); exact PC0).
      replace (KT + 1) with (KT + 0 + 0 + 0 + 1) by lia.
      eapply mfA_trans; [eapply mfA_trans; [eapply mfA_trans; [eapply mfA_trans; [exact MFT| exact M1| lia| lia]
                                                            | exact M2| lia| lia]| exact M3| lia| lia]| exact M4| lia| lia]. }
    assert (DI4 : dinv D4) by exact (ArmKit25A.vnote_d_dinv true line D3 LL OB3 DI3).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    (* ---- the frame's words a18A_noted reads ---- *)
    (*          r2: a18A_noted reads 176 (ep) / 168 (np) / 456 (SHB); a18A_x reloads the op index from 424
       (11-15: 240 / 224 / 512, and 496 for the op index) *)
    destruct (A38_kitA.aframe_slots38A F T X (wz hn) sn st h2 fsv m4 AF4) as (C456 & _).
    pose proof (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m4 47%nat ltac:(lia) AF4) as C376.
    assert (C176 : rw_cells psegs m4 (ac_s1 F + 176) [C8 (wz ep)])
      by (rewrite <- E176; exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m4 22%nat ltac:(lia) AF4)).
    assert (C168 : rw_cells psegs m4 (ac_s1 F + 168) [C8 (wz np)])
      by (rewrite <- E168; exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m4 21%nat ltac:(lia) AF4)).
    assert (C424 : rw_cells psegs m4 (ac_s1 F + 424) [C8 (wz (Z.of_N 18%N))])
      by (change (Z.of_N 18%N) with 18; rewrite <- E424;
          exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m4 53%nat ltac:(lia) AF4)).
    assert (EXC : A18_segA.A18_CLAMP = A_tr_tailA.A_T_CLAMP)
      by (unfold A18_segA.A18_CLAMP, A_tr_tailA.A_T_CLAMP; reflexivity).
    (* ==== a18A_noted: rc != 0 -> s6 = 1 (LIBERR) | rc = 0 -> the ihdr record, s6 = 0 (OK) ; the clamp entry ==== *)
    apply im_prefix.
    eapply (A18_segA.a18A_noted FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m4 rcv _ _ _ _ _ _ _ _ (wz np) (wz ep));
      [ exact RCR' | exact MI4 | exact S32 | exact S47 | clear - S1R AL; lia | exact IHC4 | exact C376 | exact C176
      | exact C168 | exact C456
      | apply RSo4; lia | apply RSo4; lia | apply RSo4; lia | apply RSo4; lia | exact FIMG4 | | ].
    - (* ======== rc != Z_OK: DSL_LIBERR ======== *)
      intros NZ. apply evt_done.
      assert (NZ' : (rcv =? Z_OK) = false) by (apply Z.eqb_neq; unfold Z_OK; exact NZ). rewrite NZ'.
      apply A_hsiteA.implMDA_retD'.
      (* r2: the shared exit reloads the op index (a18A_x), then the clamp entry *)
      eapply (A18_segA.a18A_x FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m4 (wz (Z.of_N 18%N)));
        [ exact S0' | exact S47 | exact C424 | apply RSo4; lia | ].
      apply evt_done. rewrite EXC.
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG0 RNG4 18%N DSL_LIBERR d00 D4 sN
                T X (wz hn) sn st h2 fsv m00 m4);
        [unfold DSL_LIBERR; lia|].
      eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNG4 d00 D4 sN m00 m4 c4 T X (wz hn) sn st h2 fsv (KT + 1));
        [ exact FPK04 | exact FP4 | exact ESP | exact AOK
        | apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG4 D4 sN m4 c4)); exists LA4, LBL4, errv4; exact MO4
        | exact AF4 | exact AK4
        | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR04| exact WVA]
        | exact DI4 | exact (A8_tailA.mf_of_mfA8 _ _ _ MT4) | exact KTB | exact FC4 ].
    - (* ======== rc = Z_OK: ihdr := this header, DSL_OK ======== *)
      intros Z0 m5 y10 y11 MU45 WM45 MI5 IH5. apply evt_done.
      assert (OK' : (rcv =? Z_OK) = true) by (apply Z.eqb_eq; unfold Z_OK; exact Z0). rewrite OK'.
      apply (A_hsiteA.implMDA_run_bind RNG4 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.tget PStateA aptrA zt zobj) (fun d0 => (d_t d0, d0))); [intros sx; reflexivity|].
      cbn [fst snd].
      apply (A_hsiteA.implMDA_run_bind RNG4 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.tput PStateA aptrA zt zobj (zt_set_ihdr (d_t D4) hid))
               (fun d0 => (tt, sd_t d0 (zt_set_ihdr (d_t D4) hid)))); [intros sx; reflexivity|].
      cbn [fst snd].
      set (D5 := sd_t D4 (zt_set_ihdr (d_t D4) hid)) in *.
      apply A_hsiteA.implMDA_retD'.
      (* ---- the library at the new ihdr (lrx_ihdrA), the invariant (minvo_ihdrA) ---- *)
      assert (DT4 : d_t D4 = tn2) by (unfold D4, A_nsiteS.vnote_dA; cbv zeta; destruct (d_terse D3); [reflexivity|]; destruct (_ <? _); reflexivity).
      assert (HV5 : ZtRepA.hviewA (zt_set_ihdr (d_t D4) hid) hid = ibv).
      { unfold ZtRepA.hviewA. rewrite DT4. cbn [zt_set_ihdr zt_ibufs zt_heads].
        unfold tn2. cbn [zt_set_ibufs zt_ibufs zt_heads]. rewrite ZtLawsPfU.ib_lookup_update_same, HG1.
        unfold ibv, ib_sync, gh, A_hdrMA.h18A_gzh. cbn [gzh_extra gzh_name gzh_comment ib_extra ib_name ib_comm].
        destruct eok, nok, cok; reflexivity. }
      assert (NB4 : forall a, in_ablk3 (lib_arenaA LA4) a \/ in_ablk3 LBL4 a -> AddrA.img_hi <= a < 2^64).
      { intros a [(b & Hb & Rb)|(b & Hb & Rb)].
        - pose proof (LuNewHeadA.lib_arena_InLA _ _ Hb) as HbL.
          pose proof (blkA_range AI _ _ _ F LA4 LBL4 m4 b HP4 ltac:(apply in_or_app; right; apply in_or_app; left; exact HbL))
            as (Bb & _ & BTb).
          destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, HIGHMEM_LO in Bb. clear - Bb BTb Rb AH. lia.
        - pose proof (blkA_range AI _ _ _ F LA4 LBL4 m4 b HP4 ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb))
            as (Bb & _ & BTb).
          destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, HIGHMEM_LO in Bb. clear - Bb BTb Rb AH. lia. }
      assert (LX5 : LibRepA.librepAx SD SI ZtRepA.trepA ZtRepA.tfpA m5 D5 (pws c4) LA4 LBL4 HA').
      { apply (A18_nhA.lrx_ihdrA m4 m5 D4 (pws c4) LA4 LBL4 HA' hid LX4).
        - intros a Ha Hi. pose proof (NB4 a (or_introl Ha)) as X0. unfold LibRepA.ihdr_rangeA in Hi. clear - X0 Hi. lia.
        - intros a Ha Hi. pose proof (NB4 a (or_intror Ha)) as X0. unfold LibRepA.ihdr_rangeA in Hi. clear - X0 Hi. lia.
        - intros a Ha. pose proof (NB4 a Ha) as X0. clear - X0. lia.
        - rewrite DT4. change (zt_heads tn2) with (zt_heads tn1). rewrite HD1, map_app, in_app_iff. right. left. reflexivity.
        - exists (A + 16), ep, np, cp, (cap_of eok em), (cap_of nok nm), (cap_of cok cm), (repeat (Z_to_bv 8 0) 4).
          split; [exact (A18_ihA.ihdr_cells_CBA m5 _ _ _ _ _ _ _ IH5)|]. split; [reflexivity|].
          cbn [zt_set_ihdr zt_ihdr]. rewrite (proj2 (Z.eqb_neq hid 0)) by lia. cbv zeta. rewrite HV5.
          split; [rewrite DT4; change (zt_heads (zt_set_ihdr tn2 hid)) with (zt_heads tn1); rewrite HD1, map_app, in_app_iff;
                  right; left; reflexivity|].
          split; [exact HA'0|]. split; [exact OBP1|]. split; [exact OBP2|]. split; [exact OBP3|].
          rewrite DT4. change (zt_heads (zt_set_ihdr tn2 hid)) with (zt_heads tn1). rewrite HG1.
          unfold ibv, gh, A_hdrMA.h18A_gzh. cbn [gzh_extra gzh_name gzh_comment gzh_extra_max gzh_name_max gzh_comm_max
                                                   ib_extra ib_name ib_comm].
          split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
          split; [destruct eok; intros l E; [injection E as <-; rewrite repeatN_repeat, repeat_length; lia| discriminate E]|].
          split; [destruct nok; intros l E; [injection E as <-; rewrite repeatN_repeat, repeat_length; lia| discriminate E]|].
          destruct cok; intros l E; [injection E as <-; rewrite repeatN_repeat, repeat_length; lia| discriminate E].
        - intros a Ra Na. split; [| apply WM45]. apply MU45. rewrite Mem.wa_unsigned by exact Ra. cbn [outside].
          split; [unfold LibRepA.ihdr_rangeA in Na; exact Na| exact I].
        - rewrite DT4. unfold tn2. cbn [zt_set_ibufs zt_ibufs]. apply DU.Tr2.LibRepP.zi_ib_update_key. }
      destruct (A18_ihA.minvo_ihdrA AI glob_shzA GS_ACI ACI_DSLC F RNG4 D4 sN m4 m5 c4 LA4 LBL4 errv4 hid AOKs MO4 MU45 WM45 MI5
                  (ex_intro _ HA' LX5)) as (MO5 & PR45).
      (* ---- the frame, the fake-frame fact, the model frame at m5 ---- *)
      assert (AF5 : aframeA F T X (wz hn) sn st h2 fsv m5).
      { apply (AFrameWA.aframe_keepA F T X (wz hn) sn st h2 fsv [(AddrA.d_ihdr, AddrA.d_ihdr + 48)] m4 m5 FSV AF4 MU45 WM45).
        cbn [disjoint_from]. split; [right; clear - S1R AL; lia| exact I]. }
      assert (AK5 : afkA F m5) by exact (ASpKitS.afk_keepVA AI F m4 m5 AOK PR45 AK4).
      assert (DI5 : dinv D5).
      { destruct DI4 as [DW DL DA DH0 DB DIDS].
        constructor; [destruct DW; constructor; assumption| exact DL| exact DA| exact DH0| exact DB| exact DIDS]. }
      assert (MT5 : mfA (KT + 1) d00 D5).
      { replace (KT + 1) with (KT + 1 + 0) by lia. eapply mfA_trans; [exact MT4| | lia| lia].
        apply A8_tailA.mfA_tputA. pose proof (mfa_pc _ _ _ MT4) as Y1. pose proof (mfa_fe _ _ _ MT4) as Y2.
        clear - Y1 Y2; lia. }
      (* r2: the op index back from 424 (a18A_x), then the clamp entry *)
      assert (C424' : rw_cells psegs m5 (ac_s1 F + 424) [C8 (wz (Z.of_N 18%N))])
        by (change (Z.of_N 18%N) with 18; rewrite <- E424;
            exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m5 53%nat ltac:(lia) AF5)).
      eapply (A18_segA.a18A_x FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m5 (wz (Z.of_N 18%N)));
        [ exact S0' | exact S47 | exact C424' | apply RSo4; lia | ].
      apply evt_done. rewrite EXC.
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG0 RNG4 18%N DSL_OK d00 D5 sN
                T X (wz hn) sn st h2 fsv m00 m5);
        [unfold DSL_OK; lia|].
      eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNG4 d00 D5 sN m00 m5 c4 T X (wz hn) sn st h2 fsv (KT + 1));
        [ exact FPK04 | exact FP4 | exact ESP | exact AOK
        | apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG4 D5 sN m5 c4)); exists LA4, LBL4, errv4; exact MO5
        | exact AF5 | exact AK5
        | eapply (ASpPres.presFA_weaken AI F (winVA F));
          [eapply (A_hsiteA.presFA_transA AI F); [exact PR04| exact PR45]| exact WVA]
        | exact DI5 | exact (A8_tailA.mf_of_mfA8 _ _ _ MT5) | exact KTB | exact FC4 ].
  Qed.
End Arm18TlA.
