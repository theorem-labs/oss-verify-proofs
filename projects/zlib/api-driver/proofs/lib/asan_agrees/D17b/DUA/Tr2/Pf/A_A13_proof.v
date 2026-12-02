(*                     EDITION 2, SUPERSEDES                                  (          's       , the     's check       ):
   the two     premises BK13 / BKK13 are stated at BudKeepC.PSd (were (fun _ => True), the strongest keep, which the
   composition cannot prove; the placed arm-13 instances BudConcA.bud_keep_13A / BlkConcA.blk_keep_13A are at PSd), and
   A_A13_body lifts by ArmBudAS.arm_stmtAxTSB_of at PSd with ZdBudLiftA.MPS_A (was arm_stmtAxTSB_of0). The statement
   A_A13_stmt and every other line are unchanged; the premises only get weaker. Edition 1's header follows. *)
(*                     (            ;    ,     ;        RA-1): THE PROOF OF ROW A_A13 (ASan arm 13, dsl.c OP_DEF_RESET,
   inlined in target_run of the r2 ASan pin         ). Module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A13_proof.
   Statement:       D17b/DUA/Tr2/Seg/A_A13.v EDITION 2 (        ): A_A13_stmt := ArmBudAS.arm_stmtAxTSB .. (LibRepA.librepA
   ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 13, at a free
   AI : AMallocIface. Theorem A_A13_proof closes it from the core dreset13_A : arm_stmtA .. 13 by ArmStmtA.arm_stmtAx_of,
   arm_stmtAxT_of, ArmStmtAS.arm_stmtAxTS_of and ArmBudAS.arm_stmtAxTSB_of0 with BK13 / BKK13 (   ), as          's
   A_A15_proof (675f9a23) does for arm 15.
   THE MODEL is ZArmsGen.op_def_reset_r2 (dsl.c fa6ddf48 l.1176-1192;        R4): want_def; NULL -> DSL_SKIP; deflateReset
   (Api14.deflateReset14_m); on Z_OK the slot's n := n & ~DEF_USED; hstore; the note "def_reset rc=%d adler=%08lx\n";
   rc_okZ rc. r2 has no dsl_flag read, no deflateResetKeep and no refusal in this arm (11-15's KEEPG, the flag and part (R)
   are gone).
   THE MACHINE is my walk D17b/DUA/Tr2/Pf/A_A13_walk (target_run+0x1404 .. the accounting tail at target_run+0x5660).
   THE PATH: a13A_s0 (the out slot := 0; the invariant closed over that word by A4_ubA.minvc_vw4u) ; want_def (WSITE, hn =
   the out slot) ; a13A_s1 (NULL -> the tail with s8 = 2: clamp13A) ; deflateReset (RESET, its premises from
   A8_tailA.a8A_callpreA) ; the slot re-filed (A8_tailA.refile_defA_zok, at the old n or at n & ~DEF_USED) ; a13A_join
   (rc != 0 -> the note | rc = 0 -> a13A_loop, a13A_found, A_hputLA.minv_closeG) ; both branches meet at the note
   (target_run+0x3dc8) through one evtF_cut, as 11-15 D17b/DUA/Sp/A13_callA's dreset_walkA does ; strm->adler and its
   shadow byte from the slot's stream at that memory (A6_setdictA.adler_of6A, A_ksiteA.blk_factsK) ; a13A_note ; the note
   (NOTE, the line facts of my placed                          ) ; a13A_noted ; the clamp (clamp13A:
   A_tr_closeA.arm_clampQ_introA, A38_kitA.endR38) ;       's close A_tr_closeA.arm_clampQ_closeA.
   ROUTE SOURCES (read, ported by hand):          's r2 D17b/DUA/Tr2/Sp/A8_headA (the want_def, deflateReset, re-file and
   scan steps),          's A_A15_proof (the top, the note and the lifts), 11-15         D17b/DUA/Sp/A13_callA (the cut at
   the note). Replay-free (all four).
   SECTION HYPOTHESES: Z13 (the arm family's equation, op_def_reset_r2), GS_ACI and the ACI_* image ranges the closes and
   the re-file read, WSITE (A_wdsiteS.want_def_siteA_stmt), RESET (ZdStmt2A.deflateReset_stmtA), NOTE
   (A_nsiteS.note_siteA_stmt); Section Dreset13Ax adds BK13 / BKK13 (   ). The representation's laws are theorems here
   (A8_tailA.lr_frame_full / lr_vm_full). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 Api14 DeflInvBk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a FrameA FrameOccA Callee6a Segs6a DeflPremA GlobRelroA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A8_tailA A8_axA A_wdsiteS A_ksiteA A_nsiteS A_hputLA ShadowKitA ASegKitA ArmKitM1A ArmKitM2A ArmReadA A_tr_tailA A_tr_closeA AFrameWA ASpPres ASpKitS AFpZoneA ATopKitA A38_kitA A4_ubA A4_hsetA A6_setdictA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Pf Require P_A13_line.   (* the r2 note line, image-free (mine, placed) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A13_walk.   (* the r2 machine walk of arm 13 (mine) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.   (* the lifts to the row's form *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require BudKeepC.   (* PSd, the start-state fact of the keeps *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdBudLiftA.   (* MPS_A : MemInvA LIB hpA .. -> PSd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A13.   (* the row's statement, edition 2 (RA-1) *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rw_app := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
Local Notation im_prefix := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.

Section Dreset13A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  (* the concrete representation's frame / VM laws (      's A_libfullA, through A8_tailA's names) *)
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  (** r2 (RULING R4): the arm family has op_def_reset_r2 at index 13 *)
  Hypothesis Z13 : zstepD 13%N = ZArmsGen.op_def_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes and the re-file read (A8_headA's list, word for word) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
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
  (** the sites: want_def, the note; deflateReset's whole call *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis RESET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateReset_stmtA.

  (** the accounting tail's entry with s8 = r (s4 = 13, s6 .. s11 as the entry had them): the walk post by
      arm_clampQ_introA (         's skip8A, at any result r) *)
  Lemma clamp13A : forall (F : actxA) (RNG0 RNGe : footprint) (d00 de : DS) (se : PStateA) (m00 me : mem) (ce : vmc)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (n r : Z) (FR : bvmap 5 word) (fc : bv 32)
      (s0 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y28 y29 y30 y31 : word),
    0 <= r < 2^64 ->
    fpk (ac_L F) RNG0 RNGe -> fpA F RNGe -> ac_sp F = ac_s1 F + A_TRF_SIZE -> actx_okA F ->
    MemInvAc LIB hp AI glob_shzA F RNGe de se me ce ->
    rw_cells psegs me (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) -> afkA F me ->
    presFA AI F (winVA F) m00 me -> dinv de -> mf n d00 de -> 239 * n <= ARM_OUT_MAX -> frm0 fc ->
    evtF psegs RNGe
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG0 13%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
         (r, de) se RNGe)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz (Z.of_N 13%N)) y21 (wz SHB) (wz (shadow_of (ac_fr F))) (wz r) (wz (V_A F + 576)) (wz (V_A F))
               (wz (V_A F + 192)) y28 y29 y30 y31)
          FR (wz A_A13_walk.A13A_ACCT) fc None me (seg_rom psegs)).
  Proof.
    intros until y31. intros RB FPK FPe ESP AOK MC FRC AFK PR DI MF NB FC.
    apply evt_done.
    assert (EX : A_A13_walk.A13A_ACCT = A_tr_tailA.A_T_CLAMP)
      by (unfold A_A13_walk.A13A_ACCT, A_tr_tailA.A_T_CLAMP; reflexivity).
    rewrite EX.
    change (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 (wz (Z.of_N 13%N)) y21 (wz SHB) (wz (shadow_of (ac_fr F))) (wz r) (wz (V_A F + 576)) (wz (V_A F))
               (wz (V_A F + 192)) y28 y29 y30 y31)
      with (A_tr_closeA.arm_regs8A F y1 (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 y10 y11 y12 y13 y14 y15 y16 y17
              y18 y19 (wz (Z.of_N 13%N)) y21 (wz r) y28 y29 y30 y31).
    eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG0 RNGe 13%N r d00 de se T X hv sn st h2 fsv m00 me);
      [exact RB|].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNGe d00 de se m00 me ce T X hv sn st h2 fsv n);
      [ exact FPK | exact FPe | exact ESP | exact AOK | exact MC | exact FRC | exact AFK
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR|];
        intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia
      | exact DI | exact MF | exact NB | exact FC ].
  Qed.

  (** THE STATEMENT: the contract's arm_stmtA at k = 13, word for word *)
  Theorem dreset13_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 13%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* ==== the split: the walk to the clamp entry, then       's close (r2: no s10 argument) ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 13%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         exact (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                  F RNG 13%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                  a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct VFK as (cf & INF & VSZ).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO).
    unfold ARM_STACK_A in S1R.   (* r2: layout38A states the floor with ARM_STACK_A *)
    assert (LO1 : ac_lo F <= ac_s1 F) by (clear - S1R; lia).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 13%N d) with (zstepD 13%N d).
    rewrite Z13. unfold ZArmsGen.op_def_reset_r2.
    (* ---- target_run's frame, split at the out slot (the form want_def's site takes) ---- *)
    pose proof AF as AF0. unfold aframeA, aframe_cells in AF0.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (EFL : Z.of_nat (cells_size flo) = 568) by reflexivity.
    (* ==== a13A_s0: the out slot := 0 ; a1 = its address ; a0 = V ; jal want_def ==== *)
    pose proof (proj1 (rw_app psegs m (ac_s1 F) flo (C8 hv :: fhi)) AF0) as [FLO0 FHI0].
    rewrite EFL in FHI0.
    pose proof (proj1 (rw_app psegs m (ac_s1 F + 568) [C8 hv] fhi) FHI0) as [C568 _].
    apply im_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 13%N) with A_A13_walk.A13A_ENTRY.
    eapply (A_A13_walk.a13A_s0 FR fc (ac_s1 F) (V_A F) _ RNG m hv);
      [ exact C568 | exact MI | clear - S1R; lia | clear - S1R; lia | apply RSo; lia | ].
    intros m1 C568' MI1 MU01 WM01.
    (* ---- the invariant at m1 (one word of target_run's frame was written) ---- *)
    assert (FRC1 : rw_cells psegs m1 (ac_s1 F) (flo ++ C8 (wz 0) :: fhi)).
    { apply (AFrameWA.rw_cells_set_cellS m m1 (ac_s1 F) flo fhi (C8 hv) (C8 (wz 0)) AF0 eq_refl); [| exact WM01|].
      - rewrite EFL. change (Z.of_nat (csize (C8 hv))) with 8. replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) by lia.
        exact MU01.
      - rewrite EFL. exact C568'. }
    assert (AF1 : aframeA F T X (wz 0) sn st h2 fsv m1) by exact FRC1.
    assert (STK1 : stk psegs m1 (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T X (wz 0) sn st h2 fsv [(ac_s1 F + 568, ac_s1 F + 576)] m m1 FSV ESP LO1 STK MU01
               WM01); [| exact AF1].
      cbn [disjoint_from]. split; [left; lia| exact I]. }
    assert (V1 : VAT psegs m1 (V_A F) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU01| exact WM01|]. rewrite vcells_size.
      cbn [disjoint_from]. split; [left; clear - VLO S1R; lia| exact I]. }
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d d s m m1 [(ac_s1 F + 568, ac_s1 F + 576)] c c
                LA LBL errv MO0 AOKs MU01 WM01) as (MC1 & P01).
    { apply warmA_cons_stk; [clear - S1R; lia| clear - ESPn; lia| apply warmA_nil]. }
    { constructor; [right; cbn [fst snd]; clear - S1R ESPn; lia| constructor]. }
    { exact MI1. }
    { exact STK1. }
    { exact V1. }
    { exact REL. }
    { exact WF. }
    { exact (dkeepA_refl d). }
    { reflexivity. }
    { reflexivity. }
    assert (AK1 : afkA F m1) by exact (ASpKitS.afk_keepVA AI F m m1 AOK P01 AK).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c) MC1) as (LA1 & LBL1 & errv1 & MO1).
    (* ==== w <- want_def (WSITE, hn's address = the out slot) ==== *)
    apply evt_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { (* one sentence per premise (A8_headA's order) *)
      eapply (WSITE F RNG d s m1 c LA1 LBL1 errv1 (ac_s1 F + 568) (ac_s1 F) flo fhi (wz 0)).
      1: exact AOKs. 1: exact FP. 1: exact MO1. 1: exact DI. 1: exact SMF0. 1: exact SMF3.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity].
      (* D2W_FREE_RAS = deflateEnd + 0x14c .. + 0x270: ATRACES_A's entries 2 .. 6 (by position) *)
      1: unfold A_d2wStmt.D2W_FREE_RAS; apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 2 right; left; reflexivity].
      1: apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 3 right; left; reflexivity].
      1: apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 4 right; left; reflexivity].
      1: apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 5 right; left; reflexivity].
      1: apply Forall_cons.
      1: apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; do 6 right; left; reflexivity].
      1: apply Forall_nil.
      1: exact PLP. 1: exact ROOM. 1: exact ARS. 1: exact FRC1.
      1: rewrite (FSZw (wz 0)); clear - ESPn; lia.
      1: clear - EFL ESPn; lia.
      1: clear - A32 ESPn; Z.div_mod_to_equations; lia.
      1: unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A; clear - ESPn; lia.
      1: right; rewrite EFL; reflexivity.
      1: unfold A_A13_walk.A13A_RET_WD; rewrite MState.unsigned_lit by (cbn; lia); reflexivity.
      exact FRM. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR13 & DI1 & MF1 & WV13 & WR).
    cbn [fst snd]. cbv beta iota.
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & FAKR1 & FV1 & FVS1 & FFR1 & FFRS1).
    destruct (A38_kitA.frame_rngs38A F RNG1 AOK ESP FP1) as (RSo1 & RIMG1).
    assert (PVR : 0 <= pv < 2^64)
      by (destruct w as [[[[slot hnv] z] ds]|]; [destruct WR as (X0 & _); lia| destruct WR as [-> _]; lia]).
    assert (PR03 : presFA AI F (winVA F) m m3) by (eapply (ASpPres.presFA_trans AI F); [exact P01| exact PR13]).
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m1 m3 AOK PR13 AK1).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    (* ==== a13A_s1: NULL -> the tail with s8 = 2 | mv s2,a0 ; jal deflateReset ==== *)
    apply im_prefix.
    eapply (A_A13_walk.a13A_s1 FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m3 pv); [ exact PVR | | ].
    - (* ===== want_def gave NULL: SKIP ===== *)
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WR as (X0 & _); exfalso; clear - X0 PV0; lia|].
      apply evt_done. cbv beta iota.
      apply A_hsiteA.implMDA_retD'.
      eapply (clamp13A F RNG RNG1 d d1 s1' m m3 c1 T X hv' sn st h2 fsv 6 DSL_SKIP);
        [ unfold DSL_SKIP; lia | exact FPLE1 | exact FP1 | exact ESP | exact AOK | exact MC3 | exact FRC3 | exact AK3
        | exact PR03 | exact DI1 | exact (ATopKitA.mf_of_mfA _ _ _ MF1) | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia
        | exact FRM1 ].
    - (* ===== a stream: deflateReset ===== *)
      intros PNZ.
      destruct w as [[[[slot hnv] z] ds]|]; [| destruct WR as [PV0 _]; exfalso; clear - PV0 PNZ; lia].
      destruct WR as (PVP & SLT & HNR & NTH & PWSL & HVE).
      assert (HV' : hv' = wz hnv)
        by (rewrite HVE; destruct (Z.eqb_spec (ac_s1 F + 568) 0) as [E0|N0]; [exfalso; clear - E0 S1R; lia| reflexivity]).
      clear HVE. subst hv'.
      (* zlib 1.4: the arm and the call's statement are on Api14.deflateReset14_m *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
      (* ---- the opened invariant at the call, the stream's z_stream block ---- *)
      pose proof MO3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3
                         & SPC3 & MI3 & STK3 & AUX3 & RT3 & SZS3 & SW3 & SZV3 & GS3 & VH3 & PEN3).
      fold (LBa F LA3 LBL3) in HP3.
      destruct LR3 as (HA3 & LX3).
      pose proof LX3 as (_ & (_ & SLOTS3) & _ & _ & _ & _ & HL3 & _ & SWA3 & ZTI3 & _).
      pose proof (SLOTS3 (N.to_nat slot) ltac:(lia)) as SR3. rewrite <- !nthN_nth, NTH, PWSL in SR3.
      unfold LibRepA.slot_repA in SR3. cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR3.
      destruct SR3 as (_ & HPV3 & (bi & Hbi & Epv & Hni) & _).
      assert (HbiL : In bi (ac_lb F ++ LA3 ++ LBL3))
        by (apply in_or_app; right; apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi).
      pose proof (blkA_range AI _ _ _ F LA3 LBL3 m3 bi HP3 HbiL) as (BR1 & BR2 & BR3).
      pose proof (vw_cur _ WF3) as (_ & PC1 & _).
      (* ==== deflateReset(s) (RESET) ==== *)
      pose proof (A8_tailA.a8A_callpreA AI glob_shzA F RNG1 d1 s1' m3 c1 LA3 LBL3 errv3 HA3 slot z ds hnv pv
                    (ac_s1 F) ZdStmt2A.RESET_STACK_A (wz A_A13_walk.A13A_RET_RESET) fc1 AOKs FP1 MO3 LX3 SLT NTH PWSL
                    ltac:(unfold ZdStmt2A.RESET_STACK_A, ZdStmt2A.RESETKEEP_STACK_A; lia)
                    ltac:(unfold ARM_STACK_A, ZdStmt2A.RESET_STACK_A, ZdStmt2A.RESETKEEP_STACK_A; clear - ESPn; lia)
                    ltac:(clear - ESPn; lia)
                    ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia) ltac:(vm_compute; reflexivity) FRM1)
        as (SR1 & ZP1 & SA1 & ZF1).
      assert (DCFG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DeflPremA.dcfg_okA m3).
      { split.
        - intros i Hi. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ m3 HP3 i Hi).
        - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobRelroA.cfg_shz_artA m3
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ m3 HP3)). }
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
      { eapply (RESET RNG1 (LibRepA.bmapA (d_blocks d1) LBL3) HA3 m3 FR1 fc1) with (lo := ac_lo F) (pv := pv) (z := z)
          (ds := ds);
          [ exact SR1 | exact ZP1 | exact SA1 | exact ZF1 | exact DCFG ]. }
      cbv beta. intros ms6 PO6. rewrite ER in PO6.
      destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6
                       & RCR & MU36 & WM36 & MI6 & RT6 & ST6 & SZ6 & SREP6).
      rewrite !MState.unsigned_lit in MU36, ST6, SZ6 by (clear - S1R; lia).
      set (L1 := LibRepA.bmapA (d_blocks d1) LBL3) in *.
      (* ---- the call's write set: the stream's z_stream and blocks, the stack below sp ---- *)
      assert (FW1 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileS.strm_XA L1 pv ds a)
                      (ZdStmtA.strm_ivlsA L1 pv ds)).
      { constructor.
        - intros a Ha. left. unfold LibRepA.fp_strmA. cbn [fst snd] in Ha. lia.
        - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
          split; [exact Hb|]. split; [exact E| exact Ha]. }
      assert (BLK1 : forall b blk, In b (LibRepA.def_blksA ds) -> L1 b = Some blk -> In blk LBL3)
        by (intros b blk _ E; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)).
      assert (FWB : Forall (fun iv : Z * Z => exists b, In b (LA3 ++ LBL3) /\ ab3_addr b <= fst iv
                                               /\ snd iv <= ab3_addr b + ab3_size b) (ZdStmtA.strm_ivlsA L1 pv ds)).
      { constructor.
        - exists bi. split; [apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi| cbn [fst snd]; lia].
        - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. exists blk.
          split; [apply in_or_app; right; exact (BLK1 b blk Hb E)| cbn [fst snd]; lia]. }
      assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrA.img_hi <= fst iv) (ZdStmtA.strm_ivlsA L1 pv ds)).
      { constructor.
        - cbn [fst snd].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BR1.
          lia.
        - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
          pose proof (blkA_range AI _ _ _ F LA3 LBL3 m3 blk HP3
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLK1 b blk Hb E))) as (X1 & _ & X2).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in X1. lia. }
      pose proof (A8_tailA.call_frame_okA AI F RNG1 s1' LA3 LBL3 m3 m6 _ _ (ac_s1 F) AOKs HP3 MU36 WM36 FW1
                    ltac:(clear - ESPn; lia)) as ZPC.
      pose proof (A8_tailA.call_heapA AI F RNG1 s1' LA3 LBL3 m3 m6 _ (ac_s1 F) AOKs HP3 MU36 WM36 FWB
                    ltac:(clear - S1R ESPn; lia)) as HP6.
      assert (AEF6 : aef_cells psegs PAEF_BLOCK PAEF_EXT m6 d1).
      { eapply (ATopKitA.aef_cells_munchNA _ m3 m6 d1 AEF3 MU36 WM36).
        apply Forall_app. split; [eapply Forall_impl; [| exact FWL]; intros iv X0; exact (proj2 X0)|].
        constructor; [cbn [fst snd]; lia| constructor]. }
      (* ---- the slot re-filed, at any n the table invariant allows (A8_tailA.refile_defA_zok) ---- *)
      assert (IN3 : In (nth (N.to_nat slot) (d_h d1) h_empty) (d_h d1)) by (apply nth_In; rewrite HL3; lia).
      assert (EP3 : h_p (nth (N.to_nat slot) (d_h d1) h_empty) = Some (ZO_def z ds)) by (rewrite <- nthN_nth, NTH; reflexivity).
      assert (EBLK : LibRepA.def_blksA dsr = LibRepA.def_blksA ds).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsDef2.reset_bk true ds (mkZCall [] 0 z) dsr zr ER) as B.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflInvBk.bk in B. injection B as E1 E2 E3 E4 E5 _ _ _.
        unfold LibRepA.def_blksA. rewrite E1, E2, E3, E4, E5. reflexivity. }
      assert (RF : forall hnL, (ZtInvU.def_hdr_ok (d_t d1) hnv ds -> ZtInvU.def_hdr_ok (d_t d1) hnL dsr) ->
                MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 => LIB m0 (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnL) ps0 LA0 LBL0)
                  hp AI glob_shzA F RNG1 (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv) s1' m6 c1 LA3 LBL3 errv3
                /\ presFA AI F (winVA F) m3 m6 /\ dinv (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv)
                /\ LIBX m6 (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnL) (pws c1) LA3 LBL3 HA3).
      { intros hnL DSH.
        apply (A8_tailA.refile_defA_zok AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                 ACI_SSP ACI_BUFH ACI_RSEG F RNG1 d1 s1' m3 m6 c1 LA3 LBL3 errv3 HA3 slot z (zr_strm zr) ds dsr hnv hnL pv
                 (ac_s1 F) AOKs MO3 LX3 DI1 SLT NTH PWSL
                 ltac:(clear - S1R; lia) ltac:(clear - ESPn; lia)
                 ZPC HP6 AEF6 MI6 RT6 ST6 SREP6 EBLK).
        apply (A_refileA.zt_slot_ok_refileA0 d1 _ z ds (zr_strm zr) dsr hnL ZTI3 IN3 EP3).
        - (* zlib 1.4: the reset keeps or clears the gzhead *)
          pose proof (A_deffU.reset_m_gzhead ds (mkZCall [] 0 z)) as G. rewrite ER in G. exact G.
        - rewrite <- nthN_nth, NTH. cbn [h_n]. exact DSH. }
      assert (DSH0 : ZtInvU.def_hdr_ok (d_t d1) hnv ds -> ZtInvU.def_hdr_ok (d_t d1) hnv dsr).
      { intros D0. pose proof (A_deffU.dho_reset_m _ _ ds (mkZCall [] 0 z) D0) as Y0. rewrite ER in Y0. exact Y0. }
      destruct (RF hnv DSH0) as (MO6 & PR6 & DI6 & LX6).
      assert (MC6 : MemInvAc LIB hp AI glob_shzA F RNG1 (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv) s1' m6 c1).
      { apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 _ s1' m6 c1)). exists LA3, LBL3, errv3. exact MO6. }
      (* ---- what the call kept: target_run's frame, the locals ---- *)
      assert (FRC6 : rw_cells psegs m6 (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi)).
      { eapply rw_cells_transport; [exact FRC3| exact MU36| exact WM36|]. rewrite FSZw.
        apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
        - eapply Forall_impl; [| exact FWL]. intros iv (X1 & X2). right. clear - X1 S1R. lia.
        - constructor; [cbn [fst snd]; right; lia| constructor]. }
      assert (AF6 : aframeA F T X (wz hnv) sn st h2 fsv m6) by exact FRC6.
      assert (C568r : rw_cells psegs m6 (ac_s1 F + 568) [C8 (wz hnv)]).
      { pose proof (proj1 (rw_app psegs m6 (ac_s1 F) flo (C8 (wz hnv) :: fhi)) FRC6) as [_ FR6h].
        rewrite EFL in FR6h.
        exact (proj1 (proj1 (rw_app psegs m6 (ac_s1 F + 568) [C8 (wz hnv)] fhi) FR6h)). }
      (* r2: &V.h[0].n is the frame's word 192 *)
      assert (C192r : rw_cells psegs m6 (ac_s1 F + 192) [C8 (wz (V_A F + 208))])
        by exact (AFrameWA.aframe_wordA F T X (wz hnv) sn st h2 fsv m6 24%nat ltac:(lia) AF6).
      assert (PR06 : presFA AI F (winVA F) m m6) by (eapply (ASpPres.presFA_trans AI F); [exact PR03| exact PR6]).
      assert (AK6 : afkA F m6) by exact (ASpKitS.afk_keepVA AI F m3 m6 AOK PR6 AK3).
      (* ==== the model: the reset's result, hstore at n' (the note and the result stay) ==== *)
      apply evt_done. cbv beta iota zeta.
      try rewrite ER. cbv beta iota zeta.
      unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
      set (hn' := if zr_rc zr =? Z_OK then Z.land hnv (Z.lnot DEF_USED) else hnv) in *.
      apply im_prefix.
      (* ==== a13A_join: a2 = rc ; rc != 0 -> the note | the inlined dsl_hset; both meet at the note ==== *)
      lazymatch goal with
      | |- context [MS (mkR ?p1 ?r2 ?r3 ?r4 ?p5 ?p6 ?p7 ?r8 ?r9 _ _ _ _ _ _ _ _ ?r18 ?r19 ?r20 ?r21 ?r22 ?r23 ?r24 ?r25 ?r26
                            ?r27 ?p28 ?p29 ?p30 ?p31) ?FRx _ ?fcx _ _ _] =>
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut with
          (P := fun ms9 => exists (m9 : mem) (c9 : vmc) (w10 w11 w13 w14 w15 w16 w17 : word),
             ms9 = MS (mkR p1 r2 r3 r4 p5 p6 p7 r8 r9 w10 w11 (wz (zr_rc zr)) w13 w14 w15 w16 w17 r18 r19 r20 r21
                           r22 r23 r24 r25 r26 r27 p28 p29 p30 p31)
                      FRx (wz A_A13_walk.A13A_NOTE) fcx None m9 (seg_rom psegs)
             /\ MemInvAc LIB hp AI glob_shzA F RNG1 (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hn') s1' m9 c9
             /\ aframeA F T X (wz hnv) sn st h2 fsv m9 /\ afkA F m9 /\ presFA AI F (winVA F) m m9
             /\ nthN slot (pws c9) 0 = pv)
      end.
      + eapply (A_A13_walk.a13A_join FR1 fc6 (ac_s1 F) (V_A F) _ RNG1 m6 (zr_rc zr) hnv);
          [ clear - S1R; lia | clear - S1R; lia | exact RCR | exact HNR | exact C568r | exact C192r
          | apply RSo1; lia | apply RSo1; lia | | ].
        * (* ===== rc != 0: the slot keeps its n ===== *)
          intros RC1.
          assert (RCN : (zr_rc zr =? Z_OK) = false) by (apply Z.eqb_neq; unfold Z_OK; exact RC1).
          replace hn' with hnv by (subst hn'; rewrite RCN; reflexivity).
          apply evt_done.
          do 9 eexists. split; [reflexivity|].
          split; [exact MC6|]. split; [exact AF6|]. split; [exact AK6|]. split; [exact PR06| exact PWSL].
        * (* ===== rc = 0: the slot's n := n & ~DEF_USED in V (a13A_loop, a13A_found) ===== *)
          intros RCZ.
          assert (RCB : (zr_rc zr =? Z_OK) = true) by (rewrite RCZ; reflexivity).
          replace hn' with (Z.land hnv (-257)) by (subst hn'; rewrite RCB; reflexivity).
          assert (NR : 0 <= Z.land hnv (-257) < 2^64)
            by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsDef2.land_lnot_u64 hnv 256 HNR ltac:(lia)).
          assert (DSH1 : ZtInvU.def_hdr_ok (d_t d1) hnv ds -> ZtInvU.def_hdr_ok (d_t d1) (Z.land hnv (-257)) dsr).
          { intros D0. apply (A_deffU.dho_set_n _ hnv); [exact (DSH0 D0)| change (-257) with (Z.lnot DslZlib.DEF_USED);
                                                          exact (A_deffU.wb_clear_used hnv)|].
            pose proof (A_deffU.reset_m_init ds (mkZCall [] 0 z)) as Y0. rewrite ER in Y0. exact (Y0 RCZ). }
          destruct (RF (Z.land hnv (-257)) DSH1) as (MO6n & _ & _ & LX6n).
          pose proof MO6 as (V6 & REL6 & WF6 & CH6 & SCR6 & HP6' & LR6 & AEF6' & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6
                             & SPC6 & MI6' & STK6 & AUX6 & RT6' & SZS6 & SW6 & SZV6 & GS6 & VH6 & PEN6).
          pose proof MO6n as (_ & _ & _ & _ & _ & _ & LR6n & _).
          assert (PLP6 : 0 < zlength (d_prog (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv))).
          { change (d_prog (A_refileS.refile_dA d1 slot (zr_strm zr) dsr hnv)) with (d_prog d1).
            rewrite (mfa_prog _ _ _ MF1). exact PLP. }
          destruct (ArmReadA.rd_pre_ofA LIB hp AI glob_shzA F RNG1 _ s1' m6 c1 AOKs MC6 PLP6)
            as (WFC6 & _ & _ & _ & SZV6' & _).
          (* the slot's VM record: (K_DEF, pv, hn) *)
          pose proof REL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                              & _ & HSR3 & _ & _).
          assert (LC1 : length (mv_h c1) = 16%nat) by (rewrite <- (hs_rel_length _ _ _ HSR3); exact (vw_h_len _ WF3)).
          assert (NE1 : nth_error (mv_h c1) (N.to_nat slot) = Some (3, pv, hnv)).
          { assert (HR0 : h_rel hp (nth (N.to_nat slot) (d_h d1) h_empty) (nth (N.to_nat slot) (mv_h c1) hzero))
              by (apply hs_rel_nth; [exact HSR3| lia]).
            rewrite <- nthN_nth, NTH in HR0.
            destruct (nth (N.to_nat slot) (mv_h c1) hzero) as [[k p] n] eqn:EC.
            assert (EC' : nth_error (mv_h c1) (N.to_nat slot) = Some (k, p, n))
              by (rewrite (nth_error_nth' _ hzero) by lia; rewrite EC; reflexivity).
            cbn in HR0. destruct HR0 as (Ek & _ & _ & En).
            assert (EN : nth_error (pws c1) (N.to_nat slot) = Some p) by (unfold pws; rewrite nth_error_map, EC'; reflexivity).
            assert (EP : p = pv) by (rewrite <- PWSL, nthN_nth; symmetry; apply nth_error_nth; exact EN).
            rewrite EC'. subst p n k. reflexivity. }
          assert (V0 : 0 <= V_A F) by (unfold V_A, A_V_OFF; clear - FBL; lia).
          assert (V47 : V_A F + 648 <= 2^47) by (unfold A_V_SIZE in VAB; clear - VAB AB47; lia).
          (* ---- the scan ---- *)
          replace (wz (V_A F + 208)) with (wz (V_A F + 24 * 0 + 208)) by (f_equal; lia).
          change (wz 16) with (wz (16 - 0)).
          eapply (A_A13_walk.a13A_loop FR1 fc6 (ac_s1 F) (V_A F) 16%nat _ RNG1 0 pv (Z.land hnv (-257)) c1 m6);
            [ exact V6 | exact WFC6 | exact V0 | exact V47 | exact FV1 | lia | reflexivity | lia | clear - PVP; lia | | ].
          { intros HN. exfalso.
            exact (A4_hsetA.hset_find4A_none _ 16 0 pv (Z.of_N slot) hnv HN ltac:(lia) ltac:(lia)
                     ltac:(rewrite A4_hsetA.ZN_nat4h; exact NE1)). }
          intros slot' z14 z15 HS.
          destruct (ASegKitA.hset_findA_some _ _ _ _ _ HS) as (SL0 & SL16 & n' & NE').
          assert (ES : slot' = Z.of_N slot).
          { destruct (Z.eq_dec slot' (Z.of_N slot)) as [E0|NEQ]; [exact E0| exfalso].
            pose proof (A_hsiteA.hs_rel_nth_errorA hp _ _ _ _ _ _ HSR3 NE') as (EK' & HP' & _ & _).
            apply (SWA3 (Z.to_nat slot') (N.to_nat slot) ltac:(lia) ltac:(lia) ltac:(lia)).
            - intros E0. pose proof (SLOTS3 (Z.to_nat slot') ltac:(lia)) as SRj. unfold LibRepA.slot_repA in SRj.
              destruct SRj as (KJ & _). rewrite E0 in KJ. cbn [LibRepA.kind_ofA] in KJ. lia.
            - rewrite <- nthN_nth, NTH. discriminate.
            - assert (E1 : nth_error (pws c1) (Z.to_nat slot') = Some pv) by (unfold pws; rewrite nth_error_map, NE'; reflexivity).
              assert (E2 : nth_error (pws c1) (N.to_nat slot) = Some pv) by (unfold pws; rewrite nth_error_map, NE1; reflexivity).
              rewrite (nth_error_nth _ _ _ E1), (nth_error_nth _ _ _ E2).
              reflexivity. }
          subst slot'.
          (* ---- the slot found: its n := n & ~DEF_USED ---- *)
          eapply (A_A13_walk.a13A_found FR1 fc6 (ac_s1 F) (V_A F) _ RNG1 m6 (Z.of_N slot) pv hnv (Z.land hnv (-257)) c1);
            [ exact V6 | exact WFC6 | exact V0 | exact V47 | exact MI6 | exact FV1 | lia
            | rewrite A4_hsetA.ZN_nat4h; exact NE1 | exact NR | ].
          intros m7 MU67 WM67 MI7 V7.
          rewrite A4_hsetA.ZN_nat4h in V7.
          set (c7 := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.VmCells.set_h c1
                       (set_nth (N.to_nat slot) (mv_h c1) (3, pv, Z.land hnv (-257)))) in *.
          set (d7 := A_refileS.refile_dA d1 slot (zr_strm zr) dsr (Z.land hnv (-257))) in *.
          set (W7 := [(V_A F + 24 * Z.of_N slot + 208, V_A F + 24 * Z.of_N slot + 216)]) in MU67.
          assert (WA7 : warmA F W7 []).
          { subst W7. apply warmA_cons_V; [lia| unfold A_V_SIZE; lia|]. apply warmA_nil. }
          assert (DW7 : forall A0 n0, A0 + n0 <= V_A F + 24 * Z.of_N slot + 208 \/ V_A F + 24 * Z.of_N slot + 216 <= A0 ->
                                      disjoint_from W7 A0 n0)
            by (intros A0 n0 H; subst W7; cbn [disjoint_from]; split; [lia| exact I]).
          assert (VBLK : forall b, In b (ac_lb F ++ LA3 ++ LBL3) ->
                           ab3_addr b + ab3_size b <= V_A F \/ V_A F + A_V_SIZE <= ab3_addr b).
          { intros b Hb.
            assert (IB : In (to_ablock b) (LBa F LA3 LBL3)) by (apply In_LBa_l; exact Hb).
            assert (IV : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA3 LBL3))
              by (apply In_LBa_fk; exact INF).
            assert (NEb : to_ablock b <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf))
              by (destruct b as [[p0 A0] k0]; discriminate).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP6 IB IV NEb)
              as D0.
            destruct b as [[p0 A0] k0].
            cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
              in D0.
            unfold ab3_addr, ab3_size, V_A in *. cbn [fst snd] in *. unfold A_V_OFF, A_V_SIZE in *. clear - D0 VSZ. lia. }
          assert (STK7 : stk psegs m7 (ac_lo F) (ac_sp F)).
          { eapply stk_transport_disjoint; [exact STK6| exact MU67| exact WM67|]. apply DW7. right. clear - VLO SLT.
            unfold VSIZE in *. lia. }
          assert (SO7 : stdout_file m7 (psa_so s1')).
          { eapply (A_hsiteA.stdout_file_munchA W7 m6 m7); [exact SO6| exact MU67| exact WM67| |]; apply DW7; left;
              clear - VIM; lia. }
          assert (SZ7 : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A).
          { unfold stk_shz0, shz0, u8ro in SZS6 |- *.
            eapply bytes_at_transport; [exact SZS6| exact MU67|].
            rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
            apply DW7. rewrite shadow_of_div. unfold amem_rng, SHB, HIGHMEM_LO, ARM_STACK_A, A_V_SIZE, VSIZE in *.
            clear - AL AH ALO ALS AAB AB47 RV VIM SLT VLO. Z.div_mod_to_equations. lia. }
          assert (DI7 : dinv d7).
          { subst d7. unfold A_refileS.refile_dA.
            apply ArmKitM2A.hstore_dinv; [exact DI1| reflexivity| unfold K_DEF; lia| exact NR]. }
          assert (SCR7 : scratch_okA m7 d7 LA3).
          { eapply (A_hsiteA.scratch_okA_munchA W7 m6 m7 _ d7 LA3); [exact SCR6| reflexivity| exact MU67| exact WM67| | | | |].
            1-4: apply DW7; left; clear - VIM; lia.
            intros bq Hbq. pose proof (VBLK bq ltac:(apply in_or_app; right; apply in_or_app; left; exact Hbq)) as VB.
            apply DW7. unfold A_V_SIZE in VB. clear - VB SLT. lia. }
          assert (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d7 c7).
          { pose proof REL3 as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18
                                & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
            subst d7 c7. unfold A_refileS.refile_dA. unfold vm_rel. cbn -[zlength set_nthN set_nth].
            repeat (split; [assumption|]). split; [| split; assumption].
            rewrite set_nthN_set_nth.
            apply A_hsiteA.hs_rel_putA; [exact HSR| first [rewrite LC1; lia| rewrite <- (hs_rel_length _ _ _ HSR); lia]|].
            cbn. split; [reflexivity|]. split; [first [exact HPV3| lia]|]. split; [lia| reflexivity]. }
          assert (PWS7 : pws c7 = pws c1).
          { subst c7. rewrite A_hsiteA.pws_set_hA, A_hsiteA.map_set_nthA. cbn [fst snd].
            apply A_hsiteA.set_nth_nth_errorA. rewrite nth_error_map, NE1. reflexivity. }
          assert (MC7 : MemInvAc LIB hp AI glob_shzA F RNG1 d7 s1' m7 c7).
          { apply (A_hputLA.minv_closeG hp AI glob_shzA GS_ACI ACI_FILE ACI_BUF _ LIB LR_FRAMEc
                     F RNG1 _ d7 s1' m6 m7 W7 c1 c7 LA3 LBL3 errv3 MO6n AOKs MU67 WM67 WA7 MI7 STK7 SO7 SZ7 SCR7 V7 REL7
                     (di_wf _ DI7));
              [ rewrite PWS7; exact LR6n | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
              | reflexivity ]. }
          (* ---- what the store kept ---- *)
          pose proof (A_minvA.presF_armA AI F RNG1 s1' LA3 LBL3 m6 m7 W7 [] HP6 AOKs MU67 WM67 WA7 (fun iv H => match H with end))
            as P67.
          assert (PR07 : presFA AI F (winVA F) m m7) by (eapply (ASpPres.presFA_trans AI F); [exact PR06| exact P67]).
          assert (AK7 : afkA F m7) by exact (ASpKitS.afk_keepVA AI F m6 m7 AOK P67 AK6).
          assert (FRC7 : rw_cells psegs m7 (ac_s1 F) (flo ++ C8 (wz hnv) :: fhi)).
          { eapply rw_cells_transport; [exact FRC6| exact MU67| exact WM67|]. rewrite FSZw. apply DW7. right.
            clear - VLO S1R SLT. unfold VSIZE in *. lia. }
          apply evt_done. rewrite RCZ.
          do 9 eexists. split; [reflexivity|].
          split; [exact MC7|]. split; [exact FRC7|]. split; [exact AK7|]. split; [exact PR07| rewrite PWS7; exact PWSL].
      + (* ======== the note: strm->adler, dsl_note, the clamp ======== *)
        intros ms9 (m9 & c9 & w10 & w11 & w13 & w14 & w15 & w16 & w17 & -> & MC9 & AF9 & AK9 & PR09 & PWS9).
        set (dR := A_refileS.refile_dA d1 slot (zr_strm zr) dsr hn') in *.
        (* ---- the slot's stream at m9: strm->adler and its shadow byte, in the footprint ---- *)
        destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 dR s1' m9 c9) MC9) as (LA9 & LBL9 & errv9 & MO9).
        pose proof MO9 as (_ & _ & _ & _ & _ & HP9 & LR9 & _).
        fold (LBa F LA9 LBL9) in HP9.
        destruct LR9 as (HA9 & LX9).
        pose proof LX9 as (_ & (_ & SLOTS9) & _).
        assert (NTHR : nthN slot (d_h dR) h_empty
                       = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn' |}).
        { subst dR. unfold A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA. apply A_hsiteA.nthN_set_nthN_sameA.
          rewrite HL3. lia. }
        pose proof (SLOTS9 (N.to_nat slot) ltac:(lia)) as SR9. rewrite <- !nthN_nth, NTHR, PWS9 in SR9.
        unfold LibRepA.slot_repA in SR9. cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR9.
        destruct SR9 as (_ & _ & (bi9 & Hbi9 & Epv9 & Hni9) & SREP9).
        assert (HbiL9 : In bi9 (ac_lb F ++ LA9 ++ LBL9))
          by (apply in_or_app; right; apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi9).
        pose proof (blkA_range AI _ _ _ F LA9 LBL9 m9 bi9 HP9 HbiL9) as (BR91 & BR92 & BR93).
        destruct bi9 as [[zp zA] zn]. unfold ab3_addr, ab3_size in Epv9, Hni9, BR91, BR92, BR93. cbn [fst snd] in Epv9, Hni9, BR91, BR92, BR93.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BR91.
        destruct (A6_setdictA.adler_of6A m9 _ HA9 pv (zr_strm zr) dsr SREP9 ltac:(lia)) as (CAD9 & SAD9 & ADR & _ & _).
        destruct (A_ksiteA.blk_factsK AI _ _ _ _ _ zp zA zn (pv + 96) 8 HP9 (In_LBa_l F LA9 LBL9 (zp, zA, zn) HbiL9)
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RQ96 & RQS96).
        assert (RS96 : rngF RNG1 (Z.shiftr (pv + 96) 3 + SHB) 1).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RQS96.
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RQS96| |];
            unfold SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - Epv9 Hni9 BR91;
            Z.div_mod_to_equations; lia. }
        (* ==== a13A_note: strm->adler behind its shadow check ; s8 = (rc != 0) ; jal dsl_note ==== *)
        eapply (A_A13_walk.a13A_note FR1 fc6 (ac_s1 F) (V_A F) _ RNG1 m9 pv (zr_rc zr) (zs_adler (zr_strm zr)));
          [ lia | lia | exact RCR | exact CAD9 | exact SAD9 | exact RQ96 | exact RS96 | ].
        replace (wz (if zr_rc zr =? 0 then 0 else 1)) with (wz (rc_okZ (zr_rc zr)))
          by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity).
        apply evt_done.
        (* ---- the model's d after hstore, its frame facts ---- *)
        assert (HNR' : 0 <= hn' < 2^64).
        { subst hn'. destruct (zr_rc zr =? Z_OK);
            [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.ZArmsDef2.land_lnot_u64 hnv DslZlib.DEF_USED HNR
                      ltac:(unfold DslZlib.DEF_USED; lia))| exact HNR]. }
        assert (DIR : dinv dR).
        { subst dR. unfold A_refileS.refile_dA. apply ArmKitM2A.hstore_dinv; [exact DI1| reflexivity| unfold K_DEF; lia| exact HNR']. }
        assert (MF6 : mfA 6 d dR).
        { replace 6 with (6 + 0) by reflexivity.
          eapply A8_axA.mfA_trans; [exact MF1| subst dR; apply A8_tailA.mfA_hputA; exact PC1| lia| lia]. }
        pose proof (ATopKitA.mf_of_mfA _ _ _ MF6) as MF0R.
        assert (PCR : d_pc dR <= d_fe dR) by exact (mf_pcfe _ _ _ MF0R).
        assert (OBR : d_out_bytes dR + 239 < 2^63)
          by (pose proof (mf_out_bytes _ _ _ MF0R) as Xa; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - Xa RM3; lia).
        set (line := P_A13_line.reset_line_r2 (zr_rc zr) (zs_adler (zr_strm zr))).
        assert (LL : 1 <= zlength line <= 239) by exact (P_A13_line.reset_line_r2_len _ _).
        (* ==== dsl_note(V, "def_reset rc=%d adler=%08lx\n", rc, adler) (NOTE) ==== *)
        apply A_hsiteA.implMDA_bindD_cps.
        eapply im_mono.
        { eapply (NOTE F RNG1 dR s1' m9 c9 P_A13_line.ZF_def_reset_r2 line
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (zr_rc zr);
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (zs_adler (zr_strm zr))]
                    A_A13_walk.A13A_FMT (ac_s1 F) []).
          - (* actx_siteA F *) exact AOKs.
          - (* fpA F RNG1 *) exact FP1.
          - (* MemInvAc at m9 *) exact MC9.
          - (* sm_free, class 0 *) exact SMF0.
          - (* sm_free, class 3 *) exact SMF3.
          - (* the note's stack room below sp *) unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A. clear - ESPn. lia.
          - (* sp + 8 * zlength stw <= ac_sp F - 32 *)
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength. cbn [length Z.of_nat]. clear - ESPn. lia.
          - (* sp mod 16 = 0 *) clear - A32 ESPn. Z.div_mod_to_equations. lia.
          - (* the stacked varargs: none *)
            cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil. clear - S1R. lia.
          - (* the format in the image *) vm_compute. reflexivity.
          - (* the arguments in a2, a3 *)
            cbn [A_nsiteS.args_staticA app].
            split; [apply A8_tailA.arg_iA; [exact RCR| reflexivity]|].
            split; [cbn [A_nsiteS.arg_staticA]; split; [exact ADR| rewrite MState.unsigned_lit by lia; reflexivity]| exact I].
          - (* the line renders *)
            exact (P_A13_line.zline_def_reset_r2 (zr_rc zr) (zs_adler (zr_strm zr)) RCR ADR).
          - (* no floating-point conversion *) vm_compute. reflexivity.
          - (* the line's length *) exact LL.
          - (* the line's bytes *) exact (P_A13_line.reset_line_r2_bytes _ _).
          - (* the output meter's room *) exact OBR.
          - (* frm0 *) exact FRM6. }
        cbv beta. intros [[] d11] s11' RNG11 ms11 (FPLE11 & PO11).
        destruct PO11 as (n0 & n1 & n2 & o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & n3 & n4 & n5 & n6 & FR11 & fc11 & m11 & ->
                          & FRM11 & Ed11 & MC11 & PR911 & MU11 & WM11 & KP11).
        cbn [snd] in Ed11. subst d11. cbn [fst snd]. cbv beta.
        change (A_nsiteS.vnote_dA true line dR) with (vnote_d true line dR) in *.
        assert (DI11 : dinv (vnote_d true line dR)) by (apply vnote_d_dinv; [clear - LL; lia| exact OBR| exact DIR]).
        assert (MF011 : mf 7 d (vnote_d true line dR)).
        { replace 7 with (6 + 1) by reflexivity.
          eapply mf_trans; [exact MF0R| apply vnote_d_mf; [clear - LL; lia| exact PCR]| lia| lia]. }
        assert (FPLE011 : fpk (ac_L F) RNG RNG11)
          by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE1| exact FPLE11]).
        assert (FP11 : fpA F RNG11)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG1 RNG11 RNG _ _ m AOKs HP FPLE11 FP1).
        (* ---- at m11: target_run's frame (at or above sp: the note keeps it), the locals, the preservation ---- *)
        assert (AF11 : aframeA F T X (wz hnv) sn st h2 fsv m11).
        { pose proof AF9 as AF9c. unfold aframeA in AF9c |- *.
          eapply A_hsiteA.rw_cells_agreeA; [exact AF9c|]. intros a Ha.
          rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X (wz hnv) sn st h2 fsv FSV) in Ha. apply KP11. clear - Ha S1R. lia. }
        assert (AK11 : afkA F m11) by exact (ASpKitS.afk_keepVA AI F m9 m11 AOK PR911 AK9).
        assert (PR011 : presFA AI F (winVA F) m m11) by (eapply (ASpPres.presFA_trans AI F); [exact PR09| exact PR911]).
        assert (RCV : 0 <= rc_okZ (zr_rc zr) < 2^64)
          by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); lia).
        (* ==== ret (rc_okZ rc): back from dsl_note (a13A_noted), the accounting tail's entry ==== *)
        apply A_hsiteA.implMDA_retD'.
        eapply (A_A13_walk.a13A_noted FR11 fc11 (ac_s1 F) (V_A F) _ RNG11 m11).
        eapply (clamp13A F RNG RNG11 d (vnote_d true line dR) s11' m m11 _ T X (wz hnv) sn st h2 fsv 7 (rc_okZ (zr_rc zr)));
          [ exact RCV | exact FPLE011 | exact FP11 | exact ESP | exact AOK | exact MC11 | exact AF11 | exact AK11
          | exact PR011 | exact DI11 | exact MF011 | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM11 ].
  Qed.
End Dreset13A.

(* ================= THE FORMS THE MACHINE RECORD ASKS AND THE ROW's FORM, IN THEIR OWN SECTION (as          's
   Reset15Ax): exit_kitA is a Variable of THIS Section only; the hypotheses are the core's, word for word, then BK13 /
   BKK13 (   ). ================= *)
Section Dreset13Ax.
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
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  Hypothesis Z13 : zstepD 13%N = ZArmsGen.op_def_reset_r2 (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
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
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis RESET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateReset_stmtA.

  (** the two forms, by the contract's own lifts *)
  Theorem dreset13_Ax : arm_stmtAx RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 13%N.
  Proof. apply arm_stmtAx_of. eapply dreset13_A; eassumption. Qed.
  Theorem dreset13_AxT : arm_stmtAxT RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 13%N.
  Proof. apply arm_stmtAxT_of. exact dreset13_Ax. Qed.

  (** the budget lift's two pure model facts for op 13 (   ; the composition discharges them,    ), at the start-state
      fact BudKeepC.PSd (every def slot's stream has its facts), NOT at (fun _ => True): PS is the start-state premise
      inside bud_keepA / blk_keepA, so True would ask the strongest keep, which the composition cannot prove; the placed
      instance lemmas for arm 13 are at PSd (BudConcA.bud_keep_13A, BlkConcA.blk_keep_13A). Edition 2 (          's
            , the     's check       ) *)
  Hypothesis BK13 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
                      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.BudKeepC.PSd 13%N.
  Hypothesis BKK13 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.BudKeepC.PSd 13%N.

  (**       Seg/A_A13.v edition 2's A_A13_stmt, its body word for word: the lift ArmBudAS.arm_stmtAxTSB_of at PSd, with
      the relation-to-PSd fact ZdBudLiftA.MPS_A (the row is at LIB / hpA) *)
  Theorem A_A13_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA exit_kitA 13%N.
  Proof.
    apply (ArmBudAS.arm_stmtAxTSB_of _ _ _ _ _ _ _ _ _ _ _ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec.BudKeepC.PSd 13%N).
    - intros F RNG d s m H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdBudLiftA.MPS_A. exact H.
    - apply ArmStmtAS.arm_stmtAxTS_of. exact dreset13_AxT.
    - exact BK13.
    - exact BKK13.
  Qed.

  (** THE ROW:       Seg/A_A13.v edition 2 *)
  Theorem A_A13_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A13.A_A13_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A13.A_A13_stmt. exact A_A13_body. Qed.
End Dreset13Ax.
