(*                        (WRITER under claim A_A26, owner          ;                                        ; cut agreed by
                       and                     ): THE TOP CORE OF ROW A_A26 (ASan arm 26, dsl.c OP_CHECKSUM, inlined in
   target_run of the r2 ASan pin): theorem arm26_A : ArmStmtA.arm_stmtA .. LIB hpA AI glob_shzA 26 (the plain form; the
   row A_A26 lifts it). r2 port of the 11-15         D17b/DUA/Sp/A26A.v arm26_A (l.117-371, replay count 0), re-fitted to
            's r2 walk (A26_segA         , A26_callsA         , A26_agreeA         , A26_seg2A, A26_tailA) and to the r2
   contract.
   PORT MAP (11-15 -> r2;        "PORTING 11-15 TOPS"):
   - the invariant: arm_stmtA's MemInvA (an exists over the VM record, then MemInvAc_iff) as 11-15's [c MC];
   - the op index: s4 at the entry (11-15 s5), parked by a26A_s2b in the frame word 424 (11-15: a26A_s1, word 496):
     the invariant is re-closed AFTER s2b (AFrameWA.aframe_set424A + A8_axA.ax8A_wrW), and the tail gets
     ax_424 X = 26 (11-15 ax_496);
   - a26A_s1 reads sc_in through the frame word 488 (P514; 11-15 464 / P508) and stores nothing;
   - a26A_s2a reads the shadow base from the frame word 456 (11-15 512);
   - s2b's memory change is V's cursor cell AND the frame word 424: split at the memory in between
     (A27_zsiteA.mix_split27, as A27_mutA), the cursor to A_inlrdA.bounded_close, the word to aframe_set424A;
   - the laws: RULING RA-2's LAWS (AsanLawsA_r2.asan_lawsA_r2: al_gs_frame / al_aci_file / al_aci_buf are 11-15's
     GS_ACI / ACI_FILE / ACI_BUF); the representation laws are the placed A_libfullA's;
   - the close at the shared rc-0 accounting piece A14_accA.A_ACC0 (target_run+0x2adc) with s8 FREE
     (A_tr_closeA.arm_selfQ8A; 11-15 arm_selfQA at +0x2b94), then A14_accA.accA_rc0 and A_tr_closeA.arm_cnt0_evtA, as
     the r2 row proof Pf/A_A14_proof l.160-180;
   - the 16-bit read lemma is A20_topPA.u16_two_u8A20 (imported; 11-15 kept a local u16_two_u8A26).
   The SKIP branch (sc_in NULL) is dead: the model's scratch test holds (A26_tailA.scr_cells26).
   Section hypotheses: the op equation Z26, LAWS, the stage site STAGE, the note site NSITE, GS_CK and the checksum
   call site CKA (the tail's). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteSo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_libfullA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_segA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_axA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A26_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_tailA A_tr_closeA AFrameWA ASpKit ASpKitS ASpPres A14_accA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_stageSo ArmKitM1A A_inlrdS A_inlrdA A_inlrdPA ASegKitA A38_kitA
     A27_zsiteA A_armexitA A20_topPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A26_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require CkCallA_r2 AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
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
Local Notation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation rng_sub := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub.
Local Notation evt_done := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
Ltac zl := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

(** sc_in's payload is a scratch interval (the 11-15 text's own lemma, statement and proof word for word) *)
Lemma scr_in26 : forall (LA LA0 : list ablk3) p1 p2 p3 p4 A1 A2 A3 A4,
  LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
  scr_ivsA LA [(A1 + 16, A1 + 16 + 8192)].
Proof.
  intros LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ->. intros iv [<-|[]].
  exists (p1, A1, 8208). unfold ab3_addr, ab3_size. cbn [fst snd]. split; [| lia].
  unfold scr_tailA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
  rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia.
  cbn. right; right; left; reflexivity.
Qed.

Section Arm26A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation AX8 := (ax8A LIB hp AI glob_shzA).
  (* the concrete representation's frame / VM / arena laws (the placed A_libfullA) *)
  #[local] Abbreviation LR_FRAMEc := A_libfullA.lr_frame_full.
  #[local] Abbreviation LR_VM := A_libfullA.lr_vm_full.
  #[local] Abbreviation LR_ARENA := A_libfullA.lr_arena_full.
  (** the arm family has op_checksum at index 26 (11-15's Z26, word for word) *)
  Hypothesis Z26 : zstepD 26%N = ZArmsGen.op_checksum psa_so set_so_psa.
  (** RULING RA-2: the ASan Section-variable laws, one bundle *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the sites: the stage (stage_bytes), the note (      's opened form) *)
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB hp AI glob_shzA.
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB hp AI glob_shzA.
  (** the crc tables' zero shadow, from the globals' shadow *)
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  (** the twelve checksum calls (                      rev 3, placed) *)
  Hypothesis CKA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.CkCallA_r2.ck_callA_r2.

  (** THE STATEMENT: the contract's arm_stmtA at k = 26, word for word *)
  Theorem arm26_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 26%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM.
    (* the laws: LAWS's fields (RA-2) *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_ACI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    (* ==== the split: the walk to the shared rc-0 accounting piece, then the close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_selfQ8A LIB hp AI glob_shzA F RNG 26%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                 A14_accA.A_ACC0 DSL_OK)).
    2: { (* ==== THE CLOSE at + 0x2adc (A14_accA.A_ACC0): the accounting's modify ; A14_accA.accA_rc0 ; the rc 0
                 counter entry to the join (A_tr_closeA.arm_cnt0_evtA); Pf/A_A14_proof l.160-180 at k = 26 ==== *)
         intros a d' s' RNG' ms' HQ.
         pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RVc & _).
         unfold A_tr_closeA.arm_selfQ8A in HQ. cbn [fst snd] in HQ.
         destruct HQ as (Xe & hve & h2e & me & ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                         & s2' & s3' & s5' & s8' & t3' & t4' & t5' & t6' & FRe & fce & -> & -> & E).
         destruct E as (FPK & RV6 & RS1 & MIe & AFe & AKe & PRe & DIe & AFRe & FCe).
         destruct MIe as [ce MCe].
         destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG' d' s' me ce) MCe) as (LAe & LBLe & errve & MOe).
         pose proof (ASpKit.minv_wfcA LIB hp AI glob_shzA F RNG' d' s' me ce LAe LBLe errve AOK MOe) as WFC.
         pose proof MOe as (Ve & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIm & _).
         unfold DslRunD.accountD. apply A_tr_closeA.implMDA_modifyA.
         unfold A_tr_closeA.arm_regs8A.
         eapply (A14_accA.accA_rc0 FRe fce (ac_s1 F) (V_A F) _ RNG' me ce (Z.of_N 26)
                   (A_tr_tailA.acct_digestA (mv_digest ce) (Z.of_N 26) 0));
           [ first [ lia | change (Z.of_N 26) with 26; lia ]
           | exact (A_tr_closeA.acct_digest_rc0A (mv_digest ce) (Z.of_N 26)) | exact WFC | exact Ve | exact MIm
           | exact RVc | exact RV6 | ].
         intros m' y10 y11 V' MI' MU' WM'.
         eapply (A_tr_closeA.arm_cnt0_evtA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                   F RNG RNG' 26%N d d' s' ce T Xe hve sn st h2e fsv m me m');
           [ exact AOK | exact ESP | exact FPK | exact RV6 | exact RS1 | exact MCe | exact AFe | exact AKe
           | exact PRe | exact DIe | exact AFRe | reflexivity | exact BOK | exact BLE | exact BSK | exact FCe
           | exact MU' | exact WM' | exact MI' | exact V' ]. }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    (* where V, target_run's frame and the fake frame lie (A38_kitA.layout38A, as A27_mutA) *)
    destruct (A38_kitA.layout38A F AOK ESP) as ((LO1 & S47 & ATL & S10) & FBL & VLO). unfold ARM_STACK_A in LO1.
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - LO1 ATL AL; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO LO1; lia).
    assert (AS1 : amem_rng (ac_s1 F) 704)
      by (unfold amem_rng; right; unfold HIGHMEM_LO in *; clear - LO1 S47 ATL AL; lia).
    (* THE FRAME's FOOTPRINT OVER THE CONTRACT SET: the words below the frame's last 32 bytes (fpA's first clause ends
       at al_top, and the contract gives ac_sp F - 32 <= al_top): o + 8 <= 672 *)
    assert (RFR : forall o, 0 <= o -> o + 8 <= 672 -> forall RNGx, fpA F RNGx -> rngF RNGx (ac_s1 F + o) 8).
    { intros o O1 O2 RNGx (FSTKx & _). eapply rng_sub; [exact FSTKx| unfold ARM_STACK_A in *; lia| lia]. }
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 26%N d) with (zstepD 26%N d).
    rewrite Z26, A26_modelA.op_checksumA_split.
    (* ---- the scratch at the entry: the model's test holds ; sc_in's payload at A1 + 16 ---- *)
    destruct (A26_tailA.scr_cells26 AI glob_shzA F RNG d s m c LA LBL errv MO0)
      as (ZIN & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & ELA & CIN & A10 & A1T).
    assert (L4 : (4 <= length LA)%nat) by (rewrite ELA, length_app; cbn [length]; lia).
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 : DS => (d_t d0, d0))); [intros sx; reflexivity|].
    cbn [fst snd]. cbv beta. rewrite ZIN. cbn [negb]. cbv beta iota.
    (* ---- the frame words the first walk reads ; sc_in's cell in the image ; the phase invariant at the entry ---- *)
    assert (C488 : rw_cells psegs m (ac_s1 F + 488) [C8 (wz A26_segA.A26_P514)])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 61%nat ltac:(lia) AF).
    assert (RSC : rngF RNG AddrA.d_sc_in 8).
    { eapply rng_sub; [exact FIMG| |]; vm_compute; discriminate. }
    assert (FSZ0 : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X hv sn st h2 fsv)) = 704)
      by (rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    assert (AX0 : AX8 F RNG m d d LA LBL (pws c) (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) 0 d s m c [] errv).
    { split; [exact MO0|]. split; [exact AF|]. split; [rewrite FSZ0; lia|].
      split; [unfold ARM_STACK_A in *; lia|].
      split; [intros a Ha HC; split; [reflexivity| auto]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [constructor; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI|]. split; [reflexivity|]. split; [exact LR|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH). }
    (* ==== a26A_s1: sc_in = [[S1 + 488] + 4] is non-NULL ; stage_bytes(V, sc_in, 8192, K_RAW) ==== *)
    apply A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 26%N) with A26_segA.A26_ENTRY.
    eapply (A26_segA.a26A_s1 FR fc (ac_s1 F) (V_A F) _ RNG m (A1 + 16));
      [ clear - A10 A1T AL AH; lia | exact C488 | exact (RFR 488 ltac:(lia) ltac:(lia) RNG FP)
      | exact CIN | exact RSC | ].
    (* ==== stage_bytes (A26_axA.ax26A_stage ; STAGE) ==== *)
    apply evt_done.
    unfold A26_modelA.s26A_bodyM.
    change (wz AddrA.f_stage_bytes) with (wz A_stageSo.A_STAGE).
    eapply (A26_axA.ax26A_stage LIB hp AI glob_shzA LR_FRAMEc STAGE F RNG m d d LA LBL (pws c) (ac_s1 F) _ 0 d s m c errv
              (A1 + 16));
      [ exact AX0
      | (* the owed bullet of the contract round (A26_axA: `sp <= ac_sp F - 32`): from the frame's own size *)
        clear - ESPn; lia
      | exact AOKs | exact FP | exact PLP | lia | exact CIN | lia | lia
      | exact (scr_in26 LA LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA)
      | unfold ARM_STACK_A, A_stageSo.STAGE_STACK_A in *; lia
      | clear - A32 ESPn; Z.div_mod_to_equations; lia
      | unfold A26_segA.A26_RET_STAGE; rewrite MState.unsigned_lit by (cbn; lia); reflexivity
      | exact FRM |].
    intros inb d1 RNG1 m2 c1 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR1 fc1 FPLE1 AX2 MH1 MA1 DK1 LEN1 BY1 DB1 FC1.
    cbv beta.
    assert (FP1 : fpA F RNG1) by (fpAk FPLE1; exact FP).
    assert (PLP1 : 0 < zlength (d_prog d1)) by (destruct DK1 as (KP & _); rewrite KP; exact PLP).
    assert (RDP : A_inlrdS.rd_piecesA F [(V_A F + 16, V_A F + 24)])
      by (unfold A_inlrdS.rd_piecesA; constructor; [left; cbn [fst snd]; lia| constructor]).
    pose proof AX2 as (MO2 & FRM2 & _). cbn [app] in MO2.
    (* the program (in the input buffer, a heap block below ATOP) lies below the stack floor *)
    assert (PGS : mv_prog c1 + mv_prog_len c1 <= ac_s1 F).
    { pose proof MO2 as (_ & REL2 & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & IB3_2 & _). fold (LBa F LA LBL) in HP2.
      pose proof REL2 as (EPAY2 & EPLN2 & _).
      destruct (blkA_range AI _ _ _ F LA LBL m2 (ac_buf F) HP2 ltac:(apply in_or_app; left; exact INB)) as (_ & _ & BTb2).
      rewrite EPAY2, EPLN2. clear - IB3_2 BTb2 ATL LO1. lia. }
    assert (C456_2 : rw_cells psegs m2 (ac_s1 F + 456) [C8 (wz SHB)])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m2 57%nat ltac:(lia) FRM2).
    assert (C424_2 : rw_cells psegs m2 (ac_s1 F + 424) [C8 (wz (ax_424 X))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m2 53%nat ltac:(lia) FRM2).
    (* ==== the cut: dsl_bounded(Lz, n): the model, the two inlined byte reads, ONE close ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG1 (DslPrimD.dsl_bounded DslZlib.Lz (lengthN inb))
             (ArmKitM1A.boundedDA (lengthN inb)));
      [intros st0; apply ArmKitM1A.dsl_bounded_runA|].
    pose proof (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG1 d1 s m2 c1 LA LBL errv AOKs FP1 MO2 PLP1)
      as (V1 & PB1 & MIr & PRE1 & PL1 & SZP1 & RV1 & RP1 & FV1 & FPg1 & FPS1 & _).
    set (P1 := to_bytes (d_prog d1)) in *.
    apply A_zallocA.implMDA_prefix.
    eapply (A26_segA.a26A_s2a FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 m2 (wz (zlength inb)) c1 P1);
      [ exact V1| exact PB1| exact MIr| exact PRE1| exact PL1| exact SZP1| exact RV1| exact RP1| exact FV1| exact FPg1
      | exact FPS1| exact S32 | exact S47 | exact VFR | exact C456_2 | exact (RFR 456 ltac:(lia) ltac:(lia) RNG1 FP1) |].
    intros ma y10 y13 Va PBa MIa SZPa MUa WMa.
    set (c1a := set_pc c1 (u8_pc c1)) in *.
    assert (C424a : rw_cells psegs ma (ac_s1 F + 424) [C8 (wz (ax_424 X))]).
    { eapply rw_cells_transport; [exact C424_2| exact MUa| exact WMa|]. cbn [disjoint_from].
      change (Z.of_nat (cells_size [C8 (wz (ax_424 X))])) with 8. unfold VSIZE in VLO.
      split; [right; clear - VLO LO1; lia| exact I]. }
    eapply (A26_segA.a26A_s2b FR1 fc1 (ac_s1 F) (V_A F) _ RNG1 ma (zlength inb) (u8_val c1 P1) (wz (ax_424 X)) c1a P1);
      [ exact Va| exact PBa| exact MIa| exact (u8_pre_next _ _ _ PRE1)| exact PL1| exact SZPa| exact RV1| exact RP1
      | exact FV1| exact FPg1| exact FPS1| exact S32 | exact S47 | exact VFR | exact C424a
      | exact (RFR 424 ltac:(lia) ltac:(lia) RNG1 FP1) | exact AS1 | left; exact PGS
      | zl; lia | exact (u8_val_range c1 P1) |].
    intros m3 V3 PB3 MI3 SZP3 C424c MUb WMb.
    apply evt_done. cbv beta.
    destruct (A20_topPA.u16_two_u8A20 c1 P1) as (EU16 & EC2). fold c1a in EU16, EC2.
    rewrite EC2 in V3.
    (* the two reads' memory change, split at the memory in between: V's cursor cell (the bounded close), then the
       frame word 424 (the op index; A27_zsiteA.mix_split27, as A27_mutA's split at 248) *)
    assert (MU23 : munch ([(V_A F + 16, V_A F + 24)] ++ [(ac_s1 F + 424, ac_s1 F + 432)]) m2 m3).
    { cbn [app]. eapply munch_trans; [| exact MUb]. eapply munch_weaken; [| exact MUa].
      unfold sub_fp. intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [exact Hx| exact I]. }
    assert (WM23 : wmono psegs m2 m3) by (eapply wmono_trans; [exact WMa| exact WMb]).
    destruct (A27_zsiteA.mix_split27 [(V_A F + 16, V_A F + 24)] m2 m3 (ac_s1 F + 424) (ac_s1 F + 432) MU23 WM23 MIr MI3)
      as (MUc1 & WMc1 & MIc1 & MUc2 & WMc2 & EQc).
    set (mI := A27_zsiteA.mix27 (ac_s1 F + 424) (ac_s1 F + 432) m2 m3) in *.
    assert (VI : VAT psegs mI (V_A F) (set_pc c1 (u16_pc c1 P1))).
    { unfold VAT in *. eapply A_armexitA.rw_cells_agreeA; [exact V3|]. intros a Ha. rewrite vcells_size in Ha.
      apply EQc; clear - Ha VLO LO1 S47 FBL; unfold VSIZE, V_A, A_V_OFF in *; lia. }
    destruct (A_inlrdA.bounded_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                (winVA F) (lengthN inb) F RNG1 m d d LA LBL (pws c) (ac_s1 F) _ 0 d1 s m2 mI c1 [] errv
                [(V_A F + 16, V_A F + 24)] (fun a H => H) AX2 AOKs ltac:(lia) VI MIc1 MUc1 WMc1 RDP) as (UV & AX3 & KS3).
    set (ct := fst (ArmKitM1A.boundedDA (lengthN inb) d1)) in *.
    set (d4 := snd (ArmKitM1A.boundedDA (lengthN inb) d1)) in *.
    cbv beta.
    (* ---- the frame word 424 := 26 (AFrameWA.aframe_set424A), the invariant re-closed at m3 (A8_axA.ax8A_wrW) ---- *)
    pose proof AX3 as (MO3 & FRM3 & _). cbn [app] in MO3.
    pose proof (AFrameWA.aframe_set424A F T X hv sn st h2 fsv mI m3 (Z.of_N 26) FRM3 MUc2 WMc2 C424c) as FRM4.
    set (X4 := AFrameWA.ascr_set424 X (Z.of_N 26)) in *.
    assert (AX4 : AX8 F RNG1 m d d LA LBL (pws c) (ac_s1 F) (aframe_cells (ac_fr F) T X4 hv sn st h2 fsv) 0 d4 s m3
                    (set_pc c1 (u16_pc c1 P1)) [] errv).
    { eapply (ax8A_wrW LIB hp AI glob_shzA) with (W := [(ac_s1 F + 424, ac_s1 F + 432)]) (S := []);
        first [ exact LR_FRAMEc | exact LR_VM | exact LR_ARENA | exact GS_ACI | exact ACI_FILE | exact ACI_BUF
              | exact AX3 | exact AOKs | exact L4 | exact MUc2 | exact WMc2 | exact MI3 | exact FRM4
              | (intros iv [])
              | (constructor; [left; cbn [fst snd]; lia| constructor])
              | (rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity) ]. }
    (* ---- the cut is (the 16-bit read) mod (n + 1) (n <= 8192, under the clamp) ---- *)
    assert (LN : Z.of_N (lengthN inb) = zlength inb)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl.DslLemmas.lengthN_length, nat_N_Z; zl; reflexivity).
    assert (N0 : 0 <= zlength inb) by (zl; lia).
    assert (CUT1 : Z.of_N ct = (u8_val c1a P1 * 256 + u8_val c1 P1) mod (zlength inb + 1)).
    { rewrite UV. unfold bounded_val, cap_clamp, DSL_BUF_MAX. rewrite EU16, LN.
      destruct (Z.ltb_spec 65536 (zlength inb)) as [G|G]; [exfalso; lia|]. f_equal; lia. }
    assert (CTL : Z.of_N ct <= zlength inb).
    { rewrite CUT1.
      pose proof (Z.mod_pos_bound (u8_val c1a P1 * 256 + u8_val c1 P1) (zlength inb + 1) ltac:(lia)). lia. }
    rewrite <- CUT1.
    (* ---- the staged bytes survive the two reads (V's cursor cell and the frame word 424 only) ---- *)
    assert (BY3 : bytes_at psegs m3 (A1 + 16) (to_bytes inb)).
    { destruct VFK as (cf & INF & VSZ).
      assert (HsL : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
      { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _). fold (LBa F LA LBL) in HP2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                    (In_LBa_l _ _ _ _ HsL) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DV.
      cbn in DV.
      assert (LTB : length (to_bytes inb) = length inb) by (unfold to_bytes; apply length_map).
      eapply bytes_at_transport; [exact DB1| exact MU23|]. rewrite LTB. cbn [app disjoint_from].
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. zl. repeat split; try exact I; lia. }
    (* ==== the tail (         's A26_tailA.p26o_tailA) ==== *)
    eapply (A26_tailA.p26o_tailA AI glob_shzA GS_ACI ACI_FILE ACI_BUF NSITE GS_CK CKA
              F RNG RNG1 m m m3 d d4 s (set_pc c1 (u16_pc c1 P1)) errv LA LBL (pws c) inb ct LA0 p1 p2 p3 p4 A1 A2 A3 A4
              T X4 hv sn st h2 fsv s0);
      [ exact AOK | exact ESP | exact FP | exact FPLE1 | exact FSV | exact AX4
      | intros a Ha HC; split; [reflexivity| auto] | exact AK | exact ROOM | reflexivity | exact ELA
      | exact BY3 | exact BY1 | exact LEN1 | exact CTL | exact FC1 ].
  Qed.
End Arm26A.
