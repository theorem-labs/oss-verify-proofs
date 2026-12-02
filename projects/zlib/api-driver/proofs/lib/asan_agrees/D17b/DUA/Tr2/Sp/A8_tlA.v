(*                      (row A_A08, the ASan twin of arm 8 on r2): THE r2 PORT of relabel e12's                         
   (        A8_tlA r1,       ; replay count 0) onto my r2 walk (A8_segD: a8A_sh a8A_nt a8A_nr; A8_segA: a8A_jn).
   [tail8A] RESTATED over r2: the register file at A8_SH is r2's (s2 = node + 84, s3 = the stream, s4 = &h->comment,
   s5 = the node, s6 = &h->name, s7 = shadow_of fr, s8 = the gz_header (node + 16), s9 = V + 576, s10 = V, s11 = V + 192;
   11-15: s2 = node, s3 = the op index, s8 = the stream, s9 = rewound); the frame facts are r2's: ax_168 = the shadow
   address of h->hcrc, ax_176 = &h->extra_len, ax_424 = 8 (the op index, which the join reloads), ax_248 = rewound (the
   note's reset flag, spilled before the header's grant) for 11-15's ax_160 / ax_224 / ax_240; arm_clampQA has no s10.
   PROOF CHANGES: a8A_sh reads no frame word (the header is in s8); a8A_nt reads 168 / 176 / 456 / 248 (11-15: 160 /
   240 / 512, the flag in s9); a8A_nr ends at the join A8_JN with s8 = (rc != 0), and a8A_jn reloads s4 = 8 from 424
   before the clamp (11-15: a8A_nr ended at the clamp entry). A_hputLA dropped (not cited). THE 11-15 HEADER FOLLOWS.
   r1 (      ,                 ,           ; G2 piece 3, the ASan ORIGINAL image; arm 8 [def_header], MINE). UNREAD.
   (r0 2497117e was red at its first sentence that names d_t: an Import of the printf texts after the DSL texts
   shadowed DState's d_t; r1 Requires them and names PA_i / PA_u / renders / the format by full paths.)
   Orig/DUA/Sp/A8_tlA.v: ARM 8's TAIL ON THE ORIGINAL, from deflateSetHeader's call (target_run + 0x5538,
   A8_segA.A8_SH) at       's phase invariant (the frame = the contract's 704 bytes at sp = s1) to       's walk
   post at the clamp entry: hd_new (the model; A8_nhA.a8A_newheadA files the record over the grown arena) ;
   deflateSetHeader(s, h) (the call's statement SH, its premises by A8_tailA.a8A_callpreA at sp = s1) ; the slot
   re-filed with the gzhead moved (A8_tailA.refile_defA_zok) ; rc on the stack at s1 - 16 (the invariant re-closed
   by A_minvA.minvc_close_armA) ; the note (NSITE, one stacked word) ; s6 = (rc != 0) ; the clamp entry
   (A_tr_closeA.arm_clampQ_introA + A38_kitA.endR38).
   THE PATCHED DUA/Sp/A8_tailA.v's [a8A_tailA] (l.841-1305) RESTATED OVER THE ORIGINAL's CODE: there is no pushed
   fake frame and no frame of dsl_step (target_run's own frame holds the scratch words: 160 = the shadow address
   of h->hcrc, 224 = h, 240 = &h->extra_len, 568 = the n want_def read), the walks are A8_segA.a8A_sh / a8A_nt /
   a8A_nr, and the end is the clamp entry, not dsl_step's exit.
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": the four shadow checks before the note's argument loads (the
   segment lemma a8A_nt walks the report branches as not taken). Nothing else.
   Section hypotheses: the image ranges (as A8_tailA's), NEW_HEAD (a law of the representation; Orig/DUA/LuNewHeadA),
   SH (deflateSetHeader's whole call), NSITE (the note site).
   No watched word. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader ZApiMisc DeflateGz Api14 DeflInvBk.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A_copyTA A8_tailA A8_axA A_wdsiteS A_ksiteA ShadowKitA ASegKitA ArmKitM1A ArmKitM2A ArmReadA A_tr_tailA A_tr_closeA AFrameWA ASpPres ASpKitS AFpZoneA ATopKitA A38_kitA A4_ubA A4_hsetA A8_segA A8_segD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A8_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS A8_b1A A8_nhA A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA.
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


Local Notation fpk_trans := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans.
(* the printf names by their full paths (an Import of the printf texts here would shadow DState's d_t) *)
Local Notation PA_i := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i.
Local Notation PA_u := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_u.
Local Notation renders := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_lines.renders.
Local Notation ZF_def_header_wb := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_header_wb.

Section Arm8TlA.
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
  #[local] Abbreviation AX8 := (A8_axA.ax8A LIB hp AI glob_shzA).
  (** the image ranges the closes read (the original image's literals in the last three) *)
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
  (** the new header's law at the library (a law of the representation: Orig/DUA/LuNewHeadA discharges it) *)
  Hypothesis NEW_HEAD : ZtLawsA.LU_NEW_HEAD_A ZdRepA.srep_defA ZiRepA.srep_infA.
  (** deflateSetHeader's whole call; the note site *)
  Hypothesis SH : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateSetHeader_stmtA.
  Hypothesis NSITE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.

  (** THE TAIL *)
  Lemma tail8A : forall (F : actxA) (RNG0 RNG : footprint) (m00 m0 : mem) (d00 d0 d2 : DS) (LA2 LBL : list ablk3)
      (ps : list Z) (T : atrsA) (X : ascrA) (sn st h2 : word) (fsv : list cell) (K : Z)
      (d : DS) (s : PStateA) (m : mem) (c : vmc) (pre : list ablk3) (errv : word) (p : aptrA) (A : Z) (slot : N) (hn : Z)
      (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv KT : Z)
      (text hcrc : bool) (time : Z) (os xf : N) (ex nm cm : option (list Z)) (exa nma cma : Z)
      (s0 : word) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 -> fpk (ac_L F) RNG0 RNG ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) K d s m c pre errv ->
    ax_168 X = Z.shiftr (A + 84) 3 + SHB -> ax_176 X = A + 48 -> ax_424 X = 8 -> ax_248 X = rewound ->
    cells_size fsv = 104%nat -> (4 <= length LA2)%nat ->
    presFA AI F (winVA F) m00 m0 -> afkA F m0 ->
    mfA KT d00 d -> 0 <= KT -> 239 * (KT + 1) <= ARM_OUT_MAX -> arm_room d00 ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot ps 0 = pv ->
    0 <= hn < 2^64 -> (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) ->
    A8_axA.a8A_bufsA pre (p, A, 96) m ex nm cm exa nma cma ->
    (forall l, nm = Some l -> In 0 l) -> (forall l, cm = Some l -> In 0 l) ->
    rw_cells psegs m (A + 16) (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) exa
                                (match ex with Some l => zlength l | None => 0 end) nma cma (Z.b2z hcrc)) ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    implMDA RNG (a8A_tailM slot hn ds1 z1 hn1 rewound (a8A_gzh text time os xf hcrc ex nm cm) d) s
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG0 8%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               (wz (A + 84)) (wz pv) (wz (A + 72)) (wz A) (wz (A + 56)) (wz (shadow_of (ac_fr F))) (wz (A + 16))
               (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31)
          FR (wz A8_segA.A8_SH) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m0 d00 d0 d2 LA2 LBL ps T X sn st h2 fsv K d s m c pre errv p A slot hn ds1 z1 hn1 rewound pv KT
           text hcrc time os xf ex nm cm exa nma cma s0 FR fc
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
           AOK ESP FP FPLE AX E168 E176 E424 E248 FSV L4 PR00 AK0 MFT KT0 KTB ROOM SLT NTH PWSL HNR RST RWR BUFS NULN NULC
           HC TMR OSR XFR FC.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    assert (FP2 : fpA F RNG)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG0 RNG RNG _ _ m AOKs HP FPLE FP).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RVV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof FP2 as (RSTK & RSTKS & _).
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (S0' : 0 <= ac_s1 F) by (clear - S1R; lia).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP2) as (RSo & RIMG).
    pose proof BUFS as (qe & qn & qc & EPRE & OE & ON & OC).
    assert (INH : In (p, A, 96) pre)
      by (rewrite EPRE; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    destruct (A8_axA.hdr_factsA AI F RNG s pre LA2 LBL m p A HP INH) as (HA16 & HTOP & H16 & HSH & HRNG & HRNGS & HSHZ).
    destruct (A8_b1A.hdr8_factsA AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps _ _ K d s m c _ errv p A AX INH AOK ESP)
      as (AMR & PS1 & VP & SHV & HR & HRS).
    assert (AFm : aframeA F T X (wz hn) sn st h2 fsv m) by exact FRM.
    assert (AKm : afkA F m) by exact (ASpKitS.afk_keepVA AI F m0 m AOK PR0 AK0).
    (* ---- the new header record over the whole arena (no machine step) ---- *)
    pose proof (A8_nhA.a8A_newheadA AI glob_shzA NEW_HEAD F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d s m c pre errv p A
                  text hcrc time os xf ex nm cm exa nma cma AX AOKs L4 BUFS HC TMR OSR XFR) as NH.
    cbv zeta in NH. destruct NH as (HA' & HA'0 & HID0 & LXa & HIN & HLK & HNIB).
    set (gh := a8A_gzh text time os xf hcrc ex nm cm) in *.
    set (hid := zt_next_hid (d_t d)) in *.
    set (tn1 := snd (zt_new_head (d_t d) gh)) in *.
    set (D1 := sd_t d tn1) in *.
    rewrite <- PWS in LXa.
    (* ---- the model: hd_new; deflateSetHeader's result named ---- *)
    unfold a8A_tailM. apply A8_nhA.implMDA_hd_newA. change (zt_next_hid (d_t d)) with hid.
    change (sd_t d (snd (zt_new_head (d_t d) gh))) with D1. cbv beta.
    destruct (deflateSetHeader_m ds1 hid) as [ds2 rcv] eqn:EDSH. cbv beta iota.
    pose proof (A8_nhA.dsh_factsA _ _ _ _ EDSH) as (EBLK & DSH).
    assert (RCV : rcv = Z_OK \/ rcv = Z_STREAM_ERROR) by (destruct DSH as [(_ & ->)|(_ & ->)]; auto).
    (* ---- the opened invariant at D1 (only the tables changed) ---- *)
    assert (WF1 : vm_wf D1) by (destruct WF; constructor; assumption).
    assert (DI1 : dinv D1).
    { destruct DI as [DW DL DA DH0 DB DIDS]. constructor; [exact WF1| exact DL| exact DA| exact DH0| exact DB| exact DIDS]. }
    assert (MO1 : MemInvAo LIB hp AI glob_shzA F RNG D1 s m c (pre ++ LA2) LBL errv).
    { split; [exact V|]. split; [exact REL|]. split; [exact WF1|]. split; [exact CH|]. split; [exact SCR|].
      split; [exact HP|]. split; [exists HA'; exact LXa|]. split; [exact AEF|]. split; [exact SO|].
      split; [exact PAY|]. split; [exact CFG|]. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [exact ERR|]. split; [exact SPC|]. split; [exact MI|]. split; [exact STK|]. split; [exact AUX|].
      split; [exact RT|]. split; [exact SZS|]. split; [exact SW|]. split; [exact SZV|]. split; [exact GS|].
      split; [exact VH| exact PEN]. }
    assert (NTH1 : nthN slot (d_h D1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |})
      by (change (d_h D1) with (d_h d); rewrite EH; exact NTH).
    assert (PWSL1 : nthN slot (pws c) 0 = pv) by (rewrite PWS; exact PWSL).
    (* ==== A8_SH: deflateSetHeader(s, h) ==== *)
    pose proof (A8_tailA.a8A_callpreA AI glob_shzA F RNG D1 s m c (pre ++ LA2) LBL errv HA' slot z1 ds1 hn1 pv
                  (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.SETHEADER_STACK_A
                  (wz A8_segA.A8_RET_SH) fc AOKs FP2 MO1 LXa SLT NTH1 PWSL1
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.SETHEADER_STACK_A; lia)
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.SETHEADER_STACK_A;
                        clear - ESPn; lia)
                  ltac:(clear - ESPn; lia)
                  ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia) ltac:(vm_compute; reflexivity) FC)
      as (SR1 & ZP1 & SA1 & ZF1).
    apply im_prefix.
    (* r2: a0 = s (s3), a1 = the gz_header (s8): no frame word *)
    eapply (A8_segD.a8A_sh FR fc (ac_s1 F) (V_A F) _ RNG m (wz pv) (wz (A + 16))).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (SH RNG (LibRepA.bmapA (d_blocks D1) LBL) HA' m FR fc) with (lo := ac_lo F) (pv := pv) (hp := A + 16)
        (hid := hid) (z := z1) (ds := ds1);
        [ exact SR1 | exact ZP1 | exact SA1 | exact ZF1 | exact HID0 | exact HA'0 | clear - HA16 HTOP AH; lia ]. }
    cbv beta. intros ms8 PO8. rewrite EDSH in PO8. cbv beta iota in PO8.
    destruct PO8 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc8 & m8 & -> & FRM8
                     & RCR & MU78 & WM78 & MI8 & RT8 & ST8 & SZ8 & SREP8).
    rewrite !unsigned_lit in MU78, ST8, SZ8 by (clear - S1R; lia).
    set (L1 := LibRepA.bmapA (d_blocks D1) LBL) in *.
    (* ---- the slot re-filed (refile_defA_zok: the gzhead is now hid, or unchanged) ---- *)
    pose proof LXa as (_ & _ & _ & _ & _ & _ & H16' & _ & _ & ZTI1 & _).
    assert (OK0 : LibRepA.zt_slot_okA (d_t D1) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |}).
    { apply (A_refileA.zt_slot_ok_refileA D1 (nth (N.to_nat slot) (d_h D1) h_empty) z1 ds1 z1 ds1 hn1 ZTI1).
      - apply nth_In. rewrite H16'. lia.
      - rewrite <- nthN_nth, NTH1. reflexivity.
      - reflexivity.
      - rewrite <- nthN_nth, NTH1. cbn [h_n]. auto. }
    assert (ZOK : LibRepA.zt_slot_okA (d_t D1) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}).
    { destruct DSH as [(-> & _)|(-> & _)]; [| exact OK0].
      unfold LibRepA.zt_slot_okA in OK0 |- *. cbn [h_p h_n] in OK0 |- *. split.
      - right. change (ds_gzhead (set_gzhead ds1 hid)) with hid. change (d_t D1) with tn1.
        split; [exact HIN|]. rewrite HLK. split; [apply A8_nhA.a8A_gzh_nulA; assumption|].
        split; [apply A8_nhA.a8A_gzh_xlenA| exact HNIB].
      - exact (A_deffU.dho_newrec _ hn1 ds1 (set_gzhead ds1 hid) (proj2 OK0) RST eq_refl eq_refl). }
    assert (FW1 : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileS.strm_XA L1 pv ds1 a)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA L1 (LibRepA.def_blksA ds1))).
    { apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
      split; [exact Hb|]. split; [exact E| exact Ha]. }
    assert (BLK1 : forall b blk, In b (LibRepA.def_blksA ds1) -> L1 b = Some blk -> In blk LBL)
      by (intros b blk _ E; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)).
    assert (FWB : Forall (fun iv : Z * Z => exists b, In b ((pre ++ LA2) ++ LBL) /\ ab3_addr b <= fst iv
                                                    /\ snd iv <= ab3_addr b + ab3_size b)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA L1 (LibRepA.def_blksA ds1))).
    { apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. exists blk.
      split; [apply in_or_app; right; exact (BLK1 b blk Hb E)| cbn [fst snd]; lia]. }
    assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrA.img_hi <= fst iv)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA L1 (LibRepA.def_blksA ds1))).
    { apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
      pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m blk HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLK1 b blk Hb E))) as (X1 & _ & X2).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in X1. clear - X1 X2. lia. }
    pose proof (A8_tailA.call_frame_okA AI F RNG s (pre ++ LA2) LBL m m8 _ _ (ac_s1 F) AOKs HP MU78 WM78 FW1
                  ltac:(clear - ESPn; lia)) as ZPC.
    pose proof (A8_tailA.call_heapA AI F RNG s (pre ++ LA2) LBL m m8 _ (ac_s1 F) AOKs HP MU78 WM78 FWB
                  ltac:(clear - S1R ESPn; lia)) as HP8.
    assert (AEF8 : aef_cells psegs PAEF_BLOCK PAEF_EXT m8 D1).
    { eapply (ATopKitA.aef_cells_munchNA _ m m8 D1 AEF MU78 WM78).
      apply Forall_app. split; [eapply Forall_impl; [| exact FWL]; intros iv X0; exact (proj2 X0)|].
      constructor; [cbn [fst snd]; clear - S1R AL; lia| constructor]. }
    destruct (A8_tailA.refile_defA_zok AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                ACI_SSP ACI_BUFH ACI_RSEG F RNG D1 s m m8 c (pre ++ LA2) LBL errv HA' slot z1 z1 ds1 ds2 hn1 hn1 pv
                (ac_s1 F) AOKs MO1 LXa DI1 SLT NTH1 PWSL1 ltac:(clear - S1R; lia) ltac:(clear - ESPn; lia)
                ZPC HP8 AEF8 MI8 RT8 ST8 SREP8 EBLK ZOK) as (MO8 & PR8 & DI8 & LX8).
    set (D2 := A_refileS.refile_dA D1 slot z1 ds2 hn1) in *.
    assert (MO8' : MemInvAo LIB hp AI glob_shzA F RNG D2 s m8 c (pre ++ LA2) LBL errv) by exact MO8.
    clear MO8.
    (* ---- the model: hstore (no machine step) ---- *)
    apply evt_done.
    unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta. change (sd_h D1 _) with D2.
    pose proof MO8' as (V8 & REL8 & WF8 & CH8 & SCR8 & HP8' & LR8 & AEF8' & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & SPC8
                        & MI8' & STK8 & AUX8 & RT8' & SZS8 & SW8 & SZV8 & GS8 & VH8 & PEN8).
    fold (LBa F (pre ++ LA2) LBL) in HP8'.
    (* ---- what the call kept: target_run's frame, the locals, the header's cells ---- *)
    assert (AF8 : aframeA F T X (wz hn) sn st h2 fsv m8).
    { apply (A4_ubA.aframe_keep4A F T X (wz hn) sn st h2 fsv _ m m8 FSV AFm MU78 WM78).
      apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
      - eapply Forall_impl; [| exact FWL]. intros iv (Xa & Xb). right. clear - Xa S1R. lia.
      - constructor; [cbn [fst snd]; right; lia| constructor]. }
    assert (AK8 : afkA F m8) by exact (ASpKitS.afk_keepVA AI F m m8 AOK PR8 AKm).
    assert (HC8 : rw_cells psegs m8 (A + 16) (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) exa
                                              (match ex with Some l => zlength l | None => 0 end) nma cma (Z.b2z hcrc))).
    { eapply rw_cells_transport; [exact HC| exact MU78| exact WM78|]. rewrite a8A_hcells_size.
      apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
      - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
        pose proof (A8_nhA.pre_lbl_apartA AI F RNG s pre LA2 LBL m (p, A, 96) blk HP INH (BLK1 b blk Hb E)) as X0.
        revert X0. unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
      - constructor; [cbn [fst snd]; left; clear - HTOP S1R; lia| constructor]. }
    destruct (A8_axA.hdr_factsA AI F RNG s pre LA2 LBL m8 p A HP8' INH) as (_ & _ & _ & _ & _ & _ & HSHZ8).
    pose proof (A8_nhA.rw_cells_atA _ _ _ HC8 6 _ _ eq_refl) as C48.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HC8 8 _ _ eq_refl) as C56.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HC8 11 _ _ eq_refl) as C72.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HC8 13 _ _ eq_refl) as C84.
    lazymatch type of HC8 with
    | rw_cells _ _ _ ?hcs =>
        change (Z.of_nat (cells_size (firstn 6 hcs))) with 32 in C48;
        change (Z.of_nat (cells_size (firstn 8 hcs))) with 40 in C56;
        change (Z.of_nat (cells_size (firstn 11 hcs))) with 56 in C72;
        change (Z.of_nat (cells_size (firstn 13 hcs))) with 68 in C84
    end.
    replace (A + 16 + 32) with (A + 48) in C48 by lia.
    replace (A + 16 + 40) with (A + 56) in C56 by lia.
    replace (A + 16 + 56) with (A + 72) in C72 by lia.
    replace (A + 16 + 68) with (A + 84) in C84 by lia.
    (* r2: the frame words the note's arguments read: 168, 176, 456 (SHB), 248 (the reset flag) *)
    assert (C168 : rw_cells psegs m8 (ac_s1 F + 168) [C8 (wz (Z.shiftr (A + 84) 3 + SHB))])
      by (rewrite <- E168; exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m8 21%nat ltac:(lia) AF8)).
    assert (C176 : rw_cells psegs m8 (ac_s1 F + 176) [C8 (wz (A + 48))])
      by (rewrite <- E176; exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m8 22%nat ltac:(lia) AF8)).
    assert (C456 : rw_cells psegs m8 (ac_s1 F + 456) [C8 (wz SHB)])
      by exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m8 57%nat ltac:(lia) AF8).
    assert (C248 : rw_cells psegs m8 (ac_s1 F + 248) [C8 (wz rewound)])
      by (rewrite <- E248; exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m8 31%nat ltac:(lia) AF8)).
    assert (C568 : rw_cells psegs m8 (ac_s1 F + 568) [CB 8 (le8 (wz hn))]).
    { pose proof AF8 as AF8c. unfold aframeA, aframe_cells in AF8c.
      pose proof (proj1 (rw_app psegs m8 (ac_s1 F) (aflo_cells (ac_fr F) T X) (C8 (wz hn) :: afhi_cells sn st h2 fsv)) AF8c)
        as [_ Fh].
      change (Z.of_nat (cells_size (aflo_cells (ac_fr F) T X))) with 568 in Fh.
      pose proof (proj1 (proj1 (rw_app psegs m8 (ac_s1 F + 568) [C8 (wz hn)] (afhi_cells sn st h2 fsv)) Fh)) as F568.
      pose proof (rw_cells_merge psegs m8 (ac_s1 F + 568) [] [C8 (wz hn)] [] F568) as F568'.
      cbn [cells_size csize cells_bytes cbytes app Nat.add] in F568'. rewrite app_nil_r in F568'. exact F568'. }
    destruct (stk_split psegs m8 (ac_lo F) (ac_s1 F - 8) (ac_s1 F) ST8 ltac:(clear - S1R; lia)) as [ST8a _].
    destruct (stk_carve psegs m8 (ac_lo F) (ac_s1 F - 8) 8 ST8a ltac:(clear - S1R; lia)) as [_ (j16 & C16)].
    replace (ac_s1 F - 8 - Z.of_nat 8) with (ac_s1 F - 16) in C16 by lia.
    (* the field values' ranges *)
    assert (ELR : 0 <= (match ex with Some l => zlength l | None => 0 end) <= 256).
    { destruct ex as [l|]; [destruct OE as (_ & _ & _ & _ & _ & _ & X0); unfold zlength in *; lia| lia]. }
    assert (OBR : forall q o a, (forall b, In b q -> In b pre) -> A8_axA.obufA q o a m -> 0 <= a < 2^64).
    { intros q [l|] a SUB OB; [| destruct OB as (_ & ->); lia].
      destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m q (Some l) a HP AOKs SUB OB ltac:(discriminate))
        as (b & _ & _ & -> & Sb & B0 & BT). unfold A8_nhA.olenA in Sb. lia. }
    assert (SUBN : forall b, In b qn -> In b pre)
      by (intros b Hb; rewrite EPRE; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SUBC : forall b, In b qc -> In b pre) by (intros b Hb; rewrite EPRE; apply in_or_app; left; exact Hb).
    pose proof (OBR _ _ _ SUBN ON) as NMR. pose proof (OBR _ _ _ SUBC OC) as CMR.
    (* ==== a8A_nt: the note's arguments ; rc on the stack ==== *)
    apply im_prefix.
    eapply (A8_segD.a8A_nt FR fc8 (ac_s1 F) (V_A F) _ RNG m8 A hn
              (match ex with Some l => zlength l | None => 0 end) nma cma (Z.b2z hcrc) (wz rcv) (wz rewound) j16);
      [ exact AMR | exact S32 | exact S47 | clear - HTOP S1R; lia | exact HNR | clear - ELR; lia | exact NMR | exact CMR
      | destruct hcrc; cbn; lia | exact MI8 | exact C168 | exact C176 | exact C456 | exact C568 | exact C248
      | exact C48 | exact C56 | exact C72 | exact C84
      | replace (A + 48) with (A + 16 + 32) by lia; exact (HSHZ8 32 ltac:(lia))
      | replace (A + 56) with (A + 16 + 40) by lia; exact (HSHZ8 40 ltac:(lia))
      | replace (A + 72) with (A + 16 + 56) by lia; exact (HSHZ8 56 ltac:(lia))
      | replace (A + 84) with (A + 16 + 68) by lia; exact (HSHZ8 68 ltac:(lia))
      | exact C16
      | apply RSo; lia | apply RSo; lia | apply RSo; lia | apply RSo; lia | apply RSo; lia
      | exact (HR 48 40 ltac:(lia) ltac:(lia) ltac:(lia))
      | exact (HRS 48 ltac:(lia)) | exact (HRS 56 ltac:(lia)) | exact (HRS 72 ltac:(lia)) | exact (HRS 84 ltac:(lia))
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RSTK| clear - S1R; lia| clear - TOP ESPn; lia]
      | ].
    intros m9 MU89 WM89 MI9 RC9.
    set (W0 := [(ac_s1 F - 16, ac_s1 F - 8)]) in MU89.
    assert (DW0 : forall A0 n0, A0 + n0 <= ac_s1 F - 16 \/ ac_s1 F - 8 <= A0 -> disjoint_from W0 A0 n0).
    { intros A0 n0 H. unfold W0. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (WA0 : warmA F W0 []).
    { unfold W0. apply warmA_cons_stk; [clear - S1R; lia| clear - ESPn; lia|]. apply warmA_nil. }
    (* ---- the invariant at m9 (the rc store at s1 - 16, inside the free stack) ---- *)
    destruct (stk_split psegs m8 (ac_lo F) (ac_s1 F - 16) (ac_sp F) STK8 ltac:(clear - S1R ESPn; lia)) as [S8a S8b].
    destruct (stk_split psegs m8 (ac_s1 F - 16) (ac_s1 F - 8) (ac_sp F) S8b ltac:(clear - ESPn; lia)) as [_ S8c].
    assert (S9a : stk psegs m9 (ac_lo F) (ac_s1 F - 16))
      by (eapply stk_transport_disjoint; [exact S8a| exact MU89| exact WM89| apply DW0; left; lia]).
    assert (S9c : stk psegs m9 (ac_s1 F - 8) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact S8c| exact MU89| exact WM89| apply DW0; right; lia]).
    assert (S9b : stk psegs m9 (ac_s1 F - 16) (ac_s1 F - 8)).
    { pose proof (stk_of_rw_cells psegs m9 _ _ RC9) as X0. cbn [cells_size csize Nat.add] in X0.
      replace (ac_s1 F - 8) with (ac_s1 F - 16 + Z.of_nat 8) by lia. exact X0. }
    assert (ST9F : stk psegs m9 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact S9a| eapply stk_merge; [exact S9b| exact S9c| clear - ESPn; lia]| clear - S1R ESPn; lia]. }
    assert (SO9 : stdout_file m9 (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W0 m8 m9); [exact SO8| exact MU89| exact WM89| |]; apply DW0; left;
        clear - S1R FBL AL AH; lia. }
    assert (SZ9 : stk_shz0 psegs m9 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in *.
      eapply bytes_at_transport; [exact SZS8| exact MU89|]. rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
      apply DW0. left. rewrite shadow_of_div. unfold ARM_STACK_A, SHB, HIGHMEM_LO in *. clear - AL AH ALO ALS AAB AB47 ESPn S1R.
      Z.div_mod_to_equations; lia. }
    assert (SCR9 : scratch_okA m9 D2 (pre ++ LA2)).
    { eapply (A_hsiteA.scratch_okA_munchA W0 m8 m9 D2 D2 (pre ++ LA2)); [exact SCR8| reflexivity| exact MU89| exact WM89| | | | |].
      1-4: apply DW0; left; clear - S1R FBL AL AH; lia.
      intros b Hb. pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m8 b HP8'
                                 ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (_ & _ & BT).
      apply DW0. left. clear - BT S1R. lia. }
    assert (V9 : VAT psegs m9 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V8| exact MU89| exact WM89|]. rewrite vcells_size. apply DW0. left.
      clear - VLO S1R. lia. }
    assert (MC9 : MemInvAc LIB hp AI glob_shzA F RNG D2 s m9 c).
    { apply (A_minvA.minvc_close_armA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
               F RNG D2 D2 s s m8 m9 W0 [] c c (pre ++ LA2) LBL errv MO8' AOKs MU89 WM89 WA0);
        [ intros iv [] | exact MI9 | exact ST9F | exact SO9 | reflexivity | exact SZ9 | exact SCR9 | exact V9 | exact REL8
        | exact WF8 | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity ]. }
    pose proof (A_minvA.presF_armA AI F RNG s (pre ++ LA2) LBL m8 m9 W0 [] HP8' AOKs MU89 WM89 WA0
                  (fun iv H => match H with end)) as P89.
    assert (AF9 : aframeA F T X (wz hn) sn st h2 fsv m9).
    { apply (AFrameWA.aframe_keepA F T X (wz hn) sn st h2 fsv W0 m8 m9 FSV AF8 MU89 WM89).
      apply DW0. right. lia. }
    assert (AK9 : afkA F m9) by exact (ASpKitS.afk_keepVA AI F m8 m9 AOK P89 AK8).
    (* ==== the note (NSITE) ==== *)
    apply evt_done.
    set (nmf := match gzh_name gh with Some _ => 1 | None => 0 end).
    set (cmf := match gzh_comment gh with Some _ => 1 | None => 0 end).
    set (line := A8_nhA.a8A_line (WB_OF hn) (gzh_extra_len gh) nmf cmf (gzh_hcrc gh) rewound rcv).
    apply A_hsiteA.implMDA_bindD_cps.
    assert (WBR : -2^31 <= WB_OF hn < 2^31).
    { unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hn (2^8) ltac:(lia)). lia. }
    assert (WBE : WB_OF hn = hn mod 256 - 64).
    { unfold WB_OF, WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
    assert (NMB : Z.b2z (0 <? nma) = nmf).
    { unfold nmf, gh, a8A_gzh. cbn [gzh_name]. destruct nm as [l|].
      - destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qn (Some l) nma HP AOKs SUBN ON
                    ltac:(discriminate)) as (b & _ & _ & -> & Sb & B0 & _).
        rewrite (proj2 (Z.ltb_lt 0 (ab3_addr b + 16))) by lia. reflexivity.
      - destruct ON as (_ & ->). reflexivity. }
    assert (CMB : Z.b2z (0 <? cma) = cmf).
    { unfold cmf, gh, a8A_gzh. cbn [gzh_comment]. destruct cm as [l|].
      - destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qc (Some l) cma HP AOKs SUBC OC
                    ltac:(discriminate)) as (b & _ & _ & -> & Sb & B0 & _).
        rewrite (proj2 (Z.ltb_lt 0 (ab3_addr b + 16))) by lia. reflexivity.
      - destruct OC as (_ & ->). reflexivity. }
    assert (ELE : gzh_extra_len gh = match ex with Some l => zlength l | None => 0 end) by reflexivity.
    assert (HCE : gzh_hcrc gh = Z.b2z hcrc) by (unfold gh, a8A_gzh; cbn [gzh_hcrc]; destruct hcrc; reflexivity).
    assert (RCR' : -2^31 <= rcv < 2^31) by (destruct RCV as [-> | ->]; unfold Z_OK, Z_STREAM_ERROR; lia).
    assert (NMR' : -2^31 <= nmf < 2^31) by (unfold nmf; destruct (gzh_name gh); lia).
    assert (CMR' : -2^31 <= cmf < 2^31) by (unfold cmf; destruct (gzh_comment gh); lia).
    assert (REN : renders ZF_def_header_wb [PA_i (WB_OF hn); PA_u (gzh_extra_len gh); PA_i nmf; PA_i cmf; PA_i (gzh_hcrc gh);
                                            PA_i rewound; PA_i rcv] line).
    { (* r2 speed (    ; the bracket was 2.93 s u): one sentence per premise, the lia's with clear - *)
      unfold line, A8_nhA.a8A_line, nl. apply A8_zlines.zline_def_header.
      1: exact WBR. 1: rewrite ELE; clear - ELR; lia. 1: exact NMR'. 1: exact CMR'.
      1: rewrite HCE; destruct hcrc; cbn; clear - RWR; lia. 1: clear - RWR; lia. exact RCR'. }
    assert (LL : zlength line <= 239) by exact (proj2 (A8_nhA.a8A_line_len _ _ _ _ _ _ _)).
    assert (OB2 : d_out_bytes D2 + 239 < 2^63).
    { change (d_out_bytes D2) with (d_out_bytes d). pose proof (mfa_out_bytes _ _ _ MFT) as X0.
      clear - X0 KTB KT0 RM1 RM2 RM3. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    eapply im_mono.
    { eapply (NSITE F RNG D2 s m9 c ZF_def_header_wb line
                [PA_i (WB_OF hn); PA_u (gzh_extra_len gh); PA_i nmf; PA_i cmf; PA_i (gzh_hcrc gh); PA_i rewound; PA_i rcv]
                A8_segA.A_FMT_def_headerA (ac_s1 F - 16) [wz rcv]).
      - exact AOKs.
      - exact FP2.
      - exact MC9.
      - exact SMF0.
      - exact SMF3.
      - unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. clear - ESPn. lia.
      - match goal with |- _ + 8 * ?z <= _ => change z with 1 end. clear - ESPn. lia.
      - clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - change (u64s [wz rcv]) with (cells_bytes [C8 (wz rcv)]).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at. exact RC9.
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA app].
        split; [apply A8_tailA.arg_iA; [exact WBR| symmetry; exact WBE]|].
        split; [rewrite ELE; apply A8_tailA.arg_uA; lia|].
        split; [apply A8_tailA.arg_iA; [exact NMR'| exact NMB]|].
        split; [apply A8_tailA.arg_iA; [exact CMR'| exact CMB]|].
        split; [apply A8_tailA.arg_iA; [rewrite HCE; destruct hcrc; cbn; lia| symmetry; exact HCE]|].
        split; [apply A8_tailA.arg_iA; [clear - RWR; lia| reflexivity]|].
        split; [apply A8_tailA.arg_iA; [exact RCR'| reflexivity]| exact I].
      - exact REN.
      - vm_compute. reflexivity.
      - exact (A8_nhA.a8A_line_len _ _ _ _ _ _ _).
      - exact (A8_nhA.a8A_line_bytes _ _ _ _ _ _ _).
      - exact OB2.
      - exact FRM8. }
    cbv beta. intros [u d10] sN RNG10 ms10 (FPLE10 & PO10).
    destruct PO10 as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FR10 & fc10 & m10 & ->
                      & FRM10 & ED10 & MC10 & PR910 & MU910 & WM910 & KP10).
    cbn [snd] in ED10. subst d10. cbn [fst snd].
    change (A_nsiteS.vnote_dA true line D2) with (vnote_d true line D2) in *.
    apply A_hsiteA.implMDA_retD'.
    (* ---- at m10: target_run's frame (at or above sp: the note keeps it), the locals, the preservation ---- *)
    assert (AF10 : aframeA F T X (wz hn) sn st h2 fsv m10).
    { pose proof AF9 as AF9c. unfold aframeA in AF9c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF9c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X (wz hn) sn st h2 fsv FSV) in Ha. apply KP10. clear - Ha S1R. lia. }
    assert (AK10 : afkA F m10) by exact (ASpKitS.afk_keepVA AI F m9 m10 AOK PR910 AK9).
    assert (PR010 : presFA AI F (winVA F) m00 m10).
    { eapply (ASpPres.presFA_trans AI F); [exact PR00|].
      eapply (ASpPres.presFA_trans AI F); [exact PR0|].
      eapply (ASpPres.presFA_trans AI F); [exact PR8|].
      eapply (ASpPres.presFA_trans AI F); [exact P89| exact PR910]. }
    assert (FPK010 : fpk (ac_L F) RNG0 RNG10) by (eapply fpk_trans; [exact FPLE| exact FPLE10]).
    assert (FP10 : fpA F RNG10)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG10 RNG _ _ m AOKs HP FPLE10 FP2).
    destruct (A38_kitA.frame_rngs38A F RNG10 AOK ESP FP10) as (RSo10 & _).
    assert (C424_10 : rw_cells psegs m10 (ac_s1 F + 424) [C8 (wz 8)])
      by (rewrite <- E424; exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m10 53%nat ltac:(lia) AF10)).
    assert (DI10 : dinv (vnote_d true line D2)) by exact (vnote_d_dinv true line D2 LL OB2 DI8).
    assert (PC0 : d_pc d <= d_fe d) by (pose proof (vw_cur _ WF) as (_ & X0 & _); exact X0).
    assert (MT : mfA (KT + 1) d00 (vnote_d true line D2)).
    { assert (M1 : mfA 0 d D1) by (apply A8_tailA.mfA_tputA; exact PC0).
      assert (M2 : mfA 0 D1 D2) by (apply A8_tailA.mfA_hputA; exact PC0).
      assert (M3 : mfA 1 D2 (vnote_d true line D2))
        by (apply A8_tailA.mfA_of_mf8; apply (vnote_d_mf true line D2 LL); exact PC0).
      replace (KT + 1) with (KT + 0 + 0 + 1) by lia.
      eapply A8_axA.mfA_trans; [eapply A8_axA.mfA_trans; [eapply A8_axA.mfA_trans; [exact MFT| exact M1| lia| lia]| exact M2| lia| lia]
                               | exact M3| lia| lia]. }
    assert (RCB : 0 <= rc_okZ rcv < 2^64)
      by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); lia).
    (* ==== r2: a8A_nr: back from dsl_note: sp += 16 ; s8 = (rc != 0) ; the join: a8A_jn: s4 = [S1 + 424] = 8 ;
       the clamp entry ==== *)
    eapply (A8_segD.a8A_nr FR10 fc10 (ac_s1 F) (V_A F) _ RNG10 m10 (wz rcv)).
    rewrite (A8_nhA.rc_ok_snezA rcv RCV).
    eapply (A8_segA.a8A_jn FR10 fc10 (ac_s1 F) (V_A F) _ RNG10 m10 8);
      [ exact S0' | exact S47 | exact C424_10 | apply RSo10; lia | ].
    apply evt_done.
    assert (EX : A8_segA.A8_X = A_tr_tailA.A_T_CLAMP) by (unfold A8_segA.A8_X, A_tr_tailA.A_T_CLAMP; reflexivity).
    rewrite EX.
    eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG0 RNG10 8%N (rc_okZ rcv) d00 (vnote_d true line D2) sN
              T X (wz hn) sn st h2 fsv m00 m10);
      [ exact RCB | ].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG0 RNG10 d00 (vnote_d true line D2) sN m00 m10 _ T X (wz hn) sn st h2 fsv (KT + 1));
      [ exact FPK010 | exact FP10 | exact ESP | exact AOK | exact MC10 | exact AF10 | exact AK10
      | eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR010| exact WVA]
      | exact DI10 | exact (A8_tailA.mf_of_mfA8 _ _ _ MT) | exact KTB | exact FRM10 ].
  Qed.
End Arm8TlA.
