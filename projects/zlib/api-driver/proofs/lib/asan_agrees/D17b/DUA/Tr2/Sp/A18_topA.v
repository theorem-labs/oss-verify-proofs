(*        (                ),            (G2, the ASan ORIGINAL image, zlib 1.4; arm 18 [inf_header], MINE). UNREAD.
   Nothing is called proved: a build in my trial tree F/trial/ts7/tree over the contract set r4 + its fifth edition.
   DRAFT r1 (r0 + the read lemma's vmc named: the record after the node's grant).
   Orig/DUA/Sp/A18_topA.v: THE TOP OF ARM 18 (OP_INF_HEADER) OF THE ORIGINAL target_run:       's statement
   `ArmStmtAS.arm_stmtAxTS .. 18` (the contract's premises, then exit_kitA, sm_free 2, target_run's record trrec_okA
   and `ac_sp F <= bv_unsigned s0`), word for word.
   COMPOSED FROM MY ARM 18 TEXTS, no machine step here (the pattern:       's Orig/DUA/Sp/A8_defhdrA):
     the split (A_tr_closeA.implMDA_bindDA: the walk to the clamp entry, then       's arm_clampQ_closeA) ;
     A18_headA.arm18_headA (the entry to + 0x151c through want_inf; no stream -> the arm's end) ; [atZ18A], the rest
     with a stream in hand: the phase invariant started (      's A8_axA.ax8A, no new block) ; the header node's
     grant (A18_zaA.za18_siteA from A8_b2A.ax8_zpreA ; refused -> A18_headA.skip18A ; granted ->       's
     A_inlzaA.za_grant_close) ; A18_rdA.rds18A (the three operands) ; A18_bfA.ebuf18A / nbuf18A / cbuf18A (the three
     buffers) ; each buffer as A8_axA.obufA (      's A_hdrKA.obufA_zeroA, kept by obufA_nkeepA over the later
     lemmas' nkeepA facts) ; A18_tlA.tail18A.
   THE MODEL is the patched arm's (DUA/Sp/A_hdrMA, code-free): Z18 says the arm family has op_inf_header at 18.
   Section hypotheses (each a call statement, a site, an image range or a law of the representation; none about
   the arm's own state): Z18 ; GS_ACI, ACI_FILE, ACI_BUF, ACI_DSLC, ACI_ERRNO, ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_SSP,
   ACI_BUFH, ACI_RSEG ; MSETF (the runtime's memset) ; WSITE (want_inf) ; NEW_HEAD (ZtLawsA.LU_NEW_HEAD_A) ; ZI_GH
   (inflateGetHeader) ; REFILE_H (the slot's re-file at a header id) ; NSITE_H (the note at a header map).
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN" is in the segment texts' headers; nothing is added here.
   No watched word. *)
(*                     (row A_A18; r2 ASan pin         ):         D17b/DUA/Sp/A18_topA through relabel_a1 + repath_a1
   (               ), then RE-LAID over my r2 parts (A18_headA / zaA / rdA / bfA / tlA), in the shape of          's
   placed r2 A8_defhdrA. [infhdr_A] = ArmStmtAS.arm_stmtAxTS .. 18, THE CONTRACT, UNCHANGED. [atZ18A] is an r2
   RESTATEMENT (          's          ): the register file at A18_CAP is r2's, as A18_headA's continuation gives it
   (a0 the stream, s4 = 18, s6 SHB, s7 shadow_of fr, s8 = 2, s9 V + 576, s10 V, s11 V + 192; s2 s3 s5 kept); one
   premise ax_424 X = 18 is added (the head parks the op index in the word 424: its frame is ascr_set424 X 18); the
   post arm_clampQA has no s10. PROOF CHANGES: the site's frame words 264 / 496 (V + 176, A38_kitA.aframe_slots38A;
   11-15 264 / 472 / 512); skip18A asks ax_424 X = 18; rds18A takes no op index; there is no ascr_set496 on r2; the
   buffers' calls follow r2's A18_bfA (ebuf: lo2; nbuf: em; cbuf: em, nm and the stream; the frame facts 176 / 168 /
   248 / 424); tail18A at FILL takes 168 / 176 / 424 / 248; infhdr_A's binders are r2's arm_stmtAxTS (no s6 / s10).
   By hand (relabel rows): ACI_BUFH / ACI_RSEG's 11-15 bounds by r2 name, as my A18_bfA l.103-104. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_ighStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslRunD DslZlibD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A8_tailA A8_axA ASegKitA ArmReadA AFrameWA ASpPres AFpZoneA A38_kitA A_zinlA A_tr_closeA A_wisiteS A_refileIS A_nsiteS A_hdrKA A8_b1A A8_b2A A18_segA A18_headA A18_zaA A18_rdA A18_bfA A18_tlA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdV A_inlrdS A_inlrdA A_inlrdPA A_inlzaA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A_hdrMA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.   (*       's: arm_stmtAxTS *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation zeros n := (repeat (Z_to_bv 8 0) n).
#[local] Abbreviation obuf_of := (fun (ok : bool) (n : N) => if ok then Some (repeatN n 0) else None).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation fpk_trans := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans.
Local Notation fpk_of_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le.
Local Notation im_mono := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
Local Notation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
Local Notation zinl_preA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA.
Local Notation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
Local Notation fpA_fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk.

Section InfHdrA.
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
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation LR_ARENA := A8_tailA.lr_arena_full.
  #[local] Abbreviation AX8 := (A8_axA.ax8A LIB hp AI glob_shzA).

  (** the arm family has op_inf_header at index 18: THE SAME MODEL as the patched arm's *)
  Hypothesis Z18 : zstepD 18%N = ZArmsGen.op_inf_header (amallocD RESV) afreeD psa_so set_so_psa.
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
  (*          (hand, r2): the 11-15 bounds by r2 name, as my A18_bfA l.103-104 (11-15: stdin's buf + 0x20; the
     r2 RSEG bound = AddrA.seg1_lo + 0x1000, as A_hdrKA / Tr2/Sites/AsanLawsA_r2) *)
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis WSITE : A_wisiteS.want_inf_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis NEW_HEAD : ZtLawsA.LU_NEW_HEAD_A ZdRepA.srep_defA ZiRepA.srep_infA.
  Hypothesis ZI_GH : A_ighStmt.inflateGetHeader_stmtA AI.
  Hypothesis REFILE_H : A_refileIS.refile_infHA_stmt SD SI ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA.
  Hypothesis NSITE_H : forall HA, A_nsiteS.note_siteA_stmt (LibRepA.librepAH SD SI ZtRepA.trepA ZtRepA.tfpA HA) LibRepA.hpA AI glob_shzA.

  (** a buffer the arm decided: its obufA, its pointer's range, and the arm's blocks after it *)
  Lemma buf18_obufA : forall (F : actxA) (RNG : footprint) (s : PStateA) (pre pre' : list ablk3) (LA LBL : list ablk3)
      (m : mem) (ok : bool) (n : N) (a : Z),
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre' ++ LA) LBL) m -> (n <= 256)%N ->
    (if ok then exists (pb : aptrA) (Ab : Z), pre' = (pb, Ab, 16 + Z.of_N n) :: pre /\ a = Ab + 16
                  /\ rw_cells psegs m (Ab + 16) [CB (Z.to_nat (Z.of_N n)) (repeat (Z_to_bv 8 0) (Z.to_nat (Z.of_N n)))]
                  /\ n <> 0%N
     else pre' = pre /\ a = 0) ->
    exists q : list ablk3, A8_axA.obufA q (obuf_of ok n) a m /\ pre' = q ++ pre /\ (ok = true -> n <> 0%N)
                           /\ 0 <= a < 2 ^ 64.
  Proof.
    intros F RNG s pre pre' LA LBL m ok n a AOKs HP NB H. pose proof (@ATOP_hi rc) as AH.
    destruct ok.
    - destruct H as (pb & Ab & -> & -> & ZB & N0). exists [(pb, Ab, 16 + Z.of_N n)].
      split; [exact (A_hdrKA.obufA_zeroA pb Ab n m ZB NB)|]. split; [reflexivity|]. split; [intros _; exact N0|].
      destruct (A8_axA.pre_blkA AI F RNG s ((pb, Ab, 16 + Z.of_N n) :: pre) LA LBL m (pb, Ab, 16 + Z.of_N n) AOKs HP
                  (or_introl eq_refl)) as (B0 & BT & _).
      unfold ab3_addr, ab3_size in B0, BT. cbn [fst snd] in B0, BT. lia.
    - destruct H as (-> & ->). exists []. split; [split; reflexivity|]. split; [reflexivity|].
      split; [intros E; discriminate E| lia].
  Qed.

  (** FROM + 0x151c WITH A STREAM IN HAND: the header's grant, the operands, the three buffers, the tail *)
  Lemma atZ18A : forall (F : actxA) (RNG0 RNG : footprint) (m00 : mem) (d00 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (T : atrsA) (X : ascrA) (sn st h2 : word) (fsv : list cell)
      (slot : N) (hn : Z) (ist : inflate_state) (z1 : zstrm) (pv : Z)
      (s0 s2 s3 s5 : word) (FR : bvmap 5 word) (fc : bv 32)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 -> fpk (ac_L F) RNG0 RNG -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> cells_size fsv = 104%nat ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    rw_cells psegs m (ac_s1 F) (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) -> afkA F m -> ax_424 X = 18 ->
    presFA AI F (winVA F) m00 m -> dinv d -> mfA 1 d00 d -> arm_room d00 -> 0 < zlength (d_prog d00) ->
    trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0) -> ac_sp F <= bv_unsigned s0 ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z1 ist); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> 0 <= hn < 2^64 -> frm0 fc ->
    implMDA RNG (A_hdrMA.h18A_bodyM RESV slot hn z1 ist d) s
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG0 18%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
               (wz pv) y11 y12 y13 y14 y15 y16 y17 s2 s3 (wz (Z.of_N 18%N)) s5 (wz SHB) (wz (shadow_of (ac_fr F)))
               (wz 2) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
          FR (wz A18_segA.A18_CAP) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 d00 d s m c LA LBL errv T X sn st h2 fsv slot hn ist z1 pv s0 s2 s3 s5 FR fc
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           AOK ESP FP0 FPLE FP RSV FSV MO FRM AK X424 PR0 DI MFT ROOM NP TR S0B SLT NTH PWSL HNR FC.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.   (* r2, as A8_defhdrA *)
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RVV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    pose proof LR as (HA0 & LX0). pose proof LX0 as (_ & _ & _ & _ & _ & L4 & _).
    assert (PC0 : d_pc d <= d_fe d) by (pose proof (vw_cur _ WF) as (_ & X0 & _); exact X0).
    assert (NPd : 0 < zlength (d_prog d)) by (rewrite (mfa_prog _ _ _ MFT); exact NP).
    assert (AFm : aframeA F T X (wz hn) sn st h2 fsv m) by exact FRM.
    assert (FSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv)) = 704)
      by (rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    assert (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c)); exists LA, LBL, errv; exact MO).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO S1R; lia).
    (* ---- the allocation phase's invariant at + 0x151c, no new block yet ---- *)
    assert (AX0 : AX8 F RNG m d d LA LBL (pws c) (ac_s1 F) (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) 0 d s m c []
                    errv).
    { split; [exact MO|]. split; [exact FRM|]. split; [rewrite FSZ; clear - ESPn; lia|]. split; [clear - S1R; lia|].
      split; [exact (ASpPres.presFA_refl AI F (winVA F) m)|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [clear - PC0; destruct d; cbn in *; constructor; cbn; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI|]. split; [reflexivity|]. split; [exact LR|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH). }
    (* ==== + 0x151c: the header node's grant, dsl_zalloc(V, 80) inlined ==== *)
    assert (PRE : zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) 80 (ac_lo F) c d s (LBa F ([] ++ LA) LBL) m)
      by (eapply A8_b2A.ax8_zpreA; [exact AX0| exact AOK| exact ESP| exact FP| lia]).
    pose proof (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m 33%nat ltac:(lia) AFm) as C264.
    (*          r2: the site reads the address of V.arena from the frame's word 496 (= V + 176; A38_kitA) *)
    assert (C496 : rw_cells psegs m (ac_s1 F + 496) [C8 (wz (V_A F + 176))])
      by (destruct (A38_kitA.aframe_slots38A F T X (wz hn) sn st h2 fsv m AFm) as (_ & X0); unfold V_A; exact X0).
    destruct (A8_b2A.aframe_fsv8 F T X (wz hn) sn st h2 fsv m AFm) as (FSVm & _).
    unfold A_hdrMA.h18A_bodyM.
    change SIZEOF_gz_header with (Z.to_N 80).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (A18_zaA.za18_siteA AI MSETF RESV (ac_L F) RNG (ac_s1 F) (V_A F) (ac_lo F) c d s (LBa F LA LBL) m FR fc);
        [ exact PRE | clear - S1R; lia | clear - S1R; lia | clear - TOP ESPn; lia | exact VFR
        | exact C264 | exact C496 | exact TR
        | destruct (bv_unsigned s0 + 16 <? al_top (ac_L F));
          (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
        | exact RSV ]. }
    cbv beta. intros [ok d7] s7 RNG7 ms7 PO7.
    unfold A18_zaA.za18_postA in PO7.
    destruct PO7 as [(CAP & EQR & -> & -> & q10 & q11 & q12 & ->)
                    |(FPLE7 & p & A & m9 & ra9 & t0' & t1' & t2' & a1' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                      & EQR & RAW & ->)].
    - (* ======== the cap refused: SKIP, the arm's end ======== *)
      injection EQR as -> ->. cbn [fst snd negb]. cbv beta iota.
      apply A_hsiteA.implMDA_retD'.
      eapply A18_headA.skip18A with (n := 1) (ce := c) (X := X) (hv := wz hn) (h2 := h2);
        [ exact FPLE | exact FP | exact ESP | exact AOK | exact MC | exact FSV | exact FRM | exact AK | exact X424
        | exact PR0 | exact DI
        | exact (A8_tailA.mf_of_mfA8 _ _ _ MFT) | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FC ].
    - (* ======== granted: the header at A + 16, zeroed ======== *)
      injection EQR as -> ->. cbn [fst snd negb]. cbv beta iota.
      assert (FPK7 : fpk (ac_L F) RNG RNG7) by (apply fpk_of_le; exact FPLE7).
      assert (FP7 : fpA F RNG7) by exact (fpA_fpk AI F RNG RNG7 RNG _ _ m AOKs HP FPK7 FP).
      destruct (A_inlzaA.za_grant_close LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF ACI_DSLC
                  ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
                  (winVA F) F RNG RNG7 m d d LA LBL (pws c) (ac_s1 F) (ac_s1 F) _ 0 d s s7 m m9 c [] errv 80 p A
                  (fun a H => H) AX0 AOKs ltac:(lia) ltac:(lia) ltac:(clear - S1R; lia) ltac:(lia) FPLE7 RAW)
        as (AX9 & KS9 & ZB9 & BR9).
      change (Z.to_nat 80) with 80%nat in ZB9.
      unfold A_hdrMA.h18A_fieldsM.
      (* ==== the three operands (A18_rdA.rds18A) ==== *)
      eapply (A18_rdA.rds18A AI glob_shzA GS_ACI ACI_FILE ACI_BUF
                F RNG7 m d d LA LBL (pws c) T X (wz hn) sn st h2 fsv 0 _ s7 m9 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c c A (16 + 80)) p A [] errv [CB 80 (zeros 80)] _ _ FR fc);
        [ exact AX9 | exact AOK | exact ESP | exact FP7 | exact FSV | lia | exact L4 | exact NPd | exact ZB9 | reflexivity | ].
      intros mA cA dA em nm cm lo1 hi1 lo2 hi2 lo3 hi3 w10 w12 w14 w15 AXA HCA L1R H1R L2R H2R L3R H3R EEM ENM ECM.
      assert (EMB : (em <= 256)%N) by (pose proof (Z.mod_pos_bound (hi1 * 256 + lo1) 257 ltac:(lia)); lia).
      assert (NMB : (nm <= 128)%N) by (pose proof (Z.mod_pos_bound (hi2 * 256 + lo2) 129 ltac:(lia)); lia).
      assert (CMB : (cm <= 128)%N) by (pose proof (Z.mod_pos_bound (hi3 * 256 + lo3) 129 ltac:(lia)); lia).
      unfold A_hdrMA.h18A_eM.
      (* ==== the extra buffer ==== *)
      eapply (A18_bfA.ebuf18A RESV AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP
                ACI_BUFH ACI_RSEG MSETF
                F RNG7 m d d LA LBL (pws c) T X (wz hn) sn st h2 fsv 0 dA s7 mA cA [(p, A, 96)] errv em lo1 hi1 lo2 lo3 hi3
                _ _ FR fc);
        [ exact AXA | exact AOK | exact ESP | exact FP7 | exact FSV | exact RSV | lia | exact L4 | exact NPd
        | exact TR | exact S0B | exact FSVm | exact L1R | exact H1R | exact EEM | ].
      intros eok ep d4 s4 RNG4 m4 c4 pre4 X4 v1 v6 v7 v10 v11 v12 v13 v15 v18 v28 v29 v30 v31
             FPK4 AX4 E424a NK4 EXF.
      assert (FP4 : fpA F RNG4) by exact (fpA_fpk AI F RNG7 RNG4 RNG _ _ m AOKs HP FPK4 FP7).
      pose proof AX4 as (MO4 & _). pose proof MO4 as (_ & _ & _ & _ & _ & HP4 & _).
      destruct (buf18_obufA F RNG4 s4 [(p, A, 96)] pre4 LA LBL m4 eok em ep AOKs HP4 EMB EXF)
        as (qe & OE4 & EQ4 & PE & EPR).
      assert (INH4 : In (p, A, 96) pre4) by (rewrite EQ4; apply in_or_app; right; left; reflexivity).
      assert (HC4 : rw_cells psegs m4 (A + 16) [CB 80 (zeros 80)]).
      { eapply nkeep_rw_cellsA; [exact NK4| left; reflexivity| unfold ab3_addr; cbn [fst snd]; lia
                                | unfold ab3_addr, ab3_size; cbn [fst snd cells_size csize]; lia| exact HCA]. }
      unfold A_hdrMA.h18A_nM.
      (* ==== the name buffer ==== *)
      eapply (A18_bfA.nbuf18A RESV AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP
                ACI_BUFH ACI_RSEG MSETF
                F RNG4 m d d LA LBL (pws c) T X4 (wz hn) sn st h2 fsv 0 d4 s4 m4 c4 pre4 errv nm lo2 hi2 lo3 hi3 ep
                (Z.of_N em) _ _ FR fc);
        [ exact AX4 | exact AOK | exact ESP | exact FP4 | exact FSV | exact RSV | lia | exact L4 | exact NPd
        | exact TR | exact S0B | exact FSVm | exact L2R | exact H2R | exact ENM | ].
      intros nok np d5 s5' RNG5 m5 c5 pre5 X5 u1 u6 u7 u10 u11 u12 u13 u18 u24 u28 u29 u30 u31
             FPK5 AX5 E424b E176b NK5 NMF.
      assert (FP5 : fpA F RNG5) by exact (fpA_fpk AI F RNG4 RNG5 RNG _ _ m AOKs HP FPK5 FP4).
      pose proof AX5 as (MO5 & _). pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _).
      destruct (buf18_obufA F RNG5 s5' pre4 pre5 LA LBL m5 nok nm np AOKs HP5 ltac:(clear - NMB; lia) NMF)
        as (qn & ON5 & EQ5 & PN & NPR).
      assert (INH5 : In (p, A, 96) pre5) by (rewrite EQ5; apply in_or_app; right; exact INH4).
      assert (HC5 : rw_cells psegs m5 (A + 16) [CB 80 (zeros 80)]).
      { eapply nkeep_rw_cellsA; [exact NK5| exact INH4| unfold ab3_addr; cbn [fst snd]; lia
                                | unfold ab3_addr, ab3_size; cbn [fst snd cells_size csize]; lia| exact HC4]. }
      assert (OE5 : A8_axA.obufA qe (obuf_of eok em) ep m5).
      { eapply A_hdrKA.obufA_nkeepA; [| exact NK5| exact OE4]. intros b Hb. rewrite EQ4. apply in_or_app. left. exact Hb. }
      unfold A_hdrMA.h18A_cM.
      (* ==== the comment buffer ==== *)
      eapply (A18_bfA.cbuf18A RESV AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP
                ACI_BUFH ACI_RSEG MSETF
                F RNG5 m d d LA LBL (pws c) T X5 (wz hn) sn st h2 fsv 0 d5 s5' m5 c5 pre5 errv cm lo3 hi3 ep np
                (Z.of_N em) (Z.of_N nm) pv _ _ FR fc);
        [ exact AX5 | exact AOK | exact ESP | exact FP5 | exact FSV | exact RSV | lia | exact L4 | exact NPd
        | exact TR | exact S0B | exact FSVm | exact L3R | exact H3R | exact ECM | exact E176b | ].
      intros cok cp d6 s6 RNG6 m6 c6 pre6 X6 r1 r5 r6 r7 r10 r11 r12 r13 r18 r22 r28 r29 r30 r31
             FPK6 AX6 E424c E176c E168c E248c NK6 CMF.
      pose proof AX6 as (MO6 & _). pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & _).
      destruct (buf18_obufA F RNG6 s6 pre5 pre6 LA LBL m6 cok cm cp AOKs HP6 ltac:(clear - CMB; lia) CMF)
        as (qc & OC6 & EQ6 & PC & CPR).
      assert (HC6 : rw_cells psegs m6 (A + 16) [CB 80 (zeros 80)]).
      { eapply nkeep_rw_cellsA; [exact NK6| exact INH5| unfold ab3_addr; cbn [fst snd]; lia
                                | unfold ab3_addr, ab3_size; cbn [fst snd cells_size csize]; lia| exact HC5]. }
      assert (OE6 : A8_axA.obufA qe (obuf_of eok em) ep m6).
      { eapply A_hdrKA.obufA_nkeepA; [| exact NK6| exact OE5]. intros b Hb. rewrite EQ5, EQ4.
        apply in_or_app. right. apply in_or_app. left. exact Hb. }
      assert (ON6 : A8_axA.obufA qn (obuf_of nok nm) np m6).
      { eapply A_hdrKA.obufA_nkeepA; [| exact NK6| exact ON5]. intros b Hb. rewrite EQ5. apply in_or_app. left. exact Hb. }
      assert (EPRE6 : pre6 = qc ++ qn ++ qe ++ [(p, A, 96)]) by (rewrite EQ6, EQ5, EQ4; reflexivity).
      rewrite EPRE6 in AX6.
      pose proof AX6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF6 & _).
      (* ==== the tail (A18_tlA.tail18A) ==== *)
      eapply (A18_tlA.tail18A AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC NEW_HEAD ZI_GH REFILE_H NSITE_H
                F RNG0 RNG6 m00 m d00 d d LA LBL (pws c) T X6 sn st h2 fsv 0 d6 s6 m6 c6 qe qn qc errv p A slot hn z1 ist pv 1
                eok nok cok em nm cm ep np cp s0 FR fc);
        [ exact AOK | exact ESP | exact FP0
        | eapply fpk_trans; [exact FPLE|]; eapply fpk_trans; [exact FPK7|]; eapply fpk_trans; [exact FPK4|];
          eapply fpk_trans; [exact FPK5| exact FPK6]
        | exact AX6 | exact E168c | exact E176c | rewrite E424c, E424b, E424a; exact X424 | exact E248c
        | exact FSV | exact L4 | exact PR0 | exact AK
        | replace 1 with (1 + 0) by reflexivity; eapply A8_axA.mfA_trans; [exact MFT| exact MF6| lia| lia]
        | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact ROOM | exact SLT | exact NTH | exact PWSL | exact HNR
        | exact HC6 | exact OE6 | exact ON6 | exact OC6 | exact PE | exact PN | exact PC | exact EPR | exact NPR | exact CPR
        | exact EMB | exact NMB | exact CMB | exact FC ].
  Qed.

  (** THE STATEMENT:       's arm_stmtAxTS at k = 18 *)
  Theorem infhdr_A :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB hp AI glob_shzA exit_kitA 18%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP MINV FSV AF AK DI RMP BOK BLE BSK NB0 ARS -> -> -> FRM XKm SMF2 TRm S0B.
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 18%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         exact (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                  F RNG 18%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                  a d' s' RNG' ms' HQ). }
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 18%N d) with (zstepD 18%N d).
    pose proof RMP as [ROOM PLP].
    pose proof MINV as [c0 MC0].
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c0) MC0) as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & _ & _ & _ & HP0 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP0)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct (A8_b2A.aframe_fsv8 F T X hv sn st h2 fsv m AF) as (FSV0 & _).
    (* ==== the head (A18_headA.arm18_headA), then the rest with a stream in hand ([atZ18A]) ==== *)
    eapply (A18_headA.arm18_headA RESV zstepD AI glob_shzA Z18 GS_ACI ACI_FILE ACI_BUF WSITE
              F RNG d s T X hv sn st h2 fsv);
      [ exact AOK | exact ESP | exact FP | exact MINV | exact FSV | exact AF | exact AK | exact DI | exact RMP | exact ARS
      | exact FRM | ].
    intros RNG1 d1 s1 mZ c1 LA LBL errv slot hn st1 z1 pv FR1 fc1
           y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
           FPK1 FP1 PRZ MF1 DI1 MO1 FRMZ AKZ SLT NTH PWSL PVR HNR FC1.
    destruct (A8_b2A.aframe_fsv8 F T (AFrameWA.ascr_set424 X 18) (wz hn) sn st h2 fsv mZ FRMZ) as (FSVZ & _).
    eapply (atZ18A F RNG RNG1 m d d1 s1 mZ c1 LA LBL errv T (AFrameWA.ascr_set424 X 18) sn st h2 fsv slot hn st1 z1 pv
              s0 s2 s3 s5 FR1 fc1);
      [ exact AOK | exact ESP | exact FP | exact FPK1 | exact FP1 | exact ARS | exact FSV | exact MO1 | exact FRMZ | exact AKZ
      | reflexivity | exact PRZ | exact DI1 | exact MF1 | exact ROOM | exact PLP
      | exact (A8_b2A.trrec8_keepA AI F m mZ (bv_unsigned s0) fsv AOK ESP FSV TOP47 TRm S0B FSV0 FSVZ PRZ)
      | exact S0B | exact SLT | exact NTH | exact PWSL | exact HNR | exact FC1 ].
  Qed.
End InfHdrA.
