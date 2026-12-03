(*                      (row A_A08, the ASan twin of arm 8 on r2): THE r2 PORT of relabel e12's                             
   (        A8_defhdrA r0,       ; replay count 0): THE TOP OF ARM 8 composed from my r2 texts A8_headA, A8_zaA,
   A8_b1A, A8_b2A, A8_b3A, A8_tlA. [defhdr_A] is ArmStmtAS.arm_stmtAxTS .. 8 over r2's register file (no s6 / s10
   arguments). r2 CHANGES in [atZ8A]: the register file at A8_Z is r2's (a3 = rewound, s3 = the stream, s4 = 8, s8 = 2,
   s2 / s5 the entry's; s6 .. s11 as arm_regsA); the header's grant is r2's A8_zaA.za8_siteA, whose memory side starts
   after the reset flag's spill to the frame's word 248 ([PRE1]: the phase invariant re-closed over that word by
   A8_axA.ax8A_wrW, then A8_b2A.ax8_zpreA and trrec8_keepA), and whose granted post starts at that memory m1 (EDITION 2
   names mem_inv there); the frame then holds 248 = rewound, which the note reads; the continuations' frame facts are
   r2's (168 / 176 / 248, and 424 = 8 after the comment's take); cm8A takes the op index 8.
   SECTION HYPOTHESIS [MINVG] (A8_headA's): the statement of A_hputLA.minv_closeG at hp AI glob_shzA GS_ACI ACI_FILE
   ACI_BUF; the row proof discharges it by that lemma. A8_zaA is EDITION 2 (        ). THE 11-15 HEADER FOLLOWS.
   r0 (      ,                 ,           ; G2 piece 3, the ASan ORIGINAL image, zlib 1.4; arm 8 [def_header], MINE).
   UNREAD. Nothing is called proved: a build in my trial tree F/trial/tq6/tree over the contract set r4.
   Orig/DUA/Sp/A8_defhdrA.v: THE TOP OF ARM 8 (OP_DEF_HEADER) OF THE ORIGINAL target_run:       's statement
   `ArmStmtAS.arm_stmtAxTS .. 8` (the contract's premises, then exit_kitA, sm_free 2, target_run's record trrec_okA
   and `ac_sp F <= bv_unsigned s0`), word for word.
   COMPOSED FROM MY ARM 8 TEXTS, no machine step here:
     the split (A_tr_closeA.implMDA_bindDA: the walk to the clamp entry, then       's arm_clampQ_closeA) ;
     A8_headA.arm8_headA (the entry to + 0x4ba0, every refusing path) ; [atZ8A], the rest with a stream in hand:
     the phase invariant started (      's A8_axA.ax8A, no new block) ; the header's grant (A8_zaA.za8_siteA from
     A8_b2A.ax8_zpreA ; refused -> A8_headA.skip8A ; granted ->       's A_inlzaA.za_grant_close and
     A8_lemA.hcells_zeroA) ; A8_b1A.flds8A (text, time, os, xflags, hcrc) ; A8_b2A.ext8A (the extra field) ;
     A8_b3A.nm8A / cm8A (the name, the comment) ; the three buffers gathered as A8_axA.a8A_bufsA (the patched
     a8A_zbA's lines: A8_axA.obufA_keepA over the kept blocks, A8_axA.pre_last_neA) ; A8_tlA.tail8A.
   THE MODEL is the patched arm's (DUA/Sp/A8_modelA, code-free): Z8 says the arm family has op_def_header at 8.
   Section hypotheses (each a call statement, a site, an image range or a law of the representation; none about
   the arm's own state): Z8 ; GS_ACI, ACI_FILE, ACI_BUF, ACI_DSLC, ACI_ERRNO, ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_SSP,
   ACI_BUFH, ACI_RSEG ; MSETF, AMC (the runtime's memset / memcpy) ; WSITE (want_def) ; RESET (deflateReset) ;
   NEW_HEAD (ZtLawsA.LU_NEW_HEAD_A: Orig/DUA/LuNewHeadA discharges it) ; SH (deflateSetHeader) ; NSITE (the note).
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN" is in the segment texts' headers (the shadow checks' report
   branches walked as not taken); nothing is added here.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A_copyTA A8_tailA A8_axA A_wdsiteS A_ksiteA ShadowKitA ASegKitA ArmKitM1A ArmKitM2A ArmReadA A_tr_tailA A_tr_closeA AFrameWA ASpPres ASpKitS AFpZoneA ATopKitA A38_kitA A4_ubA A4_hsetA A8_segA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: for 11-15's D17b/DU/Sp/H_flag (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16 H_take H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdV A_inlrdS A_inlrdA A_inlrdPA A_inlzaA A_zinlA A_nsiteS A8_headA A8_zaA A8_b1A A8_b2A A8_b3A A8_nhA A8_tlA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.   (*       's: arm_stmtAxTS *)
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
Local Notation fpk_of_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le.
Local Notation zinl_preA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA.
Local Notation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.

Section DefHdrA.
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
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation LR_ARENA := A8_tailA.lr_arena_full.
  #[local] Abbreviation AX8 := (A8_axA.ax8A LIB hp AI glob_shzA).

  (** the arm family has op_def_header at index 8: THE SAME MODEL as the patched arm's *)
  Hypothesis Z8 : zstepD 8%N = ZArmsGen.op_def_header (amallocD RESV) afreeD psa_so set_so_psa.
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
  (** the runtime's memset (the inlined dsl_zalloc) and memcpy (the extra field's copy, dsl_cstr) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.
  (** the want_def site; deflateReset's and deflateSetHeader's whole calls; the note site *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.
  Hypothesis RESET : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateReset_stmtA.
  Hypothesis SH : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflateSetHeader_stmtA.
  Hypothesis NSITE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (** the new header's law at the library (a law of the representation: Orig/DUA/LuNewHeadA discharges it) *)
  Hypothesis NEW_HEAD : ZtLawsA.LU_NEW_HEAD_A ZdRepA.srep_defA ZiRepA.srep_infA.
  (** = A_hputLA.minv_closeG hp AI glob_shzA GS_ACI ACI_FILE ACI_BUF (A8_headA's Section hypothesis): the row proof
      discharges it by that lemma *)
  Hypothesis MINVG : forall (L1 L2 : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop),
    (forall m m' d ps LA LBL, L2 m d ps LA LBL ->
       (forall a, 0 <= a < 2^64 ->
          (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
           \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
          m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
       arena_blocks_ofA d LA -> L2 m' d ps LA LBL) ->
    forall F RNG (d d' : DS) s m m' W (c c' : vmc) LA LBL errv,
    MemInvAo L1 hp AI glob_shzA F RNG d s m c LA LBL errv -> actx_siteA F ->
    munch W m m' -> wmono psegs m m' -> warmA F W [] ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> stdout_file m' (psa_so s) ->
    stk_shz0 psegs m' (ac_sp F) ARM_STACK_A -> scratch_okA m' d' LA ->
    VAT psegs m' (V_A F) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' ->
    L2 m d' (pws c') LA LBL ->
    mv_arena c' = mv_arena c -> d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MemInvAc L2 hp AI glob_shzA F RNG d' s m' c'.

  (** FROM + 0x4ba0 WITH A STREAM IN HAND: the header's grant, the fields, the three buffers, the tail *)
  Lemma atZ8A : forall (F : actxA) (RNG0 RNG : footprint) (m00 : mem) (d00 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (T : atrsA) (X : ascrA) (sn st h2 : word) (fsv : list cell)
      (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound pv : Z)
      (s0 sr2 sr5 : word) (FR : bvmap 5 word) (fc : bv 32)
      (y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 -> fpk (ac_L F) RNG0 RNG -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> cells_size fsv = 104%nat ->
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    rw_cells psegs m (ac_s1 F) (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) -> afkA F m ->
    presFA AI F (winVA F) m00 m -> dinv d -> mfA 6 d00 d -> arm_room d00 -> 0 < zlength (d_prog d00) ->
    trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0) -> ac_sp F <= bv_unsigned s0 ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot (pws c) 0 = pv ->
    0 <= hn < 2^64 -> (Z.land hn1 DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn1 <= 15) -> (rewound = 0 \/ rewound = 1) ->
    frm0 fc ->
    implMDA RNG (a8A_bodyM RESV slot hn ds1 z1 hn1 rewound d) s
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG0 8%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
               y10 y11 y12 (wz rewound) y14 y15 y16 y17 sr2 (wz pv) (wz (Z.of_N 8%N)) sr5 (wz SHB)
               (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
          FR (wz A8_segA.A8_Z) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 d00 d s m c LA LBL errv T X sn st h2 fsv slot hn ds1 z1 hn1 rewound pv s0 sr2 sr5 FR fc
           y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31
           AOK ESP FP0 FPLE FP RSV FSV MO FRM AK PR0 DI MFT ROOM NP TR S0B SLT NTH PWSL HNR RST RWR FC.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.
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
    (* ---- the allocation phase's invariant at + 0x4ba0, no new block yet ---- *)
    assert (AX0 : AX8 F RNG m d d LA LBL (pws c) (ac_s1 F) (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) 0 d s m c []
                    errv).
    { split; [exact MO|]. split; [exact FRM|]. split; [rewrite FSZ; clear - ESPn; lia|]. split; [clear - S1R; lia|].
      split; [exact (ASpPres.presFA_refl AI F (winVA F) m)|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [clear - PC0; destruct d; cbn in *; constructor; cbn; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI|]. split; [reflexivity|]. split; [exact LR|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH). }
    (* ==== + 0x4ba0: the header's grant, dsl_zalloc(V, 80) inlined ==== *)
    assert (PRE : zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) 80 (ac_lo F) c d s (LBa F ([] ++ LA) LBL) m)
      by (eapply A8_b2A.ax8_zpreA; [exact AX0| exact AOK| exact ESP| exact FP| lia]).
    assert (C264 : rw_cells psegs m (ac_s1 F + 264) [C8 (wz A8_segA.A8_CAPC)])
      by exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m 33%nat ltac:(lia) AFm).
    (* r2: the link reads &V.arena from the frame's word 496 (index 62); the spill's word 248 (index 31) *)
    assert (C496 : rw_cells psegs m (ac_s1 F + 496) [C8 (wz (V_A F + 176))])
      by exact (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m 62%nat ltac:(lia) AFm).
    pose proof (AFrameWA.aframe_wordA F T X (wz hn) sn st h2 fsv m 31%nat ltac:(lia) AFm) as C248.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    set (X9 := AFrameWA.ascr_set248 X rewound).
    (* the phase invariant re-closed over the spilled word, at any memory the spill leaves *)
    assert (AXS : forall m1 : mem, munch [(ac_s1 F + 248, ac_s1 F + 256)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
                    rw_cells psegs m1 (ac_s1 F + 248) [C8 (wz rewound)] ->
                    AX8 F RNG m d d LA LBL (pws c) (ac_s1 F) (aframe_cells (ac_fr F) T X9 (wz hn) sn st h2 fsv) 0 d s m1 c []
                      errv).
    { intros m1 MU1 WM1 MI1 C248'.
      assert (AF1 : aframeA F T X9 (wz hn) sn st h2 fsv m1)
        by exact (AFrameWA.aframe_set248A F T X (wz hn) sn st h2 fsv m m1 rewound AFm MU1 WM1 C248').
      exact (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
               F RNG m d d LA LBL (pws c) (ac_s1 F) _ (aframe_cells (ac_fr F) T X9 (wz hn) sn st h2 fsv)
               0 _ s m m1 _ _ errv [(ac_s1 F + 248, ac_s1 F + 256)] [] AX0 AOKs L4 MU1 WM1 MI1
               ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor])
               ltac:(intros iv [])
               AF1 eq_refl). }
    assert (PRE1 : forall m1 : mem, munch [(ac_s1 F + 248, ac_s1 F + 256)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
                     rw_cells psegs m1 (ac_s1 F + 248) [C8 (wz rewound)] ->
                     zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) 80 (ac_lo F) c d s (LBa F ([] ++ LA) LBL) m1
                     /\ trrec_okA (ac_L F) m1 (ac_s1 F) (bv_unsigned s0)).
    { intros m1 MU1 WM1 MI1 C248'.
      pose proof (AXS m1 MU1 WM1 MI1 C248') as AX1.
      split; [eapply A8_b2A.ax8_zpreA; [exact AX1| exact AOK| exact ESP| exact FP| lia]|].
      pose proof AX1 as (_ & FRM1 & _ & _ & PR1 & _).
      destruct (A8_b2A.aframe_fsv8 F T X9 (wz hn) sn st h2 fsv m1 FRM1) as (FSV1 & _).
      destruct (A8_b2A.aframe_fsv8 F T X (wz hn) sn st h2 fsv m AFm) as (FSV0 & _).
      exact (A8_b2A.trrec8_keepA AI F m m1 (bv_unsigned s0) fsv AOK ESP FSV ltac:(clear - TOP47; lia) TR S0B FSV0 FSV1
               PR1). }
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c LA LBL errv AOKs FP MO NPd)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FOK & _).
    destruct (A8_b2A.aframe_fsv8 F T X (wz hn) sn st h2 fsv m AFm) as (FSVm & _).
    unfold a8A_bodyM.
    change SIZEOF_gz_header with (Z.to_N 80).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply im_mono.
    { eapply (A8_zaA.za8_siteA AI MSETF RESV (ac_L F) RNG (ac_s1 F) (V_A F) (ac_lo F) c d s (LBa F LA LBL) m FR fc
                (wz (ax_248 X)));
        [ exact PRE | exact PRE1 | clear - S1R; lia | clear - S1R; lia | clear - TOP ESPn; lia
        | destruct FOK as [_ FN]; clear - FN; lia
        | exact C264 | exact C496 | exact C248
        | destruct (bv_unsigned s0 + 16 <? al_top (ac_L F));
          (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
        | exact RSV ]. }
    cbv beta. intros [ok d7] s7 RNG7 ms7 PO7.
    unfold A8_zaA.za8_postA in PO7.
    destruct PO7 as [(CAP & EQR & -> & -> & q10 & q11 & q12 & ->)
                    |(FPLE7 & p & A & m1 & m9 & pc & ra9 & t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4'
                      & t5' & t6' & EQR & MU1 & WM1 & C248' & MI1 & RAW & -> & PCD)].
    - (* ======== the cap refused: SKIP, the arm's end block ======== *)
      injection EQR as -> ->. cbn [fst snd negb]. cbv beta iota.
      apply A_hsiteA.implMDA_retD'.
      eapply A8_headA.skip8A with (n := 6) (ce := c) (X := X) (hv := wz hn) (h2 := h2);
        [ exact FPLE | exact FP | exact ESP | exact AOK | exact MC | exact FSV | exact FRM | exact AK | exact PR0 | exact DI
        | exact (A8_tailA.mf_of_mfA8 _ _ _ MFT) | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FC ].
    - (* ======== granted: the header at A + 16, zeroed ======== *)
      injection EQR as -> ->. cbn [fst snd negb]. cbv beta iota.
      assert (FPK7 : fpk (ac_L F) RNG RNG7) by (apply fpk_of_le; exact FPLE7).
      assert (FP7 : fpA F RNG7)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG7 RNG _ _ m AOKs HP FPK7 FP).
      (* r2: the raw result starts at m1, after the reset flag's spill: the invariant there *)
      pose proof (AXS m1 MU1 WM1 MI1 C248') as AX1.
      destruct (A_inlzaA.za_grant_close LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF ACI_DSLC
                  ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
                  (winVA F) F RNG RNG7 m d d LA LBL (pws c) (ac_s1 F) (ac_s1 F) _ 0 d s s7 m1 m9 c [] errv 80 p A
                  (fun a H => H) AX1 AOKs ltac:(lia) ltac:(lia) ltac:(clear - S1R; lia) ltac:(lia) FPLE7 RAW)
        as (AX9 & KS9 & ZB9 & BR9).
      change (Z.to_nat 80) with 80%nat in ZB9.
      pose proof (hcells_zeroA m9 (A + 16) ZB9) as HC0.
      unfold a8A_fieldsM.
      (* ==== the five operands (A8_b1A.flds8A) ==== *)
      eapply (A8_b1A.flds8A AI glob_shzA GS_ACI ACI_FILE ACI_BUF
                F RNG7 m d d LA LBL (pws c) T X9 (wz hn) sn st h2 fsv 0 _ s7 m9 _ p A [] errv pc _ _ FR fc);
        [ exact AX9 | exact AOK | exact ESP | exact FP7 | exact FSV | lia | exact L4 | exact NPd | exact HC0 | exact PCD | ].
      intros mA cA dA text time os xf hcrc w5 w6 w7 w10 w13 w14 w15 w16 w17 AXA HCA TMR OSR XFR.
      unfold a8A_eM.
      set (XA := AFrameWA.ascr_set168 X9 (Z.shiftr (A + 84) 3 + SHB)) in *.
      (* ==== the extra field (A8_b2A.ext8A) ==== *)
      eapply (A8_b2A.ext8A RESV AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP
                ACI_BUFH ACI_RSEG MSETF AMC
                F RNG7 m d d LA LBL (pws c) T XA (wz hn) sn st h2 fsv 0 dA s7 mA cA p A [] errv
                (Z.b2z text) time (Z.of_N xf) (Z.of_N os) (Z.b2z hcrc) (Z.of_N 8%N) _ _ FR fc);
        [ exact AXA | exact AOK | exact ESP | exact FP7 | exact FSV | exact RSV | lia | exact L4 | exact NPd | exact HCA
        | exact TR | exact S0B | exact FSVm | ].
      intros ex d4 s4 RNG4 m4 c4 pre4 X4 h24 v1 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31
             FPK4 AX4 E168 E176 E248 EXF.
      unfold a8A_nM.
      assert (EXP : exists exa qe, rw_cells psegs m4 (A + 16)
                      (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os)
                         exa (match ex with Some l => zlength l | None => 0 end) 0 0 (Z.b2z hcrc))
                    /\ A8_axA.obufA qe ex exa m4 /\ pre4 = qe ++ [(p, A, 96)]).
      { destruct ex as [l|].
        - destruct EXF as (pe & Ae & -> & HC4 & BF4 & BY4 & LN4). exists (Ae + 16), [(pe, Ae, 16 + zlength l)].
          split; [exact HC4|]. split; [| reflexivity].
          exists pe, Ae. split; [reflexivity|]. split; [reflexivity|]. split; [exact BF4|]. split; [exact BY4| exact LN4].
        - destruct EXF as (-> & HC4). exists 0, []. split; [exact HC4|]. split; [split; reflexivity| reflexivity]. }
      destruct EXP as (exa & qe & HC4 & OE4 & EQ4).
      assert (INH4 : In (p, A, 96) pre4) by (rewrite EQ4; apply in_or_app; right; left; reflexivity).
      assert (NE4 : forall b, In b qe -> In b pre4 /\ b <> (p, A, 96)).
      { intros b Hb. split; [rewrite EQ4; apply in_or_app; left; exact Hb|].
        pose proof AX4 as (MO4 & _). pose proof MO4 as (_ & _ & _ & _ & _ & HP4 & _).
        fold (LBa F (pre4 ++ LA) LBL) in HP4. rewrite EQ4 in HP4.
        exact (A8_axA.pre_last_neA AI F RNG4 s4 qe (p, A, 96) LA LBL m4 b HP4 Hb). }
      assert (FP4 : fpA F RNG4)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG7 RNG4 RNG _ _ m AOKs HP FPK4 FP7).
      (* ==== the name (A8_b3A.nm8A) ==== *)
      eapply (A8_b3A.nm8A RESV AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP
                ACI_BUFH ACI_RSEG MSETF AMC
                F RNG4 m d d LA LBL (pws c) T X4 (wz hn) sn st h24 fsv 0 d4 s4 m4 c4 p A pre4 errv
                (Z.b2z text) time (Z.of_N xf) (Z.of_N os) exa (match ex with Some l => zlength l | None => 0 end)
                (Z.b2z hcrc) _ _ FR fc);
        [ exact AX4 | exact INH4 | exact AOK | exact ESP | exact FP4 | exact RSV | lia | exact L4 | exact NPd | exact FC
        | exact HC4 | ].
      intros nm d5 s5 RNG5 m5 c5 pre5 FR5 fc5 u1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31
             FPK5 FC5 AX5 NKX5 NMF.
      unfold a8A_cM.
      assert (NMP : exists nma qn, rw_cells psegs m5 (A + 16)
                      (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os)
                         exa (match ex with Some l => zlength l | None => 0 end) nma 0 (Z.b2z hcrc))
                    /\ A8_axA.obufA qn nm nma m5 /\ pre5 = qn ++ pre4 /\ (forall l, nm = Some l -> In 0 l)).
      { destruct nm as [l|].
        - destruct NMF as (pn & An & -> & HC5 & BF5 & BY5 & NU5 & LN5). exists (An + 16), [(pn, An, 16 + zlength l)].
          split; [exact HC5|]. split; [| split; [reflexivity| intros l' E; injection E as <-; exact NU5]].
          exists pn, An. split; [reflexivity|]. split; [reflexivity|]. split; [exact BF5|].
          split; [exact BY5| revert LN5; cbv beta delta [ZIface.zlength Prelim.zlength]; lia].
        - destruct NMF as (-> & HC5). exists 0, []. split; [exact HC5|]. split; [split; reflexivity|].
          split; [reflexivity| intros l' E; discriminate E]. }
      destruct NMP as (nma & qn & HC5 & ON5 & EQ5 & NUN).
      assert (INH5 : In (p, A, 96) pre5) by (rewrite EQ5; apply in_or_app; right; exact INH4).
      assert (NE5 : forall b, In b qn -> In b pre5 /\ b <> (p, A, 96)).
      { intros b Hb. split; [rewrite EQ5; apply in_or_app; left; exact Hb|].
        pose proof AX5 as (MO5 & _). pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _).
        fold (LBa F (pre5 ++ LA) LBL) in HP5. rewrite EQ5, EQ4, app_assoc in HP5.
        exact (A8_axA.pre_last_neA AI F RNG5 s5 (qn ++ qe) (p, A, 96) LA LBL m5 b HP5
                 ltac:(apply in_or_app; left; exact Hb)). }
      pose proof (A8_axA.obufA_keepA pre4 (p, A, 96) qe ex exa m4 m5 NE4 NKX5 OE4) as OE5.
      assert (FP5 : fpA F RNG5)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG4 RNG5 RNG _ _ m AOKs HP FPK5 FP4).
      (* ==== the comment (A8_b3A.cm8A) ==== *)
      eapply (A8_b3A.cm8A RESV AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP
                ACI_BUFH ACI_RSEG MSETF AMC
                F RNG5 m d d LA LBL (pws c) T X4 (wz hn) sn st h24 fsv 0 d5 s5 m5 c5 p A pre5 errv
                (Z.b2z text) time (Z.of_N xf) (Z.of_N os) exa (match ex with Some l => zlength l | None => 0 end) nma
                (Z.b2z hcrc) 8 _ _ FR5 fc5);
        [ exact AX5 | exact INH5 | exact AOK | exact ESP | exact FP5 | exact RSV | lia | exact L4 | exact NPd | exact FC5
        | exact HC5 | ].
      intros cm d6 s6 RNG6 m6 c6 pre6 FR6 fc6 r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r28 r29 r30 r31
             FPK6 FC6 AX6 NKX6 CMF.
      assert (CMP : exists cma qc, rw_cells psegs m6 (A + 16)
                      (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os)
                         exa (match ex with Some l => zlength l | None => 0 end) nma cma (Z.b2z hcrc))
                    /\ A8_axA.obufA qc cm cma m6 /\ pre6 = qc ++ pre5 /\ (forall l, cm = Some l -> In 0 l)).
      { destruct cm as [l|].
        - destruct CMF as (pc' & Ac & -> & HC6 & BF6 & BY6 & NU6 & LN6). exists (Ac + 16), [(pc', Ac, 16 + zlength l)].
          split; [exact HC6|]. split; [| split; [reflexivity| intros l' E; injection E as <-; exact NU6]].
          exists pc', Ac. split; [reflexivity|]. split; [reflexivity|]. split; [exact BF6|].
          split; [exact BY6| revert LN6; cbv beta delta [ZIface.zlength Prelim.zlength]; lia].
        - destruct CMF as (-> & HC6). exists 0, []. split; [exact HC6|]. split; [split; reflexivity|].
          split; [reflexivity| intros l' E; discriminate E]. }
      destruct CMP as (cma & qc & HC6 & OC6 & EQ6 & NUC).
      assert (NE4' : forall b, In b qe -> In b pre5 /\ b <> (p, A, 96)).
      { intros b Hb. destruct (NE4 b Hb) as [H1 H2]. split; [rewrite EQ5; apply in_or_app; right; exact H1| exact H2]. }
      pose proof (A8_axA.obufA_keepA pre5 (p, A, 96) qe ex exa m5 m6 NE4' NKX6 OE5) as OE6.
      pose proof (A8_axA.obufA_keepA pre5 (p, A, 96) qn nm nma m5 m6 NE5 NKX6 ON5) as ON6.
      pose proof AX6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MF6 & _).
      (* ==== the tail (A8_tlA.tail8A) ==== *)
      eapply (A8_tlA.tail8A AI glob_shzA GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP
                ACI_BUFH ACI_RSEG NEW_HEAD SH NSITE
                F RNG0 RNG6 m00 m d00 d d LA LBL (pws c) T (AFrameWA.ascr_set424 X4 8) sn st h24 fsv 0 d6 s6 m6 c6 pre6
                errv p A slot hn ds1 z1 hn1 rewound pv 6 text hcrc time os xf ex nm cm exa nma cma s0 FR6 fc6);
        [ exact AOK | exact ESP | exact FP0
        | eapply fpk_trans; [exact FPLE|]; eapply fpk_trans; [exact FPK7|]; eapply fpk_trans; [exact FPK4|];
          eapply fpk_trans; [exact FPK5| exact FPK6]
        | exact AX6 | change (ax_168 X4 = Z.shiftr (A + 84) 3 + SHB); rewrite E168; reflexivity | exact E176
        | reflexivity | change (ax_248 X4 = rewound); rewrite E248; reflexivity | exact FSV | exact L4
        | exact PR0 | exact AK
        | replace 6 with (6 + 0) by reflexivity; eapply A8_axA.mfA_trans; [exact MFT| exact MF6| lia| lia]
        | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact ROOM | exact SLT | exact NTH | exact PWSL | exact HNR
        | exact RST | exact RWR
        | exists qe, qn, qc; split; [rewrite EQ6, EQ5, EQ4; reflexivity|]; split; [exact OE6|]; split; [exact ON6| exact OC6]
        | exact NUN | exact NUC | exact HC6 | exact TMR | exact OSR | exact XFR | exact FC6 ].
  Qed.

  (** THE STATEMENT:       's arm_stmtAxTS at k = 8 *)
  Theorem defhdr_A :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB hp AI glob_shzA exit_kitA 8%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP MINV FSV AF AK DI RMP BOK BLE BSK NB0 ARS -> -> -> FRM XKm SMF2 TRm S0B.
    (* ==== the split: the walk to the clamp entry, then       's close ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 8%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         exact (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                  F RNG 8%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                  a d' s' RNG' ms' HQ). }
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 8%N d) with (zstepD 8%N d).
    pose proof RMP as [ROOM PLP].
    pose proof MINV as [c0 MC0].
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c0) MC0) as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & _ & _ & _ & HP0 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP0)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct (A8_b2A.aframe_fsv8 F T X hv sn st h2 fsv m AF) as (FSV0 & _).
    (* ==== the head (A8_headA.arm8_headA), then the rest with a stream in hand ([atZ8A]) ==== *)
    eapply (A8_headA.arm8_headA RESV zstepD AI glob_shzA Z8 GS_ACI ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC
              ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG WSITE RESET MINVG
              F RNG d s T X hv sn st h2 fsv);
      [ exact AOK | exact ESP | exact FP | exact MINV | exact FSV | exact AF | exact AK | exact DI | exact RMP | exact ARS
      | exact FRM | ].
    intros RNG1 d1 s1 mZ c1 LA LBL errv slot hn ds1 z1 hn1 rewound pv FR1 fc1
           y1 y5 y6 y7 y10 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31
           FPK1 FP1 PRZ MF1 DI1 MO1 FRMZ AKZ SLT NTH PWSL PVR HNR RST RWR FC1.
    destruct (A8_b2A.aframe_fsv8 F T X (wz hn) sn st h2 fsv mZ FRMZ) as (FSVZ & _).
    eapply (atZ8A F RNG RNG1 m d d1 s1 mZ c1 LA LBL errv T X sn st h2 fsv slot hn ds1 z1 hn1 rewound pv s0 s2 s5 FR1 fc1);
      [ exact AOK | exact ESP | exact FP | exact FPK1 | exact FP1 | exact ARS | exact FSV | exact MO1 | exact FRMZ | exact AKZ
      | exact PRZ | exact DI1 | exact MF1 | exact ROOM | exact PLP
      | exact (A8_b2A.trrec8_keepA AI F m mZ (bv_unsigned s0) fsv AOK ESP FSV TOP47 TRm S0B FSV0 FSVZ PRZ)
      | exact S0B | exact SLT | exact NTH | exact PWSL | exact HNR | exact RST | exact RWR | exact FC1 ].
  Qed.
End DefHdrA.
