(*                      (row A_A08, the ASan twin of arm 8 on r2): THE r2 PORT of relabel e12's                         
   (        A8_b1A r1,       ; replay count 0) onto my r2 walk (      A8_segB: a8A_f1 a8A_t1s a8A_tm0..3 a8A_tms a8A_rb
   a8A_w4; A8_segC: a8A_f2 a8A_t2s). r2 CHANGES (                         ): the node in s5 (x21), SHB in s6 (x22),
   V in s10 (x26); flag 1's take sets s8 = node + 16; r2's inlined reads take no frame word (no slot-512 cell, no S1
   bounds: those premises are gone); the stores' continuations quantify fewer registers; flag 2's take parks ONE frame
   word, 168 (the shadow address of h->hcrc; s2 = node + 84), in two memory steps (11-15: the words 224 and 160, three
   steps): the continuation's frame is ascr_set168 X (..) for 11-15's ascr_set160 (ascr_set224 X (A + 16)) (..);
   H_flag (no r2 module) -> D17b/DUA/Tr2/Sp/H_flagP at its place (   ). THE 11-15 HEADER FOLLOWS.
   r1 = r0 e422f157 + TWO PREMISES IN THE CONTINUATION of [flds8_t1A] and [flds8A]: `(os < 256)%N -> (xf < 256)%N`
   (the two dsl_choice 256 results; the arm's tail asks them: found when the top was composed). Nothing else.
   r0 (      ,                 ,           ; G2 piece 3, the ASan ORIGINAL image; arm 8 [def_header], MINE). UNREAD.
   Orig/DUA/Sp/A8_b1A.v: ARM 8's BODY, PART 1: the gz_header's first five operands, from flag 1 (target_run +
   0x4c34 / + 0x4ff8, after the header's grant) to flag 3's reservoir test + 0x5298 (A8_segA.A8_N3):
   text = dsl_flag ; h->text ; time = dsl_u32 (four inlined byte reads) ; h->time ; os = dsl_choice 256 ; h->os ;
   xflags = dsl_choice 256 ; h->xflags ; hcrc = dsl_flag ; the frame's words 224 (the header, parked) and 160 (the
   shadow address of h->hcrc, parked) ; h->hcrc.
   AT       's PHASE INVARIANT (A8_axA.ax8A = A_inlrdS.axWA over V's window) with sp = s1 and the frame = the
   contract's 704 bytes (ArmStmtA.aframe_cells), the header node (p, A, 96) the newest of the arm's blocks. The rest
   of the arm is ONE CONTINUATION PREMISE. The patched text's a8A_txA / a8A_tmA / a8A_hcA (DUA/Sp/A8_axA.v
   l.1648-1981) restated over the original's inlined readers:
   - an inlined byte read = my segment lemma +       's A_inlrdA.u8_close ;
   - an inlined dsl_flag = the refill's segment + A_inlrdA.flag_fill_close, then the take's segment (A8_segA r2's
     a8A_t1s / a8A_t2s: one memory step per kind of store) + A_inlrdA.flag_take_close ;
   - the model's dsl_u32 = ArmKitM2A.u32f, which is four u8DA steps by conversion ;
   - a header store = A8_axA.hdr_putA ; a frame store = A8_axA.ax8A_wrW with AFrameWA's frame lemmas.
   LOCAL (code-free, small): fill_bounds8, take_pre8, ax8_hsz, hdr8_factsA, hc_keep8, hc_munch8.
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": the shadow checks before the five header stores (the segment lemmas
   walk their report branches as not taken: the node's shadow bytes are zero) and the slow paths of the inlined
   reads (ASegKitA's read tactics). Nothing else.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A_copyTA A8_tailA A8_axA A_wdsiteS A_ksiteA ShadowKitA ASegKitA ArmKitM1A ArmKitM2A ArmReadA A_tr_tailA A_tr_closeA AFrameWA ASpPres ASpKitS AFpZoneA ATopKitA A38_kitA A4_ubA A4_hsetA A8_segA A8_segB A8_segC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: for 11-15's D17b/DU/Sp/H_flag (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdV A_inlrdS A_inlrdA A_inlrdPA.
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


Local Notation rd_piecesA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdS.rd_piecesA.
Local Notation u8DA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_hsiteS.u8DA.
Local Notation flag_takeD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdS.flag_takeD.
Local Notation fill_vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdV.flag_fill_vmc.
Local Notation take_vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdV.flag_take_vmc.
Local Notation u32f := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM2A.u32f.
Local Notation MDZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj).

(** the record after an inlined dsl_flag's refill holds a bit *)
Lemma fill_bounds8 : forall (c : vmc) (P : list byte), flag_ok c ->
  0 <= mv_bits (fill_vmc c P) < 256 /\ 1 <= mv_nbits (fill_vmc c P) <= 8.
Proof.
  intros c P [Hb Hn]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdV.flag_fill_vmc.
  destruct (Z.eqb_spec (mv_nbits c) 0) as [E|N]; [| lia].
  pose proof (u8_val_range c P) as R.
  first [ change (mv_bits (set_bits (set_pc c (u8_pc c)) (u8_val c P) 8)) with (u8_val c P);
          change (mv_nbits (set_bits (set_pc c (u8_pc c)) (u8_val c P) 8)) with 8; lia
        | destruct c; cbn in *; lia ].
Qed.

(** a refill moves neither frame_end nor (when the reservoir holds a bit) anything *)
Lemma fill_fe8 : forall (c : vmc) (P : list byte), mv_frame_end (fill_vmc c P) = mv_frame_end c.
Proof.
  intros c P. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdV.flag_fill_vmc.
  destruct (mv_nbits c =? 0); reflexivity.
Qed.

Section Arm8B1A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  #[local] Abbreviation LR_ARENA := A8_tailA.lr_arena_full.
  #[local] Abbreviation AX8 := (A8_axA.ax8A LIB hp AI glob_shzA).
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** the model's reservoir holds a bit when the machine's record does *)
  Lemma take_pre8 : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (df : DS) s m (cf : vmc) pre errv,
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K df s m cf pre errv -> 1 <= mv_nbits cf -> 0 < d_nbits df.
  Proof.
    intros until errv. intros AX NB.
    pose proof AX as (MO & _). pose proof MO as (_ & REL & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & EBT & ENB).
    rewrite <- ENB. lia.
  Qed.

  (** the header node's shadow is zero over its payload, at the invariant's memory *)
  Lemma ax8_hsz : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv (p : aptrA) (A : Z),
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> In (p, A, 96) pre ->
    forall off, 16 <= off < 96 -> u8ro psegs m (Z.shiftr (A + off) 3 + SHB) [Z_to_bv 8 0].
  Proof.
    intros until A. intros AX IN off Hoff.
    pose proof AX as (MO & _). pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    destruct (A8_axA.hdr_factsA AI F RNG s pre LA2 LBL m p A HP IN) as (_ & _ & _ & _ & _ & _ & HSZ).
    replace (A + off) with (A + 16 + (off - 16)) by lia. apply HSZ. lia.
  Qed.

  (** where the header node lies: app memory, below target_run's frame, apart from V; its shadow apart from V and
      below the frame; its payload and that payload's shadow in the footprint *)
  Lemma hdr8_factsA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv (p : aptrA) (A : Z),
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> In (p, A, 96) pre ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    amem_rng A 96 /\ A + 96 <= ac_s1 F /\ (V_A F + VSIZE <= A \/ A + 96 <= V_A F)
    /\ (forall off, 0 <= off < 96 ->
          (Z.shiftr (A + off) 3 + SHB + 1 <= V_A F \/ V_A F + VSIZE <= Z.shiftr (A + off) 3 + SHB)
          /\ (Z.shiftr (A + off) 3 + SHB + 1 <= ac_s1 F \/ ac_s1 F + 704 <= Z.shiftr (A + off) 3 + SHB))
    /\ (forall off n, 16 <= off -> 0 <= n -> off + n <= 96 -> rngF RNG (A + off) n)
    /\ (forall off, 16 <= off < 96 -> rngF RNG (Z.shiftr (A + off) 3 + SHB) 1).
  Proof.
    intros until A. intros AX IN AOK ESP.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof AX as (MO & _). pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    destruct (A8_axA.pre_blkA AI F RNG s pre LA2 LBL m (p, A, 96) AOKs HP IN) as (B0 & BT & BV).
    unfold ab3_addr, ab3_size in B0, BT, BV. cbn [fst snd] in B0, BT, BV.
    destruct (A8_axA.hdr_factsA AI F RNG s pre LA2 LBL m p A HP IN) as (H0 & HT & H16 & HS & HR & HRS & _).
    assert (HbL : In (p, A, 96) (ac_lb F ++ (pre ++ LA2) ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact IN).
    pose proof (blkA_range AI _ _ _ F (pre ++ LA2) LBL m (p, A, 96) HP HbL) as (R1 & R2 & R3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
    unfold ab3_addr, ab3_size in R1, R2, R3. cbn [fst snd] in R1, R2, R3.
    assert (AMR : amem_rng A 96).
    { unfold amem_rng, SHB, HIGHMEM_LO. clear - R1. destruct R1 as [[B1 B2]|[B1 B2]]; [left| right]; lia. }
    split; [exact AMR|].
    split; [clear - BT S1R; lia|].
    split; [unfold A_V_SIZE, VSIZE in *; clear - BV; lia|].
    split.
    { intros off Ho. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      unfold amem_rng, VSIZE, A_V_SIZE, SHB, HIGHMEM_LO in *.
      clear - Ho B0 BT RV S1R AL AH AMR. split; Z.div_mod_to_equations; lia. }
    split.
    { intros off n O1 N0 O2. replace (A + off) with (A + 16 + (off - 16)) by lia. apply HR; lia. }
    intros off Ho. replace (A + off) with (A + 16 + (off - 16)) by lia. apply HRS. lia.
  Qed.

  (** the header's cells ride through a step that keeps the arm's new blocks ... *)
  Lemma hc_keep8 : forall (pre0 : list ablk3) (p : aptrA) (A : Z) (m m' : mem) (cs : list cell),
    nkeepA ((p, A, 96) :: pre0) m m' -> rw_cells psegs m (A + 16) cs -> Z.of_nat (cells_size cs) = 80 ->
    rw_cells psegs m' (A + 16) cs.
  Proof.
    intros pre0 p A m m' cs NK HC SZ.
    eapply nkeep_rw_cellsA; [exact NK| left; reflexivity| unfold ab3_addr; cbn [fst snd]; lia
                            | unfold ab3_addr, ab3_size; cbn [fst snd]; lia| exact HC].
  Qed.
  (** ... and through a step whose pieces miss them *)
  Lemma hc_munch8 : forall (W : list (Z * Z)) (A : Z) (m m' : mem) (cs : list cell),
    rw_cells psegs m (A + 16) cs -> Z.of_nat (cells_size cs) = 80 -> munch W m m' -> wmono psegs m m' ->
    disjoint_from W (A + 16) 80 -> rw_cells psegs m' (A + 16) cs.
  Proof.
    intros W A m m' cs HC SZ MU WM DJ. eapply rw_cells_transport; [exact HC| exact MU| exact WM|].
    rewrite SZ. exact DJ.
  Qed.

  (** PART 1 FROM FLAG 1's TAKE + 0x4ff8: the invariant after the refill (the model at [df], the record [cf]
      holding a bit) *)
  Lemma flds8_t1A : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (K : Z) (df : DS) (s : PStateA) (m : mem) (cf : vmc)
      (p : aptrA) (A : Z) (pre0 : list ablk3) (errv : word)
      {B} (k : bool -> Z -> N -> N -> bool -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K df s m cf
      ((p, A, 96) :: pre0) errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> cells_size fsv = 104%nat ->
    0 <= K -> (4 <= length LA2)%nat -> 0 < zlength (d_prog d0) ->
    rw_cells psegs m (A + 16) (a8A_hcells 0 0 0 0 0 0 0 0 0) ->
    1 <= mv_nbits cf ->
    (forall (m' : mem) (c' : vmc) (d' : DS) (text : bool) (time : Z) (os xf : N) (hcrc : bool)
            (y5 y6 y7 y10 y13 y14 y15 y16 y17 : word),
       AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T (AFrameWA.ascr_set168 X (Z.shiftr (A + 84) 3 + SHB))
            hv sn st h2 fsv) K d' s m' c' ((p, A, 96) :: pre0) errv ->
       rw_cells psegs m' (A + 16) (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z hcrc)) ->
       0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
       implMDA RNG (k text time os xf hcrc d') s Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 y5 y6 y7 x8 (wz (ac_s1 F)) y10 (wz (mv_frame_end c')) (wz (mv_nbits c'))
                  y13 y14 y15 y16 y17 (wz (A + 84)) x19 x20 (wz A) (wz SHB) x23 (wz (A + 16)) x25 (wz (V_A F)) x27
                  x28 x29 x30 x31)
             FR (wz A8_segA.A8_N3) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD DslPrimD.dsl_u32 (fun time => bindD (DslPrimD.dsl_choice 256) (fun os =>
                   bindD (DslPrimD.dsl_choice 256) (fun xf => bindD DslPrimD.dsl_flag (fun hcrc =>
                   k (fst (flag_takeD df)) time os xf hcrc)))) (snd (flag_takeD df))) s Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 (wz A) (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A8_segA.A8_T1) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K df s m cf p A pre0 errv B k Q FR fc
           y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP FSV K0 L4 NP HC NB1 KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (S0 : 0 <= ac_s1 F) by (clear - S1R; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO S1R; lia).
    assert (INH : In (p, A, 96) ((p, A, 96) :: pre0)) by (left; reflexivity).
    assert (RP1 : rd_piecesA F [(V_A F + 16, V_A F + 24)])
      by (constructor; [left; cbn [fst snd]; lia| constructor]).
    assert (RP2 : rd_piecesA F [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
      by (constructor; [left; cbn [fst snd]; lia| constructor; [right; cbn [fst snd]; lia| constructor]]).
    assert (RP3 : rd_piecesA F [(V_A F + 576, V_A F + 584)])
      by (constructor; [right; cbn [fst snd]; lia| constructor]).
    destruct (hdr8_factsA F RNG m0 d0 d2 LA2 LBL ps _ _ K df s m cf _ errv p A AX INH AOK ESP)
      as (AMR & PS1 & VP & SHV & HR & HRS).
    (* ==== flag 1's take ; h->text ==== *)
    pose proof AX as (MOa & FRMa & _ & _ & _ & _ & _ & _ & _ & MFa & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG df s m cf _ LBL errv AOKs FP MOa
                ltac:(rewrite (mfa_prog _ _ _ MFa); exact NP))
      as (Va & PBa & MIa & PREa & PLa & SZPa & RVa & RPa & FVa & FPa & FPSa & FOKa & VIMa).
    pose proof (take_pre8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AX NB1) as NBD.
    destruct FOKa as [FB8 FN8].
    change (a8A_hcells 0 0 0 0 0 0 0 0 0) with ([] ++ C4 (wz 0) :: skipn 1 (a8A_hcells 0 0 0 0 0 0 0 0 0)) in HC.
    pose proof (cells_getA m (A + 16) [] (C4 (wz 0)) _ HC) as C16a.
    replace (A + 16 + Z.of_nat (cells_size [])) with (A + 16) in C16a by (cbn; lia).
    apply im_prefix.
    eapply (A8_segB.a8A_t1s FR fc (ac_s1 F) (V_A F) _ RNG m A cf (wz 0));
      [ exact Va | exact MIa | exact RVa | exact FVa | exact FB8 | clear - NB1 FN8; lia | exact AMR
      | exact VP | exact (proj1 (SHV 16 ltac:(lia)))
      | exact (ax8_hsz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AX INH 16 ltac:(lia)) | exact C16a
      | exact (HRS 16 ltac:(lia)) | exact (HR 16 4 ltac:(lia) ltac:(lia) ltac:(lia)) | ].
    intros mi m1 z11 z13 V1 MI1 MU1 WM1 MI1' MU1' WM1' CT.
    destruct (A_inlrdA.flag_take_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2
                LA2 LBL ps (ac_s1 F) _ K df s m mi cf _ errv [(V_A F + 576, V_A F + 584)] (fun a H => H) AX AOKs K0 NBD V1
                MI1 MU1 WM1 RP3) as (FV1 & AX1 & KS1).
    set (text := fst (flag_takeD df)) in *.
    set (d1 := snd (flag_takeD df)) in *.
    set (c1 := take_vmc cf) in *.
    assert (HCi : rw_cells psegs mi (A + 16) ([] ++ C4 (wz 0) :: skipn 1 (a8A_hcells 0 0 0 0 0 0 0 0 0)))
      by exact (hc_keep8 pre0 p A m mi _ (proj1 KS1) HC eq_refl).
    rewrite <- FV1 in CT.
    assert (MU1b : munch [(A + 16 + 0, A + 16 + 0 + 4)] mi m1)
      by (replace (A + 16 + 0) with (A + 16) by lia; replace (A + 16 + 4) with (A + 20) by lia; exact MU1').
    assert (CTb : rw_cells psegs m1 (A + 16 + 0) [C4 (wz (Z.b2z text))]) by (rewrite Z.add_0_r; exact CT).
    destruct (A8_axA.hdr_putA LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d1 s mi m1 c1 p A pre0 errv
                [] (C4 (wz 0)) (C4 (wz (Z.b2z text))) (skipn 1 (a8A_hcells 0 0 0 0 0 0 0 0 0)) 0 4
                AX1 AOKs L4 HCi eq_refl eq_refl eq_refl eq_refl MU1b WM1' MI1' CTb) as [AX2 HC2].
    change ([] ++ C4 (wz (Z.b2z text)) :: skipn 1 (a8A_hcells 0 0 0 0 0 0 0 0 0))
      with (a8A_hcells (Z.b2z text) 0 0 0 0 0 0 0 0) in HC2.
    apply evt_done.
    (* ==== time = dsl_u32: four inlined byte reads ; h->time ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_u32 u32f); [intros st0; apply ArmKitM2A.dsl_u32_eval|].
    cbv beta.
    (* -- the first byte -- *)
    pose proof AX2 as (MO2 & FRM2 & _ & _ & _ & _ & _ & _ & _ & MF2 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d1 s m1 c1 _ LBL errv AOKs FP MO2
                ltac:(rewrite (mfa_prog _ _ _ MF2); exact NP))
      as (V2 & PB2 & MI2 & PRE2 & PL2 & SZP2 & RV2 & RPp2 & FV2 & FP2 & FPS2 & _ & _).
    apply im_prefix.
    eapply (A8_segB.a8A_tm0 FR fc (ac_s1 F) (V_A F) _ RNG m1 c1 (to_bytes (d_prog d1)));
      [ exact V2 | exact PB2 | exact MI2 | exact PRE2 | exact PL2 | exact SZP2 | exact RV2 | exact RPp2 | exact FV2
      | exact FP2 | exact FPS2 | ].
    intros m2 z10 z14 V3 PB3 MI3 SZP3 MU3 WM3.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K d1 s m1 m2 c1 _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AX2 AOKs K0 V3 MI3 MU3 WM3
                RP1) as (UBa & AXa & KSa).
    set (dA := snd (u8DA d1)) in *. set (cA := set_pc c1 (u8_pc c1)) in *.
    set (b0 := u8_val c1 (to_bytes (d_prog d1))) in *.
    pose proof (hc_keep8 pre0 p A m1 m2 _ (proj1 KSa) HC2 eq_refl) as HCa.
    (* -- the second byte -- *)
    pose proof AXa as (MOa' & FRMa' & _ & _ & _ & _ & _ & _ & _ & MFa' & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG dA s m2 cA _ LBL errv AOKs FP MOa'
                ltac:(rewrite (mfa_prog _ _ _ MFa'); exact NP))
      as (Va2 & PBa2 & MIa2 & PREa2 & PLa2 & SZPa2 & RVa2 & RPa2 & FVa2 & FPa2 & FPSa2 & _ & _).
    eapply (A8_segB.a8A_tm1 FR fc (ac_s1 F) (V_A F) _ RNG m2 cA (to_bytes (d_prog dA)));
      [ exact Va2 | exact PBa2 | exact MIa2 | exact PREa2 | exact PLa2 | exact SZPa2 | exact RVa2 | exact RPa2 | exact FVa2
      | exact FPa2 | exact FPSa2 | ].
    intros m3 w10 w15 Vb PBb MIb SZPb MUb WMb.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K dA s m2 m3 cA _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AXa AOKs K0 Vb MIb MUb WMb
                RP1) as (UBb & AXb & KSb).
    set (dB := snd (u8DA dA)) in *. set (cB := set_pc cA (u8_pc cA)) in *.
    set (b1 := u8_val cA (to_bytes (d_prog dA))) in *.
    pose proof (hc_keep8 pre0 p A m2 m3 _ (proj1 KSb) HCa eq_refl) as HCb.
    (* -- the third byte -- *)
    pose proof AXb as (MOb' & FRMb' & _ & _ & _ & _ & _ & _ & _ & MFb' & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG dB s m3 cB _ LBL errv AOKs FP MOb'
                ltac:(rewrite (mfa_prog _ _ _ MFb'); exact NP))
      as (Vb2 & PBb2 & MIb2 & PREb2 & PLb2 & SZPb2 & RVb2 & RPb2 & FVb2 & FPb2 & FPSb2 & _ & _).
    eapply (A8_segB.a8A_tm2 FR fc (ac_s1 F) (V_A F) _ RNG m3 cB (to_bytes (d_prog dB)));
      [ exact Vb2 | exact PBb2 | exact MIb2 | exact PREb2 | exact PLb2 | exact SZPb2 | exact RVb2 | exact RPb2 | exact FVb2
      | exact FPb2 | exact FPSb2 | ].
    intros m4 v10 v16 Vc PBc MIc SZPc MUc WMc.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K dB s m3 m4 cB _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AXb AOKs K0 Vc MIc MUc WMc
                RP1) as (UBc & AXc & KSc).
    set (dC := snd (u8DA dB)) in *. set (cC := set_pc cB (u8_pc cB)) in *.
    set (b2 := u8_val cB (to_bytes (d_prog dB))) in *.
    pose proof (hc_keep8 pre0 p A m3 m4 _ (proj1 KSc) HCb eq_refl) as HCc.
    (* -- the fourth byte -- *)
    pose proof AXc as (MOc' & FRMc' & _ & _ & _ & _ & _ & _ & _ & MFc' & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG dC s m4 cC _ LBL errv AOKs FP MOc'
                ltac:(rewrite (mfa_prog _ _ _ MFc'); exact NP))
      as (Vc2 & PBc2 & MIc2 & PREc2 & PLc2 & SZPc2 & RVc2 & RPc2 & FVc2 & FPc2 & FPSc2 & _ & _).
    eapply (A8_segB.a8A_tm3 FR fc (ac_s1 F) (V_A F) _ RNG m4 cC (to_bytes (d_prog dC)));
      [ exact Vc2 | exact PBc2 | exact MIc2 | exact PREc2 | exact PLc2 | exact SZPc2 | exact RVc2 | exact RPc2 | exact FVc2
      | exact FPc2 | exact FPSc2 | ].
    intros m5 u10 u17 Vd PBd MId SZPd MUd WMd.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K dC s m4 m5 cC _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AXc AOKs K0 Vd MId MUd WMd
                RP1) as (UBd & AXd & KSd).
    set (cD := set_pc cC (u8_pc cC)) in *.
    set (b3 := u8_val cC (to_bytes (d_prog dC))) in *.
    pose proof (hc_keep8 pre0 p A m4 m5 _ (proj1 KSd) HCc eq_refl) as HCd.
    (* the model's u32 is the four bytes *)
    assert (AXd' : AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K
                     (snd (u32f d1)) s m5 cD ((p, A, 96) :: pre0) errv) by exact AXd.
    assert (ETM : fst (u32f d1) = b0 + b1 * 256 + b2 * 65536 + b3 * 16777216).
    { change (fst (u32f d1)) with (fst (u8DA d1) + 256 * fst (u8DA dA) + 65536 * (fst (u8DA dB) + 256 * fst (u8DA dC))).
      rewrite UBa, UBb, UBc, UBd. lia. }
    assert (B0R : 0 <= b0 < 256) by exact (u8_val_range c1 (to_bytes (d_prog d1))).
    assert (B1R : 0 <= b1 < 256) by exact (u8_val_range cA (to_bytes (d_prog dA))).
    assert (B2R : 0 <= b2 < 256) by exact (u8_val_range cB (to_bytes (d_prog dB))).
    assert (B3R : 0 <= b3 < 256) by exact (u8_val_range cC (to_bytes (d_prog dC))).
    assert (TMR : 0 <= fst (u32f d1) < 2^32) by (rewrite ETM; clear - B0R B1R B2R B3R; lia).
    set (time := fst (u32f d1)) in *. set (d2x := snd (u32f d1)) in *.
    (* -- h->time -- *)
    pose proof AXd' as (_ & FRMd & _).
    change (a8A_hcells (Z.b2z text) 0 0 0 0 0 0 0 0)
      with (firstn 2 (a8A_hcells (Z.b2z text) 0 0 0 0 0 0 0 0) ++ C8 (wz 0)
              :: skipn 3 (a8A_hcells (Z.b2z text) 0 0 0 0 0 0 0 0)) in HCd.
    pose proof (cells_getA m5 (A + 16) _ _ _ HCd) as C24.
    change (Z.of_nat (cells_size (firstn 2 (a8A_hcells (Z.b2z text) 0 0 0 0 0 0 0 0)))) with 8 in C24.
    replace (A + 16 + 8) with (A + 24) in C24 by lia.
    eapply (A8_segB.a8A_tms FR fc (ac_s1 F) (V_A F) _ RNG m5 A b0 b1 b2 b3 (wz 0));
      [ exact AMR | exact B0R | exact B1R | exact B2R | exact B3R | exact MId
      | exact (ax8_hsz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AXd' INH 24 ltac:(lia)) | exact C24
      | exact (HRS 24 ltac:(lia)) | exact (HR 24 8 ltac:(lia) ltac:(lia) ltac:(lia)) | ].
    intros m6 MU6 WM6 MI6 CTM t13 t14 t17.
    rewrite <- ETM in CTM.
    assert (MU6b : munch [(A + 16 + 8, A + 16 + 8 + 8)] m5 m6)
      by (replace (A + 16 + 8) with (A + 24) by lia; replace (A + 24 + 8) with (A + 32) by lia; exact MU6).
    assert (CTMb : rw_cells psegs m6 (A + 16 + 8) [C8 (wz time)])
      by (replace (A + 16 + 8) with (A + 24) by lia; exact CTM).
    destruct (A8_axA.hdr_putA LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d2x s m5 m6 cD p A pre0 errv
                _ _ (C8 (wz time)) _ 8 8
                AXd' AOKs L4 HCd eq_refl eq_refl eq_refl eq_refl MU6b WM6 MI6 CTMb) as [AX6 HC6].
    change (firstn 2 (a8A_hcells (Z.b2z text) 0 0 0 0 0 0 0 0) ++ C8 (wz time)
              :: skipn 3 (a8A_hcells (Z.b2z text) 0 0 0 0 0 0 0 0))
      with (a8A_hcells (Z.b2z text) time 0 0 0 0 0 0 0) in HC6.
    apply evt_done.
    (* ==== os = dsl_choice 256 ; h->os ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 256) (A_hsiteA.choiceDA 256));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH1 : A_hsiteA.choiceDA 256 d2x = ((Z.to_N (fst (u8DA d2x)) mod 256)%N, snd (u8DA d2x)))
      by (unfold A_hsiteA.choiceDA; destruct (u8DA d2x); reflexivity).
    rewrite ECH1. cbn [fst snd]. cbv beta.
    pose proof AX6 as (MO6 & FRM6 & _ & _ & _ & _ & _ & _ & _ & MF6 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d2x s m6 cD _ LBL errv AOKs FP MO6
                ltac:(rewrite (mfa_prog _ _ _ MF6); exact NP))
      as (V6 & PB6 & MI6' & PRE6 & PL6 & SZP6 & RV6 & RP6 & FV6 & FP6 & FPS6 & _ & _).
    apply im_prefix.
    eapply (A8_segB.a8A_rb FR fc (ac_s1 F) (V_A F) A8_segA.A8_ROS A8_segA.A8_OS (or_introl (conj eq_refl eq_refl))
              _ RNG m6 cD (to_bytes (d_prog d2x)));
      [ exact V6 | exact PB6 | exact MI6' | exact PRE6 | exact PL6 | exact SZP6 | exact RV6 | exact RP6 | exact FV6
      | exact FP6 | exact FPS6 | ].
    intros m7 r10 r14 V7 PB7 MI7 SZP7 MU7 WM7.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K d2x s m6 m7 cD _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AX6 AOKs K0 V7 MI7 MU7 WM7
                RP1) as (UBe & AXe & KSe).
    set (os := (Z.to_N (fst (u8DA d2x)) mod 256)%N) in *.
    set (dE := snd (u8DA d2x)) in *. set (cE := set_pc cD (u8_pc cD)) in *.
    pose proof (A8_axA.choice256_valA _ _ _ UBe) as EOS.
    pose proof (u8_val_range cD (to_bytes (d_prog d2x))) as OSR.
    pose proof (hc_keep8 pre0 p A m6 m7 _ (proj1 KSe) HC6 eq_refl) as HC7.
    pose proof AXe as (_ & FRMe & _).
    change (a8A_hcells (Z.b2z text) time 0 0 0 0 0 0 0)
      with (firstn 4 (a8A_hcells (Z.b2z text) time 0 0 0 0 0 0 0) ++ C4 (wz 0)
              :: skipn 5 (a8A_hcells (Z.b2z text) time 0 0 0 0 0 0 0)) in HC7.
    pose proof (cells_getA m7 (A + 16) _ _ _ HC7) as C36.
    change (Z.of_nat (cells_size (firstn 4 (a8A_hcells (Z.b2z text) time 0 0 0 0 0 0 0)))) with 20 in C36.
    replace (A + 16 + 20) with (A + 36) in C36 by lia.
    eapply (A8_segB.a8A_w4 FR fc (ac_s1 F) (V_A F) A8_segA.A8_OS A8_segA.A8_RXF 36
              (or_introl (conj eq_refl (conj eq_refl eq_refl))) _ RNG m7 A (u8_val cD (to_bytes (d_prog d2x))) (wz 0));
      [ exact AMR | exact OSR | exact MI7
      | exact (ax8_hsz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AXe INH 36 ltac:(lia)) | exact C36
      | exact (HRS 36 ltac:(lia)) | exact (HR 36 4 ltac:(lia) ltac:(lia) ltac:(lia)) | ].
    intros m8 MU8 WM8 MI8 COS q14.
    rewrite <- EOS in COS.
    assert (MU8b : munch [(A + 16 + 20, A + 16 + 20 + 4)] m7 m8)
      by (replace (A + 16 + 20) with (A + 36) by lia; exact MU8).
    assert (COSb : rw_cells psegs m8 (A + 16 + 20) [C4 (wz (Z.of_N os))])
      by (replace (A + 16 + 20) with (A + 36) by lia; exact COS).
    destruct (A8_axA.hdr_putA LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K dE s m7 m8 cE p A pre0 errv
                _ _ (C4 (wz (Z.of_N os))) _ 20 4
                AXe AOKs L4 HC7 eq_refl eq_refl eq_refl eq_refl MU8b WM8 MI8 COSb) as [AX8a HC8].
    change (firstn 4 (a8A_hcells (Z.b2z text) time 0 0 0 0 0 0 0) ++ C4 (wz (Z.of_N os))
              :: skipn 5 (a8A_hcells (Z.b2z text) time 0 0 0 0 0 0 0))
      with (a8A_hcells (Z.b2z text) time 0 (Z.of_N os) 0 0 0 0 0) in HC8.
    apply evt_done.
    (* ==== xflags = dsl_choice 256 ; h->xflags ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.dsl_choice 256) (A_hsiteA.choiceDA 256));
      [intros st0; apply A_hsiteA.dsl_choice_runA|].
    assert (ECH2 : A_hsiteA.choiceDA 256 dE = ((Z.to_N (fst (u8DA dE)) mod 256)%N, snd (u8DA dE)))
      by (unfold A_hsiteA.choiceDA; destruct (u8DA dE); reflexivity).
    rewrite ECH2. cbn [fst snd]. cbv beta.
    pose proof AX8a as (MO8 & FRM8 & _ & _ & _ & _ & _ & _ & _ & MF8 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG dE s m8 cE _ LBL errv AOKs FP MO8
                ltac:(rewrite (mfa_prog _ _ _ MF8); exact NP))
      as (V8 & PB8 & MI8' & PRE8 & PL8 & SZP8 & RV8 & RP8 & FV8 & FP8 & FPS8 & _ & _).
    apply im_prefix.
    eapply (A8_segB.a8A_rb FR fc (ac_s1 F) (V_A F) A8_segA.A8_RXF A8_segA.A8_XF (or_intror (conj eq_refl eq_refl))
              _ RNG m8 cE (to_bytes (d_prog dE)));
      [ exact V8 | exact PB8 | exact MI8' | exact PRE8 | exact PL8 | exact SZP8 | exact RV8 | exact RP8 | exact FV8
      | exact FP8 | exact FPS8 | ].
    intros m9 n10 n14 V9 PB9 MI9 SZP9 MU9 WM9.
    destruct (A_inlrdA.u8_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2 LA2 LBL
                ps (ac_s1 F) _ K dE s m8 m9 cE _ errv [(V_A F + 16, V_A F + 24)] (fun a H => H) AX8a AOKs K0 V9 MI9 MU9 WM9
                RP1) as (UBg & AXg & KSg).
    set (xf := (Z.to_N (fst (u8DA dE)) mod 256)%N) in *.
    set (dG := snd (u8DA dE)) in *. set (cG := set_pc cE (u8_pc cE)) in *.
    pose proof (A8_axA.choice256_valA _ _ _ UBg) as EXF.
    pose proof (u8_val_range cE (to_bytes (d_prog dE))) as XFR.
    pose proof (hc_keep8 pre0 p A m8 m9 _ (proj1 KSg) HC8 eq_refl) as HC9.
    pose proof AXg as (_ & FRMg & _).
    change (a8A_hcells (Z.b2z text) time 0 (Z.of_N os) 0 0 0 0 0)
      with (firstn 3 (a8A_hcells (Z.b2z text) time 0 (Z.of_N os) 0 0 0 0 0) ++ C4 (wz 0)
              :: skipn 4 (a8A_hcells (Z.b2z text) time 0 (Z.of_N os) 0 0 0 0 0)) in HC9.
    pose proof (cells_getA m9 (A + 16) _ _ _ HC9) as C32.
    change (Z.of_nat (cells_size (firstn 3 (a8A_hcells (Z.b2z text) time 0 (Z.of_N os) 0 0 0 0 0)))) with 16 in C32.
    replace (A + 16 + 16) with (A + 32) in C32 by lia.
    eapply (A8_segB.a8A_w4 FR fc (ac_s1 F) (V_A F) A8_segA.A8_XF A8_segA.A8_N2 32
              (or_intror (conj eq_refl (conj eq_refl eq_refl))) _ RNG m9 A (u8_val cE (to_bytes (d_prog dE))) (wz 0));
      [ exact AMR | exact XFR | exact MI9
      | exact (ax8_hsz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AXg INH 32 ltac:(lia)) | exact C32
      | exact (HRS 32 ltac:(lia)) | exact (HR 32 4 ltac:(lia) ltac:(lia) ltac:(lia)) | ].
    intros m10 MU10 WM10 MI10 CXF o14.
    rewrite <- EXF in CXF.
    assert (MU10b : munch [(A + 16 + 16, A + 16 + 16 + 4)] m9 m10)
      by (replace (A + 16 + 16) with (A + 32) by lia; exact MU10).
    assert (CXFb : rw_cells psegs m10 (A + 16 + 16) [C4 (wz (Z.of_N xf))])
      by (replace (A + 16 + 16) with (A + 32) by lia; exact CXF).
    destruct (A8_axA.hdr_putA LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K dG s m9 m10 cG p A pre0 errv
                _ _ (C4 (wz (Z.of_N xf))) _ 16 4
                AXg AOKs L4 HC9 eq_refl eq_refl eq_refl eq_refl MU10b WM10 MI10 CXFb) as [AX10 HC10].
    change (firstn 3 (a8A_hcells (Z.b2z text) time 0 (Z.of_N os) 0 0 0 0 0) ++ C4 (wz (Z.of_N xf))
              :: skipn 4 (a8A_hcells (Z.b2z text) time 0 (Z.of_N os) 0 0 0 0 0))
      with (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0) in HC10.
    apply evt_done.
    (* ==== hcrc = dsl_flag: the refill, the frame's word 224, the take, the frame's word 160 and h->hcrc ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    cbv beta.
    change (flagD dG) with (flag_takeD (flag_refill dG)).
    pose proof AX10 as (MO10 & FRM10 & _ & _ & _ & _ & _ & _ & _ & MF10 & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG dG s m10 cG _ LBL errv AOKs FP MO10
                ltac:(rewrite (mfa_prog _ _ _ MF10); exact NP))
      as (V10 & PB10 & MI10' & PRE10 & PL10 & SZP10 & RV10 & RP10 & FV10 & FP10 & FPS10 & FOK10 & _).
    destruct (fill_bounds8 cG (to_bytes (d_prog dG)) FOK10) as (FBH & FNH).
    apply im_prefix.
    eapply (A8_segC.a8A_f2 FR fc (ac_s1 F) (V_A F) _ RNG m10 cG (to_bytes (d_prog dG)));
      [ exact V10 | exact PB10 | exact MI10' | exact PRE10 | exact PL10 | exact SZP10 | exact RV10 | exact RP10
      | exact FV10 | exact FP10 | exact FPS10
      | destruct FOK10 as [_ FN10]; clear - FN10; lia | ].
    intros m11 l10 l12 l13 V11 PB11 MI11 SZP11 MU11 WM11.
    destruct (A_inlrdA.flag_fill_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2
                LA2 LBL ps (ac_s1 F) _ K dG s m10 m11 cG _ errv [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)]
                (fun a H => H) AX10 AOKs K0 V11 MI11 MU11 WM11 RP2) as (AXh & KSh).
    set (dH := flag_refill dG) in *. set (cH := fill_vmc cG (to_bytes (d_prog dG))) in *.
    pose proof (hc_keep8 pre0 p A m10 m11 _ (proj1 KSh) HC10 eq_refl) as HC11.
    pose proof (take_pre8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AXh ltac:(clear - FNH; lia)) as NBDH.
    pose proof AXh as (MOh & FRMh & _).
    pose proof MOh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIh & _).
    assert (AFh : aframeA F T X hv sn st h2 fsv m11) by exact FRMh.
    (* r2: flag 2's take parks ONE frame word, 168 (index 21) *)
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m11 21%nat ltac:(lia) AFh) as C168h.
    pose proof AXh as (MOh2 & _). pose proof MOh2 as (Vh & _).
    change (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0)
      with (firstn 13 (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0) ++ C4 (wz 0)
              :: skipn 14 (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0)) in HC11.
    pose proof (cells_getA m11 (A + 16) _ _ _ HC11) as C84.
    change (Z.of_nat (cells_size (firstn 13 (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0))))
      with 68 in C84.
    replace (A + 16 + 68) with (A + 84) in C84 by lia.
    eapply (A8_segC.a8A_t2s FR fc (ac_s1 F) (V_A F) _ RNG m11 A cH (wz 0) (wz (ax_168 X)));
      [ exact Vh | exact MIh | exact RV10 | exact FV10 | exact FBH | exact FNH | exact AMR | exact S32 | exact S47
      | exact PS1 | exact VFR | exact VP | exact (proj1 (SHV 84 ltac:(lia))) | exact (proj2 (SHV 84 ltac:(lia)))
      | exact (ax8_hsz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AXh INH 84 ltac:(lia)) | exact C84 | exact C168h
      | exact (HRS 84 ltac:(lia)) | exact (HR 84 4 ltac:(lia) ltac:(lia) ltac:(lia)) | apply RSo; lia | ].
    intros mb mc k13 k14 Vb3 MIb3 MUb3 WMb3 MIc3 MUc3 WMc3 C84' C168'.
    (* -- the take (r2: no frame word before it) -- *)
    destruct (A_inlrdA.flag_take_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2
                LA2 LBL ps (ac_s1 F) _ K dH s m11 mb cH _ errv [(V_A F + 576, V_A F + 584)] (fun a H => H) AXh AOKs K0 NBDH
                Vb3 MIb3 MUb3 WMb3 RP3) as (FVH & AXb3 & KSb3).
    set (hcrc := fst (flag_takeD dH)) in *.
    pose proof (hc_keep8 pre0 p A m11 mb _ (proj1 KSb3) HC11 eq_refl) as HCb3.
    (* -- the frame's word 168 and h->hcrc -- *)
    pose proof AXb3 as (_ & FRMb3 & _).
    assert (AFb3 : aframeA F T X hv sn st h2 fsv mb) by exact FRMb3.
    assert (AFc3 : aframeA F T (AFrameWA.ascr_set168 X (Z.shiftr (A + 84) 3 + SHB)) hv sn st h2 fsv mc).
    { apply (AFrameWA.aframe_setsA F T X _ hv sn st h2 fsv
               [(A + 84, A + 88); (ac_s1 F + 168, ac_s1 F + 176)] mb mc [(21%nat, Z.shiftr (A + 84) 3 + SHB)]
               FSV AFb3 MUc3 WMc3).
      - cbn [map fst]. repeat (apply List.NoDup_cons; [cbn [In]; lia|]). apply List.NoDup_nil.
      - apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C168']| apply List.Forall_nil].
      - intros i Hi NI. cbn [map fst In] in NI. cbn [disjoint_from]. clear - Hi NI PS1. repeat split; try exact I; lia.
      - cbn [disjoint_from]. clear - PS1. repeat split; try exact I; lia.
      - reflexivity. }
    pose proof (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                  F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _
                  (aframe_cells (ac_fr F) T (AFrameWA.ascr_set168 X (Z.shiftr (A + 84) 3 + SHB)) hv sn st h2 fsv)
                  K _ s mb mc _ _ errv [(A + 84, A + 88); (ac_s1 F + 168, ac_s1 F + 176)] [(A + 84, A + 88)]
                  AXb3 AOKs L4 MUc3 WMc3 MIc3
                  ltac:(constructor; [right; left; reflexivity
                                     | constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor]])
                  ltac:(intros iv [<-|[]]; exists (p, A, 96); split; [left; reflexivity|];
                        unfold ab3_addr, ab3_size; cbn; lia)
                  AFc3 eq_refl) as AXc3.
    rewrite <- FVH in C84'.
    assert (HCc3 : rw_cells psegs mc (A + 16)
                     (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z hcrc))).
    { change (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z hcrc))
        with (firstn 13 (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0) ++ C4 (wz (Z.b2z hcrc))
                :: skipn 14 (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0)).
      eapply cells_putWA; [exact HCb3| exact MUc3| exact WMc3| | | | reflexivity].
      - change (Z.of_nat (cells_size (firstn 13 (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0))))
          with 68.
        cbn [disjoint_from]. clear - PS1. repeat split; lia.
      - change (Z.of_nat (cells_size (firstn 13 (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0))))
          with 68.
        change (Z.of_nat (cells_size (skipn 14 (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0))))
          with 8.
        cbn [disjoint_from csize]. clear - PS1. repeat split; lia.
      - change (Z.of_nat (cells_size (firstn 13 (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 0))))
          with 68.
        replace (A + 16 + 68) with (A + 84) by lia. exact C84'. }
    apply evt_done.
    (* a1 still holds frame_end as the last read loaded it: the record's frame_end is not moved by a refill *)
    rewrite <- (fill_fe8 cG (to_bytes (d_prog dG))).
    eapply (KK mc (take_vmc cH) (snd (flag_takeD dH)) text time os xf hcrc);
      [ exact AXc3 | exact HCc3 | exact TMR | unfold os; apply N.mod_lt; lia | unfold xf; apply N.mod_lt; lia ].
  Qed.

  (** PART 1: from the header's grant (the machine at flag 1's refill when V's reservoir is empty, at its take
      else) to flag 3's reservoir test *)
  Lemma flds8A : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (p : aptrA) (A : Z) (pre0 : list ablk3) (errv : word) (pc : Z)
      {B} (k : bool -> Z -> N -> N -> bool -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c
      ((p, A, 96) :: pre0) errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> cells_size fsv = 104%nat ->
    0 <= K -> (4 <= length LA2)%nat -> 0 < zlength (d_prog d0) ->
    rw_cells psegs m (A + 16) (a8A_hcells 0 0 0 0 0 0 0 0 0) ->
    ((mv_nbits c = 0 /\ pc = A8_segA.A8_F1) \/ (mv_nbits c <> 0 /\ pc = A8_segA.A8_T1)) ->
    (forall (m' : mem) (c' : vmc) (d' : DS) (text : bool) (time : Z) (os xf : N) (hcrc : bool)
            (y5 y6 y7 y10 y13 y14 y15 y16 y17 : word),
       AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F)
         (aframe_cells (ac_fr F) T (AFrameWA.ascr_set168 X (Z.shiftr (A + 84) 3 + SHB))
            hv sn st h2 fsv) K d' s m' c' ((p, A, 96) :: pre0) errv ->
       rw_cells psegs m' (A + 16) (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) 0 0 0 0 (Z.b2z hcrc)) ->
       0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
       implMDA RNG (k text time os xf hcrc d') s Q
         (MS (mkR y1 (wz (ac_s1 F)) x3 x4 y5 y6 y7 x8 (wz (ac_s1 F)) y10 (wz (mv_frame_end c')) (wz (mv_nbits c'))
                  y13 y14 y15 y16 y17 (wz (A + 84)) x19 x20 (wz A) (wz SHB) x23 (wz (A + 16)) x25 (wz (V_A F)) x27
                  x28 x29 x30 x31)
             FR (wz A8_segA.A8_N3) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD DslPrimD.dsl_flag (fun text => bindD DslPrimD.dsl_u32 (fun time =>
                   bindD (DslPrimD.dsl_choice 256) (fun os => bindD (DslPrimD.dsl_choice 256) (fun xf =>
                   bindD DslPrimD.dsl_flag (fun hcrc => k text time os xf hcrc))))) d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 (wz A) (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K d s m c p A pre0 errv pc B k Q FR fc
           y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP FSV K0 L4 NP HC PCN KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof (@ATOP_lo rc) as AL.
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO S1R; lia).
    assert (RP2 : rd_piecesA F [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
      by (constructor; [left; cbn [fst snd]; lia| constructor; [right; cbn [fst snd]; lia| constructor]]).
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    cbv beta.
    change (flagD d) with (flag_takeD (flag_refill d)).
    pose proof AX as (MOa & FRMa & _ & _ & _ & _ & _ & _ & _ & MFa & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c _ LBL errv AOKs FP MOa
                ltac:(rewrite (mfa_prog _ _ _ MFa); exact NP))
      as (Va & PBa & MIa & PREa & PLa & SZPa & RVa & RPa & FVa & FPa & FPSa & FOKa & VIMa).
    destruct (fill_bounds8 c (to_bytes (d_prog d)) FOKa) as (_ & NBf).
    destruct PCN as [(NB0 & ->)|(NBN & ->)].
    - (* the reservoir is empty: flag 1's refill *)
      apply im_prefix.
      eapply (A8_segB.a8A_f1 FR fc (ac_s1 F) (V_A F) _ RNG m c (to_bytes (d_prog d)));
        [ exact Va | exact PBa | exact MIa | exact PREa | exact PLa | exact SZPa | exact RVa | exact RPa | exact FVa
        | exact FPa | exact FPSa | ].
      intros mf z12 Vf PBf MIf SZPf MUf WMf.
      assert (Vf' : VAT psegs mf (V_A F) (fill_vmc c (to_bytes (d_prog d)))).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdV.flag_fill_vmc. rewrite NB0. exact Vf. }
      destruct (A_inlrdA.flag_fill_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0
                  d2 LA2 LBL ps (ac_s1 F) _ K d s m mf c _ errv [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)]
                  (fun a H => H) AX AOKs K0 Vf' MIf MUf WMf RP2) as (AXf & KSf).
      apply evt_done.
      eapply (flds8_t1A F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K (flag_refill d) s mf
                (fill_vmc c (to_bytes (d_prog d))) p A pre0 errv k Q FR fc);
        [ exact AXf | exact AOK | exact ESP | exact FP | exact FSV | exact K0 | exact L4 | exact NP
        | exact (hc_keep8 pre0 p A m mf _ (proj1 KSf) HC eq_refl) | clear - NBf; lia | exact KK ].
    - (* the reservoir holds a bit: the machine is at the take ; the model's refill moves nothing *)
      assert (Vf' : VAT psegs m (V_A F) (fill_vmc c (to_bytes (d_prog d)))).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdV.flag_fill_vmc.
        rewrite (proj2 (Z.eqb_neq _ _) NBN). exact Va. }
      destruct (A_inlrdA.flag_fill_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0
                  d2 LA2 LBL ps (ac_s1 F) _ K d s m m c _ errv [] (fun a H => H) AX AOKs K0 Vf' MIa (munch_refl [] m)
                  (wmono_refl psegs m) (Forall_nil _)) as (AXf & KSf).
      eapply (flds8_t1A F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K (flag_refill d) s m
                (fill_vmc c (to_bytes (d_prog d))) p A pre0 errv k Q FR fc);
        [ exact AXf | exact AOK | exact ESP | exact FP | exact FSV | exact K0 | exact L4 | exact NP
        | exact HC | clear - NBf; lia | exact KK ].
  Qed.
End Arm8B1A.
