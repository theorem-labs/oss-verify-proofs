(*                      (row A_A08, the ASan twin of arm 8 on r2): THE r2 PORT of relabel e12's                         
   (        A8_b3A r0,       ; replay count 0) onto my r2 walk (A8_segD: a8A_f4 a8A_f5 a8A_t4 a8A_cs a8A_nms a8A_cms;
   A8_segE: a8A_t5s). hc_keepI8, cs_res8: word for word e12. r2 CHANGES: 11-15's a8A_f45 is two r2 lemmas (a8A_f4 with
   SHB in s6 and no frame word; a8A_f5 with SHB from the frame's word 456, as s6 holds &h->name there); the stores read
   SHB from 456 (11-15: 512); [nm8A] over r2's registers (node s5, SHB s6 at A8_S4, s6 = &h->name at A8_S5, V s10;
   s2 / s4 / s8 kept); [cm8A] gains the op index [k5] (s4 at A8_S5): r2's flag-5 take FIRST parks s4 at the frame's word
   424 (for the join) and sets s4 = &h->comment (11-15: s3 = the op index, s5 = &h->comment): the take is
   A8_segE.a8A_t5s (the frame store and V's reservoir in two memory steps), the frame word closed by A8_axA.ax8A_wrW,
   and the continuation's frame is ascr_set424 X k5. H_flag (no r2 module) -> D17b/DUA/Tr2/Sp/H_flagP (   ).
   THE 11-15 HEADER FOLLOWS.
   r0 (      ,                 ,           ; G2 piece 3, the ASan ORIGINAL image; arm 8 [def_header], MINE). UNREAD.
   Orig/DUA/Sp/A8_b3A.v: ARM 8's BODY, PART 3: THE NAME AND THE COMMENT, over the contract set r4 + A8_axA r4:
   [nm8A] from flag 4's reservoir test (target_run + 0x5404, A8_segA.A8_S4) to flag 5's (+ 0x549c, A8_S5):
     fn = dsl_flag ; s6 = &h->name ; fn = 0 -> on | name = dsl_cstr(V) ; the shadow check ; h->name = name ;
   [cm8A] from flag 5's test (A8_S5) to deflateSetHeader's call (+ 0x5538, A8_SH):
     s3 = the op index ; fc = dsl_flag ; s5 = &h->comment ; fc = 0 -> on | comment = dsl_cstr(V) ; h->comment.
   AT       's PHASE INVARIANT with the frame = the contract's 704 bytes; the rest of the arm is ONE CONTINUATION
   PREMISE each. The patched text's a8A_nmA / a8A_cmA (DUA/Sp/A8_axA.v l.2445-2720) restated over the original's
   code: the flag is INLINED there (A8_b1A's recipe: A8_segA.a8A_f45 + A_inlrdA.flag_fill_close ; a8A_t4 / a8A_t5 +
   flag_take_close) ; the string = the kept A8_axA.ax8A_cs (r4: its premise `sp <= ac_sp F - 32`) ; the store =
   A8_segA.a8A_nms / a8A_cms re-closed by the kept A8_axA.hdr_putIA ; what the continuation gets of the other new
   blocks is the kept A8_axA.nkeepXA (as the patched one).
   LOCAL (code-free): hc_keepI8 (the header's cells through a step that keeps the new blocks, the header anywhere
   among them: A8_b1A.hc_keep8 with `In`).
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": the shadow check before each of the two header stores and the slow
   path of the inlined reads (the segment lemmas walk the report branches as not taken). Nothing else.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A_copyTA A8_tailA A8_axA A_wdsiteS A_ksiteA ShadowKitA ASegKitA ArmKitM1A ArmKitM2A ArmReadA A_tr_tailA A_tr_closeA AFrameWA ASpPres ASpKitS AFpZoneA ATopKitA A38_kitA A4_ubA A4_hsetA A8_segA A8_segD A8_segE.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8 H_u16 H_take H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: for 11-15's H_flag (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdV A_inlrdS A_inlrdA A_inlrdPA A_csiteS A_csiteA A8_b1A.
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
Local Notation flag_takeD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdS.flag_takeD.
Local Notation fill_vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdV.flag_fill_vmc.
Local Notation ftake_vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_inlrdV.flag_take_vmc.
Local Notation MDZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj).
Local Notation fpk_refl := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl.
Local Notation cstrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_csiteS.cstrA.
Local Notation nkeepXA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.nkeepXA.
Local Notation nkeepX_ofA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.nkeepX_ofA.
Local Notation nkeepX_transA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A8_axA.nkeepX_transA.

Section Arm8B3A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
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
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis AMC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF.

  (** the header's cells ride through a step that keeps the new blocks, the header anywhere among them *)
  Lemma hc_keepI8 : forall (pre : list ablk3) (p : aptrA) (A : Z) (m m' : mem) (cs : list cell),
    nkeepA pre m m' -> In (p, A, 96) pre -> rw_cells psegs m (A + 16) cs -> Z.of_nat (cells_size cs) = 80 ->
    rw_cells psegs m' (A + 16) cs.
  Proof.
    intros pre p A m m' cs NK IN HC SZ.
    eapply nkeep_rw_cellsA; [exact NK| exact IN| unfold ab3_addr; cbn [fst snd]; lia
                            | unfold ab3_addr, ab3_size; cbn [fst snd]; lia| exact HC].
  Qed.

  (** what a returned string is, for the store that follows: the word a0 holds, in range, and the new block *)
  Lemma cs_res8 : forall F RNG' (s' : PStateA) (m' : mem) (pre pre' : list ablk3) LA2 LBL (res : option (list Z)) (a0 : word),
    actx_siteA F -> AHEAPa (ac_L F) RNG' (psa_m s') (LBa F (pre' ++ LA2) LBL) m' ->
    match res with
    | None => a0 = wz 0 /\ pre' = pre
    | Some l => exists (p : aptrA) (A : Z),
        pre' = (p, A, 16 + zlength l) :: pre /\ a0 = wz (A + 16)
        /\ rw_cells psegs m' (A + 16) [CB (length l) (to_bytes l)]
        /\ Forall (fun v => 0 <= v < 256) l /\ In 0 l /\ zlength l <= 129
    end ->
    exists q : Z, a0 = wz q /\ 0 <= q < 2 ^ 64
      /\ match res with
         | None => q = 0 /\ pre' = pre
         | Some l => exists (pn : aptrA) (An : Z),
             pre' = (pn, An, 16 + zlength l) :: pre /\ q = An + 16
             /\ rw_cells psegs m' (An + 16) [CB (length l) (to_bytes l)]
             /\ Forall (fun v => 0 <= v < 256) l /\ In 0 l /\ zlength l <= 129
         end.
  Proof.
    intros F RNG' s' m' pre pre' LA2 LBL res a0 AOKs HP2 RES.
    pose proof (@ATOP_hi rc) as AH.
    destruct res as [l|].
    - destruct RES as (pn & An & EP & EA0 & BF & BY).
      exists (An + 16). split; [exact EA0|].
      pose proof (A8_axA.pre_blkA AI F RNG' s' pre' LA2 LBL m' (pn, An, 16 + zlength l) AOKs HP2
                    ltac:(rewrite EP; left; reflexivity)) as (B0 & BT & _).
      unfold ab3_addr, ab3_size in B0, BT. cbn [fst snd] in B0, BT.
      cbv beta delta [ZIface.zlength Prelim.zlength] in BT.
      split; [clear - B0 BT AH; lia|].
      exists pn, An. split; [exact EP|]. split; [reflexivity| exact (conj BF BY)].
    - destruct RES as (EA0 & EP). exists 0. split; [exact EA0|]. split; [lia|]. split; [reflexivity| exact EP].
  Qed.

  (** PART 3a: THE NAME *)
  Lemma nm8A : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (p : aptrA) (A : Z) (pre : list ablk3) (errv : word) (tx tm xf os ex el hc : Z)
      {B} (k : option (list Z) -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c pre errv ->
    In (p, A, 96) pre ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    0 <= K -> (4 <= length LA2)%nat -> 0 < zlength (d_prog d0) -> frm0 fc ->
    rw_cells psegs m (A + 16) (a8A_hcells tx tm xf os ex el 0 0 hc) ->
    (forall (nm : option (list Z)) (d' : DS) (s' : PStateA) (RNG' : footprint) (m' : mem) (c' : vmc)
            (pre' : list ablk3) (FR' : bvmap 5 word) (fc' : bv 32)
            (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       fpk (ac_L F) RNG RNG' -> frm0 fc' ->
       AX8 F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d' s' m' c' pre' errv ->
       nkeepXA pre (p, A, 96) m m' ->
       match nm with
       | None => pre' = pre /\ rw_cells psegs m' (A + 16) (a8A_hcells tx tm xf os ex el 0 0 hc)
       | Some l => exists (pn : aptrA) (An : Z), pre' = (pn, An, 16 + zlength l) :: pre
                   /\ rw_cells psegs m' (A + 16) (a8A_hcells tx tm xf os ex el (An + 16) 0 hc)
                   /\ rw_cells psegs m' (An + 16) [CB (length l) (to_bytes l)]
                   /\ Forall (fun v => 0 <= v < 256) l /\ In 0 l /\ zlength l <= 129
       end ->
       implMDA RNG' (k nm d') s' Q
         (MS (mkR z1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) z5 z6 z7 s0 (wz (ac_s1 F))
                  z10 z11 z12 z13 z14 z15 z16 z17 x18 x19 x20 (wz A) (wz (A + 56)) x23 x24 x25 (wz (V_A F)) x27
                  z28 z29 z30 z31)
             FR' (wz A8_segA.A8_S5) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (bindD DslPrimD.dsl_flag (fun fn =>
                   bindD (if fn then DslPrimD.dsl_cstr (amallocD RESV) DslZlib.Lz 128 else DslPrimD.ret None) k) d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F))
               x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz A) (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A8_segA.A8_S4) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K d s m c p A pre errv tx tm xf os ex el hc B k Q FR fc
           y1 x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x27 x28 x29 x30 x31
           AX INH AOK ESP FP RSV K0 L4 NP FC0 HC KN.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RVV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (S0' : 0 <= ac_s1 F) by (clear - S1R; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO S1R; lia).
    assert (RP2 : rd_piecesA F [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
      by (constructor; [left; cbn [fst snd]; lia| constructor; [right; cbn [fst snd]; lia| constructor]]).
    assert (RP3 : rd_piecesA F [(V_A F + 576, V_A F + 584)])
      by (constructor; [right; cbn [fst snd]; lia| constructor]).
    destruct (A8_b1A.hdr8_factsA AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps _ _ K d s m c _ errv p A AX INH AOK ESP)
      as (AMR & PS1 & VP & SHV & HR & HRS).
    (* ==== fn = dsl_flag: the refill ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    cbv beta.
    change (flagD d) with (flag_takeD (flag_refill d)).
    pose proof AX as (MOa & FRMa & _ & _ & _ & _ & _ & _ & _ & MFa & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c _ LBL errv AOKs FP MOa
                ltac:(rewrite (mfa_prog _ _ _ MFa); exact NP))
      as (Va & PBa & MIa & PREa & PLa & SZPa & RVa & RPa & FVa & FPa & FPSa & FOKa & VIMa).
    destruct (A8_b1A.fill_bounds8 c (to_bytes (d_prog d)) FOKa) as (FBf & FNf).
    apply im_prefix.
    eapply (A8_segD.a8A_f4 FR fc (ac_s1 F) (V_A F) _ RNG m c (to_bytes (d_prog d)));
      [ exact Va | exact PBa | exact MIa | exact PREa | exact PLa | exact SZPa | exact RVa | exact RPa | exact FVa
      | exact FPa | exact FPSa
      | destruct FOKa as [_ FNa]; clear - FNa; lia | ].
    intros m1 q10 q11 q12 V1 PB1 MI1 SZP1 MU1 WM1.
    destruct (A_inlrdA.flag_fill_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2
                LA2 LBL ps (ac_s1 F) _ K d s m m1 c _ errv [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)]
                (fun a H => H) AX AOKs K0 V1 MI1 MU1 WM1 RP2) as (AXf & KSf).
    set (dF := flag_refill d) in *. set (cF := fill_vmc c (to_bytes (d_prog d))) in *.
    pose proof (hc_keepI8 pre p A m m1 _ (proj1 KSf) INH HC eq_refl) as HC1.
    pose proof (A8_b1A.take_pre8 AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AXf ltac:(clear - FNf; lia)) as NBDF.
    pose proof AXf as (MOf & FRMf & _).
    pose proof MOf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIf & _).
    pose proof MOf as (Vf & _).
    set (d1 := snd (flag_takeD dF)) in *. set (c1 := ftake_vmc cF) in *.
    (* ==== the take: a2 = the bit ; s6 = &h->name ==== *)
    eapply (A8_segD.a8A_t4 FR fc (ac_s1 F) (V_A F) _ RNG m1 A cF);
      [ exact Vf | exact MIf | exact RVa | exact FVa | exact FBf | exact FNf | | ].
    - (* ======== the bit is clear: no name ======== *)
      intros FL mi r10 r11 Vi MIi MUi WMi.
      destruct (A_inlrdA.flag_take_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0
                  d2 LA2 LBL ps (ac_s1 F) _ K dF s m1 mi cF _ errv [(V_A F + 576, V_A F + 584)] (fun a H => H) AXf AOKs K0
                  NBDF Vi MIi MUi WMi RP3) as (FV3 & AXt & KSt).
      pose proof (hc_keepI8 pre p A m1 mi _ (proj1 KSt) INH HC1 eq_refl) as HCi.
      assert (EF : fst (flag_takeD dF) = false)
        by (destruct (fst (flag_takeD dF)); [exfalso; cbn in FV3; clear - FV3 FL; lia| reflexivity]).
      apply evt_done. cbv beta.
      rewrite EF.
      apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.ret None) (fun d' => (None, d'))); [intros st0; reflexivity|].
      cbn [fst snd].
      eapply (KN None d1 s RNG mi c1 pre FR fc);
        [ apply fpk_refl | exact FC0 | exact AXt
        | exact (nkeepX_transA _ _ _ _ _ (nkeepX_ofA _ _ _ _ (proj1 KSf)) (nkeepX_ofA _ _ _ _ (proj1 KSt)))
        | split; [reflexivity| exact HCi] ].
    - (* ======== the bit is set: name = dsl_cstr(V) ; h->name = name ======== *)
      intros FL mi r10 r11 Vi MIi MUi WMi.
      destruct (A_inlrdA.flag_take_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0
                  d2 LA2 LBL ps (ac_s1 F) _ K dF s m1 mi cF _ errv [(V_A F + 576, V_A F + 584)] (fun a H => H) AXf AOKs K0
                  NBDF Vi MIi MUi WMi RP3) as (FV3 & AXt & KSt).
      pose proof (hc_keepI8 pre p A m1 mi _ (proj1 KSt) INH HC1 eq_refl) as HCi.
      assert (EF : fst (flag_takeD dF) = true)
        by (destruct (fst (flag_takeD dF)); [reflexivity| exfalso; cbn in FV3; clear - FV3 FL; lia]).
      (* ---- a8A_cs: a0 = V ; jal dsl_cstr ---- *)
      eapply (A8_segD.a8A_cs FR fc (ac_s1 F) (V_A F) A8_segA.A8_NM A8_segA.A8_RET_NM (or_introl (conj eq_refl eq_refl))).
      apply evt_done. cbv beta.
      rewrite EF.
      change (DslPrimD.dsl_cstr (amallocD RESV) DslZlib.Lz 128) with (cstrA RESV).
      pose proof AXt as (MOt & _ & _ & _ & _ & _ & _ & _ & _ & MFt & _).
      pose proof MOt as (_ & _ & WFt & _ & _ & HPt & _).
      pose proof (vw_cur _ WFt) as (_ & PCFEt & _).
      eapply (A8_axA.ax8A_cs RESV LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF MSETF AMC ACI_DSLC
                ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
                F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d1 s mi c1 pre errv k Q FR fc);
        [ exact AXt | clear - ESPn; lia | exact AOKs | exact FP | exact RSV
        | rewrite (mfa_prog _ _ _ MFt); exact NP | exact PCFEt | exact K0
        | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_csiteS.CSTR_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK; clear - ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold A8_segA.A8_RET_NM; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FC0 | ].
      intros res d' s' RNG' m' c' pre' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR' fc' FPK' FC' AX2 [NK2 PR2] RES.
      pose proof AX2 as (MO2 & FRM2 & _).
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _).
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
      destruct (cs_res8 F RNG' s' m' pre pre' LA2 LBL res a0 AOKs HP2 RES) as (q & -> & QR & QM).
      assert (INH2 : In (p, A, 96) pre').
      { destruct res as [l|]; [destruct QM as (pn & An & -> & _); right; exact INH| destruct QM as (_ & ->); exact INH]. }
      pose proof (hc_keepI8 pre p A mi m' _ NK2 INH HCi eq_refl) as HC2.
      assert (FP' : fpA F RNG')
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG' RNG _ _ mi AOKs HPt FPK' FP).
      destruct (A38_kitA.frame_rngs38A F RNG' AOK ESP FP') as (RSo' & _).
      destruct (A8_b1A.hdr8_factsA AI glob_shzA F RNG' m0 d0 d2 LA2 LBL ps _ _ K d' s' m' c' _ errv p A AX2 INH2 AOK ESP)
        as (_ & _ & _ & _ & HR2 & HRS2).
      assert (AF2 : aframeA F T X hv sn st h2 fsv m') by exact FRM2.
      assert (C456b : rw_cells psegs m' (ac_s1 F + 456) [C8 (wz SHB)])
        by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m' 57%nat ltac:(lia) AF2).
      change (a8A_hcells tx tm xf os ex el 0 0 hc)
        with (firstn 8 (a8A_hcells tx tm xf os ex el 0 0 hc) ++ C8 (wz 0) :: skipn 9 (a8A_hcells tx tm xf os ex el 0 0 hc))
        in HC2.
      pose proof (cells_getA m' (A + 16) (firstn 8 (a8A_hcells tx tm xf os ex el 0 0 hc)) (C8 (wz 0))
                    (skipn 9 (a8A_hcells tx tm xf os ex el 0 0 hc)) HC2) as C56.
      change (Z.of_nat (cells_size (firstn 8 (a8A_hcells tx tm xf os ex el 0 0 hc)))) with 40 in C56.
      replace (A + 16 + 40) with (A + 56) in C56 by lia.
      (* ---- a8A_nms: back from dsl_cstr: the shadow check ; h->name = a0 ---- *)
      apply im_prefix.
      eapply (A8_segD.a8A_nms FR' fc' (ac_s1 F) (V_A F) _ RNG' m' A q (wz 0));
        [ exact AMR | exact QR | exact S0' | exact S47 | exact PS1 | exact MI2
        | exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AX2 INH2 56 ltac:(lia))
        | exact C56 | exact C456b | exact (HRS2 56 ltac:(lia)) | exact (HR2 56 8 ltac:(lia) ltac:(lia) ltac:(lia))
        | apply RSo'; lia | ].
      intros m3 MU3 WM3 MI3 C56' y11 y12.
      replace (A + 56) with (A + 16 + 40) in MU3, C56' by lia.
      replace (A + 64) with (A + 16 + 40 + 8) in MU3 by lia.
      destruct (A8_axA.hdr_putIA LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                  F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d' s' m' m3 c' p A pre' errv
                  (firstn 8 (a8A_hcells tx tm xf os ex el 0 0 hc)) (C8 (wz 0)) (C8 (wz q))
                  (skipn 9 (a8A_hcells tx tm xf os ex el 0 0 hc)) 40 8
                  AX2 INH2 AOKs L4 HC2 eq_refl eq_refl eq_refl eq_refl MU3 WM3 MI3 C56') as [AX3 HC3].
      apply evt_done. cbv beta.
      (* the other new blocks through the store: apart from the header *)
      assert (NKX3 : nkeepXA pre (p, A, 96) m' m3).
      { intros a (b & Hb & NE & Hr).
        assert (Hb' : In b pre').
        { destruct res as [l|]; [destruct QM as (pn & An & -> & _); right; exact Hb| destruct QM as (_ & ->); exact Hb]. }
        pose proof (A8_axA.pre_distinctA AI F RNG' s' pre' LA2 LBL m' b (p, A, 96) HP2 Hb' INH2 NE) as D.
        destruct (A8_axA.pre_blkA AI F RNG' s' pre' LA2 LBL m' b AOKs HP2 Hb') as (B0 & BT & _).
        split; [| apply WM3].
        apply MU3. destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in D, B0, BT, Hr. cbn [fst snd] in D, B0, BT, Hr.
        rewrite Mem.wa_unsigned by (clear - Hr B0 BT AH; lia). cbn [outside]. split; [clear - D Hr; lia| exact I]. }
      assert (NKX : nkeepXA pre (p, A, 96) m m3).
      { eapply nkeepX_transA; [| exact NKX3].
        eapply nkeepX_transA; [| exact (nkeepX_ofA _ _ _ _ NK2)].
        eapply nkeepX_transA; [exact (nkeepX_ofA _ _ _ _ (proj1 KSf))| exact (nkeepX_ofA _ _ _ _ (proj1 KSt))]. }
      destruct res as [l|].
      + destruct QM as (pn & An & -> & -> & BF & BYn).
        eapply (KN (Some l) d' s' RNG' m3 c' _ FR' fc'); [exact FPK'| exact FC'| exact AX3| exact NKX|].
        exists pn, An. split; [reflexivity|]. split; [exact HC3|].
        pose proof (A8_axA.pre_apartA AI F RNG' s' (pn, An, 16 + zlength l) pre LA2 LBL m' (p, A, 96) HP2 INH) as APT.
        unfold ab3_addr, ab3_size in APT. cbn [fst snd] in APT.
        cbv beta delta [ZIface.zlength Prelim.zlength] in APT.
        split; [| exact BYn].
        eapply rw_cells_transport; [exact BF| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
        clear - APT. repeat split; try exact I; lia.
      + destruct QM as (-> & ->).
        eapply (KN None d' s' RNG' m3 c' _ FR' fc'); [exact FPK'| exact FC'| exact AX3| exact NKX|].
        split; [reflexivity| exact HC3].
  Qed.

  (** PART 3b: THE COMMENT *)
  Lemma cm8A : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (p : aptrA) (A : Z) (pre : list ablk3) (errv : word) (tx tm xf os ex el nz hc k5 : Z)
      {B} (k : option (list Z) -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c pre errv ->
    In (p, A, 96) pre ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    0 <= K -> (4 <= length LA2)%nat -> 0 < zlength (d_prog d0) -> frm0 fc ->
    rw_cells psegs m (A + 16) (a8A_hcells tx tm xf os ex el nz 0 hc) ->
    (forall (cm : option (list Z)) (d' : DS) (s' : PStateA) (RNG' : footprint) (m' : mem) (c' : vmc)
            (pre' : list ablk3) (FR' : bvmap 5 word) (fc' : bv 32)
            (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       fpk (ac_L F) RNG RNG' -> frm0 fc' ->
       AX8 F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T (AFrameWA.ascr_set424 X k5) hv sn st h2 fsv)
         K d' s' m' c' pre' errv ->
       nkeepXA pre (p, A, 96) m m' ->
       match cm with
       | None => pre' = pre /\ rw_cells psegs m' (A + 16) (a8A_hcells tx tm xf os ex el nz 0 hc)
       | Some l => exists (pn : aptrA) (An : Z), pre' = (pn, An, 16 + zlength l) :: pre
                   /\ rw_cells psegs m' (A + 16) (a8A_hcells tx tm xf os ex el nz (An + 16) hc)
                   /\ rw_cells psegs m' (An + 16) [CB (length l) (to_bytes l)]
                   /\ Forall (fun v => 0 <= v < 256) l /\ In 0 l /\ zlength l <= 129
       end ->
       implMDA RNG' (k cm d') s' Q
         (MS (mkR z1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) z5 z6 z7 s0 (wz (ac_s1 F))
                  z10 z11 z12 z13 z14 z15 z16 z17 x18 x19 (wz (A + 72)) (wz A) x22 x23 x24 x25 (wz (V_A F)) x27
                  z28 z29 z30 z31)
             FR' (wz A8_segA.A8_SH) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (bindD DslPrimD.dsl_flag (fun fn =>
                   bindD (if fn then DslPrimD.dsl_cstr (amallocD RESV) DslZlib.Lz 128 else DslPrimD.ret None) k) d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F))
               x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (wz k5) (wz A) x22 x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A8_segA.A8_S5) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K d s m c p A pre errv tx tm xf os ex el nz hc k5 B k Q FR fc
           y1 x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31
           AX INH AOK ESP FP RSV K0 L4 NP FC0 HC KN.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RVV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    assert (S32 : 2 ^ 32 <= ac_s1 F) by (clear - S1R AL; lia).
    assert (S47 : ac_s1 F + 704 <= 2 ^ 47) by (clear - S1R; lia).
    assert (S0' : 0 <= ac_s1 F) by (clear - S1R; lia).
    assert (VFR : V_A F + VSIZE <= ac_s1 F \/ ac_s1 F + 704 <= V_A F) by (left; clear - VLO S1R; lia).
    assert (RP2 : rd_piecesA F [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
      by (constructor; [left; cbn [fst snd]; lia| constructor; [right; cbn [fst snd]; lia| constructor]]).
    assert (RP3 : rd_piecesA F [(V_A F + 576, V_A F + 584)])
      by (constructor; [right; cbn [fst snd]; lia| constructor]).
    destruct (A8_b1A.hdr8_factsA AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps _ _ K d s m c _ errv p A AX INH AOK ESP)
      as (AMR & PS1 & VP & SHV & HR & HRS).
    (* ==== fc = dsl_flag: the refill ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    cbv beta.
    change (flagD d) with (flag_takeD (flag_refill d)).
    pose proof AX as (MOa & FRMa & _ & _ & _ & _ & _ & _ & _ & MFa & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c _ LBL errv AOKs FP MOa
                ltac:(rewrite (mfa_prog _ _ _ MFa); exact NP))
      as (Va & PBa & MIa & PREa & PLa & SZPa & RVa & RPa & FVa & FPa & FPSa & FOKa & VIMa).
    destruct (A8_b1A.fill_bounds8 c (to_bytes (d_prog d)) FOKa) as (FBf & FNf).
    apply im_prefix.
    (* r2: s6 holds &h->name here: the read takes the shadow base from the frame's word 456 (index 57) *)
    assert (C456a : rw_cells psegs m (ac_s1 F + 456) [C8 (wz SHB)])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 57%nat ltac:(lia) FRMa).
    eapply (A8_segD.a8A_f5 FR fc (ac_s1 F) (V_A F) _ RNG m c (to_bytes (d_prog d)));
      [ exact Va | exact PBa | exact MIa | exact PREa | exact PLa | exact SZPa | exact RVa | exact RPa | exact FVa
      | exact FPa | exact FPSa | exact S32 | exact S47 | exact VFR | exact C456a | apply RSo; lia
      | destruct FOKa as [_ FNa]; clear - FNa; lia | ].
    intros m1 q10 q11 q12 V1 PB1 MI1 SZP1 MU1 WM1.
    destruct (A_inlrdA.flag_fill_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2
                LA2 LBL ps (ac_s1 F) _ K d s m m1 c _ errv [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)]
                (fun a H => H) AX AOKs K0 V1 MI1 MU1 WM1 RP2) as (AXf & KSf).
    set (dF := flag_refill d) in *. set (cF := fill_vmc c (to_bytes (d_prog d))) in *.
    pose proof (hc_keepI8 pre p A m m1 _ (proj1 KSf) INH HC eq_refl) as HC1.
    pose proof (A8_b1A.take_pre8 AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AXf ltac:(clear - FNf; lia)) as NBDF.
    pose proof AXf as (MOf & FRMf & _).
    pose proof MOf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIf & _).
    pose proof MOf as (Vf & _).
    set (d1 := snd (flag_takeD dF)) in *. set (c1 := ftake_vmc cF) in *.
    (* ==== r2: [S1 + 424] := the op index (s4) ; the take ; s4 = &h->comment (A8_segE.a8A_t5s, two memory steps) ==== *)
    assert (AFf : aframeA F T X hv sn st h2 fsv m1) by exact FRMf.
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m1 53%nat ltac:(lia) AFf) as C424f.
    set (X4 := AFrameWA.ascr_set424 X k5).
    assert (COM : forall (mf mi : mem),
              mem_inv psegs mf -> munch [(ac_s1 F + 424, ac_s1 F + 432)] m1 mf -> wmono psegs m1 mf ->
              rw_cells psegs mf (ac_s1 F + 424) [C8 (wz k5)] ->
              VAT psegs mi (V_A F) (set_bits cF (Z.shiftr (mv_bits cF) 1) (mv_nbits cF - 1)) -> mem_inv psegs mi ->
              munch [(V_A F + 576, V_A F + 584)] mf mi -> wmono psegs mf mi ->
              Z.b2z (fst (flag_takeD dF)) = Z.land (mv_bits cF) 1
              /\ AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X4 hv sn st h2 fsv) K d1 s mi c1 pre errv
              /\ nkeepXA pre (p, A, 96) m mi
              /\ rw_cells psegs mi (A + 16) (a8A_hcells tx tm xf os ex el nz 0 hc)).
    { intros mf mi MIw MUw WMw C424w Vi MIi MUi WMi.
      assert (AF4 : aframeA F T X4 hv sn st h2 fsv mf)
        by exact (AFrameWA.aframe_set424A F T X hv sn st h2 fsv m1 mf k5 AFf MUw WMw C424w).
      pose proof (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                    F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ (aframe_cells (ac_fr F) T X4 hv sn st h2 fsv)
                    K _ s m1 mf _ _ errv [(ac_s1 F + 424, ac_s1 F + 432)] [] AXf AOKs L4 MUw WMw MIw
                    ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor])
                    ltac:(intros iv [])
                    AF4 eq_refl) as AXw.
      (* the new blocks through the frame store: below target_run's frame *)
      assert (NKw : nkeepXA pre (p, A, 96) m1 mf).
      { intros a (b & Hb & NE & Hr).
        pose proof AXf as (MOq & _). pose proof MOq as (_ & _ & _ & _ & _ & HPq & _).
        destruct (A8_axA.pre_blkA AI F RNG s pre LA2 LBL m1 b AOKs HPq Hb) as (B0 & BT & _).
        split; [| apply WMw].
        apply MUw. destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in B0, BT, Hr. cbn [fst snd] in B0, BT, Hr.
        rewrite Mem.wa_unsigned by (clear - Hr B0 BT AH S1R; lia). cbn [outside].
        split; [clear - Hr BT S1R; lia| exact I]. }
      assert (HCw : rw_cells psegs mf (A + 16) (a8A_hcells tx tm xf os ex el nz 0 hc)).
      { apply (A8_b1A.hc_munch8 [(ac_s1 F + 424, ac_s1 F + 432)] A m1 mf _ HC1 eq_refl MUw WMw).
        cbn [disjoint_from]. split; [left; clear - PS1; lia| exact I]. }
      destruct (A_inlrdA.flag_take_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0
                  d2 LA2 LBL ps (ac_s1 F) _ K dF s mf mi cF _ errv [(V_A F + 576, V_A F + 584)] (fun a H => H) AXw AOKs K0
                  NBDF Vi MIi MUi WMi RP3) as (FV3 & AXt & KSt).
      split; [exact FV3|]. split; [exact AXt|]. split.
      - eapply nkeepX_transA; [exact (nkeepX_ofA _ _ _ _ (proj1 KSf))|].
        eapply nkeepX_transA; [exact NKw| exact (nkeepX_ofA _ _ _ _ (proj1 KSt))].
      - exact (hc_keepI8 pre p A mf mi _ (proj1 KSt) INH HCw eq_refl). }
    eapply (A8_segE.a8A_t5s FR fc (ac_s1 F) (V_A F) _ RNG m1 A cF (wz (ax_424 X)));
      [ exact Vf | exact MIf | exact RVa | exact FVa | exact FBf | exact FNf | exact S32 | exact S47 | exact VFR
      | exact C424f | apply RSo; lia | | ].
    - (* ======== the bit is clear: no comment ======== *)
      intros FL mf mi r10 r11 MIw MUw WMw C424w Vi MIi MUi WMi.
      destruct (COM mf mi MIw MUw WMw C424w Vi MIi MUi WMi) as (FV3 & AXt & NKt & HCi).
      assert (EF : fst (flag_takeD dF) = false)
        by (destruct (fst (flag_takeD dF)); [exfalso; cbn in FV3; clear - FV3 FL; lia| reflexivity]).
      apply evt_done. cbv beta.
      rewrite EF.
      apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.ret None) (fun d' => (None, d'))); [intros st0; reflexivity|].
      cbn [fst snd].
      eapply (KN None d1 s RNG mi c1 pre FR fc);
        [ apply fpk_refl | exact FC0 | exact AXt | exact NKt | split; [reflexivity| exact HCi] ].
    - (* ======== the bit is set: comment = dsl_cstr(V) ; h->comment = comment ======== *)
      intros FL mf mi r10 r11 MIw MUw WMw C424w Vi MIi MUi WMi.
      destruct (COM mf mi MIw MUw WMw C424w Vi MIi MUi WMi) as (FV3 & AXt & NKt & HCi).
      assert (EF : fst (flag_takeD dF) = true)
        by (destruct (fst (flag_takeD dF)); [reflexivity| exfalso; cbn in FV3; clear - FV3 FL; lia]).
      (* ---- a8A_cs: a0 = V ; jal dsl_cstr ---- *)
      eapply (A8_segD.a8A_cs FR fc (ac_s1 F) (V_A F) A8_segA.A8_CM A8_segA.A8_RET_CM (or_intror (conj eq_refl eq_refl))).
      apply evt_done. cbv beta.
      rewrite EF.
      change (DslPrimD.dsl_cstr (amallocD RESV) DslZlib.Lz 128) with (cstrA RESV).
      pose proof AXt as (MOt & _ & _ & _ & _ & _ & _ & _ & _ & MFt & _).
      pose proof MOt as (_ & _ & WFt & _ & _ & HPt & _).
      pose proof (vw_cur _ WFt) as (_ & PCFEt & _).
      eapply (A8_axA.ax8A_cs RESV LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF MSETF AMC ACI_DSLC
                ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
                F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d1 s mi c1 pre errv k Q FR fc);
        [ exact AXt | clear - ESPn; lia | exact AOKs | exact FP | exact RSV
        | rewrite (mfa_prog _ _ _ MFt); exact NP | exact PCFEt | exact K0
        | unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_csiteS.CSTR_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.ZALLOC_STACK_A,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK; clear - ESPn; lia
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold A8_segA.A8_RET_CM; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FC0 | ].
      intros res d' s' RNG' m' c' pre' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR' fc' FPK' FC' AX2 [NK2 PR2] RES.
      pose proof AX2 as (MO2 & FRM2 & _).
      pose proof MO2 as (_ & _ & _ & _ & _ & HP2 & _).
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _).
      destruct (cs_res8 F RNG' s' m' pre pre' LA2 LBL res a0 AOKs HP2 RES) as (q & -> & QR & QM).
      assert (INH2 : In (p, A, 96) pre').
      { destruct res as [l|]; [destruct QM as (pn & An & -> & _); right; exact INH| destruct QM as (_ & ->); exact INH]. }
      pose proof (hc_keepI8 pre p A mi m' _ NK2 INH HCi eq_refl) as HC2.
      assert (FP' : fpA F RNG')
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG' RNG _ _ mi AOKs HPt FPK' FP).
      destruct (A38_kitA.frame_rngs38A F RNG' AOK ESP FP') as (RSo' & _).
      destruct (A8_b1A.hdr8_factsA AI glob_shzA F RNG' m0 d0 d2 LA2 LBL ps _ _ K d' s' m' c' _ errv p A AX2 INH2 AOK ESP)
        as (_ & _ & _ & _ & HR2 & HRS2).
      assert (AF2 : aframeA F T X4 hv sn st h2 fsv m') by exact FRM2.
      assert (C456b : rw_cells psegs m' (ac_s1 F + 456) [C8 (wz SHB)])
        by exact (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv m' 57%nat ltac:(lia) AF2).
      change (a8A_hcells tx tm xf os ex el nz 0 hc)
        with (firstn 11 (a8A_hcells tx tm xf os ex el nz 0 hc) ++ C8 (wz 0) :: skipn 12 (a8A_hcells tx tm xf os ex el nz 0 hc))
        in HC2.
      pose proof (cells_getA m' (A + 16) (firstn 11 (a8A_hcells tx tm xf os ex el nz 0 hc)) (C8 (wz 0))
                    (skipn 12 (a8A_hcells tx tm xf os ex el nz 0 hc)) HC2) as C72.
      change (Z.of_nat (cells_size (firstn 11 (a8A_hcells tx tm xf os ex el nz 0 hc)))) with 56 in C72.
      replace (A + 16 + 56) with (A + 72) in C72 by lia.
      (* ---- a8A_cms: back from dsl_cstr: the shadow check ; h->comment = a0 ---- *)
      apply im_prefix.
      eapply (A8_segD.a8A_cms FR' fc' (ac_s1 F) (V_A F) _ RNG' m' A q (wz 0));
        [ exact AMR | exact QR | exact S0' | exact S47 | exact PS1 | exact MI2
        | exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AX2 INH2 72 ltac:(lia))
        | exact C72 | exact C456b | exact (HRS2 72 ltac:(lia)) | exact (HR2 72 8 ltac:(lia) ltac:(lia) ltac:(lia))
        | apply RSo'; lia | ].
      intros m3 MU3 WM3 MI3 C72' y11 y12.
      replace (A + 72) with (A + 16 + 56) in MU3, C72' by lia.
      replace (A + 80) with (A + 16 + 56 + 8) in MU3 by lia.
      destruct (A8_axA.hdr_putIA LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                  F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K d' s' m' m3 c' p A pre' errv
                  (firstn 11 (a8A_hcells tx tm xf os ex el nz 0 hc)) (C8 (wz 0)) (C8 (wz q))
                  (skipn 12 (a8A_hcells tx tm xf os ex el nz 0 hc)) 56 8
                  AX2 INH2 AOKs L4 HC2 eq_refl eq_refl eq_refl eq_refl MU3 WM3 MI3 C72') as [AX3 HC3].
      apply evt_done. cbv beta.
      (* the other new blocks through the store: apart from the header *)
      assert (NKX3 : nkeepXA pre (p, A, 96) m' m3).
      { intros a (b & Hb & NE & Hr).
        assert (Hb' : In b pre').
        { destruct res as [l|]; [destruct QM as (pn & An & -> & _); right; exact Hb| destruct QM as (_ & ->); exact Hb]. }
        pose proof (A8_axA.pre_distinctA AI F RNG' s' pre' LA2 LBL m' b (p, A, 96) HP2 Hb' INH2 NE) as D.
        destruct (A8_axA.pre_blkA AI F RNG' s' pre' LA2 LBL m' b AOKs HP2 Hb') as (B0 & BT & _).
        split; [| apply WM3].
        apply MU3. destruct b as [[pb' Ab'] kb']. unfold ab3_addr, ab3_size in D, B0, BT, Hr. cbn [fst snd] in D, B0, BT, Hr.
        rewrite Mem.wa_unsigned by (clear - Hr B0 BT AH; lia). cbn [outside]. split; [clear - D Hr; lia| exact I]. }
      assert (NKX : nkeepXA pre (p, A, 96) m m3).
      { eapply nkeepX_transA; [| exact NKX3].
        eapply nkeepX_transA; [exact NKt| exact (nkeepX_ofA _ _ _ _ NK2)]. }
      destruct res as [l|].
      + destruct QM as (pn & An & -> & -> & BF & BYn).
        eapply (KN (Some l) d' s' RNG' m3 c' _ FR' fc'); [exact FPK'| exact FC'| exact AX3| exact NKX|].
        exists pn, An. split; [reflexivity|]. split; [exact HC3|].
        pose proof (A8_axA.pre_apartA AI F RNG' s' (pn, An, 16 + zlength l) pre LA2 LBL m' (p, A, 96) HP2 INH) as APT.
        unfold ab3_addr, ab3_size in APT. cbn [fst snd] in APT.
        cbv beta delta [ZIface.zlength Prelim.zlength] in APT.
        split; [| exact BYn].
        eapply rw_cells_transport; [exact BF| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
        clear - APT. repeat split; try exact I; lia.
      + destruct QM as (-> & ->).
        eapply (KN None d' s' RNG' m3 c' _ FR' fc'); [exact FPK'| exact FC'| exact AX3| exact NKX|].
        split; [reflexivity| exact HC3].
  Qed.
End Arm8B3A.
