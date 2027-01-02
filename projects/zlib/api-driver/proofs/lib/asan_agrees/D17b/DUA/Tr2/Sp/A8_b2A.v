(* EDITION 2 (                           , SUPERSEDES edition 1         , unplaced): [ext8A]'s continuation keeps s3
   (x19) instead of quantifying it (e12's z19): r2's extra field never writes s3 (only calls, which keep it), and the
   arm's tail needs s3 = the stream at deflateSetHeader's call (a8A_sh: mv a0,s3); a quantified register in a
   continuation PREMISE makes the caller prove it for every value. The inner KST likewise (u19 -> x19). Nothing else.
                        (row A_A08, the ASan twin of arm 8 on r2): THE r2 PORT of relabel e12's                         
   (        A8_b2A r1,       ; replay count 0) onto my r2 walk (      A8_segC: a8A_f3 a8A_t3s a8A_ex1 a8A_ex2 a8A_xe a8A_xs
   a8A_xsr; A8_zxA.zx8_siteA = ex3 + ex4 + the link). zalloc_refused8A, ax8_zpreA, trrec8_keepA, aframe_fsv8: word for
   word e12. [ext8A] RESTATED over r2 (                         ): the registers at A8_N3 and A8_S4 are r2's (s2 = node
   + 84, s4 = the op index k5, s5 = the node, s6 = SHB, s8 = node + 16, V in s10; 11-15 had the op index in s5 and the
   node in s2); the frame: flag 3's take parks &h->extra_len at 176 (11-15: 240); the extra field parks s2 / s8 at 152 /
   160 and moves the op index into s8 (11-15 parked the op index at 496), the bytes at 144 (11-15: 152); the link reads
   &V.arena at 496 and the shadow base at 456 (11-15: 472 / 512); xe restores s6, s4, s8, s2. The continuation's frame
   facts are r2's: ax_168 kept (flag 2's park), ax_176 = A + 48, ax_248 kept (the reset flag, which the note reads),
   for 11-15's ax_160 / ax_224 kept, ax_240 = A + 48. The model side and every other premise word for word e12.
   H_flag (no r2 module) -> D17b/DUA/Tr2/Sp/H_flagP at its place (   ); A_hputLA dropped (not cited).
   THE 11-15 HEADER FOLLOWS.
   r1 (      ,                 ,           ; G2 piece 3, the ASan ORIGINAL image; arm 8 [def_header], MINE). UNREAD.
   r1 = r0 700a55e8 (never built whole: red at its l.602, a block bound closed without the range's `0 <= n`) OVER
   THE CONTRACT SET r4 + A8_axA r4: the two kit calls' new bullets (ax8A_take: the out-slot form at word 592;
   ax8A_mc: `sp <= ac_sp F - 32`) and the bound's missing conjunct. No statement of r0 changed.
   Orig/DUA/Sp/A8_b2A.v: ARM 8's BODY, PART 2: THE EXTRA FIELD, from flag 3's reservoir test (target_run + 0x5298,
   A8_segA.A8_N3) to flag 4's (+ 0x5404, A8_S4):
   fe = dsl_flag ; the frame's word 240 (&h->extra_len, parked) ; fe = 0 -> on | the frame's word 496 (the op
   index, parked) ; dsl_take(V, 256, &len) with len's slot the frame's word 592 ; the inlined dsl_zalloc(len) (its
   cap in one piece with the frame's word 152: refused -> on, nothing granted) ; the grant (A8_zxA.zx8_siteA) ;
   len <> 0 -> __asan_memcpy ; h->extra, h->extra_len ; the op index back in s5.
   AT       's PHASE INVARIANT with the frame = the contract's 704 bytes; the rest of the arm is ONE CONTINUATION
   PREMISE. The patched text's a8A_exA / a8A_dupA (DUA/Sp/A8_axA.v l.2046-2442) restated over the original's code:
   the flag = A8_b1A's recipe (a8A_f3 + flag_fill_close ; a8A_t3s + flag_take_close) ; the take = the kept
   A8_axA.ax8A_take at the frame split at word 592 ; the grant = A_zinlA's entry from the invariant (ax8_zpreA),
   A8_zxA.zx8_siteA,       's A_inlzaA.za_grant_close ; the copy = the kept A8_axA.ax8A_mc ; the frame's words =
   A8_axA.ax8A_wrW with AFrameWA's lemmas ; the two header stores = ax8A_wrW + A8_lemA.cells_putsWA.
   LOCAL (code-free): zalloc_refused8A (the model's refusal, any size), ax8_zpreA (A_zinlA's entry from the phase
   invariant), trrec8_keepA (target_run's record at a later memory of the arm: my arm 3 top's lines as a lemma).
   WHAT CAME FROM "THE REFUSAL ENDED THE RUN": the shadow checks before the two header stores and of the link, the
   slow path of the inlined read (the segment lemmas walk the report branches as not taken). Nothing else.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A_copyTA A8_tailA A8_axA A_wdsiteS A_ksiteA ShadowKitA ASegKitA ArmKitM1A ArmKitM2A ArmReadA A_tr_tailA A_tr_closeA AFrameWA ASpPres ASpKitS AFpZoneA ATopKitA A38_kitA A4_ubA A4_hsetA A8_segA A8_segC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (* r2: for 11-15's D17b/DU/Sp/H_flag (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_u16 H_take H_stage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdV A_inlrdS A_inlrdA A_inlrdPA A_inlzaA A_zinlA A_copyZA A_sitesA A_take A_csiteA A8_zxA A8_b1A.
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
Local Notation takeDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKitM1A.takeDA.
Local Notation take_ptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_take.take_ptrA.
Local Notation zgrantA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.zgrantA.
Local Notation zinl_preA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_preA.
Local Notation ZINL_STACK_A := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A.
Local Notation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
Local Notation fpk_refl := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_refl.
Local Notation fpk_of_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le.

Section Arm8B2A.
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

  (** the model's dsl_zalloc when the live cap is exceeded: nothing is done, the result is (false, d) *)
  Lemma zalloc_refused8A : forall (RNG : footprint) (n : Z) (d : DS) (s : PStateA)
      (Q : bool * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    0 <= n <= 65536 -> 4194304 < d_live d + (16 + n) -> 0 <= d_live d ->
    Q (false, d) s RNG ms ->
    implMDA RNG (DslPrimD.dsl_zalloc (amallocD RESV) DslZlib.Lz (Z.to_N n) d) s Q ms.
  Proof.
    intros RNG n d s Q ms NR GT L0 HQ.
    unfold DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_getD.
    cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    - cbv beta iota.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_retD.
      apply evt_done. exact HQ.
    - exfalso. apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia. cbn in LOK. lia.
  Qed.

  (** A_zinlA's raw entry of an inlined dsl_zalloc of [n] bytes, from the phase invariant at sp = s1 *)
  Lemma ax8_zpreA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps frame K (d : DS) s m c pre errv (n : Z),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m c pre errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> 0 <= n <= 65536 ->
    zinl_preA AI (ac_L F) RNG (ac_s1 F) (V_A F) n (ac_lo F) c d s (LBa F (pre ++ LA2) LBL) m.
  Proof.
    intros until n. intros AX AOK ESP FP NR.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    pose proof AX as (MO & _).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK & _ & _ & SZS & _).
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(unfold ARM_STACK_A in *; lia)) as [STL _].
    assert (SZL : stk_shz0 psegs m (ac_s1 F) ZINL_STACK_A).
    { unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [| | | | | exact SZS]; unfold ARM_STACK_A in *; lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.zinl_pre_of_minvA;
      [ exact AOKs | exact FP | exact MO | exact STL
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zinlA.ZINL_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK, ARM_STACK_A in *; lia
      | lia | clear - A32 ESPn; Z.div_mod_to_equations; lia | exact SZL | exact NR ].
  Qed.

  (** target_run's record (the unwinder's premise of an inlined grant) at a later memory of the arm: the record's
      cells lie in the frame's last 104 bytes and above the frame; the first are the frame's cells at both
      memories, the second the client's stack, kept outside V since the base memory *)
  Lemma trrec8_keepA : forall (F : actxA) (m0 m : mem) (s0v : Z) (fsv : list cell),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> cells_size fsv = 104%nat ->
    al_top (ac_L F) <= 2 ^ 47 ->
    trrec_okA (ac_L F) m0 (ac_s1 F) s0v -> ac_sp F <= s0v ->
    rw_cells psegs m0 (ac_s1 F + 600) fsv -> rw_cells psegs m (ac_s1 F + 600) fsv ->
    presFA AI F (winVA F) m0 m -> trrec_okA (ac_L F) m (ac_s1 F) s0v.
  Proof.
    intros F m0 m s0v fsv AOK ESP FSV T47 TR S0B F0 F1 PR.
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO). unfold ARM_STACK_A in S1R.
    unfold A_TRF_SIZE in ESP.
    apply (ASpKitS.trrec_keep_mrdA (ac_L F) m0 m (ac_s1 F) s0v TR). intros a Ha.
    destruct (Z_lt_le_dec a (ac_sp F)) as [LT|GE].
    - eapply (ATopKitA.rw_cells_same_mrdA m0 m (ac_s1 F + 600) _ F0 F1). rewrite FSV. lia.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd.
      rewrite (proj1 (PR a ltac:(lia)
                        ltac:(left; split; [lia| unfold winVA, V_A, A_V_OFF, A_V_SIZE, VSIZE in *; lia]))).
      reflexivity.
  Qed.

  (** the frame's last 104 bytes, out of the frame *)
  Lemma aframe_fsv8 : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 600) fsv /\ rw_cells psegs m (ac_s1 F + 592) [C8 h2].
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells, afhi_cells in H.
    change (aflo_cells (ac_fr F) T X ++ C8 hv :: C8 sn :: C8 st :: C8 h2 :: fsv)
      with ((aflo_cells (ac_fr F) T X ++ [C8 hv; C8 sn; C8 st]) ++ [C8 h2] ++ fsv) in H.
    pose proof (proj1 (rw_app psegs m (ac_s1 F) _ _) H) as [_ H1].
    change (Z.of_nat (cells_size (aflo_cells (ac_fr F) T X ++ [C8 hv; C8 sn; C8 st]))) with 592 in H1.
    pose proof (proj1 (rw_app psegs m (ac_s1 F + 592) [C8 h2] fsv) H1) as [H2 H3].
    change (Z.of_nat (cells_size [C8 h2])) with 8 in H3.
    replace (ac_s1 F + 592 + 8) with (ac_s1 F + 600) in H3 by lia.
    split; [exact H3| exact H2].
  Qed.

  (** PART 2 (r2): from flag 3's reservoir test A8_N3 to flag 4's A8_S4. r2's registers: the node in s5, SHB in s6
      (except while the copy is in it), the op index [k5] in s4, s8 = node + 16, s2 = node + 84 at both ends. r2's
      frame: flag 3's take parks &h->extra_len at 176; the extra field parks s2 / s8 at 152 / 160 (and moves the op
      index into s8), the bytes at 144; xe restores s6, s4, s8, s2. The continuation keeps the words the later stages
      read: 168 (hcrc's shadow address, flag 2's park), 176 (= A + 48), 248 (the reset flag, the header grant's spill) *)
  Lemma ext8A : forall (F : actxA) (RNG : footprint) (m0 : mem) (d0 d2 : DS) (LA2 LBL : list ablk3) (ps : list Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (K : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (p : aptrA) (A : Z) (pre0 : list ablk3) (errv : word) (tx tm xf os hc k5 : Z)
      {B} (k : option (list Z) -> MDZ B)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 s0 x10 x13 x14 x15 x16 x17 x19 x23 x25 x27 x28 x29 x30 x31 : word),
    AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) K d s m c
      ((p, A, 96) :: pre0) errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> cells_size fsv = 104%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    0 <= K -> (4 <= length LA2)%nat -> 0 < zlength (d_prog d0) ->
    rw_cells psegs m (A + 16) (a8A_hcells tx tm xf os 0 0 0 0 hc) ->
    trrec_okA (ac_L F) m0 (ac_s1 F) (bv_unsigned s0) -> ac_sp F <= bv_unsigned s0 ->
    rw_cells psegs m0 (ac_s1 F + 600) fsv ->
    (forall (ex : option (list Z)) (d' : DS) (s' : PStateA) (RNG' : footprint) (m' : mem) (c' : vmc)
            (pre' : list ablk3) (X' : ascrA) (h2' : word)
            (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       fpk (ac_L F) RNG RNG' ->
       AX8 F RNG' m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X' hv sn st h2' fsv) K d' s' m' c' pre' errv ->
       ax_168 X' = ax_168 X -> ax_176 X' = A + 48 -> ax_248 X' = ax_248 X ->
       match ex with
       | None => pre' = (p, A, 96) :: pre0 /\ rw_cells psegs m' (A + 16) (a8A_hcells tx tm xf os 0 0 0 0 hc)
       | Some l => exists (pe : aptrA) (Ae : Z), pre' = (pe, Ae, 16 + zlength l) :: (p, A, 96) :: pre0
                   /\ rw_cells psegs m' (A + 16) (a8A_hcells tx tm xf os (Ae + 16) (zlength l) 0 0 hc)
                   /\ rw_cells psegs m' (Ae + 16) [CB (length l) (to_bytes l)]
                   /\ Forall (fun v => 0 <= v < 256) l /\ zlength l <= 256
       end ->
       implMDA RNG' (k ex d') s' Q
         (MS (mkR z1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) z5 z6 z7 s0 (wz (ac_s1 F))
                  z10 z11 z12 z13 z14 z15 z16 z17 (wz (A + 84)) x19 (wz k5) (wz A) (wz SHB) x23 (wz (A + 16)) x25
                  (wz (V_A F)) x27 z28 z29 z30 z31)
             FR (wz A8_segA.A8_S4) fc None m' (seg_rom psegs))) ->
    implMDA RNG (bindD DslPrimD.dsl_flag (fun fe =>
                   bindD (if fe then bindD (DslPrimD.dsl_take DslZlib.Lz 256)
                                           (fun lit => DslPrimD.dsl_dup (amallocD RESV) DslZlib.Lz lit 0)
                          else DslPrimD.ret None) k) d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F))
               x10 (wz (mv_frame_end c)) (wz (mv_nbits c)) x13 x14 x15 x16 x17 (wz (A + 84)) x19 (wz k5) (wz A)
               (wz SHB) x23 (wz (A + 16)) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (wz A8_segA.A8_N3) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps T X hv sn st h2 fsv K d s m c p A pre0 errv tx tm xf os hc k5 B k Q FR fc
           y1 x5 x6 x7 s0 x10 x13 x14 x15 x16 x17 x19 x23 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP FSV RSV K0 L4 NP HC TR0 S0B FSV0 KN.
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
    assert (INH : In (p, A, 96) ((p, A, 96) :: pre0)) by (left; reflexivity).
    assert (RP2 : rd_piecesA F [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)])
      by (constructor; [left; cbn [fst snd]; lia| constructor; [right; cbn [fst snd]; lia| constructor]]).
    assert (RP3 : rd_piecesA F [(V_A F + 576, V_A F + 584)])
      by (constructor; [right; cbn [fst snd]; lia| constructor]).
    destruct (A8_b1A.hdr8_factsA AI glob_shzA F RNG m0 d0 d2 LA2 LBL ps _ _ K d s m c _ errv p A AX INH AOK ESP)
      as (AMR & PS1 & VP & SHV & HR & HRS).
    (* ==== fe = dsl_flag: the refill ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    cbv beta.
    change (flagD d) with (flag_takeD (flag_refill d)).
    pose proof AX as (MOa & FRMa & _ & _ & _ & _ & _ & _ & _ & MFa & _).
    destruct (A_inlrdPA.rd_mach_ofA LIB hp AI glob_shzA F RNG d s m c _ LBL errv AOKs FP MOa
                ltac:(rewrite (mfa_prog _ _ _ MFa); exact NP))
      as (Va & PBa & MIa & PREa & PLa & SZPa & RVa & RPa & FVa & FPa & FPSa & FOKa & VIMa).
    destruct (A8_b1A.fill_bounds8 c (to_bytes (d_prog d)) FOKa) as (FBf & FNf).
    apply im_prefix.
    eapply (A8_segC.a8A_f3 FR fc (ac_s1 F) (V_A F) _ RNG m c (to_bytes (d_prog d)));
      [ exact Va | exact PBa | exact MIa | exact PREa | exact PLa | exact SZPa | exact RVa | exact RPa | exact FVa
      | exact FPa | exact FPSa
      | destruct FOKa as [_ FNa]; clear - FNa; lia | ].
    intros m1 q10 q11 q12 V1 PB1 MI1 SZP1 MU1 WM1.
    destruct (A_inlrdA.flag_fill_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0 d2
                LA2 LBL ps (ac_s1 F) _ K d s m m1 c _ errv [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)]
                (fun a H => H) AX AOKs K0 V1 MI1 MU1 WM1 RP2) as (AXf & KSf).
    set (dF := flag_refill d) in *. set (cF := fill_vmc c (to_bytes (d_prog d))) in *.
    pose proof (A8_b1A.hc_keep8 pre0 p A m m1 _ (proj1 KSf) HC eq_refl) as HC1.
    pose proof (A8_b1A.take_pre8 AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ AXf ltac:(clear - FNf; lia)) as NBDF.
    pose proof AXf as (MOf & FRMf & _).
    pose proof MOf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIf & _).
    pose proof MOf as (Vf & _).
    assert (AFf : aframeA F T X hv sn st h2 fsv m1) by exact FRMf.
    (* r2: &h->extra_len is parked at the frame's word 176 (index 22; 11-15: 240) *)
    pose proof (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m1 22%nat ltac:(lia) AFf) as C176f.
    set (X2 := AFrameWA.ascr_set176 X (A + 48)).
    set (d1 := snd (flag_takeD dF)) in *. set (c1 := ftake_vmc cF) in *.
    (* ---- the take and the frame's word 176, for both outcomes of the bit ---- *)
    assert (COM : forall (mi m2 : mem),
              VAT psegs mi (V_A F) (set_bits cF (Z.shiftr (mv_bits cF) 1) (mv_nbits cF - 1)) -> mem_inv psegs mi ->
              munch [(V_A F + 576, V_A F + 584)] m1 mi -> wmono psegs m1 mi ->
              mem_inv psegs m2 -> munch [(ac_s1 F + 176, ac_s1 F + 184)] mi m2 -> wmono psegs mi m2 ->
              rw_cells psegs m2 (ac_s1 F + 176) [C8 (wz (A + 48))] ->
              Z.b2z (fst (flag_takeD dF)) = Z.land (mv_bits cF) 1
              /\ AX8 F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X2 hv sn st h2 fsv) K d1 s m2 c1
                   ((p, A, 96) :: pre0) errv
              /\ rw_cells psegs m2 (A + 16) (a8A_hcells tx tm xf os 0 0 0 0 hc)).
    { intros mi m2 Vi MIi MUi WMi MI2 MU2 WM2 C176'.
      destruct (A_inlrdA.flag_take_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winVA F) F RNG m0 d0
                  d2 LA2 LBL ps (ac_s1 F) _ K dF s m1 mi cF _ errv [(V_A F + 576, V_A F + 584)] (fun a H => H) AXf AOKs K0
                  NBDF Vi MIi MUi WMi RP3) as (FV3 & AXt & KSt).
      pose proof (A8_b1A.hc_keep8 pre0 p A m1 mi _ (proj1 KSt) HC1 eq_refl) as HCi.
      pose proof AXt as (_ & FRMt & _).
      assert (AFt : aframeA F T X hv sn st h2 fsv mi) by exact FRMt.
      assert (AF2 : aframeA F T X2 hv sn st h2 fsv m2)
        by exact (AFrameWA.aframe_set176A F T X hv sn st h2 fsv mi m2 (A + 48) AFt MU2 WM2 C176').
      pose proof (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                    F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ (aframe_cells (ac_fr F) T X2 hv sn st h2 fsv)
                    K _ s mi m2 _ _ errv [(ac_s1 F + 176, ac_s1 F + 184)] [] AXt AOKs L4 MU2 WM2 MI2
                    ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor])
                    ltac:(intros iv [])
                    AF2 eq_refl) as AX2.
      split; [exact FV3|]. split; [exact AX2|].
      apply (A8_b1A.hc_munch8 [(ac_s1 F + 176, ac_s1 F + 184)] A mi m2 _ HCi eq_refl MU2 WM2).
      cbn [disjoint_from]. split; [left; clear - PS1; lia| exact I]. }
    eapply (A8_segC.a8A_t3s FR fc (ac_s1 F) (V_A F) _ RNG m1 A cF (wz (ax_176 X)));
      [ exact Vf | exact MIf | exact RVa | exact FVa | exact FBf | exact FNf | exact S32 | exact S47 | exact VFR
      | exact C176f | apply RSo; lia | | ].
    - (* ======== the bit is clear: no extra field ======== *)
      intros FL mi m2 r11 Vi MIi MUi WMi MI2 MU2 WM2 C176'.
      destruct (COM mi m2 Vi MIi MUi WMi MI2 MU2 WM2 C176') as (FV3 & AX2 & HC2).
      assert (EF : fst (flag_takeD dF) = false)
        by (destruct (fst (flag_takeD dF)); [exfalso; cbn in FV3; clear - FV3 FL; lia| reflexivity]).
      apply evt_done. cbv beta.
      rewrite EF.
      apply (A_hsiteA.implMDA_run_bind RNG (DslPrimD.ret None) (fun d' => (None, d'))); [intros st0; reflexivity|].
      cbn [fst snd].
      eapply (KN None d1 s RNG m2 c1 _ X2 h2);
        [ apply fpk_refl | exact AX2 | reflexivity | reflexivity | reflexivity | split; [reflexivity| exact HC2] ].
    - (* ======== the bit is set: the frame's words 152 / 160, dsl_take, the grant, the copy, the stores ======== *)
      intros FL mi m2 r11 Vi MIi MUi WMi MI2 MU2 WM2 C176'.
      destruct (COM mi m2 Vi MIi MUi WMi MI2 MU2 WM2 C176') as (FV3 & AX2 & HC2).
      assert (EF : fst (flag_takeD dF) = true)
        by (destruct (fst (flag_takeD dF)); [reflexivity| exfalso; cbn in FV3; clear - FV3 FL; lia]).
      (* ---- a8A_ex1: [S1 + 152] := s2 (A + 84), [S1 + 160] := s8 (A + 16), s8 := the op index ---- *)
      pose proof AX2 as (_ & FRM2 & _).
      assert (AF2 : aframeA F T X2 hv sn st h2 fsv m2) by exact FRM2.
      pose proof (AFrameWA.aframe_wordA F T X2 hv sn st h2 fsv m2 19%nat ltac:(lia) AF2) as C152a.
      pose proof (AFrameWA.aframe_wordA F T X2 hv sn st h2 fsv m2 20%nat ltac:(lia) AF2) as C160a.
      eapply (A8_segC.a8A_ex1 FR fc (ac_s1 F) (V_A F) _ RNG m2 (wz (ax_152 X2)) (wz (ax_160 X2)));
        [ exact S0' | exact S47 | exact MI2 | exact C152a | exact C160a | apply RSo; lia | apply RSo; lia | ].
      intros m3 MU3 WM3 MI3 C152' C160'.
      set (X3 := AFrameWA.ascr_set160 (AFrameWA.ascr_set152 X2 (A + 84)) (A + 16)).
      assert (AF3 : aframeA F T X3 hv sn st h2 fsv m3).
      { apply (AFrameWA.aframe_setsA F T X2 X3 hv sn st h2 fsv
                 [(ac_s1 F + 152, ac_s1 F + 160); (ac_s1 F + 160, ac_s1 F + 168)] m2 m3
                 [(19%nat, A + 84); (20%nat, A + 16)] FSV AF2 MU3 WM3).
        - cbn [map fst]. repeat (apply List.NoDup_cons; [cbn [In]; lia|]). apply List.NoDup_nil.
        - apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C152']|].
          apply List.Forall_cons; [cbv beta; split; [cbn [fst]; lia| exact C160']| apply List.Forall_nil].
        - intros i Hi NI. cbn [map fst In] in NI. cbn [disjoint_from]. clear - Hi NI. repeat split; try exact I; lia.
        - cbn [disjoint_from]. repeat split; try exact I; lia.
        - reflexivity. }
      pose proof (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                    F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ (aframe_cells (ac_fr F) T X3 hv sn st h2 fsv)
                    K _ s m2 m3 _ _ errv [(ac_s1 F + 152, ac_s1 F + 160); (ac_s1 F + 160, ac_s1 F + 168)] [] AX2 AOKs L4
                    MU3 WM3 MI3
                    ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia|
                                        constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor]])
                    ltac:(intros iv [])
                    AF3 eq_refl) as AX3.
      assert (HC3 : rw_cells psegs m3 (A + 16) (a8A_hcells tx tm xf os 0 0 0 0 hc)).
      { apply (A8_b1A.hc_munch8 [(ac_s1 F + 152, ac_s1 F + 160); (ac_s1 F + 160, ac_s1 F + 168)] A m2 m3 _ HC2 eq_refl
                 MU3 WM3).
        cbn [disjoint_from]. clear - PS1. repeat split; try exact I; lia. }
      (* ---- dsl_take(V, 256, &len): len's slot is the frame's word 592 ---- *)
      apply evt_done. cbv beta.
      rewrite EF.
      apply A_hsiteA.implMDA_bindD_cps.
      change (aframe_cells (ac_fr F) T X3 hv sn st h2 fsv)
        with ((aflo_cells (ac_fr F) T X3 ++ [C8 hv; C8 sn; C8 st]) ++ C8 h2 :: fsv) in AX3.
      pose proof AX3 as (MO3 & _ & _ & _ & _ & _ & _ & _ & _ & MF3 & _).
      eapply (A8_axA.ax8A_take LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ h2 _ 592 K d1 s m3 c1 _ errv _ _ FR fc (wz A8_segA.A8_RET_TAKE));
        [ exact AX3
        | change (Z.of_nat (cells_size (aflo_cells (ac_fr F) T X3 ++ [C8 hv; C8 sn; C8 st]))) with 592;
          clear - ESPn; lia
        | reflexivity | clear - A32 ESPn; Z.div_mod_to_equations; lia | exact AOKs | exact FP
        | rewrite (mfa_prog _ _ _ MF3); exact NP | exact K0 | clear - S1R; lia
        | unfold ARM_STACK_A; clear - ESPn; lia | ].
      intros m4 w1 w11 w12 w13 w14 w15 w16 w17 AX4 KS4 TB.
      cbv beta.
      destruct (A8_axA.take_factsA LIB hp AI glob_shzA F RNG d1 s m3 c1 _ LBL errv MO3 TB) as (LR & LL & LPOS).
      cbv zeta in LR, LL, LPOS.
      set (P1 := to_bytes (d_prog d1)) in *.
      set (lit := fst (takeDA 256 d1)) in *.
      set (dT := snd (takeDA 256 d1)) in *.
      set (cT := take_vmc c1 P1 256) in *.
      set (len := take_w c1 P1 256) in *.
      change ((aflo_cells (ac_fr F) T X3 ++ [C8 hv; C8 sn; C8 st]) ++ C8 (wz len) :: fsv)
        with (aframe_cells (ac_fr F) T X3 hv sn st (wz len) fsv) in AX4.
      pose proof (A8_b1A.hc_keep8 pre0 p A m3 m4 _ (proj1 KS4) HC3 eq_refl) as HC4.
      pose proof AX4 as (MO4 & FRM4 & _ & _ & PR04 & _ & _ & _ & _ & MF4 & _).
      pose proof MO4 as (V4 & _ & _ & _ & _ & HP4 & _).
      pose proof MO4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI4 & _).
      assert (AF4 : aframeA F T X3 hv sn st (wz len) fsv m4) by exact FRM4.
      destruct (aframe_fsv8 F T X3 hv sn st (wz len) fsv m4 AF4) as (FSV4 & C592).
      (* r2: the bytes are parked at 144 (index 18; 11-15: 152) *)
      pose proof (AFrameWA.aframe_wordA F T X3 hv sn st (wz len) fsv m4 18%nat ltac:(lia) AF4) as C144a.
      assert (C456b : rw_cells psegs m4 (ac_s1 F + 456) [C8 (wz SHB)])
        by exact (AFrameWA.aframe_wordA F T X3 hv sn st (wz len) fsv m4 57%nat ltac:(lia) AF4).
      assert (C160b : rw_cells psegs m4 (ac_s1 F + 160) [C8 (wz (A + 16))])
        by exact (AFrameWA.aframe_wordA F T X3 hv sn st (wz len) fsv m4 20%nat ltac:(lia) AF4).
      assert (C152b : rw_cells psegs m4 (ac_s1 F + 152) [C8 (wz (A + 84))])
        by exact (AFrameWA.aframe_wordA F T X3 hv sn st (wz len) fsv m4 19%nat ltac:(lia) AF4).
      pose proof (A_copyZA.vat_arena_liveA m4 (V_A F) cT V4) as (_ & CVL4).
      pose proof (ax8_zpreA F RNG m0 d0 d2 LA2 LBL ps _ K dT s m4 cT _ errv len AX4 AOK ESP FP ltac:(clear - LR; lia))
        as PRE4.
      pose proof PRE4 as (_ & _ & _ & LIVE4 & LV4 & _).
      pose proof (bv_unsigned_in_range 64 (wz (take_ptrA c1 P1))) as SRR. unfold bv_modulus in SRR.
      change (2 ^ Z.of_N 64) with (2^64) in SRR.
      set (srcp := bv_unsigned (wz (take_ptrA c1 P1))) in *.
      replace (wz (take_ptrA c1 P1)) with (wz srcp) by (apply Z_to_bv_bv_unsigned).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP4)
        as (_ & _ & TOP47 & _ & _ & _ & _ & _).
      (* the model: dsl_dup's two tests are false (len <= 256) *)
      unfold DslPrimD.dsl_dup. change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. cbv zeta.
      assert (LENF : lengthN lit = Z.to_N len) by (rewrite lengthN_length, LL; lia).
      rewrite LENF.
      replace (65536 <? Z.to_N len)%N with false by (symmetry; apply N.ltb_ge; lia).
      replace (65536 <? Z.to_N len + 0)%N with false by (symmetry; apply N.ltb_ge; lia).
      change (65536 <? 0)%N with false. cbn [orb].
      replace (Z.to_N len + 0)%N with (Z.to_N len) by lia.
      set (l := map byte_of lit ++ repeatN 0 0).
      (* ---- a8A_ex2: the length, the cap, the frame's word 144 ---- *)
      apply im_prefix.
      eapply (A8_segC.a8A_ex2 FR fc (ac_s1 F) (V_A F) _ RNG m4 srcp len (mv_live cT) (wz (ax_144 X3)));
        [ exact SRR | clear - LR; lia | clear - LV4; lia | exact S0' | exact S47
        | unfold V_A, A_V_OFF; clear - FBL; lia | unfold VSIZE in VLO; clear - VLO S1R; lia
        | left; unfold VSIZE in VLO; clear - VLO S1R; lia | exact MI4 | exact C592 | exact C144a | exact CVL4
        | apply RSo; lia | apply RSo; lia
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FVa| unfold VSIZE; lia| unfold VSIZE; lia]
        | | ].
      + (* ---- the cap refuses: nothing granted ; xe restores s6, s4, s8, s2 ---- *)
        intros [BIG|CAPX] q10' q11' q12' q18'; [exfalso; clear - BIG LR; lia|].
        apply evt_done.
        apply A_hsiteA.implMDA_bindD_cps.
        apply zalloc_refused8A; [clear - LR; lia| rewrite <- LIVE4; clear - CAPX; lia| rewrite <- LIVE4; clear - LV4; lia|].
        cbn [fst snd]. cbv beta iota.
        apply A_hsiteA.implMDA_retD'.
        eapply (A8_segC.a8A_xe FR fc (ac_s1 F) (V_A F) _ RNG m4 (wz (A + 16)) (wz (A + 84)));
          [ exact S0' | exact S47 | exact C456b | exact C160b | exact C152b
          | apply RSo; lia | apply RSo; lia | apply RSo; lia | ].
        apply evt_done. cbn [fst snd].
        eapply (KN None dT s RNG m4 cT _ X3 (wz len));
          [ apply fpk_refl | exact AX4 | reflexivity | reflexivity | reflexivity | split; [reflexivity| exact HC4] ].
      + (* ---- granted: the frame's word 144, the grant ---- *)
        intros LE1 LE2 m5 MU5 WM5 MI5 C144' q11'.
        set (X5 := AFrameWA.ascr_set144 X3 srcp).
        assert (AF5 : aframeA F T X5 hv sn st (wz len) fsv m5)
          by exact (AFrameWA.aframe_set144A F T X3 hv sn st (wz len) fsv m4 m5 srcp AF4 MU5 WM5 C144').
        pose proof (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF
                      F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) _ (aframe_cells (ac_fr F) T X5 hv sn st (wz len) fsv)
                      K _ s m4 m5 _ _ errv [(ac_s1 F + 144, ac_s1 F + 152)] [] AX4 AOKs L4 MU5 WM5 MI5
                      ltac:(constructor; [left; cbn [fst snd]; clear - ESPn; lia| constructor])
                      ltac:(intros iv [])
                      AF5 eq_refl) as AX5.
        assert (HC5 : rw_cells psegs m5 (A + 16) (a8A_hcells tx tm xf os 0 0 0 0 hc)).
        { apply (A8_b1A.hc_munch8 [(ac_s1 F + 144, ac_s1 F + 152)] A m4 m5 _ HC4 eq_refl MU5 WM5).
          cbn [disjoint_from]. split; [left; clear - PS1; lia| exact I]. }
        pose proof (ax8_zpreA F RNG m0 d0 d2 LA2 LBL ps _ K dT s m5 cT _ errv len AX5 AOK ESP FP ltac:(clear - LR; lia))
          as PRE5.
        pose proof AX5 as (MO5 & _ & _ & _ & PR05 & _).
        pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _).
        destruct (aframe_fsv8 F T X5 hv sn st (wz len) fsv m5 AF5) as (FSV5 & _).
        (* r2: the link loads &V.arena from 496 (index 62) and the shadow base from 456 (index 57) *)
        assert (C496e : rw_cells psegs m5 (ac_s1 F + 496) [C8 (wz (V_A F + 176))])
          by exact (AFrameWA.aframe_wordA F T X5 hv sn st (wz len) fsv m5 62%nat ltac:(lia) AF5).
        assert (C456e : rw_cells psegs m5 (ac_s1 F + 456) [C8 (wz SHB)])
          by exact (AFrameWA.aframe_wordA F T X5 hv sn st (wz len) fsv m5 57%nat ltac:(lia) AF5).
        pose proof (trrec8_keepA F m0 m5 (bv_unsigned s0) fsv AOK ESP FSV ltac:(clear - TOP47; lia) TR0 S0B FSV0 FSV5 PR05)
          as TR5.
        apply evt_done.
        apply A_hsiteA.implMDA_bindD_cps.
        replace (len + 16) with (16 + len) by lia.
        eapply im_mono.
        { eapply (A8_zxA.zx8_siteA AI MSETF RESV (ac_L F) RNG (ac_s1 F) (V_A F) (ac_lo F) len srcp cT dT s
                    (LBa F (((p, A, 96) :: pre0) ++ LA2) LBL) m5 FR fc);
            [ exact PRE5 | exact S0' | exact S47 | clear - TOP ESPn; lia
            | left; unfold VSIZE in VLO; clear - VLO S1R; lia | exact SRR | clear - LE2; lia
            | exact C496e | exact C456e | exact C144' | exact TR5
            | destruct (bv_unsigned s0 + 16 <? al_top (ac_L F));
              (apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]])
            | exact RSV ]. }
        cbv beta. intros [ok dz] sz RNGz msz PO.
        unfold A8_zxA.zx8_postA in PO.
        destruct PO as (FPLEz & pe & Ae & m6 & pcz & raz & t0z & t1z & t2z & a0z & a2z & a3z & a4z & a5z & a6z & a7z & t3z
                        & t4z & t5z & t6z & EQ & RAW & -> & PCD).
        injection EQ as -> ->.
        cbn [fst snd]. cbv beta iota.
        apply A_hsiteA.implMDA_retD'.
        cbn [fst snd].
        assert (FPKz : fpk (ac_L F) RNG RNGz) by (apply fpk_of_le; exact FPLEz).
        assert (FPz : fpA F RNGz)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNGz RNG _ _ m5 AOKs HP5 FPKz FP).
        destruct (A38_kitA.frame_rngs38A F RNGz AOK ESP FPz) as (RSz & _).
        destruct (A_inlzaA.za_grant_close LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF ACI_DSLC
                    ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_SSP ACI_BUFH ACI_RSEG
                    (winVA F) F RNG RNGz m0 d0 d2 LA2 LBL ps (ac_s1 F) (ac_s1 F) _ K dT s sz m5 m6 cT _ errv len pe Ae
                    (fun a H => H) AX5 AOKs K0 ltac:(clear - LR; lia) ltac:(clear - S1R; lia) ltac:(lia) FPLEz RAW)
          as (AX6 & KS6 & ZB6 & BR6).
        set (dz := zgrantA dT pe (16 + len)) in *.
        set (cz := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrowA_c cT Ae (16 + len)) in *.
        pose proof (A8_b1A.hc_keep8 pre0 p A m5 m6 _ (proj1 KS6) HC5 eq_refl) as HC6.
        (* the list the model returns, and its bytes *)
        assert (EL : length l = Z.to_nat len)
          by (subst l; rewrite length_app, length_map, repeatN_repeat, repeat_length; cbn [N.to_nat]; lia).
        assert (ZL : zlength l = len) by (unfold zlength; rewrite EL; lia).
        assert (TBl : to_bytes l = to_bytes lit).
        { subst l. unfold to_bytes at 1. rewrite map_app. fold (to_bytes (map byte_of lit)).
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_csiteA.to_bytes_byte_ofC. rewrite repeatN_repeat. cbn.
          rewrite app_nil_r. reflexivity. }
        assert (INH6 : In (p, A, 96) ((pe, Ae, 16 + len) :: (p, A, 96) :: pre0)) by (right; left; reflexivity).
        destruct (A8_b1A.hdr8_factsA AI glob_shzA F RNGz m0 d0 d2 LA2 LBL ps _ _ K dz sz m6 cz _ errv p A AX6 INH6 AOK ESP)
          as (_ & _ & _ & _ & HRz & HRSz).
        pose proof BR6 as (BK6 & BN6 & BT6 & B166).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK6.
        (* ---- from h->extra's store on, for both paths into it (the stores, xe, the continuation) ---- *)
        assert (KST : forall (mx m7 : mem) (cx : vmc) (u1 u5 u6 u7 u11 u12 u13 u14 u15 u16 u17 u18 u28 u29 u30 u31 : word),
                  AX8 F RNGz m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X5 hv sn st (wz len) fsv) K dz sz mx
                    cx ((pe, Ae, 16 + len) :: (p, A, 96) :: pre0) errv ->
                  rw_cells psegs mx (A + 16) (a8A_hcells tx tm xf os 0 0 0 0 hc) ->
                  rw_cells psegs mx (Ae + 16) [CB (length l) (to_bytes l)] ->
                  munch [(A + 40, A + 48); (A + 48, A + 52)] mx m7 -> wmono psegs mx m7 -> mem_inv psegs m7 ->
                  rw_cells psegs m7 (A + 40) [C8 (wz (Ae + 16))] -> rw_cells psegs m7 (A + 48) [C4 (wz len)] ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNGz
                    (fun ms' => implMDA RNGz (k (Some l) dz) sz Q ms')
                    (MS (mkR u1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) u5 u6 u7 s0 (wz (ac_s1 F))
                             (wz (A + 48)) u11 u12 u13 u14 u15 u16 u17 u18 x19 (wz len) (wz A) (wz (Ae + 16))
                             x23 (wz k5) x25 (wz (V_A F)) x27 u28 u29 u30 u31)
                        FR (wz A8_segA.A8_XE) fc None m7 (seg_rom psegs))).
        { intros mx m7 cx u1 u5 u6 u7 u11 u12 u13 u14 u15 u16 u17 u18 u28 u29 u30 u31 AXx HCx BFx MU7 WM7 MI7 CE CL.
          set (W7 := [(A + 40, A + 48); (A + 48, A + 52)]) in MU7.
          pose proof AXx as (MOx & FRMx & _).
          pose proof MOx as (_ & _ & _ & _ & _ & HPx & _).
          pose proof (A8_axA.pre_apartA AI F RNGz sz (pe, Ae, 16 + len) ((p, A, 96) :: pre0) LA2 LBL mx (p, A, 96) HPx
                        (or_introl eq_refl)) as APT.
          unfold ab3_addr, ab3_size in APT. cbn [fst snd] in APT.
          assert (AFx : aframeA F T X5 hv sn st (wz len) fsv mx) by exact FRMx.
          assert (AF7 : aframeA F T X5 hv sn st (wz len) fsv m7).
          { apply (AFrameWA.aframe_keepA F T X5 hv sn st (wz len) fsv W7 mx m7 FSV AFx MU7 WM7).
            subst W7. cbn [disjoint_from]. clear - PS1. repeat split; try exact I; lia. }
          assert (AX7 : AX8 F RNGz m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X5 hv sn st (wz len) fsv) K dz
                          sz m7 cx ((pe, Ae, 16 + len) :: (p, A, 96) :: pre0) errv).
          { eapply (A8_axA.ax8A_wrW LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF) with (S := W7);
              [exact AXx| exact AOKs| exact L4| exact MU7| exact WM7| exact MI7| | | exact AF7| reflexivity].
            - (* r2 speed: by position (e12's `repeat ..; right; cbn; tauto` took 31.6 s u here) *)
              subst W7. constructor; [right; left; reflexivity| constructor; [right; right; left; reflexivity| constructor]].
            - intros iv Hiv. exists (p, A, 96). split; [right; left; reflexivity|]. subst W7.
              destruct Hiv as [<-|[<-|[]]]; unfold ab3_addr, ab3_size; cbn; lia. }
          assert (HC7 : rw_cells psegs m7 (A + 16) (a8A_hcells tx tm xf os (Ae + 16) len 0 0 hc)).
          { change (a8A_hcells tx tm xf os (Ae + 16) len 0 0 hc)
              with (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc) ++ [C8 (wz (Ae + 16)); C4 (wz len)]
                    ++ skipn 7 (a8A_hcells tx tm xf os 0 0 0 0 hc)).
            change (a8A_hcells tx tm xf os 0 0 0 0 hc)
              with (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc) ++ [C8 (wz 0); C4 (wz 0)]
                    ++ skipn 7 (a8A_hcells tx tm xf os 0 0 0 0 hc)) in HCx.
            eapply cells_putsWA; [exact HCx| exact MU7| exact WM7| | | | reflexivity].
            - change (Z.of_nat (cells_size (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 24.
              subst W7. cbn [disjoint_from]. repeat split; try exact I; lia.
            - change (Z.of_nat (cells_size (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 24.
              change (Z.of_nat (cells_size [C8 (wz 0); C4 (wz 0)])) with 12.
              change (Z.of_nat (cells_size (skipn 7 (a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 44.
              subst W7. cbn [disjoint_from]. repeat split; try exact I; lia.
            - change (Z.of_nat (cells_size (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 24.
              apply (proj2 (rw_app psegs m7 (A + 16 + 24) [C8 (wz (Ae + 16))] [C4 (wz len)])).
              split; [replace (A + 16 + 24) with (A + 40) by lia; exact CE|].
              change (Z.of_nat (cells_size [C8 (wz (Ae + 16))])) with 8.
              replace (A + 16 + 24 + 8) with (A + 48) by lia. exact CL. }
          assert (BF7 : rw_cells psegs m7 (Ae + 16) [CB (length l) (to_bytes l)]).
          { eapply rw_cells_transport; [exact BFx| exact MU7| exact WM7|]. subst W7. cbn [disjoint_from cells_size csize].
            rewrite EL. clear - APT LR. repeat split; try exact I; lia. }
          assert (C456c : rw_cells psegs m7 (ac_s1 F + 456) [C8 (wz SHB)])
            by exact (AFrameWA.aframe_wordA F T X5 hv sn st (wz len) fsv m7 57%nat ltac:(lia) AF7).
          assert (C160c : rw_cells psegs m7 (ac_s1 F + 160) [C8 (wz (A + 16))])
            by exact (AFrameWA.aframe_wordA F T X5 hv sn st (wz len) fsv m7 20%nat ltac:(lia) AF7).
          assert (C152c : rw_cells psegs m7 (ac_s1 F + 152) [C8 (wz (A + 84))])
            by exact (AFrameWA.aframe_wordA F T X5 hv sn st (wz len) fsv m7 19%nat ltac:(lia) AF7).
          eapply (A8_segC.a8A_xe FR fc (ac_s1 F) (V_A F) _ RNGz m7 (wz (A + 16)) (wz (A + 84)));
            [ exact S0' | exact S47 | exact C456c | exact C160c | exact C152c
            | apply RSz; lia | apply RSz; lia | apply RSz; lia | ].
          apply evt_done.
          eapply (KN (Some l) dz sz RNGz m7 cx _ X5 (wz len));
            [ exact FPKz | exact AX7 | reflexivity | reflexivity | reflexivity | ].
          exists pe, Ae. rewrite ZL. split; [reflexivity|]. split; [exact HC7|]. split; [exact BF7|].
          split; [| clear - LR; lia]. unfold l. apply Forall_app. split; [apply map_byte_of_bytes|].
          rewrite repeatN_repeat. apply Forall_forall. intros v Hv. apply repeat_spec in Hv. lia. }
        (* ---- the facts h->extra's two stores read, at an invariant memory ---- *)
        assert (XSP : forall (mx : mem) (cx : vmc),
                  AX8 F RNGz m0 d0 d2 LA2 LBL ps (ac_s1 F) (aframe_cells (ac_fr F) T X5 hv sn st (wz len) fsv) K dz sz mx
                    cx ((pe, Ae, 16 + len) :: (p, A, 96) :: pre0) errv ->
                  rw_cells psegs mx (A + 16) (a8A_hcells tx tm xf os 0 0 0 0 hc) ->
                  mem_inv psegs mx
                  /\ u8ro psegs mx (Z.shiftr (A + 40) 3 + SHB) [Z_to_bv 8 0]
                  /\ u8ro psegs mx (Z.shiftr (A + 48) 3 + SHB) [Z_to_bv 8 0]
                  /\ rw_cells psegs mx (A + 40) [C8 (wz 0)] /\ rw_cells psegs mx (A + 48) [C4 (wz 0)]
                  /\ rw_cells psegs mx (ac_s1 F + 456) [C8 (wz SHB)]
                  /\ rw_cells psegs mx (ac_s1 F + 176) [C8 (wz (A + 48))]).
        { intros mx cx AXx HCx.
          pose proof AXx as (MOx & FRMx & _).
          pose proof MOx as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIx & _).
          assert (AFx : aframeA F T X5 hv sn st (wz len) fsv mx) by exact FRMx.
          assert (C456x : rw_cells psegs mx (ac_s1 F + 456) [C8 (wz SHB)])
            by exact (AFrameWA.aframe_wordA F T X5 hv sn st (wz len) fsv mx 57%nat ltac:(lia) AFx).
          assert (C176x : rw_cells psegs mx (ac_s1 F + 176) [C8 (wz (A + 48))])
            by exact (AFrameWA.aframe_wordA F T X5 hv sn st (wz len) fsv mx 22%nat ltac:(lia) AFx).
          change (a8A_hcells tx tm xf os 0 0 0 0 hc)
            with (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc) ++ [C8 (wz 0); C4 (wz 0)]
                  ++ skipn 7 (a8A_hcells tx tm xf os 0 0 0 0 hc)) in HCx.
          pose proof (cells_getA mx (A + 16) (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc)) (C8 (wz 0))
                        ([C4 (wz 0)] ++ skipn 7 (a8A_hcells tx tm xf os 0 0 0 0 hc)) HCx) as C40x.
          change (Z.of_nat (cells_size (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc)))) with 24 in C40x.
          replace (A + 16 + 24) with (A + 40) in C40x by lia.
          pose proof (cells_getA mx (A + 16) (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc) ++ [C8 (wz 0)]) (C4 (wz 0))
                        (skipn 7 (a8A_hcells tx tm xf os 0 0 0 0 hc)) ltac:(rewrite <- app_assoc; exact HCx)) as C48x.
          change (Z.of_nat (cells_size (firstn 5 (a8A_hcells tx tm xf os 0 0 0 0 hc) ++ [C8 (wz 0)]))) with 32 in C48x.
          replace (A + 16 + 32) with (A + 48) in C48x by lia.
          split; [exact MIx|].
          split; [exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AXx INH6 40 ltac:(lia))|].
          split; [exact (A8_b1A.ax8_hsz AI glob_shzA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p A AXx INH6 48 ltac:(lia))|].
          split; [exact C40x|]. split; [exact C48x|]. split; [exact C456x| exact C176x]. }
        assert (QR : 0 <= Ae + 16 < 2 ^ 64) by (clear - BK6 BN6 BT6 AH; lia).
        assert (BF6 : rw_cells psegs m6 (Ae + 16) [CB (Z.to_nat len) (repeat (Z_to_bv 8 0) (Z.to_nat len))]) by exact ZB6.
        destruct PCD as [(L0 & ->)|(L1 & -> & -> & -> & ->)].
        * (* ---- len = 0: no copy ---- *)
          destruct (XSP m6 cz AX6 HC6) as (MIx & SH40 & SH48 & C40x & C48x & C456x & C176x).
          eapply (A8_segC.a8A_xs FR fc (ac_s1 F) (V_A F) _ RNGz m6 A (Ae + 16) len (wz 0) (wz 0));
            [ exact AMR | exact QR | clear - LR; lia | exact S0' | exact S47 | exact PS1 | exact MIx | exact SH40
            | exact SH48 | exact C40x | exact C48x | exact C456x | exact C176x
            | exact (HRSz 40 ltac:(lia)) | exact (HRSz 48 ltac:(lia)) | exact (HRz 40 12 ltac:(lia) ltac:(lia) ltac:(lia))
            | apply RSz; lia | apply RSz; lia | ].
          intros m7 MU7 WM7 MI7 CE CL v11 v12.
          eapply (KST m6 m7 cz); [exact AX6| exact HC6| | exact MU7| exact WM7| exact MI7| exact CE| exact CL].
          assert (Elit : length lit = 0%nat) by (rewrite LL, L0; reflexivity).
          rewrite EL, TBl. rewrite L0 in BF6. cbn in BF6.
          destruct lit as [|bb lit']; [rewrite L0; exact BF6| cbn in Elit; lia].
        * (* ---- len <> 0: __asan_memcpy(the copy, the bytes, len) ---- *)
          destruct (LPOS ltac:(clear - L1 LR; lia)) as (TP & UP0 & UP1 & RD).
          apply evt_done. cbv beta.
          pose proof AX6 as (MO6 & _).
          pose proof MO6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & PAY6 & _).
          pose proof MO3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IB1 & IB2 & IB3 & _).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_sitesA.zgrantA_fields dT pe (16 + len))
            as (_ & _ & _ & _ & EP' & _).
          assert (EP6 : d_prog dz = d_prog d1)
            by (subst dz; rewrite EP', (mfa_prog _ _ _ MF4), (mfa_prog _ _ _ MF3); reflexivity).
          rewrite EP6 in PAY6. change (to_bytes (d_prog d1)) with P1 in PAY6.
          assert (LP : length P1 = length (d_prog d1)) by (subst P1; unfold to_bytes; apply length_map).
          assert (ESRC : wz srcp = wz (ac_pay F + u16_pc c1 P1))
            by (subst srcp; rewrite Z_to_bv_bv_unsigned, TP; reflexivity).
          rewrite ESRC.
          eapply (A8_axA.ax8A_mc LIB hp AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF AMC
                    F RNGz m0 d0 d2 LA2 LBL ps (ac_s1 F) _ K _ sz m6 cz pe Ae (16 + len) ((p, A, 96) :: pre0) errv
                    _ _ FR fc (ac_pay F + u16_pc c1 P1) len (repeat (Z_to_bv 8 0) (Z.to_nat len)) (to_bytes lit));
            [ exact AX6 | clear - ESPn; lia | exact AOKs | exact FPz | exact L4 | clear - L1 LR; lia | lia
            | unfold to_bytes; rewrite length_map; exact LL
            | cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia
            | cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia
            | | exact BF6 | clear - S1R; lia | unfold ARM_STACK_A; clear - ESPn; lia
            | clear - A32 ESPn; Z.div_mod_to_equations; lia | ].
          -- pose proof (Mem.bytes_at_rdn psegs m6 (ac_pay F) P1 (Z.to_nat (u16_pc c1 P1)) (Z.to_nat len) PAY6
                           ltac:(rewrite LP; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)) as RD6.
             rewrite Z2Nat.id in RD6 by lia. rewrite TB. unfold take_src. cbn [fst]. exact RD6.
          -- intros m7 e0 e1 e2 b1 b2 b3 b4 b5 b6 b7 e3 e4 e5 e6 AX7 NK7 PR7 BQ7.
             assert (HC7 : rw_cells psegs m7 (A + 16) (a8A_hcells tx tm xf os 0 0 0 0 hc)).
             { eapply nkeep_rw_cellsA; [exact NK7| left; reflexivity| unfold ab3_addr; cbn; lia| | exact HC6].
               rewrite a8A_hcells_size. unfold ab3_addr, ab3_size. cbn. lia. }
             destruct (XSP m7 cz AX7 HC7) as (MIx & SH40 & SH48 & C40x & C48x & C456x & C176x).
             apply im_prefix.
             eapply (A8_segC.a8A_xsr FR fc (ac_s1 F) (V_A F) _ RNGz m7 A (Ae + 16) len (wz 0) (wz 0));
               [ exact AMR | exact QR | clear - LR; lia | exact S0' | exact S47 | exact PS1 | exact MIx | exact SH40
               | exact SH48 | exact C40x | exact C48x | exact C456x | exact C176x
               | exact (HRSz 40 ltac:(lia)) | exact (HRSz 48 ltac:(lia))
               | exact (HRz 40 12 ltac:(lia) ltac:(lia) ltac:(lia)) | apply RSz; lia | apply RSz; lia | ].
             intros m8 MU8 WM8 MI8 CE CL v11 v12.
             eapply (KST m7 m8 cz); [exact AX7| exact HC7| | exact MU8| exact WM8| exact MI8| exact CE| exact CL].
             rewrite EL, TBl. exact BQ7.
  Qed.
End Arm8B2A.
