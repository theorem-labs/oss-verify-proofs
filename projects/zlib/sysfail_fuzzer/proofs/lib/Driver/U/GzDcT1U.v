(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap GzReadM GzReadRun StrError
  GzErrorS GzInflRcSet.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzReadP GzReadPW2 GzBmapLawsInstP GzDcL0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU AddrUS RMalloc_iface GzRepsC GzOpenSU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcLU GzDcL3U GzDcVU GzDcVIU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DU ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtZcEQU ZiStmtZcEQWU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcRGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDecompWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation DEFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation INFC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation RHEAPP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section DcTop1U.
  Context {rc : runConstT}.
  #[local] Abbreviation ZCPREU := (@GzCallP.gz_call_pre rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU
                                     GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
                                     GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U).
  Variables (Dz Tz : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
            (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : word) (j : list byte) (m1 : mem) (b0 : Z)
            (W : Z -> Prop).
  Hypothesis PRE0 : ZCPREU Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 96 <= Dz.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -96)).
  Variable ra1 : word.
  Hypothesis PRE1 : ZCPREU (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.
   
  Variable POUT : Z -> Z -> Prop.
  Hypothesis HG0 : forall b, In b (gz_blks g0) -> Z.of_N b < DState.d_alloc_n d0.
  Variables (s10 s11 : word).
   
  Variable GZERROR_STACK_S : Z.
  Hypothesis HDE : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= Dz.
  Hypothesis GZERR :
    @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (fun _ _ => True) GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU AddrUS.f_gz_error
      GzCallConcU.gzc_bmapU DEFC INFC GZERROR_STACK_S.
   
  Variable GZAVAIL_DEPTH_S : Z.
  Hypothesis HDA : 0 <= GZAVAIL_DEPTH_S /\ GZAVAIL_DEPTH_S + 96 <= Dz.
  Hypothesis HP8 : p mod 8 = 0.
  Hypothesis GZAVAIL_K : forall p g a1 a2,
    GzReadPW2.rdo_contractBKDH (rc:=rc) GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_rclientU
      GzCallConcU.gzc_bmapU DEFC INFC
      GZAVAIL_DEPTH_S GzReadP.GZAVAIL_TICKS_S AddrUS.f_gz_avail
      (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
      fst p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ 0 < gz_size g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
         /\ gz_how g <> COPY)
      (fun _ => True)
      (fun _ _ tp => errno_addr tp mod 4 = 0) GzReadP.no_buf
      snd (fun _ _ => True)
      (fun r m L m' L' => GzReadPW2.rd_hpostW2 GzCallConcU.gzc_psegsU DEFC INFC snd p r m' L'
         /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
         /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
               forall a, blk_addr k <= a < blk_addr k + blk_size k -> m' (Mem.wa a) = m (Mem.wa a))).
   
  Hypothesis HDI : 0 <= ZiStmtDU.ZI_STACK_U /\ ZiStmtDU.ZI_STACK_U + 96 <= Dz.
  Hypothesis INFQ : GzDcRGU.infl_stmt_gU POUT.
  Hypothesis HPOUT_w : forall o c, POUT o c ->
    (o + c <= AddrUS.img_lo \/ AddrUS.img_hi <= o) \/ ZiStmtZcEQWU.zi_out_rw_ok o c.
  Hypothesis HPOUT_sub : forall o c o' c', POUT o c -> o <= o' -> o' + c' <= o + c -> POUT o' c'.
  Hypothesis HRELRO : forall m1 m2 : mem, GzCallConcU.gzc_prelro0U m1 ->
    (forall x : word, ~ W (bv_unsigned x) -> m2 x = m1 x) -> GzCallConcU.gzc_prelro0U m2.
  Hypothesis HWdec : forall a : Z, {W a} + {~ W a}.
  Hypothesis HHDR_IMG : forall s (LBx : list block) (m : mem) (k : block), RHEAPP s LBx m -> In k LBx ->
    blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi + 4 <= blk_addr k.

  #[local] Abbreviation INV := (@GzDcVU.INVC rc Dz d0 LB LBL0 ra sp tp lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W POUT).

   
  Lemma head_allU : forall (tgt : GzReadM.gz_target)
      (Q : Z -> (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop),
    (forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
            (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
       INV m st d LBL fc g had acc -> gz_s32 ret ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzDcL0.dtail tgt (ret, acc, g)) d) st (Q had)
         (GzDcLU.head_ms p spk gp tp s10 s11 had ret ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
            GzDecompWalkU.GD_140)) ->
    forall (TB : Z) (f : nat),
      GzDcLU.HEADT tgt p spk gp tp s10 s11 Q INV f (GzDcLU.LOOPOKc TB f).
  Proof using PRE0 HDz HPB PRE1 HG0 HDE GZERR HDA HP8 GZAVAIL_K HDI INFQ HPOUT_w HPOUT_sub HRELRO HWdec HHDR_IMG.
    intros tgt Q KEX.
    apply (GzDcLU.dloop_all tgt p spk gp tp s10 s11 Q INV ZiStmt2DU.ZI2_TICKS).
    - refine (@GzDcLU.step_of_head rc tgt p HPB HP8 spk gp tp s10 s11 Q INV KEX
               GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU
               GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
               GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU (fun _ _ => True) DEFC INFC LB lo B GZERROR_STACK_S
               GzCallConcU.gzc_rpres_clientU GzCallConcU.gzc_rclient_aboveU LibBlkMap.bmap_In
               GzBmapLawsInstP.bmap_lookup_inst GZERR
               _ _ _ _ _ _ _ _ ZiStmt2DU.ZI2_TICKS _ _ _ _ _ _ _).
      +   eapply GzDcVU.HX_err_c; eassumption.
      +   eapply GzDcVU.HX_post_err_c; eassumption.
      +   eapply GzDcVU.HX_junk_c; eassumption.
      +   eapply GzDcVU.HX_junkw_c; eassumption.
      +   eapply GzDcVU.HX_mw_c; eassumption.
      +   eapply GzDcVU.HX_lit_c; eassumption.
      +   eapply GzDcVU.HX_aout_c; eassumption.
      +   eapply GzDcVU.HX_junk0_c; eassumption.
      +   eapply GzDcVIU.HX_inflU; eassumption.
      +   eapply GzDcVU.HX_ain_c; eassumption.
      +   eapply GzDcVU.HX_errc_c; eassumption.
      +   eapply GzDcVU.HX_ag_c; eassumption.
      +  
        eapply GzDcVU.HX_avail_c; first [exact HDA | exact GZAVAIL_K | eassumption].
      +   eapply GzDcVU.HX_tab_c; eassumption.
      +   eapply GzDcVU.HX_lit4_c; eassumption.
    - exact (GzDcL3U.modelt tgt ZiStmt2DU.ZI2_TICKS ltac:(cbv [ZiStmt2DU.ZI2_TICKS]; lia) GzInflRcSet.infl_rcset).
  Qed.
End DcTop1U.
