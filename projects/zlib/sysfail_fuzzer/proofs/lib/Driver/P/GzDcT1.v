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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC AddrPS RMalloc_iface GzZrC0 GzOpenS
  SchedRepS RMallocTree RMallocRep ArmStmtS GzReadP GzReadPW2 GzDcC GzDcL0 GzDcL GzDcL2 GzDcL3 GzDcV GzDcVH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcEQ ZiStmtZcEQW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcRG.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Notation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section DcTop1.
  Context {rc : runConstT}.
  Variables (Dz Tz : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
            (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem) (b0 : Z)
            (W : Z -> Prop).
  Hypothesis PRE0 : GzZrC0.ZCPRE Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 96 <= Dz.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.
  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -96)).
  Variable ra1 : word.
  Hypothesis PRE1 : GzZrC0.ZCPRE (Dz - 96) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.
   
  Variable POUT : Z -> Z -> Prop.
  Hypothesis HG0 : forall b, In b (gz_blks g0) -> Z.of_N b < DState.d_alloc_n d0.
   
  Variable GZERROR_STACK_S : Z.
  Hypothesis HDE : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= Dz.
  Hypothesis GZERR :
    @GzOpenS.gz_error_spec_s_stmtD rc PS AddrPS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP
      PSpPres.rpres LibBlkMap.lbl_rel (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocTree.rauxv_ok (fun _ _ => True)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP ArmStmtS.prelro_cells0
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr AddrPS.f_gz_error LibBlkMap.bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GZERROR_STACK_S.
   
  Variable GZAVAIL_DEPTH_S : Z.
  Hypothesis HDA : 0 <= GZAVAIL_DEPTH_S /\ GZAVAIL_DEPTH_S + 96 <= Dz.
  Hypothesis GZAVAIL_K : forall p g a1 a2,
    GzReadPW2.rdo_contractBKDH (rc:=rc) GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC
      GZAVAIL_DEPTH_S GzReadP.GZAVAIL_TICKS_S AddrPS.f_gz_avail
      (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
      fst p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      (fun g => GzReadM.gz_rhinv g /\ 0 < gz_size g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ gz_how g <> COPY)
      (fun _ => True)
      (fun _ _ _ => True) GzReadP.no_buf
      snd (fun _ _ => True)
      (fun r m L m' L' => GzReadPW2.rd_hpostW2 GzCallConcP.gzc_psegs GzRepsC.gz_defrepC GzRepsC.gz_infrepC snd p r m' L'
         /\ GzReadPW2.blk_mkeep g (snd r) L L'
         /\ (forall a, p + 160 <= a < p + 172 -> m' (Mem.wa a) = m (Mem.wa a))
         /\ (forall bo oo k, gz_out g = Some (bo, oo) -> L bo = Some k ->
               forall a, blk_addr k <= a < blk_addr k + blk_size k -> m' (Mem.wa a) = m (Mem.wa a))).
   
  Hypothesis HDI : 0 <= ZiStmtDP.ZI_STACK_P /\ ZiStmtDP.ZI_STACK_P + 96 <= Dz.
  Hypothesis INFQ : GzDcRG.infl_stmt_g POUT.
  Hypothesis HPOUT_w : forall o c, POUT o c ->
    (o + c <= AddrPS.img_lo \/ AddrPS.img_hi <= o) \/ ZiStmtZcEQW.zi_out_rw_ok o c.
  Hypothesis HPOUT_sub : forall o c o' c', POUT o c -> o <= o' -> o' + c' <= o + c -> POUT o' c'.
  Hypothesis INFLRUN : GzDcC.INFLRUN_stmt.
  Hypothesis HRELRO : forall m1 m2 : mem, GzCallConcP.gzc_prelro0 m1 ->
    (forall x : word, ~ W (bv_unsigned x) -> m2 x = m1 x) -> GzCallConcP.gzc_prelro0 m2.
  Hypothesis HWdec : forall a : Z, {W a} + {~ W a}.

  #[local] Notation INV := (GzDcV.INVC Dz d0 LB LBL0 ra sp tp lo B p g0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 j m1 b0 W POUT).

   
  Lemma head_all : forall (tgt : GzReadM.gz_target)
      (Q : Z -> (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop),
    (forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
            (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
       INV m st d LBL fc g had acc -> gz_s32 ret ->
       implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzDcL0.dtail tgt (ret, acc, g)) d) st (Q had)
         (GzDcL.head_ms p spk gp tp s10 s11 had ret ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 312)) ->
    forall (TB : Z) (f : nat), GzDcL2.HEADT tgt p spk gp tp s10 s11 Q INV f (GzDcL2.LOOPOKc TB f).
  Proof.
    intros tgt Q KEX.
    pose proof (@GzDcVH.hhdr_img_c rc) as HHDR.
    apply (GzDcL2.dloop_all tgt p spk gp tp s10 s11 Q INV).
    - refine (GzDcL2.step_of_head tgt p HPB spk gp tp s10 s11 Q INV KEX LB lo B GZERROR_STACK_S GZERR
               _ _ _ _ _ _ _ _ _ _ INFLRUN _ _ _ _ _).
      + eapply GzDcV.HX_err_c; eassumption.
      + eapply GzDcV.HX_post_err_c; eassumption.
      + eapply GzDcV.HX_cells_c.
      + eapply GzDcV.HX_junkw_c; eassumption.
      + eapply GzDcV.HX_lit_c; eassumption.
      + eapply GzDcV.HX_mw_c.
      + eapply GzDcV.HX_req_c.
      + eapply GzDcV.HX_junkr_c.
      + eapply GzDcV.HX_junk0_c; eassumption.
      + eapply GzDcV.HX_infl_c; eassumption.
      + eapply GzDcV.HX_avail_c with (GZAVAIL_DEPTH_S := GZAVAIL_DEPTH_S); eassumption.
      + eapply GzDcV.HX_tab_c; eassumption.
      + eapply GzDcV.HX_lit4_c; eassumption.
      + eapply GzDcV.HX_errw_c.
      + eapply GzDcV.HX_errr_c.
    - exact (GzDcL3.modelt tgt GzInflRcSet.infl_rcset).
  Qed.
End DcTop1.
