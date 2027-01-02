(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap LibBlkMapKeep GzErrorS
  GzErrorRun GzRunFacts GzRunS GzPutRunPf GzPathS GzReadM GzReadRun GzReadRunPf GzReadFuelSPf GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 RMalloc_iface
  RMalloc_ifaceP GzZrC0 GzZrC1 GzOpenS GzWriteDS GzKeepSeqP GzReadReadW AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzReadLoopInvP GzReadLoopInv1bP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).

 
 
Lemma res_code_s32 : forall err,
  In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
  gz_s32 err.
Proof.
  intros err H. cbn [In] in H.
  unfold ZIface.Z_OK, ZIface.Z_BUF_ERROR, ZIface.Z_ERRNO, ZIface.Z_STREAM_ERROR, ZIface.Z_DATA_ERROR, ZIface.Z_MEM_ERROR in H.
  unfold gz_s32. lia.
Qed.

Lemma res_in_tl : forall (A : Type) (l : list A) (x : A), In x (tl l) -> In x l.
Proof. intros A l x H. destruct l as [|y l]; [exact H | right; exact H]. Qed.

 
Lemma res_msg_owned : forall g bm, gz_msg_freed g = Some bm -> In bm (GzStateP.gz_owned g).
Proof.
  intros g bm H. unfold gz_msg_freed in H. destruct (gz_msg g) as [|b0 s] eqn:Em; [discriminate H|].
  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate H|]. injection H as <-.
  exact (GzStateP.in_owned_msg g b0 s Em).
Qed.



Definition RES_MSG (m : mem) (LBs : list block) (spx tpx : word) (L : N -> option block) (px : Z) (g : gzst) (a2 : word)
    (msg : option (list Z)) : Prop :=
  match msg with
  | None => bv_unsigned a2 = 0
  | Some s => GzOpenS.cstr PS GzReadLoopInvP.ROSTR m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
              /\ Z.of_nat (length s) <= 40
              /\ exists slack : list byte, GzOpenS.msg_slack PS m (bv_unsigned a2) s slack
                   /\ GzOpenS.kept_ro PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient LBs spx tpx
                        (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                   /\ (forall x, bv_unsigned a2 <= x < bv_unsigned a2 + (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) ->
                         ~ GzOpenS.gz_error_x L px g x)
                   /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
  end.

Section ErrStep.
  Context {rc : runConstT}.

  

  Definition GZERR_HYP : Prop :=
    forall (rax spx gpx tpx t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
           (Fx : bvmap 5 word) (fcx : bv 32) (m : mem) (st : PState) (d : DS) (LBx LBL : list block) (px : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lox Bx : Z),
      bv_unsigned a0 = px -> bv_signed a1 = err -> gz_s32 err ->
      RES_MSG m (LBx ++ LBL) spx tpx (Lof d LBL) px g a2 msg ->
      GzPathS.gz_path_ok g ->
      gzrep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (Lof d LBL) px g ->
      gz_in_heap (Lof d LBL) g LBL ->
      GzZrC0.ZCPRE GzWriteDS.GZERROR_DEPTH_P GzOpenS.GZERROR_TICKS m st d LBx LBL rax spx tpx fcx lox Bx ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err msg) d) st
        (fun res st' ms' => exists (F' : bvmap 5 word) (fc' : bv 32),
           (forall k, bv_unsigned k <> 10 ->
              LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get Fx k)
           /\ GzOpenS.gz_error_postC PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
                GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
                GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC
                rax spx gpx tpx x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F' fc' LBx LBL lox Bx px g (Lof d LBL) m d
                res st' ms')
        (MS (mkR rax spx gpx tpx t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
            Fx (Z_to_bv 64 AddrPS.f_gz_error) fcx None m (seg_rom PS)).

  

  Variable Dr : Z.
  Variables (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem).
  Variable f : nat.

  #[local] Abbreviation INVR := (GzReadLoopInvP.INVR (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation INVK := (GzReadLoopInvP.INVK (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1).
  #[local] Abbreviation RHND := (GzReadLoopInvP.RHND LB p).
  #[local] Abbreviation BAPART := (GzReadLoopInvP.BAPART p b len).
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -112)).

  Hypothesis H_ENTRY : GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_GZERR : GZERR_HYP.
  Hypothesis H_CALLEE : GzReadLoopInvP.INV_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
  Hypothesis H_BAPART : GzReadLoopInvP.BAPART_CALLEE_stmt (rc:=rc) Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1.
   
  Hypothesis H_BUFKEEP : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
      (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (Wc : Z -> Prop),
    INVK m st d LBL fc g -> RHND m d LBL g -> BAPART d LBL g ->
    (forall a, Wc a -> gzfp (Lof d LBL) p g a) ->
    GzZrC1.ZCPOSTC spk tp LB LBL Wc lo m st' d' m' LBL' fc' B ->
    DrvAgree.magree PS (GzReadP.in_buf b len) m m'.

  

  Lemma gz_read_err_stepP_m : forall (Bt : Type) (K : gzst -> GH -> SMG Bt)
      (Q : Bt * DS -> PState -> machine_state -> Prop) (n2 j2 : Z) (own2 : gzst -> list N)
      (R2 : gzst -> Bt -> list N -> Prop),
     
    (forall g1, GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K g1) (own2 g1) (R2 g1)) ->
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (K g1)) ->
    forall (err : Z) (msg : option (list Z)) (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block)
           (fc : bv 32) (m : mem)
           (ra' t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
           (F0 : bvmap 5 word),
      INVR m st d LBL fc g acc ->
      In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR;
              ZIface.Z_MEM_ERROR] ->
      bv_unsigned a0 = p -> bv_signed a1 = err -> bv_unsigned ra' mod 2 = 0 ->
      RES_MSG m (LB ++ LBL) spk tp (Lof d LBL) p g a2 msg ->
      n2 <= 2^31 ->
      GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => K g1 hk)) d ->
      (forall (alloc : option N) (d1 : DS) (st1 : PState) (LBL1 : list block) (fc1 : bv 32) (m' : mem)
              (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F1 : bvmap 5 word)
              (gh1 : ZHooksS.zgS),
         GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err msg (ZHooksS.gs0 d)
           = Prog.MRet (gz_error_m g err msg alloc, gh1) ->
         DState.d_alloc_n d1 = ZHooksS.gs_tick gh1 -> DState.d_sched32 d1 = ZHooksS.gs_sched32 gh1 ->
         DState.d_cfg d1 = ZHooksS.gs_cfg gh1 ->
         DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
         DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
         INVR m' st1 d1 LBL1 fc1 (gz_error_m g err msg alloc) acc ->
         GzReadLoopInvP.TICKB d0 (K (gz_error_m g err msg alloc)) d1 ->
         implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (gz_error_m g err msg alloc)) d1) st1 Q
           (MS (mkR ra' spk gp tp t0' t1' t2' x8 x9 a0' a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26
                    x27 t3' t4' t5' t6')
               F1 (ret_pc ra') fc1 None m' (seg_rom PS))) ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => K g1 hk)) d) st Q
        (MS (mkR ra' spk gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
            F0 (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom PS)).
  Proof using H_ENTRY H_GZERR H_CALLEE H_BAPART H_BUFKEEP.
    intros Bt K Q n2 j2 own2 R2 RK LK err msg acc g d st LBL fc m ra' t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F0 HI HE Ha0 Ha1 Hra HMSG HN2 HTB HCONT.
    destruct HTB as (rF & ghF & EW & TF).
    pose proof H_ENTRY as HEN.
    destruct HEN as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E17 & _ & _ & E20 & _).
    destruct HI as (HK & HH & HB & HP & HBA). pose proof HH as HH0.
    destruct HH as (HREP & HIH & HRE & HRW & HCP & HF2 & HEA).
    destruct HF2 as (HF2a & SW & HER).
    assert (INVWe : forall al, GzReadRun.gz_rhinvE (gz_error_m g err msg al) /\ GzReadRun.gz_rdW (gz_error_m g err msg al))
      by (intros al; exact (GzReadReadW.rdl_INVW_error g err msg al (conj HRE HRW) HE)).
    assert (RK1 : forall ge kept, (Permutation (gz_blks ge) kept /\ exists al, ge = gz_error_m g err msg al) ->
                    GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K ge) (own2 ge) (R2 ge)).
    { intros ge kept (_ & al & ->). exact (RK _ (INVWe al)). }
    assert (TKS: DState.d_alloc_n d0 <= DState.d_alloc_n d
                  /\ DState.d_alloc_n d <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S)
      by (eapply GzReadLoopInv1bP.rl1_inv_ticks; exact HK).
    assert (HM : mem_inv PS m /\ GzCallConcP.gzc_RHEAP st (LB ++ LBL) m
                 /\ LibBlkMap.lbl_rel (DState.d_blocks d) LBL /\ stk PS m lo (bv_unsigned spk))
      by (eapply GzReadLoopInv1bP.rl1_inv_mem; exact HK).
    destruct HM as (MI & HR & LR & STK).
    assert (HT31 : DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31).
    { unfold GzOpenS.GZERROR_TICKS, GzReadP.GZREAD_TICKS_S, GzReadPW2.GZREAD_TICKS_W in *. lia. }
    assert (HD0 : 0 <= GzWriteDS.GZERROR_DEPTH_P) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (CPRE : GzZrC0.ZCPRE GzWriteDS.GZERROR_DEPTH_P GzOpenS.GZERROR_TICKS m st d LB LBL ra' spk tp fc lo B).
    { eapply GzReadLoopInv1bP.rl1_inv_pre;
        [exact HK | exact HD0 | exact E17 | unfold GzOpenS.GZERROR_TICKS; lia | exact HT31 | exact Hra]. }
    pose proof CPRE as CPRE0. destruct CPRE0 as (DP & XP).
    destruct DP as (_ & _ & NDB & _).
    destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & AL0 & _ & _ & IDS).
    assert (HPATH : GzPathS.gz_path_ok g) by exact (GzReadM.gz_rhinv_path g (proj1 HRE)).
    assert (RL1 : GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err msg) (gz_blks g)
                    (fun g1 kept => Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc)).
    { apply GzErrorRun.gz_error_runL; [exact (proj2 HRE) | apply Permutation_refl |].
      intros s Es b0. subst msg. destruct HMSG as (_ & _ & HL40 & _).
      exact (GzPutRunPf.msg_req_ok g s b0 HPATH HL40). }
    destruct (RL1 (ZHooksS.gs0 d) SW)
      as (g1 & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & RQ1 & P1 & SW1 & PM1 & alloc & Eg1).
    subst g1.
    cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_log] in EV1, T1, L1.
    assert (HN1 : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es1) < 2^31)
      by (unfold GzOpenS.GZERROR_TICKS in HT31; lia).
    assert (ET : ZHooksS.gs_tick gh1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es1)).
    { rewrite T1. unfold GzRunFacts.gz_tick_end.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; lia. }
    assert (EL : rev (ZHooksS.gs_log gh1) = es1).
    { rewrite L1, app_nil_r. apply rev_involutive. }
    assert (EVr : GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh1)))
      by (rewrite EL; exact EV1).
    assert (HNr : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh1))) < 2^31)
      by (rewrite EL; exact HN1).
    destruct (GzReadFuelSPf.gz_error_h_keep ZHooksD.G0 g err msg (ZHooksS.gs0 d) _ gh1 E1) as (KS & _).
    pose proof (GzRdErrno.error_ek ZHooksD.G0 g err msg (ZHooksS.gs0 d) _ gh1 HER E1) as HER1.
    assert (HIHL : gz_in_heap (Lof d LBL) g LBL).
    { destruct HIH as (ND & HIN & HID). refine (conj ND (conj _ HID)). intros b0 Hb.
      destruct (HIN b0 Hb) as (k & Hk & _). exists k. split; [exact Hk | exact (LibBlkMap.bmap_In _ _ _ _ Hk)]. }
    assert (HWc : forall a, GzOpenS.gz_error_x (Lof d LBL) p g a -> gzfp (Lof d LBL) p g a).
    { intros a [Ha|[Ha|(bm & Hbm & (b0 & k & Hin & Hk & Hr))]]; [left; lia | left; lia |].
      destruct Hin as [<-|[]]. pose proof (res_msg_owned g bm Hbm) as Ho.
      right. exists bm, k. split; [exact (res_in_tl _ _ _ Ho)|]. split; [|split; [exact Hk| exact Hr]].
      intros E. pose proof HREP as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
      destruct HREP0 as (pa & ma & ia & oa & nx & sta & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & (k0 & Hk0 & Ha0' & Hs0) & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap).
      rewrite <- E in Hk0. rewrite Hk in Hk0. injection Hk0 as <-.
      pose proof (Hap bm k Ho Hk). lia. }
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free PS gzst Bt ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g err msg) K d
              1 1 n2 j2 (gz_blks g) _ own2 R2 st _ Q _ SW RL1 RK1 LK).
    - apply GzLiftSeqP.gzl_implM_leaves.
      + apply GzLiftSeqP.gzl_implM_leaves.
        * exact (H_GZERR ra' spk gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                   t3 t4 t5 t6 F0 fc m st d LB LBL p g err msg lo B Ha0 Ha1 (res_code_s32 err HE) HMSG HPATH HREP HIHL CPRE).
        * exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0 _ d _ gh1 E1).
      + exact (GzLiftSeqP.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0 _ d _ gh1 (gz_blks g) E1 EVr AL0 HNr NDB).
    - intros ge1 d1 st1 ms1 ((HPD & LF1) & LF2). cbn [fst snd] in LF1, LF2.
      destruct LF1 as (-> & SCH & CFG & ALN & SYS & ERR).
      destruct HPD as (F1 & fc1 & _ & HPC). destruct HPC as (HPE & _).
      unfold GzOpenS.gz_error_post in HPE.
      destruct HPE as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                       & LBL1 & Ems & CPOST & BK & LKP & REP1 & IH1).
      subst ms1.
      assert (TKB : DState.d_alloc_n d1 <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S
                    /\ GzReadLoopInvP.TICKB d0 (K (gz_error_m g err msg alloc)) d1).
      { apply (GzReadLoopInv1bP.rl1_tickb_step (fun hk => GzErrorS.gz_error_h hk g err msg) K (ZHooksS.gs0 d)
                 (gz_error_m g err msg alloc) gh1 rF ghF d1 _ EW TF E1 ALN (eq_trans SCH (eq_sym S1))
                 (eq_trans CFG (eq_sym C1)) SYS ERR (LK _)).
        - assert (SWd : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d1))) by (cbn [ZHooksS.gs0 ZHooksS.gs_sys]; rewrite SYS; exact SW1).
          destruct (RK (gz_error_m g err msg alloc) (INVWe alloc) (ZHooksS.gs0 d1) SWd) as (r' & gh' & es' & E' & _).
          exists r', gh'. exact E'.
        - intros r2 gh2 E2.
          destruct (RK (gz_error_m g err msg alloc) (INVWe alloc) gh1 SW1) as (r' & gh' & es' & E' & _ & _ & _ & _ & T' & N' & _).
          rewrite E' in E2. injection E2 as _ <-.
          assert (ETK : GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh1) es'
                        = ZHooksS.gs_tick gh1 + Z.of_nat (GzRunS.gz_ntick es')).
          { unfold GzRunFacts.gz_tick_end.
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; lia. }
          rewrite T', ETK. lia. }
      destruct TKB as (TKP & TB1).
      apply (HCONT alloc d1 st1 LBL1 fc1 m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 gh1
               E1 ALN (eq_trans SCH (eq_sym S1)) (eq_trans CFG (eq_sym C1)) SYS ERR); [|exact TB1].
      set (g1 := gz_error_m g err msg alloc) in *.
      destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e & mm & Eg & _ & _). fold g1 in Eg.
      pose proof CPOST as CPOST0. destruct CPOST0 as (DPO & _).
      destruct DPO as (MI' & STK' & _ & HR' & LR' & _ & _ & _ & _ & LV).
      assert (INVW1 : GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1)
        by exact (INVWe alloc).
      assert (SELF : gz_self g1 = gz_self g) by exact (proj1 (GzReadRunPf.error_m_fields g err msg alloc)).
      assert (HRH1 : RHND m' d1 LBL1 g1).
      { split; [exact REP1|]. split.
        { destruct IH1 as (ND1 & HIN1 & HID1). refine (conj ND1 (conj _ HID1)). intros b0 Hb.
          destruct (HIN1 b0 Hb) as (k & Hk & Hin). exists k. split; [exact Hk | apply in_or_app; right; exact Hin]. }
        split; [exact (proj1 INVW1)|]. split; [exact (proj2 INVW1)|].
        split; [rewrite Eg; exact HCP|].
        split; [|rewrite Eg; exact HEA].
        split; [|split].
        - unfold GzReadPW2.rd_f2. rewrite SYS, KS, Eg. exact HF2a.
        - rewrite SYS. exact SW1.
        - rewrite ERR. exact HER1. }
      assert (OLDK : GzKeepSeqP.gz_oldkeep d d1).
      { intros x e0 Hx Hl. destruct (LF2 x e0 Hl) as [H|H]; [exact H | lia]. }
      assert (ALN1 : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es1))
        by (rewrite ALN; exact ET).
      assert (FRESH : forall b0, In b0 (gz_blks g1) -> In b0 (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b0).
      { intros b0 Hb. pose proof (Permutation_in _ PM1 Hb) as Hk.
        destruct (GzRunFacts.gz_kept_incl es1 (gz_blks g) b0 Hk) as [H|H]; [left; exact H|right].
        exact (GzLiftSeqP.gzl_granted_ge es1 (DState.d_alloc_n d) (gz_blks g) [] EV1 AL0 HN1 b0 H). }
      assert (ND1 : List.NoDup (map blk_id LBL1)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR') as ND. rewrite map_app in ND.
        exact (NoDup_app_remove_l _ _ ND). }
      assert (MKEEP : GzReadPW2.blk_mkeep g g1 (Lof d LBL) (Lof d1 LBL1)).
      { intros b0 Hb Hb1.
        destruct HIH as (_ & HIN & _). destruct (HIN b0 Hb) as (k & Hk & _).
        destruct IH1 as (_ & HIN1 & _). destruct (HIN1 b0 Hb1) as (k1 & Hk1 & _).
        pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ LR Hk) as He.
        pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ LR' Hk1) as He1.
        assert (He1' : ZHooksD.blk_lookup b0 (DState.d_blocks d1) = ZHooksD.blk_lookup b0 (DState.d_blocks d)).
        { destruct (LF2 b0 _ He1) as [H|H]; [rewrite He1, H; reflexivity|].
          exfalso. destruct IDS as (IDF & _). rewrite Forall_forall in IDF.
          pose proof (IDF _ (GzKeepSeqP.lookup_some_mem_k _ _ _ He)) as Hlt. cbn [fst] in Hlt. lia. }
        rewrite Hk.
        apply (GzCallConcP.gzc_bmap_keep _ _ _ _ b0 k LR LR' ND1 Hk He1').
        apply (LKP b0 _ k He); [rewrite He1'; exact He | exact Hk]. }
      assert (HK1 : INVK m' st1 d1 LBL1 fc1 g1).
      { refine (H_CALLEE m st d LBL fc g m' st1 d1 LBL1 fc1 g1 (GzOpenS.gz_error_x (Lof d LBL) p g) HK HH0 HBA _
                  (fun a Hb Hw => False_ind _ (HBA a Hb (HWc a Hw))) CPOST _
                  LKP OLDK HRH1 SELF FRESH SCH CFG _ TKP MKEEP).
        - intros a Ha. left. exact (HWc a Ha).
        - intros x e0 Hl. destruct (BK x e0 Hl) as [H|H]; [left; exact H|].
          right. intros k Hk Hid a Ha. exact (HWc a (H k Hk Hid a Ha)).
        - lia. }
      pose proof (H_BUFKEEP m st d LBL fc g m' st1 d1 LBL1 fc1 (GzOpenS.gz_error_x (Lof d LBL) p g) HK HH0 HBA HWc CPOST)
        as MAB.
      split; [exact HK1|]. split; [exact HRH1|]. split; [|split].
      + destruct HB as (HB1 & (junk & HB2) & HB3). split; [|split; [exists junk|exact HB3]].
        * unfold GzReadP.buf_bytes in *. apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MAB HB1).
          cbn [cells_size csize]. intros a Ha. unfold GzReadP.in_buf. lia.
        * apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MAB HB2).
          cbn [cells_size csize]. intros a Ha. unfold GzReadP.in_buf. lia.
      + rewrite Eg. exact HP.
      + exact (H_BAPART m' st1 d1 LBL1 fc1 g1 HK1 HRH1).
  Qed.

   
  Lemma gz_read_err_stepP : forall (Bt : Type) (K : gzst -> GH -> SMG Bt)
      (Q : Bt * DS -> PState -> machine_state -> Prop) (n2 j2 : Z) (own2 : gzst -> list N)
      (R2 : gzst -> Bt -> list N -> Prop),
     
    (forall g1, GzReadRun.gz_rhinvE g1 /\ GzReadRun.gz_rdW g1 ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K g1) (own2 g1) (R2 g1)) ->
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (K g1)) ->
    forall (err : Z) (msg : option (list Z)) (acc : list Z) (g : gzst) (d : DS) (st : PState) (LBL : list block)
           (fc : bv 32) (m : mem)
           (ra' t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
           (F0 : bvmap 5 word),
      INVR m st d LBL fc g acc ->
      In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR;
              ZIface.Z_MEM_ERROR] ->
      bv_unsigned a0 = p -> bv_signed a1 = err -> bv_unsigned ra' mod 2 = 0 ->
      RES_MSG m (LB ++ LBL) spk tp (Lof d LBL) p g a2 msg ->
      n2 <= 2^31 ->
      GzReadLoopInvP.TICKB d0 (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => K g1 hk)) d ->
      (forall (alloc : option N) (d1 : DS) (st1 : PState) (LBL1 : list block) (fc1 : bv 32) (m' : mem)
              (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F1 : bvmap 5 word),
         INVR m' st1 d1 LBL1 fc1 (gz_error_m g err msg alloc) acc ->
         GzReadLoopInvP.TICKB d0 (K (gz_error_m g err msg alloc)) d1 ->
         implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (gz_error_m g err msg alloc)) d1) st1 Q
           (MS (mkR ra' spk gp tp t0' t1' t2' x8 x9 a0' a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26
                    x27 t3' t4' t5' t6')
               F1 (ret_pc ra') fc1 None m' (seg_rom PS))) ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                  (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => K g1 hk)) d) st Q
        (MS (mkR ra' spk gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
            F0 (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom PS)).
  Proof using H_ENTRY H_GZERR H_CALLEE H_BAPART H_BUFKEEP.
    intros Bt K Q n2 j2 own2 R2 RK LK err msg acc g d st LBL fc m ra' t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F0 HI HE Ha0 Ha1 Hra HMSG HN2 HTB HCONT.
    apply (gz_read_err_stepP_m Bt K Q n2 j2 own2 R2 RK LK err msg acc g d st LBL fc m ra' t0 t1 t2 x8 x9 a0 a1 a2 a3 a4
             a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F0 HI HE Ha0 Ha1 Hra HMSG HN2 HTB).
    intros alloc d1 st1 LBL1 fc1 m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 gh1 _ _ _ _ _ _
      HI1 HT1.
    exact (HCONT alloc d1 st1 LBL1 fc1 m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 HI1 HT1).
  Qed.
End ErrStep.
