(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap StrError GzErrorS GzReadM
  GzReadFuel GzReadRun GzBoundS GzRunS GzRunFacts GzRdSFuel GzReadDecompB GzReadRunW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzRepsC GzReadP GzReadPW2 RMalloc_iface
  GzZrC0 GzZrC1 GzRocDS GzWriteDS TrampSysStmt GzReadFrameP GzReadRunW2Pf AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadSegP GzReadSegTP GzReadBridgeP GzReadLen0P GzReadLoopInvP
  GzReadComposeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.
#[local] Abbreviation Lof d LBL := (GzCallConcP.gzc_bmap (DState.d_blocks d) LBL).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation LOOPM f fuel lenl acc g :=
  (fun hk => GzReadM.gz_read_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
               fuel f lenl acc g).
#[local] Abbreviation TURN := GzReadLoopInvP.TURN_stmt.

Section ReadTop.
  Context {rc : runConstT}.

   
  Lemma rt_entryf : forall (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32)
      (lo B p : Z) (g : gzst) (b len : Z) (f : nat),
    GzZrC0.ZCPRE GzRocDS.GZREAD_DEPTH_P GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp tp fc lo B ->
    GzReadP.rep PS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (Lof d LBL) p g ->
    gz_in_heap (Lof d LBL) g (LB ++ LBL) ->
    0 <= len <= GzReadM.GZ_RD_LEN_MAX -> 0 < len -> (GzReadM.GZ_RD_FUEL <= f)%nat -> 0 < b ->
    GzReadP.buf_pre PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp p g b len m (Lof d LBL) tp ->
    (forall a, b <= a < b + len -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40)) ->
    (forall a, GzReadP.in_buf b len a ->
       (a < bv_unsigned sp - GzRocDS.GZREAD_DEPTH_P \/ bv_unsigned sp <= a) /\ a < B) ->
    (forall a, GzReadP.in_buf b len a -> GzCallConcP.gzc_rclient (LB ++ LBL) (bv_unsigned sp) a) ->
    GzReadLoopInvP.ENTRYF GzRocDS.GZREAD_DEPTH_P d LB LBL sp tp lo B p g b len f.
  Proof using Type.
    intros m st d LB LBL ra sp tp fc lo B p g b len f PRE HREP HIH HLEN HLP HF Hb0 HBP HTLS HW HRC.
    pose proof PRE as (DP & XP).
    destruct DP as (RH & _ & _ & _ & HSPB & SYSP & _ & _ & HAT & _).
    destruct SYSP as (_ & STK & HLOD & MI & _ & _).
    destruct XP as (_ & _ & _ & _ & HB47 & _ & _ & _ & _ & HT31 & _).
    destruct HBP as (_ & HAP).
    pose proof (@ATOP_lo rc) as AL.
    assert (HIMG : AddrPS.img_hi <= ATOP).
    { eapply Z.le_trans; [|exact AL]. apply Z.leb_le. vm_compute. reflexivity. }
    assert (HD112 : 112 <= GzRocDS.GZREAD_DEPTH_P) by (apply Z.leb_le; vm_compute; reflexivity).
     
    assert (HSB : 0 < p /\ p + 248 <= ATOP).
    { pose proof HREP as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
      destruct HREP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & Hself & _).
      destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k0 RH Hin) as (_ & _ & HBk).
      pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m k0 RH Hin) as HPk. lia. }
    destruct HSB as (HP0 & HP248).
    refine (conj HP0 (conj _ (conj _ (conj _ (conj _ (conj HLEN (conj Hb0 (conj _ (conj _ (conj _ (conj HTLS
            (conj HRC (conj _ (conj HF (conj _ (conj _ (conj _ (conj _ (conj _ (conj HT31 _)))))))))))))))))))).
    - lia.
    - lia.
    - lia.
    - lia.
    - assert (HL : GzReadP.in_buf b len (b + len - 1)) by (unfold GzReadP.in_buf; lia).
      pose proof (proj2 (HW _ HL)). lia.
    - intros a Ha Hp. exact (proj1 (HAP a Ha) (or_introl Hp)).
    - intros a Ha. exact (proj2 (HAP a Ha)).
    - intros a Ha. exact (proj1 (HAP a Ha)).
    - apply Z.leb_le. vm_compute. reflexivity.
    - apply Z.leb_le. vm_compute. reflexivity.
    - apply Z.leb_le. vm_compute. reflexivity.
    - apply Z.leb_le. vm_compute. reflexivity.
    - intros a Ha (H1 & H2).
      destruct (HRC a Ha) as [H|[[Hs _]|(k & Hk & Hr)]].
      + lia.
      + lia.
      + pose proof (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k RH Hk) as (_ & _ & HBk). lia.
    - intros a Ha. exact (proj2 (HW a Ha)).
  Qed.

   
  Lemma rt_tickb : forall (A : Type) (mr : GH -> SMG A) (d : DS) (own : list N) (R : A -> list N -> Prop),
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 mr own R ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> 0 <= DState.d_alloc_n d ->
    DState.d_alloc_n d + GzReadPW2.GZREAD_TICKS_W < 2^31 ->
    GzReadLoopInvP.TICKB d mr d.
  Proof using Type.
    intros A mr d own R H SW HA0 HT.
    destruct (H (ZHooksS.gs0 d) SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & R0).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick] in T.
    exists a, gh'. split; [exact E|].
    unfold GzReadPW2.GZREAD_TICKS_W in HT.
    assert (ET : ZHooksS.gs_tick gh' = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite T. unfold GzRunFacts.gz_tick_end.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; lia. }
    rewrite ET. unfold GzReadP.GZREAD_TICKS_S. lia.
  Qed.

  

  Definition RD_PIECES : Prop :=
    forall (Dr Tr : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
           (lo B p : Z) (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat),
      GzZrC0.ZCPRE Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B -> 112 <= Dr ->
      Frame.munch [(bv_unsigned sp - 112, bv_unsigned sp)] m0 m1 -> Frame.wmono PS m0 m1 ->
      GzReadLoopInvP.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f ->
      0 <= Tr -> mem_inv PS m1 -> stk PS m1 lo (bv_unsigned sp + -112) ->
      gz_in_heap (Lof d0 LBL0) g0 (LB ++ LBL0) ->
      (forall ma mb : mem, GzCallConcP.gzc_prelro0 ma ->
         (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> mb x = ma x) -> GzCallConcP.gzc_prelro0 mb) ->
      TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_HAVE
      /\ TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_EOF
      /\ TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_FETCH
      /\ TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_COPYD
      /\ TURN Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f GzReadLoopInvP.C_GZIPD
      /\ GzReadLoopInvP.EXIT_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
           s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1
      /\ GzReadLoopInvP.SKIP_OK_stmt (rc:=rc) Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len
           s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f
      /\ GzReadLoopInvP.INIT_stmt (rc:=rc) Dr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B p g0 b len
           s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1
      /\ (forall (m : mem) (acc : list Z),
            GzReadLoopInvP.BUFR b len m acc -> exists junk, rw_cells PS m b [CB (Z.to_nat len) junk])
      /\ (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
            GzRunFacts.gz_runL 7 7 ZHooksD.G0 (LOOPM f f len [] g) (gz_blks g) (fun _ _ => True))
      /\ (forall g : gzst, 0 < len -> GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g ->
            GzRunFacts.gz_runL 7 7 ZHooksD.G0
              (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => GzReadComposeP.TAIL len r hk)) (gz_blks g)
              (fun _ _ => True))
      /\ (forall g : gzst,
            GzRunFacts.gz_lfr ZHooksD.G0
              (fun hk => ZIface.sbind (LOOPM f f len [] g hk) (fun r => GzReadComposeP.TAIL len r hk)))
      /\ (forall (m : mem) (d : DS) (LBL : list block) (g : gzst),
            GzReadLoopInvP.RHND LB p m d LBL g -> GzReadLoopInvP.FUELR f len g d).

   
  Theorem gz_read_topP : RD_PIECES ->
    GzReadDecompB.gz_decomp_user_runPdL_stmtB -> GzReadDecompB.gz_decomp_user_runPdS_stmtB ->
    @GzReadPW2.gz_read_stmtPW2 rc PS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap GzRepsC.gz_defrepC
      GzRepsC.gz_infrepC AddrPS.f_gz_read GzRocDS.GZREAD_DEPTH_P.
  Proof using Type.
    intros HPC HDUL HDUS. unfold GzReadPW2.gz_read_stmtPW2.
    intros p g a1 a2 b len Ha1 Ha2 HLEN f sf HF HSF.
    assert (HD112 : 112 <= GzRocDS.GZREAD_DEPTH_P) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (Z.eq_dec len 0) as [EL0|NL0].
    -  
      assert (Ha20 : bv_unsigned a2 = 0) by (rewrite Ha2; exact EL0).
      clear Ha2. subst len.
      eapply GzReadLen0P.gz_read_len0B;
        first [ exact HD112 | exact GzCallConcP.gzc_rheap_frame | exact GzCallConcP.gzc_rheap_below
              | exact GzCallConcP.gzc_rauxv_frame | exact GzCallConcP.gzc_sched_frame
              | exact GzCallConcP.gzc_sched_below | exact GzReadFrameP.gz_defrepC_heap_frame
              | exact GzReadFrameP.gz_infrepC_heap_frame | exact LibBlkMap.bmap_In | exact Ha20 | idtac ].
      + exact GzCallConcP.gzc_rpres_stk.
      + intros x (H1 & H2 & H3 & _ & _ & H6 & _). exact (conj H1 (conj H2 (conj H3 H6))).
      + intros m L tp ((HJ & _) & _). exact HJ.
    -  
      assert (HLP : 0 < len) by lia.
      unfold GzReadPW2.rd_contractBKDB, GzReadPW2.rdo_contractBKDB.
      intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1x a2x a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep HIH Hh Hd Hx HW HC.
      destruct Hargs as (Ha0 & -> & ->).
      destruct Hh as (HRI & HWQ & HUI & HMO & HWB & HCP & HEA & HBND & HSZ).
      destruct Hx as (HBP & HTLS & Hb0 & HPRL).
      assert (HTr0 : 0 <= GzReadPW2.GZREAD_TICKS_W) by (unfold GzReadPW2.GZREAD_TICKS_W; lia).
      pose proof (rt_entryf m st d LB LBL ra sp tp fc lo B p g b len f Hpre Hrep HIH HLEN HLP HF Hb0 HBP HTLS HW HC)
        as HEN.
      assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
      assert (Ea1 : a1 = Z_to_bv 64 b) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
      assert (Ea2 : a2 = Z_to_bv 64 len) by (rewrite <- Ha2; symmetry; apply Z_to_bv_bv_unsigned).
      rewrite Ea0, Ea1, Ea2. clear Ea0 Ea1 Ea2.
       
      pose proof Hrep as HREP0. unfold GzReadP.rep, GzStateP.gzrep in HREP0.
      destruct HREP0 as (pa & ma & ia & oa & nx & sta & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & Hc & L1 & L2 & _).
      destruct (GzReadBridgeP.gz_cells_view m p g pa ma ia oa nx sta jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 Hc)
        as (HHD & _).
      unfold GzReadBridgeP.rd_head in HHD.
      pose proof Hpre as (DP & XP).
      destruct DP as (_ & _ & _ & _ & _ & SYSP & _).
      destruct SYSP as (_ & STK & _ & MI & _).
      destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & HAL0 & HT31 & _).
      pose proof HEN as HEN0. destruct HEN0 as (_ & E2 & _ & E4 & E5 & _).
      assert (HL31 : 0 < len < 2^31) by (unfold GzReadM.GZ_RD_LEN_MAX in HLEN; lia).
      pose proof Hd as (_ & SW & _).
       
      assert (RUN : GzRunFacts.gz_runL 8 8 ZHooksD.G0
                      (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                   (@GzReadFuel.rd_decomp strerr f) hk f sf f len g)
                      (gz_blks g) (GzReadRun.rrelW g)).
      { apply (GzReadRunW2Pf.gz_read_runW2 HDUL HDUS g f sf len);
          [unfold GzReadM.GZ_RD_LEN_MAX in HLEN; lia | exact (conj HRI HMO) | exact (conj HWB (conj HWQ HUI))]. }
      pose proof (rt_tickb _ _ d _ _ RUN SW HAL0 HT31) as TB.
      assert (EL : (len =? 0) = false) by (apply Z.eqb_neq; exact NL0).
      unfold GzReadM.gz_read_m in TB |- *. rewrite EL in TB |- *.
      destruct (Z.eq_dec (gz_skip g) 0) as [ES|NS].
      +  
        assert (EK : (gz_skip g =? 0) = true) by (apply Z.eqb_eq; exact ES).
        rewrite EK in TB |- *. rewrite ES in HHD.
        eapply implM_evt.
        { exact (GzReadSegTP.grd_noskipT p lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   ltac:(unfold GzReadSegP.GZ_STATE_SIZE; lia) len b _ _ _ _ _ _
                   ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                   STK ltac:(lia) ltac:(lia) HHD HL31 MI). }
        intros ms' (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x20 & x25 & x26 & x27
                    & t3' & t4' & t5' & t6' & m1 & Ems & FR1 & ST1 & _ & MU & WM & MI1).
        destruct (HPC GzRocDS.GZREAD_DEPTH_P GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g b len
                    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f Hpre HD112 MU WM HEN HTr0 MI1 ST1 HIH HPRL)
          as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13).
        eapply (GzReadComposeP.rc_after_main GzRocDS.GZREAD_DEPTH_P GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp gp tp
                  fc lo B p g b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f HEN P1 P2 P3 P4 P5 Hpre HD112 MU WM P9 P6
                  P10 P13 P8 ms').
        * exact (conj MI1 (conj ST1 (conj FR1 (conj Hrep (conj HIH (conj HRI (conj HWQ (conj HUI (conj HMO (conj HWB
                   (conj HCP (conj HEA (conj HBND (conj HSZ (conj Hd (proj1 HBP)))))))))))))))).
        * exact HLP.
        * exact TB.
        * exists F, ra', t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', x20, x25, x26, x27, t3', t4', t5', t6'.
          exact Ems.
      +  
        assert (EK : (gz_skip g =? 0) = false) by (apply Z.eqb_neq; exact NS).
        rewrite EK in TB |- *.
        assert (HSK : 0 < gz_skip g < 2^63).
        { destruct HRI as (_ & _ & _ & HHV & _ & _ & _ & HS0 & _).
          destruct HBND as ((_ & HL2) & HSUM). unfold GzBoundS.gz_sum, GzBoundS.GZ_BND in HSUM. lia. }
        eapply implM_evt.
        { exact (GzReadSegTP.grd_toskipT p lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   ltac:(unfold GzReadSegP.GZ_STATE_SIZE; lia) len b _ _ _ _ _ (gz_skip g) _
                   ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                   STK ltac:(lia) ltac:(lia) HHD HSK HL31 MI). }
        intros ms' (ra' & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & x20 & x21 & x22 & x23 & x24
                    & x25 & x26 & x27 & t3' & t4' & t5' & t6' & m1 & Ems & FR1 & ST1 & _ & MU & WM & MI1).
        destruct (HPC GzRocDS.GZREAD_DEPTH_P GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp gp tp fc lo B p g b len
                    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f Hpre HD112 MU WM HEN HTr0 MI1 ST1 HIH HPRL)
          as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13).
        eapply (GzReadComposeP.rc_after_skip GzRocDS.GZREAD_DEPTH_P GzReadPW2.GZREAD_TICKS_W m st d LB LBL ra sp gp tp
                  fc lo B p g b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m1 f HEN P1 P2 P3 P4 P5 Hpre HD112 MU WM P9 P6
                  P7 P10 P11 P12 P13 P8 sf ms').
        * exact (conj MI1 (conj ST1 (conj FR1 (conj Hrep (conj HIH (conj HRI (conj HWQ (conj HUI (conj HMO (conj HWB
                   (conj HCP (conj HEA (conj HBND (conj HSZ (conj Hd (proj1 HBP)))))))))))))))).
        * exact HLP.
        * lia.
        * exact HSF.
        * exists F, ra', t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', x20, x21, x22, x23, x24, x25, x26, x27,
                 t3', t4', t5', t6'.
          exact Ems.
        * exact TB.
  Qed.
End ReadTop.
