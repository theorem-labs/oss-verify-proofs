(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) GzipFetchLayoutAU.required.


From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzReadRunL GzBoundS GzReadSkipNx GzRunFacts GzReadRunPd GzReadLfrS GzEAKeepLoad GzReadSzPf GzReadFuelSPf
  GzReadFetchPos LibBlkMapA LibBlkMapKeepA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcSkipS GzUngetcSkipFetchP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzReadSAUW2C GzStateAU GzFpKeepSAU
  GzLiftSeqA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzSkipWalkAU GzSkipInvAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzSkipLeavesAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).

 
Lemma sk_gs_app_exitA : forall (d2 : DSA) (gh : ZHooksS.zgS) (l : list ZHooksD.zev),
  DState.d_alloc_n d2 = ZHooksS.gs_tick gh -> DState.d_sched32 d2 = ZHooksS.gs_sched32 gh ->
  DState.d_cfg d2 = ZHooksS.gs_cfg gh -> DslZlibS.zt_sys (DState.d_t d2) = ZHooksS.gs_sys gh ->
  DslZlibS.zt_errno (DState.d_t d2) = ZHooksS.gs_errno gh ->
  GzRunFacts.gs_app gh l = GzRunFacts.gs_app (ZHooksS.gs0 d2) (ZHooksS.gs_log gh ++ l).
Proof.
  intros d2 [t sc cf sy er lg] l A S C Y E. cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys
    ZHooksS.gs_errno ZHooksS.gs_log] in *.
  unfold GzRunFacts.gs_app, ZHooksS.gs_with, ZHooksS.gs0. cbn. rewrite A, S, C, Y, E. reflexivity.
Qed.

 
Lemma sk_ret_pcA : forall r : Z, bv_unsigned (Z_to_bv 64 r) mod 2 = 0 -> ret_pc (Z_to_bv 64 r) = Z_to_bv 64 r.
Proof.
  intros r H. rewrite <- (Z_to_bv_bv_unsigned (Z_to_bv 64 r)).
  apply MState.ret_pc_even; [| exact H].
  pose proof (bv_unsigned_in_range _ (Z_to_bv 64 r)) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64 in R.
  exact R.
Qed.

Section SkipFetchPfA.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU : Z.
  Variable LOCPS : Z.
   
  Variable aclientS : list ablock -> Z -> Z -> Prop.

   
  Hypothesis errno_alignment : errno_addrA (wz RATPA) mod 4=0.
  Hypothesis FETCH : ltac:(with_layout (@GzReadSAUW2C.gz_fetch_stmtSAUW2K rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS LOCPS RESV gz_defrep
    gz_infrep GZFETCH_DEPTH_SAU)).
   
  Hypothesis FOLD : forall S, @sk_fold_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep
    GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS S.
  Hypothesis PRE : forall S, @sk_pre_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep
    GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS S.
   
  Hypothesis A_ABOVE : GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS.
  Hypothesis A_PTRND : GzFpKeepSAU.GZA_AHEAP_PTR_NODUP AHEAPS.
   
  Hypothesis DF0 : 0 < GZFETCH_DEPTH_SAU.
  Hypothesis DF8 : GZFETCH_DEPTH_SAU mod 8 = 0.

  Lemma sk_fetch_turnA : forall S, ltac:(with_layout (@sk_fetch_turn_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
    errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep
    GZFETCH_DEPTH_SAU GZERROR_DEPTH_SAU LOCPS S)).
  Proof.
    intros S f n' SP lo B p tp gp x1 x2 raC L RNG LB LBL FK fr layout m0 d0 g0 st0 fc0 st d m LBL1 fc RNG1 g
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F K HFU ENT CUR HV NE CONT.
    pose proof ENT as (PCS & EVF & EVE & FRS & CPRE0 & LP0 & APART & REP0 & HEAP0 & LIT & _).
    destruct CUR as (CORE & TK & SKP & (L0 & NX)).
    pose proof CORE as (POST1 & BK1 & LK1 & OK1 & OW1 & MK1 & SELF1 & NEW1 & SC1 & CF1 & AL1 & REP & HEAP & INV & LOW
                        & PSK & PSB & F2S & MID & BLK & GFP & LP).
    pose proof F2S as (FB & SW & ER).
    pose proof INV as (RH & RW & MO & CP & EA & SZ & RG).
    pose proof (GzReadSkipW.psiL_range g) as PR.
    pose proof CPRE0 as (DP0 & XP0).
    pose proof XP0 as (TP0 & _ & _ & _ & BB0 & _ & _ & AN0 & TK0 & _).
     
    assert (TKF : DState.d_alloc_n d + GzReadPW2.GZFETCH_TICKS_W < 2 ^ 31).
    { clear - TK TK0 PR. unfold GzReadPW2.GZFETCH_TICKS_W in *. lia. }
    pose proof (PRE S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m LBL1 fc RNG1 g
                  GZFETCH_DEPTH_SAU GzReadPW2.GZFETCH_TICKS_W (wz (ss_retf S)) ENT CORE
                  (conj DF0 (Z.le_max_l _ _)) EVF TKF) as CPF.
    pose proof CPF as (DPF & XPF).
    pose proof DPF as (AHF & LRF & NDF & _).
    pose proof XPF as (_ & _ & _ & _ & _ & _ & _ & ANF & _ & _ & IDSF & _).
     
    destruct RW as (RWB & WQ & UI).
    assert (HPF : GzReadM.gz_rinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_msgok g
                  /\ GzReadRun.gz_rdWB g /\ (gz_how g = COPY -> gz_avail_in g = 0)
                  /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
                  /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0)).
    { split; [exact (conj RH HV)|]. split; [exact WQ|]. split; [exact UI|]. split; [exact MO|]. split; [exact RWB|].
      split; [exact CP|]. split; [exact LOW|]. split; [| exact SZ].
      clear - PSB HV. unfold GzBoundS.gz_sum, GzBoundS.GZ_STEP, GzBoundS.GZ_BND in *. rewrite HV. lia. }
     
    assert (NEb : (negb (gz_eof g =? 0)) && (gz_avail_in g =? 0) = false).
    { destruct (gz_eof g =? 0) eqn:X; [reflexivity|]. destruct (gz_avail_in g =? 0) eqn:Y; [|reflexivity].
      exfalso. apply NE. split; [apply Z.eqb_neq; exact X | apply Z.eqb_eq; exact Y]. }
    pose proof (GzReadSkipW.fetch_inst GzReadRunPd.gz_fetch_runPdL f g (conj (conj RH MO) (conj RWB (conj WQ UI))) HV NEb)
      as RLD.
    assert (NB : forall r : Z * gzst,
                 (if GzReadRun.gz_exitR r then GzReadRunL.gz_psiL g else GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL (snd r))
                 <= GzReadRunL.gz_psiL g).
    { intros r. pose proof (GzReadSkipW.psiL_range (snd r)) as PRr. clear - PR PRr.
      destruct (GzReadRun.gz_exitR r); lia. }
    assert (NB31 : forall r : Z * gzst, DState.d_alloc_n d
                     + (if GzReadRun.gz_exitR r then GzReadRunL.gz_psiL g
                        else GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL (snd r)) < 2 ^ 31).
    { intros r. specialize (NB r). clear - NB TK TK0 PR. unfold GzReadPW2.GZFETCH_TICKS_W in *. lia. }
    assert (NB32 : forall r : Z * gzst, DState.d_alloc_n d
                     + (if GzReadRun.gz_exitR r then GzReadRunL.gz_psiL g
                        else GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL (snd r)) < 2 ^ 32).
    { intros r. specialize (NB31 r). clear - NB31. lia. }
    assert (NB6 : forall r : Z * gzst,
                  (if GzReadRun.gz_exitR r then GzReadRunL.gz_psiL g else GzReadRunL.gz_psiL g - GzReadRunL.gz_psiL (snd r))
                  <= 6).
    { intros r. specialize (NB r). clear - NB PR. lia. }
    pose proof (GzRunFacts.gz_runL_of_runLd _ 6 5 _ _ _ _ NB6 RLD) as RL1.
    destruct (RLD (ZHooksS.gs0 d) SW) as ([rcE gE] & ghE & esE & EE & _ & SE & CE & _).
     
    assert (UP : bv_unsigned (wz p) = p).
    { destruct BLK as (_ & _ & AM). change (Z_to_bv 64 p) with (Mem.wa p). apply Mem.wa_unsigned.
      unfold amem_rng, SHB, HIGHMEM_LO in AM. lia. }
    assert (positive:0<p).
    { pose proof REP as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
      destruct self as (ks & row & addr & size). pose proof HEAP as (_ & listed & _).
      destruct (listed (gz_self g) (or_introl eq_refl)) as (k & row' & member).
      rewrite row in row';injection row' as <-.
      pose proof (A_ABOVE L RNG1 _ _ m _ AHF (GzFpKeepSAU.in_gz_blocksA LB LBL1 FK ks member)) as high.
      change (AddrAUS.img_hi<=LibBlkMapA.ab3_addr ks) in high.
      assert (hi:0<AddrAUS.img_hi) by (apply Z.ltb_lt;vm_compute;reflexivity). clear -high addr hi;lia. }
    assert (errno:errno_addrA tp mod 4=0) by (rewrite TP0;exact errno_alignment).
    pose proof (FETCH p g a1 a2 f HFU) as HF.
    unfold GzReadSAUW2.rd_contractBKDHA, GzReadSAUW2.rdo_contractBKDHA in HF.
    pose proof (HF L RNG1 d st LB LBL1 FK m layout (wz (ss_retf S)) (wz (SP - ss_fs S)) gp tp t0 t1 t2
                  (r_s0 (ss_loop S p x1 x2)) (r_s1 (ss_loop S p x1 x2)) (wz p) a1 a2 a3 a4 a5 a6 a7
                  (r_s2 (ss_loop S p x1 x2)) (r_s3 (ss_loop S p x1 x2)) (r_s4 (ss_loop S p x1 x2))
                  (r_s5 (ss_loop S p x1 x2)) (r_s6 (ss_loop S p x1 x2)) (r_s7 (ss_loop S p x1 x2))
                  (r_s8 (ss_loop S p x1 x2)) (r_s9 (ss_loop S p x1 x2)) (r_s10 (ss_loop S p x1 x2))
                  (r_s11 (ss_loop S p x1 x2)) t3 t4 t5 t6 F fc lo B (conj UP (conj eq_refl eq_refl)) CPF REP HEAP (conj positive HPF)
                  F2S (conj errno LP) (fun a H => False_ind _ H) (fun a H => False_ind _ H)) as H0.
    clear HF.
     
    pose proof (GzSkipLeavesAU.sk_leavesA RESV RNG1 _ _ 5 _ _ d st _ _ RLD SW ANF NB32 H0) as H1.
    pose proof (GzSkipLeavesAU.implMDA_leavesA _ RNG1
                  (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0
                     (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr)
                                  (@GzReadFuel.rd_decomp strerr f) hk f g)) d st _ _ _ H1
                  (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD RESV) ModelA.afreeD _ ZHooksD.G0 _ d (rcE, gE) ghE EE))
      as H2.
    pose proof (GzSkipLeavesAU.sk_leaves_blkA RESV RNG1 _ _ 5 _ _ d st _ _ RLD SW ANF NB31 NDF
                  ltac:(intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDSF) y Hy)) H2) as H3.
     
    refine (GzLiftSeqA.gzl_seqA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ _ ZHooksD.G0
              (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                           hk f g)
              (fun r hk => GzUngetcSkipS.skip_after f n' hk r) d 6 5 6 6 (gz_blks g) _ (fun a => gz_blks (snd a))
              (fun a1 => GzReadRun.rrelI GzReadSkipW.INVW (snd a1)) st _ K _ SW RL1 _ _ H3 _).
    -  
      intros [rc1 g1] kept ((I1 & _ & _) & _). cbn [snd] in *. unfold GzUngetcSkipS.skip_after. cbv beta iota.
      pose proof (GzReadSkipW.psiL_range g1) as PR1.
      destruct ((rc1 =? -1) && (gz_have g1 =? 0)).
      { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [exact I1 | split; [apply Permutation_refl | reflexivity]]. }
      destruct (gz_skip g1 =? 0).
      { apply GzRunFacts.gz_runL_ret; [lia | lia |]. split; [exact I1 | split; [apply Permutation_refl | reflexivity]]. }
      eapply GzRunFacts.gz_runL_weaken; [| | | exact (GzReadLoopDS.gz_skip_loop_runL (@GzReadFuel.rd_look strerr)
                                                   (@GzReadFuel.rd_decomp strerr f) f GzReadRunL.gz_psiL GzReadSkipW.INVW
                                                   (GzReadSkipW.fetch_inst GzReadRunPd.gz_fetch_runPdL f)
                                                   GzReadSkipW.INVW_msgok GzReadSkipW.INVW_path GzReadSkipW.INVW_skip_have
                                                   GzReadSkipW.psiL_skip_have GzReadSkipW.psiL_nonneg GzReadSkipW.psiL_eofmsg
                                                   GzReadSkipW.INVW_have_nonneg GzReadSkipW.INVW_eof GzReadSkipW.INVW_eof_err
                                                   n' g1 I1)]; [lia | lia |].
      intros a k Hk. exact Hk.
    -  
      intros [rc1 g1]. unfold GzUngetcSkipS.skip_after. cbv beta iota.
      apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret|].
      apply GzRunFacts.gz_lfr_if; [apply GzRunFacts.gz_lfr_ret|].
      exact (GzReadLfrS.gz_skip_m_lfr_rd strerr f ZHooksD.G0 n' f g1).
    -  
      intros [rcF g1] d2 st2 RNG2 ms2 Q1H.
      destruct Q1H as (((QC & S2 & C2 & A2 & _) & (EA0 & ES2 & EC2 & ET2 & EY2 & EE2)) & FR & DR & (kept & (RK & GR))).
      cbn [fst snd] in *. injection EA0 as EA0 EG0. subst rcE gE.
      cbv beta iota in QC.
      destruct QC as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m'
                      & LBL' & EMS & CP2 & LK2 & HEAP2 & DP2 & (HP2 & MK2 & MO2 & RWB2)).
      cbn [fst snd] in *. subst ms2.
      destruct HP2 as ((REP1 & RH1) & WQ1 & UI1 & CP1). cbn [fst snd] in REP1, RH1, WQ1, UI1, CP1.
      destruct RK as ((I1 & PK & SELF) & PSI1). cbn [snd] in PK, SELF.
      pose proof (GzReadSkipW.psiL_range g1) as PR1.
       
      pose proof (GzUngetcSkipFetchP.fetch_m_rc f f g (ZHooksS.gs0 d) rcF g1 ghE EE) as RCF.
      pose proof (GzReadFetchPos.gz_fetch_m_pos ZHooksD.G0 f f g (ZHooksS.gs0 d) (rcF, g1) ghE EE) as Pq.
      pose proof (GzReadFuelSPf.gz_fetch_m_skip ZHooksD.G0 f f g (ZHooksS.gs0 d) (rcF, g1) ghE EE) as Sq.
      cbn [snd] in Pq, Sq.
      pose proof (GzEAKeepLoad.gz_fetch_m_ea strerr f hk0 f g (ZHooksS.gs0 d) (rcF, g1) ghE EA EE) as EA1.
      cbn [snd] in EA1.
      destruct (GzReadSzPf.fetch_sz ZHooksD.G0 f f g SZ (GzReadSzPf.rhinv_want g RH) (ZHooksS.gs0 d) (rcF, g1) ghE EE)
        as (SZ1 & _).
      assert (RG1 : gz_ranges g1).
      { pose proof REP1 as REP1'. unfold GzReadSAU.repA, GzStateAU.gzrepA in REP1'.
        destruct REP1' as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                           & _ & _ & _ & _ & _ & _ & RG1 & _).
        exact RG1. }
      assert (INV1 : GzUngetcInvP.INV g1).
      { split; [exact RH1|]. split; [exact (conj RWB2 (conj WQ1 UI1))|]. split; [exact MO2|]. split; [exact CP1|].
        split; [exact EA1|]. split; [exact SZ1 | exact RG1]. }
      pose proof RH1 as (_ & _ & _ & HH1 & _).
      assert (LOW1 : GzBoundS.gz_lowU g1).
      { destruct LOW as (LS & LPq). unfold GzBoundS.gz_lowU. rewrite HV in LPq. rewrite Pq, Sq. clear - LS LPq HH1. lia. }
       
      pose proof CP2 as ((_ & _ & _ & _ & _ & LR2 & _) & _).
      assert (BK : GzCallAU.gz_bkeepA d d2 LBL1
                     (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL1) p g)).
      { intros x e Lx. destruct (DR x e Lx) as [Kx | Ox]; [left; exact Kx|].
        destruct (LibBlkMapKeepA.lookup_bmapA _ _ x e LRF Lx) as (k1 & Mk1 & Pk1 & Sk1).
        destruct (in_dec N.eq_dec x (gz_blks g1)) as [I2 | N2].
        - left. pose proof (MK2 x Ox I2) as E2. rewrite Mk1 in E2.
          rewrite (LibBlkMapKeepA.bmapA_lookup _ _ x k1 LR2 E2), Pk1, Sk1. destruct e; reflexivity.
        - right. intros k Hk Pk a Ha.
          assert (NDL : List.NoDup (map (fun k0 : ablk3 => fst (fst k0)) LBL1)).
          { pose proof (A_PTRND _ _ _ _ _ _ _ AHF) as NDA. rewrite map_app in NDA.
            exact (List.NoDup_app_remove_l _ _ NDA). }
          assert (Ek : k = k1).
          { apply (LibBlkMapKeepA.NoDup_map_eq_inA _ (fun k0 : ablk3 => fst (fst k0)) LBL1 k k1 NDL Hk
                     (LibBlkMapA.bmapA_In _ _ _ _ Mk1)).
            cbv beta. rewrite Pk, Pk1. reflexivity. }
          subst k. right. exists x, k1. split; [exact Ox|]. split; [| split; [exact Mk1 | exact Ha]].
          intros Ex. apply N2. rewrite Ex, <- SELF. unfold gz_blks. left. reflexivity. }
      assert (OLD : sk_oldkeepA d d2).
      { intros x e Hx L2. destruct (FR x e L2) as [L1 | Hge]; [exact L1 | lia]. }
      assert (OWN : sk_ownkeepA (gz_blks g) d d2).
      { intros x e Nx L1. destruct (DR x e L1) as [L2 | Ix]; [exact L2 | contradiction]. }
      assert (NEW : forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
      { intros b Hb. apply GR. exact (Permutation_in _ PK Hb). }
      assert (AL2 : DState.d_alloc_n d2 < 2 ^ 31).
      { clear - A2 TK TK0 PR PR1 AL1. unfold GzReadPW2.GZFETCH_TICKS_W in *.
        destruct (GzReadRun.gz_exitR (rcF, g1)); lia. }
       
      pose proof (FOLD S SP tp L RNG LB LBL FK lo B p fr m0 d0 g0 st0 raC fc0 st d m LBL1 fc RNG1 g
                    GZFETCH_DEPTH_SAU
                    (fun a => GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) LBL1) p g a \/ GzReadP.no_buf a)
                    st2 d2 m' LBL' fc' RNG2 g1 ENT CORE DF0 (Z.le_max_l _ _) DF8
                    (fun a H => match H with or_introl H1 => H1 | or_intror H2 => False_ind _ H2 end)
                    CP2 BK LK2 OLD OWN MK2 SELF NEW S2 C2 (proj1 A2) AL2 REP1 HEAP2 INV1 LOW1
                    ltac:(rewrite Pq, Sq; exact PSK) ltac:(rewrite Pq, Sq; exact PSB) DP2) as CORE2.
       
      rewrite (sk_ret_pcA (ss_retf S) EVF).
      apply (CONT rcF g1 st2 d2 m' LBL' fc' RNG2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      unfold sk_fetch_postA.
      split; [exact CORE2|].
      split; [exact RCF|].
      split; [rewrite Sq; exact SKP|].
      split; [clear - A2 TK PR PR1; destruct (GzReadRun.gz_exitR (rcF, g1)); lia|].
      intros NX1.
      assert (EX1 : GzReadRun.gz_exitR (rcF, g1) = false).
      { unfold GzReadRun.gz_exitR. cbn [fst snd]. destruct (rcF =? -1) eqn:R1; [|reflexivity].
        destruct (gz_have g1 =? 0) eqn:HZ1; [|reflexivity].
        exfalso. apply NX1. split; [apply Z.eqb_eq; exact R1 | apply Z.eqb_eq; exact HZ1]. }
      rewrite EX1 in A2. split; [clear - A2 TK PR PR1; lia|].
      intros SK1.
      pose proof (GzReadLfrS.gz_fetch_m_lfr_rd strerr f ZHooksD.G0 f g (ZHooksS.gs0 d) (rcF, g1) ghE EE L0) as EL.
      pose proof (GzUngetcSkipFetchP.skip_nx_fetch f n' g _ NX HV NE rcF g1 _ EL NX1 SK1) as NX2.
      exists (ZHooksS.gs_log ghE ++ L0).
      rewrite <- (sk_gs_app_exitA d2 ghE L0 ET2 ltac:(rewrite ES2, SE; reflexivity) ltac:(rewrite EC2, CE; reflexivity)
                    EY2 EE2).
      exact NX2.
  Qed.
End SkipFetchPfA.
