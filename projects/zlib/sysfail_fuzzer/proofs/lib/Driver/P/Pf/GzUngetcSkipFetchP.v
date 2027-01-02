(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst
  InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel
  GzReadRun GzReadRunL GzBoundS GzReadSkipNx GzRunFacts GzReadRunPd GzReadLfrS GzReadCP0 GzEAKeepLoad GzReadSzPf
  GzReadFuelSPf GzReadFetchPos.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP AddrPS GzLoopAccP GzDpostSeqP GzReadSkipW GzLoopTurnP GzFetchTurnP GzRclientLaws GzBmapLawsP GzGrantLaws.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadPW2C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP GzUngetcSkipS GzLiftSeqP GzWalkKitP GzUngetcSkipKitP GzUngetcErrP.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).

 
#[local] Ltac ret_rc E := apply GzReadCP0.sret_mret in E as (E & _); injection E as E _; subst; lia.

 
Lemma fetch_loop_rc : forall (f fuel : nat) (g : gzst) (gh : ZHooksS.zgS) (rc : Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
  GzReadM.gz_fetch_loop strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0
    fuel g gh = Prog.MRet ((rc, g1), gh1) ->
  rc = 0 \/ rc = -1.
Proof.
  intros f fuel. induction fuel as [|fu IH]; intros g gh rc g1 gh1 E; cbn [GzReadM.gz_fetch_loop] in E.
  { ret_rc E. }
  cbv zeta in E.
  destruct (gz_how g =? LOOK).
  - apply GzReadCP0.sbind_mret in E as ([rc0 g0] & gh0 & _ & E). cbv beta iota in E.
    destruct (rc0 =? -1); [ret_rc E|].
    destruct (gz_how g0 =? LOOK); [ret_rc E|].
    destruct ((gz_have g0 =? 0) && ((gz_eof g0 =? 0) || (0 <? gz_avail_in g0))); [exact (IH _ _ _ _ _ E) | ret_rc E].
  - destruct (gz_how g =? COPY).
    + destruct (gz_out g) as [[bo oo]|]; [| ret_rc E].
      apply GzReadCP0.sbind_mret in E as ([[rc0 bytes] g0] & gh0 & _ & E). cbv beta iota zeta in E.
      destruct (rc0 =? -1); ret_rc E.
    + destruct (gz_how g =? GZIP).
      * apply GzReadCP0.sbind_mret in E as ([[rc0 bytes] g0] & gh0 & _ & E). cbv beta iota in E.
        destruct (rc0 =? -1); [ret_rc E|].
        destruct ((gz_have g0 =? 0) && ((gz_eof g0 =? 0) || (0 <? gz_avail_in g0))); [exact (IH _ _ _ _ _ E) | ret_rc E].
      * apply GzReadCP0.sbind_mret in E as (g0 & gh0 & _ & E). ret_rc E.
Qed.

Lemma fetch_m_rc : forall (f fuel : nat) (g : gzst) (gh : ZHooksS.zgS) (rc : Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
  GzReadM.gz_fetch_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0
    fuel g gh = Prog.MRet ((rc, g1), gh1) ->
  rc = 0 \/ rc = -1.
Proof.
  intros f fuel g gh rc g1 gh1 E. unfold GzReadM.gz_fetch_m in E.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)); [ret_rc E | exact (fetch_loop_rc f fuel g gh rc g1 gh1 E)].
Qed.

 
Lemma gs_app_exit : forall (d2 : DS) (gh : ZHooksS.zgS) (l : list ZHooksD.zev),
  DState.d_alloc_n d2 = ZHooksS.gs_tick gh -> DState.d_sched32 d2 = ZHooksS.gs_sched32 gh ->
  DState.d_cfg d2 = ZHooksS.gs_cfg gh -> DslZlibS.zt_sys (DState.d_t d2) = ZHooksS.gs_sys gh ->
  DslZlibS.zt_errno (DState.d_t d2) = ZHooksS.gs_errno gh ->
  GzRunFacts.gs_app gh l = GzRunFacts.gs_app (ZHooksS.gs0 d2) (ZHooksS.gs_log gh ++ l).
Proof.
  intros d2 [t sc cf sy er lg] l A S C Y E. cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys
    ZHooksS.gs_errno ZHooksS.gs_log] in *.
  unfold GzRunFacts.gs_app, ZHooksS.gs_with, ZHooksS.gs0. cbn. rewrite A, S, C, Y, E. reflexivity.
Qed.

 
Lemma sp_unsigned : forall q, 0 <= q < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 (q - 32)) <= 2 ^ 47 ->
  bv_unsigned (Z_to_bv 64 (q - 32)) = q - 32.
Proof.
  intros q HQ H. rewrite Z_to_bv_unsigned in *. unfold bv_wrap, bv_modulus in *. change (Z.of_N 64) with 64 in *.
  destruct (Z_lt_le_dec q 32) as [L|L].
  - exfalso. rewrite <- (Z.mod_unique (q - 32) (2 ^ 64) (-1) (q - 32 + 2 ^ 64)) in H by lia. lia.
  - apply Z.mod_small. lia.
Qed.

Section UngetcSkipFetch.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_S GZERROR_STACK_S : Z.
  Variable rclientS : list block -> Z -> Z -> Prop.

  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                   prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                                    rauxv_okS).
  #[local] Abbreviation acc := (GzLoopAccP.acc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS).

   
  Hypothesis FETCH : @GzReadPW2C.gz_fetch_stmtPW2 rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep AddrPS.f_gz_fetch GZFETCH_DEPTH_S.
   
  Hypothesis TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis BKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis DISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis UNKEPT : GzGrantLaws.GZ_GRANT_UNKEPT RHEAP lbl_relS bmapS.
  Hypothesis NAMED : GzBmapLawsP.GZ_LBL_NAMED lbl_relS bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
   
  Hypothesis DEPTH0 : 0 <= GZFETCH_DEPTH_S.

   
  Hypothesis PRELRO : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis RPCLIENT : GzCallP.GZ_RPRES_CLIENT DPSImg.psegsS rpresS rclientS.
  Hypothesis TLSCLIENT : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis RHEAP_TLS : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis TSYS_BELOW : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.

   
  Lemma skip_nx_fetch : forall f n g gh, GzReadSkipNx.skip_nx f (S n) g gh -> gz_have g = 0 ->
    ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
    forall rc1 g1 gh1,
      GzReadM.gz_fetch_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0
        f g gh = Prog.MRet ((rc1, g1), gh1) ->
      ~ (rc1 = -1 /\ gz_have g1 = 0) -> gz_skip g1 <> 0 -> GzReadSkipNx.skip_nx f n g1 gh1.
  Proof using Type. intros f n g gh H. inversion H as [n0 g0 gh0 N0 C2 C3]; subst. exact C3. Qed.

  Lemma skip_fetch_turn : @GzUngetcSkipS.skip_fetch_turn_stmt rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S.
  Proof.
    intros f n' q lo B p tp LB LBL ra0 sv0 sv1 sv2 m0 d0 g0 st0 ra fc0 st d m LBL1 fc g
      gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F K
      LF CPRE0 REP0 HEAP0 HQ HPL HS1 CUR HV NE CONT.
    destruct CUR as (CORE & TK & SKP & (L0 & NX)).
    pose proof CORE as (ACC & REP & HEAP & INV & LOW & PSK & PSB & F2S & FRM & MI).
    pose proof F2S as (FB & SW & ER).
    pose proof INV as (RH & RW & MO & CP & EA & SZ & RG).
    pose proof (GzReadSkipW.psiL_range g) as PR.
    pose proof CPRE0 as (DP0 & XP0).
    pose proof XP0 as (TP0 & _ & _ & _ & BB0 & _ & _ & _ & _ & TK0 & _ & IDS0).
    pose proof DP0 as (_ & _ & _ & _ & SPB0 & _).
    set (raF := Z_to_bv 64 (AddrPS.f_gzungetc + 244)).
    set (sp := Z_to_bv 64 (q - 32)).
    assert (SPQ : bv_unsigned sp = q - 32) by (apply sp_unsigned; [exact HQ | clear - SPB0 BB0; lia]).
     
    assert (TKF : DState.d_alloc_n d + GzReadPW2.GZFETCH_TICKS_W < 2 ^ 31).
    { clear - TK TK0 PR. unfold GzReadPW2.GZFETCH_TICKS_W in *. lia. }
    assert (RAF : bv_unsigned raF mod 2 = 0) by (unfold raF; vm_compute; reflexivity).
    pose proof (@GzUngetcSkipKitP.skip_call_pre rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  rclientS bmapS gz_defrep gz_infrep GZFETCH_DEPTH_S GZERROR_STACK_S PRELRO RPCLIENT TLSCLIENT RHEAP_TLS
                  GZFETCH_DEPTH_S GzReadPW2.GZFETCH_TICKS_W m0 st0 d0 LB LBL ra raF sp tp fc0 lo B p g0 st d m LBL1 fc g
                  CPRE0 REP0 HEAP0 ACC (Z.le_max_l _ _) RAF TKF) as CPF.
    pose proof CPF as (DPF & XPF).
    pose proof DPF as (RHF & _ & NDF & _ & _ & (_ & _ & LODF & _) & _ & _ & ATF & _).
    pose proof XPF as (_ & _ & _ & _ & _ & _ & _ & _ & ANF & _ & _ & IDSF).
     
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
     
    pose proof (FETCH p g a1 a2 f LF) as HF.
    unfold GzReadPW2.rd_contractBKDH, GzReadPW2.rdo_contractBKDH in HF.
    pose proof (HF d st LB LBL1 m raF sp gp tp t0 t1 t2 s0 s1 s1 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 F fc lo B (conj HS1 (conj eq_refl eq_refl)) CPF REP HEAP HPF F2S I
                  (fun a H => False_ind _ H) (fun a H => False_ind _ H)) as H0.
    clear HF.
    pose proof (GzFetchTurnP.gf_leaves DPSImg.psegsS _ _ 5 _ _ d st _ _ RLD SW ANF
                  NB32 H0) as H1.
    pose proof (GzLiftSeqP.gzl_implM_leaves DPSImg.psegsS _
                  (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => GzReadM.gz_fetch_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr)
                                  (@GzReadFuel.rd_decomp strerr f) hk f g)) d st _ _ _ H1
                  (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d (rcE, gE) ghE EE)) as H2.
    pose proof (GzFetchTurnP.gf_leaves_blk DPSImg.psegsS _ _ 5 _ _ d st _ _ RLD SW ANF
                  NB31 NDF
                  ltac:(intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDSF) y Hy)) H2) as H3.
     
    refine (GzLiftSeqP.gzl_seq raw_malloc raw_free DPSImg.psegsS _ _ ZHooksD.G0 _
              (fun r hk => GzUngetcSkipS.skip_after f n' hk r) d 6 5 6 6 (gz_blks g) _ (fun a => gz_blks (snd a))
              (fun a1 => GzReadRun.rrelI GzReadSkipW.INVW (snd a1)) st _ K _ SW
              RL1 _ _ H3 _).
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
      intros [rcF g1] d2 st2 ms2 Q1H.
      destruct Q1H as (((QC & S2 & C2 & A2 & _) & (EA1 & ES2 & EC2 & ET2 & EY2 & EE2)) & FR & DR & (kept & (RK & GR))).
      cbn [fst snd] in *. injection EA1 as EA1 EG1. subst rcE gE.
      cbv beta iota in QC.
      destruct QC as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                      & EMS & CP2 & LK2 & HEAP2 & DP2 & (HP2 & MK2 & MO2 & RWB2)).
      cbn [fst snd] in *. subst ms2.
       
      destruct HP2 as ((REP1 & RH1) & WQ1 & UI1 & CP1). cbn [fst snd] in REP1, RH1, WQ1, UI1, CP1.
      destruct RK as ((I1 & PK & SELF) & PSI1). cbn [snd] in PK, SELF.
      pose proof CP2 as ((MI1 & _) & _).
       
      pose proof (fetch_m_rc f f g (ZHooksS.gs0 d) rcF g1 ghE EE) as RCF.
      pose proof (GzReadFetchPos.gz_fetch_m_pos ZHooksD.G0 f f g (ZHooksS.gs0 d) (rcF, g1) ghE EE) as Pq.
      pose proof (GzReadFuelSPf.gz_fetch_m_skip ZHooksD.G0 f f g (ZHooksS.gs0 d) (rcF, g1) ghE EE) as Sq.
      cbn [snd] in Pq, Sq.
      pose proof (GzEAKeepLoad.gz_fetch_m_ea strerr f hk0 f g (ZHooksS.gs0 d) (rcF, g1) ghE EA EE) as EA1.
      cbn [snd] in EA1.
      destruct (GzReadSzPf.fetch_sz ZHooksD.G0 f f g SZ (GzReadSzPf.rhinv_want g RH) (ZHooksS.gs0 d) (rcF, g1) ghE EE)
        as (SZ1 & _).
      assert (RG1 : gz_ranges g1).
      { pose proof REP1 as REP1'. unfold GzReadP.rep, GzStateP.gzrep in REP1'.
        destruct REP1' as (pa & ma & ia & oa & nx & stx & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                           & _ & _ & _ & _ & _ & _ & RG1 & _).
        exact RG1. }
      assert (INV1 : GzUngetcInvP.INV g1).
      { split; [exact RH1|]. split; [exact (conj RWB2 (conj WQ1 UI1))|]. split; [exact MO2|]. split; [exact CP1|].
        split; [exact EA1|]. split; [exact SZ1 | exact RG1]. }
      pose proof RH1 as (_ & _ & _ & HH1 & _).
      assert (LOW1 : GzBoundS.gz_lowU g1).
      { destruct LOW as (LS & LP). unfold GzBoundS.gz_lowU. rewrite HV in LP. rewrite Pq, Sq. clear - LS LP HH1. lia. }
       
      assert (FPB : forall a, GzStateP.gzfp (Lof d LBL1) p g a ->
                              GzCallP.gz_in_blks (LB ++ LBL1) a /\ a < bv_unsigned sp).
      { intros a Ha. split; [exact (GzUngetcErrP.ue_fp_in_blks gz_defrep gz_infrep m _ p g _ a REP HEAP Ha)|].
        destruct (@GzUngetcErrP.ue_fp_below rc RHEAP RHEAP_BELOW gz_defrep gz_infrep st _ m m _ p g a RHF REP HEAP Ha)
          as ((_ & LA) & _).
        clear - LA LODF ATF DEPTH0. lia. }
      pose proof (GzLoopTurnP.acc_turn DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
                    TRANS WEAKEN LIST NONCLIENT RCLIENT_HEAP BKEEP NODUP DISJ UNKEPT NAMED LOOKUP
                    sp tp LB LBL lo B p (fun _ => False) m0 d0 g0 st d m LBL1 fc g
                    (fun a => GzStateP.gzfp (Lof d LBL1) p g a \/ GzReadP.no_buf a) st2 d2 m' LBL' fc' g1 kept
                    ACC HEAP0 IDS0 CP2
                    (fun a H => match H with or_introl H1 => or_introl H1 | or_intror H2 => False_ind _ H2 end)
                    (fun a H => False_ind _ H) LK2 HEAP2 MK2 FPB FR DR PK GR SELF S2 C2 (proj1 A2)) as ACC1.
       
      pose proof (@GzUngetcSkipKitP.frame_kept rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    rclientS RPCLIENT RCLIENT_ABOVE RHEAP_BELOW SCHED_BELOW TSYS_BELOW GZFETCH_DEPTH_S
                    GzReadPW2.GZFETCH_TICKS_W m st d LB LBL1 raF sp tp fc lo B q _ st2 d2 m' LBL' fc' sv2 sv1 sv0 ra0
                    CPF SPQ DEPTH0 CP2
                    (fun a H => match H with or_introl H1 => proj1 (FPB a H1) | or_intror H2 => False_ind _ H2 end) FRM)
        as FRM1.
       
      assert (RETPC : ret_pc raF = raF) by (apply bv_eq; unfold raF; vm_compute; reflexivity).
      rewrite RETPC.
      apply (CONT rcF g1 st2 d2 m' LBL' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      unfold GzUngetcSkipS.fetch_post, GzUngetcSkipS.skip_core.
      pose proof (GzReadSkipW.psiL_range g1) as PR1.
      split.
      { split; [exact ACC1|]. split; [exact REP1|]. split; [exact HEAP2|]. split; [exact INV1|]. split; [exact LOW1|].
        split; [rewrite Pq, Sq; exact PSK|]. split; [rewrite Pq, Sq; exact PSB|]. split; [exact DP2|].
        split; [exact FRM1 | exact MI1]. }
      split; [exact RCF|].
      split; [clear - A2 TK PR PR1; destruct (GzReadRun.gz_exitR (rcF, g1)); lia|].
      intros NX1.
      assert (EX1 : GzReadRun.gz_exitR (rcF, g1) = false).
      { unfold GzReadRun.gz_exitR. cbn [fst snd]. destruct (rcF =? -1) eqn:R1; [|reflexivity].
        destruct (gz_have g1 =? 0) eqn:HZ1; [|reflexivity].
        exfalso. apply NX1. split; [apply Z.eqb_eq; exact R1 | apply Z.eqb_eq; exact HZ1]. }
      rewrite EX1 in A2. split; [clear - A2 TK PR PR1; lia|].
      intros SK1.
      pose proof (GzReadLfrS.gz_fetch_m_lfr_rd strerr f ZHooksD.G0 f g (ZHooksS.gs0 d) (rcF, g1) ghE EE L0) as EL.
      pose proof (skip_nx_fetch f n' g _ NX HV NE rcF g1 _ EL NX1 SK1) as NX2.
      exists (ZHooksS.gs_log ghE ++ L0).
      rewrite <- (gs_app_exit d2 ghE L0 ET2 ltac:(rewrite ES2, SE; reflexivity) ltac:(rewrite EC2, CE; reflexivity)
                    EY2 EE2).
      exact NX2.
  Qed.
End UngetcSkipFetch.
