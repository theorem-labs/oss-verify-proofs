(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc EquivShared.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP GzStateP GzInHeapS GzLocaleP GzCallP SchedRepS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadFuel GzGetsM GzReadM GzReadRun GzRdSFuel SysState LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC GzCallConcP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzReadRunL GzReadRunPf GzReadRunPd GzRunFacts GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzGetsDinv43S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW GzReadReadW GzReadP ZliftSRefileP ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzReadSzPf GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallBufP GzRefileMachBufP HStoreKitS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzGrowS GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_close.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import gzgets_siteP.    
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation INVW := GzReadSkipW.INVW.
#[local] Abbreviation psiL := GzReadRunL.gz_psiL.
#[local] Abbreviation PDL := GzReadRunPd.gz_fetch_runPdL.

 
Lemma gz_skip_runWd_f : forall g sf (f : nat), GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g ->
  GzRunFacts.gz_runLd (GzReadLoopDS.nsk psiL g) (psiL g + 1) ZHooksD.G0
    (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g)
    (gz_blks g) (GzReadRun.rrelI INVW g).
Proof.
  intros g sf f HR HW.
  exact (GzReadLoopDS.gz_skip_loop_runLd (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) f
           psiL INVW (GzReadSkipW.fetch_inst PDL f) GzReadSkipW.INVW_msgok GzReadSkipW.INVW_path
           GzReadSkipW.INVW_skip_have GzReadSkipW.psiL_skip_have GzReadSkipW.INVW_have_nonneg GzReadSkipW.INVW_eof
           GzReadSkipW.INVW_eof_err GzReadSkipW.psiL_ge0 GzReadSkipW.psiL_eofres GzReadSkipW.psiL_eof_err sf g (conj HR HW)).
Qed.


 
Lemma again_runL_f : forall g, INVW g ->
  GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) (gz_blks g)
    (fun g1 kept => Permutation (gz_blks g1) kept /\ INVW g1).
Proof.
  intros g HI.
  eapply GzRunFacts.gz_runL_weaken;
    [| | | apply GzErrorRun.gz_error_none_runL; [exact (GzReadSkipW.INVW_msgok g HI) | apply Permutation_refl]];
    [lia | lia |].
  intros g1 kept [P ->].
  split; [exact P | apply GzReadReadW.rdl_INVW_error; [exact HI | cbn; left; reflexivity]].
Qed.

 
Lemma gzgets_runW_f : forall g len sf (f : nat), gz_mode g = GZ_READ -> INVW g -> 0 <= len ->
  GzRunFacts.gz_runL GzGetsDinv43S.GZGETS_TICKS_S 8 ZHooksD.G0 (fun hk => GzGetsM.gzgets_m strerr (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f len g) (gz_blks g)
    (fun r kept => Permutation (gz_blks (snd r)) kept /\ INVW (snd r)).
Proof.
  intros g len sf f EM HI LN. unfold GzGetsDinv43S.GZGETS_TICKS_S, GzGetsM.gzgets_m.
  destruct (len <? 1) eqn:EL1.
  { apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]]. }
  apply Z.ltb_ge in EL1.
  assert (EM' : (gz_mode g =? GZ_READ) = true) by (apply Z.eqb_eq; exact EM). rewrite EM'. cbn [negb].
  destruct (negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
            && (gz_have g =? 0)).
  { apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]]. }
  eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
    (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ INVW g1); [lia | lia | lia | |].
  { destruct (negb (gz_again g =? 0)).
    - exact (again_runL_f g HI).
    - apply GzRunFacts.gz_runL_ret; [lia | lia | split; [apply Permutation_refl | exact HI]]. }
  intros g1 kept [P1 HI1]. cbv beta.
  pose proof (GzReadSkipW.psiL_range g1) as PR.
  assert (TAIL : forall g0 kept0 budget, Permutation (gz_blks g0) kept0 -> INVW g0 -> psiL g0 + 1 <= budget ->
    GzRunFacts.gz_runL budget budget ZHooksD.G0
      (fun hk => ZIface.sbind
         (if len - 1 =? 0 then ZIface.sret ([], g0)
          else GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                 (Z.to_nat (len - 1)) f (len - 1) [] g0)
         (fun '(bytes, g2) =>
            if (length bytes =? 0)%nat && (1 <? len) then ZIface.sret (None, g2) else ZIface.sret (Some (bytes ++ [0]), g2)))
      kept0 (fun r kept => Permutation (gz_blks (snd r)) kept /\ INVW (snd r))).
  { intros g0 kept0 budget P0 HI0 BU. pose proof (GzReadSkipW.psiL_range g0) as PR0.
    destruct (len - 1 =? 0) eqn:EZ.
    - eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
        (R1 := fun r k => r = ([], g0) /\ k = kept0);
        [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
      intros r kk [-> ->]. cbv beta iota.
      destruct (_ && _); apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P0 HI0) | lia | lia | exact (conj P0 HI0)].
    - apply Z.eqb_neq in EZ.
      eapply GzReadRunPf.gz_runL_bindN with (n1 := psiL g0 + 1) (j1 := psiL g0 + 1) (n2 := 0) (j2 := 0);
        [lia | lia | lia | |].
      + eapply GzRunFacts.gz_runL_perm;
          [exact P0 | intros a k k' Pk H; exact (GzReadLoopDS.rrelI_perm INVW g0 a k k' Pk H) |].
        apply (gzgets_siteP_runW.gzs43_loop_runW PDL); [lia | exact HI0].
      + intros [bytes g2] kept2 (HI2 & P2 & _). cbv beta iota.
        destruct (_ && _); apply GzRunFacts.gz_runL_ret; [lia | lia | exact (conj P2 HI2) | lia | lia | exact (conj P2 HI2)]. }
  destruct (negb (gz_skip g1 =? 0)) eqn:EK.
  - destruct HI1 as [HR1 HW1].
    apply (GzReadLoopDS.lpd_runL_repeak 8 (psiL g1 + 1 + 8)). apply GzReadReadW.rdl_runL_of_runLd.
    eapply (GzReadLoopDS.lpd_runLd_bindD (GzReadLoopDS.nsk psiL g1) (fun _ => 8) (psiL g1 + 1) 8);
      [lia | eapply GzRunFacts.gz_runLd_perm; [exact P1 | | exact (gz_skip_runWd_f g1 sf f HR1 HW1)] |].
    { intros a k k' Pk H. exact (GzReadLoopDS.rrelI_perm INVW g1 a k k' Pk H). }
    intros [rc0 g0] kept0 (HI0 & P0 & _). cbn [fst snd] in *. cbv beta iota.
    pose proof (GzReadSkipW.psiL_range g0) as PR0. pose proof (GzReadLoopDS.eofc_range g0) as EC0.
    destruct (rc0 =? -1) eqn:ER.
    + apply GzReadLoopDS.lpd_runLd_ret; [unfold GzReadLoopDS.nsk; cbn [fst]; rewrite ER; lia | lia |].
      exact (conj P0 HI0).
    + assert (NS : GzReadLoopDS.nsk psiL g1 (rc0, g0) = psiL g1 - psiL g0 + GzReadLoopDS.eofc g0)
        by (unfold GzReadLoopDS.nsk; cbn [fst snd]; rewrite ER; reflexivity).
      apply GzRunFacts.gz_runLd_of_runL.
      eapply GzRunFacts.gz_runL_weaken with (n := psiL g0 + 1) (j := psiL g0 + 1); [| | intros a k H; exact H |].
      * rewrite NS. lia.
      * lia.
      * apply TAIL; [exact P0 | exact HI0 | lia].
  - eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 8) (j2 := 8)
      (R1 := fun r k => r = (0, g1) /\ k = kept);
      [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
    intros r0 kept' [-> ->]. cbv beta iota.
    replace (0 =? -1) with false by reflexivity.
    apply TAIL; [exact P1 | exact HI1 | lia].
Qed.


Lemma ztinv_t_cl : forall (d : DS) s e, ZtInvU.ztinv d -> - 2 ^ 31 <= e < 2 ^ 31 ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) e)).
Proof. intros d s e H R. destruct d as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]; destruct d_t.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 R)))))))))))).
Qed.

 
Lemma cpf_nthN_set_or : forall {A} (l : list A) (i j : N) (v d : A),
  nthN j (set_nthN i l v) d = v \/ nthN j (set_nthN i l v) d = nthN j l d.
Proof.
  intros A l. induction l as [|x t IH]; intros i j v d; cbn [set_nthN nthN]; [right; reflexivity|].
  destruct (i =? 0)%N; cbn [nthN]; destruct (j =? 0)%N; auto.
Qed.

Section ClosePf.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Theorem gzs_close : gzgets_siteP_close.gzs_close_stmt librep hp.
  Proof using Type.
    unfold gzgets_siteP_close.gzs_close_stmt.
    intros LRF LRK LRR LRZ LRB LR_HP_NZ LR_HP_SOME F d st m c slot hnv g len io
      x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
      AOK MC DI AR SL EN RDG IO LENR STK FRM LOC FDF SW BU RU f sf HF HSF LA LBL NL LR HQ.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    pose proof AR as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    unfold GZGETS_STACK_S in STK.
    set (pv := nthN slot (pws c) 0) in *.
    pose proof NL as (V0 & REL0 & WF0 & CH0 & SCR0 & HP0 & BRK0 & AEF0 & SO0 & PAY0 & CFG0 & IB10 & IB20 & IB30 & ERR0
                      & UP0 & UR0 & SYS0 & SB0 & MEMI0 & ST0 & AUX0 & RU0).
    pose proof WF0 as WF00. destruct WF00 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL0 WH0 _ _ _ _].
    destruct (LRK m d (pws c) LA LBL LR) as (KE & KG & _).
    set (e := {| h_kind := DslZlibS.K_GZ; h_p := Some (DslZlibS.ZO_gz g); h_n := hnv |} : handle DslZlibS.zobj) in *.
    assert (HPG : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite EN; reflexivity).
    assert (EIN : In e (d_h d)) by (rewrite <- EN, nthN_nth; apply nth_In; rewrite WHL0; lia).
    pose proof (KG slot g SL HPG) as GHI. change (nthN slot (pws c) 0) with pv in GHI.
    pose proof GHI as (HREP & HHI & HIH).
    pose proof (LRB m d (pws c) LA LBL LR) as (PBK & LBR).
    pose proof (di_ids _ DI) as [IDLT ND].
    pose proof (vw_alloc_n _ WF0) as WA0.
     
    assert (RUN : exists j, GzRunFacts.gz_runL 8 j ZHooksD.G0
              (fun hk => GzGetsM.gzgets_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f)
                           hk sf f len g)
              (gz_blks g) (fun r kept => Permutation (gz_blks (snd r)) kept)).
    { destruct (Z.eq_dec (gz_mode g) GZ_READ) as [MR|MNR].
      - destruct (RDG MR) as (RH & WQ & UI & MSG & WB & _).
        exists 8. eapply GzRunFacts.gz_runL_weaken;
          [| | | exact (gzgets_runW_f g len sf f MR (conj (conj RH MSG) (conj WB (conj WQ UI))) ltac:(lia))];
          [unfold GzGetsDinv43S.GZGETS_TICKS_S; lia | lia |].
        intros a k [P _]. exact P.
      - exists 0. unfold GzGetsM.gzgets_m.
        rewrite (proj2 (Z.eqb_neq _ _) MNR). cbn [negb].
        destruct (len <? 1); apply GzRunFacts.gz_runL_ret; try lia; apply Permutation_refl. }
    destruct RUN as [j RUN].
    destruct (RUN (ZHooksS.gs0 d) SW) as (ga & gh1 & es & RR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
     
    assert (GRW : GzBoundS.gz_lowU (snd ga) /\ GzBoundS.gz_sum (snd ga) <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP).
    { pose proof RU as [LU0 _].
      destruct (Z.eq_dec (gz_mode g) GZ_READ) as [MR|MNR].
      - destruct (RDG MR) as (RH & WQ & UI & MSG & WB & _).
        pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP0) as NDH. rewrite !map_app in NDH.
        apply GzInHeapS.nodup_app_split in NDH as [_ NDH1]. apply GzInHeapS.nodup_app_split in NDH1 as [_ NDB].
        pose proof (GzInHeapS.gz_in_heap_slotS d (ac_lb F ++ LA) LBL slot g HPG ND PBK LBR NDB) as INH0.
        assert (ENT : GzGrowS.gz_entry g).
        { split; [| intros _; exact (conj WQ (conj UI WB))].
          split; [exact (proj1 (NoDup_ListNoDup _) (proj1 INH0))|]. split; [left; exact (conj MR RH)|]. split; [| exact MSG].
          intros S0. pose proof RH as (_ & _ & BUF & _).
          destruct BUF as [(_ & I0 & O0)|(SP0 & _)]; [exact (conj I0 O0) | lia]. }
        pose proof (GzGrowS_proof.gzgets_grow g f sf len (ZHooksS.gs0 d) ga gh1 ENT BU ltac:(lia) SW RR LU0) as [GL GS].
        split; [exact GL|]. unfold GzGrowS.GZ_B2, GzBoundS.GZ_STEP in *. lia.
      - unfold GzGetsM.gzgets_m in RR. rewrite (proj2 (Z.eqb_neq _ _) MNR) in RR. cbn [negb] in RR.
        assert (EGA : snd ga = g) by (destruct (len <? 1); cbn in RR; injection RR as E1 _; rewrite <- E1; reflexivity).
        rewrite EGA. split; [exact LU0 | unfold GzBoundS.GZ_STEP; lia]. }
    assert (GRU : GzBoundS.gz_runU (d_steps d) (snd ga)).
    { destruct RU as [_ SU]. destruct GRW as [GL GS]. split; [exact GL|].
      unfold GzBoundS.GZ_STEP in *. lia. }
    eapply implM_mono.
    { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd _ 8 j d slot g st);
        [ exact RUN | intros a kept PK; exact PK | exact SW | exact HPG | exact PBK | exact ND | exact IDLT | lia | lia |].
      eapply (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d ga gh1 st); [exact RR | exact HQ]. }
    cbv beta. intros [[out g'] d'] st' ms' ((HQ' & FA & ZX & TK & SOX & ZEx) & RF). cbn [fst snd] in FA, ZX, TK, SOX, RF, ZEx.
    destruct HQ' as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & io' & LBL'
                     & -> & FRM' & A0 & GPOST & LK & BMK & FPK & GREP' & GIH' & GRD' & GWR' & GM' & GS' & IO' & OUTF
                     & ZXa & SOa & TKa).
    subst ga.
    assert (SPR : ac_lo F <= ac_sp F - S_DS_FRAME <= GzArmCallP.gzarm_sp F)
      by (unfold GzArmCallP.gzarm_sp, GZGETS_STACK_S in *; lia).
    assert (TKR : 0 <= d_alloc_n d' < 2^31) by (first [solve [clear - TKa WA0; lia] | lia]).
    assert (XIN : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) pv g a \/ (S_SC_IO <= a < S_SC_IO + 32769)) ->
                    in_block LBL a \/ (S_SC_IO <= a < S_SC_IO + 32769)).
    { intros a [[Ha|(bx & k & _ & _ & Hk & Hr)]|Hb].
      - left. destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                          (k & Hk & HA & Hn) & _).
        exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| clear - Ha HA Hn; lia].
      - left. exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk)| exact Hr].
      - right. exact Hb. }
    destruct (@GzArmCallBufP.minv_of_gz_call_post_buf rc hp F d d' st st' m m' c LA LBL LBL' _ (ac_sp F - S_DS_FRAME) fc'
                32769 AOK SPR NL GPOST XIN ltac:(lia) (ex_intro _ io' IO') ZXa TKR SOa)
      as (NL5 & PRA5 & MAG5 & FC5 & ND5 & IDS5).
    set (HE6 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := hnv |} : handle DslZlibS.zobj).
    set (d6 := sd_h d' (set_nthN slot (d_h d') HE6)).
    pose proof RF as (Fr & nb & INC & DB & DH5 & PERM5 & ND5' & NBF).
    pose proof GPOST as (DP5 & XP5 & NDB5 & IDB5).
    pose proof DP5 as (MI5 & STK5 & RAUX5 & RH5 & LBR5 & RP5 & SYS5 & ERR5 & SCH5 & KL5).
    assert (NB5 : List.NoDup (map blk_id LBL')).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH5) as NDA. rewrite !map_app in NDA.
      exact (NoDup_app_remove_l _ _ NDA). }
    destruct (ZliftSRefileP.refile_lbl d d' Fr nb LBL LBL' DB LBR LBR5 ND NDB5 NB5 LK) as (NLB & ELBL & LRNL).
    assert (SELF : GzStateP.blk_is (LibBlkMap.bmap (d_blocks d) LBL) (GzStateS.gz_self g) pv 248).
    { destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        SB & _). exact SB. }
    destruct (@GzRefileMachBufP.refile_mach_buf rc hp F d d' st st' m m' c LA LBL LBL' (ac_sp F - S_DS_FRAME) fc' slot g g'
                8 32769 AOK SPR NL GPOST ltac:(lia) SL HPG SELF PBK ND LBR RF) as (M2 & M3).
    assert (HINV6 : GzStateP.gz_handle_inv psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m' (LibBlkMap.bmap (d_blocks d6) LBL') pv g').
    { change (d_blocks d6) with (d_blocks d').
      split; [exact GREP'|]. split.
      - intros MR.
        assert (MR0 : gz_mode g = GZ_READ) by (rewrite <- GM'; exact MR).
        pose proof (HHI MR0) as (RHg & _ & _ & _ & _ & SZg & EAg).
        destruct (GRD' MR) as (R1g & R2g & R3g & R4g & R5g).
         
        assert (LOOPSZ : forall (fu ff : nat) (left : Z) (acc : list Z) (g0 : gzst), GzReadSzPf.SZ0 g0 -> 0 < gz_want g0 ->
                  GzReadSzPf.pk (fun r => GzReadSzPf.szr g0 (snd r))
                    (GzGetsM.gzgets_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr ff)
                       (ZHooksS.hooksS ZHooksD.G0) fu ff left acc g0)).
        { clear. intros fu ff. induction fu as [|fu IH]; intros left acc g0 Z0 W; cbn [GzGetsM.gzgets_loop];
            [apply GzReadSzPf.pk_ret; GzReadSzPf.rcl|].
          repeat GzReadSzPf.stepRf.
          all: first [(eapply GzReadSzPf.pk_mono; [apply IH; GzReadSzPf.rcl | intros ? ?; GzReadSzPf.rcl]) | GzReadSzPf.rcl]. }
        assert (GSZ : forall (sf0 ff : nat) (len0 : Z) (g0 : gzst), GzReadSzPf.SZ0 g0 -> 0 < gz_want g0 ->
                  GzReadSzPf.pk (fun r => GzReadSzPf.szr g0 (snd r))
                    (GzGetsM.gzgets_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr ff)
                       (ZHooksS.hooksS ZHooksD.G0) sf0 ff len0 g0)).
        { clear - LOOPSZ. intros sf0 ff len0 g0 Z0 W. unfold GzGetsM.gzgets_m.
          destruct (len0 <? 1); [apply GzReadSzPf.pk_ret; GzReadSzPf.rcl|].
          destruct (negb (gz_mode g0 =? GZ_READ)); [apply GzReadSzPf.pk_ret; GzReadSzPf.rcl|].
          destruct (_ && _ && _ && _); [apply GzReadSzPf.pk_ret; GzReadSzPf.rcl|].
          eapply (GzReadSzPf.pk_bind (fun g1 => GzReadSzPf.szr g0 g1)).
          { destruct (negb (gz_again g0 =? 0)).
            - eapply GzReadSzPf.pk_mono; [apply GzReadSzPf.er_fr4 | intros g1 F1; GzReadSzPf.rcl].
            - apply GzReadSzPf.pk_ret. GzReadSzPf.rcl. }
          intros g1 S1.
          eapply (GzReadSzPf.pk_bind (fun r => GzReadSzPf.szr g0 (snd r))).
          { destruct (negb (gz_skip g1 =? 0)).
            - eapply GzReadSzPf.pk_mono; [apply GzReadSzPf.skip_sz; GzReadSzPf.rcl | intros r S2; GzReadSzPf.rcl].
            - apply GzReadSzPf.pk_ret. GzReadSzPf.rcl. }
          intros [rs g2] S2. cbv beta iota.
          destruct (rs =? -1); [apply GzReadSzPf.pk_ret; GzReadSzPf.rcl|].
          cbv zeta.
          eapply (GzReadSzPf.pk_bind (fun r => GzReadSzPf.szr g0 (snd r))).
          { destruct (len0 - 1 =? 0).
            - apply GzReadSzPf.pk_ret. GzReadSzPf.rcl.
            - eapply GzReadSzPf.pk_mono; [apply LOOPSZ; GzReadSzPf.rcl | intros r S3; GzReadSzPf.rcl]. }
          intros [bytes g3] S3. cbv beta iota.
          destruct (_ && _).
          - apply GzReadSzPf.pk_ret. GzReadSzPf.rcl.
          - apply GzReadSzPf.pk_ret. GzReadSzPf.rcl. }
        pose proof (GSZ sf f len g SZg (GzReadSzPf.rhinv_want g RHg) (ZHooksS.gs0 d) _ gh1 RR) as (SZgp & _).
         
        pose proof (GzEAKeepLoad.gzgets_m_ear GZ_READ strerr f (ZHooksS.hooksS ZHooksD.G0) sf f len g (ZHooksS.gs0 d) _ gh1
                      (fun _ => EAg) RR MR) as EAgp.
        exact (conj R1g (conj R2g (conj R3g (conj R4g (conj R5g (conj SZgp EAgp)))))).
      - intros MW. exact (GWR' MW). }
    pose proof (f_equal d_t ZXa) as DT5. pose proof (f_equal d_arena ZXa) as DA5. pose proof (f_equal d_h ZXa) as DHX.
    cbn in DT5, DA5, DHX.
    assert (EN' : nthN slot (d_h d) h_empty = e) by exact EN.
    assert (ZT6 : ZtInvU.ztinv d6).
    { pose proof (LRZ _ _ _ _ _ LR) as Z4.
      assert (ERx : - 2 ^ 31 <= DslZlibS.zt_errno (d_t d') < 2 ^ 31).
      { pose proof Z4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZRx).
        pose proof (GzRdErrno.gzgets_errno ZHooksD.G0 f sf f len g (ZHooksS.gs0 d) _ gh1 ZRx RR) as EKx.
        unfold GzRdErrno.erange in EKx. rewrite ZEx. exact EKx. }
      pose proof (ztinv_t_cl d (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d')) Z4 ERx) as Z4t.
      apply (HStoreKitS.ztinv_refile37 _ d6 slot HE6 Z4t).
      - unfold d6. cbn [d_t sd_h sd_t]. exact DT5.
      - unfold d6. cbn [d_h sd_h sd_t]. rewrite DHX. reflexivity.
      - intros z ds H. discriminate H.
      - intros z st0 H. discriminate H.
      - intros g0 Hp. unfold HE6 in Hp |- *. cbn [h_p h_n] in Hp |- *. injection Hp as Eg0. subst g0.
        rewrite GM'.
        pose proof Z4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
        destruct (ZSM e g EIN eq_refl) as [[MM NN]|[MM NN]]; [left | right]; (split; [exact MM | exact NN]). }
    assert (LR6 : librep m' d6 (pws c) LA LBL').
    { refine (LRR m m' d d6 (pws c) LA LBL LBL' slot g g' (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d')) Fr nb NLB
                LR SL HPG _ _ _ INC _ ELBL LRNL ND _ _ ZT6 HINV6 M2 M3).
      - unfold d6. cbn [d_h sd_h]. rewrite DHX, EN. reflexivity.
      - unfold d6. cbn [d_t sd_h]. exact DT5.
      - unfold d6. cbn [d_arena sd_h]. exact DA5.
      - exact DB.
      - exact NDB5.
      - unfold d6. cbn [d_h d_blocks sd_h]. rewrite DHX.
        unfold ZliftSRefileP.gz_refile_h in PERM5. rewrite EN in PERM5. exact PERM5. }
    pose proof NL5 as (V5 & REL5 & WF5 & _).
    pose proof WF5 as WF50. destruct WF50 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL5 WH5 _ _ _ _].
    assert (EIN5 : In e (d_h d')) by (rewrite DHX; exact EIN).
    assert (HSR5 : hs_rel hp (d_h d') (mv_h c)).
    { pose proof REL5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                          & _ & _ & H & _). exact H. }
    set (HS6 := set_nthN slot (d_h d') HE6).
    assert (HSR6 : hs_rel hp HS6 (mv_h c)).
    { unfold HS6. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE6 h_empty HSR5).
      intros [[k p] n] HR. rewrite <- nthN_nth, DHX, EN in HR. unfold HE6. cbn in HR |- *.
      destruct HR as (Hk & Hhp & Hp & Hn). pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
      split; [exact Hk|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
    assert (WF6 : vm_wf (sd_h d' HS6)).
    { apply HStoreKitS.vm_wf_sd_h37; [exact WF5 | unfold HS6; rewrite length_set_nthN; exact WHL5 |].
      unfold HS6. rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.LibInvD.Forall_set_nth; [exact WH5 |].
      pose proof (proj1 (Forall_forall _ _) WH5 e EIN5) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE6.
      cbn [h_kind h_n]. split; [exact W1 | exact W2]. }
    pose proof (f_equal d_steps ZXa) as DS5. cbn in DS5.
    cbn [snd] in GRU.
    assert (GZ6 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d' HS6)) h_empty) = Some (ZO_gz g0) ->
                  GzBoundS.gz_runU (d_steps (sd_h d' HS6)) g0).
    { intros i g0 Hi Hg. change (d_steps (sd_h d' HS6)) with (d_steps d'). rewrite DS5.
      change (d_h (sd_h d' HS6)) with HS6 in Hg. unfold HS6 in Hg.
      destruct (cpf_nthN_set_or (d_h d') slot i HE6 h_empty) as [E|E]; rewrite E in Hg.
      - unfold HE6 in Hg. cbn in Hg. injection Hg as Eg. subst. exact GRU.
      - rewrite DHX in Hg. exact (proj1 RU0 i g0 Hi Hg). }
    pose proof (HStoreKitS.minvnl_hstore37 hp F d' HS6 st' m' m' c LA LBL' _ [] AOK NL5 (munch_refl [] m')
                  (wmono_refl psegsS m') MI5 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL5 HSR6) WF6 GZ6) as NL6.
    change (sd_h d' HS6) with d6 in NL6.
    assert (MC6 : MemInvSc librep hp F d6 st' m' c)
      by (apply MemInvSc_NL; exists LA, LBL'; split; [exact NL6 | exact LR6]).
    do 15 eexists. exists FR', fc', m', io'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact A0|]. split; [exact MC6|].
    split; [exact PRA5|]. split; [exact IO'| exact OUTF].
  Qed.
End ClosePf.
