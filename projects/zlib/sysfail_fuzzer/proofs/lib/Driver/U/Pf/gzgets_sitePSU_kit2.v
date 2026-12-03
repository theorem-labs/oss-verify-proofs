(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzRunFacts GzRunS SysState GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCallP GzLocaleP GzStateP GzReadP GzReadPW2 ZliftSExitP ZliftSKitP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU SchedRepSU GzRepsC GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadRunPf GzReadCP0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_kit.
From LinuxProcessSemantics.Riscv Require Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation Lmap := gzgets_sitePSU_kit.Lmap.

 
Definition err_m (g : gzst) (err : Z) (msg : option (list Z)) : GH -> SMG gzst :=
  fun hk => GzErrorS.gz_error_h hk g err msg.

 
Definition rd_errs : list Z :=
  [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR].

 
Definition err_hpre (g : gzst) : Prop :=
  GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g /\ GzReadRun.gz_rdWB g
  /\ (gz_how g = COPY -> gz_avail_in g = 0).
Definition err_hfacts (g : gzst) : Prop := err_hpre g /\ GzReadRun.gz_msgok g /\ GzBoundS.gz_lowU g.

 
Definition err_same (g g' : gzst) : Prop :=
  gz_mode g' = gz_mode g /\ gz_have g' = gz_have g /\ gz_next g' = gz_next g /\ gz_pos g' = gz_pos g
  /\ gz_skip g' = gz_skip g /\ gz_how g' = gz_how g /\ gz_eof g' = gz_eof g /\ gz_past g' = gz_past g
  /\ gz_again g' = gz_again g /\ gz_avail_in g' = gz_avail_in g /\ gz_next_in g' = gz_next_in g
  /\ gz_in g' = gz_in g /\ gz_out g' = gz_out g /\ gz_strm g' = gz_strm g /\ gz_self g' = gz_self g
  /\ gz_fd g' = gz_fd g /\ gz_path g' = gz_path g /\ gz_path_blk g' = gz_path_blk g /\ gz_size g' = gz_size g
  /\ gz_want g' = gz_want g /\ gz_start g' = gz_start g /\ gz_direct g' = gz_direct g
  /\ GzBoundS.gz_sum g' = GzBoundS.gz_sum g.

 
Definition err_code (err : Z) (msg : option (list Z)) (g' : gzst) : Prop :=
  (msg = None -> gz_err g' = err /\ gz_msg g' = GzNoMsg) /\ (gz_err g' = err \/ gz_err g' = ZIface.Z_MEM_ERROR).

Lemma gzs_rd_errs_s32 : forall e, In e rd_errs -> gz_s32 e.
Proof.
  intros e H. unfold rd_errs in H. cbn [In] in H. unfold gz_s32.
  repeat (destruct H as [<-|H]; [vm_compute; split; [discriminate | reflexivity]|]). destruct H.
Qed.

Lemma gzs_rd_errs_calls : In ZIface.Z_OK rd_errs /\ In ZIface.Z_BUF_ERROR rd_errs.
Proof. split; [left; reflexivity | right; left; reflexivity]. Qed.

 
Lemma gzs_err_same : forall g err msg alloc, err_same g (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc. unfold err_same, GzBoundS.gz_sum, gz_error_m.
  destruct msg as [s|]; [destruct (err =? ZIface.Z_MEM_ERROR); [|destruct alloc]|];
    unfold gz_set_errmsg, gz_set_msg, gz_set_err; cbn; repeat split.
Qed.

Lemma gzs_err_code : forall g err msg alloc, err_code err msg (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc. unfold err_code, gz_error_m.
  destruct msg as [s|]; [destruct (err =? ZIface.Z_MEM_ERROR); [|destruct alloc]|];
    unfold gz_set_errmsg, gz_set_msg, gz_set_err; cbn.
  - split; [intros H; discriminate H | left; reflexivity].
  - split; [intros H; discriminate H | left; reflexivity].
  - split; [intros H; discriminate H | right; reflexivity].
  - split; [intros _; split; reflexivity | left; reflexivity].
Qed.

Lemma gzs_err_hpre : forall g err msg alloc, In err rd_errs -> err_hpre g ->
  err_hpre (gz_error_m g err msg alloc) /\ GzReadRun.gz_msgok (gz_error_m g err msg alloc)
  /\ (GzBoundS.gz_lowU g -> GzBoundS.gz_lowU (gz_error_m g err msg alloc)).
Proof.
  intros g err msg alloc ERR (RH & WQ & UI & WB & CP).
  pose proof (gzs_err_same g err msg alloc)
    as (_ & HV & _ & PS & SK & HW & _ & _ & _ & AV & _ & IN & _ & SM & _).
  split; [|split; [exact (GzReadRunPf.msgok_error_m g err msg alloc)|]].
  - split; [exact (GzReadFacts.rhinv_error_m g err msg alloc RH ERR)|].
    split; [unfold GzReadRun.gz_wq in *; rewrite SM; exact WQ|].
    split; [unfold GzReadRun.gz_ui in *; rewrite SM; exact UI|].
    split; [unfold GzReadRun.gz_rdWB in *; rewrite SM, IN; exact WB|].
    rewrite HW, AV. exact CP.
  - unfold GzBoundS.gz_lowU. rewrite SK, PS, HV. exact (fun H => H).
Qed.

 
Lemma gzs_err_fetch_hpre : forall g err msg alloc, In err rd_errs ->
  gzgets_sitePSU_kit.fetch_hpre g -> gzgets_sitePSU_kit.fetch_hpre (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc ERR ((RH & H0) & WQ & UI & MO & WB & CP & LO & SB).
  destruct (gzs_err_hpre g err msg alloc ERR (conj RH (conj WQ (conj UI (conj WB CP)))))
    as ((RH' & WQ' & UI' & WB' & CP') & MO' & LO').
  pose proof (gzs_err_same g err msg alloc) as (_ & HV & _).
  pose proof (gzs_err_same g err msg alloc) as SAME. unfold err_same in SAME.
  destruct SAME as (_ & _ & _ & _ & _ & HW & _ & _ & AG & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ & _ & _ & _ & SU).
  split; [split; [exact RH'| rewrite HV; exact H0]|].
  refine (conj WQ' (conj UI' (conj MO' (conj WB' (conj CP' (conj (LO' LO) _)))))).
  rewrite SU, SZ, HW, AG. exact SB.
Qed.

 
Lemma gzs_err_shape : forall garb g err msg gh g' gh',
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (g', gh') ->
  exists alloc, g' = gz_error_m g err msg alloc.
Proof.
  intros garb g err msg gh g' gh' E. exact (GzReadFacts.gz_error_h_shape _ _ g err msg gh g' gh' E).
Qed.

Lemma gzs_err_sys : forall garb g err msg gh g' gh',
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (g', gh') ->
  ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Proof.
  intros garb g err msg gh g' gh' E. unfold GzErrorS.gz_error_h in E.
  apply GzReadCP0.sbind_mret in E as (u & gh1 & E1 & E).
  assert (S1 : ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh).
  { unfold GzErrorS.gz_msg_free_h in E1. destruct (gz_msg_freed g) as [b|].
    - rewrite GzRunFacts.hooksS_free_eq, GzRunFacts.tramp_free_eq in E1. injection E1 as _ <-. reflexivity.
    - apply GzReadCP0.sret_mret in E1 as (_ & ->). reflexivity. }
  destruct msg as [s|].
  - destruct (err =? ZIface.Z_MEM_ERROR).
    + apply GzReadCP0.sret_mret in E as (_ & ->). exact S1.
    + apply GzReadCP0.sbind_mret in E as (r & gh2 & E2 & E). apply GzReadCP0.sret_mret in E as (_ & ->).
      rewrite <- S1. rewrite GzRunFacts.hooksS_malloc_eq in E2. unfold ZHooksS.tramp_alloc in E2. cbv beta zeta in E2.
      match type of E2 with context [if ?c then _ else _] => destruct c end; injection E2 as _ <-; reflexivity.
  - apply GzReadCP0.sret_mret in E as (_ & ->). exact S1.
Qed.

 
Lemma gzs_err_run_facts : forall garb g err msg gh g' gh',
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (g', gh') ->
  In err rd_errs -> err_hpre g ->
  (exists alloc, g' = gz_error_m g err msg alloc)
  /\ err_hpre g' /\ GzReadRun.gz_msgok g' /\ (GzBoundS.gz_lowU g -> GzBoundS.gz_lowU g')
  /\ err_same g g' /\ err_code err msg g' /\ ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Proof.
  intros garb g err msg gh g' gh' E ERR HP.
  pose proof (gzs_err_sys garb g err msg gh g' gh' E) as SY.
  destruct (gzs_err_shape garb g err msg gh g' gh' E) as [alloc ->].
  destruct (gzs_err_hpre g err msg alloc ERR HP) as (HP' & MO & LO).
  exact (conj (ex_intro _ alloc eq_refl) (conj HP' (conj MO (conj LO (conj (gzs_err_same g err msg alloc)
           (conj (gzs_err_code g err msg alloc) SY)))))).
Qed.

 
Lemma gzs_inh_app : forall (L : N -> option block) g LB LBL,
  GzStateP.gz_in_heap L g LBL -> GzStateP.gz_in_heap L g (LB ++ LBL).
Proof.
  intros L g LB LBL (ND & IN & ID). split; [exact ND|]. split; [|exact ID].
  intros b Hb. destruct (IN b Hb) as (k & Hk & Hin). exists k. split; [exact Hk| apply in_or_app; right; exact Hin].
Qed.

Section ErrStep.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable GZERROR_STACK_SU : Z.
  

  Hypothesis GZE : forall (F : actxSU) (LA : list block),
    @GzOpenSU.gz_error_spec_sU_stmtD rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU (GzCallConcU.gzc_str_outU F LA) GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      GzCallConcU.gzc_rclientU AddrUS.f_gz_error GzCallConcU.gzc_bmapU drC irC GZERROR_STACK_SU.
  Hypothesis GZED : 0 <= GZERROR_STACK_SU.

  

  Definition err_msg_pre (F : actxSU) (LA LBL : list block) (d : DS) (m : mem) (sp p : Z) (g : gzst)
      (msg : option (list Z)) (a2 : word) : Prop :=
    match msg with
    | None => bv_unsigned a2 = 0
    | Some s => GzOpenS.cstr psegsUS (ArmStmtSU.str_outSU F LA) m (bv_unsigned a2) s /\ 0 < bv_unsigned a2
                /\ Z.of_nat (length s) <= 40
                /\ exists slack : list byte, GzOpenS.msg_slack psegsUS m (bv_unsigned a2) s slack
                     /\ GzOpenS.kept_ro psegsUS AddrUS.d_fabsent SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr
                          ((ac_lb F ++ LA) ++ LBL) (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ GzOpenS.msg_avoids_x (Lmap d LBL) p g (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
    end.

   
  Definition err_post (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block) (sp p : Z) (g : gzst)
      (err : Z) (msg : option (list Z)) (n : Z) (g' : gzst) (d' : DS) (st' : PState) (m' : mem) (LBL' : list block)
      (fc' : bv 32) : Prop :=
    MemInvSUcNL hp F d' st' m' c LA LBL' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))
    /\ presSU F (winArmSU F) m m' /\ magree psegsUS (fun a => sp <= a) m m' /\ frm0 fc'
    /\ List.NoDup (map fst (d_blocks d')) /\ ids_ok (d_blocks d') (d_alloc_n d')
    /\ LibBlkMap.lbl_rel (d_blocks d') LBL'
    /\ GzArmCallSU.zlift_exitU d d' /\ ps_so st' = ps_so st
    /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + n
    /\ GzStateP.gzrep psegsUS drC irC m' (Lmap d' LBL') p g'
    /\ GzStateP.gz_in_heap (Lmap d' LBL') g' ((ac_lb F ++ LA) ++ LBL')
    /\ GzReadPW2.rd_f2s g' d'
    /\ GzCallP.gz_bkeep d d' LBL (GzOpenS.gz_error_x (Lmap d LBL) p g)
    /\ GzOpenS.gz_error_lookup_keep g d d'
    /\ GzCallP.gz_lkeep LibBlkMap.bmap d d' LBL LBL'
    /\ (exists alloc, g' = gz_error_m g err msg alloc)
    /\ err_hfacts g' /\ err_same g g' /\ err_code err msg g'
    /\ gzgets_sitePSU_kit.fetch_ids d d' g g'
    /\ GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
         GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
         (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL (GzOpenS.gz_error_x (Lmap d LBL) p g) (ac_lo F) m st' d' m'
         LBL' fc' (ac_ab F).

   
  Lemma gzs_rep_lowU : forall m L p g, GzStateP.gzrep psegsUS drC irC m L p g -> GzBoundS.gz_lowU g.
  Proof using Type.
    intros m L p g REP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & _ & _ & _ & _ & _ & _ & RG & _).
    unfold gz_ranges in RG. repeat match type of RG with _ /\ _ => destruct RG as [_ RG] end.
    exact (proj1 RG).
  Qed.

   
  Lemma gzs_inh_lbl : forall (d : DS) LBL g LB,
    GzStateP.gz_in_heap (Lmap d LBL) g LB -> GzStateP.gz_in_heap (Lmap d LBL) g LBL.
  Proof using Type.
    intros d LBL g LB (ND & IN & ID). split; [exact ND|]. split; [|exact ID].
    intros b Hb. destruct (IN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (LibBlkMap.bmap_In _ _ _ _ Hk)].
  Qed.

   
  Lemma gzs_err_xin : forall (d : DS) LBL p g m a,
    GzStateP.gzrep psegsUS drC irC m (Lmap d LBL) p g ->
    GzOpenS.gz_error_x (Lmap d LBL) p g a -> in_block LBL a.
  Proof using Type.
    intros d LBL p g m a REP H.
    destruct H as [Ha|[Ha|(b & _ & (b' & k & _ & Hk & Hr))]].
    1,2: destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & (k0 & K0 & A0 & S0) & _);
         exists k0; split; [exact (LibBlkMap.bmap_In _ _ _ _ K0) | lia].
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Hk) | exact Hr].
  Qed.

   
  Lemma gzs_error_call : forall {B : Type} (F : actxSU) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (sp p : Z) (g : gzst) (err : Z) (msg : option (list Z)) (k : gzst -> GH -> SMG B)
      (n1 : gzst -> Z) (N1 j1 : Z) (R1 : gzst -> list N -> Prop) (n2 j2 : Z) (own2 : gzst -> list N)
      (R2 : gzst -> B -> list N -> Prop) (Q : B * DS -> PState -> machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) -> ids_ok (d_blocks d) (d_alloc_n d) ->
    d_alloc_n d + N1 < 2^31 -> GzOpenS.GZERROR_TICKS <= N1 -> (forall a, 0 <= n1 a <= N1) ->
    ac_lo F + GZERROR_STACK_SU <= sp -> sp <= GzArmCallSU.gzarm_spU F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc -> GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
    0 <= p < 2^64 -> GzHandleSU.gz_ptrU p ->
    bv_signed a1 = err -> In err rd_errs -> err_msg_pre F LA LBL d m sp p g msg a2 ->
    GzStateP.gzrep psegsUS drC irC m (Lmap d LBL) p g ->
    GzStateP.gz_in_heap (Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    err_hpre g -> GzReadPW2.rd_f2s g d ->
    GzRunFacts.gz_runLd n1 j1 ZHooksD.G0 (err_m g err msg) (gz_blks g) R1 ->
    (forall a kept, R1 a kept -> forall b, In b (gz_blks a) -> In b kept) ->
    (forall a kept, R1 a kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
    (forall g' d' st' m' LBL' fc' (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
            (FR' : bvmap 5 word),
       err_post F d st m c LA LBL sp p g err msg (n1 g') g' d' st' m' LBL' fc' ->
       (forall r, bv_unsigned r <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get FR' r = LinuxProcessSemantics.Riscv.Sem.reg_get FR r) ->
       (exists kept, R1 g' kept) ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k g') d') st' Q
         (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsUS))) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (err_m g err msg hk) (fun a => k a hk)) d) st Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
  Proof using GZE GZED.
    intros B F d st m c LA LBL sp p g err msg k n1 N1 j1 R1 n2 j2 own2 R2 Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc AOK NL LBR NDB IDS ROOM NT NB DLO DHI SP16 RA FC LOC PR PTR
      A1 ERR MSG REP INH HPRE F2S RUN1d RINC RUN2 LF2 K.
    pose proof (GzRunFacts.gz_runL_of_runLd n1 N1 j1 ZHooksD.G0 (err_m g err msg) (gz_blks g) R1
                  (fun a => proj2 (NB a)) RUN1d) as RUN1.
    pose proof F2S as (F2 & SW & F2E).
    destruct (RUN1d (ZHooksS.gs0 d) SW) as (g' & gh' & es & E & LG & _ & _ & EV & TK & NTK & _ & _ & _ & HR1).
    pose proof NL as (_ & _ & WF0 & _).
    assert (T0 : 0 <= d_alloc_n d) by (pose proof (vw_alloc_n _ WF0); lia).
    assert (EV0 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] es) by exact EV.
    assert (RL : rev (ZHooksS.gs_log gh') = es).
    { rewrite LG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. reflexivity. }
    assert (TB : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31) by (pose proof (NB g'); lia).
    assert (EV1 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh'))) by (rewrite RL; exact EV0).
    assert (TB1 : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31) by (rewrite RL; exact TB).
    assert (IDL : forall y, In y (d_blocks d) -> Z.of_N (fst y) < d_alloc_n d)
      by (intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS) y Hy)).
    pose proof (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 (err_m g err msg) d g' gh' (gz_blks g)
                  E EV1 T0 TB1 NDB) as FL.
    pose proof (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 (err_m g err msg) d g' gh' (gz_blks g)
                  E EV1 T0 TB1 NDB IDL) as DL.
    destruct (gzs_err_run_facts ZHooksD.G0 g err msg (ZHooksS.gs0 d) g' gh' E ERR HPRE)
      as (SHP & HPRE' & MSG' & _ & SAME & CODE & SYS').
    cbn [ZHooksS.gs_sys ZHooksS.gs0] in SYS'.
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (err_m g err msg) k d N1 j1 n2 j2 (gz_blks g) R1
              own2 R2 st _ Q _ SW RUN1 RUN2 LF2).
    - eapply GzLiftSeqP.gzl_implM_leaves; [eapply GzLiftSeqP.gzl_implM_leaves|].
      2: exact FL.
      2: exact DL.
      refine (GzLiftSeqP.gzl_implM_leaves psegsUS _ (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (err_m g err msg)) d st
                _ _ _ _ (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 (err_m g err msg) d g' gh' E)).
      refine (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 (err_m g err msg) d g' gh' st _ _ E _).
      refine (GZE F LA ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st d (ac_lb F ++ LA) LBL p g err msg (ac_lo F) (ac_ab F)
                _ PTR A1 (gzs_rd_errs_s32 err ERR) MSG (GzReadM.gz_rhinv_path g (proj1 HPRE)) REP
                (gzs_inh_lbl d LBL g _ INH) _).
      + apply unsigned_lit. lia.
      + refine (gzgets_sitePSU_kit.gzs_call_pre_lbl hp F d st m c LA LBL sp GZERROR_STACK_SU GzOpenS.GZERROR_TICKS ra fc
                  AOK NL LBR IDS _ GZED DLO DHI SP16 _ RA FC LOC);
          [lia | unfold GzOpenS.GZERROR_TICKS, ARM_TICKS_MAX; lia].
    - intros g0 d1 s1' ms1 ((((POST & FA & ZX & TKD & SO') & LV) & FRSH) & DRP).
      cbn [fst snd] in FA, TKD, LV, FRSH, DRP. subst g0.
      destruct LV as (_ & _ & _ & _ & SY & SE).
      destruct POST as (F' & fc' & FPR & POST & LKP).
      cbv beta iota in POST.
      destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & LBL'
                        & -> & GPOST & BK & LK & REP' & INH').
      unfold GzOpenS.cpost in GPOST.
      pose proof GPOST as ((_ & _ & _ & _ & LRB' & _) & _).
      pose proof NL as (_ & _ & WF & _).
      assert (ALB : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + n1 g').
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF) as WA. pose proof (NB g') as NBa. clear - WA ROOM NTK NBa.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (ALN : 0 <= d_alloc_n d1 < 2^31) by (pose proof (vw_alloc_n _ WF); pose proof (NB g'); lia).
      assert (SPR : ac_lo F <= sp <= GzArmCallSU.gzarm_spU F) by lia.
      destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d d1 st s1' m m' c LA LBL LBL' _ sp fc'
                  AOK SPR NL GPOST (fun a Ha => gzs_err_xin d LBL p g m a REP Ha) ZX ALN SO')
        as (NL' & PRC & MAG & FRM'' & NDB'' & IDS'').
      assert (F2S' : GzReadPW2.rd_f2s g' d1).
      { pose proof SAME as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FD & _).
        unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2 in *. rewrite SY, SYS', FD.
        refine (conj F2 (conj SW _)).
        pose proof (GzRdErrno.error_ek ZHooksD.G0 g err msg (ZHooksS.gs0 d) g' gh' F2E E) as ER1.
        unfold GzRdErrno.erange in ER1. first [rewrite SE; exact ER1 | rewrite <- SE; exact ER1]. }
      assert (FIDS : gzgets_sitePSU_kit.fetch_ids d d1 g g').
      { split; [exact FRSH|]. split; [exact DRP|].
        intros b Hb. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (RINC _ _ HR1 b Hb)) as [Hb'|Hb'];
          [left; exact Hb'| right].
        exact (GzLiftSeqP.gzl_granted_ge es (d_alloc_n d) (gz_blks g) [] EV0 T0 TB b Hb'). }
      apply (K g' d1 s1' m' LBL' fc' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      3: { exists (GzRunS.gz_kept (gz_blks g) es). exact HR1. }
      2: { exact FPR. }
      unfold err_post.
      refine (conj NL' (conj PRC (conj MAG (conj FRM'' (conj NDB'' (conj IDS'' (conj LRB' (conj ZX (conj SO'
               (conj ALB (conj REP' (conj _ (conj F2S' (conj BK (conj LKP (conj LK (conj SHP
               (conj (conj HPRE' (conj MSG' (gzs_rep_lowU _ _ _ _ REP'))) (conj SAME (conj CODE (conj FIDS GPOST))))))))))))))))))))).
      exact (gzs_inh_app _ _ _ _ INH').
  Qed.
End ErrStep.
