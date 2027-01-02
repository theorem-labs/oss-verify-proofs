(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap GzReadRun GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzLocaleP GzCallP GzReadP GzDpostSeqP GzLoopAccP GzLoopNewP GzBmapLawsInstP TrampSysStmt GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzCallConcU RMalloc_ifaceP GzReadFrameHU SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzGrantInst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPresNC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU gzgets_sitePSU_facts gzgets_sitePSU_kit gzgets_sitePSU_loop gzgets_sitePSU_kit2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
#[local] Abbreviation CPOST := (GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
  GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
  GzCallConcU.gzc_rauxv_okU).
#[local] Abbreviation ACC := (GzLoopAccP.acc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
  GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
  GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_bmapU).

 
 
 
Lemma ag_zx_refl : forall d : DS, GzArmCallSU.zlift_exitU d d.
Proof.
  intros d. unfold GzArmCallSU.zlift_exitU. destruct d. cbn.
  match goal with |- context [DslZlibS.zt_set_errno (DslZlibS.zt_set_sys ?t _) _] => destruct t end.
  reflexivity.
Qed.

Lemma ag_zx_trans : forall a b c : DS, GzArmCallSU.zlift_exitU a b -> GzArmCallSU.zlift_exitU b c ->
  GzArmCallSU.zlift_exitU a c.
Proof.
  unfold GzArmCallSU.zlift_exitU. intros a b c E1 E2. rewrite E2 at 1. rewrite E1. reflexivity.
Qed.

Lemma ag_wa_bv : forall x : word, wa (bv_unsigned x) = x.
Proof. exact GzReadFrameHU.grfh_wa_bv. Qed.

 
Lemma ag_minv_store : forall (m m' : mem) (A n lo hi : Z),
  mem_inv psegsUS m -> wr_at psegsUS m A n -> Frame.munch [(lo, hi)] m m' -> A <= lo -> hi <= A + n ->
  mem_inv psegsUS m'.
Proof.
  intros m m' A n lo hi MI (W0 & W1 & WR) MU HL HH x b Hx.
  pose proof (bv_unsigned_in_range 64 x) as XR.
  destruct (Z_lt_le_dec (bv_unsigned x) lo) as [L|L];
    [| destruct (Z_lt_le_dec (bv_unsigned x) hi) as [U|U]].
  - rewrite (MU x) in Hx by (cbn [Frame.outside]; split; [lia| exact I]). exact (MI x b Hx).
  - pose proof (WR (bv_unsigned x - A) ltac:(lia)) as Wv.
    replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in Wv by lia. rewrite ag_wa_bv in Wv.
    destruct (m x) as [b0|] eqn:Ex.
    + exact (MI x b0 Ex).
    + exact (Mem.wview_not_ro psegsUS m x Wv Ex).
  - rewrite (MU x) in Hx by (cbn [Frame.outside]; split; [lia| exact I]). exact (MI x b Hx).
Qed.

 
Lemma ag_fp_blk : forall (m : mem) (L : N -> option block) (q : Z) (g : gzst) (LBf : list block),
  GzStateP.gzrep psegsUS drC irC m L q g -> GzStateP.gz_in_heap L g LBf ->
  forall a, GzStateP.gzfp L q g a -> exists k, In k LBf /\ blk_addr k <= a < blk_addr k + blk_size k.
Proof.
  intros m L q g LBf REP (_ & INB & _) a [Ha|(b & k & Hb & _ & Lk & Hr)].
  - destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (k0 & Lk0 & Ak0 & Sk0) & _).
    assert (IS : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
    destruct (INB _ IS) as (k & Lk & Ik). rewrite Lk0 in Lk. injection Lk as <-.
    exists k0. split; [exact Ik| lia].
  - destruct (INB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
    exists k. exact (conj Ik' Hr).
Qed.

 
Lemma ag_errx : forall (L : N -> option block) (q : Z) (g : gzst) (a : Z), NoDup (gz_blks g) ->
  GzOpenS.gz_error_x L q g a -> GzStateP.gzfp L q g a.
Proof.
  intros L q g a ND [H|[H|(b & Fb & (b' & k & [Eb|[]] & Lk & Hr))]]; [left; lia| left; lia|].
  subst b'. unfold gz_msg_freed in Fb. destruct (gz_msg g) as [|bm s] eqn:Em; [discriminate Fb|].
  match type of Fb with context [if ?c then _ else _] => destruct c end; [discriminate Fb|].
  injection Fb as Fb. subst bm.
  assert (Eb : gz_blks g = gz_self g :: GzStateP.gz_owned g) by reflexivity.
  pose proof (GzStateP.in_owned_msg g b s Em) as Io.
  rewrite Eb in ND. apply NoDup_ListNoDup in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
  right. exists b, k. split; [rewrite Eb; right; exact Io|].
  split; [intros E; apply NI; rewrite <- E; exact Io|]. split; [exact Lk| exact Hr].
Qed.

Section Generic.
  Context {rc : runConstT}.
   
  Lemma ag_mk_fresh : forall (d d' : DS) (LBL LBL' : list block) (g g' : gzst) (st' : PState) (m' : mem)
      (LB LBf LBf' : list block),
    LibBlkMap.lbl_rel (d_blocks d) LBL -> LibBlkMap.lbl_rel (d_blocks d') LBL' -> ids_ok (d_blocks d) (d_alloc_n d) ->
    RHEAP st' (LB ++ LBL') m' ->
    GzStateP.gz_in_heap (LibBlkMap.bmap (d_blocks d) LBL) g LBf ->
    GzStateP.gz_in_heap (LibBlkMap.bmap (d_blocks d') LBL') g' LBf' ->
    GzCallP.gz_lkeep LibBlkMap.bmap d d' LBL LBL' ->
    (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (d_blocks d') = Some e ->
       ZHooksD.blk_lookup x (d_blocks d) = Some e \/ d_alloc_n d <= Z.of_N x) ->
    forall b0, In b0 (gz_blks g) -> In b0 (gz_blks g') ->
      LibBlkMap.bmap (d_blocks d') LBL' b0 = LibBlkMap.bmap (d_blocks d) LBL b0.
  Proof using Type.
    intros d d' LBL LBL' g g' st' m' LB LBf LBf' LBR LBR' IDS RH' (_ & INB & _) (_ & INB' & _) LK FRS b0 I0 I1.
    destruct (INB b0 I0) as (k & Lk & _). destruct (INB' b0 I1) as (k' & Lk' & _).
    pose proof (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LBR Lk) as E0.
    pose proof (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LBR' Lk') as E1.
    assert (LT : Z.of_N b0 < d_alloc_n d)
      by exact (proj1 (Forall_forall _ _) (proj1 IDS) _ (GzLiftSeqP.gzl_lookup_in _ _ _ E0)).
    assert (EQ : ZHooksD.blk_lookup b0 (d_blocks d') = ZHooksD.blk_lookup b0 (d_blocks d)).
    { destruct (FRS b0 _ E1) as [H|H]; [rewrite E1, H; reflexivity| lia]. }
    pose proof (LK b0 _ k E0 (eq_trans EQ E0) Lk) as IK.
    pose proof (GzBmapLawsInstP.rheap_nodup_U st' _ m' RH') as ND. rewrite map_app in ND.
    rewrite Lk. exact (GzCallConcU.gzc_bmap_keepU _ _ _ _ b0 k LBR LBR' (NoDup_app_remove_l _ _ ND) Lk EQ IK).
  Qed.
   
  Lemma ag_W_apart : forall (s : PState) (LBf : list block) (m : mem) (a : Z),
    RHEAP s LBf m -> (exists k, In k LBf /\ blk_addr k <= a < blk_addr k + blk_size k) ->
    ~ (SU_SC_IO <= a < SU_SC_IO + 32769).
  Proof using Type.
    intros s LBf m a RH (k & Ik & Hr) Hw.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof s LBf m k RH Ik) as (R1 & _ & R3 & R4 & R5).
    pose proof (@ATOP_hi rc) as AH. unfold SU_SC_IO in Hw. lia.
  Qed.

   
  Lemma ag_dpost_parts : forall (D : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (sp tp : word) (lo B : Z),
    GzCallP.gz_dpre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU D m st d LB LBL sp tp lo B ->
    forall (LBL0 : list block) (X : Z -> Prop) (m0 : mem) (fc : bv 32),
    GzCallConcU.gzc_rpresU (LB ++ LBL0) (bv_unsigned sp)
      (fun a => X a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a) m0 m ->
    (forall k, In k LBL0 -> In k LBL \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    frm0 fc -> GzCallP.gz_ids_ok (d_blocks d) (d_alloc_n d) ->
    CPOST sp tp LB LBL0 X lo m0 st d m LBL fc B.
  Proof using Type.
    intros D m st d LB LBL sp tp lo B (RH & LR & ND & AUX & _ & (SYC & STK & _ & MI & _ & _) & (ER & _ & _) & SCH & _ & BRK)
      LBL0 X m0 fc RP DR FC IDS.
    exact (conj (conj MI (conj STK (conj AUX (conj RH (conj LR (conj RP (conj SYC (conj ER (conj SCH DR)))))))))
                (conj (conj FC BRK) (conj ND IDS))).
  Qed.
End Generic.

 
 
 
Section Agg.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables (F : actxSU) (c : vmc) (LA : list block) (p : Z).
   
  Variables (d0 : DS) (st0 : PState) (m0 : mem) (LBL0 : list block) (g0 : gzst).
  Hypothesis AOK : suactx_ok F.
  Hypothesis IOMINV : gzgets_sitePSU_facts.io_minv_stmt hp.
  Hypothesis IOREP : gzgets_sitePSU_facts.io_rep_stmt hp.
  Hypothesis STMINV : gzgets_sitePSU_facts.state_minv_stmt hp.

  #[local] Abbreviation SPD := (ac_sp F - SU_DS_FRAME).
  #[local] Abbreviation SP := (ac_sp F - SU_DS_FRAME + -96).
  #[local] Abbreviation LB := (ac_lb F ++ LA).
  #[local] Abbreviation W := (fun a : Z => SU_SC_IO <= a < SU_SC_IO + 32769).
  #[local] Abbreviation X0 := (fun a : Z => GzStateP.gzfp (LibBlkMap.bmap (d_blocks d0) LBL0) p g0 a
                                            \/ (SU_SC_IO <= a < SU_SC_IO + 32769)).
  #[local] Abbreviation XS := (fun a : Z => GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU (wz RATP) a).

  Definition gzs_AG (d : DS) (st : PState) (m : mem) (LBL : list block) (g : gzst) : Prop :=
    (exists fc1 : bv 32, ACC (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st d m LBL fc1 g)
    /\ MemInvSUcNL hp F d st m c LA LBL (wz (DslZlibS.zt_errno (d_t d)))
    /\ GzStateP.gzrep psegsUS drC irC m (LibBlkMap.bmap (d_blocks d) LBL) p g
    /\ GzStateP.gz_in_heap (LibBlkMap.bmap (d_blocks d) LBL) g (LB ++ LBL)
    /\ GzArmCallSU.zlift_exitU d0 d /\ ps_so st = ps_so st0 /\ gz_self g = gz_self g0 /\ gz_mode g0 = GZ_READ
    /\ (forall k, In k (LB ++ LBL0) -> blk_addr k + blk_size k <= ATOP)
    /\ (forall b, In b (gz_blks g0) -> Z.of_N b < d_alloc_n d0)
    /\ (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (d_blocks d0) = Some e -> Z.of_N x < d_alloc_n d0).

   
   
   
  Lemma ag_spd : 2^40 <= SPD < 2^47 /\ ATOP <= ac_lo F /\ ac_lo F + 96 <= SP.
  Proof using AOK.
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in *. lia.
  Qed.

  Lemma ag_dpre : forall d st m LBL,
    MemInvSUcNL hp F d st m c LA LBL (wz (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> ids_ok (d_blocks d) (d_alloc_n d) ->
    GzCallP.gz_dpre GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
      GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU 96 m st d LB LBL (wz SPD) (wz RATP) (ac_lo F) (ac_ab F).
  Proof using AOK.
    intros d st m LBL MI LBR IDS.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & RU).
    destruct AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in *.
    destruct (Frame.stk_split psegsUS m (ac_lo F) (ac_sp F - 352) (ac_sp F) ST ltac:(lia)) as [STL _].
    assert (RT : 0 <= RATP < 2^64) by (unfold RATP; lia).
    unfold GzCallP.gz_dpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
    rewrite !(unsigned_lit (ac_sp F - 352)) by lia. rewrite !(unsigned_lit RATP) by exact RT.
    replace (RATP + -164) with RERRNO by (unfold RATP, RERRNO; lia).
    split; [rewrite <- app_assoc; exact HP|].
    split; [exact LBR|].
    split; [exact (proj2 IDS)|].
    split; [exact AUX|].
    split; [lia|].
    split; [split; [exact SYSC| split; [exact STL| split; [lia| split; [exact MEMI| split; [left; lia| unfold RATP; lia]]]]]|].
    split; [split; [exact ERR| split; unfold RERRNO; lia]|].
    split; [unfold SchedRepSU.sched_repSU; exact AEF|].
    split; [exact ALO| exact BRK].
  Qed.

   
  Lemma ag_cpost : forall d st m LBL fc,
    MemInvSUcNL hp F d st m c LA LBL (wz (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> ids_ok (d_blocks d) (d_alloc_n d) -> frm0 fc ->
    GzCallConcU.gzc_rpresU (LB ++ LBL0) (bv_unsigned (wz SPD)) (fun a => X0 a \/ XS a) m0 m ->
    (forall k, In k LBL0 -> In k LBL \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X0 a)) ->
    CPOST (wz SPD) (wz RATP) LB LBL0 X0 (ac_lo F) m0 st d m LBL fc (ac_ab F).
  Proof using AOK.
    intros d st m LBL fc MI LBR IDS FC RP DR.
    exact (ag_dpost_parts 96 m st d LB LBL (wz SPD) (wz RATP) (ac_lo F) (ac_ab F) (ag_dpre d st m LBL MI LBR IDS)
             LBL0 X0 m0 fc RP DR FC IDS).
  Qed.

   
  Lemma ag_rpres_store : forall (m m' : mem) (Y : Z -> Prop),
    (forall k, In k (LB ++ LBL0) -> blk_addr k + blk_size k <= ATOP) ->
    GzCallConcU.gzc_rpresU (LB ++ LBL0) (bv_unsigned (wz SPD)) (fun a => X0 a \/ XS a) m0 m ->
    Frame.wmono psegsUS m m' -> (forall x : word, ~ Y (bv_unsigned x) -> m' x = m x) -> (forall a, Y a -> X0 a) ->
    GzCallConcU.gzc_rpresU (LB ++ LBL0) (bv_unsigned (wz SPD)) (fun a => X0 a \/ XS a) m0 m'.
  Proof using AOK.
    intros m m' Y BEL RP WM CH YX. pose proof ag_spd as (_ & ALO & _).
    apply (GzCallConcU.gzc_rpres_transU _ _ _ m0 m m' RP).
    apply (GzCallConcU.gzc_rpres_xU _ (ac_lo F) _ _ m m' ALO BEL WM).
    intros x _ HN. apply CH. intros HY. apply HN. cbv beta. left. exact (YX _ HY).
  Qed.

   
  Lemma ag_acc_handle : forall st d m LBL fc g g',
    ACC (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st d m LBL fc g ->
    gz_blks g' = gz_blks g -> gz_self g' = gz_self g ->
    ACC (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st d m LBL fc g'.
  Proof using Type.
    intros st d m LBL fc g g' (CP & LK & MK & FP & R) BL SE.
    split; [exact CP|]. split; [exact LK|].
    split; [intros b0 I0 I1; rewrite BL in I1; exact (MK b0 I0 I1)|].
    split; [| exact R].
    intros a Fa. apply FP. unfold GzStateP.gzfp in *. rewrite BL, SE in Fa. exact Fa.
  Qed.

   
  Lemma ag_acc_mem : forall st d m m' LBL fc g (Y : Z -> Prop),
    (forall k, In k (LB ++ LBL0) -> blk_addr k + blk_size k <= ATOP) ->
    ACC (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st d m LBL fc g ->
    MemInvSUcNL hp F d st m' c LA LBL (wz (DslZlibS.zt_errno (d_t d))) ->
    Frame.wmono psegsUS m m' -> (forall x : word, ~ Y (bv_unsigned x) -> m' x = m x) -> (forall a, Y a -> X0 a) ->
    ACC (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st d m' LBL fc g.
  Proof using AOK.
    intros st d m m' LBL fc g Y BEL ((DP & (FC & _) & _ & IDS) & R) MI' WM CH YX.
    destruct DP as (_ & _ & _ & _ & LR & RP & _ & _ & _ & DR).
    split; [| exact R].
    exact (ag_cpost d st m' LBL fc MI' LR IDS FC (ag_rpres_store m m' Y BEL RP WM CH YX) DR).
  Qed.

   
   
   
  Lemma gzs_AG_io : forall d st m m' LBL g lo hi,
    gzs_AG d st m LBL g -> SU_SC_IO <= lo -> lo <= hi -> hi <= SU_SC_IO + 32769 ->
    Frame.munch [(lo, hi)] m m' -> Frame.wmono psegsUS m m' -> gzs_AG d st m' LBL g.
  Proof using AOK IOMINV IOREP.
    intros d st m m' LBL g lo hi ((fc1 & ACC1) & MI & REP & INH & R) L1 L2 L3 MU WM.
    pose proof R as (_ & _ & _ & _ & BEL & _).
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((io & IOC) & _) & MEMI & _).
    assert (WIO : wr_at psegsUS m SU_SC_IO 32769) by exact (proj2 IOC).
    assert (MEM' : mem_inv psegsUS m') by exact (ag_minv_store m m' SU_SC_IO 32769 lo hi MEMI WIO MU L1 L3).
    pose proof (IOMINV F d st m m' c LA LBL _ lo hi AOK MI L1 L2 L3 MU WM MEM') as MI'.
    pose proof (IOREP F d st m m' c LA LBL _ _ p g lo hi MI REP INH L1 L2 L3 MU WM) as REP'.
    split; [exists fc1|].
    { apply (ag_acc_mem st d m m' LBL fc1 g (fun a => lo <= a < hi) BEL ACC1 MI' WM).
      - intros x H. apply MU. cbn [Frame.outside]. split; [exact H| exact I].
      - intros a Ha. right. lia. }
    exact (conj MI' (conj REP' (conj INH R))).
  Qed.

   
   
   
  Lemma gzs_AG_state : forall d st m m' LBL g g',
    gzs_AG d st m LBL g -> Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsUS m m' ->
    GzStateP.gzrep psegsUS drC irC m' (gzgets_sitePSU_kit.Lmap d LBL) p g' ->
    gz_blks g' = gz_blks g -> gz_self g' = gz_self g -> gzs_AG d st m' LBL g'.
  Proof using AOK STMINV.
    intros d st m m' LBL g g' ((fc1 & ACC1) & MI & REP & INH & ZX & SO & SE & R) MU WM REP' BL SE'.
    pose proof R as (_ & BEL & _).
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (k0 & Lk0 & Ak0 & Sk0) & (_ & WST) & _).
    assert (WP : wr_at psegsUS m p 248) by exact WST.
    assert (MEM' : mem_inv psegsUS m') by exact (ag_minv_store m m' p 248 p (p + 248) MEMI WP MU ltac:(lia) ltac:(lia)).
    pose proof (STMINV F d st m m' c LA LBL _ k0 p AOK MI (LibBlkMap.bmap_In _ _ _ _ Lk0) Ak0 Sk0 MU WM MEM') as MI'.
    split; [exists fc1|].
    { apply (ag_acc_handle st d m' LBL fc1 g g'); [| exact BL| exact SE'].
      apply (ag_acc_mem st d m m' LBL fc1 g (fun a => p <= a < p + 248) BEL ACC1 MI' WM).
      - intros x H. apply MU. cbn [Frame.outside]. split; [exact H| exact I].
      - intros a Ha. left. left. exact Ha. }
    split; [exact MI'|]. split; [exact REP'|].
    split; [unfold GzStateP.gz_in_heap in *; rewrite BL; exact INH|].
    split; [exact ZX|]. split; [exact SO|]. split; [rewrite SE'; exact SE| exact R].
  Qed.

   
   
   
  Lemma gzs_AG_init : forall (m : mem) (fc : bv 32),
    MemInvSUcNL hp F d0 st0 m c LA LBL0 (wz (DslZlibS.zt_errno (d_t d0))) ->
    LibBlkMap.lbl_rel (d_blocks d0) LBL0 -> ids_ok (d_blocks d0) (d_alloc_n d0) -> frm0 fc ->
    GzStateP.gzrep psegsUS drC irC m (LibBlkMap.bmap (d_blocks d0) LBL0) p g0 ->
    GzStateP.gz_in_heap (LibBlkMap.bmap (d_blocks d0) LBL0) g0 ((ac_lb F ++ LA) ++ LBL0) ->
    gz_mode g0 = GZ_READ ->
    Frame.munch [(SP, SPD)] m0 m -> Frame.wmono psegsUS m0 m ->
    gzs_AG d0 st0 m LBL0 g0.
  Proof using AOK.
    intros m fc MI LBR IDS FC REP INH MD MU WM.
    pose proof ag_spd as (SPR & ALO & SPL).
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    assert (RH : GzCallConcU.gzc_RHEAPU st0 (LB ++ LBL0) m) by (rewrite <- app_assoc; exact HP).
    assert (BEL : forall k, In k (LB ++ LBL0) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Ik; exact (proj2 (proj2 (GzCallConcU.gzc_rheap_belowU st0 _ m k RH Ik)))).
    assert (RP : GzCallConcU.gzc_rpresU (LB ++ LBL0) (bv_unsigned (wz SPD)) (fun a => X0 a \/ XS a) m0 m).
    { apply (GzCallConcU.gzc_rpres_xU _ (ac_lo F) _ _ m0 m ALO BEL WM).
      intros x H1 _. apply MU. cbn [Frame.outside]. rewrite unsigned_lit in H1 by lia. split; [lia| exact I]. }
    pose proof (ag_cpost d0 st0 m LBL0 fc MI LBR IDS FC RP (fun k Ik => or_introl Ik)) as CP.
    split.
    { exists fc. split; [exact CP|].
      split; [intros x e k _ _ HK; exact (LibBlkMap.bmap_In _ _ _ _ HK)|].
      split; [intros b0 _ _; reflexivity|].
      split; [intros a Ha; left; exact Ha|].
      split; [exact LBR|]. split; [reflexivity|]. split; [reflexivity| lia]. }
    split; [exact MI|]. split; [exact REP|]. split; [exact INH|].
    split; [exact (ag_zx_refl d0)|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact MD|].
    split; [exact BEL|].
    split.
    { intros b Ib. destruct INH as (_ & INB & _). destruct (INB b Ib) as (k & Lk & _).
      pose proof (GzBmapLawsInstP.bmap_in_ids _ _ _ _ Lk) as Hb. apply in_map_iff in Hb. destruct Hb as ([b' e] & Eb & Hb).
      cbn [fst] in Eb. subst b'. exact (proj1 (Forall_forall _ _) (proj1 IDS) _ Hb). }
    intros x e Hx. exact (proj1 (Forall_forall _ _) (proj1 IDS) _ (GzLiftSeqP.gzl_lookup_in x _ e Hx)).
  Qed.

   
   
   
  Lemma gzs_AGC : forall d st m LBL g fc,
    gzs_AG d st m LBL g -> frm0 fc ->
    GzCallP.gz_call_post GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
      GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
      (wz (ac_sp F - SU_DS_FRAME)) (wz RATP) (ac_lb F ++ LA) LBL0
      (fun a => GzStateP.gzfp (LibBlkMap.bmap (d_blocks d0) LBL0) p g0 a \/ (SU_SC_IO <= a < SU_SC_IO + 32769))
      (ac_lo F) m0 st d m LBL fc (ac_ab F)
    /\ GzCallP.gz_lkeep LibBlkMap.bmap d0 d LBL0 LBL
    /\ (forall b0, In b0 (gz_blks g0) -> In b0 (gz_blks g) ->
          LibBlkMap.bmap (d_blocks d) LBL b0 = LibBlkMap.bmap (d_blocks d0) LBL0 b0)
    /\ (forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a ->
          GzStateP.gzfp (LibBlkMap.bmap (d_blocks d0) LBL0) p g0 a \/ ~ GzCallP.gz_in_blks ((ac_lb F ++ LA) ++ LBL0) a)
    /\ GzArmCallSU.zlift_exitU d0 d /\ ps_so st = ps_so st0
    /\ d_alloc_n d0 <= d_alloc_n d < 2^31
    /\ gz_mode g0 = GZ_READ /\ gz_self g = gz_self g0.
  Proof using Type.
    intros d st m LBL g fc ((fc1 & (DP & (_ & BRK) & ND & IDS) & LK & MK & FP & _ & _ & _ & A1) & MI & _ & _ & ZX & SO & SE
      & MD & _) FC.
    pose proof MI as (_ & _ & WF & _).
    pose proof (vw_alloc_n _ WF) as WA.
    split; [exact (conj DP (conj (conj FC BRK) (conj ND IDS)))|].
    split; [exact LK|]. split; [exact MK|]. split; [exact FP|].
    split; [exact ZX|]. split; [exact SO|]. split; [lia|]. exact (conj MD SE).
  Qed.

   
   
   
  Variables (len : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word) (M0 : mem).

  Lemma gzs_AG_fetch : forall acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    gzgets_sitePSU_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gzs_AG M0 acc g d st m LBL fc ->
    gzgets_sitePSU_kit.fetch_post hp F d st m c LA LBL SP p g n rcv g' d' st' m' LBL' fc' ->
    GzReadRun.rrelW g (rcv, g') kept ->
    gzs_AG d' st' m' LBL' g'.
  Proof using AOK.
    intros acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept HLI FP RR.
    destruct HLI as (MI & LBR & NDB & IDS & _ & LOC & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FC & _ & _ & AGH).
    destruct AGH as ((fc1 & ACC1) & _ & REP & INH & ZX & SO & SE & MD & BEL & GI & DI).
    destruct FP as (MI' & _ & _ & FRM' & NDB' & IDS' & LBR' & ZX' & SO' & ALB & REP' & _ & _ & _ & _ & _ & _ & INH' & _
                    & MK & LK & _ & GP & FRS & DRP & GRT).
    destruct RR as ((RHE & PRM & SLF) & RDW). cbn [snd] in RHE, PRM, SLF, RDW.
    pose proof MI as (_ & _ & WF & _ & _ & HP & _).
    pose proof (vw_alloc_n _ WF) as WA.
    pose proof MI' as (_ & _ & _ & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST' & _).
    pose proof ag_spd as (SPR & ALO & SPL).
    pose proof AOK as (A16 & _ & AROOM & AAB & AB47 & _ & _).
    assert (RH : GzCallConcU.gzc_RHEAPU st (LB ++ LBL) m) by (rewrite <- app_assoc; exact HP).
    assert (RH' : GzCallConcU.gzc_RHEAPU st' (LB ++ LBL') m') by (rewrite <- app_assoc; exact HP').
    pose proof ACC1 as (_ & _ & _ & _ & _ & _ & _ & A1).
     
    destruct (GzArmCallSU.gzarm_sp_roomU F 96 AOK ltac:(unfold ARM_STACK_SU; lia)) as [RM M16].
    pose proof (gzgets_sitePSU_kit.gzs_call_pre_lbl hp F d st m c LA LBL SPD 96 0 (wz 0) fc AOK MI LBR IDS
                  ltac:(lia) ltac:(lia) RM ltac:(unfold GzArmCallSU.gzarm_spU; lia) M16
                  ltac:(unfold ARM_TICKS_MAX; lia) ltac:(vm_compute; reflexivity) FC LOC) as CPRE.
     
    assert (CPm : CPOST (wz SPD) (wz RATP) LB LBL
                    (fun a => GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a \/ W a)
                    (ac_lo F) m st' d' m' LBL' fc' (ac_ab F)).
    { refine (GzDpostSeqP.gz_call_post_seq_w GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
                GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                96 0 m st d LB LBL (wz 0) (wz SPD) (wz SP) (wz RATP) fc fc' (ac_lo F) (ac_ab F) m m' m' _ _ st' d' LBL'
                CPRE _ _ (Frame.wmono_refl psegsUS m) GP _ (Frame.wmono_refl psegsUS m') MEMI' _ _).
      - rewrite !unsigned_lit by lia. lia.
      - intros x _ _. reflexivity.
      - intros x _ _. reflexivity.
      - rewrite !unsigned_lit by lia.
        destruct (Frame.stk_split psegsUS m' (ac_lo F) SP (ac_sp F) ST' ltac:(unfold SU_DS_FRAME in *; lia)) as [_ S2].
        destruct (Frame.stk_split psegsUS m' SP SPD (ac_sp F) S2 ltac:(unfold SU_DS_FRAME in *; lia)) as [S3 _].
        exact S3.
      - intros a [Ha|Ha]; [left; exact Ha| unfold GzReadP.no_buf in Ha; destruct Ha]. }
    pose proof CPm as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & DROP2) & _).
     
    assert (NOW : forall a, W a -> ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks d') LBL') p g' a).
    { intros a Hw Hf. apply (ag_W_apart st' (LB ++ LBL') m' a RH' (ag_fp_blk m' _ p g' _ REP' INH' a Hf) Hw). }
    assert (SELF_KEPT : forall x e, ZHooksD.blk_lookup x (d_blocks d) = Some e -> x = gz_self g ->
                          ZHooksD.blk_lookup x (d_blocks d') = Some e).
    { intros x e Hx ->.
      pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & (k0 & Lk0 & _ & _) & _).
      assert (I1 : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
      assert (I2 : In (gz_self g) (gz_blks g')) by (rewrite <- SLF; unfold gz_blks; cbn; left; reflexivity).
      assert (Lk1 : LibBlkMap.bmap (d_blocks d') LBL' (gz_self g) = Some k0) by exact (eq_trans (MK _ I1 I2) Lk0).
      rewrite (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LBR Lk0) in Hx.
      rewrite (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LBR' Lk1). exact Hx. }
    assert (NEW : forall (b : N) (k : block), In b (gz_blks g') -> ~ In b (gz_blks g) ->
                    LibBlkMap.bmap (d_blocks d') LBL' b = Some k -> In k (LB ++ LBL) ->
                    exists x, In x (gz_blks g) /\ x <> gz_self g /\ LibBlkMap.bmap (d_blocks d) LBL x = Some k).
    { apply (GzLoopNewP.acc_new GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
               GzGrantInst.gz_grant_unkeptU GzBmapLawsInstP.lbl_named_inst GzBmapLawsInstP.bmap_lookup_inst
               st' LB LBL LBL' m' d d' g g' RH' LBR LBR' NDB NDB' IDS).
      - intros b Ib Nb. destruct (GRT b Ib) as [H|H]; [contradiction| exact H].
      - intros x e Hx. destruct (DRP x e Hx) as [H|H]; [left; exact H|].
        destruct (N.eq_dec x (gz_self g)) as [Ex|Nx]; [left; exact (SELF_KEPT x e Hx Ex)| right; exact (conj H Nx)]. }
    assert (ACC2 : ACC (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st' d' m' LBL' fc' g').
    { apply (GzLoopAccP.acc_step GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
               GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
               GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
               GzCallConcU.gzc_rpres_listU USpPresNC.gz_rpres_nonclientU USpPresNC.gz_rclient_heapU
               GzCallConcU.gzc_bmap_keepU GzBmapLawsInstP.rheap_nodup_U
               (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st d m LBL fc1 g _ st' d' m' LBL' fc' g'
               ACC1 CPm).
      - intros a Ha. exact Ha.
      - exact LK.
      - intros x e H0 H2. destruct (FRS x e H2) as [H|H]; [exact H|].
        exfalso. pose proof (DI x e H0). lia.
      - exact MK.
      - intros b0 I0 I2. destruct (GRT b0 I2) as [H|H]; [exact H|].
        exfalso. pose proof (GI b0 I0). lia.
      - exact (GzLoopAccP.acc_fpm GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_bmapU GzBmapLawsInstP.rheap_nodup_U
                 GzCallConcU.gzc_rheap_disjU LB LBL LBL' p W _ d d' g g' st' m' RH' SLF MK (proj1 (proj2 INH'))
                 DROP2 (fun a Ha => Ha) NOW NEW).
      - intros a Ha. destruct (ag_fp_blk m _ p g _ REP INH a Ha) as (k & Ik & Hr).
        split; [exists k; exact (conj Ik Hr)|].
        pose proof (GzCallConcU.gzc_rheap_belowU st _ m k RH Ik) as (_ & _ & Hk).
        rewrite unsigned_lit by lia. lia.
      - exact NOW.
      - rewrite ZX'. reflexivity.
      - rewrite ZX'. reflexivity.
      - lia. }
    split; [exists fc'; exact ACC2|].
    split; [exact MI'|]. split; [exact REP'|]. split; [exact INH'|].
    split; [exact (ag_zx_trans d0 d d' ZX ZX')|].
    split; [rewrite SO'; exact SO|]. split; [rewrite SLF; exact SE|].
    exact (conj MD (conj BEL (conj GI DI))).
  Qed.

   
  Lemma gzs_AG_skip : forall (f sf : nat) acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    gzgets_sitePSU_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gzs_AG M0 acc g d st m LBL fc ->
    gzgets_sitePSU_kit.skip_post hp F d st m c LA LBL SP p g f sf n rcv g' d' st' m' LBL' fc' ->
    GzReadRun.rrelW g (rcv, g') kept ->
    gzs_AG d' st' m' LBL' g'.
  Proof using AOK.
    intros f sf acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept HLI FP RR.
    destruct HLI as (MI & LBR & NDB & IDS & _ & LOC & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FC & _ & _ & AGH).
    destruct AGH as ((fc1 & ACC1) & _ & REP & INH & ZX & SO & SE & MD & BEL & GI & DI).
    destruct FP as (MI' & _ & _ & FRM' & NDB' & IDS' & LBR' & ZX' & SO' & ALB & REP' & _ & _ & _ & _ & _ & _ & INH' & _
                    & MK & LK & _ & GP & FRS & DRP & GRT).
    destruct RR as ((RHE & PRM & SLF) & RDW). cbn [snd] in RHE, PRM, SLF, RDW.
    pose proof MI as (_ & _ & WF & _ & _ & HP & _).
    pose proof (vw_alloc_n _ WF) as WA.
    pose proof MI' as (_ & _ & _ & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST' & _).
    pose proof ag_spd as (SPR & ALO & SPL).
    pose proof AOK as (A16 & _ & AROOM & AAB & AB47 & _ & _).
    assert (RH : GzCallConcU.gzc_RHEAPU st (LB ++ LBL) m) by (rewrite <- app_assoc; exact HP).
    assert (RH' : GzCallConcU.gzc_RHEAPU st' (LB ++ LBL') m') by (rewrite <- app_assoc; exact HP').
    pose proof ACC1 as (_ & _ & _ & _ & _ & _ & _ & A1).
     
    destruct (GzArmCallSU.gzarm_sp_roomU F 96 AOK ltac:(unfold ARM_STACK_SU; lia)) as [RM M16].
    pose proof (gzgets_sitePSU_kit.gzs_call_pre_lbl hp F d st m c LA LBL SPD 96 0 (wz 0) fc AOK MI LBR IDS
                  ltac:(lia) ltac:(lia) RM ltac:(unfold GzArmCallSU.gzarm_spU; lia) M16
                  ltac:(unfold ARM_TICKS_MAX; lia) ltac:(vm_compute; reflexivity) FC LOC) as CPRE.
     
    assert (CPm : CPOST (wz SPD) (wz RATP) LB LBL
                    (fun a => GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a \/ W a)
                    (ac_lo F) m st' d' m' LBL' fc' (ac_ab F)).
    { refine (GzDpostSeqP.gz_call_post_seq_w GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
                GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                96 0 m st d LB LBL (wz 0) (wz SPD) (wz SP) (wz RATP) fc fc' (ac_lo F) (ac_ab F) m m' m' _ _ st' d' LBL'
                CPRE _ _ (Frame.wmono_refl psegsUS m) GP _ (Frame.wmono_refl psegsUS m') MEMI' _ _).
      - rewrite !unsigned_lit by lia. lia.
      - intros x _ _. reflexivity.
      - intros x _ _. reflexivity.
      - rewrite !unsigned_lit by lia.
        destruct (Frame.stk_split psegsUS m' (ac_lo F) SP (ac_sp F) ST' ltac:(unfold SU_DS_FRAME in *; lia)) as [_ S2].
        destruct (Frame.stk_split psegsUS m' SP SPD (ac_sp F) S2 ltac:(unfold SU_DS_FRAME in *; lia)) as [S3 _].
        exact S3.
      - intros a [Ha|Ha]; [left; exact Ha| unfold GzReadP.no_buf in Ha; destruct Ha]. }
    pose proof CPm as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & DROP2) & _).
     
    assert (NOW : forall a, W a -> ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks d') LBL') p g' a).
    { intros a Hw Hf. apply (ag_W_apart st' (LB ++ LBL') m' a RH' (ag_fp_blk m' _ p g' _ REP' INH' a Hf) Hw). }
    assert (SELF_KEPT : forall x e, ZHooksD.blk_lookup x (d_blocks d) = Some e -> x = gz_self g ->
                          ZHooksD.blk_lookup x (d_blocks d') = Some e).
    { intros x e Hx ->.
      pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & (k0 & Lk0 & _ & _) & _).
      assert (I1 : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
      assert (I2 : In (gz_self g) (gz_blks g')) by (rewrite <- SLF; unfold gz_blks; cbn; left; reflexivity).
      assert (Lk1 : LibBlkMap.bmap (d_blocks d') LBL' (gz_self g) = Some k0) by exact (eq_trans (MK _ I1 I2) Lk0).
      rewrite (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LBR Lk0) in Hx.
      rewrite (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LBR' Lk1). exact Hx. }
    assert (NEW : forall (b : N) (k : block), In b (gz_blks g') -> ~ In b (gz_blks g) ->
                    LibBlkMap.bmap (d_blocks d') LBL' b = Some k -> In k (LB ++ LBL) ->
                    exists x, In x (gz_blks g) /\ x <> gz_self g /\ LibBlkMap.bmap (d_blocks d) LBL x = Some k).
    { apply (GzLoopNewP.acc_new GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
               GzGrantInst.gz_grant_unkeptU GzBmapLawsInstP.lbl_named_inst GzBmapLawsInstP.bmap_lookup_inst
               st' LB LBL LBL' m' d d' g g' RH' LBR LBR' NDB NDB' IDS).
      - intros b Ib Nb. destruct (GRT b Ib) as [H|H]; [contradiction| exact H].
      - intros x e Hx. destruct (DRP x e Hx) as [H|H]; [left; exact H|].
        destruct (N.eq_dec x (gz_self g)) as [Ex|Nx]; [left; exact (SELF_KEPT x e Hx Ex)| right; exact (conj H Nx)]. }
    assert (ACC2 : ACC (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st' d' m' LBL' fc' g').
    { apply (GzLoopAccP.acc_step GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
               GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
               GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
               GzCallConcU.gzc_rpres_listU USpPresNC.gz_rpres_nonclientU USpPresNC.gz_rclient_heapU
               GzCallConcU.gzc_bmap_keepU GzBmapLawsInstP.rheap_nodup_U
               (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st d m LBL fc1 g _ st' d' m' LBL' fc' g'
               ACC1 CPm).
      - intros a Ha. exact Ha.
      - exact LK.
      - intros x e H0 H2. destruct (FRS x e H2) as [H|H]; [exact H|].
        exfalso. pose proof (DI x e H0). lia.
      - exact MK.
      - intros b0 I0 I2. destruct (GRT b0 I2) as [H|H]; [exact H|].
        exfalso. pose proof (GI b0 I0). lia.
      - exact (GzLoopAccP.acc_fpm GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_bmapU GzBmapLawsInstP.rheap_nodup_U
                 GzCallConcU.gzc_rheap_disjU LB LBL LBL' p W _ d d' g g' st' m' RH' SLF MK (proj1 (proj2 INH'))
                 DROP2 (fun a Ha => Ha) NOW NEW).
      - intros a Ha. destruct (ag_fp_blk m _ p g _ REP INH a Ha) as (k & Ik & Hr).
        split; [exists k; exact (conj Ik Hr)|].
        pose proof (GzCallConcU.gzc_rheap_belowU st _ m k RH Ik) as (_ & _ & Hk).
        rewrite unsigned_lit by lia. lia.
      - exact NOW.
      - rewrite ZX'. reflexivity.
      - rewrite ZX'. reflexivity.
      - lia. }
    split; [exists fc'; exact ACC2|].
    split; [exact MI'|]. split; [exact REP'|]. split; [exact INH'|].
    split; [exact (ag_zx_trans d0 d d' ZX ZX')|].
    split; [rewrite SO'; exact SO|]. split; [rewrite SLF; exact SE|].
    exact (conj MD (conj BEL (conj GI DI))).
  Qed.

   
  Lemma gzs_AG_err : forall g d st m LBL fc err msg n g' d' st' m' LBL' fc',
    gzgets_sitePSU_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gzs_AG M0 [] g d st m LBL fc ->
    gzgets_sitePSU_kit2.err_post hp F d st m c LA LBL SP p g err msg n g' d' st' m' LBL' fc' ->
    gzs_AG d' st' m' LBL' g'.
  Proof using AOK.
    intros g d st m LBL fc err msg n g' d' st' m' LBL' fc' HLI EP.
    destruct HLI as (MI & LBR & NDB & IDS & _ & LOC & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FC & _ & _ & AGH).
    destruct AGH as ((fc1 & ACC1) & _ & REP & INH & ZX & SO & SE & MD & BEL & GI & DI).
    destruct EP as (MI' & _ & _ & FRM' & NDB' & IDS' & LBR' & ZX' & SO' & ALB & REP' & INH' & _ & _ & _ & LK & SHP & _ & _
                    & _ & (FRS & DRP & GRT) & GP).
    assert (SLF : gz_self g' = gz_self g).
    { destruct SHP as (al & ->). destruct (GzErrorRun.gz_error_m_errmsg g err msg al) as (e & mm & -> & _). reflexivity. }
    pose proof MI as (_ & _ & WF & _ & _ & HP & _).
    pose proof (vw_alloc_n _ WF) as WA.
    pose proof MI' as (_ & _ & _ & _ & _ & HP' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI' & ST' & _).
    pose proof ag_spd as (SPR & ALO & SPL).
    pose proof AOK as (A16 & _ & AROOM & AAB & AB47 & _ & _).
    assert (RH : GzCallConcU.gzc_RHEAPU st (LB ++ LBL) m) by (rewrite <- app_assoc; exact HP).
    assert (RH' : GzCallConcU.gzc_RHEAPU st' (LB ++ LBL') m') by (rewrite <- app_assoc; exact HP').
    pose proof (ag_mk_fresh d d' LBL LBL' g g' st' m' LB _ _ LBR LBR' IDS RH' INH INH' LK FRS) as MK.
    pose proof ACC1 as (_ & _ & _ & _ & _ & _ & _ & A1).
     
    destruct (GzArmCallSU.gzarm_sp_roomU F 96 AOK ltac:(unfold ARM_STACK_SU; lia)) as [RM M16].
    pose proof (gzgets_sitePSU_kit.gzs_call_pre_lbl hp F d st m c LA LBL SPD 96 0 (wz 0) fc AOK MI LBR IDS
                  ltac:(lia) ltac:(lia) RM ltac:(unfold GzArmCallSU.gzarm_spU; lia) M16
                  ltac:(unfold ARM_TICKS_MAX; lia) ltac:(vm_compute; reflexivity) FC LOC) as CPRE.
     
    assert (CPm : CPOST (wz SPD) (wz RATP) LB LBL
                    (fun a => GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a \/ W a)
                    (ac_lo F) m st' d' m' LBL' fc' (ac_ab F)).
    { refine (GzDpostSeqP.gz_call_post_seq_w GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
                GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
                GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
                GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rpres_xU
                GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU
                GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
                96 0 m st d LB LBL (wz 0) (wz SPD) (wz SP) (wz RATP) fc fc' (ac_lo F) (ac_ab F) m m' m' _ _ st' d' LBL'
                CPRE _ _ (Frame.wmono_refl psegsUS m) GP _ (Frame.wmono_refl psegsUS m') MEMI' _ _).
      - rewrite !unsigned_lit by lia. lia.
      - intros x _ _. reflexivity.
      - intros x _ _. reflexivity.
      - rewrite !unsigned_lit by lia.
        destruct (Frame.stk_split psegsUS m' (ac_lo F) SP (ac_sp F) ST' ltac:(unfold SU_DS_FRAME in *; lia)) as [_ S2].
        destruct (Frame.stk_split psegsUS m' SP SPD (ac_sp F) S2 ltac:(unfold SU_DS_FRAME in *; lia)) as [S3 _].
        exact S3.
      - intros a Ha. left. exact (ag_errx _ p g a (proj1 INH) Ha). }
    pose proof CPm as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & DROP2) & _).
     
    assert (NOW : forall a, W a -> ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks d') LBL') p g' a).
    { intros a Hw Hf. apply (ag_W_apart st' (LB ++ LBL') m' a RH' (ag_fp_blk m' _ p g' _ REP' INH' a Hf) Hw). }
    assert (SELF_KEPT : forall x e, ZHooksD.blk_lookup x (d_blocks d) = Some e -> x = gz_self g ->
                          ZHooksD.blk_lookup x (d_blocks d') = Some e).
    { intros x e Hx ->.
      pose proof REP as (pa & ma & ia & oa & nx & st1 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & (k0 & Lk0 & _ & _) & _).
      assert (I1 : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
      assert (I2 : In (gz_self g) (gz_blks g')) by (rewrite <- SLF; unfold gz_blks; cbn; left; reflexivity).
      assert (Lk1 : LibBlkMap.bmap (d_blocks d') LBL' (gz_self g) = Some k0) by exact (eq_trans (MK _ I1 I2) Lk0).
      rewrite (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LBR Lk0) in Hx.
      rewrite (GzBmapLawsInstP.bmap_lookup_inst _ _ _ _ LBR' Lk1). exact Hx. }
    assert (NEW : forall (b : N) (k : block), In b (gz_blks g') -> ~ In b (gz_blks g) ->
                    LibBlkMap.bmap (d_blocks d') LBL' b = Some k -> In k (LB ++ LBL) ->
                    exists x, In x (gz_blks g) /\ x <> gz_self g /\ LibBlkMap.bmap (d_blocks d) LBL x = Some k).
    { apply (GzLoopNewP.acc_new GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_bmapU
               GzGrantInst.gz_grant_unkeptU GzBmapLawsInstP.lbl_named_inst GzBmapLawsInstP.bmap_lookup_inst
               st' LB LBL LBL' m' d d' g g' RH' LBR LBR' NDB NDB' IDS).
      - intros b Ib Nb. destruct (GRT b Ib) as [H|H]; [contradiction| exact H].
      - intros x e Hx. destruct (DRP x e Hx) as [H|H]; [left; exact H|].
        destruct (N.eq_dec x (gz_self g)) as [Ex|Nx]; [left; exact (SELF_KEPT x e Hx Ex)| right; exact (conj H Nx)]. }
    assert (ACC2 : ACC (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st' d' m' LBL' fc' g').
    { apply (GzLoopAccP.acc_step GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
               GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
               GzCallConcU.gzc_rclientU GzCallConcU.gzc_bmapU GzCallConcU.gzc_rpres_transU GzCallConcU.gzc_rpres_weakenU
               GzCallConcU.gzc_rpres_listU USpPresNC.gz_rpres_nonclientU USpPresNC.gz_rclient_heapU
               GzCallConcU.gzc_bmap_keepU GzBmapLawsInstP.rheap_nodup_U
               (wz SPD) (wz RATP) LB LBL0 (ac_lo F) (ac_ab F) p W m0 d0 g0 st d m LBL fc1 g _ st' d' m' LBL' fc' g'
               ACC1 CPm).
      - intros a Ha. exact Ha.
      - exact LK.
      - intros x e H0 H2. destruct (FRS x e H2) as [H|H]; [exact H|].
        exfalso. pose proof (DI x e H0). lia.
      - exact MK.
      - intros b0 I0 I2. destruct (GRT b0 I2) as [H|H]; [exact H|].
        exfalso. pose proof (GI b0 I0). lia.
      - exact (GzLoopAccP.acc_fpm GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_bmapU GzBmapLawsInstP.rheap_nodup_U
                 GzCallConcU.gzc_rheap_disjU LB LBL LBL' p W _ d d' g g' st' m' RH' SLF MK (proj1 (proj2 INH'))
                 DROP2 (fun a Ha => Ha) NOW NEW).
      - intros a Ha. destruct (ag_fp_blk m _ p g _ REP INH a Ha) as (k & Ik & Hr).
        split; [exists k; exact (conj Ik Hr)|].
        pose proof (GzCallConcU.gzc_rheap_belowU st _ m k RH Ik) as (_ & _ & Hk).
        rewrite unsigned_lit by lia. lia.
      - exact NOW.
      - rewrite ZX'. reflexivity.
      - rewrite ZX'. reflexivity.
      - lia. }
    split; [exists fc'; exact ACC2|].
    split; [exact MI'|]. split; [exact REP'|]. split; [exact INH'|].
    split; [exact (ag_zx_trans d0 d d' ZX ZX')|].
    split; [rewrite SO'; exact SO|]. split; [rewrite SLF; exact SE|].
    exact (conj MD (conj BEL (conj GI DI))).
  Qed.
End Agg.
