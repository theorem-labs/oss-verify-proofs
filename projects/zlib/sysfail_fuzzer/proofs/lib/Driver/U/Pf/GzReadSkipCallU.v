(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzBoundS GzRunFacts GzRunS GzReadFuelSPf LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad GzReadSzPf GzReadCP0 GzRdSFuel GzRdPreProofs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzKeepSeqP GzBmapLawsInstP ZliftSKitP GzReadRunW2Pf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzRocDSU AddrUS RMalloc_iface GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzReadSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU GzReadLoopInv1bU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Abbreviation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation H0G := (ZHooksS.hooksS ZHooksD.G0).

 
Definition rsk_krun {B : Type} (n : Z) (m : GH -> SMG B) : Prop :=
  forall gh, SysState.sys_wf (ZHooksS.gs_sys gh) ->
    exists a gh' es, m H0G gh = Prog.MRet (a, gh')
      /\ ZHooksS.gs_log gh' = rev es ++ ZHooksS.gs_log gh
      /\ ZHooksS.gs_sched32 gh' = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh' = ZHooksS.gs_cfg gh
      /\ ZHooksS.gs_tick gh' = GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh) es
      /\ Z.of_nat (GzRunS.gz_ntick es) <= n
      /\ SysState.sys_wf (ZHooksS.gs_sys gh').

Lemma rsk_krun_of_runL : forall {B : Type} (n j : Z) (m : GH -> SMG B) (own : list N) (R : B -> list N -> Prop),
  GzRunFacts.gz_runL n j ZHooksD.G0 m own R -> rsk_krun n m.
Proof.
  intros B n j m own R H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & _ & T & N0 & _ & _ & SW' & _).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|].
  split; [exact T|]. split; [exact N0 | exact SW'].
Qed.

 
Lemma rsk_seq : forall (A B : Type) (m1 : GH -> SMG A) (m2 : A -> GH -> SMG B) (d : DS) (n1 j1 n2 : Z)
    (own1 : list N) (R1 : A -> list N -> Prop) (s : PState) (Q1 : A * DS -> PState -> machine_state -> Prop)
    (Q : B * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  GzRunFacts.gz_runL n1 j1 ZHooksD.G0 m1 own1 R1 ->
  (forall a1 kept, R1 a1 kept -> rsk_krun n2 (m2 a1)) ->
  (forall a1, GzRunFacts.gz_lfr ZHooksD.G0 (m2 a1)) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) s Q1 ms ->
  (forall a1 d1 s1 ms1, Q1 (a1, d1) s1 ms1 ->
     implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a1) d1) s1 Q ms1) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
Proof.
  intros A B m1 m2 d n1 j1 n2 own1 R1 s Q1 Q ms SW RL1 RL2 LF2 H1 H2.
  destruct (RL1 (ZHooksS.gs0 d) SW) as (a1 & g1 & es1 & E1 & L1 & S1 & C1 & _ & _ & _ & _ & _ & SW1 & HR1).
  destruct g1 as [t1 sc1 cf1 sy1 er1 lg1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log ZHooksS.gs_sys ZHooksS.gs0] in S1, C1, L1, SW1. subst sc1 cf1.
  destruct (RL2 a1 _ HR1 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []) SW1)
    as (a2 & g2 & es2 & E2 & L2 & S2 & C2 & _).
  destruct g2 as [t2 sc2 cf2 sy2 er2 lg2].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log] in S2, C2, L2. subst sc2 cf2.
  apply (@ZliftSKitP.zliftS_seq _ _ raw_malloc raw_free PS A B ZHooksD.G0 m1 m2 d a1 t1 sy1 er1 lg1 a2 t2 sy2 er2 lg2
           s Q1 Q ms E1); [| exact H1 | exact (H2 a1)].
  intros l. pose proof (LF2 a1 _ _ _ E2 l) as E. unfold GzRunFacts.gs_app, ZHooksS.gs_with in E.
  cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log app] in E.
  exact E.
Qed.

 
Lemma rsk_skip_loop_rc : forall (f ffuel n : nat) (g : gzst) (gh : ZHooksS.zgS) (r : Z * gzst) (gh' : ZHooksS.zgS),
  GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) H0G n ffuel g gh
    = Prog.MRet (r, gh') ->
  (fst r = 0 /\ gz_skip (snd r) = 0) \/ fst r = -1.
Proof.
  intros f ffuel. induction n as [|n IH]; intros g gh r gh' H; cbn [GzReadM.gz_skip_loop] in H.
  { apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity. }
  cbv beta iota zeta in H.
  destruct (negb (gz_have g =? 0)).
  - destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0) eqn:E.
    + apply GzReadCP0.sret_mret in H as (-> & _). left. split; [reflexivity|]. apply Z.eqb_eq. exact E.
    + exact (IH _ gh r gh' H).
  - destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)).
    + apply GzReadCP0.sbind_mret in H as (g1 & gh1 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
      left. split; reflexivity.
    + apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & _ & H). cbv beta iota in H.
      destruct ((rc =? -1) && (gz_have g1 =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); right; reflexivity|].
      destruct (gz_skip g1 =? 0) eqn:E.
      * apply GzReadCP0.sret_mret in H as (-> & _). left. split; [reflexivity|]. apply Z.eqb_eq. exact E.
      * exact (IH g1 gh1 r gh' H).
Qed.

Lemma rsk_ret_4c : ret_pc (wz GzReadWalkU.GR_4c) = wz GzReadWalkU.GR_4c.
Proof.
  apply ret_pc_even; [unfold GzReadWalkU.GR_4c; cbv; split; [discriminate | reflexivity] | reflexivity].
Qed.

Section ReadSkipCallU.
  Context {rc : runConstT}.
  Variables (Dr : Z) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (lo B p : Z) (g0 : gzst) (b len : Z)
            (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m1 : mem) (f : nat).
  #[local] Abbreviation spk := (Z_to_bv 64 (bv_unsigned sp + -80)).
  #[local] Abbreviation INVR := (@GzReadLoopInvU.INVR rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation INVK := (@GzReadLoopInvU.INVK rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                                   s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Abbreviation RHND := (GzReadLoopInvU.RHND LB p).
  #[local] Abbreviation BAPART := (GzReadLoopInvU.BAPART p b len).
  #[local] Abbreviation SKIPM hk sf g :=
    (GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f g).

  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.
  Hypothesis H_SKIP : @GzReadLoopInvU.SKIP_HYP_U rc.
  Hypothesis H_CALLEE : @GzReadLoopInvU.INV_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_BAPART : @GzReadLoopInvU.BAPART_CALLEE_stmt rc Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Hypothesis H_BUFKEEP : forall (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (g : gzst)
      (m' : mem) (st' : PState) (d' : DS) (LBL' : list block) (fc' : bv 32) (Wc : Z -> Prop),
    INVK m st d LBL fc g -> RHND m d LBL g -> BAPART d LBL g ->
    (forall a, Wc a -> gzfp (Lof d LBL) p g a) ->
    GzReadLoopInvU.ZCPOSTCU spk tp LB LBL Wc lo m st' d' m' LBL' fc' B ->
    DrvAgree.magree PS (GzReadP.in_buf b len) m m'.

  Lemma rsk_bufr : forall (m m' : mem) acc, GzReadLoopInvU.BUFR b len m acc ->
    DrvAgree.magree PS (GzReadP.in_buf b len) m m' -> GzReadLoopInvU.BUFR b len m' acc.
  Proof using Type.
    intros m m' acc (BB & (junk & JR) & LE) MG.
    split; [| split; [exists junk| exact LE]].
    - apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MG BB). intros a Ha. cbn in Ha. unfold GzReadP.in_buf. lia.
    - apply (DrvAgree.rw_cells_magree PS _ m m' _ _ MG JR). intros a Ha. cbn in Ha. unfold GzReadP.in_buf. lia.
  Qed.

  Lemma rsk_self_kept : forall (d d1 : DS) (LBL1 : list block) (g g1 : gzst) (k : block) (x : N) (e : bptr * Z),
    LibBlkMap.lbl_rel (DState.d_blocks d1) LBL1 -> Lof d1 LBL1 (gz_self g1) = Some k -> gz_self g1 = gz_self g ->
    (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
       ZHooksD.blk_lookup x (DState.d_blocks d) = Some e \/ DState.d_alloc_n d <= Z.of_N x) ->
    (forall y, In y (DState.d_blocks d) -> Z.of_N (fst y) < DState.d_alloc_n d) ->
    x = gz_self g -> ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
    ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e.
  Proof using Type.
    intros d d1 LBL1 g g1 k x e LR1 Ek ES FRESH IDS -> Lx.
    rewrite ES in Ek.
    destruct (GzReadLoopInv1bU.rl1_bmap_lookup _ LBL1 (gz_self g) k LR1 Ek) as (e' & L1 & _).
    destruct (FRESH _ _ L1) as [L0|HB].
    - rewrite Lx in L0. injection L0 as <-. exact L1.
    - exfalso. pose proof (IDS _ (GzKeepSeqP.lookup_some_mem_k _ _ _ Lx)) as HI. cbn [fst] in HI. lia.
  Qed.

  

  Lemma rsk_call : forall (Bt : Type) (K : Z * gzst -> GH -> SMG Bt)
      (Q : Bt * DS -> PState -> machine_state -> Prop) (n2 j2 : Z) (own2 : Z * gzst -> list N)
      (R2 : Z * gzst -> Bt -> list N -> Prop),
    (forall r, GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K r) (own2 r) (R2 r)) ->
    (forall r, GzRunFacts.gz_lfr ZHooksD.G0 (K r)) ->
    n2 <= 2^30 ->
    forall (sfuel : nat) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem)
           (ra' t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
           (F0 : bvmap 5 word),
      INVR m st d LBL fc g [] -> 0 < gz_skip g -> (GzRdSFuel.GZ_RD_SFUEL g <= sfuel)%nat ->
      GzReadFuelSPf.fj g (ZHooksS.gs0 d) -> DState.d_alloc_n d + GzReadSUW.GZSKIP_TICKS_WU < 2^31 ->
      bv_unsigned a0 = p -> bv_unsigned ra' mod 2 = 0 ->
      GzReadLoopInvU.TICKB d0 (fun hk => ZIface.sbind (SKIPM hk sfuel g) (fun r => K r hk)) d ->
      (forall (rc1 : Z) (g1 : gzst) (gh1 : ZHooksS.zgS) (d1 : DS) (st1 : PState) (LBL1 : list block) (fc1 : bv 32)
              (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F1 : bvmap 5 word),
         SKIPM H0G sfuel g (ZHooksS.gs0 d) = Prog.MRet ((rc1, g1), gh1) ->
         INVR m' st1 d1 LBL1 fc1 g1 [] ->
         GzReadLoopInvU.TICKB d0 (K (rc1, g1)) d1 ->
         implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (rc1, g1)) d1) st1 Q
           (MS (mkR ra' spk gp tp t0' t1' t2' x8 x9 (wz rc1) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24
                    x25 x26 x27 t3' t4' t5' t6') F1 (ret_pc ra') fc1 None m' (seg_rom PS))) ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (SKIPM hk sfuel g) (fun r => K r hk)) d)
        st Q
        (MS (mkR ra' spk gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
            F0 (wz AddrUS.f_gz_skip) fc None m (seg_rom PS)).
  Proof using H_ENTRY H_SKIP H_CALLEE H_BAPART H_BUFKEEP.
    intros Bt K Q n2 j2 own2 R2 HKrunL HKlfr HN2 sfuel g d st LBL fc m ra' t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F0 INV HS HSF HFJ HT9 Ha0 Hra TB HCONT.
    assert (HKrun : forall r, GzReadRun.gz_rhinvE (snd r) /\ GzReadRun.gz_rdW (snd r) -> rsk_krun n2 (K r))
      by (intros r HR; exact (rsk_krun_of_runL n2 j2 (K r) (own2 r) (R2 r) (HKrunL r HR))).
    pose proof INV as (IK & RH & BU & PO & BA).
    pose proof RH as (REP & HEAP & RHE & RW & CPY & F2 & EA & HSZ).
    pose proof RHE as (RHI & MOK).
    pose proof RW as (RWB & WQ & UI).
    pose proof F2 as (F2a & SW & ER).
    pose proof H_ENTRY as (P0 & PM8 & P248 & IMG & LOSP & SP63 & (LEN0 & LENM) & B0 & B64 & BNS & BNX & BNT & BCL & BNF
                           & HFU & HD1 & HD2 & HD3 & HD4 & HD5 & BNSTK & HTW & BLTB).
    pose proof (GzReadLoopInv1bU.rl1_inv_ticks Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                  s0 s1 s2 s3 s4 s5 s6 m1 m st d LBL fc g IK) as (TK0 & TK1).
    pose proof (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                  s0 s1 s2 s3 s4 s5 s6 m1 m st d LBL fc g IK) as (_ & RHP & LR & _).

    assert (CPRE : GzReadLoopInvU.ZCPREU GzRocDSU.GZSKIP_DEPTH_U GzReadSUW.GZSKIP_TICKS_WU m st d LB LBL ra' spk tp fc
                     lo B).
    { apply (GzReadLoopInv1bU.rl1_inv_pre Dr d0 LB LBL0 ra sp tp lo B p g0 b len
               s0 s1 s2 s3 s4 s5 s6 m1 m st d LBL fc g _ _ ra' IK);
        [apply Z.leb_le; vm_compute; reflexivity | exact HD4 | unfold GzReadSUW.GZSKIP_TICKS_WU; lia | exact HT9
        | exact Hra]. }
    pose proof CPRE as ((_ & _ & NDB & _) & (_ & _ & _ & _ & _ & _ & _ & _ & AL0 & _ & _ & IDS)).
    assert (IDS' : forall y, In y (DState.d_blocks d) -> Z.of_N (fst y) < DState.d_alloc_n d).
    { intros y Hy. destruct IDS as (IDF & _). rewrite Forall_forall in IDF. exact (IDF y Hy). }

    pose proof (GzReadRunW2Pf.gz_skip_runW2 g f sfuel RHE RW) as RL1.
    destruct (RL1 (ZHooksS.gs0 d) SW) as ([rc1 g1] & gh1 & es1 & E1 & L1 & S1 & C1 & EV1 & T1 & N1 & RQ1 & P1 & SW1 &
                                          ((RHE1 & PM1 & SELF1) & RW1)).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_log ZHooksS.gs_sched32 ZHooksS.gs_cfg snd] in L1, S1, C1, EV1, T1,
      RHE1, PM1, SELF1, RW1.
    rewrite app_nil_r in L1.
    assert (HT : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es1) < 2^31)
      by (unfold GzReadSUW.GZSKIP_TICKS_WU in HT9; lia).
    assert (ET : ZHooksS.gs_tick gh1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es1)).
    { rewrite T1. unfold GzRunFacts.gz_tick_end.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; lia. }
    assert (EL : rev (ZHooksS.gs_log gh1) = es1) by (rewrite L1; apply rev_involutive).
    assert (EVr : GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh1)))
      by (rewrite EL; exact EV1).
    assert (HNr : DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh1))) < 2^31)
      by (rewrite EL; exact HT).

    assert (HL : 0 <= gz_have g <= 2 * 65536) by exact (GzRdPreProofs.pp_have_le g RHI).
    assert (HPRE : GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g
                   /\ GzReadRun.gz_msgok g /\ GzReadRun.gz_rdWB g /\ 0 < gz_skip g
                   /\ (gz_how g = COPY -> gz_avail_in g = 0)
                   /\ (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0)
                   /\ GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g <= GzBoundS.GZ_BND + GzBoundS.GZ_STEP
                   /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0)).
    { destruct PO as (LOW & PS0).
      refine (conj (conj P0 PM8) (conj RHI (conj WQ (conj UI (conj MOK (conj RWB (conj HS (conj CPY (conj EA
               (conj LOW (conj _ HSZ))))))))))).
      unfold GzBoundS.gz_sum, GzBoundS.GZ_STEP. cbn [length Z.of_nat] in PS0. clear - PS0 HL. lia. }
    assert (ERRAL : (bv_unsigned tp + -164) mod 4 = 0).
    { destruct CPRE as [_ (Etp & _)]. rewrite Etp. vm_compute. reflexivity. }
    pose proof (H_SKIP p g a1 a2 f sfuel HFU HSF d st LB LBL m ra' spk gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 F0 fc lo B (conj Ha0 (conj eq_refl eq_refl))
                  CPRE REP HEAP HPRE F2 ERRAL (fun a Hw => False_ind _ Hw) (fun a Hw => False_ind _ Hw)) as H1.
    pose proof (GzLiftSeqP.gzl_implM_leaves PS _ _ d st _ _ _ H1
                  (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 (fun hk => SKIPM hk sfuel g) d (rc1, g1)
                     gh1 E1))
      as H1a.
    pose proof (GzLiftSeqP.gzl_implM_leaves PS _ _ d st _ _ _ H1a
                  (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 (fun hk => SKIPM hk sfuel g) d (rc1, g1) gh1
                     (gz_blks g) E1 EVr AL0 HNr NDB IDS')) as H1b.
    pose proof (GzLiftSeqP.gzl_implM_leaves PS _ _ d st _ _ _ H1b
                  (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 (fun hk => SKIPM hk sfuel g) d (rc1, g1) gh1
                     (gz_blks g) E1 EVr AL0 HNr NDB)) as H1c.

    apply (rsk_seq (Z * gzst) Bt (fun hk => SKIPM hk sfuel g) (fun a hk => K a hk) d 6 6 n2 (gz_blks g)
             (GzReadRun.rrelW g) st _ Q _ SW RL1
             (fun a kept HR => HKrun a (conj (proj1 (proj1 HR)) (proj2 HR))) HKlfr H1c).
    intros [rc1' g1'] d1 st1 ms1 (((POST & LV) & DROP) & FRESH).
    cbn [fst snd] in LV, DROP, FRESH.
    destruct LV as (EQ & LS & LC & LA & LY & LE). injection EQ as -> ->.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F1 & fc1 &
                      m' & LBL1 & EMS & CPOST & LKEEP & HEAP1 & DPOST & ((REP1 & RHI1) & WQ1 & UI1 & CPY1) & MK1 &
                      MOK1 & RWB1).
    cbn [snd] in HEAP1, DPOST, REP1, RHI1, WQ1, UI1, CPY1, MK1, MOK1, RWB1.
    subst ms1.
    pose proof CPOST as ((_ & _ & _ & _ & LR1 & _) & _).
    pose proof DPOST as (_ & SWd1 & _).

    assert (RH1 : RHND m' d1 LBL1 g1).
    { refine (conj REP1 (conj HEAP1 (conj (conj RHI1 MOK1) (conj (conj RWB1 (conj WQ1 UI1)) (conj CPY1 (conj DPOST
                (conj _ _))))))).
      - exact (GzEAKeepLoad.gz_skip_m_ea strerr f H0G sfuel f g (ZHooksS.gs0 d) (rc1, g1) gh1 EA E1).
      - exact (proj1 (GzReadSzPf.skip_sz ZHooksD.G0 f sfuel f g HSZ (GzReadSzPf.rhinv_want g RHI) _ _ _ E1)). }

    assert (BK : GzCallP.gz_bkeep d d1 LBL (gzfp (Lof d LBL) p g)).
    { apply (GzReadLoopInv1bU.rl1_bkeep_of_dropped d d1 LBL p g LR).
      - pose proof (GzBmapLawsInstP.rheap_nodup_U st (LB ++ LBL) m RHP) as NDA.
        rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA).
      - intros x e Lx. destruct (DROP x e Lx) as [K1|IX]; [left; exact K1|].
        destruct (N.eq_dec x (gz_self g)) as [EX|NX]; [left|right; exact (conj IX NX)].
        pose proof REP1 as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 &
                            zr2 & (k & Ek & _) & _).
        exact (rsk_self_kept d d1 LBL1 g g1 k x e LR1 Ek SELF1 FRESH IDS' EX Lx). }

    destruct TB as (rF & ghF & EF & TF).
    assert (MONO : forall r2 gh2, K (rc1, g1) H0G gh1 = Prog.MRet (r2, gh2) -> ZHooksS.gs_tick gh1 <= ZHooksS.gs_tick gh2).
    { intros r2 gh2 E2.
      destruct (HKrun (rc1, g1) (conj RHE1 RW1) gh1 SW1) as (r3 & gh3 & es3 & E3 & _ & _ & _ & T3 & N3 & _).
      rewrite E3 in E2. injection E2 as _ <-. rewrite T3.
      assert (E5 : GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh1) es3
                   = ZHooksS.gs_tick gh1 + Z.of_nat (GzRunS.gz_ntick es3)).
      { unfold GzRunFacts.gz_tick_end.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; clear - ET AL0 N1 N3 HN2 TK1 HTW;
          unfold GzReadP.GZREAD_TICKS_S, GzReadPW2.GZREAD_TICKS_W in *; lia. }
      rewrite E5. pose proof (Nat2Z.is_nonneg (GzRunS.gz_ntick es3)) as NN. clear - NN. lia. }
    assert (EX2 : exists r' gh', K (rc1, g1) H0G (ZHooksS.gs0 d1) = Prog.MRet (r', gh')).
    { destruct (HKrun (rc1, g1) (conj RHE1 RW1) (ZHooksS.gs0 d1) SWd1) as (r4 & gh4 & es4 & E4 & _).
      exists r4, gh4. exact E4. }
    destruct (GzReadLoopInv1bU.rl1_tickb_step (fun hk => SKIPM hk sfuel g) (fun a hk => K a hk) (ZHooksS.gs0 d)
                (rc1, g1) gh1 rF ghF d1 (DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S) EF TF E1 LA
                ltac:(rewrite LS, S1; reflexivity) ltac:(rewrite LC, C1; reflexivity) LY LE (HKlfr (rc1, g1)) EX2 MONO)
      as (TKP & TB1).

    assert (IK1 : INVK m' st1 d1 LBL1 fc1 g1).
    { apply (H_CALLEE m st d LBL fc g m' st1 d1 LBL1 fc1 g1 (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a)
               IK RH BA).
      - intros a [Ha|[]]. left. exact Ha.
      - intros a Hb [Hw|[]]. exfalso. exact (BA a Hb Hw).
      - exact CPOST.
      - exact BK.
      - exact LKEEP.
      - intros x e Hx Lx1. destruct (FRESH x e Lx1) as [L0|HB]; [exact L0| lia].
      - exact RH1.
      - exact SELF1.
      - intros b0 Hb0. pose proof (Permutation_in _ PM1 Hb0) as Hk.
        destruct (GzRunFacts.gz_kept_incl es1 (gz_blks g) b0 Hk) as [Ho|Hg]; [left; exact Ho| right].
        exact (GzLiftSeqP.gzl_granted_ge es1 (DState.d_alloc_n d) (gz_blks g) [] EV1 AL0 HT b0 Hg).
      - exact LS.
      - exact LC.
      - rewrite LA, ET. lia.
      - exact TKP.
      - exact MK1. }
    assert (INV1 : INVR m' st1 d1 LBL1 fc1 g1 []).
    { refine (conj IK1 (conj RH1 (conj (rsk_bufr m m' [] BU _) (conj _ (H_BAPART m' st1 d1 LBL1 fc1 g1 IK1 RH1))))).
      - exact (H_BUFKEEP m st d LBL fc g m' st1 d1 LBL1 fc1 (fun a => gzfp (Lof d LBL) p g a \/ GzReadP.no_buf a)
                 IK RH BA (fun a Ha => match Ha with or_introl H => H | or_intror H => False_ind _ H end) CPOST).
      - destruct PO as ((PL1 & PL2) & PS0). cbn [length Z.of_nat] in PS0.
        assert (PT0 : GzRdPreProofs.PT GzBoundS.GZ_BND g).
        { unfold GzRdPreProofs.PT. split; [exact PL1|]. split; [exact PL2|]. clear - PS0. lia. }
        assert (E1' := E1). unfold GzReadM.gz_skip_m in E1'.
        pose proof (GzRdPreProofs.ps_skip_loop GzBoundS.GZ_BND sfuel f g (ZHooksS.gs0 d) (rc1, g1) gh1
                      ltac:(unfold GzBoundS.GZ_BND; lia) HFJ HFU PT0 E1') as (Q1 & Q2 & Q3).
        cbn [snd] in Q1, Q2, Q3.
        unfold GzReadLoopInvU.POSR, GzBoundS.gz_lowU. cbn [length Z.of_nat].
        clear - Q1 Q2 Q3. split; [split|]; lia. }
    exact (HCONT rc1 g1 gh1 d1 st1 LBL1 fc1 m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 E1 INV1 TB1).
  Qed.

  #[local] Abbreviation MAINMS := (GzReadLoopInvU.MAINMS sp gp tp p s7 s8 s9 s10 s11).
  #[local] Abbreviation RETMS := (GzReadLoopInvU.RETMS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  #[local] Abbreviation SKIPMS := (GzReadLoopInvU.SKIPMS sp gp tp p b len s7 s8 s9 s10 s11).
  #[local] Abbreviation TICKB := (GzReadLoopInvU.TICKB d0).

   
  Lemma rsk_skip_okR :
    forall {Bt : Type} (K : (Z * gzst) -> GH -> SMG Bt) (Q : Bt * DS -> PState -> machine_state -> Prop)
           (n2 j2 : Z) (own2 : (Z * gzst) -> list N) (R2 : (Z * gzst) -> Bt -> list N -> Prop),
      (forall r1, GzReadRun.gz_rhinvE (snd r1) /\ GzReadRun.gz_rdW (snd r1) ->
         GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (K r1) (own2 r1) (R2 r1)) ->
      (forall r1, GzRunFacts.gz_lfr ZHooksD.G0 (K r1)) ->
      n2 <= 2^30 ->
      (forall g1 d1 st1 LBL1 fc1 m' ms1,
         INVR m' st1 d1 LBL1 fc1 g1 [] -> gz_skip g1 = 0 -> MAINMS ms1 len b 0 m' fc1 ->
         TICKB (K (0, g1)) d1 ->
         implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (0, g1)) d1) st1 Q ms1) ->
      (forall rc1 g1 d1 st1 LBL1 fc1 m' ms1,
         rc1 = -1 -> INVR m' st1 d1 LBL1 fc1 g1 [] -> RETMS ms1 0 m' fc1 ->
         TICKB (K (rc1, g1)) d1 ->
         implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K (rc1, g1)) d1) st1 Q ms1) ->
      forall (sfuel : nat) (g : gzst) (d : DS) (st : PState) (LBL : list block) (fc : bv 32) (m : mem) (ms : machine_state),
        INVR m st d LBL fc g [] -> DState.d_alloc_n d + GzReadSUW.GZSKIP_TICKS_WU < 2^31 -> 0 < gz_skip g ->
        (GzRdSFuel.GZ_RD_SFUEL g <= sfuel)%nat ->
        GzReadFuelSPf.fj g (ZHooksS.gs0 d) ->
        SKIPMS ms (gz_skip g) m fc ->
        TICKB (fun hk => ZIface.sbind (SKIPM hk sfuel g) (fun r => K r hk)) d ->
        implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (SKIPM hk sfuel g) (fun r => K r hk)) d) st Q ms.
  Proof using H_ENTRY H_SKIP H_CALLEE H_BAPART H_BUFKEEP.
    intros Bt K Q n2 j2 own2 R2 HKrun HKlfr HN2 KOK KERR sfuel g d st LBL fc m ms HI HT9 HS HSF HFJ HMS HT.
    pose proof H_ENTRY as (Ep & PM8 & Eplo & Eimg & Elo & Esp & Elen & _ & _ & _ & _ & _ & _ & _ & EF & _).
    assert (Cp : 0 <= p < 2^64) by (clear - Ep Eplo Elo Esp; lia).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof HI as (IK & HR & _ & PO & _).
    pose proof HR as (_ & _ & (RHI & _) & _).
    pose proof (GzRdPreProofs.pp_have_le g RHI) as HL.
    assert (HSR : 0 < gz_skip g < 2^64).
    { destruct PO as ((PL1 & PL2) & PS0). cbn [length Z.of_nat] in PS0. unfold GzBoundS.GZ_BND in PS0.
      clear - HS PL2 PS0 HL. lia. }
    destruct HMS as (F' & ra' & t0 & t1 & t2 & x9 & a3 & a4 & a5 & a6 & a7 & x20 & x21 & x22 & t3 & t4 & t5 & t6 & Ems).
    subst ms.
    eapply implM_evt; [| intros ms1 H1; exact H1].
    apply (GzReadWalkU.gr_40s _ p (gz_skip g)); [exact HSR|].
    apply Exec.evt_done.
    refine (rsk_call Bt K Q n2 j2 own2 R2 HKrun HKlfr HN2 sfuel g d st LBL fc m (wz GzReadWalkU.GR_4c) t0 t1 t2
              (wz p) x9 (wz p) (wz b) (wz len) a3 a4 a5 a6 a7 (wz len) (wz b) x20 x21 x22 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F' HI HS HSF HFJ HT9 _ _ HT _).
    - apply unsigned_lit. exact Cp.
    - vm_compute. reflexivity.
    - intros rc1 g1 gh1 d1 st1 LBL1 fc1 m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 E1 HI1 HT1.
      rewrite rsk_ret_4c.
      assert (E1' := E1). unfold GzReadM.gz_skip_m in E1'.
      eapply implM_evt; [| intros ms1 H1; exact H1].
      destruct (rsk_skip_loop_rc f f sfuel g (ZHooksS.gs0 d) (rc1, g1) gh1 E1') as [(Hr & Hs0)| Hr];
        cbn [fst snd] in Hr; subst rc1.
      + cbn [snd] in Hs0.
        apply (GzReadWalkU.gr_4c _ 0); [lia | lia |].
        apply GzReadWalkU.gr_54.
        apply Exec.evt_done.
        refine (KOK g1 d1 st1 LBL1 fc1 m' _ HI1 Hs0 _ HT1).
        unfold GzReadLoopInvU.MAINMS. do 17 eexists. reflexivity.
      + apply GzReadWalkU.gr_4cm1.
        apply GzReadWalkU.gr_1b4.
        pose proof HI1 as (IK1 & _).
        destruct (GzReadLoopInv1bU.rl1_inv_mem Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                    m' st1 d1 LBL1 fc1 g1 IK1) as (MI1 & _ & _ & STK1).
        rewrite (unsigned_lit (bv_unsigned sp + -80)) in STK1 by lia.
        destruct (GzReadLoopInv1bU.rl1_inv_frame Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1
                    m' st1 d1 LBL1 fc1 g1 IK1) as (j & FR1).
        apply (GzReadWalkU.gr_epi _ (bv_unsigned sp) lo j ra s0 s1 s2 s3 s4 s5 s6); [exact MI1 | exact STK1 | lia
          | exact FR1 |].
        intros _.
        apply Exec.evt_done.
        rewrite (Z_to_bv_bv_unsigned sp).
        refine (KERR (-1) g1 d1 st1 LBL1 fc1 m' _ eq_refl HI1 _ HT1).
        unfold GzReadLoopInvU.RETMS. do 15 eexists. reflexivity.
  Qed.

   
  Theorem gz_read_skip_okU :
    @GzReadLoopInvU.SKIP_OK_stmt rc Dr d0 LB LBL0 ra sp gp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      m1 f.
  Proof using H_ENTRY H_SKIP H_CALLEE H_BAPART H_BUFKEEP.
    unfold GzReadLoopInvU.SKIP_OK_stmt. intros Bt K Q n2 j2 own2 R2 H1 H2 H3 H4 H5 sfuel g d st LBL fc m ms HI ED.
    apply (rsk_skip_okR (Bt:=Bt) K Q n2 j2 own2 R2 H1 H2 H3 H4 H5 sfuel g d st LBL fc m ms HI).
    pose proof H_ENTRY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HTW & _).
    rewrite ED. unfold GzReadSUW.GZSKIP_TICKS_WU, GzReadPW2.GZREAD_TICKS_W in *. clear - HTW. lia.
  Qed.
End ReadSkipCallU.
