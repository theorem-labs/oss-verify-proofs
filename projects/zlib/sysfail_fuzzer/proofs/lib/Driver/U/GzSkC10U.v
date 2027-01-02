(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzWriteRun LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzStateRebuildP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzRepsCFrame GzReadFrameHU GzRewindU GzRewindCaseU F_tramp_sys_lseek.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU GzSeekSUK GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepSU ArmStmtSU GzRheapLawsU GzCallInstSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres GzTsysLawsU GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkW4U GzSkW6U GzSkW11U GzSkC1U GzSkC2U GzSkC3U GzSkC4U GzSkC5U GzSkC7U GzSkC9U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).

Local Ltac cpred :=
  cbn [fst snd GzSeekM.gz_seek_copy gz_set_pos gz_set_avail_in gz_set_errmsg gz_set_msg gz_set_err gz_set_skip
       gz_set_past gz_set_eof gz_set_have
       gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_direct gz_junk
       gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_msg gz_next_in
       gz_avail_in gz_next_out gz_avail_out gz_strm].

 
Local Ltac evt_nest :=
  match goal with |- evt ?segs ?Q ?ms => apply (evt_cut segs (evt segs Q) Q ms); [| intros ?ms' ?H; exact H] end.

Lemma seek_copy_blks : forall g pos, gz_msg g = GzNoMsg -> gz_blks (GzSeekM.gz_seek_copy g pos) = gz_blks g.
Proof. intros g pos Em. unfold gz_blks. cpred. rewrite Em. reflexivity. Qed.

Lemma gz_same_blocks_seek_copy : forall g pos, GzStateRebuildP.gz_same_blocks g (GzSeekM.gz_seek_copy g pos).
Proof. intros g pos. unfold GzStateRebuildP.gz_same_blocks. cpred. repeat split. right. reflexivity. Qed.

Lemma gzrest_seek_copy : forall (m : mem) L p g pos pa ia oa,
  gz_mode g = GZ_READ ->
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g pa 0 ia oa ->
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p (GzSeekM.gz_seek_copy g pos) pa 0 ia oa.
Proof.
  intros m L p g pos pa ia oa Hm (Hpb & Hpc & Hmsg & Hbuf & Hs).
  split; [exact Hpb|]. split; [exact Hpc|]. split; [unfold msg_ok; cpred; reflexivity|].
  split; [| exact Hs].
  intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split.
  - replace (gz_in_live (GzSeekM.gz_seek_copy g pos)) with (0, 0)
      by (unfold gz_in_live; cpred; destruct (gz_next_in g); reflexivity).
    exact (buf_ok_empty psegsUS m L _ _ _ _ Hi).
  - replace (gz_out_live (GzSeekM.gz_seek_copy g pos)) with (0, 0)
      by (unfold gz_out_live; cpred; rewrite Hm; reflexivity).
    exact (buf_ok_empty psegsUS m L _ _ _ _ Ho).
Qed.

Lemma ranges_seek_copy : forall g pos, gz_ranges g -> -2^63 <= pos < 2^63 -> 0 <= pos <= GZ_OFF_MAX ->
  gz_ranges (GzSeekM.gz_seek_copy g pos).
Proof.
  intros g pos H Hp Hp2. unfold gz_ranges, gz_posbound, gz_bytes_ok in *. cpred.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                 & H19 & H20 & H21 & (B1 & _ & B3 & B4) & _).
  split; [unfold gz_u32; lia|]. split; [exact Hp|].
  split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [exact H7|].
  split; [exact H8|]. split; [exact H9|]. split; [exact H10|]. split; [exact H11|].
  split; [unfold gz_s32; lia|]. split; [unfold gz_s32; lia|].
  split; [exact H14|]. split; [exact H15|]. split; [exact H16|]. split; [exact H17|].
  split; [unfold gz_s64; lia|]. split; [unfold gz_s32, Z_OK; lia|]. split; [unfold gz_u32; lia|].
  split; [exact H21|].
  split; [exact (conj B1 (conj I (conj B3 B4)))|].
  split; [split; lia| lia].
Qed.

 
Section SkPostW.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis HB : forall st LB m k, RHEAP st LB m -> In k LB -> 0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, RHEAP st LB m -> GzSkC2U.sk_in_blks LB a -> ~ GzSkC2U.sk_xsys sched_fp (Z_to_bv 64 RATPS) a.
  Hypothesis HRT : forall st LB m m', RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ GzSkC2U.sk_in_blks LB (bv_unsigned x) ->
       ~ GzSkC2U.sk_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) -> m' x = m x) -> RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, rauxv_okS m B -> RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ GzSkC2U.sk_in_blks LB (bv_unsigned x)
                       /\ ~ GzSkC2U.sk_tsys (Z_to_bv 64 RATPS) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> rauxv_okS m' B.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsUS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    rpresS LB sp X m m'.
  Hypothesis HSF : forall m m' d, sched_rep m d -> wmono psegsUS m m' -> (forall x : word, sched_fp (bv_unsigned x) -> m' x = m x) ->
    sched_rep m' d.
  Hypothesis HSB : forall a, sched_fp a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, sched_fp a -> ~ GzSkC2U.sk_tsys (Z_to_bv 64 RATPS) a.
  Hypothesis HSD : forall m (d d' : DS), sched_rep m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> sched_rep m d'.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 RATPS) + 4 <= ATOP.
  Hypothesis HBMI : forall bl LBL x k, bmapS bl LBL x = Some k -> In k LBL.

  Lemma seek_post_nfW :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m' : mem) (st : PState) (d d' : DS) (LB LBL : list block) (p : Z)
           (g g' : gzst) (lo B D W r : Z),
      @GzSeekPS.gz_seek_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep
        gz_infrep D GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      0 <= W <= D ->
      munch [(bv_unsigned sp - W, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
             (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m' ->
      wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
      sys_cells psegsUS AddrUS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d')) ->
      rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d')))] ->
      DState.d_blocks d' = DState.d_blocks d -> DState.d_alloc_n d' = DState.d_alloc_n d ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      gzrep psegsUS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d) LBL) p g' ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g' LBL ->
      (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g') ->
      (gz_mode g' = GZ_WRITE -> gz_have g' = 0 /\ GzCallP.gz_whinv psegsUS m' (bmapS (DState.d_blocks d) LBL) p g') ->
      GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
        gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B ((r, g'), d') st
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (ret_pc ra) fc None m' (seg_rom psegsUS)).
  Proof using rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S gz_defrep gz_infrep HB HAX HRT HAT HRX HSF HSB HSA HSD HTLS HBMI.
    intros until r. intros Hpre HD MU' WM' MI' ST' SC' ERR' HDB HDA HDS HDC Hrep' Hheap' Hrd' Hwr'.
    destruct Hpre as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    subst tp.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    assert (FRB : ATOP <= bv_unsigned sp - W) by (clear - HATL HLOD HD; lia).
    pose proof Hheap as Hheap0.
    destruct Hheap0 as (_ & HIN & _).
    assert (HSELF : forall a, p <= a < p + 248 -> GzSkC2U.sk_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct HS as (k0 & HL1 & HA1 & HN1).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-.
      exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
    assert (HBLK : forall a, GzSkC2U.sk_in_blks (LB ++ LBL) a -> 0 <= a < ATOP).
    { intros a (k & Hk & Hr). destruct (HB _ _ _ k HR0 Hk) as (B0 & B1 & B2). lia. }
    assert (PSP : p + 248 <= bv_unsigned sp - W).
    { destruct (HBLK p (HSELF p ltac:(lia))). destruct (HBLK (p + 247) (HSELF (p + 247) ltac:(lia))). lia. }
    unfold GzSeekSUK.gz_seek_postK. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    apply GzSkC2U.seek_post_last9;
      [| intros k _; reflexivity
       | intros x e k _ _ Hk; exact (HBMI _ _ _ _ Hk)
       | intros b _ _; rewrite HDB; reflexivity ].
    split; [reflexivity|].
    rewrite HDB.
     
    assert (AGR : forall x : word, bv_unsigned x < ATOP -> ~ GzSkC2U.sk_in_blks (LB ++ LBL) (bv_unsigned x) ->
                  ~ GzSkC2U.sk_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) -> m' x = m x).
    { intros x Hx Hb Hn. apply MU'. unfold GzSkC2U.sk_tsys in Hn. cbn [outside].
      split; [clear - Hx FRB; lia|]. split; [intro; apply Hn; left; lia|]. split; [intro; apply Hn; right; lia|].
      split; [intro; apply Hb, HSELF; lia|]. split; [intro; apply Hb, HSELF; lia| exact I]. }
    split.
    { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj HFRM HBRK)| rewrite HDA, HDB; exact (conj HND HIDS)]].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { eapply HAT; [exact HAUX| exact HR0| exact WM'|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGR x Hx Hb Hn)|].
        apply MU'. cbn [outside]. unfold PLAN_TAB, SYS_END in *.
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      split. { eapply HRT; [exact HR0| exact WM'|]. intros x Hx Hb Hn. exact (AGR x Hx Hb Hn). }
      split. { rewrite HDB. exact HL0. }
      split.
      { eapply HRX; [exact HATL| intros k Hk; destruct (HB _ _ _ k HR0 Hk) as (_ & _ & HK); exact HK| exact WM'|].
        intros x Hlo Hn. apply MU'. unfold GzCallP.gz_xsys in Hn. cbn [outside].
        split; [clear - Hlo HLOD HD; lia|]. split; [intro; apply Hn; right; left; lia|].
        split; [intro; apply Hn; right; right; left; lia|].
        split; [intro; apply Hn; left; left; lia|]. split; [intro; apply Hn; left; left; lia| exact I]. }
      split. { exact SC'. }
      split. { exact ERR'. }
      split.
      { eapply HSD; [eapply HSF; [exact HSCH| exact WM'|]| exact HDS| exact HDA| exact HDC].
        intros x Hx. destruct (HSB _ Hx) as [Hx0 Hx1]. apply AGR; [lia| | exact (HSA _ Hx)].
        intro Hb. apply (HAX _ _ _ _ HR0 Hb). right. exact Hx. }
      { intros k Hk. left. exact Hk. } }
    split; [exact Hrep'|]. split; [exact Hheap'|]. split; [exact Hrd'| exact Hwr'].
  Qed.
End SkPostW.

 
Local Ltac post_nfW w :=
  eapply (@seek_post_nfW _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
            SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC) with (W := w);
  try first [ exact GzRheapLawsU.gz_rheap_below_U
            | exact GzRewindU.rw_heap_apart_xsys
            | exact GzTsysLawsU.gz_rheap_tsys_U
            | exact GzTsysLawsU.gz_rauxv_tsys_U
            | exact GzRpresLawsU.gz_rpres_xU
            | exact GzCallInstSU.gz_sched_frameSU
            | exact GzCallInstSU.gz_sched_belowSU
            | exact GzTsysLawsU.gz_sched_apart_tsys_U
            | exact GzRewindU.rw_sched_dstate
            | exact GzRewindU.rw_tsys_below
            | exact LibBlkMap.bmap_In ].

Section SkCopyN.
  Context {rc : runConstT}.

  Lemma gzseek64_copy_nomsg_post :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B disp pos r : Z) (s' : SysState.sysS),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
      SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
        SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') -> r <> -1 ->
      gz_msg g = GzNoMsg ->
      @GzSeekSU.gz_seek_preU rc psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
        GzSkStackU.GZSEEK64_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      GzBoundS.gz_bndU g ->
      implM psegsUS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzseek64) fc None m (seg_rom psegsUS)).
  Proof using rc.
    intros until s'. intros Ha1 Ha2 Hw32 HP HL HR Em HpreU HBND.
    assert (CK : GzSkC3U.seek_ok_checks g whence)
      by (apply (GzSkC3U.plan_checks g offset whence); rewrite HP; discriminate).
    assert (HF : gz_msg_freed g = None) by (unfold gz_msg_freed; rewrite Em; reflexivity).
    apply (GzSkC1U.seek_copy_ok_implM g offset whence disp pos d st _ _ r s' HP HL HR HF).
    destruct (GzRewindCaseU.rewind_lsfail_d d (DslZlibS.zt_errno (DState.d_t d)) s') as (D1 & D2 & D3 & D4 & D5 & D6).
    pose proof (GzRewindCaseU.sys_lseek_ok_range _ _ _ _ _ _ _ _ HL HR) as HRr.
    destruct HpreU as [Hpre HPU].
    rewrite GzSkStackU.GZSEEK64_STACK_SU_val in Hpre.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    assert (Ema : ma = 0) by (destruct Hrest as (_ & _ & Hmsg & _); unfold msg_ok in Hmsg; rewrite Em in Hmsg; exact Hmsg).
    subst ma.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HSELFB : forall a, p <= a < p + 248 -> 0 <= a < ATOP)
      by (intros a Ha; apply (GzSkC7U.ownfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PLO : p + 248 <= lo) by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL H0; lia).
    assert (PSP : p + 248 <= bv_unsigned sp - 32) by (clear - PLO HLOD; lia).
    assert (PSP48 : p + 248 <= bv_unsigned sp - 48) by (clear - PLO HLOD; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3U.ranges_past g HRG) as HPa.
    pose proof (GzSkC3U.ranges_pos g HRG) as Hxp.
    pose proof (GzSkC3U.ranges_fd g HRG) as Hfd.
    pose proof (GzSkC3U.ranges_have g HRG) as Hhv.
    destruct (GzSkC4U.bnd_room g HBND Hhv) as (Hxl & Hsk & Hsum).
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5U.signed_range).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3U.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3U.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (LOSP48 : lo + 48 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (LO80 : lo + 80 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (HPA : p mod 8 = 0) by (destruct HPU as [_ HPA]; exact HPA).
    assert (K0 : exists k, In k (LB ++ LBL) /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k).
    { destruct HS as (k0 & HL1 & HA1 & HN1). destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-. exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
    destruct K0 as (k0 & HK0 & HKA & HKN).
    assert (PSY : p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (PLAN_TAB AddrUS.d_fabsent)) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (SYS_END AddrUS.d_fabsent) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindU.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (PLAN_TAB AddrUS.d_fabsent)) HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. left. assert (PT : PLAN_TAB AddrUS.d_fabsent < SYS_END AddrUS.d_fabsent) by (unfold PLAN_TAB, SYS_END; lia).
        clear - H0 H1 PT; lia. }
    assert (PER : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { rewrite HTPR.
      destruct (Z_le_gt_dec (p + 248) (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP))) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindU.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP)))
                       HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. right. clear - H0 H1; lia. }
    subst a0 a1 a2.
    rewrite (GzSkC3U.plan_after_checks g offset whence CK) in HP.
    refine (GzSkC4U.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI _ _ HSP16 HPU Hxl Hsk Hsum).
    -  
      intros HOV. rewrite HOV in HP. discriminate.
    - intros HGf a2' a5' a6' m' j MU WM MI' FR ST' Hc'.
      destruct (GzSkW6U.ovf_pass_facts (GzSkC3U.seek_pos0 g whence) offset (gz_pos g) Ho
                  ltac:(rewrite GzSkC4U.pos0_s64; apply GzSkC4U.pos0_gt; assumption)
                  ltac:(rewrite GzSkC4U.pos0_s64; exact HGf)) as [P0 P3].
      rewrite GzSkC4U.pos0_s64 in P0, P3.
      rewrite HGf in HP. cbv beta iota zeta in HP.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC;
        [| destruct (_ <? gz_pos g); [destruct (gz_mode g =? GZ_READ)|]; discriminate].
      apply andb_prop in EC as [EM EH]. apply Z.eqb_eq in EM, EH.
      injection HP as Edisp Epos. rewrite Epos in Edisp, P0, P3 |- *. subst disp.
      assert (Hpos0 : 0 <= pos <= GzSeekM.GZ_OFF_MAX) by (unfold GzSeekM.GZ_OFF_MAX; clear - P0; lia).
      assert (Hpos : -2^63 <= pos < 2^63) by (unfold GzSeekM.GZ_OFF_MAX in Hpos0; clear - Hpos0; lia).
      assert (HPIN : 0 <= pos <= GZ_OFF_MAX) by (unfold GZ_OFF_MAX; unfold GzSeekM.GZ_OFF_MAX in Hpos0; clear - Hpos0; lia).
      assert (Hroom : -2^63 <= pos - (gz_pos g + gz_have g)).
      { destruct (GzBoundS_proof.gz_room g 0 HBND Hhv ltac:(lia)) as (_ & _ & _ & _ & R5).
        exact (R5 pos (proj1 Hpos0)). }
      assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite EM; apply Z.eqb_refl).
      assert (SC' : sys_cells psegsUS AddrUS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d))).
      { eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU WM)
                                 | intros ?a ?Ha; cbn [outside]; split; [clear - Ha HSEP2; lia| exact I]
                                 | exact HSYS]. }
      assert (ERR' : rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
      { eapply rw_cells_transport; [exact HERR| exact MU| exact WM|]. cbn [disjoint_from]. simpl_sizes.
        clear - HSEP1; lia. }
      assert (SE1 : errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp) by (clear - HSEP1; lia).
      assert (SE2 : SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)
        by (clear - HSEP2; lia).
       
      evt_nest.
      eapply (GzSkW11U.seek_copy_ok_to_err ra gp tp t0 t1 t2 s0 a2' a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
                r s' _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sys_lseek.tramp_sys_lseekSU_spec Hp HPH EM Hrdb EH Hfd Hhv Hxp Hc' L1 L2 L3 L4 FR ST'
                LO0 LOSP48 SPHI PSP48 PSY PER SC' ERR' MI' SE1 SE2 HSEP3 HTP HL HR HRr Hpos0 P3 Hroom).
      intros t0' t1' t2' a3' a4' a5'' a6'' a7' t3' t4' t5' t6' m2 e2 MU2 WM2 MI2 ST2 FR2 SC2 Ee2 ERR2 Hc2.
      rewrite Ee2 in ERR2.
       
      evt_nest.
      eapply (GzSkW11U.seek_copy_err_nomsg gp tp t0' t1' t2' a3' a4' a5'' a6'' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6' F fc m2 p g pa ia oa _ st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra
                _ Hp HPA PLO Hc2 L1 L2 L3 L4 FR2 ST2 LO80 SPHI MI2).
      intros w0 w1 w2 wa0 wa1 wa2 wa3 wa4 wa5 wa6 wa7 w3 w4 w5 w6 m3 MU3 WM3 MI3 ST3 FR3 Hc3.
       
      eapply (GzSkW11U.seek_copy_ok_from_err gp tp w0 w1 w2 wa0 wa1 wa2 wa3 wa4 wa5 wa6 wa7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                w3 w4 w5 w6 F fc m3 p g pa ia oa _ st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra
                _ Hp PSP48 EM Hrdb EH Hc3 L1 L2 L3 L4 FR3 ST3 LO0 LOSP48 SPHI MI3).
      intros v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 m4 MU4 WM4 MI4 ST4 Hc4.
       
      assert (MU24 : munch [(bv_unsigned sp - 80, bv_unsigned sp - 32); (p, p + 152); (p + 160, p + 176)] m2 m4).
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
        rewrite (MU4 x ltac:(cbn [outside]; split; [exact H2| split; [exact H3| exact I]])).
        apply MU3. cbn [outside]. split; [clear - H1; lia| split; [clear - H2; lia| exact I]]. }
      pose proof (wmono_trans psegsUS m2 m3 m4 WM3 WM4) as WM24.
       
      assert (MUC : munch [(bv_unsigned sp - 80, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                           (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m4).
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & H4 & H5 & _).
        rewrite (MU24 x ltac:(cbn [outside]; split; [clear - H1; lia| split; [exact H4| split; [exact H5| exact I]]])).
        unfold LSEEK_DEPTH in MU2.
        rewrite (MU2 x ltac:(cbn [outside]; split; [clear - H1; lia| split; [exact H2| split; [exact H3|
                                                     split; [exact H4| split; [exact H5| exact I]]]]])).
        apply MU. cbn [outside]. split; [clear - H1; lia| exact I]. }
      pose proof (wmono_trans psegsUS m m' m2 WM WM2) as WM02.
      pose proof (wmono_trans psegsUS m m2 m4 WM02 WM24) as WMC.
      assert (SC4 : sys_cells psegsUS AddrUS.d_fabsent m4 s').
      { eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU24 WM24)
                                 | intros ?a ?Ha; cbn [outside];
                                   split; [clear - Ha HSEP2; lia| split; [clear - Ha PSY; lia| split; [clear - Ha PSY; lia| exact I]]]
                                 | exact SC2]. }
      assert (ERR4 : rw_cells psegsUS m4 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
      { eapply rw_cells_transport; [exact ERR2| exact MU24| exact WM24|]. cbn [disjoint_from]. simpl_sizes.
        clear - HSEP1 PER; lia. }
      post_nfW 80.
      + exact Hpre.
      + clear; lia.
      + exact MUC.
      + exact WMC.
      + exact MI4.
      + exact ST4.
      + rewrite D1. exact SC4.
      + rewrite D2. exact ERR4.
      + first [exact D4 | exact D3 | exact D5 | exact D6].
      + first [exact D3 | exact D4 | exact D5 | exact D6].
      + first [exact D5 | exact D3 | exact D4 | exact D6].
      + first [exact D6 | exact D3 | exact D4 | exact D5].
      + assert (AGR : forall a, (p <= a < p + 248 \/ gz_blks_fp (LibBlkMap.bmap (d_blocks d) LBL) (gz_owned g) a) ->
                      ~ gz_state_w p a -> m4 (wa a) = m (wa a)).
        { intros a Hd Hn.
          assert (KB : exists k, In k (LB ++ LBL) /\ blk_addr k <= a < blk_addr k + blk_size k).
          { destruct Hheap as (_ & HIN & _). destruct Hd as [Hd | (b & k & Hb & HLb & Hr)].
            - exists k0. split; [exact HK0| clear - HKA HKN Hd; lia].
            - destruct (HIN b (GzSkC7U.in_tl (gz_blks g) b Hb)) as (k1 & HL1 & HI1).
              rewrite HLb in HL1. injection HL1 as <-.
              exists k. split; [apply in_or_app; right; exact HI1| clear - Hr; lia]. }
          destruct (GzSkC7U.ownfp_below st LB LBL m _ p g a HR0 Hheap HS Hd) as [A0 A1].
          destruct (GzSkC9U.heap_not_tsys st (LB ++ LBL) m a HR0 KB) as [N1 N2].
          apply MUC. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
          rewrite EW. cbn [outside]. unfold gz_state_w in Hn. rewrite HTPR.
          split; [clear - A1 HATL HLOD; lia| split; [exact N1| split; [exact N2|
            split; [clear - Hn; lia| split; [clear - Hn; lia| exact I]]]]]. }
        eapply (GzStateRebuildP.gzrep_rebuild psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m m4 _ p g
                 (GzSeekM.gz_seek_copy g pos) pa 0 ia oa _ st0 jk hw ef rs fn _ no ao pad1 pad2 zr1 zr2
                 GzReadFrameHU.grfh_def_heap_frame_ok GzReadFrameHU.grfh_inf_heap_frame_ok Hrep
                 (gz_same_blocks_seek_copy g pos) (gzrest_seek_copy m _ p g pos pa ia oa EM Hrest)
                 (ranges_seek_copy g pos HRG Hpos HPIN)).
        * intros Hb. exact (Hbf Hb).
        * left. exact EM.
        * exact L1.
        * exact L2.
        * exact L3.
        * exact L4.
        * exact WMC.
        * exact AGR.
        * exact Hc4.
      + unfold gz_in_heap. rewrite (seek_copy_blks g pos Em). exact Hheap.
      + intros _. exact (GzSeekM.gz_rhinv_seek_copy g pos (Hrd EM)).
      + intros HW. exfalso. change (gz_mode g = GZ_WRITE) in HW. rewrite EM in HW. unfold GZ_READ, GZ_WRITE in HW. clear - HW; lia.
  Qed.
End SkCopyN.
