(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkStackU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzErrorS GzReadM GzPathS LibBlkMap LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP ZliftSKitP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU GzSeekSUK GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzStateRebuildCU GzRepsC GzReadFrameHU GzRewindU GzRewindCaseU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocE RMallocTree RMallocRep SchedRepSU ArmStmtSU F_tramp_sys_lseek.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSkW4U GzSkW6U GzSkW11U GzSkC1U GzSkC3U GzSkC4U GzSkC5U GzSkC7U GzSkC10U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Local Ltac cpred :=
  cbn [fst snd GzSeekM.gz_seek_copy gz_set_pos gz_set_avail_in gz_set_errmsg gz_set_msg gz_set_err gz_set_skip
       gz_set_past gz_set_eof gz_set_have
       gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_direct gz_junk
       gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_msg gz_next_in
       gz_avail_in gz_next_out gz_avail_out gz_strm].

 
Local Ltac evt_nest :=
  match goal with |- evt ?segs ?Q ?ms => apply (evt_cut segs (evt segs Q) Q ms); [| intros ?ms' ?H; exact H] end.

 
Lemma blks_copy_reset : forall g pos, gz_blks (GzSeekM.gz_seek_copy g pos) = gz_blks (gz_reset_m g).
Proof. intros g pos. unfold gz_blks, gz_reset_m. cbv zeta. cpred. reflexivity. Qed.

Lemma owned_copy_reset : forall g pos, gz_owned (GzSeekM.gz_seek_copy g pos) = gz_owned (gz_reset_m g).
Proof. intros g pos. unfold gz_owned. rewrite blks_copy_reset. reflexivity. Qed.

 
Lemma gzrest_seek_copy_any : forall (m : mem) L p g pos pa ma ia oa,
  gz_mode g = GZ_READ ->
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g pa ma ia oa ->
  gzrest psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p (GzSeekM.gz_seek_copy g pos) pa 0 ia oa.
Proof.
  intros m L p g pos pa ma ia oa Hm (Hpb & Hpc & Hmsg & Hbuf & Hs).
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

Section SkCopyM.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).
  Hypothesis HFREE : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rfree_stmt_e rc.
  Hypothesis HB : forall st LB m k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> In k LB ->
    0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> GzRewindCaseU.msg_in_blks LB a ->
    ~ GzRewindCaseU.msg_xsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) a.
  Hypothesis HRT : forall st LB m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ GzRewindCaseU.msg_in_blks LB (bv_unsigned x) ->
       ~ GzRewindCaseU.msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x) -> m' x = m x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m B -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ GzRewindCaseU.msg_in_blks LB (bv_unsigned x)
                       /\ ~ GzRewindCaseU.msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m' B.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4 <= ATOP.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsUS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    USpPres.rpres LB sp X m m'.
  Hypothesis HSB : forall a, SchedRepSU.sched_fpSU a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, SchedRepSU.sched_fpSU a -> ~ GzRewindCaseU.msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) a.
  Hypothesis HSD : forall m (d d' : DS), SCHED m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> SCHED m d'.

  Lemma gzseek64_copy_msg_post :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (offset whence lo B disp pos r : Z) (s' : SysState.sysS) (b : N) (sm : list Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
      SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
        SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') -> r <> -1 ->
      gz_msg g = GzMsg b sm ->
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
  Proof using rc HFREE HB HAX HRT HAT HTLS HRX HSB HSA HSD.
    intros until sm. intros Ha1 Ha2 Hw32 HP HLS HR Em HpreU HBND.
    assert (CK : GzSkC3U.seek_ok_checks g whence)
      by (apply (GzSkC3U.plan_checks g offset whence); rewrite HP; discriminate).
    pose proof (GzRewindCaseU.sys_lseek_ok_range _ _ _ _ _ _ _ _ HLS HR) as HRr.
    assert (Herr : gz_err g = 0 \/ gz_err g = -5) by (destruct CK as (_ & E & _); exact E).
    assert (HF : gz_msg_freed g = Some b).
    { unfold gz_msg_freed. rewrite Em. destruct Herr as [E|E]; rewrite E; reflexivity. }
    destruct HpreU as [Hpre HPU].
    rewrite GzSkStackU.GZSEEK64_STACK_SU_val in Hpre.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    subst tp.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & _).
    pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & Hmsg & _).
    unfold msg_ok in Hmsg. rewrite Em in Hmsg. destruct Hmsg as (Hnm & (k & Hk & HkA & HkN) & Hmc).
    pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ HL0 Hk) as Hlk.
    apply (GzSkC1U.seek_copy_msg_implM g offset whence disp pos d st _ _ r s' b (blk_id k) (blk_size k) HP HLS HR HF Hlk).
    pose proof (GzSkC3U.ranges_past g HRG) as HPa.
    pose proof (GzSkC3U.ranges_pos g HRG) as Hxp.
    pose proof (GzSkC3U.ranges_fd g HRG) as Hfd.
    pose proof (GzSkC3U.ranges_have g HRG) as Hhv.
    destruct (GzSkC4U.bnd_room g HBND Hhv) as (Hxl & Hsk & Hsum).
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5U.signed_range).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (FRB : ATOP <= bv_unsigned sp - 80) by (clear - HATL HLOD; lia).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (LOSP48 : lo + 48 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (LO80 : lo + 80 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by (clear - LO0 LO80 SPHI; lia); clear; lia).
    assert (HPA : p mod 8 = 0) by (destruct HPU as [_ HPA]; exact HPA).
    pose proof Hheap as Hheap0. destruct Hheap0 as (HNDB & HIN & HINJ).
    pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as HkL.
    assert (HkR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range (blk_addr k) (blk_size k))
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k HR0); apply in_or_app; right; exact HkL).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range in HkR.
    assert (HSELF : forall a, p <= a < p + 248 -> GzRewindCaseU.msg_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct HS as (k0 & HL1 & HA1 & HN1).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-.
      exists k0. split; [apply in_or_app; right; exact HI2| clear - Ha HA1 HN1; lia]. }
    assert (HBLK : forall a, GzRewindCaseU.msg_in_blks (LB ++ LBL) a -> 0 <= a < ATOP).
    { intros a (k1 & Hk1 & Hr). destruct (HB _ _ _ k1 HR0 Hk1) as (B0 & B1 & B2). clear - Hr B0 B1 B2; lia. }
    assert (PLO : p + 248 <= lo).
    { destruct (HBLK (p + 247) (HSELF (p + 247) ltac:(clear; lia))) as [P2 P3]. clear - P3 HATL; lia. }
    assert (PSP : p + 248 <= bv_unsigned sp - 32) by (clear - PLO HLOD; lia).
    assert (PSP48 : p + 248 <= bv_unsigned sp - 48) by (clear - PLO HLOD; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    assert (APART : forall lo' hi', lo' < hi' ->
                    (forall a, lo' <= a < hi' -> GzRewindCaseU.msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) a) ->
                    p + 248 <= lo' \/ hi' <= p).
    { intros lo' hi' Hlh HT. destruct (Z_le_gt_dec (p + 248) lo') as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec hi' p) as [H0'|H0']; [right; exact H0'|].
      exfalso. apply (HAX st (LB ++ LBL) m (Z.max p lo') HR0);
        [apply HSELF; clear - H0 H0' Hlh; lia| left; apply HT; clear - H0 H0' Hlh; lia]. }
    assert (PSY : p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p)
      by (apply APART; [unfold PLAN_TAB, SYS_END; lia| intros a Ha; left; exact Ha]).
    assert (PER : p + 248 <= errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) \/ errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4 <= p)
      by (apply APART; [lia| intros a Ha; right; exact Ha]).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3U.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3U.bv_of_signed).
    assert (Herr32 : -2^31 <= gz_err g < 2^31) by (clear - Herr; lia).
    assert (Hen : gz_err g <> -4) by (clear - Herr; lia).
    destruct k as [[pid A] n]. cbn [blk_id blk_addr blk_size fst snd] in *. subst A.
    assert (Hma : 0 < ma < 2^64) by (clear - HkR AH; lia).
    subst a0 a1 a2.
    rewrite (GzSkC3U.plan_after_checks g offset whence CK) in HP.
     
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    refine (GzSkC4U.seek_entry_to_ac ra sp gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence
              lo _ Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI _ _ HSP16 HPU Hxl Hsk Hsum).
    1: { intros HOV. rewrite HOV in HP. discriminate. }
    intros HGf a2' a5' a6' m1 j MU0 WM0 MI1 FR1 ST1 Hc1.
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
    assert (SC1 : sys_cells psegsUS AddrUS.d_fabsent m1 (DslZlibS.zt_sys (DState.d_t d))).
    { eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU0 WM0)
                               | intros ?a ?Ha; cbn [outside]; split; [clear - Ha HSEP2; lia| exact I]
                               | exact HSYS]. }
    assert (ERR1 : rw_cells psegsUS m1 (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP))
                     [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
    { eapply rw_cells_transport; [exact HERR| exact MU0| exact WM0|]. cbn [disjoint_from]. simpl_sizes. clear - HSEP1; lia. }
    assert (SE1 : errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4 <= bv_unsigned sp - 48
                  \/ bv_unsigned sp <= errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP)) by (clear - HSEP1; lia).
    assert (SE2 : SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)
      by (clear - HSEP2; lia).
     
    eapply (GzSkW11U.seek_copy_ok_to_err ra gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) t0 t1 t2 s0 a2' a5' a6' a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
              r s' _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sys_lseek.tramp_sys_lseekSU_spec Hp HPH EM Hrdb EH Hfd Hhv Hxp Hc1 L1 L2 L3 L4 FR1 ST1
              LO0 LOSP48 SPHI PSP48 PSY PER SC1 ERR1 MI1 SE1 SE2 HSEP3 HTP HLS HR HRr Hpos0 P3 Hroom).
    intros t0' t1' t2' a3' a4' a5'' a6'' a7' t3' t4' t5' t6' mA e2 MUA WMA MIA STA FRA SC He2 ERRA HcA.
     
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply (GzSkW11U.seek_copy_err_to_free gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) t0' t1' t2' a3' a4' a5'' a6'' a7'
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc mA p g pa ma ia oa _ st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra _ Hp HPA PLO Hma Herr32 Hen HcA L1 L2 L3 L4 FRA STA LO80 SPHI MIA).
    intros m2 j1 MUF WMF MIF STF FRE FRF HcF.
     
    assert (MU : munch [(bv_unsigned sp - 80, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                        (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP), errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4);
                        (p, p + 152); (p + 160, p + 176)] m m2).
    { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & H4 & H5 & _).
      rewrite (MUF x ltac:(cbn [outside]; split; [clear - H1; lia| exact I])).
      unfold LSEEK_DEPTH in MUA.
      rewrite (MUA x ltac:(cbn [outside]; split; [clear - H1; lia| split; [exact H2| split; [exact H3|
                                                   split; [exact H4| split; [exact H5| exact I]]]]])).
      apply MU0. cbn [outside]. split; [clear - H1; lia| exact I]. }
    pose proof (wmono_trans psegsUS m m1 mA WM0 WMA) as WM1A.
    pose proof (wmono_trans psegsUS m mA m2 WM1A WMF) as WM.
    assert (ERRF : rw_cells psegsUS m2 (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP)) [C4 (Z_to_bv 64 e2)]).
    { eapply rw_cells_transport; [exact ERRA| exact MUF| exact WMF|]. cbn [disjoint_from]. simpl_sizes.
      clear - HSEP1; lia. }
    assert (SCF : sys_cells psegsUS AddrUS.d_fabsent m2 s').
    { eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUF WMF)
                               | intros ?a ?Ha; cbn [outside]; split; [clear - Ha HSEP2; lia| exact I]
                               | exact SC]. }
     
    assert (AGR2 : forall x : word, bv_unsigned x < ATOP -> ~ GzRewindCaseU.msg_in_blks (LB ++ LBL) (bv_unsigned x) ->
                   ~ GzRewindCaseU.msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x) -> m2 x = m x).
    { intros x Hx Hb Hn. apply MU. unfold GzRewindCaseU.msg_tsys in Hn. cbn [outside].
      split; [clear - Hx FRB; lia|]. split; [intro Hw; apply Hn; left; clear - Hw; lia|].
      split; [intro Hw; apply Hn; right; clear - Hw; lia|].
      split; [intro Hw; apply Hb, HSELF; clear - Hw; lia|]. split; [intro Hw; apply Hb, HSELF; clear - Hw; lia| exact I]. }
    eapply implM_mono.
    { apply (HFREE (Z_to_bv 64 (AddrUS.f_gz_error + 72)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP)
               t0' t1' t2' (Z_to_bv 64 0) (Z_to_bv 64 p) (Z_to_bv 64 ma) (Z_to_bv 64 0) (Z_to_bv 64 (gz_err g))
               (Z_to_bv 64 (-4)) a4' a5'' a6'' a7' (Z_to_bv 64 0) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' F fc m2 st (LB ++ LBL) pid ma n lo B (Z_to_bv 64 e2)).
      - eapply HRT; [exact HR0| exact WM|]. intros x Hx Hb Hn. exact (AGR2 x Hx Hb Hn).
      - apply in_or_app. right. exact HkL.
      - eapply HAT; [exact HAUX| exact HR0| exact WM|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGR2 x Hx Hb Hn)|].
        apply MU. cbn [outside].
        split; [clear - Hx HSPB; lia|]. split; [clear - Hx HSPB FRB AL; unfold PLAN_TAB, SYS_END; lia|].
        split; [clear - Hx HSPB FRB HTLS; lia|]. split; [clear - Hx HSPB PSP; lia|].
        split; [clear - Hx HSPB PSP; lia| exact I].
      - rewrite USP. lia.
      - rewrite USP. exact STF.
      - exact HATL.
      - rewrite USP. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK. lia.
      - exact ERRF.
      - exact MIF.
      - reflexivity.
      - reflexivity. }
    intros [] s1' ms1 [HPOST HBRK'].
    destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & Ems
                       & MI3 & ST3 & ERR3 & AUX3 & PRES & FA & SO & RH3).
    subst ms1. rewrite USP in ST3.
    assert (AG : magree psegsUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr (lb_remove pid (LB ++ LBL)) (bv_unsigned sp - 80)) m2 m3)
      by (rewrite <- USP; exact PRES).
     
    assert (Hbo : In b (gz_owned g)) by exact (in_owned_msg g b sm Em).
    assert (Hbb : In b (gz_blks g)) by (unfold gz_owned in Hbo; unfold gz_blks in *; cbn [tl app] in Hbo |- *; right; exact Hbo).
    assert (Hbs : b <> gz_self g).
    { intros E. unfold gz_owned in Hbo. revert HNDB Hbo. unfold gz_blks. cbn [app tl]. intros ND Hb'.
      apply NoDup_ListNoDup in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _]. apply NI. rewrite <- E. exact Hb'. }
    destruct HS as (k0 & HL1 & HA1 & HN1).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
    rewrite HL1 in HL2. injection HL2 as <-.
    assert (Hid : blk_id k0 <> pid).
    { intros E. apply Hbs. apply (HINJ b (gz_self g) (pid, ma, n) k0 Hbb ltac:(cbn [gz_blks app]; left; reflexivity) Hk HL1).
      cbn [blk_id fst]. symmetry. exact E. }
    assert (Hk0 : In k0 (lb_remove pid (LB ++ LBL)))
      by (apply GzRewindCaseU.In_lb_remove_keep; [apply in_or_app; right; exact HI2| exact Hid]).
    assert (Hc3 : rw_cells psegsUS m3 p (GzSkW11U.seek_c1_cells g pa ma ia oa
                                          (if gz_next_live g then oa + gz_next g else nx)
                                          st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { eapply rw_cells_magree; [exact AG| exact HcF|]. unfold GzSkW11U.seek_c1_cells. cbn [cells_size csize Nat.add].
      intros a Ha. right. right. exists k0. split; [exact Hk0| clear - Ha HA1 HN1; lia]. }
    assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_magree; [exact AG| exact FRF|]. cbn [cells_size csize Nat.add].
      intros a Ha. left. clear - Ha; lia. }
    assert (FE3 : rw_cells psegsUS m3 (bv_unsigned sp + -80)
                    [CB 8 j1; C8 s3; C8 s2; C8 (Z_to_bv 64 pos); C8 (Z_to_bv 64 p); C8 (Z_to_bv 64 (AddrUS.f_gzseek64 + 364))]).
    { eapply rw_cells_magree; [exact AG| exact FRE|]. cbn [cells_size csize Nat.add].
      intros a Ha. left. clear - Ha; lia. }
    match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
      replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
     
    evt_nest.
    eapply (GzSkW11U.seek_copy_err_from_free (Z_to_bv 64 (AddrUS.f_gz_error + 72)) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP)
              u0 u1 u2 ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m3 p g pa ma ia oa
              (if gz_next_live g then oa + gz_next g else nx) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 pos lo sp j j1
              s1 s0 ra s2 s3 _ Hp PLO Hc3 L1 L2 L3 L4 FR3 FE3 ST3 LO80 SPHI MI3).
    intros x0 x1 x2 xa0 xa1 xa2 xa3 xa4 xa5 xa6 xa7 x3 x4 x5 x6 m4 MU4 WM4 MI4 ST4 FR4 Hc4.
     
    eapply (GzSkW11U.seek_copy_ok_from_err gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) x0 x1 x2 xa0 xa1 xa2 xa3 xa4 xa5 xa6 xa7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6 F fc m4 p g pa ia oa _ st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra _ Hp PSP48 EM Hrdb EH Hc4 L1 L2 L3 L4 FR4 ST4 LO0 LOSP48 SPHI MI4).
    intros w0 w1 w2 wa1 wa2 wa3 wa4 wa5 wa6 wa7 w3 w4 w5 w6 m' MU5 WM5 MIt STt HCt.
     
    assert (MUt : munch [(bv_unsigned sp - 80, bv_unsigned sp - 32); (p, p + 152); (p + 160, p + 176)] m3 m').
    { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
      rewrite (MU5 x ltac:(cbn [outside]; split; [exact H2| split; [exact H3| exact I]])).
      apply MU4. cbn [outside]. split; [clear - H1; lia| split; [clear - H2; lia| split; [clear - H2; lia| exact I]]]. }
    pose proof (wmono_trans psegsUS m3 m4 m' WM4 WM5) as WMt.
    unfold GzSeekSUK.gz_seek_postK. cbv beta iota.
    exists w0, w1, w2, wa1, wa2, wa3, wa4, wa5, wa6, wa7, w3, w4, w5, w6, F, fc, m', (LibBlkMap.lrem b (DState.d_blocks d) LBL).
     
    assert (EBK : DState.d_blocks (GzRewindCaseU.rw_msg_dexit d s' b) = ZHooksD.blk_remove b (DState.d_blocks d)).
    { unfold GzRewindCaseU.rw_msg_dexit.
      destruct (ZliftSKitP.zexit_fields
                  (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
                  (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) as (_ & _ & _ & D4k & _).
      rewrite D4k. reflexivity. }
    apply GzRewindCaseU.post_last9; [| intros k _; reflexivity
      |  
        unfold GzCallP.gz_lkeep; intros x e kx _ Hl' HkK; rewrite EBK in Hl';
        assert (Hxb : x <> b) by (intros ->; rewrite (GzRewindCaseU.blk_lookup_remove_self_U b _ HND) in Hl'; discriminate Hl');
        rewrite <- (LibBlkMap.bmap_rem b _ LBL x HND Hxb HL0) in HkK; exact (LibBlkMap.bmap_In _ _ _ _ HkK)
      |  
        intros b0 _ Hb0; rewrite EBK; apply LibBlkMap.bmap_rem; [exact HND| | exact HL0];
        rewrite blks_copy_reset in Hb0;
        destruct Hb0 as [E0|Hb0];
        [intros E; rewrite <- E0 in E; cbn [gz_reset_m gz_self] in E; apply Hbs;
         first [exact E | symmetry; exact E]
        | intros E; subst b0; exact (GzRewindCaseU.msg_not_owned_reset g b sm Em HNDB Hb0)] ].
    split; [reflexivity|].
    unfold GzRewindCaseU.rw_msg_dexit.
    destruct (ZliftSKitP.zexit_fields
                (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
                (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) as (D1 & D2 & D3 & D4 & D5 & D6 & _).
    assert (EBL : DState.d_blocks (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))
                  = ZHooksD.blk_remove b (DState.d_blocks d)) by reflexivity.
    rewrite EBL in D4. rewrite D4.
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR0) as NDI. rewrite map_app in NDI.
      assert (NDL : List.NoDup (map blk_id LBL)) by exact (NoDup_app_remove_l _ _ NDI).
      assert (NIB : ~ In pid (map blk_id LB)).
      { intros Hin. assert (Hpl : In pid (map blk_id LBL))
          by (change pid with (blk_id (pid, ma, n)); apply in_map; exact HkL).
        clear - NDI Hin Hpl. induction LB as [|k' LB IH]; [destruct Hin|]. cbn [map app] in NDI, Hin.
        apply NoDup_cons_iff in NDI. destruct NDI as [NI ND'].
        destruct Hin as [E|Hin]; [apply NI; rewrite E; apply in_or_app; right; exact Hpl| exact (IH ND' Hin)]. }
      assert (ELB : LB ++ LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove pid (LB ++ LBL)).
      { rewrite (GzRewindCaseU.lrem_lb_remove b _ LBL (pid, ma, n) HL0 NDL Hk). cbn [blk_id fst].
        symmetry. exact (GzRewindCaseU.lb_remove_app_l pid LB LBL NIB). }
      assert (AGt : forall x : word, bv_unsigned x < ATOP ->
                    ~ GzRewindCaseU.msg_in_blks (lb_remove pid (LB ++ LBL)) (bv_unsigned x) -> m' x = m3 x).
      { intros x Hx Hb. apply MUt. cbn [outside].
        split; [clear - Hx FRB; lia|].
        split; [intro Hw; apply Hb; exists k0; split; [exact Hk0| clear - Hw HA1 HN1; lia]|].
        split; [intro Hw; apply Hb; exists k0; split; [exact Hk0| clear - Hw HA1 HN1; lia]| exact I]. }
      split; [| split; [split; [exact HFRM| exact (HBRK' HBRK)]|]].
      2: { rewrite D3, D4. cbn [ZHooksS.gs_tick ZHooksS.gs_with].
           pose proof (GzRunFacts.blocks_ids_remove _ _ b HIDS) as HI'. exact (conj (proj2 HI') HI'). }
      split; [exact MIt|]. split; [exact STt|].
      split.
      { eapply HAT; [exact AUX3| exact RH3| exact WMt|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGt x Hx Hb)|].
        apply MUt. cbn [outside]. split; [clear - Hx HSPB; lia|].
        split; [clear - Hx HSPB PSP; lia|]. split; [clear - Hx HSPB PSP; lia| exact I]. }
      split. { rewrite ELB. eapply HRT; [exact RH3| exact WMt|]. intros x Hx Hb _. exact (AGt x Hx Hb). }
      split. { exact (LibBlkMap.lbl_rel_rem b _ LBL HL0). }
      split.
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR0) as NDI0.
        apply (USpPres.rpres_trans _ _ _ m m2 m'); [| apply (USpPres.rpres_trans _ _ _ m2 m3 m')].
        - eapply HRX; [exact HATL| intros k' Hk'; destruct (HB _ _ _ k' HR0 Hk') as (_ & _ & HK); exact HK| exact WM|].
          intros x Hlo Hn. apply MU. cbn [outside].
          split; [clear - Hlo HLOD; lia|]. split; [intro Hw; apply Hn; right; left; exact Hw|].
          split; [intro Hw; apply Hn; right; right; left; exact Hw|].
          split; [intro Hw; apply Hn; left; left; clear - Hw; lia| split; [intro Hw; apply Hn; left; left; clear - Hw; lia| exact I]].
        - unfold USpPres.rpres. intros a Ha Hcl Hx. apply AG; [exact Ha|].
          destruct Hcl as [Hc1'|[Hc1'|(kb & Hkb & Hr)]]; [left; clear - Hc1'; lia| right; left; exact Hc1'|].
          right. right. exists kb. split; [|exact Hr]. apply GzRewindCaseU.In_lb_remove_keep; [exact Hkb|].
          intros E. apply Hx. left. right. exists b, (pid, ma, n). split; [exact Hbb|]. split; [exact Hbs|]. split; [exact Hk|].
          assert (Ek : kb = (pid, ma, n))
            by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kb (pid, ma, n) NDI0 Hkb
                         ltac:(apply in_or_app; right; exact HkL)); exact E).
          subst kb. cbn [blk_addr blk_size fst snd] in Hr |- *. exact Hr.
        - eapply HRX; [exact HATL| intros k' Hk'; destruct (HB _ _ _ k' HR0 Hk') as (_ & _ & HK); exact HK| exact WMt|].
          intros x Hlo Hn. apply MUt. cbn [outside].
          split; [clear - Hlo HLOD; lia|].
          split; [intro Hw; apply Hn; left; left; clear - Hw; lia| split; [intro Hw; apply Hn; left; left; clear - Hw; lia| exact I]]. }
      split.
      { rewrite D1. cbn [ZHooksS.gs_sys ZHooksS.gs_with].
        assert (SC3 : sys_cells psegsUS AddrUS.d_fabsent m3 s').
        { eapply sys_cells_magree; [exact AG| | exact SCF]. intros a Ha. right. left.
          split; [clear - Ha; unfold PLAN_TAB, SYS_END in Ha; lia|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static.
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO;
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP.
          clear - Ha; unfold PLAN_TAB, SYS_END in Ha; lia. }
        eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUt WMt)| | exact SC3].
        intros a Ha. cbn [outside].
        split; [clear - Ha HSEP2; lia|]. split; [clear - Ha PSY; lia| split; [clear - Ha PSY; lia| exact I]]. }
      split.
      { rewrite D2. cbn [ZHooksS.gs_errno ZHooksS.gs_with]. rewrite <- He2.
        eapply rw_cells_transport; [exact ERR3| exact MUt| exact WMt|]. cbn [disjoint_from cells_size csize Nat.add].
        repeat match goal with |- context [Z.of_nat ?k] =>
          let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end.
        clear - PER HSEP1; lia. }
      split.
      { assert (SCH1 : SCHED m2 d).
        { eapply SchedRepSU.sched_repSU_magree; [apply (magree_of_munch _ _ _ _ MU WM)| | exact HSCH].
          intros a Ha. destruct (HSB a Ha) as [Hs0 Hs1]. pose proof (HSA a Ha) as Hn.
          unfold GzRewindCaseU.msg_tsys in Hn. cbn [outside].
          split; [clear - Hs1 FRB; lia|]. split; [intro Hw; apply Hn; left; exact Hw|].
          split; [intro Hw; apply Hn; right; exact Hw|].
          split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]|].
          split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]| exact I]. }
        assert (SCH3 : SCHED m3 d).
        { eapply SchedRepSU.sched_repSU_magree; [exact AG| | exact SCH1]. intros a Ha. right. left.
          unfold SchedRepSU.sched_fpSU in Ha. try unfold DUSImg.PAEF_BLOCK in Ha. try unfold DUSImg.PAEF_EXT in Ha.
          split; [clear - Ha; lia|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static.
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO;
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP.
          clear - Ha; lia. }
        assert (SCHt : SCHED m' d).
        { eapply SchedRepSU.sched_repSU_magree; [apply (magree_of_munch _ _ _ _ MUt WMt)| | exact SCH3].
          intros a Ha. cbn [outside].
          split; [destruct (HSB a Ha) as [Hs0 Hs1]; clear - Hs1 FRB; lia|].
          split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]|].
          split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]| exact I]. }
        eapply HSD; [exact SCHt| rewrite D5; reflexivity| rewrite D3; reflexivity| rewrite D6; reflexivity]. }
      { intros k1 Hk1. destruct (bptr_eqb (blk_id k1) pid) eqn:E.
        - apply GzRewindCaseU.bptr_eqb_true in E. right. assert (Ek : k1 = (pid, ma, n))
            by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL k1 (pid, ma, n) NDL Hk1 HkL); exact E).
          subst k1. intros a Ha. right. exists b, (pid, ma, n). split; [exact Hbb|]. split; [exact Hbs|].
          split; [exact Hk|]. exact Ha.
        - left. rewrite (GzRewindCaseU.lrem_lb_remove b _ LBL (pid, ma, n) HL0 NDL Hk). cbn [blk_id fst].
          apply GzRewindCaseU.In_lb_remove_keep; [exact Hk1| intro E'; apply GzRewindCaseU.bptr_eqb_true in E'; congruence]. } }
    split.
    {  
      pose proof Hrep as Hrep1.
      destruct Hrep1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & _ & _ & _ & _ & _ & _ & _ & _ & Hbf & Hmd & Hap).
      assert (HNO : ~ In b (gz_owned (GzSeekM.gz_seek_copy g pos))).
      { rewrite owned_copy_reset. exact (GzRewindCaseU.msg_not_owned_reset g b sm Em HNDB). }
      apply (GzStateRebuildCU.gzrepC_rebuild_drop m m' (LibBlkMap.bmap (DState.d_blocks d) LBL)
               (LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL))
               p g (GzSeekM.gz_seek_copy g pos) pa 0 ia oa (if gz_next_live g then oa + gz_next g else nx) st0 jk hw ef rs fn
               (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2 Hrep
               (GzSkC10U.gz_same_blocks_seek_copy g pos)).
      - intros b0 Hb0. apply LibBlkMap.bmap_rem; [exact HND| | exact HL0].
        destruct Hb0 as [->|Hb0]; [intros E; apply Hbs; symmetry; exact E| intros E; subst b0; exact (HNO Hb0)].
      - exact (gzrest_seek_copy_any m _ p g pos pa ma ia oa EM Hrest).
      - exact (GzSkC10U.ranges_seek_copy g pos HRG Hpos HPIN).
      - exact Hbf.
      - exact Hmd.
      - exact L1.
      - exact L2.
      - exact L3.
      - exact L4.
      - intros a Ha Hw.
        assert (HIB : GzRewindCaseU.msg_in_blks (lb_remove pid (LB ++ LBL)) a).
        { destruct Ha as [Ha|(b' & kb & Hb' & Hkb & Hr)].
          - exists k0. split; [exact Hk0| clear - Ha HA1 HN1; lia].
          - exists kb. split; [| exact Hr].
            assert (Hb'o : In b' (gz_owned g))
              by exact (GzStateRebuildP.owned_same_blocks g (GzSeekM.gz_seek_copy g pos)
                          (GzSkC10U.gz_same_blocks_seek_copy g pos) b' Hb').
            assert (Hb'g : In b' (gz_blks g))
              by (unfold gz_owned in Hb'o; unfold gz_blks in *; cbn [tl app] in Hb'o |- *; right; exact Hb'o).
            destruct (HIN b' Hb'g) as (k2 & Hk2 & Hk2L). rewrite Hkb in Hk2. injection Hk2 as <-.
            apply GzRewindCaseU.In_lb_remove_keep; [apply in_or_app; right; exact Hk2L|].
            intros E. apply HNO. replace b with b'; [exact Hb'|].
            apply (HINJ b' b kb (pid, ma, n) Hb'g Hbb Hkb Hk). cbn [blk_id fst]. exact E. }
        destruct HIB as (kc & Hkc & Hrc).
        destruct (GzRewindCaseU.In_lb_remove_inv _ _ _ Hkc) as [Hkc' _].
        destruct (HBLK a (ex_intro _ kc (conj Hkc' Hrc))) as [A0 A1].
        assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
        pose proof (HAX st (LB ++ LBL) m a HR0 (ex_intro _ kc (conj Hkc' Hrc))) as NX.
        unfold GzRewindCaseU.msg_xsys, GzRewindCaseU.msg_tsys in NX.
        unfold gz_state_w in Hw.
        transitivity (m3 (wa a)).
        { apply MUt. rewrite EW. cbn [outside].
          split; [clear - A1 FRB; lia|].
          split; [intro H; apply Hw; left; exact H| split; [intro H; apply Hw; right; exact H| exact I]]. }
        transitivity (m2 (wa a)).
        { apply (proj1 (AG a ltac:(clear - A0 A1 AH; lia) ltac:(right; right; exists kc; split; [exact Hkc| exact Hrc]))). }
        { apply MU. rewrite EW. cbn [outside].
          split; [clear - A1 FRB; lia|]. split; [intro H; apply NX; left; left; exact H|].
          split; [intro H; apply NX; left; right; exact H|].
          split; [intro H; apply Hw; left; exact H| split; [intro H; apply Hw; right; exact H| exact I]]. }
      - exact HCt. }
    split.
    {  
      unfold gz_in_heap. rewrite blks_copy_reset.
      assert (HNO : ~ In b (gz_owned (gz_reset_m g))) by exact (GzRewindCaseU.msg_not_owned_reset g b sm Em HNDB).
      assert (BS : forall b0, In b0 (gz_blks (gz_reset_m g)) -> In b0 (gz_blks g) /\ b0 <> b).
      { intros b0 Hb0.
        change (gz_blks (gz_reset_m g)) with (gz_self (gz_reset_m g) :: gz_owned (gz_reset_m g)) in Hb0.
        destruct Hb0 as [E|Ho'].
        - subst b0. split; [unfold gz_blks; left; reflexivity|]. intros E. apply Hbs. rewrite <- E. reflexivity.
        - split; [|intros E; subst b0; exact (HNO Ho')].
          pose proof (GzStateRebuildP.owned_same_blocks g (gz_reset_m g) (GzStateRebuildP.gz_same_blocks_reset g) b0 Ho')
            as Hgo.
          unfold gz_owned in Hgo. unfold gz_blks in *. cbn [tl app] in Hgo |- *. right. exact Hgo. }
      split; [| split].
      - apply NoDup_ListNoDup. pose proof HNDB as ND. apply NoDup_ListNoDup in ND.
        unfold gz_blks in ND |- *. rewrite Em in ND. unfold gz_reset_m. cbv zeta.
        cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm app] in ND |- *.
        rewrite app_assoc in ND. rewrite app_assoc. exact (GzRewindCaseU.nodup_drop_mid2 _ _ _ _ _ ND).
      - intros b0 Hb0. destruct (BS b0 Hb0) as [Hg Hne].
        destruct (HIN b0 Hg) as (k3 & Hk3 & _). exists k3.
        assert (EL : LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL) b0
                     = Some k3) by (rewrite LibBlkMap.bmap_rem; [exact Hk3| exact HND| exact Hne| exact HL0]).
        split; [exact EL| exact (LibBlkMap.bmap_In _ _ _ _ EL)].
      - intros b1 b2 k1' k2' Hb1 Hb2 Hk1' Hk2' E.
        destruct (BS b1 Hb1) as [Hg1 Hne1]. destruct (BS b2 Hb2) as [Hg2 Hne2].
        rewrite (LibBlkMap.bmap_rem b _ LBL b1 HND Hne1 HL0) in Hk1'.
        rewrite (LibBlkMap.bmap_rem b _ LBL b2 HND Hne2 HL0) in Hk2'.
        exact (HINJ b1 b2 k1' k2' Hg1 Hg2 Hk1' Hk2' E). }
    split.
    { intros _. exact (GzSeekM.gz_rhinv_seek_copy g pos (Hrd EM)). }
    { intros Hw. exfalso. change (gz_mode g = GZ_WRITE) in Hw. rewrite EM in Hw. unfold GZ_READ, GZ_WRITE in Hw. clear - Hw; lia. }
  Qed.
End SkCopyM.
