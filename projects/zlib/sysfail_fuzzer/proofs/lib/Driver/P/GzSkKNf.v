(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC GzRewindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepS ArmStmtS GzRheapLawsP GzCallInstS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres GzTsysLawsP GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW2 GzSkC1 GzSkC2 GzSkC3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzWriteRun LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC GzRepsCFrame GzReadFrameP GzRewindP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4 GzSkW6 GzSkC1 GzSkC2 GzSkC3 GzSkC4 GzSkC5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC GzRepsCFrame GzReadFrameP GzRewindP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4 GzSkW6 GzSkC1 GzSkC2 GzSkC3 GzSkC4 GzSkC5 GzSkC6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4 GzSkW8 GzSkC1 GzSkC2 GzSkC3 GzSkC4 GzSkC5 GzSkC6 GzSkC7.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC GzRepsCFrame GzReadFrameP GzRewindP GzRewindCaseP GzStateRebuildP ZliftSKitP F_tramp_sys_lseek.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4 GzSkW9 GzSkC1 GzSkC2 GzSkC3 GzSkC4 GzSkC5 GzSkC6 GzSkC7.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzSeekM GzReadM GzWriteRun LibBlkMap GzSeekPinS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP GzRepsC GzRepsCFrame GzReadFrameP GzRewindP GzRewindCaseP GzRewindWalkP GzStateRebuildP ZliftSKitP F_tramp_sys_lseek.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4 GzSkW11 GzSkC1 GzSkC2 GzSkC3 GzSkC4 GzSkC5 GzSkC6 GzSkC7 GzSkC9.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPSK GzSkC2 GzSkC5 GzSkC6 GzSkC7 GzSkC8 GzSkC9 GzSkC10.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SCHED := (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj).

 
Lemma seek_post_last8 : forall A B C D E G H I : Prop, A /\ B /\ C /\ D /\ E /\ G -> H -> I ->
  A /\ B /\ C /\ D /\ E /\ G /\ H /\ I.
Proof. tauto. Qed.

Section SkPostK.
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
  Definition sk_in_blks (LB : list block) (a : Z) : Prop := exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k.
  Definition sk_tsys (tp : word) (a : Z) : Prop :=
    (PLAN_TAB AddrPS.d_fabsent <= a < SYS_END AddrPS.d_fabsent) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition sk_xsys (tp : word) (a : Z) : Prop := sk_tsys tp a \/ sched_fp a.
  Hypothesis HB : forall st LB m k, RHEAP st LB m -> In k LB -> 0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, RHEAP st LB m -> sk_in_blks LB a -> ~ sk_xsys (Z_to_bv 64 RATPS) a.
  Hypothesis HRT : forall st LB m m', RHEAP st LB m -> wmono psegsS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ sk_in_blks LB (bv_unsigned x) -> ~ sk_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) ->
       m' x = m x) -> RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, rauxv_okS m B -> RHEAP st LB m -> wmono psegsS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ sk_in_blks LB (bv_unsigned x) /\ ~ sk_tsys (Z_to_bv 64 RATPS) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> rauxv_okS m' B.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    rpresS LB sp X m m'.
  Hypothesis HSF : forall m m' d, sched_rep m d -> wmono psegsS m m' -> (forall x : word, sched_fp (bv_unsigned x) -> m' x = m x) ->
    sched_rep m' d.
  Hypothesis HSB : forall a, sched_fp a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, sched_fp a -> ~ sk_tsys (Z_to_bv 64 RATPS) a.
  Hypothesis HSD : forall m (d d' : DS), sched_rep m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> sched_rep m d'.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 RATPS) + 4 <= ATOP.
   
  Hypothesis HBIN : GzCallP.BMAP_IN bmapS.

   
  Lemma seek_post_nfK :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m' : mem) (st : PState) (d d' : DS) (LB LBL : list block) (p : Z)
           (g g' : gzst) (lo B D r : Z),
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep
        gz_infrep D GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      48 <= D ->
      munch [(bv_unsigned sp - 48, bv_unsigned sp); (PLAN_TAB AddrPS.d_fabsent, SYS_END AddrPS.d_fabsent);
             (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m' ->
      wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
      sys_cells psegsS AddrPS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d')) ->
      rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d')))] ->
      DState.d_blocks d' = DState.d_blocks d -> DState.d_alloc_n d' = DState.d_alloc_n d ->
      DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
      gzrep psegsS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d) LBL) p g' ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g' LBL ->
      (gz_mode g' = GZ_READ -> GzReadM.gz_rhinv g') ->
      (gz_mode g' = GZ_WRITE -> gz_have g' = 0 /\ GzCallP.gz_whinv psegsS m' (bmapS (DState.d_blocks d) LBL) p g') ->
      GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
        gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B ((r, g'), d') st
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (ret_pc ra) fc None m' (seg_rom psegsS)).
  Proof using rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S gz_defrep gz_infrep HB HAX HRT HAT HRX HSF HSB HSA HSD HTLS HBIN.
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
    assert (FRB : ATOP <= bv_unsigned sp - 48) by (clear - HATL HLOD HD; lia).
    pose proof Hheap as Hheap0.
    destruct Hheap0 as (_ & HIN & _).
    assert (HSELF : forall a, p <= a < p + 248 -> sk_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct HS as (k0 & HL1 & HA1 & HN1).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-.
      exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
    assert (HBLK : forall a, sk_in_blks (LB ++ LBL) a -> 0 <= a < ATOP).
    { intros a (k & Hk & Hr). destruct (HB _ _ _ k HR0 Hk) as (B0 & B1 & B2). lia. }
    assert (PSP : p + 248 <= bv_unsigned sp - 48).
    { destruct (HBLK p (HSELF p ltac:(lia))). destruct (HBLK (p + 247) (HSELF (p + 247) ltac:(lia))). lia. }
    unfold GzSeekPS.gz_seek_post. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    apply seek_post_last8; [| intros k _; reflexivity | intros x e k _ _ Hk; exact (HBIN _ _ _ _ Hk)].
    split; [reflexivity|].
    rewrite HDB.
     
    assert (AGR : forall x : word, bv_unsigned x < ATOP -> ~ sk_in_blks (LB ++ LBL) (bv_unsigned x) ->
                  ~ sk_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) -> m' x = m x).
    { intros x Hx Hb Hn. apply MU'. unfold sk_tsys in Hn. cbn [outside].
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
End SkPostK.

 
Ltac post_nfK_i :=
  eapply (@seek_post_nfK _ RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
            SchedRepS.sched_fpS RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC
            GzRepsC.gz_infrepC);
  try first [ exact GzRheapLawsP.gz_rheap_below_P
            | exact GzRewindP.rw_heap_apart_xsys
            | exact GzTsysLawsP.gz_rheap_tsys_P
            | exact GzTsysLawsP.gz_rauxv_tsys_P
            | exact GzRpresLawsP.gz_rpres_xP
            | exact GzCallInstS.gz_sched_frameS
            | exact GzCallInstS.gz_sched_belowS
            | exact GzTsysLawsP.gz_sched_apart_tsys_P
            | exact GzRewindP.rw_sched_dstate
            | exact GzRewindP.rw_tsys_below
            | exact LibBlkMap.bmap_In ].

 
Section SkRefK.
  Context {rc : runConstT}.

  Lemma gzseek64_refuse_preK :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse ->
      ~ GzSkC3.seek_ok_checks g whence ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until B. intros Ha1 Ha2 Hw32 HP NCK Hpre.
    apply (GzSkC1.seek_pure_implM g offset whence d st _ _ (-1, g)
             (GzSkC1.seek_refuse_run ZHooksD.G0 g offset whence d HP)).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & _).
    destruct HS as (k0 & HL1 & HA1 & HN1).
    pose proof Hheap as Hheap0. destruct Hheap0 as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
    rewrite HL1 in HL2. injection HL2 as <-.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k0 HR0 ltac:(apply in_or_app; right; exact HI2))
      as RG.
    unfold RMalloc_iface.rblock_range in RG.
    assert (HPH : p + 248 <= 2^47) by (clear - RG HA1 HN1 HATL HLOD HSPB HB47; lia).
    pose proof (GzSkC3.ranges_mode g HRG) as HMr.
    pose proof (GzSkC3.ranges_err g HRG) as HEr.
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3.bv_of_signed).
     
    assert (POST0 : forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
        SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B ((-1, g), d) st
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m (seg_rom psegsS))).
    { intros. post_nfK_i.
      - exact Hpre.
      - lia.
      - apply munch_refl.
      - apply wmono_refl.
      - exact HMI.
      - exact HSTK.
      - exact HSYS.
      - exact HERR.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact Hrep.
      - exact Hheap.
      - exact Hrd.
      - exact Hwr. }
    subst a0 a2.
    unfold GzSkC3.seek_ok_checks in NCK.
    assert (DMB : ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5))
                  \/ ~ ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5))).
    { clear - NCK.
      destruct (Z.eq_dec (gz_mode g) GZ_READ); destruct (Z.eq_dec (gz_mode g) GZ_WRITE);
        destruct (Z.eq_dec (gz_err g) 0); destruct (Z.eq_dec (gz_err g) (-5)); tauto. }
    destruct DMB as [[HM2 HE2] | NB].
    -  
      assert (HW2 : whence <> 0 /\ whence <> 1) by (clear - NCK HM2 HE2; split; intro; apply NCK; tauto).
      assert (HW3 : -2^31 <= whence < 2^31) by (clear - Hw32; unfold gz_s32 in Hw32; lia).
      eapply (GzSkW2.seek_whence_refuse ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no
                ao pad1 pad2 zr1 zr2 whence _ Hp HPH HM2 HE2 HW3 (proj1 HW2) (proj2 HW2) Hc L1 L2 L3 L4).
      intros a1' a2' a3' a4' a5' a6'. apply POST0.
    -  
      eapply (GzSkW2.seek_checks_refuse ra sp gp tp t0 t1 t2 s0 s1 a1 (Z_to_bv 64 whence) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no
                ao pad1 pad2 zr1 zr2 _ Hp HPH HMr HEr NB Hc L1 L2 L3 L4).
      intros a1' a2' a3' a4' a5' a6'. apply POST0.
  Qed.
End SkRefK.

 
Section SkRef2K.
  Context {rc : runConstT}.

  Lemma gzseek64_refuse_postK :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkRefuse ->
      GzSkC3.seek_ok_checks g whence ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until B. intros Ha1 Ha2 Hw32 HP CK Hpre.
    apply (GzSkC1.seek_pure_implM g offset whence d st _ _ (-1, g)
             (GzSkC1.seek_refuse_run ZHooksD.G0 g offset whence d HP)).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HSELFB : forall a, p <= a < p + 248 -> 0 <= a < ATOP)
      by (intros a Ha; apply (GzSkC6.gzfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3.ranges_past g HRG) as HPa.
    pose proof (GzSkC3.ranges_pos g HRG) as Hxp.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
     
    assert (POSTF : forall (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      munch [(bv_unsigned sp - 32, bv_unsigned sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
      stk psegsS m' lo (bv_unsigned sp) ->
      GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
        SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B ((-1, g), d) st
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom psegsS))).
    { intros m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM MI' ST'.
       
      assert (AGF : forall a, gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a -> m' (wa a) = m (wa a)).
      { intros a Ha. destruct (GzSkC6.gzfp_below st LB LBL m _ p g a HR0 Hheap HS Ha) as [A0 A1].
        apply MU. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
        rewrite EW. cbn [outside]. split; [lia| exact I]. }
      post_nfK_i.
      - exact Hpre.
      - lia.
      - eapply munch_weaken; [| exact MU]. unfold sub_fp. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & _). split; [intro; apply H1; lia| exact I].
      - exact WM.
      - exact MI'.
      - exact ST'.
      - eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU WM)| intros ?a ?Ha; cbn [outside]; split; [lia| exact I]
                                 | exact HSYS].
      - eapply rw_cells_transport; [exact HERR| exact MU| exact WM|]. cbn [disjoint_from]. simpl_sizes. lia.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - eapply gzrep_agree; [exact GzReadFrameP.grf_def_heap_frame_ok| exact GzReadFrameP.grf_inf_heap_frame_ok
                            | exact Hrep| exact WM| intros b _; reflexivity| exact AGF].
      - exact Hheap.
      - exact Hrd.
      - intros HW. destruct (Hwr HW) as [Hh0 Hwi]. split; [exact Hh0|].
        apply (GzSkC6.whinv_agree136 m m' _ p g g Hwi (proj1 Hwi) eq_refl eq_refl eq_refl).
        intros a Ha. apply AGF. left. lia. }
    subst a0 a1 a2.
    rewrite (GzSkC3.plan_after_checks g offset whence CK) in HP.
    eapply (GzSkC4.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI).
    -  
      intros _ a2' a5' a6' m' MU WM MI' ST' _. apply POSTF; assumption.
    -  
      intros HGf a5' a6' m' j MU WM MI' FR ST' Hc'. rewrite HGf in HP. cbv zeta in HP.
      set (pos := SysState.s64 (GzSkC3.seek_pos0 g whence + offset)) in *.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC; [discriminate|].
      destruct (pos <? gz_pos g) eqn:EL; [|discriminate].
      destruct (gz_mode g =? GZ_READ) eqn:ER; [discriminate|].
      assert (MW : gz_mode g = GZ_WRITE).
      { destruct CK as ([M|M] & _ & _); [rewrite M in ER; discriminate| exact M]. }
      assert (Hpos : -2^63 <= pos <= GzSeekM.GZ_OFF_MAX)
        by (pose proof (GzSkW4.s64_rng (GzSkC3.seek_pos0 g whence + offset)); unfold GzSeekM.GZ_OFF_MAX; lia).
      assert (PSP2 : p + 248 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= p) by (left; lia).
      eapply (GzSkW6.seek_write_machine ra gp tp t0 t1 t2 s0 (Z_to_bv 64 offset) a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra _ Hp HPH MW Hpos Hxp Hc' L1 L2 L3 L4 FR ST' LO0 LOSP SPHI
                PSP2 MI').
      intros r g' m'' a1' a2' a4' a5'' a6'' HC WM2 MI2 ST2 Hc2.
      destruct HC as [(_ & Er & Eg & Em) | (K & _)]; [| exfalso; congruence].
      subst r g' m''. apply POSTF; assumption.
  Qed.
End SkRef2K.

 
Section SkTailWK.
  Context {rc : runConstT}.

  Lemma gzseek64_write_tail_postK :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B pos : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkTail pos -> gz_mode g = GZ_WRITE ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until pos. intros Ha1 Ha2 Hw32 HP MW Hpre.
    assert (CK : GzSkC3.seek_ok_checks g whence)
      by (apply (GzSkC3.plan_checks g offset whence); rewrite HP; discriminate).
    apply (GzSkC1.seek_pure_implM g offset whence d st _ _ (GzSeekM.gz_seek_tail g pos)
             (GzSkC1.seek_tail_run ZHooksD.G0 g offset whence pos d HP)).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HSELFB : forall a, p <= a < p + 248 -> 0 <= a < ATOP)
      by (intros a Ha; apply (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3.ranges_past g HRG) as HPa.
    pose proof (GzSkC3.ranges_pos g HRG) as Hxp.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
     
    assert (K0 : exists k, In k (LB ++ LBL) /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k).
    { destruct HS as (k0 & HL1 & HA1 & HN1). destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-. exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
    destruct K0 as (k0 & HK0 & HKA & HKN).
    assert (PSY : p + 248 <= PLAN_TAB AddrPS.d_fabsent \/ SYS_END AddrPS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (PLAN_TAB AddrPS.d_fabsent)) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (SYS_END AddrPS.d_fabsent) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindP.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (PLAN_TAB AddrPS.d_fabsent)) HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. left. assert (PT : PLAN_TAB AddrPS.d_fabsent < SYS_END AddrPS.d_fabsent) by (unfold PLAN_TAB, SYS_END; lia).
        clear - H0 H1 PT; lia. }
    assert (PER : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { rewrite HTPR.
      destruct (Z_le_gt_dec (p + 248) (errno_addr (Z_to_bv 64 RMallocRep.RATP))) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindP.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (errno_addr (Z_to_bv 64 RMallocRep.RATP)))
                       HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. right. clear - H0 H1; lia. }
    subst a0 a1 a2.
    rewrite (GzSkC3.plan_after_checks g offset whence CK) in HP.
    eapply (GzSkC4.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI).
    -  
      intros HOV. rewrite HOV in HP. discriminate.
    - intros HGf a5' a6' m' j MU WM MI' FR ST' Hc'. rewrite HGf in HP. cbv beta iota zeta in HP.
      assert (EC : (gz_mode g =? GZ_READ) && (gz_how g =? COPY) = false) by (rewrite MW; reflexivity).
      rewrite EC in HP.
      destruct (SysState.s64 (GzSkC3.seek_pos0 g whence + offset) <? gz_pos g) eqn:EL;
        [destruct (gz_mode g =? GZ_READ); discriminate|].
      injection HP as Epos.
      assert (HD : pos - gz_pos g <= GzSeekM.GZ_OFF_MAX)
        by (rewrite <- Epos; apply GzSkC7.ovf_false_dist; [exact HGf| lia]).
      assert (Hpos : -2^63 <= pos <= GzSeekM.GZ_OFF_MAX)
        by (rewrite <- Epos; pose proof (GzSkW4.s64_rng (GzSkC3.seek_pos0 g whence + offset));
            unfold GzSeekM.GZ_OFF_MAX; lia).
      rewrite Epos in EL |- *. apply Z.ltb_ge in EL.
      assert (PSP2 : p + 248 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= p) by (left; lia).
      eapply (GzSkW6.seek_write_machine ra gp tp t0 t1 t2 s0 (Z_to_bv 64 offset) a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra _ Hp HPH MW Hpos Hxp Hc' L1 L2 L3 L4 FR ST' LO0 LOSP SPHI
                PSP2 MI').
      intros r g' m'' a1' a2' a4' a5'' a6'' HC WM2 MI2 ST2 Hc2.
      destruct HC as [(K & _) | (_ & Er & MU2)]; [apply Z.ltb_lt in K; lia|].
      rewrite (GzSkW6.seek_tail_write_eq g pos MW) in Er |- *.
      injection Er as Er1 Er2. subst r g'.
      set (v := SysState.s64 (pos - gz_pos g)) in *.
      assert (Hv : v = pos - gz_pos g) by (apply GzSeekM.s64_id; unfold GzSeekM.GZ_OFF_MAX in HD; lia).
      assert (MUC : munch [(bv_unsigned sp - 32, bv_unsigned sp); (p + 112, p + 120)] m m'').
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & _).
        rewrite (MU2 x ltac:(cbn [outside]; split; [exact H2| exact I])). apply MU. cbn [outside]. split; [exact H1| exact I]. }
      pose proof (wmono_trans psegsS m m' m'' WM WM2) as WMC.
      assert (Hwk : GzWriteRun.gz_wokw (gz_set_skip v g)).
      { destruct (Hwr MW) as [_ Hwi].
        pose proof (GzSeekM.gz_wokw_seek_tail g pos MW (proj1 Hwi) EL HD) as W.
        rewrite (GzSkW6.seek_tail_write_eq g pos MW) in W. exact W. }
      post_nfK_i.
      + exact Hpre.
      + clear; lia.
      + eapply munch_weaken; [| exact MUC]. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & _ & _ & H4 & _). split; [intro; apply H1; lia| split; [intro; apply H4; lia| exact I]].
      + exact WMC.
      + exact MI2.
      + exact ST2.
      + eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUC WMC)
                                 | intros ?a ?Ha; cbn [outside];
                                   split; [clear - Ha HSEP2; lia| split; [clear - Ha PSY; lia| exact I]]
                                 | exact HSYS].
      + eapply rw_cells_transport; [exact HERR| exact MUC| exact WMC|]. cbn [disjoint_from]. simpl_sizes.
        clear - PER HSEP1; lia.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + assert (AGR : forall a, (p <= a < p + 248 \/ gz_blks_fp (LibBlkMap.bmap (d_blocks d) LBL) (gz_owned g) a) ->
                      ~ gz_state_w p a -> m'' (wa a) = m (wa a)).
        { intros a Hd Hn. destruct (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS Hd) as [A0 A1].
          apply MUC. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
          rewrite EW. cbn [outside]. unfold gz_state_w in Hn.
          split; [clear - A1 HATL HLOD; lia| split; [clear - Hn; lia| exact I]]. }
        apply (GzStateRebuildP.gzrep_rebuild psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m'' _ p g _
                 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                 GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok Hrep).
        * apply GzSkC7.gz_same_blocks_set_skip.
        * apply GzSkC7.gzrest_set_skip. exact Hrest.
        * destruct (Hwr MW) as [Hh0 _].
          apply GzSkC7.gz_ranges_set_skip; [exact HRG| | clear - Hv EL; lia|].
          -- clear - Hpos. pose proof (GzSkW4.s64_rng (pos - gz_pos g)). unfold gz_s64. lia.
          -- rewrite Hh0. clear - Hv Hpos. unfold GZ_OFF_MAX, GzSeekM.GZ_OFF_MAX in *. lia.
        * intros Hb. rewrite GzSkW6.gz_bufs_set_skip in Hb. rewrite GzSkC7.set_skip_in, GzSkC7.set_skip_out. exact (Hbf Hb).
        * right. rewrite GzSkC7.set_skip_mode. exact MW.
        * exact L1.
        * exact L2.
        * exact L3.
        * exact L4.
        * exact WMC.
        * exact AGR.
        * exact Hc2.
      + apply GzSkC7.gz_in_heap_set_skip. exact Hheap.
      + intros HRd. exfalso. rewrite GzSkC7.set_skip_mode, MW in HRd. unfold GZ_READ, GZ_WRITE in HRd. clear - HRd; lia.
      + intros _. destruct (Hwr MW) as [Hh0 Hwi]. split; [rewrite GzSkC7.set_skip_have; exact Hh0|].
        apply (GzSkC6.whinv_agree136 m m'' _ p g _ Hwi Hwk (GzSkC7.set_skip_size v g) (GzSkC7.set_skip_in v g)
                 (GzSkC7.set_skip_next_in v g)).
        intros a Ha. apply MUC. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - Ha Hp HPH; lia).
        rewrite EW. cbn [outside]. split; [clear - Ha PSP; lia| split; [clear - Ha; lia| exact I]].
  Qed.
End SkTailWK.

 
Section SkTailRK.
  Context {rc : runConstT}.

  Lemma gzseek64_read_tail_postK :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B pos : Z),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkTail pos -> gz_mode g = GZ_READ ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until pos. intros Ha1 Ha2 Hw32 HP MR Hpre.
    assert (CK : GzSkC3.seek_ok_checks g whence)
      by (apply (GzSkC3.plan_checks g offset whence); rewrite HP; discriminate).
    apply (GzSkC1.seek_pure_implM g offset whence d st _ _ (GzSeekM.gz_seek_tail g pos)
             (GzSkC1.seek_tail_run ZHooksD.G0 g offset whence pos d HP)).
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HSELFB : forall a, p <= a < p + 248 -> 0 <= a < ATOP)
      by (intros a Ha; apply (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3.ranges_past g HRG) as HPa.
    pose proof (GzSkC3.ranges_pos g HRG) as Hxp.
    pose proof (GzSkC3.ranges_how g HRG) as Hhr.
    pose proof (GzSkC3.ranges_have g HRG) as Hhv.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (K0 : exists k, In k (LB ++ LBL) /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k).
    { destruct HS as (k0 & HL1 & HA1 & HN1). destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-. exists k0. split; [apply in_or_app; right; exact HI2| clear - HA1 HN1; lia]. }
    destruct K0 as (k0 & HK0 & HKA & HKN).
    assert (PSY : p + 248 <= PLAN_TAB AddrPS.d_fabsent \/ SYS_END AddrPS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (PLAN_TAB AddrPS.d_fabsent)) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (SYS_END AddrPS.d_fabsent) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindP.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (PLAN_TAB AddrPS.d_fabsent)) HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. left. assert (PT : PLAN_TAB AddrPS.d_fabsent < SYS_END AddrPS.d_fabsent) by (unfold PLAN_TAB, SYS_END; lia).
        clear - H0 H1 PT; lia. }
    assert (PER : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { rewrite HTPR.
      destruct (Z_le_gt_dec (p + 248) (errno_addr (Z_to_bv 64 RMallocRep.RATP))) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindP.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (errno_addr (Z_to_bv 64 RMallocRep.RATP)))
                       HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. right. clear - H0 H1; lia. }
    subst a0 a1 a2.
    rewrite (GzSkC3.plan_after_checks g offset whence CK) in HP.
    eapply (GzSkC4.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI).
    - intros HOV. rewrite HOV in HP. discriminate.
    - intros HGf a5' a6' m' j MU WM MI' FR ST' Hc'. rewrite HGf in HP. cbv beta iota zeta in HP.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC; [discriminate|].
      assert (Hhc : gz_how g <> COPY).
      { rewrite MR, Z.eqb_refl in EC. cbn [andb] in EC. apply Z.eqb_neq in EC. exact EC. }
      destruct (SysState.s64 (GzSkC3.seek_pos0 g whence + offset) <? gz_pos g) eqn:EL;
        [destruct (gz_mode g =? GZ_READ); discriminate|].
      injection HP as Epos.
      assert (HD : pos - gz_pos g <= GzSeekM.GZ_OFF_MAX)
        by (rewrite <- Epos; apply GzSkC7.ovf_false_dist; [exact HGf| lia]).
      assert (Hpos : -2^63 <= pos <= GzSeekM.GZ_OFF_MAX)
        by (rewrite <- Epos; pose proof (GzSkW4.s64_rng (GzSkC3.seek_pos0 g whence + offset));
            unfold GzSeekM.GZ_OFF_MAX; lia).
      rewrite Epos in EL |- *. apply Z.ltb_ge in EL.
      assert (PSP2 : p + 248 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= p) by (left; lia).
      assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite MR; apply Z.eqb_refl).
      assert (Hxp2 : -2^63 <= gz_pos g <= pos) by lia.
      eapply (GzSkW8.seek_read_tail_machine ra gp tp t0 t1 t2 s0 (Z_to_bv 64 offset) a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra _ Hp HPH MR Hrdb Hhr Hhc Hpos Hxp2 HD Hhv Hc' L1 L2 L3 L4 FR ST'
                LO0 LOSP SPHI PSP2 MI').
      intros m'' a1' a2' a4' a5'' a6'' nx' MU2 WM2 MI2 ST2 Hc2.
      assert (EF : GzSeekM.gz_seek_tail g pos = (pos, snd (GzSeekM.gz_seek_tail g pos)))
        by (unfold GzSeekM.gz_seek_tail; cbv zeta; destruct (gz_mode g =? GZ_READ); reflexivity).
      rewrite EF.
      destruct (GzSkC8.tail_skip_form g pos) as (h & nx2 & ps & sk & ET).
      assert (HRS : gzrest psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (LibBlkMap.bmap (d_blocks d) LBL) p
                      (snd (GzSeekM.gz_seek_tail g pos)) pa ma ia oa).
      { pose proof (fun Hold => GzSkC8.out_live_read_tail m (LibBlkMap.bmap (d_blocks d) LBL) g pos oa MR EL HD (proj1 Hhv) Hold)
          as HN.
        rewrite ET in HN |- *. cbn [snd] in HN |- *.
        apply GzSkC8.gzrest_seek_skip; [exact Hrest|]. intros _ Hold. exact (HN Hold). }
      assert (HRG' : gz_ranges (snd (GzSeekM.gz_seek_tail g pos)))
        by exact (GzSkC8.ranges_read_tail g pos HRG MR EL HD (proj2 Hpos)).
      assert (HRH' : GzReadM.gz_rhinv (snd (GzSeekM.gz_seek_tail g pos)))
        by exact (GzSeekM.gz_rhinv_seek_tail g pos (Hrd MR) EL HD).
      assert (HSB' : GzStateRebuildP.gz_same_blocks g (snd (GzSeekM.gz_seek_tail g pos)))
        by (rewrite ET; apply GzSkC8.gz_same_blocks_seek_skip).
      assert (HMD' : gz_mode (snd (GzSeekM.gz_seek_tail g pos)) = GZ_READ) by (rewrite ET; exact MR).
      assert (HBF' : gz_bufs (snd (GzSeekM.gz_seek_tail g pos)) = false ->
                     gz_in (snd (GzSeekM.gz_seek_tail g pos)) = None /\ gz_out (snd (GzSeekM.gz_seek_tail g pos)) = None)
        by (rewrite ET; exact Hbf).
      assert (HHP' : gz_in_heap (LibBlkMap.bmap (d_blocks d) LBL) (snd (GzSeekM.gz_seek_tail g pos)) LBL)
        by (rewrite ET; exact Hheap).
      set (g' := snd (GzSeekM.gz_seek_tail g pos)) in *.
      assert (MUC : munch [(bv_unsigned sp - 32, bv_unsigned sp); (p, p + 152); (p + 160, p + 176)] m m'').
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
        rewrite (MU2 x ltac:(cbn [outside]; split; [exact H2| split; [exact H3| exact I]])).
        apply MU. cbn [outside]. split; [exact H1| exact I]. }
      pose proof (wmono_trans psegsS m m' m'' WM WM2) as WMC.
      post_nfK_i.
      + exact Hpre.
      + clear; lia.
      + eapply munch_weaken; [| exact MUC]. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & _ & _ & H4 & H5 & _).
        split; [intro; apply H1; lia| split; [exact H4| split; [exact H5| exact I]]].
      + exact WMC.
      + exact MI2.
      + exact ST2.
      + eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUC WMC)
                                 | intros ?a ?Ha; cbn [outside];
                                   split; [clear - Ha HSEP2; lia| split; [clear - Ha PSY; lia| split; [clear - Ha PSY; lia| exact I]]]
                                 | exact HSYS].
      + eapply rw_cells_transport; [exact HERR| exact MUC| exact WMC|]. cbn [disjoint_from]. simpl_sizes.
        clear - PER HSEP1; lia.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + assert (AGR : forall a, (p <= a < p + 248 \/ gz_blks_fp (LibBlkMap.bmap (d_blocks d) LBL) (gz_owned g) a) ->
                      ~ gz_state_w p a -> m'' (wa a) = m (wa a)).
        { intros a Hd Hn. destruct (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS Hd) as [A0 A1].
          apply MUC. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
          rewrite EW. cbn [outside]. unfold gz_state_w in Hn.
          split; [clear - A1 HATL HLOD; lia| split; [clear - Hn; lia| split; [clear - Hn; lia| exact I]]]. }
        apply (GzStateRebuildP.gzrep_rebuild psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m'' _ p g g'
                 pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                 GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok Hrep HSB' HRS HRG' HBF'
                 (or_introl HMD') L1 L2 L3 L4 WMC AGR Hc2).
      + exact HHP'.
      + intros _. exact HRH'.
      + intros HW. exfalso. rewrite HMD' in HW. unfold GZ_READ, GZ_WRITE in HW. lia.
  Qed.
End SkTailRK.

 
Section SkCopyFK.
  Context {rc : runConstT}.

  Lemma gzseek64_copy_fail_postK :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B disp pos : Z) (e' : Z) (s' : SysState.sysS),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
      SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
        SysState.SEEK_CUR = (-1, e', s') ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until s'. intros Ha1 Ha2 Hw32 HP HL Hpre.
    assert (CK : GzSkC3.seek_ok_checks g whence)
      by (apply (GzSkC3.plan_checks g offset whence); rewrite HP; discriminate).
    apply (GzSkC1.seek_copy_fail_implM g offset whence disp pos d st _ _ e' s' HP HL).
    destruct (GzRewindCaseP.rewind_lsfail_d d e' s') as (D1 & D2 & D3 & D4 & D5 & D6).
    set (d' := ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d) in *.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HSELFB : forall a, p <= a < p + 248 -> 0 <= a < ATOP)
      by (intros a Ha; apply (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3.ranges_past g HRG) as HPa.
    pose proof (GzSkC3.ranges_pos g HRG) as Hxp.
    pose proof (GzSkC3.ranges_fd g HRG) as Hfd.
    pose proof (GzSkC3.ranges_have g HRG) as Hhv.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (LOSP48 : lo + 48 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
     
    assert (AGF0 : forall a, gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g a ->
                   0 <= a < ATOP /\ ~ (PLAN_TAB AddrPS.d_fabsent <= a < SYS_END AddrPS.d_fabsent)
                   /\ ~ (errno_addr tp <= a < errno_addr tp + 4)).
    { intros a Ha. rewrite HTPR.
      destruct (GzSkC6.gzfp_below st LB LBL m _ p g a HR0 Hheap HS Ha) as [A0 A1].
      destruct (GzSkC9.heap_not_tsys st (LB ++ LBL) m a HR0 (GzSkC9.gzfp_in_blk LB LBL _ p g a Hheap HS Ha)) as [N1 N2].
      split; [exact (conj A0 A1)| split; [exact N1| exact N2]]. }
    subst a0 a1 a2.
    rewrite (GzSkC3.plan_after_checks g offset whence CK) in HP.
    eapply (GzSkC4.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI).
    - intros HOV. rewrite HOV in HP. discriminate.
    - intros HGf a5' a6' m' j MU WM MI' FR ST' Hc'. rewrite HGf in HP. cbv beta iota zeta in HP.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC;
        [| destruct (_ <? gz_pos g); [destruct (gz_mode g =? GZ_READ)|]; discriminate].
      apply andb_prop in EC as [EM EH]. apply Z.eqb_eq in EM, EH.
      injection HP as Edisp Epos. rewrite Epos in Edisp |- *. subst disp.
      assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite EM; apply Z.eqb_refl).
      assert (PSP2 : p + 248 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= p) by (left; lia).
       
      assert (SC' : sys_cells psegsS AddrPS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d))).
      { eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU WM)| intros ?a ?Ha; cbn [outside]; split; [lia| exact I]
                                 | exact HSYS]. }
      assert (ERR' : rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
      { eapply rw_cells_transport; [exact HERR| exact MU| exact WM|]. cbn [disjoint_from]. simpl_sizes. lia. }
      assert (SE1 : errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp) by lia.
      assert (SE2 : SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent)
        by lia.
      eapply (GzSkW9.seek_copy_fail_machine ra gp tp t0 t1 t2 s0 (Z_to_bv 64 offset) a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
                e' s' _ F_tramp_sys_lseek.tramp_sys_lseek_spec Hp HPH EM Hrdb EH Hfd Hhv Hxp Hc' L1 L2 L3 L4 FR ST'
                LO0 LOSP48 SPHI PSP2 SC' ERR' MI' SE1 SE2 HSEP3 HTP HL).
      intros t0' t1' t2' a1' a2' a3' a4' a5'' a6'' a7' t3' t4' t5' t6' m'' MU2 WM2 MI2 ST2 SC2 ERR2.
      assert (MUC : munch [(bv_unsigned sp - 48, bv_unsigned sp); (PLAN_TAB AddrPS.d_fabsent, SYS_END AddrPS.d_fabsent);
                           (errno_addr tp, errno_addr tp + 4)] m m'').
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & _).
        unfold LSEEK_DEPTH in MU2.
        rewrite (MU2 x ltac:(cbn [outside]; split; [lia| split; [exact H2| split; [exact H3| exact I]]])).
        apply MU. cbn [outside]. split; [lia| exact I]. }
      pose proof (wmono_trans psegsS m m' m'' WM WM2) as WMC.
      post_nfK_i.
      + exact Hpre.
      + lia.
      + eapply munch_weaken; [| exact MUC]. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & H2 & H3 & _). split; [exact H1| split; [exact H2| split; [exact H3| exact I]]].
      + exact WMC.
      + exact MI2.
      + exact ST2.
      + rewrite D1. exact SC2.
      + rewrite D2. exact ERR2.
      + exact D4.
      + exact D3.
      + exact D5.
      + exact D6.
      + eapply gzrep_agree; [exact GzReadFrameP.grf_def_heap_frame_ok| exact GzReadFrameP.grf_inf_heap_frame_ok
                            | exact Hrep| exact WMC| intros b _; reflexivity|].
        intros a Ha. destruct (AGF0 a Ha) as (A0 & A1 & A2). apply MUC.
        assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 AH; lia).
        rewrite EW. cbn [outside]. split; [clear - A0 HATL HLOD; lia| split; [exact A1| split; [exact A2| exact I]]].
      + exact Hheap.
      + exact Hrd.
      + intros HW. exfalso. rewrite EM in HW. unfold GZ_READ, GZ_WRITE in HW. lia.
  Qed.
End SkCopyFK.

 
Section SkCopyNK.
  Context {rc : runConstT}.

  Lemma gzseek64_copy_nomsg_postK :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (offset whence lo B disp pos r : Z) (s' : SysState.sysS),
      bv_signed a1 = offset -> bv_signed a2 = whence -> gz_s32 whence ->
      GzSeekM.gzseek64_plan g offset whence = GzSeekM.SkCopy disp pos ->
      SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) disp
        SysState.SEEK_CUR = (r, DslZlibS.zt_errno (DState.d_t d), s') -> r <> -1 ->
      gz_msg g = GzNoMsg ->
      @GzSeekPS.gz_seek_pre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC
        8240 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsS (GzSeekPS.gzseek64_z g offset whence d) st
        (GzSeekPSK.gz_seek_postK psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepS.sched_fpS RMallocTree.rauxv_ok GzRepsC.gz_defrepC GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzseek64) fc None m (seg_rom psegsS)).
  Proof using rc.
    intros until s'. intros Ha1 Ha2 Hw32 HP HL HR Em Hpre.
    assert (CK : GzSkC3.seek_ok_checks g whence)
      by (apply (GzSkC3.plan_checks g offset whence); rewrite HP; discriminate).
    assert (HF : gz_msg_freed g = None) by (unfold gz_msg_freed; rewrite Em; reflexivity).
    apply (GzSkC1.seek_copy_ok_implM g offset whence disp pos d st _ _ r s' HP HL HR HF).
    destruct (GzRewindCaseP.rewind_lsfail_d d (DslZlibS.zt_errno (DState.d_t d)) s') as (D1 & D2 & D3 & D4 & D5 & D6).
    pose proof (GzRewindCaseP.sys_lseek_ok_range _ _ _ _ _ _ _ _ HL HR) as HRr.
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
      by (intros a Ha; apply (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS); left; exact Ha).
    assert (PSP : p + 248 <= bv_unsigned sp - 32)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (PSP48 : p + 248 <= bv_unsigned sp - 48)
      by (destruct (HSELFB (p + 247) ltac:(lia)); clear - HATL HLOD H0; lia).
    assert (HPH : p + 248 <= 2^47) by (clear - PSP HSPB HB47; lia).
    pose proof (GzSkC3.ranges_past g HRG) as HPa.
    pose proof (GzSkC3.ranges_pos g HRG) as Hxp.
    pose proof (GzSkC3.ranges_fd g HRG) as Hfd.
    pose proof (GzSkC3.ranges_have g HRG) as Hhv.
    assert (Ho : -2^63 <= offset < 2^63) by (rewrite <- Ha1; apply GzSkC5.signed_range).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ha1' : a1 = Z_to_bv 64 offset) by (rewrite <- Ha1; symmetry; apply GzSkC3.bv_of_signed).
    assert (Ha2' : a2 = Z_to_bv 64 whence) by (rewrite <- Ha2; symmetry; apply GzSkC3.bv_of_signed).
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (LOSP48 : lo + 48 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (K0 : exists k, In k (LB ++ LBL) /\ blk_addr k <= p /\ p + 248 <= blk_addr k + blk_size k).
    { destruct HS as (k0 & HL1 & HA1 & HN1). destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-. exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
    destruct K0 as (k0 & HK0 & HKA & HKN).
    assert (PSY : p + 248 <= PLAN_TAB AddrPS.d_fabsent \/ SYS_END AddrPS.d_fabsent <= p).
    { destruct (Z_le_gt_dec (p + 248) (PLAN_TAB AddrPS.d_fabsent)) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (SYS_END AddrPS.d_fabsent) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindP.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (PLAN_TAB AddrPS.d_fabsent)) HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. left. assert (PT : PLAN_TAB AddrPS.d_fabsent < SYS_END AddrPS.d_fabsent) by (unfold PLAN_TAB, SYS_END; lia).
        clear - H0 H1 PT; lia. }
    assert (PER : p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p).
    { rewrite HTPR.
      destruct (Z_le_gt_dec (p + 248) (errno_addr (Z_to_bv 64 RMallocRep.RATP))) as [H0|H0]; [left; exact H0|].
      destruct (Z_le_gt_dec (errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4) p) as [H1|H1]; [right; exact H1|].
      exfalso. apply (GzRewindP.rw_heap_apart_xsys st (LB ++ LBL) m (Z.max p (errno_addr (Z_to_bv 64 RMallocRep.RATP)))
                       HR0).
      - exists k0. split; [exact HK0| clear - HKA HKN H0 H1; lia].
      - left. right. clear - H0 H1; lia. }
    pose proof (GzSeekPinS.gzseek64_plan_pin g offset whence pos HRG Ho (or_intror (or_intror (ex_intro _ disp HP))))
      as HPIN.
    subst a0 a1 a2.
    rewrite (GzSkC3.plan_after_checks g offset whence CK) in HP.
    eapply (GzSkC4.seek_entry_to_ac ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 offset whence lo _
              Hp HPH CK Ho HPa Hxp Hc L1 L2 L3 L4 HSTK LO0 LOSP SPHI (or_introl PSP) HMI).
    - intros HOV. rewrite HOV in HP. discriminate.
    - intros HGf a5' a6' m' j MU WM MI' FR ST' Hc'. rewrite HGf in HP. cbv beta iota zeta in HP.
      destruct ((gz_mode g =? GZ_READ) && (gz_how g =? COPY)) eqn:EC;
        [| destruct (_ <? gz_pos g); [destruct (gz_mode g =? GZ_READ)|]; discriminate].
      apply andb_prop in EC as [EM EH]. apply Z.eqb_eq in EM, EH.
      injection HP as Edisp Epos. rewrite Epos in Edisp |- *. subst disp.
      assert (Hpos : -2^63 <= pos < 2^63)
        by (rewrite <- Epos; apply GzSkW4.s64_rng).
      assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite EM; apply Z.eqb_refl).
      assert (SC' : sys_cells psegsS AddrPS.d_fabsent m' (DslZlibS.zt_sys (DState.d_t d))).
      { eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU WM)
                                 | intros ?a ?Ha; cbn [outside]; split; [clear - Ha HSEP2; lia| exact I]
                                 | exact HSYS]. }
      assert (ERR' : rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))]).
      { eapply rw_cells_transport; [exact HERR| exact MU| exact WM|]. cbn [disjoint_from]. simpl_sizes.
        clear - HSEP1; lia. }
      assert (SE1 : errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp) by (clear - HSEP1; lia).
      assert (SE2 : SYS_END AddrPS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrPS.d_fabsent)
        by (clear - HSEP2; lia).
      eapply (GzSkW11.seek_copy_ok_nomsg_machine ra gp tp t0 t1 t2 s0 (Z_to_bv 64 offset) a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m' p g pa ia oa nx st0 jk hw ef rs fn ni no ao
                pad1 pad2 zr1 zr2 pos lo sp j s1 s0 ra (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
                r s' _ F_tramp_sys_lseek.tramp_sys_lseek_spec Hp HPH EM Hrdb EH Hfd Hhv Hxp Hc' L1 L2 L3 L4 FR ST'
                LO0 LOSP48 SPHI PSP48 PSY PER SC' ERR' MI' SE1 SE2 HSEP3 HTP HL HR HRr).
      intros t0' t1' t2' a1' a2' a3' a4' a5'' a6'' a7' t3' t4' t5' t6' m'' e2 MU2 WM2 MI2 ST2 SC2 Ee2 ERR2 Hc2.
      rewrite Ee2 in ERR2.
      assert (MUC : munch [(bv_unsigned sp - 48, bv_unsigned sp); (PLAN_TAB AddrPS.d_fabsent, SYS_END AddrPS.d_fabsent);
                           (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m'').
      { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & H3 & H4 & H5 & _).
        unfold LSEEK_DEPTH in MU2.
        rewrite (MU2 x ltac:(cbn [outside]; split; [clear - H1; lia| split; [exact H2| split; [exact H3| split; [exact H4|
                                                                                 split; [exact H5| exact I]]]]])).
        apply MU. cbn [outside]. split; [clear - H1; lia| exact I]. }
      pose proof (wmono_trans psegsS m m' m'' WM WM2) as WMC.
      post_nfK_i.
      + exact Hpre.
      + clear; lia.
      + exact MUC.
      + exact WMC.
      + exact MI2.
      + exact ST2.
      + rewrite D1. exact SC2.
      + rewrite D2. exact ERR2.
      + exact D4.
      + exact D3.
      + exact D5.
      + exact D6.
      + assert (AGR : forall a, (p <= a < p + 248 \/ gz_blks_fp (LibBlkMap.bmap (d_blocks d) LBL) (gz_owned g) a) ->
                      ~ gz_state_w p a -> m'' (wa a) = m (wa a)).
        { intros a Hd Hn.
          assert (KB : exists k, In k (LB ++ LBL) /\ blk_addr k <= a < blk_addr k + blk_size k).
          { destruct Hheap as (_ & HIN & _). destruct Hd as [Hd | (b & k & Hb & HLb & Hr)].
            - exists k0. split; [exact HK0| clear - HKA HKN Hd; lia].
            - destruct (HIN b (GzSkC7.in_tl (gz_blks g) b Hb)) as (k1 & HL1 & HI1).
              rewrite HLb in HL1. injection HL1 as <-.
              exists k. split; [apply in_or_app; right; exact HI1| clear - Hr; lia]. }
          destruct (GzSkC7.ownfp_below st LB LBL m _ p g a HR0 Hheap HS Hd) as [A0 A1].
          destruct (GzSkC9.heap_not_tsys st (LB ++ LBL) m a HR0 KB) as [N1 N2].
          apply MUC. assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
          rewrite EW. cbn [outside]. unfold gz_state_w in Hn. rewrite HTPR.
          split; [clear - A1 HATL HLOD; lia| split; [exact N1| split; [exact N2|
            split; [clear - Hn; lia| split; [clear - Hn; lia| exact I]]]]]. }
        eapply (GzStateRebuildP.gzrep_rebuild psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m'' _ p g
                 (GzSeekM.gz_seek_copy g pos) pa 0 ia oa _ st0 jk hw ef rs fn _ no ao pad1 pad2 zr1 zr2
                 GzReadFrameP.grf_def_heap_frame_ok GzReadFrameP.grf_inf_heap_frame_ok Hrep
                 (GzSkC10.gz_same_blocks_seek_copy g pos) (GzSkC10.gzrest_seek_copy m _ p g pos pa ia oa EM Hrest)
                 (GzSkC10.ranges_seek_copy g pos HRG Hpos HPIN)).
        * intros Hb. exact (Hbf Hb).
        * left. exact EM.
        * exact L1.
        * exact L2.
        * exact L3.
        * exact L4.
        * exact WMC.
        * exact AGR.
        * exact Hc2.
      + unfold gz_in_heap. rewrite (GzSkC10.seek_copy_blks g pos Em). exact Hheap.
      + intros _. exact (GzSeekM.gz_rhinv_seek_copy g pos (Hrd EM)).
      + intros HW. exfalso. change (gz_mode g = GZ_WRITE) in HW. rewrite EM in HW. unfold GZ_READ, GZ_WRITE in HW. lia.
  Qed.
End SkCopyNK.
