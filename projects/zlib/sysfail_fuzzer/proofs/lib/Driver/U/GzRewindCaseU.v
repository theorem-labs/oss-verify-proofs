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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSeekPS GzCallP ZliftSKitP ZliftReplayZF GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSeekSU GzSeekSUK GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzStateRebuildCU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocE RMallocTree RMallocRep SchedRepSU ArmStmtSU F_tramp_sys_lseek RDriver_facts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocKit_B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import GzRewindWalkU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma post_last7 : forall A B C D E G H : Prop, A /\ B /\ C /\ D /\ E /\ G -> H -> A /\ B /\ C /\ D /\ E /\ G /\ H.
Proof. tauto. Qed.

 
Lemma rewind_lsfail_run : forall garb g (d : DS) e' s',
  GzSeekM.gzrewind_ok g = true ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
    SysState.SEEK_SET = (-1, e', s') ->
  GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) =
    Prog.MRet ((-1, g), ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []).
Proof.
  intros garb g d e' s' HOK HL. unfold GzSeekM.gzrewind_m. rewrite HOK.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. reflexivity.
Qed.
Lemma post_last9 : forall A B C D E G H I J : Prop, A /\ B /\ C /\ D /\ E /\ G -> H -> I -> J ->
  A /\ B /\ C /\ D /\ E /\ G /\ H /\ I /\ J.
Proof. intros A B C D E G H I J (a & b & c & d & e & g) h i j. repeat split; assumption. Qed.
 
Lemma blk_lookup_notin_U : forall (b : N) (bs : list (N * (bptr * Z))), ~ In b (map fst bs) -> ZHooksD.blk_lookup b bs = None.
Proof.
  intros b bs. induction bs as [|[b' pq] bs IH]; intros NI; cbn; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply NI; left; reflexivity|].
  apply IH. intros H. apply NI. right. exact H.
Qed.
Lemma blk_lookup_remove_self_U : forall (b : N) (bs : list (N * (bptr * Z))), List.NoDup (map fst bs) ->
  ZHooksD.blk_lookup b (ZHooksD.blk_remove b bs) = None.
Proof.
  intros b bs. induction bs as [|[b' pq] bs IH]; intros ND; cbn; [reflexivity|].
  cbn [map fst] in ND. inversion ND as [|? ? NI ND']; subst.
  destruct (N.eqb_spec b' b) as [->|NE]; [exact (blk_lookup_notin_U b bs NI)|].
  cbn. destruct (N.eqb_spec b' b) as [E|_]; [exfalso; exact (NE E)|]. exact (IH ND').
Qed.

 
Lemma rewind_lsfail_implM : forall (g : gzst) (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms e' s',
  GzSeekM.gzrewind_ok g = true ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
    SysState.SEEK_SET = (-1, e', s') ->
  evt psegsUS (Q ((-1, g), ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d) st) ms ->
  implM psegsUS (GzSeekPS.gzrewind_z g d) st Q ms.
Proof.
  intros g d st Q ms e' s' HOK HL HE. unfold GzSeekPS.gzrewind_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzrewind_m hk g) d (-1, g) _ st Q ms
                  (rewind_lsfail_run ZHooksD.G0 g d e' s' HOK HL))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. exact HE.
Qed.

 
Lemma rewind_lsfail_d : forall (d : DS) e' s',
  let d' := ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d in
  DslZlibS.zt_sys (DState.d_t d') = s' /\ DslZlibS.zt_errno (DState.d_t d') = e' /\ DState.d_alloc_n d' = DState.d_alloc_n d
  /\ DState.d_blocks d' = DState.d_blocks d /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d.
Proof.
  intros d e' s' d'.
  destruct (ZliftSKitP.zexit_fields (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' e' []) d)
    as (H1 & H2 & H3 & H4 & H5 & H6 & _).
  subst d'. cbn [ZHooksS.gs_with ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick] in H1, H2, H3.
  tauto.
Qed.

 
Section LiftBind.
  Context {St ptr T H : Type} (segs : list Segment).
  Lemma implMD_liftP_bind : forall {A B} (m : Monad.M St A) (f : A -> MD St ptr T H B) (d : dstate ptr T H) s Q ms,
    implM segs m s (fun a s' ms' => implM segs (f a d) s' Q ms') ms ->
    implM segs (bindD (liftP m) f d) s Q ms.
  Proof.
    intros A B m f d s Q ms H0. unfold bindD, liftP.
    refine (implM_bind segs _ _ s (fun p s' ms' => implM segs (f (fst p) (snd p)) s' Q ms') Q ms _ _).
    - refine (implM_bind segs _ _ s (fun a s' ms' => implM segs (f a d) s' Q ms') _ ms H0 _).
      intros a s' ms' Ha. apply implM_ret. apply evt_done. exact Ha.
    - intros p s' ms' Hp. exact Hp.
  Qed.
End LiftBind.

 
Lemma rewind_msg_run : forall garb g (d : DS) r s' b,
  GzSeekM.gzrewind_ok g = true ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
    SysState.SEEK_SET = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = Some b ->
  GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) =
    Prog.MRet ((0, gz_reset_m g),
               ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]).
Proof.
  intros garb g d r s' b HOK HL HR HF. unfold GzSeekM.gzrewind_m. rewrite HOK.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. cbn [Prog.mbind fst snd]. destruct (r =? -1) eqn:E; [apply Z.eqb_eq in E; contradiction|].
  unfold GzErrorS.gz_msg_free_h. rewrite HF. cbn [ZHooksS.hooksS ZHooksS.gh_free].
  unfold ZHooksS.tramp_free. reflexivity.
Qed.

 


 
Section RwC.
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
  Definition in_blks (LB : list block) (a : Z) : Prop := exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k.
  Definition tsys (tp : word) (a : Z) : Prop :=
    (PLAN_TAB AddrUS.d_fabsent <= a < SYS_END AddrUS.d_fabsent) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition xsys (tp : word) (a : Z) : Prop := tsys tp a \/ sched_fp a.
   
  Hypothesis HB : forall st LB m k, RHEAP st LB m -> In k LB -> 0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
   
  Hypothesis HAX : forall st LB m a, RHEAP st LB m -> in_blks LB a -> ~ xsys (Z_to_bv 64 RATPS) a.

   
  Lemma gzfp_outside : forall st LB LBL m L p g (sp tp : word) lo a,
    RHEAP st (LB ++ LBL) m -> gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 ->
    ATOP <= lo -> lo <= bv_unsigned sp - 32 -> tp = Z_to_bv 64 RATPS ->
    gzfp L p g a ->
    0 <= a < ATOP /\ outside [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                              (errno_addr tp, errno_addr tp + 4)] a.
  Proof.
    intros st LB LBL m L p g sp tp lo a HR HH HS ATL LOSP ETP HF.
    destruct HH as (_ & HIN & _).
    assert (KB : exists k, In k (LB ++ LBL) /\ blk_addr k <= a < blk_addr k + blk_size k).
    { destruct HF as [Hs | (b & k & Hb & _ & HLb & Hr)].
      - destruct HS as (k0 & HL0 & HA0 & HN0).
        destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL1 & HI1).
        rewrite HL0 in HL1. injection HL1 as <-.
        exists k0. split; [apply in_or_app; right; exact HI1| lia].
      - destruct (HIN b Hb) as (k1 & HL1 & HI1). rewrite HLb in HL1. injection HL1 as <-.
        exists k. split; [apply in_or_app; right; exact HI1| lia]. }
    destruct KB as (k & HK & HKr).
    destruct (HB _ _ _ k HR HK) as (B0 & B1 & B2).
    pose proof (HAX st (LB ++ LBL) m a HR (ex_intro _ k (conj HK HKr))) as NX.
    rewrite <- ETP in NX. unfold xsys, tsys in NX.
    split; [lia|]. cbn [outside]. split; [lia|]. split; [intro; apply NX; left; left; lia|].
    split; [intro; apply NX; left; right; lia| exact I].
  Qed.

  

  Hypothesis HRT : forall st LB m m', RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ in_blks LB (bv_unsigned x) -> ~ tsys (Z_to_bv 64 RATPS) (bv_unsigned x) ->
       m' x = m x) -> RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, rauxv_okS m B -> RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ in_blks LB (bv_unsigned x) /\ ~ tsys (Z_to_bv 64 RATPS) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> rauxv_okS m' B.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsUS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    rpresS LB sp X m m'.
  Hypothesis HSF : forall m m' d, sched_rep m d -> wmono psegsUS m m' -> (forall x : word, sched_fp (bv_unsigned x) -> m' x = m x) ->
    sched_rep m' d.
  Hypothesis HSB : forall a, sched_fp a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, sched_fp a -> ~ tsys (Z_to_bv 64 RATPS) a.
  Hypothesis HSD : forall m (d d' : DS), sched_rep m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> sched_rep m d'.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 RATPS) + 4 <= ATOP.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
   
  Hypothesis HBMI : forall bl LBL x k, bmapS bl LBL x = Some k -> In k LBL.

   
  Lemma gzrewind_lsfail :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B e' : Z) (s' : SysState.sysS),
      GzSeekM.gzrewind_ok g = true ->
      SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
        SysState.SEEK_SET = (-1, e', s') ->
      @GzSeekSU.gz_seek_preU rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep gz_infrep
        32 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsUS (GzSeekPS.gzrewind_z g d) st
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
  Proof.
    intros until s'. intros HOK HLS Hpre.
    apply (rewind_lsfail_implM g d st _ _ e' s' HOK HLS).
    destruct (rewind_lsfail_d d e' s') as (HD1 & HD2 & HD3 & HD4 & HD5 & HD6).
    destruct Hpre as [Hpre HPU].
    destruct Hpre as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    subst tp.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & _).
    assert (Hmode : gz_mode g = GZ_READ).
    { unfold GzSeekM.gzrewind_ok in HOK. apply andb_prop in HOK. destruct HOK as [H1 _]. apply Z.eqb_eq in H1. exact H1. }
    assert (Herr : gz_err g = 0 \/ gz_err g = -5).
    { unfold GzSeekM.gzrewind_ok, GzSeekM.Z_BUF_ERROR in HOK. apply andb_prop in HOK. destruct HOK as [_ H2].
      apply orb_prop in H2. destruct H2 as [H2|H2]; apply Z.eqb_eq in H2; [left| right]; exact H2. }
    assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; apply Z.eqb_refl).
    assert (HRGfd : -2^31 <= gz_fd g < 2^31) by (clear - HRG; unfold gz_ranges, gz_s32 in HRG; tauto).
    assert (HRGst : -2^63 <= gz_start g < 2^63) by (clear - HRG; unfold gz_ranges, gz_s64 in HRG; tauto).
    pose proof (@ATOP_lo rc) as AL.
    assert (PSP : p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p).
    { left. destruct HS as (k0 & HL1 & HA1 & HN1). destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-.
      destruct (HB _ _ _ k0 HR (in_or_app _ _ _ (or_intror HI2))) as (_ & _ & HK). lia. } assert (LOS : 0 <= lo /\ lo + 32 <= bv_unsigned sp /\ bv_unsigned sp <= 2^47) by (clear - HATL HLOD HSPB HB47 AL; lia). destruct LOS as (LOS0 & LOS1 & LOS2).
    eapply (rewind_lsfail_machine ra sp gp (Z_to_bv 64 RATPS) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) e' s' lo _
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sys_lseek.tramp_sys_lseekSU_spec Ha0 Hp Hmode Hrdb Herr HRGfd HRGst Hc L1 L2 L3 L4 HSTK
              LOS0 LOS1 LOS2 HSP16 PSP HSYS HERR HMI HSEP1 HSEP2 HSEP3 HTP HLS); [| exact HPU].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' ST' SC' ERR'.
    unfold GzSeekSUK.gz_seek_postK. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL.
    apply post_last9; [| intros k _; reflexivity | (unfold GzCallP.gz_lkeep; intros ? ? ? _ _ HkK; exact (HBMI _ _ _ _ HkK)) | (intros ? _ _; first [reflexivity | (match goal with H : DState.d_blocks _ = DState.d_blocks _ |- _ => rewrite H; reflexivity end) | (match goal with |- ?G => idtac "KB_GOAL" G end; fail 1)])].
    split; [reflexivity|].
    rewrite HD4.
    assert (AGR : forall x : word, bv_unsigned x < ATOP -> ~ tsys (Z_to_bv 64 RATPS) (bv_unsigned x) -> m' x = m x).
    { intros x Hx Hn. apply MU'. unfold tsys in Hn. cbn [outside].
      split; [clear - Hx HATL HLOD; lia|]. split; [intro; apply Hn; left; lia|]. split; [intro; apply Hn; right; lia| exact I]. }
    split.
    { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj HFRM HBRK)| rewrite HD3, HD4; exact (conj HND HIDS)]].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { eapply HAT; [exact HAUX| exact HR| exact WM'|]. intros x [(Hx & _ & Hn)|Hx]; [exact (AGR x Hx Hn)|].
        apply MU'. cbn [outside]. unfold PLAN_TAB, SYS_END in *.
        split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      split. { eapply HRT; [exact HR| exact WM'|]. intros x Hx _ Hn. exact (AGR x Hx Hn). }
      split. { exact HL0. }
      split.
      { eapply HRX; [exact HATL| intros k Hk; destruct (HB _ _ _ k HR Hk) as (_ & _ & HK); exact HK| exact WM'|].
        intros x Hlo Hn. apply MU'. unfold GzCallP.gz_xsys in Hn. cbn [outside].
        split; [clear - Hlo HLOD; lia|]. split; [intro; apply Hn; right; left; lia|]. split; [intro; apply Hn; right; right; left; lia| exact I]. }
      split. { rewrite HD1. exact SC'. }
      split. { rewrite HD2. exact ERR'. }
      split.
      { eapply HSD; [eapply HSF; [exact HSCH| exact WM'|]| exact HD5| exact HD3| exact HD6].
        intros x Hx. apply AGR; [destruct (HSB _ Hx); lia| exact (HSA _ Hx)]. }
      {   intros k Hk. left. exact Hk. } }
    split.
    { eapply gzrep_agree; [exact FDH| exact FIH| exact Hrep| exact WM'| intros b _; reflexivity|].
      intros a Ha. destruct (gzfp_outside st LB LBL m _ p g sp (Z_to_bv 64 RATPS) lo a HR Hheap HS HATL ltac:(lia) eq_refl Ha)
        as (HA0 & HOUT).
      pose proof (@ATOP_hi rc) as AH.
      assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
      apply MU'. rewrite EW. exact HOUT. }
    split; [exact Hheap|].
    split; [exact Hrd|].
    intros Hw. rewrite Hmode in Hw. unfold GZ_READ, GZ_WRITE in Hw. lia.
  Qed.
End RwC.

 
Lemma s64_nonneg_lt : forall x, (SysState.s64 x <? 0) = false -> 0 <= SysState.s64 x < 2^63.
Proof.
  intros x H. apply Z.ltb_ge in H. split; [exact H|]. revert H. unfold SysState.s64. cbv zeta.
  assert (B : 0 <= SysState.m64 x < 2^64) by (unfold SysState.m64; apply Z.mod_pos_bound; lia).
  destruct (SysState.m64 x <? 2^63) eqn:E; [apply Z.ltb_lt in E; lia| intros; lia].
Qed.

Lemma sys_lseek_ok_range : forall s e fd off wh r e' s',
  SysState.sys_lseek s e fd off wh = (r, e', s') -> r <> -1 -> 0 <= r < 2^63.
Proof.
  intros s e fd off wh r e' s'. unfold SysState.sys_lseek.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [dd|]; [| intros H; injection H as <- _ _; tauto].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c eqn:?
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:?
         end;
  intros H; injection H as H1 H2 H3; subst; intros HN; try (exfalso; apply HN; reflexivity).
  all: match goal with Hn : (SysState.s64 ?x <? 0) = false |- _ => exact (s64_nonneg_lt x Hn) end.
Qed.

 
Lemma rewind_ok_run : forall garb g (d : DS) r s',
  GzSeekM.gzrewind_ok g = true ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
    SysState.SEEK_SET = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = None ->
  GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) =
    Prog.MRet ((0, gz_reset_m g),
               ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) []).
Proof.
  intros garb g d r s' HOK HL HR HF. unfold GzSeekM.gzrewind_m. rewrite HOK.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek].
  unfold ZHooksS.sys_step, ZHooksS.gs0. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  rewrite HL. cbn [Prog.mbind fst snd]. destruct (r =? -1) eqn:E; [apply Z.eqb_eq in E; contradiction|].
  unfold GzErrorS.gz_msg_free_h. rewrite HF. reflexivity.
Qed.

 
Lemma rewind_ok_implM : forall (g : gzst) (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms r s',
  GzSeekM.gzrewind_ok g = true ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
    SysState.SEEK_SET = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = None ->
  evt psegsUS (Q ((0, gz_reset_m g),
                 ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s'
                                     (DslZlibS.zt_errno (DState.d_t d)) []) d) st) ms ->
  implM psegsUS (GzSeekPS.gzrewind_z g d) st Q ms.
Proof.
  intros g d st Q ms r s' HOK HL HR HF HE. unfold GzSeekPS.gzrewind_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzrewind_m hk g) d (0, gz_reset_m g) _ st Q ms
                  (rewind_ok_run ZHooksD.G0 g d r s' HOK HL HR HF))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. exact HE.
Qed.

 
Lemma gz_rhinv_reset_m : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_reset_m g).
Proof.
  intros g H.
  destruct H as (Hm & Hh & Hsz & Hhv & Hnx & Hai & Hni & Hsk & Hag & Hef & Hps & Hgz & Hst & Hw & Hs6 & Hs0 & Hcar
                 & Herr & Hpath).
  unfold gz_reset_m. rewrite Hm. cbv zeta. rewrite Z.eqb_refl.
  unfold GzReadM.gz_rhinv.
  cbn [gz_mode gz_how gz_size gz_in gz_out gz_have gz_next gz_avail_in gz_next_in gz_skip gz_again gz_eof gz_past
       gz_strm gz_want gz_err].
  split; [reflexivity|]. split; [left; reflexivity|]. split; [exact Hsz|].
  split; [lia|]. split; [intros E; lia|].
  split; [destruct Hsz as [(E & _)|(E & _)]; lia|]. split; [intros E; lia|]. split; [lia|].
  split; [left; reflexivity|]. split; [left; reflexivity|]. split; [left; reflexivity|].
  split; [intros E; exfalso; compute in E; discriminate|].
  split; [exact Hst|]. split; [exact Hw|]. split; [exact Hs6|]. split; [exact Hs0|]. split; [exact Hcar|].
  split; [left; reflexivity|].
  exact Hpath.
Qed.

 
 
 
Section RwOk.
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
  Definition ok_in_blks (LB : list block) (a : Z) : Prop := exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k.
  Definition ok_tsys (tp : word) (a : Z) : Prop :=
    (PLAN_TAB AddrUS.d_fabsent <= a < SYS_END AddrUS.d_fabsent) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition ok_xsys (tp : word) (a : Z) : Prop := ok_tsys tp a \/ sched_fp a.
  Hypothesis HB : forall st LB m k, RHEAP st LB m -> In k LB -> 0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, RHEAP st LB m -> ok_in_blks LB a -> ~ ok_xsys (Z_to_bv 64 RATPS) a.
  Hypothesis HRT : forall st LB m m', RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ ok_in_blks LB (bv_unsigned x) -> ~ ok_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) ->
       m' x = m x) -> RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, rauxv_okS m B -> RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ ok_in_blks LB (bv_unsigned x) /\ ~ ok_tsys (Z_to_bv 64 RATPS) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> rauxv_okS m' B.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsUS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    rpresS LB sp X m m'.
  Hypothesis HSF : forall m m' d, sched_rep m d -> wmono psegsUS m m' -> (forall x : word, sched_fp (bv_unsigned x) -> m' x = m x) ->
    sched_rep m' d.
  Hypothesis HSB : forall a, sched_fp a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, sched_fp a -> ~ ok_tsys (Z_to_bv 64 RATPS) a.
  Hypothesis HSD : forall m (d d' : DS), sched_rep m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> sched_rep m d'.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 RATPS) + 4 <= ATOP.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
   
  Hypothesis HBMI : forall bl LBL x k, bmapS bl LBL x = Some k -> In k LBL.

   
  Lemma heap_ival_apart : forall st LB m p lo hi, RHEAP st LB m -> (forall a, p <= a < p + 248 -> ok_in_blks LB a) ->
    lo < hi -> (forall a, lo <= a < hi -> ok_tsys (Z_to_bv 64 RATPS) a) -> p + 248 <= lo \/ hi <= p.
  Proof.
    intros st LB m p lo hi HR HS Hlh HT.
    destruct (Z_le_gt_dec (p + 248) lo) as [H|H]; [left; exact H|].
    destruct (Z_le_gt_dec hi p) as [H'|H']; [right; exact H'|].
    exfalso. apply (HAX st LB m (Z.max p lo) HR); [apply HS; lia| left; apply HT; lia].
  Qed.

   
  Lemma gzrewind_ok_nomsg :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B r e' : Z) (s' : SysState.sysS),
      GzSeekM.gzrewind_ok g = true ->
      SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
        SysState.SEEK_SET = (r, e', s') -> r <> -1 ->
      gz_msg g = GzNoMsg ->
      @GzSeekSU.gz_seek_preU rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS bmapS sched_rep rauxv_okS RATPS prelro0S gz_defrep gz_infrep
        32 GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsUS (GzSeekPS.gzrewind_z g d) st
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep gz_infrep
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
  Proof.
    intros until s'. intros HOK HLS HR Em Hpre.
    destruct (GzRewindWalkU.sys_lseek_ok_any_e _ _ (DslZlibS.zt_errno (DState.d_t d)) _ _ _ _ _ _ HLS HR) as [HLS' Ee].
    subst e'. clear HLS.
    pose proof (sys_lseek_ok_range _ _ _ _ _ _ _ _ HLS' HR) as HRr.
    assert (HF : gz_msg_freed g = None) by (unfold gz_msg_freed; rewrite Em; reflexivity).
    apply (rewind_ok_implM g d st _ _ r s' HOK HLS' HR HF).
    destruct (rewind_lsfail_d d (DslZlibS.zt_errno (DState.d_t d)) s') as (HD1 & HD2 & HD3 & HD4 & HD5 & HD6).
    destruct Hpre as [Hpre HPU].
    destruct Hpre as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS).
    subst tp.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & _).
    assert (Hma : ma = 0) by (destruct Hrest as (_ & _ & Hmsg & _); unfold msg_ok in Hmsg; rewrite Em in Hmsg; exact Hmsg).
    subst ma.
    assert (Hmode : gz_mode g = GZ_READ).
    { unfold GzSeekM.gzrewind_ok in HOK. apply andb_prop in HOK. destruct HOK as [H1 _]. apply Z.eqb_eq in H1. exact H1. }
    assert (Herr : gz_err g = 0 \/ gz_err g = -5).
    { unfold GzSeekM.gzrewind_ok, GzSeekM.Z_BUF_ERROR in HOK. apply andb_prop in HOK. destruct HOK as [_ H2].
      apply orb_prop in H2. destruct H2 as [H2|H2]; apply Z.eqb_eq in H2; [left| right]; exact H2. }
    assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; apply Z.eqb_refl).
    assert (HRGfd : -2^31 <= gz_fd g < 2^31) by (clear - HRG; unfold gz_ranges, gz_s32 in HRG; tauto).
    assert (HRGst : -2^63 <= gz_start g < 2^63) by (clear - HRG; unfold gz_ranges, gz_s64 in HRG; tauto).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH.
    assert (FRB : ATOP <= bv_unsigned sp - 32) by (clear - HATL HLOD; lia).
    pose proof Hheap as Hheap0.
    destruct Hheap0 as (_ & HIN & _).
     
    assert (HSELF : forall a, p <= a < p + 248 -> ok_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct HS as (k0 & HL1 & HA1 & HN1).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-.
      exists k0. split; [apply in_or_app; right; exact HI2| lia]. }
    assert (HOWN : forall a, gz_blks_fp (bmapS (DState.d_blocks d) LBL) (gz_owned g) a -> ok_in_blks (LB ++ LBL) a).
    { intros a (b & k & Hb & Hk & Hr).
      assert (Hb' : In b (gz_blks g)) by (unfold gz_owned in Hb; unfold gz_blks in *; cbn [tl app] in Hb |- *; right; exact Hb).
      destruct (HIN b Hb') as (k1 & HL1 & HI1). rewrite Hk in HL1. injection HL1 as <-.
      exists k. split; [apply in_or_app; right; exact HI1| exact Hr]. }
    assert (HBLK : forall a, ok_in_blks (LB ++ LBL) a -> 0 <= a < ATOP).
    { intros a (k & Hk & Hr). destruct (HB _ _ _ k HR0 Hk) as (B0 & B1 & B2). lia. }
    assert (PSP : p + 248 <= bv_unsigned sp - 32).
    { destruct (HBLK p (HSELF p ltac:(lia))). destruct (HBLK (p + 247) (HSELF (p + 247) ltac:(lia))). lia. }
    assert (PSY : p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p).
    { apply (heap_ival_apart st (LB ++ LBL) m p _ _ HR0 HSELF); [unfold PLAN_TAB, SYS_END; lia|].
      intros a Ha. left. exact Ha. }
    assert (PER : p + 248 <= errno_addr (Z_to_bv 64 RATPS) \/ errno_addr (Z_to_bv 64 RATPS) + 4 <= p).
    { apply (heap_ival_apart st (LB ++ LBL) m p _ _ HR0 HSELF); [lia|].
      intros a Ha. right. exact Ha. }
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). assert (LOS : 0 <= lo /\ lo + 32 <= bv_unsigned sp /\ bv_unsigned sp <= 2^47) by (clear - HATL HLOD HSPB HB47 AL AH; lia). destruct LOS as (LOS0 & LOS1 & LOS2).
    eapply (GzRewindWalkU.rewind_ok_nomsg_machine ra sp gp (Z_to_bv 64 RATPS) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
              s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) r s' lo _
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sys_lseek.tramp_sys_lseekSU_spec Ha0' Hp Hmode Hrdb Herr HRGfd HRGst eq_refl Hc L1 L2 L3 L4 HSTK
              LOS0 LOS1 LOS2 HSP16 PSP PSY PER HSYS HERR HMI HSEP1 HSEP2 HSEP3 HTP HLS' HR HRr); [| exact HPU].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' e2 MU' WM' MI' ST' SC' He2 ERR' HC'.
    unfold GzSeekSUK.gz_seek_postK. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL.
    apply post_last9; [| intros k _; reflexivity | (unfold GzCallP.gz_lkeep; intros ? ? ? _ _ HkK; exact (HBMI _ _ _ _ HkK)) | (intros ? _ _; first [reflexivity | (match goal with H : DState.d_blocks _ = DState.d_blocks _ |- _ => rewrite H; reflexivity end) | (match goal with |- ?G => idtac "KB_GOAL" G end; fail 1)])].
    split; [reflexivity|].
    rewrite HD4.
     
    assert (AGR : forall x : word, bv_unsigned x < ATOP -> ~ ok_in_blks (LB ++ LBL) (bv_unsigned x) ->
                  ~ ok_tsys (Z_to_bv 64 RATPS) (bv_unsigned x) -> m' x = m x).
    { intros x Hx Hb Hn. apply MU'. unfold ok_tsys in Hn. cbn [outside].
      split; [clear - Hx FRB; lia|]. split; [intro; apply Hn; left; lia|]. split; [intro; apply Hn; right; lia|].
      split; [intro; apply Hb, HSELF; lia|]. split; [intro; apply Hb, HSELF; lia| exact I]. }
    split.
    { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj HFRM HBRK)| rewrite HD3, HD4; exact (conj HND HIDS)]].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { eapply HAT; [exact HAUX| exact HR0| exact WM'|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGR x Hx Hb Hn)|].
        apply MU'. cbn [outside]. unfold PLAN_TAB, SYS_END in *.
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      split. { eapply HRT; [exact HR0| exact WM'|]. intros x Hx Hb Hn. exact (AGR x Hx Hb Hn). }
      split. { exact HL0. }
      split.
      { eapply HRX; [exact HATL| intros k Hk; destruct (HB _ _ _ k HR0 Hk) as (_ & _ & HK); exact HK| exact WM'|].
        intros x Hlo Hn. apply MU'. unfold GzCallP.gz_xsys in Hn. cbn [outside].
        split; [clear - Hlo HLOD; lia|]. split; [intro; apply Hn; right; left; lia|]. split; [intro; apply Hn; right; right; left; lia|].
        split; [intro; apply Hn; left; left; lia|]. split; [intro; apply Hn; left; left; lia| exact I]. }
      split. { rewrite HD1. exact SC'. }
      split. { rewrite HD2. rewrite He2 in ERR'. exact ERR'. }
      split.
      { eapply HSD; [eapply HSF; [exact HSCH| exact WM'|]| exact HD5| exact HD3| exact HD6].
        intros x Hx. destruct (HSB _ Hx) as [Hx0 Hx1]. apply AGR; [lia| | exact (HSA _ Hx)].
        intro Hb. apply (HAX _ _ _ _ HR0 Hb). right. exact Hx. }
      {   intros k Hk. left. exact Hk. } }
    split.
    { eapply (GzStateRebuildP.gzrep_reset_rebuild psegsUS gz_defrep gz_infrep m m' _ p g pa 0 ia oa _ st0 jk hw ef rs fn _
                no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Em Hrest L1 L2 L3 L4 WM' _ HC').
      Unshelve.
      intros a Ha Hw.
      assert (HIB : ok_in_blks (LB ++ LBL) a) by (destruct Ha as [Ha|Ha]; [apply HSELF; exact Ha| exact (HOWN a Ha)]).
      destruct (HBLK a HIB) as [Ha0b Ha1b].
      pose proof (HAX st (LB ++ LBL) m a HR0 HIB) as NX. unfold ok_xsys, ok_tsys in NX.
      assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - Ha0b Ha1b AH; lia).
      apply MU'. rewrite EW. cbn [outside]. unfold gz_state_w in Hw.
      split; [clear - Ha1b FRB; lia|]. split; [intro; apply NX; left; left; lia|]. split; [intro; apply NX; left; right; lia|].
      split; [intro; apply Hw; left; lia|]. split; [intro; apply Hw; right; lia| exact I]. }
    assert (EB : gz_blks (gz_reset_m g) = gz_blks g).
    { unfold gz_blks, gz_reset_m. cbv zeta.
      cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm]. rewrite Em. reflexivity. }
    split; [unfold gz_in_heap in *; rewrite EB; exact Hheap|].
    split; [intros _; apply gz_rhinv_reset_m; exact (Hrd Hmode)|].
    intros Hw. unfold gz_reset_m in Hw. rewrite Hmode in Hw. cbv zeta in Hw. cbn [gz_mode] in Hw.
    unfold GZ_READ, GZ_WRITE in Hw. lia.
  Qed.
End RwOk.


Lemma bptr_eqb_true : forall p q : bptr, bptr_eqb p q = true <-> p = q.
Proof.
  intros [a i] [b j]. unfold bptr_eqb. cbn [fst snd]. rewrite andb_true_iff, MallocKit_B.aptr_eqb_eq, Z.eqb_eq.
  split; [intros [-> ->]; reflexivity| intros E; injection E as -> ->; tauto].
Qed.

 
Lemma In_lb_remove_keep : forall pid l k, In k l -> blk_id k <> pid -> In k (lb_remove pid l).
Proof.
  intros pid l k. unfold lb_remove. induction l as [|b l IH]; intros Hk Hn; [destruct Hk|].
  rewrite filter_cons. destruct Hk as [->|Hk].
  - destruct (decide _) as [Y|N]; [left; reflexivity|].
    exfalso. apply N. destruct (bptr_eqb (blk_id k) pid) eqn:E; [apply bptr_eqb_true in E; contradiction| exact I].
  - destruct (decide _); [right|]; apply IH; assumption.
Qed.

 
Lemma In_lb_remove_inv : forall pid l k, In k (lb_remove pid l) -> In k l /\ blk_id k <> pid.
Proof.
  intros pid l k. unfold lb_remove. induction l as [|b l IH]; intros Hk; [destruct Hk|].
  rewrite filter_cons in Hk. destruct (decide _) as [Y|N].
  - destruct Hk as [<-|Hk].
    + split; [left; reflexivity|]. intros E. rewrite E in Y.
      assert (R : bptr_eqb pid pid = true) by (apply bptr_eqb_true; reflexivity). rewrite R in Y. exact Y.
    + destruct (IH Hk) as [H1 H2]. split; [right; exact H1| exact H2].
  - destruct (IH Hk) as [H1 H2]. split; [right; exact H1| exact H2].
Qed.

Lemma lb_remove_app_l : forall pid LB LBL, ~ In pid (map blk_id LB) ->
  lb_remove pid (LB ++ LBL) = LB ++ lb_remove pid LBL.
Proof.
  intros pid LB LBL. unfold lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
  cbn [app map] in H |- *. rewrite filter_cons. destruct (decide _) as [Y|N].
  - f_equal. apply IH. intros H'. apply H. right. exact H'.
  - exfalso. apply N. destruct (bptr_eqb (blk_id b) pid) eqn:Eb; [| exact I].
    apply bptr_eqb_true in Eb. apply H. left. exact Eb.
Qed.

 
Lemma lrem_lb_remove : forall b bl LBL k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  LibBlkMap.bmap bl LBL b = Some k -> LibBlkMap.lrem b bl LBL = lb_remove (blk_id k) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] k Hr ND Hm; cbn in Hr, Hm; try contradiction; try discriminate.
  cbn [LibBlkMap.lrem]. destruct (i =? b)%N eqn:E.
  - injection Hm as <-. symmetry. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_facts.lb_remove_head blk LBL ND).
  - pose proof (LibBlkMap.bmap_In _ _ _ _ Hm) as Hk.
    cbn [map] in ND. pose proof ND as ND0. apply NoDup_cons_iff in ND0. destruct ND0 as [NI ND'].
    assert (NE : blk_id blk <> blk_id k) by (intros Ex; apply NI; rewrite Ex; apply in_map; exact Hk).
    unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
    + f_equal. apply IH; [tauto| exact ND'| exact Hm].
    + exfalso. apply N. destruct (bptr_eqb (blk_id blk) (blk_id k)) eqn:Eb; [apply bptr_eqb_true in Eb; contradiction| exact I].
Qed.


 
Definition rw_msg_dexit (d : DS) (s' : SysState.sysS) (b : N) : DS :=
  ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
    (sd_blocks d (ZHooksD.blk_remove b (d_blocks d))).

Lemma rewind_msg_implM : forall (g : gzst) (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms
                                r s' b pid n,
  GzSeekM.gzrewind_ok g = true ->
  SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
    SysState.SEEK_SET = (r, DslZlibS.zt_errno (DState.d_t d), s') ->
  r <> -1 -> gz_msg_freed g = Some b -> ZHooksD.blk_lookup b (d_blocks d) = Some (pid, n) ->
  implM psegsUS (raw_free pid) st
    (fun _ s1 ms1 => evt psegsUS (Q ((0, gz_reset_m g), rw_msg_dexit d s' b) s1) ms1) ms ->
  implM psegsUS (GzSeekPS.gzrewind_z g d) st Q ms.
Proof.
  intros g d st Q ms r s' b pid n HOK HL HR HF Hlk HFREE. unfold GzSeekPS.gzrewind_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzrewind_m hk g) d (0, gz_reset_m g) _ st Q ms
                  (rewind_msg_run ZHooksD.G0 g d r s' b HOK HL HR HF))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
  apply (ZliftReplayZF.zliftS_replay_ZF raw_malloc raw_free psegsUS b [] _ _ d pid n st Q ms Hlk).
  apply ZcLift.implMD_assoc_l. apply implMD_liftP_bind.
  eapply implM_mono; [exact HFREE|]. intros [] s1 ms1 H1. cbv beta.
  apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. cbn [ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. apply implM_ret. exact H1.
Qed.


 
Lemma nodup_drop_mid : forall (x y a : N) (l1 l2 : list N),
  List.NoDup (x :: y :: l1 ++ a :: l2) -> In a (y :: l1 ++ l2) -> False.
Proof.
  intros x y a l1 l2 ND H. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
  change (y :: l1 ++ a :: l2) with ((y :: l1) ++ a :: l2) in ND. apply NoDup_remove_2 in ND. apply ND. exact H.
Qed.

Lemma nodup_drop_mid2 : forall (x y a : N) (l1 l2 : list N),
  List.NoDup (x :: y :: l1 ++ a :: l2) -> List.NoDup (x :: y :: l1 ++ l2).
Proof.
  intros x y a l1 l2 ND. change (x :: y :: l1 ++ a :: l2) with ((x :: y :: l1) ++ a :: l2) in ND.
  apply NoDup_remove_1 in ND. exact ND.
Qed.

Lemma msg_not_owned_reset : forall g b sm, gz_msg g = GzMsg b sm -> NoDup (gz_blks g) -> ~ In b (gz_owned (gz_reset_m g)).
Proof.
  intros g b sm Em ND Ho. apply NoDup_ListNoDup in ND.
  unfold gz_owned, gz_blks in Ho, ND. rewrite Em in ND.
  unfold gz_reset_m in Ho. cbv zeta in Ho. cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm tl app] in Ho, ND.
  rewrite app_assoc in Ho, ND.
  exact (nodup_drop_mid _ _ _ _ _ ND Ho).
Qed.

Section RwMsg.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).
   
  Hypothesis HFREE : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocE.rfree_stmt_e rc.
   
  Definition msg_in_blks (LB : list block) (a : Z) : Prop := exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k.
  Definition msg_tsys (tp : word) (a : Z) : Prop :=
    (PLAN_TAB AddrUS.d_fabsent <= a < SYS_END AddrUS.d_fabsent) \/ (errno_addr tp <= a < errno_addr tp + 4).
  Definition msg_xsys (tp : word) (a : Z) : Prop := msg_tsys tp a \/ SchedRepSU.sched_fpSU a.
  Hypothesis HB : forall st LB m k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> In k LB ->
    0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HAX : forall st LB m a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> msg_in_blks LB a -> ~ msg_xsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) a.
  Hypothesis HRT : forall st LB m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ msg_in_blks LB (bv_unsigned x) -> ~ msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x) ->
       m' x = m x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m B -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ msg_in_blks LB (bv_unsigned x) /\ ~ msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m' B.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4 <= ATOP.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsUS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    USpPres.rpres LB sp X m m'.
  Hypothesis HSB : forall a, SchedRepSU.sched_fpSU a -> 0 <= a < ATOP.
  Hypothesis HSA : forall a, SchedRepSU.sched_fpSU a -> ~ msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) a.
  Hypothesis HSD : forall m (d d' : DS), SCHED m d -> DState.d_sched32 d' = DState.d_sched32 d ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_cfg d' = DState.d_cfg d -> SCHED m d'.

  Lemma gzrewind_msg :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B r e' : Z) (s' : SysState.sysS) (b : N) (sm : list Z),
      GzSeekM.gzrewind_ok g = true ->
      SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (gz_fd g) (gz_start g)
        SysState.SEEK_SET = (r, e', s') -> r <> -1 ->
      gz_msg g = GzMsg b sm ->
      @GzSeekSU.gz_seek_preU rc psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
        GzSkStackU.GZREWIND_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsUS (GzSeekPS.gzrewind_z g d) st
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
  Proof.
    intros until sm. intros HOK HLS HR Em Hpre.
    destruct (GzRewindWalkU.sys_lseek_ok_any_e _ _ (DslZlibS.zt_errno (DState.d_t d)) _ _ _ _ _ _ HLS HR) as [HLS' Ee].
    subst e'. clear HLS.
    pose proof (sys_lseek_ok_range _ _ _ _ _ _ _ _ HLS' HR) as HRr.
    assert (Herr : gz_err g = 0 \/ gz_err g = -5).
    { unfold GzSeekM.gzrewind_ok, GzSeekM.Z_BUF_ERROR in HOK. apply andb_prop in HOK. destruct HOK as [_ H2].
      apply orb_prop in H2. destruct H2 as [H2|H2]; apply Z.eqb_eq in H2; [left| right]; exact H2. }
    assert (Hmode : gz_mode g = GZ_READ).
    { unfold GzSeekM.gzrewind_ok in HOK. apply andb_prop in HOK. destruct HOK as [H1 _]. apply Z.eqb_eq in H1. exact H1. }
    assert (HF : gz_msg_freed g = Some b).
    { unfold gz_msg_freed. rewrite Em. destruct Herr as [E|E]; rewrite E; reflexivity. }
    destruct Hpre as [Hpre HPU].
    rewrite GzSkStackU.GZREWIND_STACK_SU_val in Hpre.
    destruct Hpre as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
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
    apply (rewind_msg_implM g d st _ _ r s' b (blk_id k) (blk_size k) HOK HLS' HR HF Hlk).
     
    assert (Hrdb : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; apply Z.eqb_refl).
    assert (HRGfd : -2^31 <= gz_fd g < 2^31) by (clear - HRG; unfold gz_ranges, gz_s32 in HRG; tauto).
    assert (HRGst : -2^63 <= gz_start g < 2^63) by (clear - HRG; unfold gz_ranges, gz_s64 in HRG; tauto).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (FRB : ATOP <= bv_unsigned sp - 32) by (clear - HATL HLOD; lia).
     
    assert (LO0 : 0 <= lo) by (clear - HATL AL; lia).
    assert (LOSP : lo + 32 <= bv_unsigned sp) by (clear - HLOD; lia).
    assert (SPHI : bv_unsigned sp <= 2^47) by (clear - HSPB HB47; lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16)
      by (rewrite unsigned_lit by (clear - LO0 LOSP SPHI; lia); clear; lia).
    pose proof Hheap as Hheap0. destruct Hheap0 as (HNDB & HIN & HINJ).
    pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as HkL.
    assert (HkR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range (blk_addr k) (blk_size k))
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k HR0); apply in_or_app; right; exact HkL).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range in HkR.
    assert (HSELF : forall a, p <= a < p + 248 -> msg_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct HS as (k0 & HL1 & HA1 & HN1).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
      rewrite HL1 in HL2. injection HL2 as <-.
      exists k0. split; [apply in_or_app; right; exact HI2| clear - Ha HA1 HN1; lia]. }
    assert (HBLK : forall a, msg_in_blks (LB ++ LBL) a -> 0 <= a < ATOP).
    { intros a (k1 & Hk1 & Hr). destruct (HB _ _ _ k1 HR0 Hk1) as (B0 & B1 & B2). clear - Hr B0 B1 B2; lia. }
    assert (PSP : p + 248 <= bv_unsigned sp - 32).
    { destruct (HBLK (p + 247) (HSELF (p + 247) ltac:(clear; lia))) as [P2 P3]. clear - P3 FRB; lia. }
    assert (APART : forall lo' hi', lo' < hi' -> (forall a, lo' <= a < hi' -> msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) a) ->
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
    destruct k as [[pid A] n]. cbn [blk_id blk_addr blk_size fst snd] in *. subst A.
    assert (Hma : 0 < ma < 2^64) by (clear - HkR AH; lia).
     
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    eapply (GzRewindWalkU.rewind_msg_entry_to_free ra sp gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) r s' lo _
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.F_tramp_sys_lseek.tramp_sys_lseekSU_spec Ha0' Hp Hmode Hrdb Herr HRGfd HRGst Hma Hc L1 L2 L3 L4 HSTK
              LO0 LOSP SPHI HSP16 PSP PSY PER HSYS HERR HMI
              ltac:(clear - HSEP1; unfold errno_addr in *;
                    first [lia| match goal with |- ?G => idtac "SE1GOAL" G end;
                                match goal with H : ?T |- _ => idtac "SE1HYP" T end; fail])
              ltac:(clear - HSEP2; lia) HSEP3 HTP HLS' HR HRr); [| exact HPU].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 e2 MU WM MI ST FR SC He2 ERR HC1.
     
    assert (AGR2 : forall x : word, bv_unsigned x < ATOP -> ~ msg_in_blks (LB ++ LBL) (bv_unsigned x) ->
                   ~ msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x) -> m2 x = m x).
    { intros x Hx Hb Hn. apply MU. unfold msg_tsys in Hn. cbn [outside].
      split; [clear - Hx FRB; lia|]. split; [intro; apply Hn; left; lia|]. split; [intro; apply Hn; right; lia|].
      split; [intro; apply Hb, HSELF; lia|]. split; [intro; apply Hb, HSELF; lia| exact I]. }
    eapply implM_mono.
    { apply (HFREE (Z_to_bv 64 (AddrUS.f_gzrewind + 204)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP)
               t0' t1' t2' (Z_to_bv 64 p) s1 (Z_to_bv 64 ma) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3' t4' t5' t6' F fc m2 st (LB ++ LBL) pid ma n lo B (Z_to_bv 64 e2)).
      - eapply HRT; [exact HR0| exact WM|]. intros x Hx Hb Hn. exact (AGR2 x Hx Hb Hn).
      - apply in_or_app. right. exact HkL.
      - eapply HAT; [exact HAUX| exact HR0| exact WM|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGR2 x Hx Hb Hn)|].
        apply MU. cbn [outside].
        split; [clear - Hx HSPB; lia|]. split; [clear - Hx HSPB FRB AL; unfold PLAN_TAB, SYS_END; lia|].
        split; [clear - Hx HSPB FRB HTLS; lia|]. split; [clear - Hx HSPB PSP; lia|].
        split; [clear - Hx HSPB PSP; lia| exact I].
      - rewrite USP. lia.
      - rewrite USP. exact ST.
      - exact HATL.
      - rewrite USP. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_STACK. lia.
      - exact ERR.
      - exact MI.
      - reflexivity.
      - reflexivity. }
    intros [] s1' ms1 [HPOST HBRK'].
    destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & Ems
                       & MI3 & ST3 & ERR3 & AUX3 & PRES & FA & SO & RH3).
    subst ms1. rewrite USP in ST3.
    assert (AG : magree psegsUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr (lb_remove pid (LB ++ LBL)) (bv_unsigned sp - 16)) m2 m3)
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
      by (apply In_lb_remove_keep; [apply in_or_app; right; exact HI2| exact Hid]).
    assert (Hc3 : rw_cells psegsUS m3 p (GzRewindWalkU.s1_cells g pa ma ia oa (if gz_next_live g then oa + gz_next g else nx)
                                          st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { eapply rw_cells_magree; [exact AG| exact HC1|]. unfold GzRewindWalkU.s1_cells. cbn [cells_size csize Nat.add].
      intros a Ha. right. right. exists k0. split; [exact Hk0| clear - Ha HA1 HN1; lia]. }
    assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
    { eapply rw_cells_magree; [exact AG| exact FR|]. cbn [cells_size csize Nat.add]. intros a Ha. left. clear - Ha; lia. }
    match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
      replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    eapply (GzRewindWalkU.rewind_msg_from_free sp gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) u0 u1 u2 s1 ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F fc m3 p g pa ma ia oa
              (if gz_next_live g then oa + gz_next g else nx) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ra s0 lo _
              Hp PSP Hmode Hrdb Hc3 L1 L2 L3 L4 ST3 FR3 LO0 LOSP SPHI HSP16 MI3).
    intros w0 w1 w2 wa1 wa2 wa3 wa4 wa5 wa6 wa7 w3 w4 w5 w6 m' MUt WMt MIt STt HCt.
    unfold GzSeekSUK.gz_seek_postK. cbv beta iota.
    exists w0, w1, w2, wa1, wa2, wa3, wa4, wa5, wa6, wa7, w3, w4, w5, w6, F, fc, m', (LibBlkMap.lrem b (DState.d_blocks d) LBL).
     
    assert (EBK : DState.d_blocks (rw_msg_dexit d s' b) = ZHooksD.blk_remove b (DState.d_blocks d)).
    { unfold rw_msg_dexit.
      destruct (ZliftSKitP.zexit_fields
                  (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) s' (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
                  (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) as (_ & _ & _ & D4k & _).
      rewrite D4k. reflexivity. }
    apply post_last9; [| intros k _; reflexivity
      |  
        unfold GzCallP.gz_lkeep; intros x e kx _ Hl' HkK; rewrite EBK in Hl';
        assert (Hxb : x <> b) by (intros ->; rewrite (blk_lookup_remove_self_U b _ HND) in Hl'; discriminate Hl');
        rewrite <- (LibBlkMap.bmap_rem b _ LBL x HND Hxb HL0) in HkK; exact (LibBlkMap.bmap_In _ _ _ _ HkK)
      |  
        intros b0 _ Hb0; rewrite EBK; apply LibBlkMap.bmap_rem; [exact HND| | exact HL0];
        destruct Hb0 as [E0|Hb0];
        [intros E; rewrite <- E0 in E; cbn [gz_reset_m gz_self] in E; apply Hbs;
         first [exact E | symmetry; exact E]
        | intros E; subst b0; exact (msg_not_owned_reset g b sm Em HNDB Hb0)] ].
    split; [reflexivity|].
    unfold rw_msg_dexit.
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
      { rewrite (lrem_lb_remove b _ LBL (pid, ma, n) HL0 NDL Hk). cbn [blk_id fst].
        symmetry. exact (lb_remove_app_l pid LB LBL NIB). }
      assert (AGt : forall x : word, bv_unsigned x < ATOP -> ~ msg_in_blks (lb_remove pid (LB ++ LBL)) (bv_unsigned x) ->
                    m' x = m3 x).
      { intros x Hx Hb. apply MUt. cbn [outside].
        split; [intro Hw; apply Hb; exists k0; split; [exact Hk0| clear - Hw HA1 HN1; lia]|].
        split; [intro Hw; apply Hb; exists k0; split; [exact Hk0| clear - Hw HA1 HN1; lia]| exact I]. }
      split; [| split; [split; [exact HFRM| exact (HBRK' HBRK)]|]].
      2: {  
           rewrite D3, D4. cbn [ZHooksS.gs_tick ZHooksS.gs_with].
           pose proof (GzRunFacts.blocks_ids_remove _ _ b HIDS) as HI'. exact (conj (proj2 HI') HI'). }
      split; [exact MIt|]. split; [exact STt|].
      split.
      { eapply HAT; [exact AUX3| exact RH3| exact WMt|]. intros x [(Hx & Hb & Hn)|Hx]; [exact (AGt x Hx Hb)|].
        apply MUt. cbn [outside]. split; [clear - Hx HSPB PSP; lia|]. split; [clear - Hx HSPB PSP; lia| exact I]. }
      split. { rewrite ELB. eapply HRT; [exact RH3| exact WMt|]. intros x Hx Hb _. exact (AGt x Hx Hb). }
      split. { exact (LibBlkMap.lbl_rel_rem b _ LBL HL0). }
      split.
      { 

        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR0) as NDI0.
        apply (USpPres.rpres_trans _ _ _ m m2 m'); [| apply (USpPres.rpres_trans _ _ _ m2 m3 m')].
        - eapply HRX; [exact HATL| intros k' Hk'; destruct (HB _ _ _ k' HR0 Hk') as (_ & _ & HK); exact HK| exact WM|].
          intros x Hlo Hn. apply MU. cbn [outside].
          split; [clear - Hlo HLOD; lia|]. split; [intro Hw; apply Hn; right; left; exact Hw|].
          split; [intro Hw; apply Hn; right; right; left; exact Hw|].
          split; [intro Hw; apply Hn; left; left; clear - Hw; lia| split; [intro Hw; apply Hn; left; left; clear - Hw; lia| exact I]].
        - unfold USpPres.rpres. intros a Ha Hcl Hx. apply AG; [exact Ha|].
          destruct Hcl as [Hc1|[Hc1|(kb & Hkb & Hr)]]; [left; clear - Hc1; lia| right; left; exact Hc1|].
          right. right. exists kb. split; [|exact Hr]. apply In_lb_remove_keep; [exact Hkb|].
          intros E. apply Hx. left. right. exists b, (pid, ma, n). split; [exact Hbb|]. split; [exact Hbs|]. split; [exact Hk|].
          assert (Ek : kb = (pid, ma, n))
            by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kb (pid, ma, n) NDI0 Hkb
                         ltac:(apply in_or_app; right; exact HkL)); exact E).
          subst kb. cbn [blk_addr blk_size fst snd] in Hr |- *. exact Hr.
        - eapply HRX; [exact HATL| intros k' Hk'; destruct (HB _ _ _ k' HR0 Hk') as (_ & _ & HK); exact HK| exact WMt|].
          intros x Hlo Hn. apply MUt. cbn [outside].
          split; [intro Hw; apply Hn; left; left; clear - Hw; lia| split; [intro Hw; apply Hn; left; left; clear - Hw; lia| exact I]]. }
      split.
      {  
        rewrite D1. cbn [ZHooksS.gs_sys ZHooksS.gs_with].
        assert (SC3 : sys_cells psegsUS AddrUS.d_fabsent m3 s').
        { eapply sys_cells_magree; [exact AG| | exact SC]. intros a Ha. right. left.
          split; [clear - Ha; unfold PLAN_TAB, SYS_END in Ha; lia|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static.
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO;
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP.
          clear - Ha; unfold PLAN_TAB, SYS_END in Ha; lia. }
        eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUt WMt)| | exact SC3].
        intros a Ha. cbn [outside]. split; [clear - Ha PSY; lia| split; [clear - Ha PSY; lia| exact I]]. }
      split.
      {  
        rewrite D2. cbn [ZHooksS.gs_errno ZHooksS.gs_with]. rewrite <- He2.
        eapply rw_cells_transport; [exact ERR3| exact MUt| exact WMt|]. cbn [disjoint_from cells_size csize Nat.add].
        repeat match goal with |- context [Z.of_nat ?k] =>
          let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end.
        clear - PER;
        first [lia| match goal with |- ?G => idtac "ERRG" G end; match goal with H : ?T |- _ => idtac "ERRH" T end; fail]. }
      split.
      {  
        assert (SCH1 : SCHED m2 d).
        { eapply SchedRepSU.sched_repSU_magree; [apply (magree_of_munch _ _ _ _ MU WM)| | exact HSCH].
          intros a Ha. destruct (HSB a Ha) as [Hs0 Hs1]. pose proof (HSA a Ha) as Hn. unfold msg_tsys in Hn. cbn [outside].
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
          split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]|].
          split; [intro Hw; apply (HAX st (LB ++ LBL) m a HR0); [apply HSELF; clear - Hw; lia| right; exact Ha]| exact I]. }
        eapply HSD; [exact SCHt| rewrite D5; reflexivity| rewrite D3; reflexivity| rewrite D6; reflexivity]. }
      {  
        intros k1 Hk1. destruct (bptr_eqb (blk_id k1) pid) eqn:E.
        - apply bptr_eqb_true in E. right. assert (Ek : k1 = (pid, ma, n))
            by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL k1 (pid, ma, n) NDL Hk1 HkL); exact E).
          subst k1. intros a Ha. right. exists b, (pid, ma, n). split; [exact Hbb|]. split; [exact Hbs|].
          split; [exact Hk|]. exact Ha.
        - left. rewrite (lrem_lb_remove b _ LBL (pid, ma, n) HL0 NDL Hk). cbn [blk_id fst].
          apply In_lb_remove_keep; [exact Hk1| intro E'; apply bptr_eqb_true in E'; congruence]. } }
    split.
    {  
      pose proof Hrep as Hrep1.
      destruct Hrep1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & _ & _ & _ & _ & _ & _ & _ & _ & Hbf & Hmd & Hap).
      assert (HNO : ~ In b (gz_owned (gz_reset_m g))) by exact (msg_not_owned_reset g b sm Em HNDB).
      apply (GzStateRebuildCU.gzrepC_rebuild_drop m m' (LibBlkMap.bmap (DState.d_blocks d) LBL)
               (LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL))
               p g (gz_reset_m g) pa 0 ia oa (if gz_next_live g then oa + gz_next g else nx) st0 jk hw ef rs fn
               (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2 Hrep
               (GzStateRebuildP.gz_same_blocks_reset g)).
      - intros b0 Hb0. apply LibBlkMap.bmap_rem; [exact HND| | exact HL0].
        destruct Hb0 as [->|Hb0]; [intros E; apply Hbs; symmetry; exact E| intros E; subst b0; exact (HNO Hb0)].
      - exact (GzStateRebuildP.gzrest_reset_any psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m _ p g pa ma ia oa Hrest).
      - exact (GzStateRebuildP.gz_ranges_reset g HRG).
      - exact Hbf.
      - exact Hmd.
      - exact L1.
      - exact L2.
      - exact L3.
      - exact L4.
      - intros a Ha Hw.
        assert (HIB : msg_in_blks (lb_remove pid (LB ++ LBL)) a).
        { destruct Ha as [Ha|(b' & kb & Hb' & Hkb & Hr)].
          - exists k0. split; [exact Hk0| clear - Ha HA1 HN1; lia].
          - exists kb. split; [| exact Hr].
            assert (Hb'o : In b' (gz_owned g))
              by exact (GzStateRebuildP.owned_same_blocks g (gz_reset_m g) (GzStateRebuildP.gz_same_blocks_reset g) b' Hb').
            assert (Hb'g : In b' (gz_blks g))
              by (unfold gz_owned in Hb'o; unfold gz_blks in *; cbn [tl app] in Hb'o |- *; right; exact Hb'o).
            destruct (HIN b' Hb'g) as (k2 & Hk2 & Hk2L). rewrite Hkb in Hk2. injection Hk2 as <-.
            apply In_lb_remove_keep; [apply in_or_app; right; exact Hk2L|].
            intros E. apply HNO. replace b with b'; [exact Hb'|].
            apply (HINJ b' b kb (pid, ma, n) Hb'g Hbb Hkb Hk). cbn [blk_id fst]. exact E. }
        destruct HIB as (kc & Hkc & Hrc).
        destruct (In_lb_remove_inv _ _ _ Hkc) as [Hkc' _].
        destruct (HBLK a (ex_intro _ kc (conj Hkc' Hrc))) as [A0 A1].
        assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; clear - A0 A1 AH; lia).
        pose proof (HAX st (LB ++ LBL) m a HR0 (ex_intro _ kc (conj Hkc' Hrc))) as NX. unfold msg_xsys, msg_tsys in NX.
        unfold gz_state_w in Hw.
        transitivity (m3 (wa a)).
        { apply MUt. rewrite EW. cbn [outside].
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
      assert (HNO : ~ In b (gz_owned (gz_reset_m g))) by exact (msg_not_owned_reset g b sm Em HNDB).
      assert (BS : forall b0, In b0 (gz_blks (gz_reset_m g)) -> In b0 (gz_blks g) /\ b0 <> b).
      { intros b0 Hb0.
        change (gz_blks (gz_reset_m g)) with (gz_self (gz_reset_m g) :: gz_owned (gz_reset_m g)) in Hb0.
        destruct Hb0 as [E|Ho].
        - subst b0. split; [unfold gz_blks; left; reflexivity|]. intros E. apply Hbs. rewrite <- E. reflexivity.
        - split; [|intros E; subst b0; exact (HNO Ho)].
          pose proof (GzStateRebuildP.owned_same_blocks g (gz_reset_m g) (GzStateRebuildP.gz_same_blocks_reset g) b0 Ho)
            as Hgo.
          unfold gz_owned in Hgo. unfold gz_blks in *. cbn [tl app] in Hgo |- *. right. exact Hgo. }
      unfold gz_in_heap. split; [| split].
      - apply NoDup_ListNoDup. pose proof HNDB as ND. apply NoDup_ListNoDup in ND.
        unfold gz_blks in ND |- *. rewrite Em in ND. unfold gz_reset_m. cbv zeta.
        cbn [gz_self gz_path_blk gz_in gz_out gz_msg gz_strm app] in ND |- *.
        rewrite app_assoc in ND. rewrite app_assoc. exact (nodup_drop_mid2 _ _ _ _ _ ND).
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
    { intros _. apply GzSeekM.gz_rhinv_reset_m. exact (Hrd Hmode). }
    { intros Hw. unfold gz_reset_m in Hw. rewrite Hmode in Hw. cbv zeta in Hw. cbn [gz_mode] in Hw.
      unfold GZ_READ, GZ_WRITE in Hw. lia. }
  Qed.
End RwMsg.



 
Lemma rewind_refuse_implM : forall (g : gzst) (d : DS) st (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) ms,
  GzSeekM.gzrewind_ok g = false -> evt psegsUS (Q ((-1, g), d) st) ms -> implM psegsUS (GzSeekPS.gzrewind_z g d) st Q ms.
Proof.
  intros g d st Q ms HOK HE. unfold GzSeekPS.gzrewind_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzSeekM.gzrewind_m hk g) d (-1, g) (ZHooksS.gs0 d) st Q ms
                  ltac:(unfold GzSeekM.gzrewind_m; rewrite HOK; reflexivity))).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                                       (fun _ => DslMonad.retD (-1, g)) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. apply implM_ret. exact HE.
Qed.

 
Section RwRef.
  Context {rc : runConstT}.
  #[local] Abbreviation SCHED := (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation block := MallocBlocks.block.
  

  Hypothesis HB : forall st LB m k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> In k LB ->
    0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
  Hypothesis HRT : forall st LB m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, bv_unsigned x < ATOP -> ~ msg_in_blks LB (bv_unsigned x) -> ~ msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x) ->
       m' x = m x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m'.
  Hypothesis HAT : forall st LB m m' B, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m B -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> wmono psegsUS m m' ->
    (forall x : word, (bv_unsigned x < ATOP /\ ~ msg_in_blks LB (bv_unsigned x) /\ ~ msg_tsys (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) (bv_unsigned x))
       \/ B <= bv_unsigned x -> m' x = m x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok m' B.
  Hypothesis HTLS : errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4 <= ATOP.
  Hypothesis HRX : forall LB lo sp (X : Z -> Prop) m m', ATOP <= lo -> (forall k, In k LB -> blk_addr k + blk_size k <= ATOP) ->
    wmono psegsUS m m' -> (forall x : word, ~ (lo <= bv_unsigned x < sp) -> ~ X (bv_unsigned x) -> m' x = m x) ->
    USpPres.rpres LB sp X m m'.
  Hypothesis HSB : forall a, SchedRepSU.sched_fpSU a -> 0 <= a < ATOP.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC.
  Lemma gzrewind_refuse :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list MallocBlocks.block) (p : Z)
           (g : gzst) (lo B : Z),
      GzSeekM.gzrewind_ok g = false ->
      @GzSeekSU.gz_seek_preU rc psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP LibBlkMap.lbl_rel LibBlkMap.bmap SCHED
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP ArmStmtSU.prelro_cells0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
        GzSkStackU.GZREWIND_STACK_SU GzSeekPS.GZSEEK_TICKS a0 ra m st d LB LBL p g sp tp fc lo B ->
      implM psegsUS (GzSeekPS.gzrewind_z g d) st
        (GzSeekSUK.gz_seek_postK psegsUS AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel LibBlkMap.bmap
           SCHED SchedRepSU.sched_fpSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F d LB LBL lo p g m B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
  Proof.
    intros until B. intros HOK Hpre.
    apply rewind_refuse_implM; [exact HOK|].
    destruct Hpre as [Hpre HPU].
    rewrite GzSkStackU.GZREWIND_STACK_SU_val in Hpre.
    destruct Hpre as (Ha0 & Hp & Hrep & Hheap & Hrd & Hwr & Hdpre & Hxpre).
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
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof st (LB ++ LBL) m k0 HR0 ltac:(apply in_or_app; right; exact HI2)) as RG.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rblock_range in RG.
    assert (HPH : p + 248 <= 2^47) by (clear - RG HA1 HN1 HATL HLOD HSPB HB47; lia).
    assert (HMr : -2^31 <= gz_mode g < 2^31) by (clear - HRG; unfold gz_ranges, gz_s32 in HRG; tauto).
    assert (HEr : -2^31 <= gz_err g < 2^31) by (clear - HRG; unfold gz_ranges, gz_s32 in HRG; tauto).
    assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    pose proof (@ATOP_lo rc) as AL.
    assert (PSPr : p + 248 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= p)
      by (left; clear - RG HA1 HN1 HATL HLOD; lia).
     
    assert (GZA : forall a, gzfp (LibBlkMap.bmap (DState.d_blocks d) LBL) p g a -> 0 <= a < ATOP).
    { intros a HF. destruct HF as [Hs | (b' & k & Hb & _ & HLb & Hr)].
      - destruct (HB _ _ _ k0 HR0 (in_or_app _ _ _ (or_intror HI2))) as (B0 & _ & B2). clear - Hs HA1 HN1 B0 B2; lia.
      - destruct (HIN b' Hb) as (k1' & HL1' & HI1'). rewrite HLb in HL1'. injection HL1' as <-.
        destruct (HB _ _ _ k HR0 (in_or_app _ _ _ (or_intror HI1'))) as (B0 & _ & B2). clear - Hr B0 B2; lia. }
    eapply (rewind_refuse_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo _
              Ha0' Hp HPH HOK HMr HEr Hc L1 L2 L3 L4 HSTK ltac:(clear - HATL AL; lia) ltac:(clear - HLOD; lia)
              ltac:(clear - HSPB HB47; lia) HSP16 PSPr HMI); [| exact HPU].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' ST'.
     
    assert (AGB : forall x : word, bv_unsigned x < ATOP -> m' x = m x).
    { intros x Hx. apply MU'. cbn [outside]. split; [clear - Hx HATL HLOD; lia| exact I]. }
    unfold GzSeekSUK.gz_seek_postK. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m', LBL.
    apply post_last9; [| intros k _; reflexivity | (unfold GzCallP.gz_lkeep; intros ? ? ? _ _ HkK; exact (LibBlkMap.bmap_In _ _ _ _ HkK)) | (intros ? _ _; first [reflexivity | (match goal with H : DState.d_blocks _ = DState.d_blocks _ |- _ => rewrite H; reflexivity end) | (match goal with |- ?G => idtac "KB_GOAL" G end; fail 1)])].
    split; [reflexivity|].
    split.
    { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj HFRM HBRK)| exact (conj HND HIDS)]].
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { eapply HAT; [exact HAUX| exact HR0| exact WM'|]. intros x [(Hx & _ & _)|Hx].
        - exact (AGB x Hx).
        - apply MU'. cbn [outside]. split; [clear - Hx HSPB; lia| exact I]. }
      split. { eapply HRT; [exact HR0| exact WM'|]. intros x Hx _ _. exact (AGB x Hx). }
      split. { exact HL0. }
      split.
      { eapply HRX; [exact HATL| intros k Hk; destruct (HB _ _ _ k HR0 Hk) as (_ & _ & HK); exact HK| exact WM'|].
        intros x Hlo _. apply MU'. cbn [outside]. split; [clear - Hlo HLOD; lia| exact I]. }
      split.
      { eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU' WM')| | exact HSYS].
        intros a Ha. cbn [outside]. split; [clear - Ha HATL HLOD AL; unfold PLAN_TAB, SYS_END in Ha; lia| exact I]. }
      split.
      { eapply rw_cells_transport; [exact HERR| exact MU'| exact WM'|]. cbn [disjoint_from cells_size csize Nat.add].
        rewrite HTPR. clear - HTLS HATL HLOD. lia. }
      split.
      { eapply SchedRepSU.sched_repSU_magree; [apply (magree_of_munch _ _ _ _ MU' WM')| | exact HSCH].
        intros a Ha. destruct (HSB a Ha) as [_ Hs1]. cbn [outside]. split; [clear - Hs1 HATL HLOD; lia| exact I]. }
      { intros k Hk. left. exact Hk. } }
    split.
    { eapply gzrep_agree; [exact FDH| exact FIH| exact Hrep| exact WM'| intros b0 _; reflexivity|].
      intros a Ha. destruct (GZA a Ha) as (HA0 & HAT').
      pose proof (@ATOP_hi rc) as AH.
      assert (EW : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
      apply MU'. rewrite EW. cbn [outside]. split; [clear - HAT' HATL HLOD; lia| exact I]. }
    split; [exact Hheap|]. split; [exact Hrd|].
     
    intros Hw. destruct (Hwr Hw) as [Hh Hwi]. split; [exact Hh|].
    unfold GzCallP.gz_whinv in Hwi |- *. destruct Hwi as [Hwk Hsz]. split; [exact Hwk|].
    intros Hs0. destruct (Hsz Hs0) as (b' & s0' & k' & Hin & HLk & Hc136). exists b', s0', k'.
    split; [exact Hin|]. split; [exact HLk|].
    eapply rw_cells_transport; [exact Hc136| exact MU'| exact WM'|]. cbn [disjoint_from cells_size csize Nat.add].
    first [ (clear - PSPr; lia) | (cbn; clear - PSPr; lia)
          | (match goal with |- ?G => idtac "W136" G end; fail 1) ].
  Qed.
End RwRef.
