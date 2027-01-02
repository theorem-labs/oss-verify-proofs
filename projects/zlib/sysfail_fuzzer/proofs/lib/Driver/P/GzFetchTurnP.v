(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzReadRunPd GzRunFacts GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP GzLiftDropP GzFetchModelP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation lift m d := (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d).

Section GzFetchTurn.
  Variable segs : list Segment.

   
  Lemma lift_run_eq : forall {A : Type} (m m' : GH -> SMG A) (d : DS) (st : PState)
      (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
    implM segs (lift m' d) st Q ms -> implM segs (lift m d) st Q ms.
  Proof using Type.
    intros A m m' d st Q ms E H. unfold ZHooksS.zliftS in *.
    apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
  Qed.

  Lemma gf_turn_look : forall (f n : nat) (g1 : gzst) (d1 : DS) (st1 : PState)
      (Q1 : (Z * gzst) * DS -> PState -> machine_state -> Prop)
      (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    (gz_how g1 =? LOOK) = true ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) -> GzReadRun.gz_rinvE g1 -> GzReadRun.gz_rdW g1 ->
    implM segs (lift (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g1) d1) st1 Q1 ms ->
    (forall a1 d2 s2 ms2, Q1 (a1, d2) s2 ms2 -> implM segs (lift (GzFetchModelP.frest_look f n a1) d2) s2 Q ms2) ->
    implM segs (lift (GzFetchModelP.floop f (S n) g1) d1) st1 Q ms.
  Proof using Type.
    intros f n g1 d1 st1 Q1 Q ms HL SW RI RW H1 H2.
    apply (lift_run_eq _ (fun hk => ZIface.sbind (GzReadFuel.rd_look StrError.strerror_m hk g1)
                                      (fun a => GzFetchModelP.frest_look f n a hk))).
    { rewrite (GzFetchModelP.floop_look f n g1 _ HL). reflexivity. }
    exact (GzLiftSeqP.gzl_seq raw_malloc raw_free segs _ _ ZHooksD.G0
             (fun hk => GzReadFuel.rd_look StrError.strerror_m hk g1) (GzFetchModelP.frest_look f n) d1
             4 4 5 (4 * Z.of_nat n) (gz_blks g1) (GzReadRun.rrelW g1) (fun a => gz_blks (snd a))
             (fun a => GzReadRun.rrelW (snd a)) st1 Q1 Q ms SW (GzReadRunPd.gz_look_runW g1 RI RW)
             (fun a1 kept HR => GzFetchModelP.frest_look_run f n g1 a1 kept HR)
             (fun a1 => GzFetchModelP.frest_look_lfr ZHooksD.G0 f n a1) H1 H2).
  Qed.

  Lemma gf_turn_decomp : forall (f n : nat) (g1 : gzst) (d1 : DS) (st1 : PState)
      (Q1 : (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop)
      (Q : (Z * gzst) * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    gz_how g1 = GZIP ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) -> GzReadRun.gz_rinvE g1 -> GzReadRun.gz_rdW g1 ->
    implM segs (lift (fun hk => GzReadFuel.rd_decomp StrError.strerror_m f hk g1 GzReadM.GzToOut (2 * gz_size g1)) d1)
      st1 Q1 ms ->
    (forall a1 d2 s2 ms2, Q1 (a1, d2) s2 ms2 -> implM segs (lift (GzFetchModelP.frest_decomp f n a1) d2) s2 Q ms2) ->
    implM segs (lift (GzFetchModelP.floop f (S n) g1) d1) st1 Q ms.
  Proof using Type.
    intros f n g1 d1 st1 Q1 Q ms HG SW RI RW H1 H2.
    apply (lift_run_eq _
             (fun hk => ZIface.sbind
                          (GzReadFuel.rd_decomp StrError.strerror_m f hk g1 GzReadM.GzToOut (2 * gz_size g1))
                          (fun a => GzFetchModelP.frest_decomp f n a hk))).
    { rewrite GzFetchModelP.floop_decomp by (rewrite HG; reflexivity). reflexivity. }
    exact (GzLiftSeqP.gzl_seq raw_malloc raw_free segs _ _ ZHooksD.G0
             (fun hk => GzReadFuel.rd_decomp StrError.strerror_m f hk g1 GzReadM.GzToOut (2 * gz_size g1))
             (GzFetchModelP.frest_decomp f n) d1
             2 2 5 (4 * Z.of_nat n) (gz_blks g1) (GzReadRun.rrelW g1) (fun a => gz_blks (snd a))
             (fun a => GzReadRun.rrelW (snd a)) st1 Q1 Q ms SW (GzReadRunPd.gz_decomp_out_runW g1 f RI RW HG)
             (fun a1 kept HR => GzFetchModelP.frest_decomp_run f n g1 a1 kept HR)
             (fun a1 => GzFetchModelP.frest_decomp_lfr ZHooksD.G0 f n a1) H1 H2).
  Qed.

  Lemma gf_leaves : forall {A : Type} (m : GH -> SMG A) (n : A -> Z) (j : Z) (own : list N)
      (R : A -> list N -> Prop) (d1 : DS) (st1 : PState) (Q : A * DS -> PState -> machine_state -> Prop)
      (ms : machine_state),
    GzRunFacts.gz_runLd n j ZHooksD.G0 m own R ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
    0 <= DState.d_alloc_n d1 -> (forall a, DState.d_alloc_n d1 + n a < 2^32) ->
    implM segs (lift m d1) st1 Q ms ->
    implM segs (lift m d1) st1
      (fun r s' ms' => Q r s' ms'
         /\ DState.d_sched32 (snd r) = DState.d_sched32 d1 /\ DState.d_cfg (snd r) = DState.d_cfg d1
         /\ DState.d_alloc_n d1 <= DState.d_alloc_n (snd r) <= DState.d_alloc_n d1 + n (fst r)
         /\ (exists kept, R (fst r) kept)) ms.
  Proof using Type.
    intros A m n j own R d1 st1 Q ms RL SW H0 HB H1.
    destruct (RL (ZHooksS.gs0 d1) SW) as (a & gh' & es & E & _ & _ & _ & _ & T & K & _ & _ & _ & R0).
    eapply implM_mono;
      [exact (GzLiftSeqP.gzl_implM_leaves segs _ (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m) d1 st1 Q _ ms H1
                (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 m d1 a gh' E))|].
    intros [r d'] s' ms' (HQ & EA & S3 & C3 & A3 & _ & _). cbn [fst snd] in *. subst r.
    split; [exact HQ|]. split; [exact S3|]. split; [exact C3|].
    split; [| exists (GzRunS.gz_kept own es); exact R0].
    rewrite A3, T. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs0 ZHooksS.gs_tick].
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq _ _ H0)
      by (specialize (HB a); clear - K HB; lia).
    clear - K. lia.
  Qed.

  Lemma gf_leaves_run : forall {A : Type} (m : GH -> SMG A) (n : A -> Z) (j : Z) (own : list N)
      (R : A -> list N -> Prop) (d1 : DS) (st1 : PState) (Q : A * DS -> PState -> machine_state -> Prop)
      (ms : machine_state),
    GzRunFacts.gz_runLd n j ZHooksD.G0 m own R ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
    implM segs (lift m d1) st1 Q ms ->
    implM segs (lift m d1) st1
      (fun r s' ms' => Q r s' ms'
         /\ exists gh', m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1) = Prog.MRet (fst r, gh')
                        /\ DslZlibS.zt_sys (DState.d_t (snd r)) = ZHooksS.gs_sys gh') ms.
  Proof using Type.
    intros A m n j own R d1 st1 Q ms RL SW H1.
    destruct (RL (ZHooksS.gs0 d1) SW) as (a & gh' & es & E & _).
    eapply implM_mono;
      [exact (GzLiftSeqP.gzl_implM_leaves segs _ (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m) d1 st1 Q _ ms H1
                (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 m d1 a gh' E))|].
    intros [r d'] s' ms' (HQ & EA & _ & _ & _ & SY & _). cbn [fst snd] in *. subst r.
    split; [exact HQ|]. exists gh'. exact (conj E SY).
  Qed.

  Lemma gf_leaves_blk : forall {A : Type} (m : GH -> SMG A) (n : A -> Z) (j : Z) (own : list N)
      (R : A -> list N -> Prop) (d1 : DS) (st1 : PState) (Q : A * DS -> PState -> machine_state -> Prop)
      (ms : machine_state),
    GzRunFacts.gz_runLd n j ZHooksD.G0 m own R ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
    0 <= DState.d_alloc_n d1 -> (forall a, DState.d_alloc_n d1 + n a < 2^31) ->
    List.NoDup (map fst (DState.d_blocks d1)) ->
    (forall y, In y (DState.d_blocks d1) -> Z.of_N (fst y) < DState.d_alloc_n d1) ->
    implM segs (lift m d1) st1 Q ms ->
    implM segs (lift m d1) st1
      (fun r s' ms' => Q r s' ms'
         /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e ->
               ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x)
         /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e ->
               ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e \/ In x own)
         /\ (exists kept, R (fst r) kept
               /\ forall b, In b kept -> In b own \/ DState.d_alloc_n d1 <= Z.of_N b)) ms.
  Proof using Type.
    intros A m n j own R d1 st1 Q ms RL SW H0 HB ND IDS H1.
    destruct (RL (ZHooksS.gs0 d1) SW) as (a & gh' & es & E & L & _ & _ & EV & _ & K & _ & _ & _ & R0).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_log] in L, EV. rewrite app_nil_r in L.
    assert (ES : rev (ZHooksS.gs_log gh') = es) by (rewrite L; apply rev_involutive).
    assert (GR : forall b, In b (GzRunS.gz_kept own es) -> In b own \/ DState.d_alloc_n d1 <= Z.of_N b).
    { intros b Hb. destruct (GzRunFacts.gz_kept_incl es own b Hb) as [Ho|Hg]; [left; exact Ho| right].
      apply (GzLiftSeqP.gzl_granted_ge es (DState.d_alloc_n d1) own [] EV H0); [| exact Hg].
      specialize (HB a). clear - K HB. lia. }
    rewrite <- ES in EV, K.
    assert (HT : DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31)
      by (specialize (HB a); clear - K HB; lia).
    pose proof (GzLiftSeqP.gzl_fresh raw_malloc raw_free A ZHooksD.G0 m d1 a gh' own E EV H0 HT ND) as LF.
    pose proof (GzLiftDropP.gzl_dropped raw_malloc raw_free A ZHooksD.G0 m d1 a gh' own E EV H0 HT ND IDS) as LD.
    pose proof (GzLiftSeqP.gzl_implM_leaves segs _ (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m) d1 st1 Q _ ms H1
                  LF) as H2.
    pose proof (GzLiftSeqP.gzl_implM_leaves segs _ (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m) d1 st1 _ _ ms H2
                  LD) as H3.
    pose proof (GzLiftSeqP.gzl_implM_leaves segs _ (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m) d1 st1 _ _ ms H3
                  (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 m d1 a gh' E)) as H4.
    eapply implM_mono; [exact H4|].
    intros [r d'] s' ms' (((HQ & F1) & F2) & (EA & _)). cbn [fst snd] in *. subst r.
    split; [exact HQ|]. split; [exact F1|]. split; [exact F2|].
    exists (GzRunS.gz_kept own es). exact (conj R0 GR).
  Qed.
End GzFetchTurn.
