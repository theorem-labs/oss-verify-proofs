(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState GzRunFacts GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.
Import ListNotations.
Open Scope Z_scope.

Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module RN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.

Section GzLiftSeq.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).

   
  Lemma gzl_seq : forall (segs : list Segment) (A B : Type) (garb : Z -> Z -> Z) (m1 : GH -> ZIface.SM ZH.zgS A)
      (m2 : A -> GH -> ZIface.SM ZH.zgS B) (d : DS) (n1 j1 n2 j2 : Z) (own1 : list N) (R1 : A -> list N -> Prop)
      (own2 : A -> list N) (R2 : A -> B -> list N -> Prop) (s : St)
      (Q1 : A * DS -> St -> machine_state -> Prop) (Q : B * DS -> St -> machine_state -> Prop) (ms : machine_state),
    SysState.sys_wf (DslZlibS.zt_sys (d_t d)) ->
    RF.gz_runL n1 j1 garb m1 own1 R1 ->
    (forall a1 kept, R1 a1 kept -> RF.gz_runL n2 j2 garb (m2 a1) (own2 a1) (R2 a1)) ->
    (forall a1, RF.gz_lfr garb (m2 a1)) ->
    implM segs (ZH.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall a1 d1 s1 ms1, Q1 (a1, d1) s1 ms1 -> implM segs (ZH.zliftS dmalloc dfree garb (m2 a1) d1) s1 Q ms1) ->
    implM segs (ZH.zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
  Proof using Type.
    intros segs A B garb m1 m2 d n1 j1 n2 j2 own1 R1 own2 R2 s Q1 Q ms SW RL1 RL2 LF2 H1 H2.
    destruct (RL1 (ZH.gs0 d) SW) as (a1 & g1 & es1 & E1 & L1 & S1 & C1 & _ & _ & _ & _ & _ & SW1 & HR1).
    destruct g1 as [t1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs_log ZH.gs_sys ZH.gs0] in S1, C1, L1, SW1. subst sc1 cf1.
    destruct (RL2 a1 _ HR1 (ZH.mkGS t1 (d_sched32 d) (d_cfg d) sy1 er1 []) SW1)
      as (a2 & g2 & es2 & E2 & L2 & S2 & C2 & _).
    destruct g2 as [t2 sc2 cf2 sy2 er2 lg2].
    cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs_log] in S2, C2, L2. subst sc2 cf2.
    apply (@ZliftSKitP.zliftS_seq St ptr dmalloc dfree segs A B garb m1 m2 d a1 t1 sy1 er1 lg1 a2 t2 sy2 er2 lg2 s Q1 Q ms
             E1); [| exact H1 | exact (H2 a1)].
    intros l. pose proof (LF2 a1 _ _ _ E2 l) as E. unfold RF.gs_app, ZH.gs_with in E.
    cbn [ZH.gs_tick ZH.gs_sched32 ZH.gs_cfg ZH.gs_sys ZH.gs_errno ZH.gs_log app] in E. exact E.
  Qed.

   
  Lemma gzl_seq_nowf : forall (segs : list Segment) (A B : Type) (garb : Z -> Z -> Z) (m1 : GH -> ZIface.SM ZH.zgS A)
      (m2 : A -> GH -> ZIface.SM ZH.zgS B) (d : DS) (n1 j1 n2 j2 : Z) (own1 : list N) (R1 : A -> list N -> Prop)
      (own2 : A -> list N) (R2 : A -> B -> list N -> Prop) (s : St)
      (Q1 : A * DS -> St -> machine_state -> Prop) (Q : B * DS -> St -> machine_state -> Prop) (ms : machine_state),
    RN.gz_runL_nowf n1 j1 garb m1 own1 R1 ->
    (forall a1 kept, R1 a1 kept -> RN.gz_runL_nowf n2 j2 garb (m2 a1) (own2 a1) (R2 a1)) ->
    (forall a1, RF.gz_lfr garb (m2 a1)) ->
    implM segs (ZH.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall a1 d1 s1 ms1, Q1 (a1, d1) s1 ms1 -> implM segs (ZH.zliftS dmalloc dfree garb (m2 a1) d1) s1 Q ms1) ->
    implM segs (ZH.zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
  Proof using Type.
    intros segs A B garb m1 m2 d n1 j1 n2 j2 own1 R1 own2 R2 s Q1 Q ms RL1 RL2 LF2 H1 H2.
    destruct (RL1 (ZH.gs0 d)) as (a1 & g1 & es1 & E1 & L1 & S1 & C1 & _ & _ & _ & _ & _ & HR1).
    destruct g1 as [t1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs_log ZH.gs0] in S1, C1, L1. subst sc1 cf1.
    destruct (RL2 a1 _ HR1 (ZH.mkGS t1 (d_sched32 d) (d_cfg d) sy1 er1 [])) as (a2 & g2 & es2 & E2 & L2 & S2 & C2 & _).
    destruct g2 as [t2 sc2 cf2 sy2 er2 lg2].
    cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs_log] in S2, C2, L2. subst sc2 cf2.
    apply (@ZliftSKitP.zliftS_seq St ptr dmalloc dfree segs A B garb m1 m2 d a1 t1 sy1 er1 lg1 a2 t2 sy2 er2 lg2 s Q1 Q ms
             E1); [| exact H1 | exact (H2 a1)].
    intros l. pose proof (LF2 a1 _ _ _ E2 l) as E. unfold RF.gs_app, ZH.gs_with in E.
    cbn [ZH.gs_tick ZH.gs_sched32 ZH.gs_cfg ZH.gs_sys ZH.gs_errno ZH.gs_log app] in E. exact E.
  Qed.

   
  Lemma gzl_post_evt : forall (segs : list Segment) (A : Type) (c : Monad.M St A) (s : St)
      (Q' Q : A -> St -> machine_state -> Prop) (ms : machine_state),
    implM segs c s Q' ms -> (forall a s' ms', Q' a s' ms' -> evt segs (Q a s') ms') -> implM segs c s Q ms.
  Proof using Type.
    intros segs A c s Q' Q ms H K. unfold implM in *.
    eapply Startup_kit.impl_epost_evt; [exact H|]. intros [a s'] ms' HQ. exact (K a s' ms' HQ).
  Qed.

   
  Lemma gzl_implM_leaves : forall (segs : list Segment) (A : Type) (c : MD St ptr DslZlibS.zt DslZlibS.zobj A) (d : DS)
      (s : St) (Q : A * DS -> St -> machine_state -> Prop) (P : A -> DS -> Prop) (ms : machine_state),
    implM segs (c d) s Q ms -> ZcLift.mleaves P c d ->
    implM segs (c d) s (fun r s' ms' => Q r s' ms' /\ P (fst r) (snd r)) ms.
  Proof using Type.
    intros segs A c d s Q P ms H LV. unfold implM in *. specialize (LV s). revert ms H LV.
    generalize (c d s). intros t. induction t as [r|n k IH]; intros ms H LV; cbn in H, LV |- *.
    - destruct r as [|[[a d'] s']]; cbn in H, LV |- *; [exact H|].
      eapply evt_mono; [exact H|]. intros ms' HQ. exact (conj HQ LV).
    - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. exact (IH rsp _ (Hk rsp) (LV rsp)).
  Qed.

  

  Lemma gzl_lift_leaves : forall (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS A) (d : DS) (a : A)
      (g : ZH.zgS),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    ZcLift.mleaves (fun r d' => r = a /\ d_sched32 d' = d_sched32 d /\ d_cfg d' = d_cfg d
                                /\ d_alloc_n d' = ZH.gs_tick g /\ DslZlibS.zt_sys (d_t d') = ZH.gs_sys g
                                /\ DslZlibS.zt_errno (d_t d') = ZH.gs_errno g)
      (ZH.zliftS dmalloc dfree garb m) d.
  Proof using Type.
    intros A garb m d a g E. unfold ZH.zliftS.
    eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
    intros d1 d2 [-> ->]. rewrite E.
    eapply ZcLift.mleaves_bindD; [apply (ZHooksSFacts.replayD_leaves_dt dmalloc dfree)|].
    intros _ d3 ((S3 & C3 & _) & T3).
    eapply ZcLift.mleaves_bindD;
      [apply ZcLift.mleaves_modifyD with
         (P := fun _ d4 => d4 = sd_alloc_n (sd_t d3 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d3) (ZH.gs_sys g))
                                                       (ZH.gs_errno g))) (ZH.gs_tick g)); reflexivity|].
    intros _ d4 ->. apply ZcLift.mleaves_retD.
    destruct d3; cbn in S3, C3, T3 |- *. split; [reflexivity|]. split; [exact S3|]. split; [exact C3|].
    split; [reflexivity|]. split; reflexivity.
  Qed.

   
  Lemma gzl_replay_in : forall (l : list ZHooksD.zev) (d : DS),
    ZcLift.mleaves (fun _ d' => forall x e, In (x, e) (d_blocks d') -> In (x, e) (d_blocks d) \/ In x (GzRunS.gz_granted l))
      (ZHooksD.replayD dmalloc dfree l) d.
  Proof using Type.
    induction l as [|ev l IH]; intros d.
    - cbn [ZHooksD.replayD]. apply ZcLift.mleaves_retD. intros x e H. left. exact H.
    - destruct ev as [b req|tk|b]; cbn [ZHooksD.replayD GzRunS.gz_granted].
      + eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros r d' ->.
        destruct r as [pr|]; [| apply ZcLift.mleaves_unrD].
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d ((b, (pr, req)) :: d_blocks d)); reflexivity|].
        intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros u3 d3 H3 x e Hx.
        destruct (H3 x e Hx) as [H|H]; [| right; right; exact H].
        cbn [d_blocks sd_blocks] in H. destruct H as [H|H]; [injection H as <- _; right; left; reflexivity|].
        left. exact H.
      + eapply ZcLift.mleaves_mono; [apply IH|]. intros u3 d3 H3 x e Hx. exact (H3 x e Hx).
      + eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
        intros d1 d2 [-> ->]. destruct (ZHooksD.blk_lookup b (d_blocks d)) as [[pr n]|].
        * eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
          eapply ZcLift.mleaves_bindD;
            [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d (ZHooksD.blk_remove b (d_blocks d)));
             reflexivity|].
          intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros u3 d3 H3 x e Hx.
          destruct (H3 x e Hx) as [H|H]; [| right; exact H]. left.
          cbn [d_blocks sd_blocks] in H. revert H. generalize (d_blocks d) as bl0. clear.
          induction bl0 as [|[b' pq] bl IHb]; cbn [ZHooksD.blk_remove]; [tauto|].
          destruct (N.eqb b' b); [intros H; right; exact H|]. intros [H|H]; [left; exact H| right; exact (IHb H)].
        * eapply ZcLift.mleaves_mono; [apply IH|]. intros u3 d3 H3 x e Hx. exact (H3 x e Hx).
  Qed.

   
  Lemma gzl_granted_ge : forall (es : list ZHooksD.zev) (t : Z) (own granted : list N),
    GzRunS.gz_events_ok t own granted es -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^31 ->
    forall b, In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
  Proof using Type.
    induction es as [|ev es IH]; intros t own granted EV T0 TB b Hb; [destruct Hb|].
    assert (M32 : DslBytes.m32 (t + 1) = t + 1).
    { unfold DslBytes.m32, DslBytes.ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
      apply Z.mod_small. cbn [GzRunS.gz_ntick] in TB. destruct ev; cbn [GzRunS.gz_ntick] in TB; lia. }
    destruct ev as [b0 req|tk|b0]; cbn [GzRunS.gz_events_ok GzRunS.gz_granted GzRunS.gz_ntick] in EV, Hb, TB.
    - destruct EV as [-> EV']. destruct Hb as [<-|Hb]; [rewrite Z2N.id by lia; lia|].
      rewrite M32 in EV'. pose proof (IH (t + 1) own _ EV' ltac:(lia) ltac:(lia) b Hb). lia.
    - destruct EV as [_ EV']. rewrite M32 in EV'. pose proof (IH (t + 1) own _ EV' ltac:(lia) ltac:(lia) b Hb). lia.
    - destruct EV as [_ EV']. exact (IH t own _ EV' T0 TB b Hb).
  Qed.

  Lemma gzl_lookup_in : forall (x : N) (bl : list (N * (ptr * Z))) e, ZHooksD.blk_lookup x bl = Some e -> In (x, e) bl.
  Proof using Type.
    intros x bl e. induction bl as [|[b' pq] bl IH]; cbn [ZHooksD.blk_lookup]; [discriminate|].
    destruct (N.eqb_spec b' x) as [<-|_]; [intros H; injection H as ->; left; reflexivity| intros H; right; exact (IH H)].
  Qed.

  Lemma gzl_in_lookup : forall (x : N) (bl : list (N * (ptr * Z))) e, List.NoDup (map fst bl) -> In (x, e) bl ->
    ZHooksD.blk_lookup x bl = Some e.
  Proof using Type.
    intros x bl e. induction bl as [|[b' pq] bl IH]; intros ND H; [destruct H|].
    cbn [map fst] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND]. cbn [ZHooksD.blk_lookup].
    destruct H as [H|H].
    - injection H as -> ->. rewrite N.eqb_refl. reflexivity.
    - destruct (N.eqb_spec b' x) as [<-|_]; [| exact (IH ND H)].
      exfalso. apply NI. apply in_map_iff. exists (b', e). split; [reflexivity| exact H].
  Qed.

   
  Lemma gzl_fresh : forall (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS A) (d : DS) (a : A) (g : ZH.zgS)
      (own : list N),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    GzRunS.gz_events_ok (d_alloc_n d) own [] (rev (ZH.gs_log g)) -> 0 <= d_alloc_n d ->
    d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZH.gs_log g))) < 2^31 ->
    List.NoDup (map fst (d_blocks d)) ->
    ZcLift.mleaves (fun _ d' => forall x e, ZHooksD.blk_lookup x (d_blocks d') = Some e ->
                                  ZHooksD.blk_lookup x (d_blocks d) = Some e \/ d_alloc_n d <= Z.of_N x)
      (ZH.zliftS dmalloc dfree garb m) d.
  Proof using Type.
    intros A garb m d a g own E EV T0 TB ND. unfold ZH.zliftS.
    eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
    intros d1 d2 [-> ->]. rewrite E.
    eapply ZcLift.mleaves_bindD; [apply gzl_replay_in|]. intros u3 d3 H3.
    eapply ZcLift.mleaves_bindD;
      [apply ZcLift.mleaves_modifyD with
         (P := fun _ d4 => d4 = sd_alloc_n (sd_t d3 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d3) (ZH.gs_sys g))
                                                       (ZH.gs_errno g))) (ZH.gs_tick g)); reflexivity|].
    intros _ d4 ->. apply ZcLift.mleaves_retD. intros x e Hx.
    assert (Hx3 : In (x, e) (d_blocks d3)) by (destruct d3; exact (gzl_lookup_in x _ e Hx)).
    destruct (H3 x e Hx3) as [H|H]; [left; exact (gzl_in_lookup x _ e ND H)| right].
    exact (gzl_granted_ge _ _ own [] EV T0 TB x H).
  Qed.
End GzLiftSeq.
