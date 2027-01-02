(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzErrorS StrError GzRunFacts GzRunS GzWriteRun GzWriteRunPf
  GzCompRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzZeroModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

 
Section TblF.
  Context {ptr : Type}.
  #[local] Abbreviation BL := (list (N * (ptr * Z))).

  Lemma okF_lookup_cons_ne : forall x b e (l : BL), x <> b -> blk_lookup x ((b, e) :: l) = blk_lookup x l.
  Proof.
    intros x b e l NE. cbn [blk_lookup]. destruct (N.eqb_spec b x) as [E|_]; [exfalso; exact (NE (eq_sym E))| reflexivity].
  Qed.

  Lemma okF_lookup_notin : forall b (l : BL), ~ In b (map fst l) -> blk_lookup b l = None.
  Proof.
    intros b l. induction l as [|[b' pq] l IH]; cbn; intros H; [reflexivity|].
    destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply H; left; reflexivity|].
    apply IH. intros Hin. apply H. right. exact Hin.
  Qed.

  Lemma okF_remove_mem : forall b y (l : BL), In y (blk_remove b l) -> In y l.
  Proof.
    intros b y l. induction l as [|[b' pq] l IH]; cbn; intros H; [exact H|].
    destruct (b' =? b)%N; [right; exact H|]. destruct H as [H|H]; [left; exact H| right; exact (IH H)].
  Qed.

  Lemma okF_remove_in : forall b x (l : BL), In x (map fst (blk_remove b l)) -> In x (map fst l).
  Proof.
    intros b x l H. apply in_map_iff in H. destruct H as [y [Ey Hy]]. apply in_map_iff.
    exists y. split; [exact Ey| exact (okF_remove_mem b y l Hy)].
  Qed.

  Lemma okF_remove_nodup : forall b (l : BL), List.NoDup (map fst l) -> List.NoDup (map fst (blk_remove b l)).
  Proof.
    intros b l. induction l as [|[b' pq] l IH]; intros ND; cbn; [exact ND|].
    cbn in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
    destruct (b' =? b)%N; [exact ND|]. cbn. constructor; [| exact (IH ND)].
    intros Hin. apply NI. exact (okF_remove_in b b' l Hin).
  Qed.

  Lemma okF_lookup_remove_ne : forall b x (l : BL), x <> b -> blk_lookup x (blk_remove b l) = blk_lookup x l.
  Proof.
    intros b x l NE. induction l as [|[b' pq] l IH]; cbn; [reflexivity|].
    destruct (N.eqb_spec b' b) as [->|NEb].
    - destruct (N.eqb_spec b x) as [->|_]; [exfalso; exact (NE eq_refl)| reflexivity].
    - cbn. destruct (b' =? x)%N; [reflexivity| exact IH].
  Qed.

  Lemma okF_lookup_remove_same : forall b (l : BL), List.NoDup (map fst l) -> blk_lookup b (blk_remove b l) = None.
  Proof.
    intros b l. induction l as [|[b' pq] l IH]; intros ND; cbn; [reflexivity|].
    cbn in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
    destruct (N.eqb_spec b' b) as [->|NEb].
    - apply okF_lookup_notin. exact NI.
    - cbn. destruct (N.eqb_spec b' b) as [E|_]; [exfalso; exact (NEb E)| exact (IH ND)].
  Qed.
End TblF.

Section GzZeroLiftF.
  Context {St ptr : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).
  #[local] Abbreviation iMF := (ZliftSKitF.implMF segs at_node fstep).
  #[local] Abbreviation LZ := (ZHooksS.zliftS dmalloc dfree ZHooksD.G0).
  #[local] Notation HK := (ZHooksS.hooksS ZHooksD.G0).

   
  Definition gz_oldkeepF (d d' : DS) : Prop :=
    forall (x : N) (e : ptr * Z), Z.of_N x < d_alloc_n d ->
      blk_lookup x (d_blocks d') = Some e -> blk_lookup x (d_blocks d) = Some e.

   
  Lemma zliftS_seq_dF :
    forall RNG A B garb (m1 : GH -> SM zgS A) (m2 : A -> GH -> SM zgS B) (d : DS)
           (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list zev)
           (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list zev) (s : St)
           (Q1 : A * DS -> St -> footprint -> machine_state -> Prop)
           (Q : B * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
      m1 (hooksS garb) (gs0 d) = Prog.MRet (a1, mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) ->
      (forall l, m2 a1 (hooksS garb) (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l)
                 = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l))) ->
      iMF RNG (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
      (forall d1 s1' RNG1 ms1, Q1 (a1, d1) s1' RNG1 ms1 ->
         d_alloc_n d1 = t1 -> d_sched32 d1 = d_sched32 d -> d_cfg d1 = d_cfg d ->
         d_t d1 = zt_set_errno (zt_set_sys (d_t d) s1) e1 ->
         map fst (d_blocks d1) = ZliftSeqDP.ids_replay (rev l1) (map fst (d_blocks d)) ->
         iMF RNG1 (zliftS dmalloc dfree garb (m2 a1) d1) s1' Q ms1) ->
      iMF RNG (zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
  Proof.
    intros RNG A B garb m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 s Q1 Q ms E1 E2 H1 HC.
    assert (E : (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) (hooksS garb) (gs0 d)
                = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l1))).
    { cbv beta. unfold ZIface.sbind. rewrite E1. cbn [Prog.mbind fst snd]. exact (E2 l1). }
    apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG B garb _ d a2 _ s Q ms E)).
    cbn [gs_log]. rewrite rev_app_distr.
    apply ZliftSKitF.replayD_appF.
    apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m1 d a1 _ s Q1 ms E1)) in H1.
    cbn [gs_log] in H1.
    eapply ZliftSKitF.implMF_bind_contP; [apply ZliftSeqDP.replayD_leaves_all| exact H1|].
    intros u D' s' RNG' ms' ((S1 & S2 & S3) & S4 & S5) H'.
    apply ZliftSKitF.implMF_modify_r in H'.
    set (g1 := mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 l1) in *.
    assert (HE : evtF segs RNG' (Q1 (a1, ZliftSKitP.zexit g1 D') s' RNG') ms') by exact H'.
    destruct (ZliftSKitP.zexit_fields g1 D') as (F1 & F2 & F3 & F4 & F5 & F6 & _).
    eapply ZliftSKitF.implMF_evt; [exact HE|]. intros ms1 HQ.
    specialize (HC _ _ _ _ HQ).
    assert (T3 : d_t (ZliftSKitP.zexit g1 D') = zt_set_errno (zt_set_sys (d_t d) s1) e1).
    { unfold ZliftSKitP.zexit. cbn [d_t sd_alloc_n sd_t]. rewrite S4. reflexivity. }
    specialize (HC F3 ltac:(rewrite F5; exact S1) ltac:(rewrite F6; exact S2) T3 ltac:(rewrite F4; exact S5)).
    assert (E2' : m2 a1 (hooksS garb) (gs0 (ZliftSKitP.zexit g1 D'))
                  = Prog.MRet (a2, mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 l2)).
    { pose proof (E2 []) as E20. rewrite app_nil_r in E20.
      change (gs0 (ZliftSKitP.zexit g1 D')) with (mkGS t1 (d_sched32 D') (d_cfg D') s1 e1 []).
      rewrite S1, S2. exact E20. }
    apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG' B garb (m2 a1) _ _ _ s' Q ms1 E2'))
      in HC.
    apply (ZliftSKitF.replayD_zexitF segs at_node fstep dmalloc dfree (rev l2) RNG' a2 g1
             (mkGS t2 (d_sched32 d) (d_cfg d) s2 e2 (l2 ++ l1)) D').
    exact HC.
  Qed.

  

  Lemma replay_oldkeepF : forall (d0 : DS) es (D : DS) (t : Z) own gr,
    ((0 < GzRunS.gz_ntick es)%nat ->
       0 <= t /\ d_alloc_n d0 <= t /\ t + Z.of_nat (GzRunS.gz_ntick es) <= 2^32
       /\ Forall (fun x => Z.of_N (fst x) < t) (d_blocks D)) ->
    List.NoDup (map fst (d_blocks D)) -> gz_oldkeepF d0 D ->
    GzRunS.gz_events_ok t own gr es ->
    ZcLift.mleaves (fun _ D' => gz_oldkeepF d0 D') (replayD dmalloc dfree es) D.
  Proof.
    intros d0 es. induction es as [|e es IH]; intros D t own gr HT ND OK EV.
    - cbn [replayD]. unfold ret. apply ZcLift.mleaves_retD. exact OK.
    - destruct e as [b req|tk|b]; cbn [replayD]; cbn [GzRunS.gz_events_ok] in EV.
      + destruct EV as [Eb EV].
        destruct (HT ltac:(cbn [GzRunS.gz_ntick]; lia)) as (T0 & TL & TB & LT). cbn [GzRunS.gz_ntick] in TB.
        assert (Ebz : Z.of_N b = t) by (rewrite Eb; apply Z2N.id; lia).
        assert (Fresh : ~ In b (map fst (d_blocks D))).
        { intros Hin. apply in_map_iff in Hin. destruct Hin as [[y pq] [Ey Hy]]. cbn in Ey. subst y.
          rewrite Forall_forall in LT. pose proof (LT _ Hy) as H0. cbn in H0. lia. }
        eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros r d' ->.
        destruct r as [p|]; [| apply ZcLift.mleaves_unrD].
        unfold modify.
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks D ((b, (p, req)) :: d_blocks D));
           reflexivity|].
        intros _ d'' ->.
        apply (IH _ (DslBytes.m32 (t + 1)) own (b :: gr)); [| | | exact EV].
        * intros Hpos.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t T0 ltac:(lia)) as E1.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
          rewrite E1. cbn [d_blocks sd_blocks].
          split; [lia|]. split; [lia|]. split; [lia|].
          constructor; [cbn [fst]; lia|]. eapply Forall_impl; [| exact LT]. intros [y pq] Hy. cbn in Hy |- *. lia.
        * cbn [d_blocks sd_blocks map fst]. constructor; [exact Fresh| exact ND].
        * intros x e Hx Hl. cbn [d_blocks sd_blocks] in Hl.
          rewrite (okF_lookup_cons_ne x b (p, req) (d_blocks D) ltac:(intros ->; lia)) in Hl. exact (OK x e Hx Hl).
      + destruct EV as [Ei EV].
        destruct (HT ltac:(cbn [GzRunS.gz_ntick]; lia)) as (T0 & TL & TB & LT). cbn [GzRunS.gz_ntick] in TB.
        apply (IH D (DslBytes.m32 (t + 1)) own gr); [| exact ND | exact OK | exact EV].
        intros Hpos.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t T0 ltac:(lia)) as E1.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
        rewrite E1. split; [lia|]. split; [lia|]. split; [lia|].
        eapply Forall_impl; [| exact LT]. intros [y pq] Hy. cbn in Hy |- *. lia.
      + destruct EV as [Hb EV].
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = D /\ d2 = D); split; reflexivity|].
        intros d1 d2 [-> ->]. destruct (blk_lookup b (d_blocks D)) as [[p n]|] eqn:HLk.
        * eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
          unfold modify.
          eapply ZcLift.mleaves_bindD;
            [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks D (blk_remove b (d_blocks D)));
             reflexivity|].
          intros _ d'' ->.
          apply (IH _ t own gr); [| | | exact EV].
          -- intros Hpos. destruct (HT ltac:(cbn [GzRunS.gz_ntick]; lia)) as (T0 & TL & TB & LT).
             cbn [GzRunS.gz_ntick] in TB. cbn [d_blocks sd_blocks].
             split; [exact T0|]. split; [exact TL|]. split; [exact TB|].
             rewrite Forall_forall in LT |- *. intros y Hy. exact (LT y (okF_remove_mem b y _ Hy)).
          -- cbn [d_blocks sd_blocks]. exact (okF_remove_nodup b _ ND).
          -- intros x e Hx Hl. cbn [d_blocks sd_blocks] in Hl.
             destruct (N.eq_dec x b) as [->|NE].
             ++ rewrite (okF_lookup_remove_same b _ ND) in Hl. discriminate Hl.
             ++ rewrite (okF_lookup_remove_ne b x _ NE) in Hl. exact (OK x e Hx Hl).
        * apply (IH D t own gr); [| exact ND | exact OK | exact EV].
          intros Hpos. exact (HT ltac:(cbn [GzRunS.gz_ntick]; lia)).
  Qed.

   
  Lemma zliftS_oldkeep_coreF : forall RNG A garb (m : GH -> SM zgS A) (n : Z) (d : DS) (own : list N)
      (s : St) (Q : A * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state) (a : A) (gh' : zgS)
      (es : list ZHooksD.zev),
    m (hooksS garb) (gs0 d) = Prog.MRet (a, gh') -> gs_log gh' = rev es ->
    GzRunS.gz_events_ok (d_alloc_n d) own [] es -> Z.of_nat (GzRunS.gz_ntick es) <= n ->
    List.NoDup own -> incl own (map fst (d_blocks d)) ->
    List.NoDup (map fst (d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
    0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
    iMF RNG (zliftS dmalloc dfree garb m d) s Q ms ->
    iMF RNG (zliftS dmalloc dfree garb m d) s (fun r s' RNG' ms' => Q r s' RNG' ms' /\ gz_oldkeepF d (snd r)) ms.
  Proof.
    intros RNG A garb m n d own s Q ms a gh' es E EL EV EN NDO INC ND LT T0 TR H.
    apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a gh' s _ ms E)).
    apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a gh' s Q ms E)) in H.
    rewrite EL, rev_involutive in H |- *.
    eapply ZliftSKitF.implMF_bind_contP;
      [apply (replay_oldkeepF d es d (d_alloc_n d) own [])| exact H|].
    - intros _. split; [exact T0|]. split; [lia|]. split; [lia| exact LT].
    - exact ND.
    - intros x e _ Hl. exact Hl.
    - exact EV.
    - intros u D' s' RNG' ms' OKD H'.
      apply ZliftSKitF.implMF_modify_l. apply ZliftSKitF.implMF_modify_r in H'.
      apply ZliftSKitF.implMF_retD. apply ZliftSKitF.implMF_retD in H'.
      eapply evtF_mono; [exact H'|]. cbv beta. intros ms0 HQ. split; [exact HQ|].
      cbn [snd]. intros x e Hx Hl. exact (OKD x e Hx Hl).
  Qed.

   
  Lemma zliftS_run_eqF : forall RNG {A} (m m' : GH -> ZIface.SM ZHooksS.zgS A) (d : DS) st
      (Q : A * DS -> St -> footprint -> machine_state -> Prop) ms,
    m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
    iMF RNG (LZ m' d) st Q ms -> iMF RNG (LZ m d) st Q ms.
  Proof.
    intros RNG A m m' d st Q ms E H.
    rewrite (ZliftSKitP.zliftS_gs0 dmalloc dfree A ZHooksD.G0 m d).
    rewrite (ZliftSKitP.zliftS_gs0 dmalloc dfree A ZHooksD.G0 m' d) in H.
    rewrite E. exact H.
  Qed.

   
  Lemma pass_seq5F : forall RNG (f : nat) (first : bool) (g : gzst) (d : DS) (st : St)
      (Q : (Z * gzst) * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state)
      (Q1 : (Z * gzst * list Z) * DS -> St -> footprint -> machine_state -> Prop),
    GzWriteRun.gz_wokw g -> 8 <= gz_size g -> 0 < gz_size g -> 0 < gz_skip g ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    List.NoDup (gz_blks (zpass_in first g)) ->
    incl (gz_blks (zpass_in first g)) (map fst (DState.d_blocks d)) ->
    List.NoDup (map fst (DState.d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 1 <= 2^32 ->
    iMF RNG (LZ (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m (zpass_in first g) [] ZW_NO_FLUSH) d)
      st Q1 ms ->
    (forall r g2 ext' es d1 st1 RNG1 ms1,
       GzCompRunPf.cm_rel (zpass_in first g) (gz_blks (zpass_in first g)) (r, g2)
         (GzRunS.gz_kept (gz_blks (zpass_in first g)) es) ->
       GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks (zpass_in first g)) [] es ->
       gz_oldkeepF d d1 ->
       Z.of_nat (GzRunS.gz_ntick es) <= GzCompRunPf.ntz (r, g2) ->
       (r = 0 -> gz_avail_in g2 = 0) ->
       DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
       Q1 ((r, g2, ext'), d1) st1 RNG1 ms1 ->
       iMF RNG1 (LZ (fun hk => zcont f g (r, g2) hk) d1) st1 Q ms1) ->
    iMF RNG (LZ (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) first g) d) st Q ms.
  Proof.
    intros RNG f first g d st Q ms Q1 WW Hs8 Hs0 Hsk SW NDO INC ND LT T0 TR Hc HC.
    assert (Hs : gz_size g <> 0) by (clear - Hs8; lia).
    destruct (zpass_in_ok first g WW Hs) as (WWc & Esc & _ & Eac0).
    set (gc := zpass_in first g) in *.
    assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
    destruct (GzCompRunPf.comp_m_nz gc ZW_NO_FLUSH (gz_blks gc) WWc ltac:(cbv; split; discriminate)
                ltac:(rewrite Esc; exact Hs) (Permutation_refl _) (ZHooksS.gs0 d) SW0)
      as ([r g2] & gh1 & es & Erun & EL & Esch & Ecfg & EV & Etk & Ent & _ & _ & SW1 & Hcm).
    assert (DR : r = 0 -> gz_avail_in g2 = 0).
    { intros Hr0. exact (f2g8 gc (ZHooksS.gs0 d) (r, g2) gh1 WWc ltac:(rewrite Esc; exact Hs8) SW0 Erun Hr0). }
    assert (Ent1 : Z.of_nat (GzRunS.gz_ntick es) <= 1)
      by (pose proof Ent as E'; unfold GzCompRunPf.ntz in E'; cbn [fst] in E'; destruct (r =? -1); lia).
    unfold gz_comp_m in Erun. apply sbind_mret in Erun. destruct Erun as (x & ghx & Ex & Eret).
    destruct x as [[r' g2'] e']. cbv beta iota in Eret. apply sret_mret in Eret. destruct Eret as [Erg Egh].
    injection Erg as <- <-. subst ghx.
    apply (zliftS_run_eqF RNG _
             (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc [] ZW_NO_FLUSH)
                          (fun x => let '(r0, g0, _) := x in zcont f g (r0, g0) hk)) d st Q ms).
    { cbv beta. rewrite (pass_run_eq HK f first g _ _ _ Ex). unfold ZIface.sbind. rewrite Ex.
      cbn [Prog.mbind fst snd]. reflexivity. }
    assert (EL' : ZHooksS.gs_log gh1 = rev es)
      by (cbn [ZHooksS.gs_log ZHooksS.gs0] in EL; rewrite ?app_nil_r in EL; exact EL).
    pose proof (zliftS_oldkeep_coreF RNG _ ZHooksD.G0
                  (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc [] ZW_NO_FLUSH) 1 d (gz_blks gc)
                  st Q1 ms (r, g2, e') gh1 es Ex EL' EV Ent1 NDO INC ND LT T0 TR Hc) as Hc'.
    destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EV.
    subst sch1 cfg1.
    assert (R2 : exists a2 gh2, zcont f g (r, g2) HK
                                  (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                                = Prog.MRet (a2, gh2)
                   /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
    { destruct Hcm as (WW2 & _ & (_ & Es2 & _ & _ & Ek2 & _ & Ea2 & _) & _). cbn [snd] in WW2, Es2, Ek2, Ea2.
      destruct (zpass_in_ok first g WW Hs) as (_ & _ & Ekc & Eac). fold gc in Ekc, Eac.
      unfold zcont. cbv zeta.
      destruct (r =? -1); [eexists; eexists; split; [reflexivity| auto]|].
      match goal with |- context [if ?c then _ else _] => destruct c end;
        [eexists; eexists; split; [reflexivity| auto]|].
      lazymatch goal with |- context [zero_loop _ _ _ f false ?G3 ?GH] => set (g3 := G3); set (gh0 := GH) end.
      assert (W3 : GzWriteRun.gz_wokw g3).
      { destruct WW2 as [W2 WX2]. split.
        - apply (wok_zupd g2 _ W2). rewrite Ek2, Ekc. rewrite Eac in Ea2.
          destruct (Z.ltb_spec (gz_skip g) (gz_size g)); lia.
        - exact (GzCompRunPf.wokx_frame g2 _ eq_refl eq_refl eq_refl eq_refl WX2). }
      assert (Hs3 : gz_size g3 <> 0) by (unfold g3; cbn [gz_set_skip gz_set_pos gz_size]; rewrite Es2, Esc; exact Hs).
      destruct (zero_loop_run f false g3 gh0 W3 Hs3 SW1) as (a' & gh' & E' & S' & C' & _).
      exists a', gh'. split; [exact E'|]. rewrite S', C'. unfold gh0. cbn. auto. }
    destruct R2 as (a2 & gh2 & E2 & S2 & C2).
    destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
    assert (E2l : forall l, zcont f g (r, g2) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                            = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
    { intros l. exact (zcont_lfr ZHooksD.G0 f g (r, g2) _ _ _ E2 l). }
    apply (zliftS_seq_dF RNG _ _ ZHooksD.G0
             (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m gc [] ZW_NO_FLUSH)
             (fun x hk => let '(r0, g0, _) := x in zcont f g (r0, g0) hk)
             d (r, g2, e') t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms Ex E2l Hc').
    intros d1 st1 RNG1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
    apply (HC r g2 e' es d1 st1 RNG1 ms1 Hcm EV OK Ent DR).
    - rewrite Ean. exact Etk.
    - exact Esc1.
    - exact Ecf1.
    - rewrite Edt. exact SW1.
    - exact HQ1.
  Qed.

   
  Lemma zero_noinitF : forall RNG g d st (Q : (Z * gzst) * DS -> St -> footprint -> machine_state -> Prop) ms,
    gz_size g <> 0 ->
    iMF RNG (LZ (fun hk => zk2 g hk) d) st Q ms ->
    iMF RNG (LZ (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) d) st Q ms.
  Proof.
    intros RNG g d st Q ms Hs H.
    refine (zliftS_run_eqF RNG _ (fun hk => zk2 g hk) d st Q ms _ H).
    cbv beta. rewrite zero_m_eq. rewrite (proj2 (Z.eqb_neq _ _) Hs). reflexivity.
  Qed.

   
  Lemma zk2_avail0F : forall RNG g1 d st (Q : (Z * gzst) * DS -> St -> footprint -> machine_state -> Prop) ms,
    gz_avail_in g1 = 0 ->
    iMF RNG (LZ (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g1))) true g1)
              d) st Q ms ->
    iMF RNG (LZ (fun hk => zk2 g1 hk) d) st Q ms.
  Proof.
    intros RNG g1 d st Q ms Hav H. refine (zliftS_run_eqF RNG _ _ d st Q ms _ H).
    cbv beta. unfold zk2. rewrite Hav. reflexivity.
  Qed.

   
  Lemma zk3_okF : forall RNG r g2 d st (Q : (Z * gzst) * DS -> St -> footprint -> machine_state -> Prop) ms, r <> -1 ->
    iMF RNG (LZ (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S (Z.to_nat (gz_skip g2))) true g2)
              d) st Q ms ->
    iMF RNG (LZ (fun hk => zk3 (r, g2) hk) d) st Q ms.
  Proof.
    intros RNG r g2 d st Q ms Hr H. refine (zliftS_run_eqF RNG _ _ d st Q ms _ H).
    cbv beta. unfold zk3. cbv iota zeta. rewrite (proj2 (Z.eqb_neq _ _) Hr). reflexivity.
  Qed.

   
  Lemma zero_init_seq4F : forall RNG g d st (Q : (Z * gzst) * DS -> St -> footprint -> machine_state -> Prop) ms
      (Q1 : (Z * gzst) * DS -> St -> footprint -> machine_state -> Prop),
    GzWriteRun.gz_wokw g -> gz_size g = 0 -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    List.NoDup (gz_blks g) -> incl (gz_blks g) (map fst (DState.d_blocks d)) ->
    List.NoDup (map fst (DState.d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 7 <= 2^32 ->
    iMF RNG (LZ (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g) d) st Q1 ms ->
    (forall r g1 es d1 st1 RNG1 ms1,
       GzWriteRun.wrel g (r, g1) (GzRunS.gz_kept (gz_blks g) es) ->
       GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g) [] es ->
       gz_oldkeepF d d1 ->
       (r = 0 \/ r = -1) ->
       (r = 0 -> gz_size g1 = gz_want g /\ gz_skip g1 = gz_skip g) ->
       Z.of_nat (GzRunS.gz_ntick es) <= 7 ->
       DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
       Q1 ((r, g1), d1) st1 RNG1 ms1 ->
       iMF RNG1 (LZ (fun hk => zk1 (r, g1) hk) d1) st1 Q ms1) ->
    iMF RNG (LZ (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) d) st Q ms.
  Proof.
    intros RNG g d st Q ms Q1 WW Hs0 SW NDO INC ND LT T0 TR Hi HC.
    assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
    destruct (GzWriteRunPf.gz_init_runL g WW Hs0 (ZHooksS.gs0 d) SW0)
      as ([r g1] & gh1 & es & Erun & EL & Esch & Ecfg & EV & Etk & Ent & _ & _ & SW1 & Hw).
    assert (EL' : ZHooksS.gs_log gh1 = rev es)
      by (cbn [ZHooksS.gs_log ZHooksS.gs0] in EL; rewrite ?app_nil_r in EL; exact EL).
    pose proof (zliftS_oldkeep_coreF RNG _ ZHooksD.G0
                  (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g) 7 d (gz_blks g)
                  st Q1 ms (r, g1) gh1 es Erun EL' EV Ent NDO INC ND LT T0 TR Hi) as Hi'.
    pose proof (gz_init_res _ _ g _ _ _ Erun) as R01. cbn [fst] in R01.
    pose proof (gz_init_res0 _ _ g _ _ _ Erun) as R0. cbn [fst snd] in R0.
    pose proof (wok_want g (proj1 WW)) as HWt.
    refine (zliftS_run_eqF RNG _
              (fun hk => ZIface.sbind (gz_init_m hk (GzErrorS.gz_error_h hk) g) (fun rg => zk1 rg hk)) d st Q ms
              _ _).
    { cbv beta. rewrite zero_m_eq. rewrite Hs0. reflexivity. }
    destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EV.
    subst sch1 cfg1.
    assert (R2 : exists a2 gh2, zk1 (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                                = Prog.MRet (a2, gh2)
                   /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
    { pose proof Hw as (WW1 & _ & _). cbn [snd] in WW1.
      destruct (zk1_run (r, g1) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) WW1
                  ltac:(cbn [fst snd]; intros Hr; destruct R01 as [E0|E0];
                        [rewrite (proj1 (R0 E0)); lia| exact (False_ind _ (Hr E0))]) SW1)
        as (a' & gh' & E' & S' & C').
      exists a', gh'. split; [exact E'|]. rewrite S', C'. cbn. auto. }
    destruct R2 as (a2 & gh2 & E2 & S2 & C2).
    destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
    assert (E2l : forall l, zk1 (r, g1) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                            = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
    { intros l. exact (zk1_lfr ZHooksD.G0 (r, g1) _ _ _ E2 l). }
    apply (zliftS_seq_dF RNG _ _ ZHooksD.G0
             (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g)
             (fun rg hk => zk1 rg hk)
             d (r, g1) t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms Erun E2l Hi').
    intros d1 st1 RNG1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
    apply (HC r g1 es d1 st1 RNG1 ms1 Hw EV OK R01 R0 Ent).
    - rewrite Ean. exact Etk.
    - exact Esc1.
    - exact Ecf1.
    - rewrite Edt. exact SW1.
    - exact HQ1.
  Qed.

   
  Lemma zero_comp0_seq4F : forall RNG g1 d st
      (Q : (Z * gzst) * DS -> St -> footprint -> machine_state -> Prop) ms
      (Q1 : (Z * gzst * list Z) * DS -> St -> footprint -> machine_state -> Prop),
    GzWriteRun.gz_wokw g1 -> 8 <= gz_size g1 -> gz_avail_in g1 <> 0 ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    List.NoDup (gz_blks g1) -> incl (gz_blks g1) (map fst (DState.d_blocks d)) ->
    List.NoDup (map fst (DState.d_blocks d)) ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    0 <= DState.d_alloc_n d -> DState.d_alloc_n d + 1 <= 2^32 ->
    iMF RNG (LZ (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZW_NO_FLUSH) d) st Q1 ms ->
    (forall r g2 ext' es d1 st1 RNG1 ms1,
       GzCompRunPf.cm_rel g1 (gz_blks g1) (r, g2) (GzRunS.gz_kept (gz_blks g1) es) ->
       GzRunS.gz_events_ok (DState.d_alloc_n d) (gz_blks g1) [] es ->
       gz_oldkeepF d d1 ->
       Z.of_nat (GzRunS.gz_ntick es) <= GzCompRunPf.ntz (r, g2) ->
       (r = 0 -> gz_avail_in g2 = 0) ->
       DState.d_alloc_n d1 = GzRunFacts.gz_tick_end (DState.d_alloc_n d) es ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
       Q1 ((r, g2, ext'), d1) st1 RNG1 ms1 ->
       iMF RNG1 (LZ (fun hk => zk3 (r, g2) hk) d1) st1 Q ms1) ->
    iMF RNG (LZ (fun hk => zk2 g1 hk) d) st Q ms.
  Proof.
    intros RNG g1 d st Q ms Q1 WW Hs8 Hav SW NDO INC ND LT T0 TR Hc HC.
    assert (Hs : gz_size g1 <> 0) by (clear - Hs8; lia).
    assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
    destruct (GzCompRunPf.comp_m_nz g1 ZW_NO_FLUSH (gz_blks g1) WW ltac:(cbv; split; discriminate) Hs (Permutation_refl _)
                (ZHooksS.gs0 d) SW0)
      as ([r g2] & gh1 & es & Erun & EL & Esch & Ecfg & EV & Etk & Ent & _ & _ & SW1 & Hcm).
    assert (Ent1 : Z.of_nat (GzRunS.gz_ntick es) <= 1)
      by (pose proof Ent as E'; unfold GzCompRunPf.ntz in E'; cbn [fst] in E'; destruct (r =? -1); lia).
    assert (DR : r = 0 -> gz_avail_in g2 = 0).
    { intros Hr0. exact (f2g8 g1 (ZHooksS.gs0 d) (r, g2) gh1 WW Hs8 SW0 Erun Hr0). }
    unfold gz_comp_m in Erun. apply sbind_mret in Erun. destruct Erun as (x & ghx & Ex & Eret).
    destruct x as [[r' g2'] e']. cbv beta iota in Eret. apply sret_mret in Eret. destruct Eret as [Erg Egh].
    injection Erg as <- <-. subst ghx.
    assert (EL' : ZHooksS.gs_log gh1 = rev es)
      by (cbn [ZHooksS.gs_log ZHooksS.gs0] in EL; rewrite ?app_nil_r in EL; exact EL).
    pose proof (zliftS_oldkeep_coreF RNG _ ZHooksD.G0
                  (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZW_NO_FLUSH) 1 d (gz_blks g1)
                  st Q1 ms (r, g2, e') gh1 es Ex EL' EV Ent1 NDO INC ND LT T0 TR Hc) as Hc'.
    refine (zliftS_run_eqF RNG _
              (fun hk => ZIface.sbind (gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZW_NO_FLUSH)
                           (fun x => let '(r0, g0, _) := x in zk3 (r0, g0) hk)) d st Q ms _ _).
    { cbv beta. unfold zk2. rewrite (proj2 (Z.eqb_neq _ _) Hav). cbv iota.
      unfold gz_comp_m, ZIface.sbind. rewrite Ex. reflexivity. }
    destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
    cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EV.
    subst sch1 cfg1.
    assert (R2 : exists a2 gh2, zk3 (r, g2) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 [])
                                = Prog.MRet (a2, gh2)
                   /\ ZHooksS.gs_sched32 gh2 = DState.d_sched32 d /\ ZHooksS.gs_cfg gh2 = DState.d_cfg d).
    { pose proof Hcm as (WW2 & _ & (_ & Es2 & _) & _). cbn [snd] in WW2, Es2.
      destruct (zk3_run (r, g2) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) WW2
                  ltac:(cbn [snd]; rewrite Es2; exact Hs) SW1) as (a' & gh' & E' & S' & C').
      exists a', gh'. split; [exact E'|]. rewrite S', C'. cbn. auto. }
    destruct R2 as (a2 & gh2 & E2 & S2 & C2).
    destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
    assert (E2l : forall l, zk3 (r, g2) HK (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                            = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
    { intros l. exact (zk3_lfr ZHooksD.G0 (r, g2) _ _ _ E2 l). }
    apply (zliftS_seq_dF RNG _ _ ZHooksD.G0
             (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] ZW_NO_FLUSH)
             (fun x hk => let '(r0, g0, _) := x in zk3 (r0, g0) hk)
             d (r, g2, e') t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms Ex E2l Hc').
    intros d1 st1 RNG1 ms1 [HQ1 OK] Ean Esc1 Ecf1 Edt _.
    apply (HC r g2 e' es d1 st1 RNG1 ms1 Hcm EV OK Ent DR).
    - rewrite Ean. exact Etk.
    - exact Esc1.
    - exact Ecf1.
    - rewrite Edt. exact SW1.
    - exact HQ1.
  Qed.
End GzZeroLiftF.
