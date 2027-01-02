(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
Import ListNotations.
Open Scope Z_scope.

Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module GLS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzLiftSeqP.

Section GzLiftDrop.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).

  Lemma gzl_lookup_remove_ne : forall (b x : N) (bl : list (N * (ptr * Z))), b <> x ->
    ZHooksD.blk_lookup x (ZHooksD.blk_remove b bl) = ZHooksD.blk_lookup x bl.
  Proof using Type.
    intros b x bl NE. induction bl as [|[b' pq] bl IH]; [reflexivity|].
    cbn [ZHooksD.blk_remove].
    destruct (N.eqb_spec b' b) as [->|NEb].
    - cbn [ZHooksD.blk_lookup]. destruct (N.eqb_spec b x) as [E|_]; [contradiction| reflexivity].
    - cbn [ZHooksD.blk_lookup]. destruct (N.eqb b' x); [reflexivity| exact IH].
  Qed.

  

  Lemma gzl_replay_keep : forall (l : list ZHooksD.zev) (t : Z) (own granted : list N) (d : DS),
    GzRunS.gz_events_ok t own granted l -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick l) < 2^31 ->
    ZcLift.mleaves (fun _ d' => forall x e, ZHooksD.blk_lookup x (d_blocks d) = Some e -> Z.of_N x < t ->
                                  ~ In x granted -> ZHooksD.blk_lookup x (d_blocks d') = Some e \/ In x own)
      (ZHooksD.replayD dmalloc dfree l) d.
  Proof using Type.
    induction l as [|ev l IH]; intros t own granted d EV T0 TB.
    - cbn [ZHooksD.replayD]. apply ZcLift.mleaves_retD. intros x e Hd _ _. left. exact Hd.
    - assert (M32 : DslBytes.m32 (t + 1) = t + 1).
      { unfold DslBytes.m32, DslBytes.ones32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
        apply Z.mod_small. destruct ev; cbn [GzRunS.gz_ntick] in TB; lia. }
      destruct ev as [b req|tk|b]; cbn [ZHooksD.replayD GzRunS.gz_events_ok GzRunS.gz_ntick] in EV, TB |- *.
      + destruct EV as [Eb EV']. rewrite M32 in EV'.
        eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros r d' ->.
        destruct r as [pr|]; [| apply ZcLift.mleaves_unrD].
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d ((b, (pr, req)) :: d_blocks d)); reflexivity|].
        intros _ d'' ->.
        eapply ZcLift.mleaves_mono; [apply (IH (t + 1) own (b :: granted) _ EV' ltac:(lia) ltac:(lia))|].
        intros u3 d3 H3 x e Hd XT XG.
        assert (NE : b <> x) by (intros <-; subst b; rewrite Z2N.id in XT by lia; lia).
        apply H3.
        * cbn [d_blocks sd_blocks ZHooksD.blk_lookup]. destruct (N.eqb_spec b x) as [E|_]; [contradiction| exact Hd].
        * lia.
        * intros [E|E]; [exact (NE E)| exact (XG E)].
      + destruct EV as [_ EV']. rewrite M32 in EV'.
        eapply ZcLift.mleaves_mono; [apply (IH (t + 1) own granted _ EV' ltac:(lia) ltac:(lia))|].
        intros u3 d3 H3 x e Hd XT XG. exact (H3 x e Hd ltac:(lia) XG).
      + destruct EV as [Hb EV'].
        eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
        intros d1 d2 [-> ->]. destruct (ZHooksD.blk_lookup b (d_blocks d)) as [[pr n]|].
        * eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
          eapply ZcLift.mleaves_bindD;
            [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d (ZHooksD.blk_remove b (d_blocks d)));
             reflexivity|].
          intros _ d'' ->.
          eapply ZcLift.mleaves_mono; [apply (IH t own granted _ EV' T0 TB)|].
          intros u3 d3 H3 x e Hd XT XG.
          destruct (N.eqb_spec b x) as [<-|NE].
          -- destruct Hb as [Ho|Hg]; [right; exact Ho| exfalso; exact (XG Hg)].
          -- apply H3; [cbn [d_blocks sd_blocks]; rewrite gzl_lookup_remove_ne by exact NE; exact Hd| exact XT| exact XG].
        * eapply ZcLift.mleaves_mono; [apply (IH t own granted _ EV' T0 TB)|]. intros u3 d3 H3. exact H3.
  Qed.

  

  Lemma gzl_dropped : forall (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS A) (d : DS) (a : A)
      (g : ZH.zgS) (own : list N),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    GzRunS.gz_events_ok (d_alloc_n d) own [] (rev (ZH.gs_log g)) -> 0 <= d_alloc_n d ->
    d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZH.gs_log g))) < 2^31 ->
    List.NoDup (map fst (d_blocks d)) ->
    (forall y, In y (d_blocks d) -> Z.of_N (fst y) < d_alloc_n d) ->
    ZcLift.mleaves (fun _ d' => forall x e, ZHooksD.blk_lookup x (d_blocks d) = Some e ->
                                  ZHooksD.blk_lookup x (d_blocks d') = Some e \/ In x own)
      (ZH.zliftS dmalloc dfree garb m) d.
  Proof using Type.
    intros A garb m d a g own E EV T0 TB ND IDS. unfold ZH.zliftS.
    eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
    intros d1 d2 [-> ->]. rewrite E.
    eapply ZcLift.mleaves_bindD; [apply (gzl_replay_keep _ (d_alloc_n d) own [] d EV T0 TB)|]. intros u3 d3 H3.
    eapply ZcLift.mleaves_bindD;
      [apply ZcLift.mleaves_modifyD with
         (P := fun _ d4 => d4 = sd_alloc_n (sd_t d3 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d3) (ZH.gs_sys g))
                                                       (ZH.gs_errno g))) (ZH.gs_tick g)); reflexivity|].
    intros _ d4 ->. apply ZcLift.mleaves_retD. intros x e Hd.
    pose proof (IDS _ (GLS.gzl_lookup_in x _ e Hd)) as Hlt. cbn [fst] in Hlt.
    specialize (H3 x e Hd Hlt (fun H => H)). destruct d3. exact H3.
  Qed.
End GzLiftDrop.
