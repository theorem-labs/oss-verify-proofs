(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzZeroLiftF.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section GzOwnKeepF.
  Context {St ptr : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).
  #[local] Abbreviation iMF := (ZliftSKitF.implMF segs at_node fstep).

   
  Definition gz_ownkeepF (own : list N) (d d' : DS) : Prop :=
    forall (x : N) (e : ptr * Z), ~ In x own ->
      blk_lookup x (d_blocks d) = Some e -> blk_lookup x (d_blocks d') = Some e.

   
  Lemma okF_lookup_some_in : forall x e (l : list (N * (ptr * Z))), blk_lookup x l = Some e -> In x (map fst l).
  Proof.
    intros x e l. induction l as [|[b' pq] l IH]; cbn; [discriminate|].
    destruct (N.eqb_spec b' x) as [->|NE]; intros H; [left; reflexivity| right; exact (IH H)].
  Qed.

  

  Lemma replay_ownkeepF : forall (d0 : DS) (own : list N) es (D : DS) (t : Z) (gr : list N),
    (forall x e, blk_lookup x (d_blocks d0) = Some e -> Z.of_N x < d_alloc_n d0) ->
    ((0 < GzRunS.gz_ntick es)%nat ->
       0 <= t /\ d_alloc_n d0 <= t /\ t + Z.of_nat (GzRunS.gz_ntick es) <= 2^32) ->
    (forall y, In y gr -> d_alloc_n d0 <= Z.of_N y) ->
    gz_ownkeepF own d0 D ->
    GzRunS.gz_events_ok t own gr es ->
    ZcLift.mleaves (fun _ D' => gz_ownkeepF own d0 D') (replayD dmalloc dfree es) D.
  Proof.
    intros d0 own es. induction es as [|e es IH]; intros D t gr OLD HT GR OK EV.
    - cbn [replayD]. unfold ret. apply ZcLift.mleaves_retD. exact OK.
    - destruct e as [b req|tk|b]; cbn [replayD]; cbn [GzRunS.gz_events_ok] in EV.
      + destruct EV as [Eb EV].
        destruct (HT ltac:(cbn [GzRunS.gz_ntick]; lia)) as (T0 & TL & TB). cbn [GzRunS.gz_ntick] in TB.
        assert (Ebz : Z.of_N b = t) by (rewrite Eb; apply Z2N.id; lia).
        eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros r d' ->.
        destruct r as [p|]; [| apply ZcLift.mleaves_unrD].
        unfold modify.
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks D ((b, (p, req)) :: d_blocks D));
           reflexivity|].
        intros _ d'' ->.
        apply (IH _ (DslBytes.m32 (t + 1)) (b :: gr)); [exact OLD | | | | exact EV].
        * intros Hpos.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t T0 ltac:(lia)) as E1.
          cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
          rewrite E1. split; [lia|]. split; lia.
        * intros y [<- | Hy]; [lia | exact (GR y Hy)].
        * intros x e Hx Hl. cbn [d_blocks sd_blocks]. pose proof (OLD x e Hl) as Hlt.
          rewrite (GzZeroLiftF.okF_lookup_cons_ne x b (p, req) (d_blocks D) ltac:(intros ->; lia)).
          exact (OK x e Hx Hl).
      + destruct EV as [Ei EV].
        destruct (HT ltac:(cbn [GzRunS.gz_ntick]; lia)) as (T0 & TL & TB). cbn [GzRunS.gz_ntick] in TB.
        apply (IH D (DslBytes.m32 (t + 1)) gr); [exact OLD | | exact GR | exact OK | exact EV].
        intros Hpos.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t T0 ltac:(lia)) as E1.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
        rewrite E1. split; [lia|]. split; lia.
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
          apply (IH _ t gr); [exact OLD | | exact GR | | exact EV].
          -- intros Hpos. exact (HT ltac:(cbn [GzRunS.gz_ntick]; lia)).
          -- intros x e Hx Hl. cbn [d_blocks sd_blocks].
             assert (NE : x <> b).
             { intros ->. destruct Hb as [Ho | Hg]; [exact (Hx Ho) |].
               pose proof (OLD b e Hl). pose proof (GR b Hg). lia. }
             rewrite (GzZeroLiftF.okF_lookup_remove_ne b x _ NE). exact (OK x e Hx Hl).
        * apply (IH D t gr); [exact OLD | | exact GR | exact OK | exact EV].
          intros Hpos. exact (HT ltac:(cbn [GzRunS.gz_ntick]; lia)).
  Qed.

   
  Lemma zliftS_ownkeep_coreF : forall RNG A garb (m : GH -> SM zgS A) (n : Z) (d : DS) (own : list N)
      (s : St) (Q : A * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state) (a : A) (gh' : zgS)
      (es : list ZHooksD.zev),
    m (hooksS garb) (gs0 d) = Prog.MRet (a, gh') -> gs_log gh' = rev es ->
    GzRunS.gz_events_ok (d_alloc_n d) own [] es -> Z.of_nat (GzRunS.gz_ntick es) <= n ->
    Forall (fun x => Z.of_N (fst x) < d_alloc_n d) (d_blocks d) ->
    0 <= d_alloc_n d -> d_alloc_n d + n <= 2^32 ->
    iMF RNG (zliftS dmalloc dfree garb m d) s Q ms ->
    iMF RNG (zliftS dmalloc dfree garb m d) s (fun r s' RNG' ms' => Q r s' RNG' ms' /\ gz_ownkeepF own d (snd r)) ms.
  Proof.
    intros RNG A garb m n d own s Q ms a gh' es E EL EV EN LT T0 TR H.
    apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a gh' s _ ms E)).
    apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a gh' s Q ms E)) in H.
    rewrite EL, rev_involutive in H |- *.
    eapply ZliftSKitF.implMF_bind_contP;
      [apply (replay_ownkeepF d own es d (d_alloc_n d) [])| exact H|].
    - intros x e Hl. pose proof (okF_lookup_some_in x e _ Hl) as Hin. apply in_map_iff in Hin.
      destruct Hin as ([y q] & Ey & Hy). cbn [fst] in Ey. subst y.
      rewrite Forall_forall in LT. exact (LT _ Hy).
    - intros _. split; [exact T0|]. split; lia.
    - intros y [].
    - intros x e _ Hl. exact Hl.
    - exact EV.
    - intros u D' s' RNG' ms' OKD H'.
      apply ZliftSKitF.implMF_modify_l. apply ZliftSKitF.implMF_modify_r in H'.
      apply ZliftSKitF.implMF_retD. apply ZliftSKitF.implMF_retD in H'.
      eapply evtF_mono; [exact H'|]. cbv beta. intros ms0 HQ. split; [exact HQ|].
      cbn [snd]. intros x e Hx Hl. exact (OKD x e Hx Hl).
  Qed.
End GzOwnKeepF.
