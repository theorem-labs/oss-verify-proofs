(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF ZliftThenF.
Import ListNotations.
Open Scope Z_scope.

Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.

 
Section TblPure.
  Context {ptr : Type}.

  Lemma blk_remove_In : forall (b : N) (T : list (N * (ptr * Z))) (y : N * (ptr * Z)),
    In y (ZHooksD.blk_remove b T) -> In y T.
  Proof.
    intros b T. induction T as [|[b' pq] T IH]; intros y H; [exact H|].
    cbn [ZHooksD.blk_remove] in H. destruct (b' =? b)%N.
    - right. exact H.
    - destruct H as [H | H]; [left; exact H | right; exact (IH y H)].
  Qed.

  Lemma blk_lookup_In : forall (x : N) (T : list (N * (ptr * Z))) (e : ptr * Z),
    ZHooksD.blk_lookup x T = Some e -> In (x, e) T.
  Proof.
    intros x T. induction T as [|[b' pq] T IH]; intros e H; [discriminate H|].
    cbn [ZHooksD.blk_lookup] in H. destruct (N.eqb_spec b' x) as [E | E].
    - injection H as <-. left. rewrite E. reflexivity.
    - right. exact (IH e H).
  Qed.

  Lemma blk_In_lookup : forall (x : N) (T : list (N * (ptr * Z))) (e : ptr * Z),
    List.NoDup (map fst T) -> In (x, e) T -> ZHooksD.blk_lookup x T = Some e.
  Proof.
    intros x T. induction T as [|[b' pq] T IH]; intros e ND H; [contradiction|].
    cbn [map fst] in ND. inversion ND as [|b0 l0 NI ND']. subst b0 l0.
    cbn [ZHooksD.blk_lookup]. destruct H as [H | H].
    - injection H as E1 E2. subst b' pq. rewrite N.eqb_refl. reflexivity.
    - destruct (N.eqb_spec b' x) as [E | E].
      + exfalso. apply NI. subst b'. change x with (fst (x, e)). apply in_map. exact H.
      + exact (IH e ND' H).
  Qed.

  

  Lemma zexit_tbl_lookupF : forall (T T' : list (N * (ptr * Z))) (log : list ZHooksD.zev) (t0 t1 : Z),
    List.NoDup (map fst T) ->
    (forall x e, In (x, e) T' -> In (x, e) T \/ exists req, In (ZHooksD.ZA x req) log) ->
    (forall x req, In (ZHooksD.ZA x req) log -> t0 <= Z.of_N x < t1) ->
    forall x e, ZHooksD.blk_lookup x T' = Some e -> ZHooksD.blk_lookup x T = Some e \/ t0 <= Z.of_N x < t1.
  Proof.
    intros T T' log t0 t1 ND H1 H2 x e HL.
    destruct (H1 x e (blk_lookup_In x T' e HL)) as [HI | (req & HR)].
    - left. exact (blk_In_lookup x T e ND HI).
    - right. exact (H2 x req HR).
  Qed.
End TblPure.

 
Section ReplayTbl.
  Context {St ptr TT HH : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DSX := (dstate ptr TT HH).

  Lemma replayD_tbl_leaves : forall (l : list ZHooksD.zev) (d : DSX),
    ZcLift.mleaves (fun _ d' => forall x e, In (x, e) (d_blocks d') ->
                                  In (x, e) (d_blocks d) \/ exists req, In (ZHooksD.ZA x req) l)
      (ZHooksD.replayD dmalloc dfree l) d.
  Proof using Type.
    induction l as [|ev l IH]; intros d.
    - cbn [ZHooksD.replayD]. apply ZcLift.mleaves_retD. intros x e H. left. exact H.
    - destruct ev as [b req|tk|b]; cbn [ZHooksD.replayD].
      + eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros r d' ->.
        destruct r as [p|]; [| apply ZcLift.mleaves_unrD].
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD
             with (P := fun _ d'' => d'' = sd_blocks d ((b, (p, req)) :: d_blocks d)); reflexivity|].
        intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros u3 d3 K x e H.
        destruct (K x e H) as [HI | (rq & HR)].
        * change (d_blocks (sd_blocks d ((b, (p, req)) :: d_blocks d))) with ((b, (p, req)) :: d_blocks d) in HI.
          destruct HI as [HI | HI].
          -- right. exists req. left. injection HI as E1 _. rewrite E1. reflexivity.
          -- left. exact HI.
        * right. exists rq. right. exact HR.
      + eapply ZcLift.mleaves_mono; [apply IH|]. intros u3 d3 K x e H.
        destruct (K x e H) as [HI | (rq & HR)]; [left; exact HI | right; exists rq; right; exact HR].
      + eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
        intros d1 d2 [-> ->]. destruct (ZHooksD.blk_lookup b (d_blocks d)) as [[p n]|].
        * eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
          eapply ZcLift.mleaves_bindD;
            [apply ZcLift.mleaves_modifyD
               with (P := fun _ d'' => d'' = sd_blocks d (ZHooksD.blk_remove b (d_blocks d))); reflexivity|].
          intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros u3 d3 K x e H.
          destruct (K x e H) as [HI | (rq & HR)].
          -- change (d_blocks (sd_blocks d (ZHooksD.blk_remove b (d_blocks d))))
               with (ZHooksD.blk_remove b (d_blocks d)) in HI.
             left. exact (blk_remove_In b (d_blocks d) (x, e) HI).
          -- right. exists rq. right. exact HR.
        * eapply ZcLift.mleaves_mono; [apply IH|]. intros u3 d3 K x e H.
          destruct (K x e H) as [HI | (rq & HR)]; [left; exact HI | right; exists rq; right; exact HR].
  Qed.
End ReplayTbl.

Section ZliftTblF.
  Context {St ptr : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).
  #[local] Abbreviation iMF := (ZliftSKitF.implMF segs at_node fstep).

   
  Definition zliftS_tblF_stmt : Prop :=
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS A) (d : DS) (a : A)
      (g : ZH.zgS) (s : St) (Q : A * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m d) s Q ms ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms'
         /\ (forall x e, In (x, e) (d_blocks (snd r)) ->
               In (x, e) (d_blocks d) \/ exists req, In (ZHooksD.ZA x req) (ZH.gs_log g))) ms.

  Lemma zliftS_tblF : zliftS_tblF_stmt.
  Proof using Type.
    intros RNG A garb m d a g s Q ms E H.
    apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a g s Q ms E)) in H.
    apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a g s _ ms E)).
    eapply ZliftSKitF.implMF_bind_contP; [apply (replayD_tbl_leaves dmalloc dfree) | exact H |].
    intros u D' s' RNG' ms' K H'.
    apply ZliftSKitF.implMF_modify_r in H'. apply ZliftSKitF.implMF_modify_l.
    apply (proj2 (ZliftSKitF.implMF_retD segs at_node fstep RNG' a (ZliftSKitP.zexit g D') s' Q ms')) in H'.
    apply (proj1 (ZliftSKitF.implMF_retD segs at_node fstep RNG' a (ZliftSKitP.zexit g D') s' _ ms')).
    eapply evtF_mono; [exact H' |]. intros ms1 HQ. cbn [fst snd].
    split; [exact HQ |].
    intros x e HI.
    change (d_blocks (ZliftSKitP.zexit g D')) with (d_blocks D') in HI.
    destruct (K x e HI) as [HS | (req & HR)]; [left; exact HS | right; exists req].
    exact (proj2 (in_rev (ZH.gs_log g) (ZHooksD.ZA x req)) HR).
  Qed.

   
  Definition zliftS_eqrunF_stmt : Prop :=
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m1 m2 : GH -> ZIface.SM ZH.zgS A) (d : DS)
      (s : St) (Q : A * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
    m1 (ZH.hooksS garb) (ZH.gs0 d) = m2 (ZH.hooksS garb) (ZH.gs0 d) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m1 d) s Q ms ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m2 d) s Q ms.

  Lemma zliftS_eqrunF : zliftS_eqrunF_stmt.
  Proof using Type.
    intros RNG A garb m1 m2 d s Q ms E H.
    destruct (m1 (ZH.hooksS garb) (ZH.gs0 d)) as [[a1 g1]|bs k'|c|k'] eqn:E1.
    - symmetry in E.
      apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m2 d a1 g1 s Q ms E)).
      exact (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m1 d a1 g1 s Q ms E1) H).
    - unfold ZH.zliftS. apply ZliftSKitF.implMF_get_l. cbv beta. rewrite <- E.
      apply (ZliftThenF.implMF_unrD segs at_node fstep).
    - unfold ZH.zliftS. apply ZliftSKitF.implMF_get_l. cbv beta. rewrite <- E.
      apply (ZliftThenF.implMF_unrD segs at_node fstep).
    - unfold ZH.zliftS. apply ZliftSKitF.implMF_get_l. cbv beta. rewrite <- E.
      apply (ZliftThenF.implMF_unrD segs at_node fstep).
  Qed.
End ZliftTblF.
