(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
Import ListNotations.
Open Scope Z_scope.

Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.

Section ZliftSExitF.
  Context {St ptr : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).
  #[local] Abbreviation iMF := (ZliftSKitF.implMF segs at_node fstep).

   
  Lemma replayD_blocks_only : forall l (d : DS),
    ZcLift.mleaves (fun _ d' => exists bl, d' = sd_blocks d bl) (replayD dmalloc dfree l) d.
  Proof using Type.
    induction l as [|e l IH]; intros d.
    - cbn [replayD]. first [unfold DslPrimD.ret | idtac]. apply ZcLift.mleaves_retD.
      exists (d_blocks d). destruct d; reflexivity.
    - destruct e as [b req|tk|b]; cbn [replayD].
      + eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros r d' ->.
        destruct r as [p|]; [| apply ZcLift.mleaves_unrD].
        first [unfold DslPrimD.modify | idtac].
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d ((b, (p, req)) :: d_blocks d)); reflexivity|].
        intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros _ d3 (bl & ->).
        exists bl. destruct d; reflexivity.
      + apply IH.
      + eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
        intros d1 d2 [-> ->]. destruct (blk_lookup b (d_blocks d)) as [[p n]|].
        * eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
          first [unfold DslPrimD.modify | idtac].
          eapply ZcLift.mleaves_bindD;
            [apply ZcLift.mleaves_modifyD with (P := fun _ d'' => d'' = sd_blocks d (blk_remove b (d_blocks d))); reflexivity|].
          intros _ d'' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros _ d3 (bl & ->).
          exists bl. destruct d; reflexivity.
        * apply IH.
  Qed.

   
  Lemma zliftS_exit_errnoF :
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS A) (d : DS) (a : A)
      (g : ZH.zgS) (s : St) (Q : A * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m d) s Q ms ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ fst r = a
         /\ snd r = sd_alloc_n (sd_t (sd_blocks d (d_blocks (snd r)))
                                  (DslZlibS.zt_set_errno
                                     (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t (snd r))))
                                     (DslZlibS.zt_errno (d_t (snd r)))))
                             (d_alloc_n (snd r))
         /\ d_alloc_n (snd r) = ZH.gs_tick g
         /\ DslZlibS.zt_errno (d_t (snd r)) = ZH.gs_errno g) ms.
  Proof using Type.
    intros RNG A garb m d a g s Q ms E H.
    apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a g s Q ms E)) in H.
    apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a g s _ ms E)).
    eapply ZliftSKitF.implMF_bind_contP; [apply replayD_blocks_only | exact H |].
    intros u D' s' RNG' ms' (bl & ->) H'.
    apply ZliftSKitF.implMF_modify_r in H'. apply ZliftSKitF.implMF_modify_l.
    apply (proj2 (ZliftSKitF.implMF_retD segs at_node fstep RNG' a (ZliftSKitP.zexit g (sd_blocks d bl)) s' Q ms')) in H'.
    apply (proj1 (ZliftSKitF.implMF_retD segs at_node fstep RNG' a (ZliftSKitP.zexit g (sd_blocks d bl)) s' _ ms')).
    eapply evtF_mono; [exact H' |]. intros ms1 HQ. cbn [fst snd].
    split; [exact HQ |]. split; [reflexivity |].
    destruct g as [gt gsc gcf gsy ger glg]. destruct d.
    split; [first [reflexivity
                  | (repeat match goal with x : DslZlibS.zt |- _ => destruct x end; reflexivity)] |].
    split; first [reflexivity
                 | (repeat match goal with x : DslZlibS.zt |- _ => destruct x end; reflexivity)].
  Qed.
End ZliftSExitF.

Section ZliftSExitA.
  Context {rc : runConstT}.
  Context {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).

   
  Lemma zliftS_exit_errnoA :
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS A) (d : DS) (a : A)
      (g : ZH.zgS) (s : PStateA) (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m d) s Q ms ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ fst r = a
         /\ snd r = sd_alloc_n (sd_t (sd_blocks d (d_blocks (snd r)))
                                  (DslZlibS.zt_set_errno
                                     (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t (snd r))))
                                     (DslZlibS.zt_errno (d_t (snd r)))))
                             (d_alloc_n (snd r))
         /\ d_alloc_n (snd r) = ZH.gs_tick g
         /\ DslZlibS.zt_errno (d_t (snd r)) = ZH.gs_errno g) ms.
  Proof. exact (zliftS_exit_errnoF psegsAS (at_nodeA psegsAS) fstepS dmalloc dfree). Qed.
End ZliftSExitA.
