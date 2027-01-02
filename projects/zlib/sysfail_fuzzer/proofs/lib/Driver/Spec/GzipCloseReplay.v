(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS ZliftBremsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts ZLiftFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
Import ListNotations.

Module Facts := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Section Replay.
  Context {St : Type}.
  Variable alloc : Z -> Monad.M St (option AsanCtrl.aptr).
  Variable free : AsanCtrl.aptr -> Monad.M St unit.
  Local Notation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

  Lemma blocks es (d : DS) :
    ZcLift.mleaves (fun _ d' => exists ps, length ps = Facts.nZA es /\
      d' = sd_blocks d (ZLiftFactsA.rapplyA es ps (d_blocks d))) (replayD alloc free es) d.
  Proof.
    revert d. induction es as [|[b req|tick|b] es IH]; intro d; cbn [replayD].
    - apply ZcLift.mleaves_retD. exists []. split; [reflexivity|destruct d; reflexivity].
    - eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros [p|] d' ->; [|apply ZcLift.mleaves_unrD].
      eapply ZcLift.mleaves_bindD;
        [apply ZcLift.mleaves_modifyD with (P := fun _ d' => d' = sd_blocks d ((b,(p,req)) :: d_blocks d)); reflexivity|].
      intros _ d' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros _ d'' (ps & count & ->).
      exists (p :: ps). split; [cbn; now rewrite count|destruct d; reflexivity].
    - apply IH.
    - eapply ZcLift.mleaves_bindD;
        [apply ZcLift.mleaves_getD with (P := fun d1 d2 => d1 = d /\ d2 = d); split; reflexivity|].
      intros d1 d2 [-> ->]. destruct (blk_lookup b (d_blocks d)) as [[p n]|] eqn:found.
      + eapply ZcLift.mleaves_bindD; [apply ZcLift.mleaves_liftP|]. intros _ d' ->.
        eapply ZcLift.mleaves_bindD;
          [apply ZcLift.mleaves_modifyD with (P := fun _ d' => d' = sd_blocks d (blk_remove b (d_blocks d))); reflexivity|].
        intros _ d' ->. eapply ZcLift.mleaves_mono; [apply IH|]. intros _ d'' (ps & count & ->).
        exists ps. split; [exact count|]. cbn [ZLiftFactsA.rapplyA]. rewrite found. destruct d; reflexivity.
      + eapply ZcLift.mleaves_mono; [apply IH|]. intros _ d' (ps & count & ->).
        exists ps. split; [exact count|]. cbn [ZLiftFactsA.rapplyA]. now rewrite found.
  Qed.

  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Local Notation impl := (ZliftSKitF.implMF segs at_node fstep).

  Theorem refine R RNG garb (model : ZH.gzhooks ZH.zgS -> ZIface.SM ZH.zgS R)
    (d : DS) a g s Q ms :
    model (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    impl RNG (ZH.zliftS alloc free garb model d) s Q ms ->
    impl RNG (ZH.zliftS alloc free garb model d) s (fun r s' fp ms' =>
      Q r s' fp ms' /\ fst r = a /\ exists ps, length ps = Facts.nZA (ZH.gs_log g) /\
      snd r = ZliftSKitP.zexit g (sd_blocks d (ZLiftFactsA.rapplyA (rev (ZH.gs_log g)) ps (d_blocks d)))) ms.
  Proof.
    intros run h.
    apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep alloc free RNG R garb model d a g s Q ms run)) in h.
    apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep alloc free RNG R garb model d a g s _ ms run)).
    eapply ZliftSKitF.implMF_bind_contP; [apply blocks|exact h|].
    intros u d' s' fp ms' (ps & count & ->) h'.
    apply ZliftSKitF.implMF_modify_r in h'. apply ZliftSKitF.implMF_modify_l.
    apply (proj2 (ZliftSKitF.implMF_retD segs at_node fstep fp a _ s' Q ms')) in h'.
    apply (proj1 (ZliftSKitF.implMF_retD segs at_node fstep fp a _ s' _ ms')).
    eapply evtF_mono; [exact h'|]. intros ms1 q. split; [exact q|]. split; [reflexivity|].
    exists ps. split; [now rewrite ZliftBremsS.nZA_rev in count|reflexivity].
  Qed.
End Replay.
