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

Section ZliftDexitF.
  Context {St ptr : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).
  #[local] Abbreviation iMF := (ZliftSKitF.implMF segs at_node fstep).

   
  Definition zliftS_dexitF_stmt : Prop :=
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS A) (d : DS) (a : A)
      (g : ZH.zgS) (s : St) (Q : A * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m d) s Q ms ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ fst r = a /\ d_sched32 (snd r) = d_sched32 d
                            /\ d_cfg (snd r) = d_cfg d /\ d_alloc_n (snd r) = ZH.gs_tick g) ms.

  Lemma zliftS_dexitF : zliftS_dexitF_stmt.
  Proof using Type.
    intros RNG A garb m d a g s Q ms E H.
    apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a g s Q ms E)) in H.
    apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m d a g s _ ms E)).
    eapply ZliftSKitF.implMF_bind_contP; [apply ZcLift.replayD_leaves | exact H |].
    intros u D' s' RNG' ms' (S1 & S2 & S3) H'.
    apply ZliftSKitF.implMF_modify_r in H'. apply ZliftSKitF.implMF_modify_l.
    apply (proj2 (ZliftSKitF.implMF_retD segs at_node fstep RNG' a (ZliftSKitP.zexit g D') s' Q ms')) in H'.
    apply (proj1 (ZliftSKitF.implMF_retD segs at_node fstep RNG' a (ZliftSKitP.zexit g D') s' _ ms')).
    eapply evtF_mono; [exact H' |]. intros ms1 HQ. cbn [fst snd].
    split; [exact HQ |]. split; [reflexivity |].
    destruct g as [gt gsc gcf gsy ger glg].
    split; [exact S1 |]. split; [exact S2 | reflexivity].
  Qed.

  

  Definition zliftS_then_dF_stmt : Prop :=
    forall (RNG : footprint) (A B : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS B)
      (m1 : GH -> ZIface.SM ZH.zgS A) (k : A * ZH.zgS -> Prog.M (B * ZH.zgS)) (f : A -> B) (d : DS) (s : St)
      (Q1 : A * DS -> St -> footprint -> machine_state -> Prop)
      (Q : B * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.mbind (m1 (ZH.hooksS garb) (ZH.gs0 d)) k ->
    (forall a g, k (a, g) = Prog.MRet (f a, g)) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall a1 g1, m1 (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a1, g1) ->
       forall d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 ->
         d_sched32 d1 = d_sched32 d -> d_cfg d1 = d_cfg d -> d_alloc_n d1 = ZH.gs_tick g1 ->
         evtF segs RNG1 (Q (f a1, d1) s1 RNG1) ms1) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m d) s Q ms.

  Lemma zliftS_then_dF : zliftS_then_dF_stmt.
  Proof using Type.
    intros RNG A B garb m m1 k f d s Q1 Q ms E K H1 HC.
    destruct (m1 (ZH.hooksS garb) (ZH.gs0 d)) as [[a1 g1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind] in E.
    - rewrite K in E.
      apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG B garb m d (f a1) g1 s Q ms E)).
      apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m1 d a1 g1 s Q1 ms E1)) in H1.
      eapply ZliftSKitF.implMF_bind_contP; [apply ZcLift.replayD_leaves | exact H1 |].
      intros u D' s' RNG' ms' (S1 & S2 & S3) H'.
      apply ZliftSKitF.implMF_modify_r in H'. apply ZliftSKitF.implMF_modify_l.
      assert (HE : evtF segs RNG' (Q1 (a1, ZliftSKitP.zexit g1 D') s' RNG') ms') by exact H'.
      eapply ZliftSKitF.implMF_evt; [exact HE |]. intros ms1 HQ.
      refine (HC a1 g1 eq_refl _ _ _ _ HQ _ _ _); destruct g1 as [gt gsc gcf gsy ger glg];
        [exact S1 | exact S2 | reflexivity].
    - unfold ZH.zliftS. apply ZliftSKitF.implMF_get_l. cbv beta. rewrite E.
      apply (ZliftThenF.implMF_unrD segs at_node fstep).
    - unfold ZH.zliftS. apply ZliftSKitF.implMF_get_l. cbv beta. rewrite E.
      apply (ZliftThenF.implMF_unrD segs at_node fstep).
    - unfold ZH.zliftS. apply ZliftSKitF.implMF_get_l. cbv beta. rewrite E.
      apply (ZliftThenF.implMF_unrD segs at_node fstep).
  Qed.
End ZliftDexitF.
