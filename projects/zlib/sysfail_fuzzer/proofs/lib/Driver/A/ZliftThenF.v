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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Section ZliftThenF.
  Context {St ptr : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).
  #[local] Abbreviation iMF := (ZliftSKitF.implMF segs at_node fstep).
  #[local] Abbreviation zexit := ZliftSKitP.zexit.

   
  Definition zliftS_thenF_stmt : Prop :=
    forall RNG A B garb (m : GH -> SM zgS B) (m1 : GH -> SM zgS A) (k : A * zgS -> Prog.M (B * zgS))
           (f : A -> B) (d : DS) (s : St)
           (Q1 : A * DS -> St -> footprint -> machine_state -> Prop)
           (Q : B * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.mbind (m1 (hooksS garb) (gs0 d)) k ->
      (forall a g, k (a, g) = Prog.MRet (f a, g)) ->
      iMF RNG (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
      (forall a1 g1, m1 (hooksS garb) (gs0 d) = Prog.MRet (a1, g1) ->
         forall d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 -> evtF segs RNG1 (Q (f a1, d1) s1 RNG1) ms1) ->
      iMF RNG (zliftS dmalloc dfree garb m d) s Q ms.

   
  Lemma implMF_unrD : forall {A} RNG (d : DS) s (Q : A * DS -> St -> footprint -> machine_state -> Prop) ms,
    iMF RNG (unrD d) s Q ms.
  Proof. intros A RNG d s Q ms. unfold ZliftSKitF.implMF, unrD, munr. cbn. apply evtF_done. exact I. Qed.

  Lemma zliftS_thenF : zliftS_thenF_stmt.
  Proof.
    intros RNG A B garb m m1 k f d s Q1 Q ms E K H1 HC.
    destruct (m1 (hooksS garb) (gs0 d)) as [[a1 g1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind] in E.
    - rewrite K in E.
      apply (proj2 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG B garb m d (f a1) g1 s Q ms E)).
      apply (proj1 (ZliftSKitF.zliftS_unfoldF segs at_node fstep dmalloc dfree RNG A garb m1 d a1 g1 s Q1 ms E1)) in H1.
      eapply ZliftSKitF.implMF_bind_contP; [apply ZcLift.replayD_leaves| exact H1|].
      intros u D' s' RNG' ms' _ H'.
      apply ZliftSKitF.implMF_modify_r in H'. apply ZliftSKitF.implMF_modify_l.
      assert (HE : evtF segs RNG' (Q1 (a1, zexit g1 D') s' RNG') ms') by exact H'.
      eapply ZliftSKitF.implMF_evt; [exact HE|]. intros ms1 HQ.
      exact (HC a1 g1 eq_refl _ _ _ _ HQ).
    - unfold zliftS. apply ZliftSKitF.implMF_get_l. cbv beta. rewrite E. apply implMF_unrD.
    - unfold zliftS. apply ZliftSKitF.implMF_get_l. cbv beta. rewrite E. apply implMF_unrD.
    - unfold zliftS. apply ZliftSKitF.implMF_get_l. cbv beta. rewrite E. apply implMF_unrD.
  Qed.
End ZliftThenF.
