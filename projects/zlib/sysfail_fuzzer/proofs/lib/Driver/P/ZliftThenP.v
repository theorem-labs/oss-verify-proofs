(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section ZliftThen.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

  Definition zliftS_then_stmt : Prop :=
    forall (segs : list Segment) A B garb (m : GH -> SM zgS B) (m1 : GH -> SM zgS A) (k : A * zgS -> Prog.M (B * zgS))
           (f : A -> B) (d : DS) (s : St)
           (Q1 : A * DS -> St -> machine_state -> Prop) (Q : B * DS -> St -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.mbind (m1 (hooksS garb) (gs0 d)) k ->
      (forall a g, k (a, g) = Prog.MRet (f a, g)) ->
      implM segs (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
      (forall a1 g1, m1 (hooksS garb) (gs0 d) = Prog.MRet (a1, g1) ->
         forall d1 s1 ms1, Q1 (a1, d1) s1 ms1 -> evt segs (Q (f a1, d1) s1) ms1) ->
      implM segs (zliftS dmalloc dfree garb m d) s Q ms.

  Lemma zliftS_then : zliftS_then_stmt.
  Proof.
    intros segs A B garb m m1 k f d s Q1 Q ms E K H1 HC.
    destruct (m1 (hooksS garb) (gs0 d)) as [[a1 g1]|bs k'|c|k'] eqn:E1; cbn [Prog.mbind] in E.
    - rewrite K in E.
      apply (proj2 (ZliftSKitP.zliftS_unfold dmalloc dfree segs B garb m d (f a1) g1 s Q ms E)).
      apply (proj1 (ZliftSKitP.zliftS_unfold dmalloc dfree segs A garb m1 d a1 g1 s Q1 ms E1)) in H1.
      eapply ZcLift.implMD_bind_contP; [apply ZcLift.replayD_leaves| exact H1|].
      intros u D' s' ms' _ H'.
      apply ZcLift.implMD_modify_r in H'. apply ZcLift.implMD_modify_l.
      assert (HE : evt segs (Q1 (a1, ZliftSKitP.zexit g1 D') s') ms') by exact H'.
      change (evt segs (Q (f a1, ZliftSKitP.zexit g1 D') s') ms').
      eapply evt_cut; [exact HE|]. intros ms1 HQ. exact (HC a1 g1 eq_refl _ _ _ HQ).
    - unfold zliftS. apply ZcLift.implMD_get_l. rewrite E. apply implM_unr.
    - unfold zliftS. apply ZcLift.implMD_get_l. rewrite E. apply implM_unr.
    - unfold zliftS. apply ZcLift.implMD_get_l. rewrite E. apply implM_unr.
  Qed.
End ZliftThen.
