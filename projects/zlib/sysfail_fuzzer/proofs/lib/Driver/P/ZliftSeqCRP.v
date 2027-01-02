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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section ZliftSeqCR.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

  Definition zliftS_seq_cR_stmt : Prop :=
    forall (segs : list Segment) A B garb (m1 : GH -> SM zgS A) (m2 : A -> GH -> SM zgS B) (d : DS) (s : St)
           (Q1 : A * DS -> St -> machine_state -> Prop) (Q : B * DS -> St -> machine_state -> Prop) (ms : machine_state),
      (forall gh a gh', m1 (hooksS garb) gh = Prog.MRet (a, gh') ->
         gs_sched32 gh' = gs_sched32 gh /\ gs_cfg gh' = gs_cfg gh) ->
      (forall a, GzRunFacts.gz_lfr garb (m2 a)) ->
      (forall a gh', m1 (hooksS garb) (gs0 d) = Prog.MRet (a, gh') -> GzRunS.gz_totalS garb (m2 a)) ->
      (forall a gh b gh', m2 a (hooksS garb) gh = Prog.MRet (b, gh') ->
         gs_sched32 gh' = gs_sched32 gh /\ gs_cfg gh' = gs_cfg gh) ->
      implM segs (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
      (forall a1 d1 s1 ms1, Q1 (a1, d1) s1 ms1 -> implM segs (zliftS dmalloc dfree garb (m2 a1) d1) s1 Q ms1) ->
      implM segs (zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
End ZliftSeqCR.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.

Section ZliftSeqCRProofs.
  Context {St ptr : Type}.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

  Lemma zliftS_seq_cR : @zliftS_seq_cR_stmt St ptr dmalloc dfree.
  Proof.
    intros segs A B garb m1 m2 d s Q1 Q ms K1 LFR TOT K2 H1 HC.
    destruct (m1 (hooksS garb) (gs0 d)) as [[a1 g1]|bs k'|c|k'] eqn:E1.
    - pose proof (TOT a1 g1 eq_refl) as TOT1.
      destruct g1 as [t1 sc1 cf1 s1 e1 l1].
      destruct (K1 _ _ _ E1) as [Hsc Hcf]. cbn [gs_sched32 gs_cfg gs0] in Hsc, Hcf. subst sc1 cf1.
      destruct (TOT1 (mkGS t1 (d_sched32 d) (d_cfg d) s1 e1 []) eq_refl) as (a2 & g2 & E2 & _).
      destruct g2 as [t2 sc2 cf2 s2 e2 l2].
      destruct (K2 _ _ _ _ E2) as [Hsc2 Hcf2]. cbn [gs_sched32 gs_cfg] in Hsc2, Hcf2. subst sc2 cf2.
      apply (ZliftSKitP.zliftS_seq dmalloc dfree segs A B garb m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 s Q1 Q ms E1);
        [| exact H1 | exact (HC a1)].
      intros l. exact (LFR a1 _ _ _ E2 l).
    - unfold zliftS. apply ZcLift.implMD_get_l. unfold ZIface.sbind. rewrite E1. apply implM_unr.
    - unfold zliftS. apply ZcLift.implMD_get_l. unfold ZIface.sbind. rewrite E1. apply implM_unr.
    - unfold zliftS. apply ZcLift.implMD_get_l. unfold ZIface.sbind. rewrite E1. apply implM_unr.
  Qed.
End ZliftSeqCRProofs.
