(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState GzRunFacts GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
Import ListNotations.
Open Scope Z_scope.

Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module RN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.

Section GzLiftSeqF.
  Context {St ptr : Type}.
  Variable segs : list Segment.
  Variable at_node : node -> footprint -> machine_state -> Prop.
  Variable fstep : node -> resp -> footprint -> footprint -> Prop.
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).
  #[local] Abbreviation iMF := (ZliftSKitF.implMF segs at_node fstep).

   
  Definition gzl_seqF_stmt : Prop :=
    forall (RNG : footprint) (A B : Type) (garb : Z -> Z -> Z) (m1 : GH -> ZIface.SM ZH.zgS A)
      (m2 : A -> GH -> ZIface.SM ZH.zgS B) (d : DS) (n1 j1 n2 j2 : Z) (own1 : list N) (R1 : A -> list N -> Prop)
      (own2 : A -> list N) (R2 : A -> B -> list N -> Prop) (s : St)
      (Q1 : A * DS -> St -> footprint -> machine_state -> Prop)
      (Q : B * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
    SysState.sys_wf (DslZlibS.zt_sys (d_t d)) ->
    RF.gz_runL n1 j1 garb m1 own1 R1 ->
    (forall a1 kept, R1 a1 kept -> RF.gz_runL n2 j2 garb (m2 a1) (own2 a1) (R2 a1)) ->
    (forall a1, RF.gz_lfr garb (m2 a1)) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall a1 d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 ->
       iMF RNG1 (ZH.zliftS dmalloc dfree garb (m2 a1) d1) s1 Q ms1) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.

   
  Definition gzl_seq_nowfF_stmt : Prop :=
    forall (RNG : footprint) (A B : Type) (garb : Z -> Z -> Z) (m1 : GH -> ZIface.SM ZH.zgS A)
      (m2 : A -> GH -> ZIface.SM ZH.zgS B) (d : DS) (n1 j1 n2 j2 : Z) (own1 : list N) (R1 : A -> list N -> Prop)
      (own2 : A -> list N) (R2 : A -> B -> list N -> Prop) (s : St)
      (Q1 : A * DS -> St -> footprint -> machine_state -> Prop)
      (Q : B * DS -> St -> footprint -> machine_state -> Prop) (ms : machine_state),
    RN.gz_runL_nowf n1 j1 garb m1 own1 R1 ->
    (forall a1 kept, R1 a1 kept -> RN.gz_runL_nowf n2 j2 garb (m2 a1) (own2 a1) (R2 a1)) ->
    (forall a1, RF.gz_lfr garb (m2 a1)) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall a1 d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 ->
       iMF RNG1 (ZH.zliftS dmalloc dfree garb (m2 a1) d1) s1 Q ms1) ->
    iMF RNG (ZH.zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.

  Lemma gzl_seqF : gzl_seqF_stmt.
  Proof using Type.
    intros RNG A B garb m1 m2 d n1 j1 n2 j2 own1 R1 own2 R2 s Q1 Q ms SW RL1 RL2 LF2 H1 H2.
    destruct (RL1 (ZH.gs0 d) SW) as (a1 & g1 & es1 & E1 & L1 & S1 & C1 & _ & _ & _ & _ & _ & SW1 & HR1).
    destruct g1 as [t1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs_log ZH.gs_sys ZH.gs0] in S1, C1, L1, SW1. subst sc1 cf1.
    destruct (RL2 a1 _ HR1 (ZH.mkGS t1 (d_sched32 d) (d_cfg d) sy1 er1 []) SW1)
      as (a2 & g2 & es2 & E2 & L2 & S2 & C2 & _).
    destruct g2 as [t2 sc2 cf2 sy2 er2 lg2].
    cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs_log] in S2, C2, L2. subst sc2 cf2.
    apply (@ZliftSKitF.zliftS_seqF St ptr segs at_node fstep dmalloc dfree RNG A B garb m1 m2 d
             a1 t1 sy1 er1 lg1 a2 t2 sy2 er2 lg2 s Q1 Q ms E1); [| exact H1 | exact (H2 a1)].
    intros l. pose proof (LF2 a1 _ _ _ E2 l) as E. unfold RF.gs_app, ZH.gs_with in E.
    cbn [ZH.gs_tick ZH.gs_sched32 ZH.gs_cfg ZH.gs_sys ZH.gs_errno ZH.gs_log app] in E. exact E.
  Qed.

  Lemma gzl_seq_nowfF : gzl_seq_nowfF_stmt.
  Proof using Type.
    intros RNG A B garb m1 m2 d n1 j1 n2 j2 own1 R1 own2 R2 s Q1 Q ms RL1 RL2 LF2 H1 H2.
    destruct (RL1 (ZH.gs0 d)) as (a1 & g1 & es1 & E1 & L1 & S1 & C1 & _ & _ & _ & _ & _ & HR1).
    destruct g1 as [t1 sc1 cf1 sy1 er1 lg1].
    cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs_log ZH.gs0] in S1, C1, L1. subst sc1 cf1.
    destruct (RL2 a1 _ HR1 (ZH.mkGS t1 (d_sched32 d) (d_cfg d) sy1 er1 [])) as (a2 & g2 & es2 & E2 & L2 & S2 & C2 & _).
    destruct g2 as [t2 sc2 cf2 sy2 er2 lg2].
    cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs_log] in S2, C2, L2. subst sc2 cf2.
    apply (@ZliftSKitF.zliftS_seqF St ptr segs at_node fstep dmalloc dfree RNG A B garb m1 m2 d
             a1 t1 sy1 er1 lg1 a2 t2 sy2 er2 lg2 s Q1 Q ms E1); [| exact H1 | exact (H2 a1)].
    intros l. pose proof (LF2 a1 _ _ _ E2 l) as E. unfold RF.gs_app, ZH.gs_with in E.
    cbn [ZH.gs_tick ZH.gs_sched32 ZH.gs_cfg ZH.gs_sys ZH.gs_errno ZH.gs_log app] in E. exact E.
  Qed.
End GzLiftSeqF.
