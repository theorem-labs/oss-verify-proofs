(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState GzRunFacts GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzLiftSeqF.
Import ListNotations.
Open Scope Z_scope.

Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module RN := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunNoWf.

Section GzLiftSeqA.
  Context {rc : runConstT}.
  Context {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).

   
  Lemma gzl_seqA :
    forall (RNG : footprint) (A B : Type) (garb : Z -> Z -> Z) (m1 : GH -> ZIface.SM ZH.zgS A)
      (m2 : A -> GH -> ZIface.SM ZH.zgS B) (d : DS) (n1 j1 n2 j2 : Z) (own1 : list N) (R1 : A -> list N -> Prop)
      (own2 : A -> list N) (R2 : A -> B -> list N -> Prop) (s : PStateA)
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    SysState.sys_wf (DslZlibS.zt_sys (d_t d)) ->
    RF.gz_runL n1 j1 garb m1 own1 R1 ->
    (forall a1 kept, R1 a1 kept -> RF.gz_runL n2 j2 garb (m2 a1) (own2 a1) (R2 a1)) ->
    (forall a1, RF.gz_lfr garb (m2 a1)) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall a1 d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 ->
       implMDA RNG1 (ZH.zliftS dmalloc dfree garb (m2 a1) d1) s1 Q ms1) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
  Proof. exact (GzLiftSeqF.gzl_seqF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.

   
  Lemma gzl_seq_nowfA :
    forall (RNG : footprint) (A B : Type) (garb : Z -> Z -> Z) (m1 : GH -> ZIface.SM ZH.zgS A)
      (m2 : A -> GH -> ZIface.SM ZH.zgS B) (d : DS) (n1 j1 n2 j2 : Z) (own1 : list N) (R1 : A -> list N -> Prop)
      (own2 : A -> list N) (R2 : A -> B -> list N -> Prop) (s : PStateA)
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    RN.gz_runL_nowf n1 j1 garb m1 own1 R1 ->
    (forall a1 kept, R1 a1 kept -> RN.gz_runL_nowf n2 j2 garb (m2 a1) (own2 a1) (R2 a1)) ->
    (forall a1, RF.gz_lfr garb (m2 a1)) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall a1 d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 ->
       implMDA RNG1 (ZH.zliftS dmalloc dfree garb (m2 a1) d1) s1 Q ms1) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) s Q ms.
  Proof. exact (GzLiftSeqF.gzl_seq_nowfF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.
End GzLiftSeqA.
