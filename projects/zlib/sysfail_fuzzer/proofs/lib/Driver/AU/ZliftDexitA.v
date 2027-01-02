(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftDexitF.
Import ListNotations.
Open Scope Z_scope.

Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.

Section ZliftDexitA.
  Context {rc : runConstT}.
  Context {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).

   
  Lemma zliftS_dexitA :
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS A) (d : DS) (a : A)
      (g : ZH.zgS) (s : PStateA) (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m d) s Q ms ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ fst r = a /\ d_sched32 (snd r) = d_sched32 d
                            /\ d_cfg (snd r) = d_cfg d /\ d_alloc_n (snd r) = ZH.gs_tick g) ms.
  Proof. exact (ZliftDexitF.zliftS_dexitF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.

  Lemma zliftS_then_dA :
    forall (RNG : footprint) (A B : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS B)
      (m1 : GH -> ZIface.SM ZH.zgS A) (k : A * ZH.zgS -> Prog.M (B * ZH.zgS)) (f : A -> B) (d : DS) (s : PStateA)
      (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.mbind (m1 (ZH.hooksS garb) (ZH.gs0 d)) k ->
    (forall a g, k (a, g) = Prog.MRet (f a, g)) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m1 d) s Q1 ms ->
    (forall a1 g1, m1 (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a1, g1) ->
       forall d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 ->
         d_sched32 d1 = d_sched32 d -> d_cfg d1 = d_cfg d -> d_alloc_n d1 = ZH.gs_tick g1 ->
         evtF psegsAUS RNG1 (Q (f a1, d1) s1 RNG1) ms1) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m d) s Q ms.
  Proof. exact (ZliftDexitF.zliftS_then_dF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.
End ZliftDexitA.
