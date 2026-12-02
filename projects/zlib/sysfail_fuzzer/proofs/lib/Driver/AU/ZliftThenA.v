(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftThenF.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

Section ZliftThenA.
  Context {rc : runConstT}.
  Context {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation GH := (gzhooks zgS).

   
  Lemma zliftS_thenA :
    forall RNG A B garb (m : GH -> SM zgS B) (m1 : GH -> SM zgS A) (k : A * zgS -> Prog.M (B * zgS))
           (f : A -> B) (d : DS) (s : PStateA)
           (Q1 : A * DS -> PStateA -> footprint -> machine_state -> Prop)
           (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
      m (hooksS garb) (gs0 d) = Prog.mbind (m1 (hooksS garb) (gs0 d)) k ->
      (forall a g, k (a, g) = Prog.MRet (f a, g)) ->
      implMDA RNG (zliftS dmalloc dfree garb m1 d) s Q1 ms ->
      (forall a1 g1, m1 (hooksS garb) (gs0 d) = Prog.MRet (a1, g1) ->
         forall d1 s1 RNG1 ms1, Q1 (a1, d1) s1 RNG1 ms1 -> evtF psegsAUS RNG1 (Q (f a1, d1) s1 RNG1) ms1) ->
      implMDA RNG (zliftS dmalloc dfree garb m d) s Q ms.
  Proof. exact (ZliftThenF.zliftS_thenF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.
End ZliftThenA.
