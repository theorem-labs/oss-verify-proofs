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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
Import ListNotations.
Open Scope Z_scope.

Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.

Section ZliftTblA.
  Context {rc : runConstT}.
  Context {ptr : Type}.
  Variable dmalloc : Z -> Monad.M PStateA (option ptr).
  Variable dfree : ptr -> Monad.M PStateA unit.
  #[local] Abbreviation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation GH := (ZH.gzhooks ZH.zgS).

  

  Lemma zliftS_tblA :
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m : GH -> ZIface.SM ZH.zgS A) (d : DS) (a : A)
      (g : ZH.zgS) (s : PStateA) (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m (ZH.hooksS garb) (ZH.gs0 d) = Prog.MRet (a, g) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m d) s Q ms ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms'
         /\ (forall x e, In (x, e) (d_blocks (snd r)) ->
               In (x, e) (d_blocks d) \/ exists req, In (ZHooksD.ZA x req) (ZH.gs_log g))) ms.
  Proof. exact (ZliftTblF.zliftS_tblF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.

   
  Lemma zliftS_eqrunA :
    forall (RNG : footprint) (A : Type) (garb : Z -> Z -> Z) (m1 m2 : GH -> ZIface.SM ZH.zgS A) (d : DS)
      (s : PStateA) (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m1 (ZH.hooksS garb) (ZH.gs0 d) = m2 (ZH.hooksS garb) (ZH.gs0 d) ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m1 d) s Q ms ->
    implMDA RNG (ZH.zliftS dmalloc dfree garb m2 d) s Q ms.
  Proof. exact (ZliftTblF.zliftS_eqrunF psegsAUS (at_nodeA psegsAUS) fstepS dmalloc dfree). Qed.
End ZliftTblA.
