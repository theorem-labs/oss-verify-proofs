(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad ZHooksD.
Import ListNotations.
Local Open Scope Z_scope.
Module ZS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ZLiftSplitA.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Section Tick.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> Monad.M PStateA (option AsanCtrl.aptr).
  Variable dfree : AsanCtrl.aptr -> Monad.M PStateA unit.

  Theorem tick_post : forall {A} (req garb : Z -> Z -> Z) (m : ZIface.zhooks zghost -> ZIface.SM zghost A)
      (d : DS) a g RNG s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    implMDA RNG (zliftD dmalloc dfree req garb m d) s
      (fun r s' RNG' ms' => d_alloc_n (snd r) = zg_tick g -> Q r s' RNG' ms') ms ->
    implMDA RNG (zliftD dmalloc dfree req garb m d) s Q ms.
  Proof.
    intros A req garb m d a g RNG s Q ms run replay.
    apply (proj1 (ZS.zliftD_runA dmalloc dfree req garb m d a g RNG s _ ms run)) in replay.
    apply (proj2 (ZS.zliftD_runA dmalloc dfree req garb m d a g RNG s Q ms run)).
    apply ZS.implMDA_bindD_invA in replay. eapply ZS.implMDA_bindD_fwdA; [exact replay|].
    intros result d' s' RNG' ms' returned. cbn [fst snd] in returned.
    change (implMDA RNG' (retD a (sd_alloc_n d' (zg_tick g))) s' Q ms').
    apply IK.implMDA_ret. eapply evtF_mono; [exact returned|].
    intros ms0 post. apply post. destruct d'; reflexivity.
  Qed.
End Tick.
