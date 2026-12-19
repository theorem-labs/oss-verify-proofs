(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require ShadowTrace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Import HookRun.
Import -(notations) DslState DslZlibS ZHooksS.
Import ITree.Exc.

Section Replay.
Context {St ptr : Type}.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Variable d : dstate ptr zt zobj.
Context {result A : Type}.
Variable output : result -> A.
Variable final : result -> zghost.
Variable body : ZIface.zhooks zghost -> ZIface.SM zghost A.

Definition finish (r : result) (x : exc ((unit * dstate ptr zt zobj) * St)) :=
  match x with
  | Unr => Unr
  | Ok p => Ok ((output r, sd_alloc_n (snd (fst p)) (zg_tick (final r))), snd p)
  end.

Theorem execution r segs advance budget rng allowed st Q ms mo physical tr after st' last :
  body (hooksD req_zc G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) nil) =
    Prog.MRet (output r, final r) ->
  implF segs (at_nodeA segs) advance rng
    (zliftD alloc free req_zc G0 body d st)
    (epostF (fun p => Q (fst p) (snd p))) ms ->
  m_halted mo = None -> minvA mo ->
  tsafeA nstepA (nsafeA budget) advance budget rng allowed (callbacks alloc free d final r st) mo ->
  mrel allowed mo physical ->
  tpath nstepA (callbacks alloc free d final r st) mo tr (Ok ((tt, after), st')) last ->
  exists ret actual rng' allowed',
    star_cfg segs alloc_forced_cfg (mkCfg ms physical) tr (mkCfg ret actual) /\
    Q (output r, sd_alloc_n after (zg_tick (final r))) st' rng' ret /\
    mrel allowed' last actual /\ m_halted last = None /\ minvA last.
Proof.
  intros R H Live Inv Safe Rel Path.
  unfold zliftD in H. cbn [bindD getD Monad.mbind Monad.mret ebind ITree.bind fst snd] in H.
  rewrite R in H. unfold bindD, Monad.mbind, ebind in H.
  eapply ShadowTrace.project with (f := finish r) in H.
  2: { intros [|[[[] state] s]]. all: reflexivity. }
  exact (ShadowTrace.returning_path segs advance budget _ _ _ _ _ _ _ _ _ _ H Live Inv Safe Rel Path).
Qed.
End Replay.
