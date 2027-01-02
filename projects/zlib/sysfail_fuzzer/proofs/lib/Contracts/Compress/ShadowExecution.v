(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require ShadowTrace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Spec Hooks Execution.
Import -(notations) DslState DslZlibS ZHooksS.
Import ITree.Exc.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require ShadowHooks.

Section Replay.
Context {St ptr : Type}.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Variable d : dstate ptr zt zobj.

Theorem execution src cap lvl r segs advance budget rng allowed st Q ms mo physical tr after st' last :
  run (request_at d src cap lvl) r ->
  implF segs (at_nodeA segs) advance rng
    (zliftD alloc free req_zc G0 (fun hk => Deflate.compress2_m hk cap src lvl) d st)
    (epostF (fun p => Q (fst p) (snd p))) ms ->
  m_halted mo = None -> minvA mo ->
  tsafeA nstepA (nsafeA budget) advance budget rng allowed (callbacks alloc free d r st) mo ->
  mrel allowed mo physical ->
  tpath nstepA (callbacks alloc free d r st) mo tr (Ok ((tt, after), st')) last ->
  exists ret actual rng' allowed',
    star_cfg segs alloc_forced_cfg (mkCfg ms physical) tr (mkCfg ret actual) /\
    Q (output r, sd_alloc_n after (zg_tick (final r))) st' rng' ret /\
    mrel allowed' last actual /\ m_halted last = None /\ minvA last.
Proof.
  unfold run. rewrite ZLogCompress.compress2_14_G0.
  exact (ShadowHooks.execution alloc free d output final
    (fun hk => Deflate.compress2_m hk cap src lvl) r segs advance budget rng allowed st Q ms mo physical tr after st' last).
Qed.
End Replay.
