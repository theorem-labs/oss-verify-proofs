(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree ITreeFO Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Trace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Compress Require Import Spec Hooks.
Import -(notations) DslState DslZlibS ZHooksS ZHooksSFacts.
Import ListNotations.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require HookRun.

Section Replay.
Context {St ptr : Type}.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Variable d : dstate ptr zt zobj.

Definition callbacks := HookRun.callbacks alloc free d final.
Definition exit_state := @HookRun.exit_state ptr result final.

Theorem execution src cap lvl r segs st Q ms mo tr after st' last :
  run (request_at d src cap lvl) r ->
  Monad.implM segs (zliftZC alloc free req_zc G0
    (fun hk => Deflate.compress2_m hk cap src lvl) d) st Q ms ->
  m_halted mo = None -> minv mo -> tsafe nstep nsafe (callbacks r st) mo ->
  tpath nstep (callbacks r st) mo tr (Exc.Ok ((tt, after), st')) last ->
  exists ret, star_cfg segs alloc_forced_cfg (mkCfg ms mo) tr (mkCfg ret last) /\
    Q (output r, exit_state r after) st' ret /\ m_halted last = None /\ minv last.
Proof.
  unfold run. rewrite ZLogCompress.compress2_14_G0.
  exact (HookRun.execution alloc free d output final
    (fun hk => Deflate.compress2_m hk cap src lvl) r segs st Q ms mo tr after st' last).
Qed.
End Replay.
