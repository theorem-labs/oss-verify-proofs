(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState InflateHead ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Service.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Import HookService.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require HookRun ShadowHooks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Uncompress Require Import Spec Model.
Import -(notations) DslState DslZlibS.

Section Replay.
Context {St ptr : Type}.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Variable d : dstate ptr zt zobj.

Definition request_at src cap :=
  Build_request src cap (d_alloc_n d) (d_sched32 d) (d_cfg d).
Definition body src cap (hk : ZIface.zhooks zghost) :=
  InflateHead.uncompress2_hm InflateState.ivar_16 hk cap src (ZIface.zlength src).
Definition callbacks := HookRun.callbacks alloc free d final.
Definition exit_state := @HookRun.exit_state ptr result final.
Definition direct src cap := HookRun.execution alloc free d output final (body src cap).
Definition shadow src cap := ShadowHooks.execution alloc free d output final (body src cap).

Theorem log_complete env st p mo inv q r :
  provider env alloc free inv -> inv 2%nat d st p mo ->
  valid q -> run q r -> completes env (callbacks r st) p mo.
Proof.
  intros Ops Credit _ Run.
  destruct (total q) as (r' & R & _ & _ & _ & es & _ & Bounds & Count & E).
  rewrite (deterministic _ _ _ Run R).
  exact (complete_log _ _ _ _ _ _ _ _ _ final r' es Ops Credit Bounds Count E).
Qed.
End Replay.
