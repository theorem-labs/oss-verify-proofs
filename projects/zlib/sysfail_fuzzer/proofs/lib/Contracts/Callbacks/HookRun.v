(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree ITreeFO Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Trace.
Import -(notations) DslState DslZlibS ZHooksS ZHooksSFacts.
Import ListNotations.

Section Replay.
Context {St ptr : Type}.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Variable d : dstate ptr zt zobj.
Context {result A : Type}.
Variable output : result -> A.
Variable final : result -> zghost.
Variable body : ZIface.zhooks zghost -> ZIface.SM zghost A.

Definition callbacks (r : result) :=
  replayD alloc free (rev (zg_log (final r))) d.

Definition exit_state (r : result) (after : dstate ptr zt zobj) :=
  zc_errno_fix (zg_log (final r)) (sd_alloc_n after (zg_tick (final r))).

(* The environment supplies a safe returning path for the allocator log
   alone. The machine follows exactly its events through the whole call. *)
Theorem execution r segs st Q ms mo tr after st' last :
  body (hooksD req_zc G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) nil) =
    Prog.MRet (output r, final r) ->
  Monad.implM segs (zliftZC alloc free req_zc G0
    body d) st Q ms ->
  m_halted mo = None -> minv mo -> tsafe nstep nsafe (callbacks r st) mo ->
  tpath nstep (callbacks r st) mo tr (Exc.Ok ((tt, after), st')) last ->
  exists ret, star_cfg segs alloc_forced_cfg (mkCfg ms mo) tr (mkCfg ret last) /\
    Q (output r, exit_state r after) st' ret /\ m_halted last = None /\ minv last.
Proof.
  intros R H Live Inv Safe Path.
  apply (proj1 (zliftZC_unfold alloc free segs A req_zc G0 body d (output r) (final r) st Q ms R)) in H.
  unfold bindD at 1 in H.
  destruct (returning_bind _ _ _ _ _ _ _ _ _ _ _ H Live Inv Safe Path)
    as (mid & Steps & Rest & Running & I).
  assert (E : evt segs (Q (output r, exit_state r after) st') mid).
  { unfold exit_state, zc_errno_fix.
    destruct (has_deny (zg_log (final r))); exact Rest. }
  destruct E as (ret & Finish & Post).
  exists ret. split; [|exact (conj Post (conj Running I))].
  rewrite <- (app_nil_r tr). eapply star_cfg_trans; [exact Steps|].
  destruct (nodes_sound_fo segs) as [Lazy _ _ _ _ _].
  exact (msteps_star_cfg alloc_forced_cfg segs _ _ _ Running (Lazy last I) Finish).
Qed.
End Replay.
