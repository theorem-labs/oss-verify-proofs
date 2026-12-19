(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree ITreeFO Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Trace ShadowTrace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Schedule.
Import ITree.Exc.

Section Execution.
Context {St ptr T Handle A : Type}.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Variable d : dstate ptr T Handle.
Variable body : program A.
Variable a : A.
Variable g : zghost.

Definition environment_of := schedule (d_alloc_n d) (d_sched32 d) (d_cfg d).
Definition callbacks := replayD alloc free (rev (zg_log g)) d.
Definition exit_state (after : dstate ptr T Handle) := sd_alloc_n after (zg_tick g).

Definition direct_path segs st (Q : (A * dstate ptr T Handle) -> St -> machine_state -> Prop) ms :=
  forall mo tr after st' last,
  m_halted mo = None -> minv mo -> tsafe nstep nsafe (callbacks st) mo ->
  tpath nstep (callbacks st) mo tr (Exc.Ok ((tt, after), st')) last ->
  exists ret, star_cfg segs alloc_forced_cfg (mkCfg ms mo) tr (mkCfg ret last) /\
    Q (a, exit_state after) st' ret /\ m_halted last = None /\ minv last.

Theorem direct segs st Q ms :
  evaluates body environment_of a g ->
  Monad.implM segs (zliftD alloc free req_fa G0
    body d) st Q ms ->
  direct_path segs st Q ms.
Proof.
  intros R H mo tr after st' last Live Inv Safe Path.
  unfold Monad.implM in H.
  unfold evaluates, initial, environment_of in R. cbn [tick mask config] in R.
  unfold zliftD in H. cbn [bindD getD Monad.mbind Monad.mret ebind ITree.bind fst snd] in H.
  rewrite R in H.
  unfold bindD at 1 in H.
  destruct (Trace.returning_bind _ _ _ _ _ _ _ _ _ _ _ H Live Inv Safe Path)
    as (mid & Steps & Rest & Running & I).
  assert (E : evt segs (Q (a, exit_state after) st') mid).
  { exact Rest. }
  destruct E as (ret & Finish & Post).
  exists ret. split; [|exact (conj Post (conj Running I))].
  rewrite <- (app_nil_r tr). eapply star_cfg_trans; [exact Steps|].
  destruct (nodes_sound_fo segs) as [Lazy _ _ _ _ _].
  exact (msteps_star_cfg alloc_forced_cfg segs _ _ _ Running (Lazy last I) Finish).
Qed.

Definition finish (x : exc ((unit * dstate ptr T Handle) * St)) :=
  match x with
  | Unr => Unr
  | Ok p => Ok ((a, sd_alloc_n (snd (fst p)) (zg_tick g)), snd p)
  end.

Definition shadow_path segs advance rng st (Q : (A * dstate ptr T Handle) -> St -> footprint -> machine_state -> Prop) ms :=
  forall budget allowed mo physical tr after st' last,
  m_halted mo = None -> minvA mo ->
  tsafeA nstepA (nsafeA budget) advance budget rng allowed (callbacks st) mo ->
  mrel allowed mo physical ->
  tpath nstepA (callbacks st) mo tr (Ok ((tt, after), st')) last ->
  exists ret actual rng' allowed',
    star_cfg segs alloc_forced_cfg (mkCfg ms physical) tr (mkCfg ret actual) /\
    Q (a, sd_alloc_n after (zg_tick g)) st' rng' ret /\
    mrel allowed' last actual /\ m_halted last = None /\ minvA last.

Theorem shadow segs advance rng st Q ms :
  evaluates body environment_of a g ->
  implF segs (at_nodeA segs) advance rng
    (zliftD alloc free req_fa G0 body d st)
    (epostF (fun p => Q (fst p) (snd p))) ms ->
  shadow_path segs advance rng st Q ms.
Proof.
  intros R H budget allowed mo physical tr after st' last Live Inv Safe Rel Path.
  unfold evaluates, initial, environment_of in R. cbn [tick mask config] in R.
  unfold zliftD in H. cbn [bindD getD Monad.mbind Monad.mret ebind ITree.bind fst snd] in H.
  rewrite R in H. unfold bindD, Monad.mbind, ebind in H.
  eapply ShadowTrace.project with (f := finish) in H.
  2: { intros [|[[[] state] s]]. all: reflexivity. }
  exact (ShadowTrace.returning_path segs advance budget _ _ _ _ _ _ _ _ _ _ H Live Inv Safe Rel Path).
Qed.
End Execution.
