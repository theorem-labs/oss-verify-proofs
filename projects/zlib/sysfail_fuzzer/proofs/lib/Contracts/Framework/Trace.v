(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec ITree ITreeFO Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
Import ListNotations.

(* A returning function has reachable leaves. Keep the value and the exact
   external events on the way to its return, including allocator callbacks. *)
Theorem returning_path segs {R} (t : itree node R) Q ms mo events r last :
  impl segs (at_node segs) t Q ms ->
  m_halted mo = None -> minv mo -> tsafe nstep nsafe t mo ->
  tpath nstep t mo events r last ->
  exists ret, star_cfg segs alloc_forced_cfg (mkCfg ms mo) events (mkCfg ret last) /\
              Q r ret /\ m_halted last = None /\ minv last.
Proof.
  destruct (nodes_sound_fo segs) as [Lazy _ _ Sound _ _].
  revert ms mo events. induction t as [a|n k IH]; intros ms mo events Impl Live Inv Safe Path.
  - destruct Path as [-> [-> ->]]. destruct Impl as (ret & Steps & Post).
    exists ret. split; [exact (msteps_star_cfg alloc_forced_cfg segs _ _ _ Live (Lazy mo Inv) Steps)|auto].
  - destruct Path as (rsp & mid & evs & rest & Step & More & ->).
    destruct Impl as (atcall & Steps & At & K).
    destruct Safe as [Ready Continue].
    destruct (Sound _ _ _ _ _ _ At Live Inv Ready Step) as (Running & I & Next).
    destruct (IH rsp _ _ _ (K rsp) Running I (Continue _ _ _ Step) More)
      as (ret & Tail & Post).
    exists ret. split; [|exact Post].
    change (evs ++ rest) with ([] ++ (evs ++ rest)).
    eapply star_cfg_trans.
    + exact (msteps_star_cfg alloc_forced_cfg segs _ _ _ Live (Lazy mo Inv) Steps).
    + eapply star_cfg_step; eassumption.
Qed.

Lemma split_execution segs {A B} (t : itree node A) (k : A -> itree node B) Q ms :
  impl segs (at_node segs) (ITree.bind node t k) Q ms ->
  impl segs (at_node segs) t (fun a => impl segs (at_node segs) (k a) Q) ms.
Proof.
  revert ms. induction t as [a|n f IH]; intros ms H.
  - apply evt_done. exact H.
  - destruct H as (m & Steps & At & Cont).
    exists m. split; [exact Steps|]. split; [exact At|].
    intros rsp. exact (IH rsp _ (Cont rsp)).
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.

Lemma returning_bind segs {St A B} (m : Monad.M St A) (k : A -> Monad.M St B)
    st Q ms mo events a st' last :
  Monad.implM segs (Monad.mbind m k) st Q ms ->
  m_halted mo = None -> minv mo -> tsafe nstep nsafe (m st) mo ->
  tpath nstep (m st) mo events (Exc.Ok (a, st')) last ->
  exists mid, star_cfg segs alloc_forced_cfg (mkCfg ms mo) events (mkCfg mid last) /\
              Monad.implM segs (k a) st' Q mid /\ m_halted last = None /\ minv last.
Proof.
  intros H Live Inv Safe Path.
  unfold Monad.implM, Monad.mbind, ebind in H.
  apply split_execution in H.
  exact (returning_path _ _ _ _ _ _ _ _ H Live Inv Safe Path).
Qed.
