(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree ITreeFO Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
Import ListNotations.

Lemma silent segs c d : csteps segs c d ->
  star_cfg segs alloc_forced_cfg (mkCfg (fst c) (snd c)) [] (mkCfg (fst d) (snd d)).
Proof.
  intro H. induction H as [c|[m w] [n v] d [Live [Pending Step]] _ IH].
  - constructor.
  - change ([] : list event) with ([] ++ [] : list event).
    eapply star_cfg_step; [|exact IH]. apply sstep_cfg_instr; assumption.
Qed.

Section Returning.
Variable segs : list Segment.
Variable advance : node -> resp -> footprint -> footprint -> Prop.
Variable budget : nat.

Theorem returning_path {R} (t : itree node R) Q ms mo physical rng allowed events r last :
  implF segs (at_nodeA segs) advance rng t Q ms ->
  m_halted mo = None -> minvA mo ->
  tsafeA nstepA (nsafeA budget) advance budget rng allowed t mo ->
  mrel allowed mo physical ->
  tpath nstepA t mo events r last ->
  exists ret actual rng' allowed',
    star_cfg segs alloc_forced_cfg (mkCfg ms physical) events (mkCfg ret actual) /\
    Q r rng' ret /\ mrel allowed' last actual /\ m_halted last = None /\ minvA last.
Proof.
  destruct (nodesA_sound segs budget) as [_ _ Sound _ _].
  revert ms mo physical rng allowed events.
  induction t as [a|n k IH]; intros ms mo physical rng allowed events Impl Live Inv Safe Rel Path.
  - destruct Path as [-> [-> ->]].
    pose proof (mrel_ainv budget rng allowed mo physical (proj1 Safe) Rel) as Acc.
    destruct (evtF_lift segs _ _ _ rng _ ms physical (proj1 (proj1 Safe)) Acc
      ltac:(rewrite (mrel_halted _ _ _ Rel); exact Live) Impl)
      as (ret & actual & Steps & Post & New & Same).
    exists ret, actual, rng, allowed. split; [exact (silent _ _ _ Steps)|].
    exact (conj Post (conj (mrel_after budget _ _ _ _ Rel Same New) (conj Live Inv))).
  - destruct Path as (rsp & mid & evs & rest & Step & More & ->).
    destruct Safe as (Ok & Ready & Continue).
    destruct (Continue rsp mid evs Step) as (rng' & allowed' & Next & Le & Safe).
    pose proof (mrel_ainv budget rng allowed mo physical Ok Rel) as Acc.
    destruct (evtF_lift segs _ _ _ rng _ ms physical (proj1 Ok) Acc
      ltac:(rewrite (mrel_halted _ _ _ Rel); exact Live) Impl)
      as (atcall & before & Steps & (At & K) & New & Same).
    pose proof (mrel_after budget _ _ _ _ Rel Same New) as Rel'.
    destruct (Sound _ _ _ _ _ _ _ _ _ At Live Inv Ready (proj1 Ok) Rel' New Step)
      as (Run & I & after & Service & Related).
    destruct (IH rsp _ _ after rng' allowed' _ (K rsp rng' Next) Run I Safe
      (mrel_le _ _ _ _ Related Le) More) as (ret & actual & fp & al & Tail & Post).
    exists ret, actual, fp, al. split; [|exact Post].
    change (evs ++ rest) with ([] ++ (evs ++ rest)).
    eapply star_cfg_trans; [exact (silent _ _ _ Steps)|].
    eapply star_cfg_step; eassumption.
Qed.
End Returning.

Lemma project segs advance {X Y} (t : itree node X) (k : X -> itree node Y) (f : X -> Y) Q ms rng :
  (forall x, k x = Ret (f x)) ->
  implF segs (at_nodeA segs) advance rng
    (ITree.bind node t k) Q ms ->
  implF segs (at_nodeA segs) advance rng t (fun x => Q (f x)) ms.
Proof.
  intro E. revert ms rng. induction t as [x|n g IH]; intros ms rng H.
  - cbn [ITree.bind] in H. rewrite E in H. exact H.
  - destruct H as (atcall & Steps & At & K).
    exists atcall. split; [exact Steps|]. split; [exact At|].
    intros rsp fp Next. exact (IH rsp _ _ (K rsp fp Next)).
Qed.
