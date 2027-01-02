(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Lib.ITreeInv — the model-to-machine run lemma for trees whose Picks do not change the traces
      (g-residue, Part G K1 plain row,           )

    [Lib.ITreeFO]'s [impl_run_traces2_cfg] (the run's traces ARE the tree's) takes [no_pick]: [impl] resolves a
    Pick angelically, so a model trace of another choice need not be the machine's.  It is enough that no Pick's
    choice changes the full traces: [pick_inv t mo] says that at every Pick reachable from [t] at [mo], each choice
    has the full traces of every other.  Then the machine's own choice has every trace of the Pick, and
    [ttrace_star_inv_cfg] walks the machine along it.  [no_pick] trees are [pick_inv] ([pick_inv_of_no_pick]), so
    [impl_run_traces_inv_cfg] generalizes [impl_run_traces2_cfg].  No choice axiom: the machine's choice comes from
    [impl] one Pick at a time. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.ITreeFO.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section ITreeInv.

Variable cfg : SpuriousCfg.
Variable node : Type.
Variable segs : list Segment.
Variable at_node : node -> machine_state -> Prop.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable minv : Model -> Prop.
Variable nsafe : node -> Model -> Prop.

(** Every Pick reachable from the tree gives the same full traces whatever its choice. *)
Fixpoint pick_inv {R} (t : itree node R) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => forall rsp mo' evs, nstep n mo rsp mo' evs -> pick_inv (k rsp) mo'
  | Pick k => (forall bs bs' tr, ttrace nstep nexit (k bs) mo tr -> ttrace nstep nexit (k bs') mo tr)
              /\ forall bs, pick_inv (k bs) mo
  end.

Lemma pick_inv_of_no_pick : forall {R} (t : itree node R) mo, no_pick t -> pick_inv t mo.
Proof.
  intros R t. induction t as [r | n k IH | k IH]; intros mo Hnp; cbn in *.
  - exact I.
  - intros rsp mo' evs _. apply IH. exact (Hnp rsp).
  - destruct Hnp.
Qed.

Lemma ttrace_star_inv_cfg : node_sound_cfg cfg node segs at_node nstep nexit minv nsafe ->
  forall {R} (t : itree node R) Q ms mo full,
  pick_inv t mo -> ttrace nstep nexit t mo full -> tree_at segs at_node nstep minv nsafe t Q ms mo ->
  exists c', star_cfg segs cfg (mkCfg ms mo) full c'.
Proof.
  intros NS R t. induction t as [r | n k IH | k IH]; intros Q ms mo full Hpi Hf HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep r mo Hl).
  - pose proof HT as (Ht & Hl & Hh & Hinv & Hsf).
    cbn in Ht. destruct Ht as (ms1 & Hm & Hat & Hk).
    pose proof (msteps_star_cfg cfg segs ms ms1 mo Hh (nsc_lazy _ _ _ _ _ _ _ _ NS mo Hinv) Hm) as Hs0.
    cbn in Hf. destruct Hf as [(code & mo' & Hex & ->) | (rsp & mo' & evs & tr' & Hst & Hf' & ->)].
    + destruct (nsc_exit _ _ _ _ _ _ _ _ NS n ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as (_ & Hss).
      exists (mkCfg ms1 mo'). change [ExitEv code (Fs.fs_observe (m_fs mo'))] with ([] ++ [ExitEv code (Fs.fs_observe (m_fs mo'))]).
      eapply star_cfg_trans; [exact Hs0 |]. apply star_cfg_one. exact Hss.
    + destruct (tree_at_step_cfg cfg node segs at_node nstep nexit minv nsafe NS n k Q ms1 mo rsp mo' evs
                  Hat Hk Hl Hh Hinv Hsf Hst) as [HT' Hss].
      destruct (IH rsp Q (nret ms1 rsp) mo' tr' (Hpi rsp mo' evs Hst) Hf' HT') as (c' & Hs').
      exists c'. change (evs ++ tr') with ([] ++ (evs ++ tr')).
      eapply star_cfg_trans; [exact Hs0 |]. eapply star_cfg_step; [exact Hss | exact Hs'].
  - (* the machine's own choice [bs0] has the model trace's choice's every trace *)
    destruct Hpi as [Hsame Hrec]. destruct Hf as [bs Hf].
    destruct (tree_at_pick node segs at_node nstep minv nsafe k Q ms mo HT) as [bs0 HT0].
    exact (IH bs0 Q ms mo full (Hrec bs0) (Hsame bs bs0 full Hf) HT0).
Qed.

(** [ITreeFO.impl_run_traces2_cfg] with [pick_inv] for [no_pick]. *)
Theorem impl_run_traces_inv_cfg : node_sound_cfg cfg node segs at_node nstep nexit minv nsafe ->
  forall {R} (t : itree node R) Q ms mo,
  pick_inv t mo ->
  impl segs at_node t Q ms -> leaves_unreachable_m nstep t mo -> m_halted mo = None -> minv mo ->
  tsafe nstep nsafe t mo ->
  forall tr, obs_trace_cfg segs cfg (mkCfg ms mo) tr <->
             exists full, ttrace nstep nexit t mo full /\ is_prefix tr full.
Proof.
  intros NS R t Q ms mo Hpi Ht Hl Hh Hinv Hsf tr.
  assert (HT : tree_at segs at_node nstep minv nsafe t Q ms mo) by (repeat split; assumption). split.
  - exact (impl_run_traces_sub_cfg cfg node segs at_node nstep nexit minv nsafe NS t Q ms mo Ht Hl Hh Hinv Hsf tr).
  - intros (full & Hf & Hp).
    destruct (ttrace_star_inv_cfg NS t Q ms mo full Hpi Hf HT) as (c' & Hs).
    exists full, c'. split; assumption.
Qed.

End ITreeInv.
