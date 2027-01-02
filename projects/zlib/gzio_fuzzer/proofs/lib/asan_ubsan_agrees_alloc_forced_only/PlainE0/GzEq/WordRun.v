(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree ITreeFO Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import GzioNodesMF.
Import ListNotations.

(** A whole trace of [t] from [mo] that follows the word [w] (what is left of [w] is not recorded). *)
Fixpoint wtrace {R} (t : itree node R) (mo : Model) (w : list bool) (full : list event) : Prop :=
  match t with
  | Ret _ => full = []
  | Vis n k =>
      (exists code mo', nexit n mo code mo' /\ full = [ExitEv code (m_fs mo')])
      \/ (exists rsp mo' evs tr', nstep n mo rsp mo' evs /\ full = evs ++ tr' /\
            (if fs_refusable n mo then refused n mo rsp = hd false w /\ wtrace (k rsp) mo' (tl w) tr'
             else wtrace (k rsp) mo' w tr'))
  | Pick k => exists bs, wtrace (k bs) mo w full
  end.


(** Every whole trace follows the word of its own refusal bits. *)
Lemma ttrace_wtrace : forall {R} (t : itree node R) mo full, ttrace nstep nexit t mo full -> exists w, wtrace t mo w full.
Proof.
  intros R t. induction t as [r | n k IH | k IH]; intros mo full H; cbn in H.
  - exists []. exact H.
  - destruct H as [H | (rsp & mo' & evs & tr' & Hs & Hk & ->)]; [exists []; left; exact H|].
    destruct (IH rsp mo' tr' Hk) as [w Hw].
    exists (if fs_refusable n mo then refused n mo rsp :: w else w). right. exists rsp, mo', evs, tr'.
    split; [exact Hs|]. split; [reflexivity|]. destruct (fs_refusable n mo); [split; [reflexivity|exact Hw]|exact Hw].
  - destruct H as [bs H]. destruct (IH bs mo full H) as [w Hw]. exists w, bs. exact Hw.
Qed.

Lemma exit_or_not : forall n, (exists c, n = NExit c) \/ match n with NExit _ => False | _ => True end.
Proof. intros n. destruct n; first [left; eexists; reflexivity | right; exact I]. Qed.

Theorem word_run : forall segs {R} (t : itree node R) Q ms mo w,
  tree_at segs (at_node segs) nstep minv nsafe t Q ms mo ->
  exists full c', star_cfg segs alloc_forced_cfg (mkCfg ms mo) full c' /\ wtrace t mo w full.
Proof.
  intros segs R t. pose proof (nodes_sound_fo segs) as NS.
  induction t as [r | n k IH | k IH]; intros Q ms mo w HT.
  - destruct HT as (_ & Hl & _). destruct (leaves_unreachable_m_ret node nstep r mo Hl).
  - pose proof HT as (Ht & Hl & Hh & Hinv & Hsf). cbn in Ht. destruct Ht as (ms1 & Hm & Hat & Hk).
    pose proof (msteps_star_cfg alloc_forced_cfg segs ms ms1 mo Hh
                  (nsc_lazy _ _ _ _ _ _ _ _ NS mo Hinv) Hm) as Hs0.
    destruct (exit_or_not n) as [[c ->] | Hne].
    + destruct (nsc_progress _ _ _ _ _ _ _ _ NS (NExit c) ms1 mo Hat Hh Hinv (proj1 Hsf))
        as [(rsp & mo' & evs & Hst) | (code & mo' & Hex)].
      * destruct (tree_at_step_cfg alloc_forced_cfg node segs (at_node segs) nstep nexit minv nsafe NS (NExit c) k Q
                    ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst) as [HT' Hss].
        destruct (IH rsp Q (nret ms1 rsp) mo' w HT') as (full' & c' & Hs' & Hw').
        exists (evs ++ full'), c'. split.
        -- change (evs ++ full') with ([] ++ (evs ++ full')).
           eapply star_cfg_trans; [exact Hs0 |]. eapply star_cfg_step; [exact Hss | exact Hs'].
        -- cbn. right. exists rsp, mo', evs, full'. split; [exact Hst|]. split; [reflexivity|]. exact Hw'.
      * destruct (nsc_exit _ _ _ _ _ _ _ _ NS (NExit c) ms1 mo code mo' Hat Hh Hinv (proj1 Hsf) Hex) as (_ & Hss).
        exists [ExitEv code (m_fs mo')], (mkCfg ms1 mo'). split.
        -- change [ExitEv code (m_fs mo')] with ([] ++ [ExitEv code (m_fs mo')]).
           eapply star_cfg_trans; [exact Hs0 |]. apply star_cfg_one. exact Hss.
        -- cbn. left. exists code, mo'. split; [exact Hex | reflexivity].
    + set (b := fs_refusable n mo && hd false w).
      destruct (node_step_word segs n ms1 mo b Hne Hat Hinv Hh (proj1 Hsf)
                  ltac:(subst b; intros Hb; apply andb_prop in Hb; exact (proj1 Hb)))
        as (rsp & mo' & evs & Hst & Hr & _ & _ & Hss).
      destruct (tree_at_step_cfg alloc_forced_cfg node segs (at_node segs) nstep nexit minv nsafe NS n k Q
                  ms1 mo rsp mo' evs Hat Hk Hl Hh Hinv Hsf Hst) as [HT' _].
      destruct (IH rsp Q (nret ms1 rsp) mo' (if fs_refusable n mo then tl w else w) HT') as (full' & c' & Hs' & Hw').
      exists (evs ++ full'), c'. split.
      * change (evs ++ full') with ([] ++ (evs ++ full')).
        eapply star_cfg_trans; [exact Hs0 |]. eapply star_cfg_step; [exact Hss | exact Hs'].
      * cbn. right. exists rsp, mo', evs, full'. split; [exact Hst|]. split; [reflexivity|].
        subst b. destruct (fs_refusable n mo); cbn [andb] in Hr; [split; [exact Hr|exact Hw'] | exact Hw'].
  - destruct (tree_at_pick node segs (at_node segs) nstep minv nsafe k Q ms mo HT) as [bs HT'].
    destruct (IH bs Q ms mo w HT') as (full & c' & Hs & Hw). exists full, c'. split; [exact Hs|]. exists bs. exact Hw.
Qed.
