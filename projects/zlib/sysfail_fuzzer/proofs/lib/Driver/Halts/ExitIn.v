(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Exec ITree Nodes ITreeFO RegsEquivFO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import VmNoExit.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition exit_in (S : list word) (n : node) (mo : Model) : Prop :=
  match n with NExit c => In (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) S | _ => True end.

Definition nexitS (S : list word) (n : node) (mo : Model) (code : word) (mo' : Model) : Prop :=
  nexit n mo code mo' /\ In code S.

Definition nsafeS (S : list word) (n : node) (mo : Model) : Prop := nsafe n mo /\ exit_in S n mo.

Lemma nexit_in_of_exit_in : forall S n mo code mo', exit_in S n mo -> nexit n mo code mo' -> In code S.
Proof.
  intros S n mo code mo' HE HX. destruct n; cbn [nexit] in HX; try contradiction.
  destruct HX as [-> _]. exact HE.
Qed.

 
Lemma node_sound_cfg_exit_in : forall cfg segs S,
  node_sound_cfg cfg node segs (at_node segs) nstep nexit minv nsafe ->
  node_sound_cfg cfg node segs (at_node segs) nstep (nexitS S) minv (nsafeS S).
Proof.
  intros cfg segs S NS. constructor.
  - exact (nsc_nolazy _ _ _ _ _ _ _ _ NS).
  - exact (nsc_pending _ _ _ _ _ _ _ _ NS).
  - intros n ms mo evs X Hat Hh Hinv [Hs He] Hss.
    destruct (nsc_complete _ _ _ _ _ _ _ _ NS n ms mo evs X Hat Hh Hinv Hs Hss) as [L | (code & mo' & E & Hx & Ev)].
    + left. exact L.
    + right. exists code, mo'. split; [exact E|].
      split; [split; [exact Hx| exact (nexit_in_of_exit_in S n mo code mo' He Hx)]| exact Ev].
  - intros n ms mo rsp mo' evs Hat Hh Hinv [Hs _] Hst.
    exact (nsc_sound _ _ _ _ _ _ _ _ NS n ms mo rsp mo' evs Hat Hh Hinv Hs Hst).
  - intros n ms mo code mo' Hat Hh Hinv [Hs _] [Hx _].
    exact (nsc_exit _ _ _ _ _ _ _ _ NS n ms mo code mo' Hat Hh Hinv Hs Hx).
  - intros n ms mo Hat Hh Hinv [Hs He].
    destruct (nsc_progress _ _ _ _ _ _ _ _ NS n ms mo Hat Hh Hinv Hs) as [L | (code & mo' & Hx)].
    + left. exact L.
    + right. exists code, mo'. split; [exact Hx| exact (nexit_in_of_exit_in S n mo code mo' He Hx)].
Qed.

 
Lemma tsafe_conj : forall {R} (P Q : node -> Model -> Prop) (t : itree node R) mo,
  tsafe nstep P t mo -> tsafe nstep Q t mo -> tsafe nstep (fun n mo1 => P n mo1 /\ Q n mo1) t mo.
Proof.
  intros R P Q t. induction t as [r|n k IH]; intros mo HP HQ; cbn in *; [exact I|].
  destruct HP as [P0 Pk]. destruct HQ as [Q0 Qk]. split; [split; assumption|].
  intros rsp mo' evs Hst. apply IH; [exact (Pk rsp mo' evs Hst)| exact (Qk rsp mo' evs Hst)].
Qed.

 
Lemma must_exit_of_tree_in : forall {R : Type} (S : list word) segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) en inp,
  valid_entry (mkImage segs pc ph) en inp ->
  in_va_size inp = Sv48 -> in_channel_reader inp = true -> valid_image inp ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep nsafe t (mo0 segs lim en inp) ->
  tsafe nstep (exit_in S) t (mo0 segs lim en inp) ->
  must_exit_in_scfg forced_only_cfg S (mkImage segs pc ph) lim en inp.
Proof.
  intros R S segs pc ph lim t Q en inp Hve Hsv48 Hrdr Hvim Himpl Hleaves Hsafe Hex.
  pose proof (mo0_minv segs pc ph lim en inp Hve Hsv48 Hrdr Hvim) as Hminv.
  apply (must_exit_in_scfg_mono forced_only_cfg alloc_forced_cfg _ _ _ _ _
           (forced_only_cfg_least _) (run_decided_classic _ _ _ _ _)).
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)) t Q
                (ms0 segs pc ph en inp) (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'.
  pose proof (tsafe_conj nsafe (exit_in S) t _ Hsafe Hex) as HsafeS.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_mmap_base en_draw en_brk] in *.
  set (V := vdso_segments (in_kernel inp) sp mb) in *.
  cbn [must_exit_in_scfg].
  assert (Hc : init_config (run_segments segs inp sp mb) pc ph sp brk mb rnd lim inp
               = mkCfg (init_machine_state (segs ++ V) pc ph sp mb rnd inp) (mo0 segs lim (mkEntry sp brk mb rnd) inp)).
  { unfold mo0. cbn [en_sp en_mmap_base en_draw en_brk].
    rewrite <- (run_segments_reserved segs inp sp mb). reflexivity. }
  assert (Hv : run_segments segs inp sp mb = segs ++ V) by reflexivity.
  rewrite Hc, Hv.
  apply must_exit_in_at_cfg_init_ms.
  exact (impl_run_must_exit2_cfg alloc_forced_cfg node (segs ++ V) (at_node (segs ++ V)) nstep (nexitS S) minv (nsafeS S)
           (node_sound_cfg_exit_in alloc_forced_cfg (segs ++ V) S (nodes_sound_fo (segs ++ V))) S t _ _ _
           Himpl' Hleaves (mo0_not_halted _ _ _ _) Hminv HsafeS (fun n mo1 code mo2 H => proj2 H)).
Qed.

 
Lemma noexit_exit_in : forall {R} S (t : itree node R) mo, noexit t -> tsafe nstep (exit_in S) t mo.
Proof.
  intros R S t. induction t as [r|n k IH]; intros mo H; cbn in *; [exact I|]. destruct H as [Hn Hk]. split.
  - destruct n; try exact I. destruct Hn.
  - intros rsp mo' evs _. apply IH. exact (Hk rsp).
Qed.
