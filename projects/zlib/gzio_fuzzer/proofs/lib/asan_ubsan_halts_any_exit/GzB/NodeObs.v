(* SPDX-License-Identifier: MIT *)
(** * GzB.NodeObs — gzio's file nodes read and write only the fd table and the file system

    [GzA.ImplMA]'s instance law [nstep_obs] for [obs := obsF] (equal fd tables and file systems): two kernel
    models that agree there take the same step at every node gzio's model emits, to models that agree there
    again.  The runtime's own steps (maps, materialized shadow) change neither, by A/RT_iface's [fdfs_only]
    PMc premises.  The node step is root [Lib.Nodes.nstep], restricted to [fdfs_node]: every node but the ones
    that read or write other model fields (NSetTid, NExit, NBrk, NMmap, NMunmap, NMprotect). *)

From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ITree Nodes RelSpecF.
Import ListNotations.

Definition obsF (mo1 mo2 : Model) : Prop := m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.

Lemma obsF_sym : forall mo1 mo2, obsF mo1 mo2 -> obsF mo2 mo1.
Proof. intros mo1 mo2 [E1 E2]. split; symmetry; assumption. Qed.

Lemma obsF_fds : forall X mo1 mo2, obsF mo1 mo2 -> obsF (with_fds X mo1) (with_fds X mo2).
Proof. intros X mo1 mo2 [E1 E2]. split; [reflexivity| exact E2]. Qed.
Lemma obsF_fs : forall Y mo1 mo2, obsF mo1 mo2 -> obsF (with_fs Y mo1) (with_fs Y mo2).
Proof. intros Y mo1 mo2 [E1 E2]. split; [exact E1| reflexivity]. Qed.

(** The step at [mo1], split on the same tests as the goal's step at [mo2] (whose fd table and fs reads were
    rewritten to [mo1]'s), down to its result equations; then the same update of [mo2]. *)
Ltac obs_leaf Ho :=
  eexists; split;
  [ repeat split; first [reflexivity | assumption]
  | first [ exact Ho | apply obsF_fds; exact Ho | apply obsF_fds, obsF_fs; exact Ho | apply obsF_fs; exact Ho ] ].

Ltac obs_leaves H Ho :=
  repeat match type of H with
  | context [match ?x with _ => _ end] => destruct x
  end;
  repeat match goal with
  | H' : False |- _ => contradiction H'
  | H' : _ /\ _ |- _ => destruct H'
  end;
  subst;
  obs_leaf Ho.

Lemma open_result_obs : forall mo1 mo2 ent eff mo1', obsF mo1 mo2 -> open_result mo1 ent eff mo1' ->
  exists mo2', open_result mo2 ent eff mo2' /\ obsF mo1' mo2'.
Proof.
  intros mo1 mo2 ent eff mo1' Ho H. pose proof Ho as [Ef Es]. unfold open_result in *. cbv zeta in *. rewrite <- Ef.
  destruct H as [(e & Hin & -> & ->)|(Hl & -> & ->)].
  - exists mo2. split; [left; exists e; repeat split; [exact Hin| reflexivity..]| exact Ho].
  - eexists. split; [right; repeat split; [exact Hl| reflexivity..]|]. apply obsF_fds. exact Ho.
Qed.

Lemma create_res_obs : forall mo1 mo2 fs' ent eff mo1' evs, obsF mo1 mo2 -> create_res mo1 fs' ent (Ok eff mo1' evs) ->
  exists mo2', create_res mo2 fs' ent (Ok eff mo2' evs) /\ obsF mo1' mo2'.
Proof.
  intros mo1 mo2 fs' ent eff mo1' evs Ho H. pose proof Ho as [Ef Es]. unfold create_res in *. rewrite <- Ef.
  destruct H as [(e & Hin & E)|(Hl & E)]; injection E as -> -> ->.
  - exists mo2. split; [left; exists e; split; [exact Hin| reflexivity]| exact Ho].
  - eexists. split; [right; split; [exact Hl| reflexivity]|]. apply obsF_fds, obsF_fs. exact Ho.
Qed.

Lemma wcreate_res_obs : forall fl p mo1 mo2 eff mo1' evs, obsF mo1 mo2 -> wcreate_res fl p mo1 (Ok eff mo1' evs) ->
  exists mo2', wcreate_res fl p mo2 (Ok eff mo2' evs) /\ obsF mo1' mo2'.
Proof.
  intros fl p mo1 mo2 eff mo1' evs Ho H. pose proof Ho as [Ef Es]. unfold wcreate_res in *. cbv zeta in *.
  rewrite <- Es.
  repeat match type of H with
  | context [match ?x with _ => _ end] => destruct x
  end;
  first [ injection H as -> -> ->; exists mo2; split; [reflexivity| exact Ho]
        | exact (create_res_obs _ _ _ _ _ _ _ Ho H) ].
Qed.

Lemma unlink_res_obs : forall rm p mo1 mo2 eff mo1' evs, obsF mo1 mo2 -> unlink_res rm p mo1 (Ok eff mo1' evs) ->
  exists mo2', unlink_res rm p mo2 (Ok eff mo2' evs) /\ obsF mo1' mo2'.
Proof.
  intros rm p mo1 mo2 eff mo1' evs Ho H. pose proof Ho as [Ef Es]. unfold unlink_res in *. cbv zeta in *.
  rewrite <- Ef, <- Es.
  repeat match type of H with
  | context [match ?x with _ => _ end] => destruct x
  end;
  repeat match goal with
  | H' : Ok _ _ _ = Unmodeled |- _ => discriminate H'
  | H' : Ok _ _ _ = Ok _ _ _ |- _ => injection H' as -> -> ->
  | H' : _ \/ _ |- _ => destruct H'
  | H' : exists _, _ |- _ => destruct H'
  | H' : _ /\ _ |- _ => destruct H'
  end;
  first [ exists mo2; split; [first [reflexivity | left; reflexivity | left; eexists; split; [eassumption| reflexivity]]
                             | exact Ho]
        | eexists; split; [right; reflexivity| apply obsF_fs; exact Ho]
        (* the ported [unlink_res] answers AT_REMOVEDIR with the
           refusals before the type test OR -ENOTDIR, the second on the RIGHT of the disjunction, model unchanged *)
        | exists mo2; split; [right; reflexivity| exact Ho] ].
Qed.

Lemma write_res_obs : forall fd bs mo1 mo2 eff mo1', obsF mo1 mo2 -> write_res fd bs mo1 eff mo1' ->
  exists mo2', write_res fd bs mo2 eff mo2' /\ obsF mo1' mo2'.
Proof.
  intros fd bs mo1 mo2 eff mo1' Ho H. pose proof Ho as [Ef Es]. unfold write_res in *. cbv zeta in *.
  rewrite <- Ef, <- Es. obs_leaves H Ho.
Qed.

Lemma lseek_res_obs : forall fd off wh mo1 mo2 eff mo1', obsF mo1 mo2 -> lseek_res fd off wh mo1 eff mo1' ->
  exists mo2', lseek_res fd off wh mo2 eff mo2' /\ obsF mo1' mo2'.
Proof.
  intros fd off wh mo1 mo2 eff mo1' Ho H. pose proof Ho as [Ef Es]. unfold lseek_res in *. cbv zeta in *.
  rewrite <- Ef, <- Es. obs_leaves H Ho.
Qed.

Definition fdfs_node (n : node) : bool :=
  match n with
  | NSetTid | NExit _ | NBrk _ | NMmap _ _ _ _ | NMunmap _ _ | NMprotect _ _ _ => false
  | _ => true
  end.

Definition nstepF (n : node) (mo : Model) (eff : resp) (mo' : Model) (evs : list event) : Prop :=
  fdfs_node n = true /\ nstep n mo eff mo' evs.

Lemma nstepF_obs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstepF n mo1 rsp mo1' evs ->
  exists mo2', nstepF n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Proof.
  intros n mo1 mo2 rsp mo1' evs Ho [Hn Hst]. pose proof Ho as [Ef Es].
  cut (exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2').
  { intros (mo2' & H1 & H2). exists mo2'. split; [split; [exact Hn| exact H1]| exact H2]. }
  destruct n; try discriminate Hn; cbn [nstep] in Hst |- *.
  - (* NWritev *) destruct Hst as [-> H]. exists mo2. split; [split; [reflexivity| exact H]| exact Ho].
  - (* NOpen *)
    rewrite <- Es. destruct Hst as [-> Hst].
    repeat match type of Hst with
    | context [match ?x with _ => _ end] => destruct x
    end;
    first [ destruct Hst as [-> ->]; exists mo2; split; [split; [reflexivity| split; reflexivity]| exact Ho]
          | destruct (open_result_obs _ _ _ _ _ Ho Hst) as (mo2' & H1 & H2);
            exists mo2'; split; [split; [reflexivity| exact H1]| exact H2] ].
  - (* NRead *) rewrite <- Ef, <- Es. obs_leaves Hst Ho.
  - (* NClose *) rewrite <- Ef. obs_leaves Hst Ho.
  - (* NIoctl *) destruct Hst as (-> & -> & ->). exists mo2. split; [repeat split| exact Ho].
  - (* NOpenF *) destruct (wcreate_res_obs _ _ _ _ _ _ _ Ho Hst) as (mo2' & H1 & H2). exists mo2'. split; assumption.
  - (* NWriteF *) destruct Hst as [-> Hst]. destruct (write_res_obs _ _ _ _ _ _ Ho Hst) as (mo2' & H1 & H2).
    exists mo2'. split; [split; [reflexivity| exact H1]| exact H2].
  - (* NLseek *) destruct Hst as [-> Hst]. destruct (lseek_res_obs _ _ _ _ _ _ _ Ho Hst) as (mo2' & H1 & H2).
    exists mo2'. split; [split; [reflexivity| exact H1]| exact H2].
  - (* NFcntl *) rewrite <- Ef. destruct Hst as (-> & -> & ->). exists mo2. split; [repeat split| exact Ho].
  - (* NUnlinkat *) destruct (unlink_res_obs _ _ _ _ _ _ _ Ho Hst) as (mo2' & H1 & H2). exists mo2'. split; assumption.
  - (* NCloseNeg *) rewrite <- Ef. obs_leaves Hst Ho.
  - (* NWriteR: lps refuses the write from the fd
       entry and the count alone, so equal fd tables and file systems give the same errno and no model change *)
    destruct Hst as (-> & -> & e & He & ->). exists mo2. split; [|exact Ho].
    split; [reflexivity|]. split; [reflexivity|]. exists e. split; [|reflexivity].
    unfold wref_errno in *. rewrite <- Ef, <- Es. exact He.
Qed.
