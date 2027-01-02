(* SPDX-License-Identifier: MIT *)
(* SymPlain.v: what a walk of a plain or UBSan function needs to step with the shared walks' stepper.
   The shared stepper (SymStep2.sstep8, the fast stepper of SharedWalkSteps.SymFast's module StepH and their hooks)
   proves goals [evtF segs RNG Q ms]: each step also lists the memory accesses it makes, and each must lie in the
   footprint [RNG].  A plain or UBSan contract states [evt segs Q ms], or [impl segs at_node t Q ms] where the function
   makes syscalls.  These builds have no footprint to keep, so their walks take [allF], which holds every access:
   - each access side goal holds by [I] (the hook [acc_allF], for a walk's Local [acc_hint]);
   - [evtF_evt] (ExecF.v) takes a finished walk back to [evt];
   - [evt_evtF_allF] takes a plain callee's [evt] contract into the walk's form ([pcall] calls one);
   - for syscall trees, [implF] with [atnP at_node] (the plain node condition) and [fstP] (the footprint stays
     [allF]); [implF_impl] and [implF_impl_e] take a walk back to [impl], and [impl_implF] and [impl_implF_e] a
     callee's [impl] contract into the walk's form; [impl_implF_eq_e] also states the footprint [allF] at the
     callee's leaves, so that the walk goes on over [allF] after the call ([picallk] calls one);
   - [implA_impl] and [implA_impl_e] take an ASan walk of the same code whose tree makes syscalls ([implF] over
     NodesA's [at_nodeA] and [fstepA]), at [allF], to the plain contract over [Nodes.at_node], when no node of the
     tree is an mmap ([nomap]; [nomap_enode] for one node).
   A walk file keeps its hooks Local, as the ASan walks do; the lines a plain walk with calls and stores uses:
     Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ apply rng_allF; lia | assumption ].
     Local Ltac StepF.solve_rng ::= first [ apply rng_allF; lia | solve_rng_sym ].
     Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
     Local Ltac acc_hint ::= acc_allF.
   with the section's [zstep], [StepF.step] and [StrwF.cur_mem_addr] lines over [ZCA] and [ZOK] as in the ASan
   walks.  An [evt] contract enters the walk by [apply (evtF_evt segs allF)] and leaves it by [evtF_done]. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require NodesA SysStepF.
Import ListNotations.
Import ITree.Exc.

(** The footprint of every access. *)
Definition allF : footprint := fun _ _ => True.

Lemma acc_in_allF : forall a, acc_in allF a.
Proof. intros a. exact I. Qed.

Lemma rng_allF : forall lo len, (0 <= lo)%Z -> (lo + len <= 2 ^ 64)%Z -> rng allF lo len.
Proof. intros lo len H1 H2. split; [exact H1|]. split; [exact H2|]. intros b j _ _. exact I. Qed.

(** A plain step is a step whose accesses lie in [allF]: the accesses come from [step_accesses], whose result
    without them is [step] ([RiscvSemantics.drop_step_accesses]). *)
Lemma mstep_mstepF_allF : forall segs ms ms', mstep segs ms ms' -> mstepF segs allF ms ms'.
Proof.
  intros segs ms ms' [Hs Hst]. split; [exact Hs|].
  rewrite <- RiscvSemantics.drop_step_accesses in Hst.
  destruct (RiscvSemantics.step_accesses segs ms) as [[v accs]| |]; cbn in Hst; try discriminate.
  injection Hst as <-. exists accs. split; [reflexivity|]. apply Forall_forall. intros a _. exact I.
Qed.

Lemma msteps_mstepsF_allF : forall segs ms ms', msteps segs ms ms' -> mstepsF segs allF ms ms'.
Proof.
  intros segs ms ms' H. induction H as [ms|ms ms1 ms2 H1 _ IH].
  - apply mstepsF_refl.
  - eapply mstepsF_cons; [apply mstep_mstepF_allF; exact H1|exact IH].
Qed.

Lemma evt_evtF_allF : forall segs (Q : machine_state -> Prop) ms, evt segs Q ms -> evtF segs allF Q ms.
Proof. intros segs Q ms (ms' & H & HQ). exists ms'. split; [apply msteps_mstepsF_allF; exact H|exact HQ]. Qed.

(** Syscall trees.  The plain node condition, with the footprint argument ignored, and a footprint that stays
    [allF] across each syscall. *)
Definition atnP {node : Type} (atn : node -> machine_state -> Prop) : node -> footprint -> machine_state -> Prop :=
  fun n _ ms => atn n ms.
Definition fstP {node : Type} : node -> resp -> footprint -> footprint -> Prop := fun _ _ _ R' => R' = allF.

Lemma implF_impl : forall {node : Type} segs (atn : node -> machine_state -> Prop) {R} (t : itree node R)
    (Q : R -> machine_state -> Prop) ms,
  implF segs (atnP atn) fstP allF t (fun r _ ms' => Q r ms') ms -> impl segs atn t Q ms.
Proof.
  intros node segs atn R t; induction t as [r|n k IH]; intros Q ms H; cbn [implF impl] in *.
  - eapply evtF_evt. exact H.
  - eapply evtF_evt. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp. apply IH. apply (Hk rsp allF). reflexivity.
Qed.

Lemma impl_implF : forall {node : Type} segs (atn : node -> machine_state -> Prop) {R} (t : itree node R)
    (Q : R -> machine_state -> Prop) ms,
  impl segs atn t Q ms -> implF segs (atnP atn) fstP allF t (fun r _ ms' => Q r ms') ms.
Proof.
  intros node segs atn R t; induction t as [r|n k IH]; intros Q ms H; cbn [implF impl] in *.
  - apply evt_evtF_allF. exact H.
  - apply evt_evtF_allF in H. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' E. unfold fstP in E. subst RNG'. apply IH. apply Hk.
Qed.

(** The same for the trees with an exception result ([epost] and [epostF]), as the start-up contracts state. *)
Lemma implF_impl_e : forall {node : Type} segs (atn : node -> machine_state -> Prop) {A} (t : itree node (exc A))
    (Q : A -> machine_state -> Prop) ms,
  implF segs (atnP atn) fstP allF t (epostF (fun a _ ms' => Q a ms')) ms -> impl segs atn t (epost Q) ms.
Proof.
  intros node segs atn A t Q ms H. apply implF_impl. eapply implF_mono; [exact H|].
  intros [|a] RNG' ms' HQ; exact HQ.
Qed.

Lemma impl_implF_e : forall {node : Type} segs (atn : node -> machine_state -> Prop) {A} (t : itree node (exc A))
    (Q : A -> machine_state -> Prop) ms,
  impl segs atn t (epost Q) ms -> implF segs (atnP atn) fstP allF t (epostF (fun a _ ms' => Q a ms')) ms.
Proof.
  intros node segs atn A t Q ms H. apply impl_implF in H. eapply implF_mono; [exact H|].
  intros [|a] RNG' ms' HQ; exact HQ.
Qed.

(** A callee's [impl] contract whose leaves also state the footprint ([RNG' = allF]), so that the walk goes on
    over [allF] after the call ([picallk]; SysStepF's [ipost] substitutes it). *)
Lemma impl_implF_eq : forall {node : Type} segs (atn : node -> machine_state -> Prop) {R} (t : itree node R)
    (Q : R -> machine_state -> Prop) ms,
  impl segs atn t Q ms -> implF segs (atnP atn) fstP allF t (fun r R' ms' => R' = allF /\ Q r ms') ms.
Proof.
  intros node segs atn R t; induction t as [r|n k IH]; intros Q ms H; cbn [implF impl] in *.
  - apply evt_evtF_allF. eapply evt_mono; [exact H|]. intros ms' HQ. split; [reflexivity|exact HQ].
  - apply evt_evtF_allF in H. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' E. unfold fstP in E. subst RNG'. apply IH. apply Hk.
Qed.

Lemma impl_implF_eq_e : forall {node : Type} segs (atn : node -> machine_state -> Prop) {A} (t : itree node (exc A))
    (Q : A -> machine_state -> Prop) ms,
  impl segs atn t (epost Q) ms -> implF segs (atnP atn) fstP allF t (epostF (fun a R' ms' => R' = allF /\ Q a ms')) ms.
Proof.
  intros node segs atn A t Q ms H. apply impl_implF_eq in H. eapply implF_mono; [exact H|].
  intros [|a] RNG' ms' [E HQ]; [exact I|]. split; [exact E|exact HQ].
Qed.

(** An ASan walk whose tree makes syscalls ([implF] over LibA's [at_nodeA] and [fstepA]) gives the plain
    contract over [at_node] when no node of its tree is an mmap: for every other node [at_nodeA] holds [at_node]
    ([NodesA.at_nodeA_at_node]) and [fstepA] keeps the footprint as it is. *)
Definition nomap_node (n : Nodes.node) : Prop := match n with Nodes.NMmap _ _ _ _ => False | _ => True end.

Fixpoint nomap {R} (t : itree Nodes.node R) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => nomap_node n /\ forall rsp, nomap (k rsp)
  end.

Lemma fstepA_keep : forall n rsp R, nomap_node n -> NodesA.fstepA n rsp R R.
Proof.
  intros n rsp R H. destruct n; cbn in H |- *; try destruct H;
    first [ reflexivity | intros b j Hb _; exact Hb | exact (fp_le_refl R) ].
Qed.

Lemma implA_impl : forall segs {R} (t : itree Nodes.node R) RNG (Q : R -> footprint -> machine_state -> Prop) ms,
  nomap t ->
  implF segs (NodesA.at_nodeA segs) NodesA.fstepA RNG t Q ms ->
  impl segs (Nodes.at_node segs) t (fun r ms' => exists R', Q r R' ms') ms.
Proof.
  intros segs R t; induction t as [r|n k IH]; intros RNG Q ms NM H; cbn [implF impl nomap] in *.
  - eapply evtF_evt. eapply evtF_mono; [exact H|]. intros ms' HQ. exists RNG. exact HQ.
  - destruct NM as [Nn NMk]. eapply evtF_evt. eapply evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split.
    + exact (NodesA.at_nodeA_at_node segs n RNG ms1 Nn Hat).
    + intros rsp. eapply IH; [exact (NMk rsp)|]. apply Hk. apply fstepA_keep. exact Nn.
Qed.

Lemma implA_impl_e : forall segs {A} (t : itree Nodes.node (exc A)) RNG
    (Q : A -> footprint -> machine_state -> Prop) ms,
  nomap t ->
  implF segs (NodesA.at_nodeA segs) NodesA.fstepA RNG t (epostF Q) ms ->
  impl segs (Nodes.at_node segs) t (epost (fun a ms' => exists R', Q a R' ms')) ms.
Proof.
  intros segs A t RNG Q ms NM H. eapply impl_mono; [exact (implA_impl segs t RNG (epostF Q) ms NM H)|].
  intros [|a] ms' [R' HQ]; [exact I|]. exists R'. exact HQ.
Qed.

Lemma nomap_enode : forall {A} n (pl : resp -> option A), nomap_node n -> nomap (enode n pl).
Proof. intros A n pl H. split; [exact H|]. intros rsp. cbn. destruct (pl rsp); exact I. Qed.

(** Hooks and calls for a walk over [allF].  [acc_allF] closes an access side goal (a walk's
    [Local Ltac acc_hint ::= acc_allF.]); [pcall SPEC] calls a callee whose contract states [evt], as StepF's
    [call] does for an [evtF] contract. *)
Ltac acc_allF := lazymatch goal with |- acc_in allF _ => exact I end.

Tactic Notation "pcall" uconstr(SPEC) :=
  lazymatch goal with
  | |- evtF ?segs allF _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ apply evt_evtF_allF; eapply SPEC | post_call segs m ]
  end.

(** [picallk SPEC] calls a callee whose contract states [impl] over an [epost] tree, as SysStepF's [icallk] does
    for an [implF] contract; the walk's goal is [implF] over [atnP] and [fstP]. *)
Tactic Notation "picallk" uconstr(SPEC) :=
  (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
  eapply SysStepF.implF_epost_evtF; [ apply impl_implF_eq_e; eapply SPEC | ].
