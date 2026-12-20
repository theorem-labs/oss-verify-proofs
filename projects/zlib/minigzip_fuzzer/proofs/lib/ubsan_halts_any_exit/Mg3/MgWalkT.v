(** * Mg3.MgWalkT — a read walk of IN_NAME or OUT_NAME is modeled under Mg3.MgKpFs's [KpFs], NEW

    Lib.WalkSafe's [walk_comps_ok] / [walk_ok], word for word, with the launch clause on link bodies read through
    [fs_lookup] ([Mg3.MgKpFs.links_off_ps_l], which [KpFs] carries through the run) in place of the boolean over the
    image ([links_off_proc_sysb]): a walk in a mode that neither stops at a parent nor creates, whose components and
    whose links' bodies have no component "proc" or "sys", never ends in [Fs.ROutside] (nor in [Fs.RParent]).
    - [gres_read_ok]: so the read walk ([WalkFull true false]) of any name with no such component is modeled;
    - [res_read_in_fopen] / [res_read_out0]: IN_NAME's at fopen's read word and OUT_NAME's at word 0, from [KpFs].
    No Axiom, no Admitted. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import RelSpec RelSpecF WalkSafe WalkDevKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzOpenMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgKpFs.
Import ListNotations.
Open Scope Z_scope.

Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).

Section WalkT.
Variable fs : Fs.Fs.
Variable md : WalkMode.
Hypothesis Hmp : mode_parent md = false.
Hypothesis Hmc : mode_create md = false.
Hypothesis Hlinks : links_off_ps_l fs.

Lemma walk_comps_okL : forall cs fd next f d k e lk ts lg,
  winv k cs -> next_ok next -> res_modeled (wr_res (walk_comps fs md fd next f d k e cs lk ts lg)).
Proof.
  induction cs as [|c r IH]; intros fd next f d k e lk ts lg HI Hn; cbn [walk_comps].
  - rewrite Hmp. cbn [wr_res]. destruct e; try destruct d; exact I.
  - destruct (negb (comp_nonempty c)); [apply IH; [eapply winv_tail; exact HI| exact Hn]|].
    destruct e; try exact I.
    rewrite Hmp. cbn [andb].
    destruct (comp_kind c).
    all: try (apply IH; [eapply winv_tail; exact HI| exact Hn]).
    all: try (destruct (fs_lookup fs (path_parent k)) as [e'|];
              [apply IH; [eapply winv_tail; exact HI| exact Hn] | exact I]).
    all: rewrite (winv_outside _ _ _ HI), Hmc; cbn [andb].
    all: destruct (fs_lookup fs (child_key k c)) as [[i| |dk|b]|] eqn:Hc;
      try (apply IH; [eapply winv_tail; exact HI| exact Hn]);
      try (destruct (comps_done r); exact I).
    all: destruct (negb (comps_done r) || (f || last_slash r));
      [| apply IH; [eapply winv_tail; exact HI| exact Hn]].
    all: destruct next as [go|]; [|exact I].
    all: destruct (fs_lookup fs (link_start k b)) as [e0|]; [|exact I].
    all: apply Hn; rewrite forallb_app; apply andb_true_intro; split;
      [ exact (Hlinks _ b Hc)
      | exact (winv_rest _ _ _ HI) ].
Qed.

Lemma walk_okL : forall n f d k e cs lk ts fd lg,
  winv k cs -> res_modeled (wr_res (walk fs md n f d k e cs lk ts fd lg)).
Proof.
  induction n as [|n IH]; intros f d k e cs lk ts fd lg HI; rewrite walk_unfold; apply walk_comps_okL; try exact HI.
  - exact I.
  - intros f' d' k' e' cs' lk' ts' lg' Hcs. apply IH. left. exact Hcs.
Qed.

End WalkT.

(** The read walk of a name with no component "proc" or "sys", from the root. *)
Lemma gres_read_ok : forall fs p, links_off_ps_l fs -> forallb nps (path_split p) = true ->
  res_modeled (gres (WalkFull true false) fs p).
Proof.
  intros fs p Hl Hn. unfold gres, resolve_res, walk_from.
  destruct (fs_lookup fs (resolve_start root p)) as [e|]; [|exact I].
  apply walk_okL; [reflexivity| reflexivity| exact Hl| left; exact Hn].
Qed.

Lemma res_read_in_fopen : forall fs, KpFs fs -> res_modeled (open_res fs pIN (Z.lor FOPEN_R O_LARGEFILE)).
Proof.
  intros fs (_ & _ & _ & Hl & _). unfold open_res.
  replace (oword_md (open_word (Z.lor FOPEN_R O_LARGEFILE))) with (WalkFull true false) by (vm_compute; reflexivity).
  apply gres_read_ok; [exact Hl| vm_compute; reflexivity].
Qed.

Lemma res_read_out0 : forall fs, KpFs fs -> res_modeled (open_res fs pOUT 0).
Proof.
  intros fs (_ & _ & _ & Hl & _). unfold open_res.
  replace (oword_md (open_word 0)) with (WalkFull true false) by (vm_compute; reflexivity).
  apply gres_read_ok; [exact Hl| vm_compute; reflexivity].
Qed.

(** ** Create walks

    [walk_comps_okC] / [walk_okC]: [walk_comps_okL] / [walk_okL] in a mode that may create: such a walk may end in
    [Fs.RParent] (a name ending in "/"), never in [Fs.ROutside] ([Lib.RelSpecF.cres_modeled]).  [cres_create_in] /
    [cres_create_out]: IN_NAME's and OUT_NAME's walks at fopen's write word, from [KpFs]. *)

Section WalkC.
Variable fs : Fs.Fs.
Variable md : WalkMode.
Hypothesis Hmp : mode_parent md = false.
Hypothesis Hlinks : links_off_ps_l fs.

Definition next_okC (next : option FollowK) : Prop :=
  match next with
  | None => True
  | Some go => forall f d k e cs lk ts lg, forallb nps cs = true -> cres_modeled (wr_res (go f d k e cs lk ts lg))
  end.

Lemma walk_comps_okC : forall cs fd next f d k e lk ts lg,
  winv k cs -> next_okC next -> cres_modeled (wr_res (walk_comps fs md fd next f d k e cs lk ts lg)).
Proof.
  induction cs as [|c r IH]; intros fd next f d k e lk ts lg HI Hn; cbn [walk_comps].
  - rewrite Hmp. cbn [wr_res]. destruct e; try destruct d; exact I.
  - destruct (negb (comp_nonempty c)); [apply IH; [eapply winv_tail; exact HI| exact Hn]|].
    destruct e; try exact I.
    rewrite Hmp. cbn [andb].
    destruct (comp_kind c).
    all: try (apply IH; [eapply winv_tail; exact HI| exact Hn]).
    all: try (destruct (fs_lookup fs (path_parent k)) as [e'|];
              [apply IH; [eapply winv_tail; exact HI| exact Hn] | exact I]).
    all: rewrite (winv_outside _ _ _ HI); cbv iota.
    all: destruct (mode_create md && last_slash r); cbv iota; [exact I|].
    all: destruct (fs_lookup fs (child_key k c)) as [[i| |dk|b]|] eqn:Hc;
      try (apply IH; [eapply winv_tail; exact HI| exact Hn]);
      try (destruct (comps_done r); exact I).
    all: destruct (negb (comps_done r) || (f || last_slash r));
      [| apply IH; [eapply winv_tail; exact HI| exact Hn]].
    all: destruct next as [go|]; [|exact I].
    all: destruct (fs_lookup fs (link_start k b)) as [e0|]; [|exact I].
    all: apply Hn; rewrite forallb_app; apply andb_true_intro; split;
      [ exact (Hlinks _ b Hc)
      | exact (winv_rest _ _ _ HI) ].
Qed.

Lemma walk_okC : forall n f d k e cs lk ts fd lg,
  winv k cs -> cres_modeled (wr_res (walk fs md n f d k e cs lk ts fd lg)).
Proof.
  induction n as [|n IH]; intros f d k e cs lk ts fd lg HI; rewrite walk_unfold; apply walk_comps_okC; try exact HI.
  - exact I.
  - intros f' d' k' e' cs' lk' ts' lg' Hcs. apply IH. left. exact Hcs.
Qed.

End WalkC.

(** The create walk of a name with no component "proc" or "sys", from the root. *)
Lemma gres_create_ok : forall fs b p, links_off_ps_l fs -> forallb nps (path_split p) = true ->
  cres_modeled (gres (WalkCreate b) fs p).
Proof.
  intros fs b p Hl Hn. unfold gres, resolve_res, walk_from.
  destruct (fs_lookup fs (resolve_start root p)) as [e|]; [|exact I].
  apply walk_okC; [reflexivity| exact Hl| left; exact Hn].
Qed.

Lemma cres_create_in : forall fs, KpFs fs -> cres_modeled (open_res fs pIN (Z.lor FOPEN_W O_LARGEFILE)).
Proof.
  intros fs (_ & _ & _ & Hl & _). unfold open_res.
  replace (oword_md (open_word (Z.lor FOPEN_W O_LARGEFILE))) with (WalkCreate true) by (vm_compute; reflexivity).
  apply gres_create_ok; [exact Hl| vm_compute; reflexivity].
Qed.

Lemma cres_create_out : forall fs, KpFs fs -> cres_modeled (open_res fs pOUT (Z.lor FOPEN_W O_LARGEFILE)).
Proof.
  intros fs (_ & _ & _ & Hl & _). unfold open_res.
  replace (oword_md (open_word (Z.lor FOPEN_W O_LARGEFILE))) with (WalkCreate true) by (vm_compute; reflexivity).
  apply gres_create_ok; [exact Hl| vm_compute; reflexivity].
Qed.
