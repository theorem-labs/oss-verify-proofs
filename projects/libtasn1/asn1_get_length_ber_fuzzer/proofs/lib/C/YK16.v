(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: module names. *)
(* Modified by Theorem Labs, 2026-11: ported toward LPS 727298f3 by the change of the same file of cgif/cgif_rgb_fuzzer, its addresses relocated to this unit's binaries. *)
(* Modified by KAI-YUE, 2026-12: module names. *)
From Stdlib Require Import List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run OmniRun.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence OmniEquivalence.
Unset Lia Cache. Unset Nia Cache.
Import ListNotations.
Ltac norm_fd32 :=
repeat match goal with
| |- context [fd32 AT_FDCWD] =>
change (fd32 AT_FDCWD) with AT_FDCWD32
| H : context [fd32 AT_FDCWD] |- _ =>
change (fd32 AT_FDCWD) with AT_FDCWD32 in H
| |- context [fd32 ?x] => change (fd32 x) with x
| H : context [fd32 ?x] |- _ => change (fd32 x) with x in H
end.
Ltac fd32_ok :=
solve [ reflexivity
| assumption
| apply fd32_lt31; assumption
| apply fd32_id; assumption
| apply fd32_lt31; lia
| apply fd32_id; lia ].
Lemma star_inv (segs : list Segment) (Inv : config -> Prop)
(Hstep : forall c evs c', Inv c -> sstep segs c evs (SNext c') -> Inv c') :
forall c tr c', Inv c -> star segs c tr c' -> Inv c'.
Proof.
intros c tr c' HInv Hstar. induction Hstar; [exact HInv|].
apply IHHstar. eapply Hstep; eauto.
Qed.
Lemma inv_no_reaches_error (segs : list Segment) (Inv : config -> Prop)
(Hstep : forall c evs c', Inv c -> sstep segs c evs (SNext c') -> Inv c')
(Hnoerr : forall c evs, Inv c -> ~ sstep segs c evs SError) :
forall c, Inv c -> ~ reaches_error segs c.
Proof.
intros c HInv (tr & c' & evs & Hstar & Hss).
eapply Hnoerr; [| exact Hss].
eapply star_inv; eauto.
Qed.

Lemma no_error_run_corun :
forall (segs : list Segment) (pc : N) (ph : PhdrInfo) (sp brk0 mb : word) (rnd : EntryDraw)
(lim : Z) (inp : ProcInput),
~ reaches_error (run_segments segs inp sp mb)
      (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) ->
omni_corun (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp never_errors.
Proof.
intros segs pc ph sp brk0 mb rnd lim inp H. cbn [omni_corun].
apply no_error_coexec, H.
Qed.
Lemma no_error_run_modeled :
forall (segs : list Segment) (pc : N) (ph : PhdrInfo) (sp brk0 mb : word) (rnd : EntryDraw)
(lim : Z) (inp : ProcInput),
~ reaches_error (run_segments segs inp sp mb)
      (init_config (run_segments segs inp sp mb) pc ph sp brk0 mb rnd lim inp) ->
Equivalence.modeled (run (mkImage segs pc ph) lim (mkEntry sp brk0 mb rnd) inp).
Proof.
intros segs pc ph sp brk0 mb rnd lim inp H.
apply modeled_iff.
cbn [image_run_segments img_segments en_sp en_mmap_base].
eapply coexec_conseq; [apply no_error_run_corun, H | apply never_errors_covered].
Qed.
