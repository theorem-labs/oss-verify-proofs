(* SPDX-License-Identifier: MIT *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Composition/Aura2Coverage.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* Layer D (composition).  [Copied unchanged into runs/zero12v-walks2-root by job zero12v-skel3 (B109 link 3); in that world the
   small class is composed as n = 0 (W-driver) | 1..1024 (short runner), see ZERO12VFullSkel.zero12v_cover_cells.]
   ZERO12V-WALKS3 SCRATCH (runs/zero12v-walks3, job zero12v-walks3, B108, 2026-11-27; PLAYBOOK
   rules 9 and 10: nothing here is a checked result until built under Dune in a maintained root).
   ZERO12VCoverage: the coverage lemma (PLAYBOOK stage 11, native-first mode: a missing input class is invisible to the
   checker and the kernel, so this lemma is a mandatory gate) over the class predicates of ZERO12VClasses (read, not
   changed): every harness input (0 <= n < 2^28) belongs to EXACTLY ONE of the five run-level classes
     C_small (n <= 1024), C_zeroed, C_openfail_dims, C_openfail_bpcs, C_open,
   and, inside each class, to exactly one of the length ranges the walks were run on:
     C_small: n = 0 (empty payload) | 1 <= n <= 1023 (short runner) | n = 1024 (runJ walks);
     C_zeroed: 1025..268435455 (one range: the wide zeroed entries cover the whole interval);
     C_openfail_dims, C_openfail_bpcs, C_open: 1025..268435449 (main walks) | 268435450..268435455 (tail walks).
   What ZERO12VClasses already had: large_cover is the COVER half for n > 1024 only (no disjointness, no small part, no
   length ranges); open_length_split is the range split of C_open only (cover half).  Proved here: the full statement.
   Nothing here relates a predicate to a walk start state (that is the skeleton's class-equality job). *)
From Stdlib Require Import ZArith Lia.
(* the same import ZERO12VClasses uses, so that `byte` names the same type as in its predicates *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Composition Require Import ZERO12VClasses.
Open Scope Z_scope.

(* the small class as ZERO12VClasses.zero12v_P_small states it (fun n => n <= 1024), with the harness precondition 0 <= n *)
Definition C_small (n : Z) (_ : list byte) : Prop := 0 <= n <= 1024.

Definition exactly_one5 (a b c d e : Prop) : Prop :=
  (a \/ b \/ c \/ d \/ e) /\
  ~ (a /\ b) /\ ~ (a /\ c) /\ ~ (a /\ d) /\ ~ (a /\ e) /\
  ~ (b /\ c) /\ ~ (b /\ d) /\ ~ (b /\ e) /\ ~ (c /\ d) /\ ~ (c /\ e) /\ ~ (d /\ e).
Definition exactly_one2 (a b : Prop) : Prop := (a \/ b) /\ ~ (a /\ b).
Definition exactly_one3 (a b c : Prop) : Prop := (a \/ b \/ c) /\ ~ (a /\ b) /\ ~ (a /\ c) /\ ~ (b /\ c).

Lemma zero12v_partition : forall (n : Z) (pl : list byte), 0 <= n < 2 ^ 28 ->
  exactly_one5 (C_small n pl) (C_zeroed n pl) (C_openfail_dims n pl) (C_openfail_bpcs n pl) (C_open n pl).
Proof.
intros n pl R. unfold exactly_one5, C_small.
split.
- destruct (Z_le_gt_dec n 1024) as [S|L].
  + left. clear - R S. lia.
  + right. apply large_cover. clear - L. lia.
- unfold C_zeroed, C_openfail_dims, C_openfail_bpcs, C_open.
  set (w := trailer_w n pl) in *. set (h := trailer_h n pl) in *. set (b := trailer_bpcs n pl) in *.
  set (x := w * h) in *.
  split; [intros [[_ S] [L _]]; clear - S L; lia|].   (* small / zeroed *)
  split; [intros [[_ S] [L _]]; clear - S L; lia|].   (* small / dims *)
  split; [intros [[_ S] [L _]]; clear - S L; lia|].   (* small / bpcs *)
  split; [intros [[_ S] [L _]]; clear - S L; lia|].   (* small / open *)
  split; [intros [[_ [ND _]] [_ [D _]]]; exact (ND D)|].            (* zeroed / dims *)
  split; [intros [[_ [_ B]] [_ [B' _]]]; clear - B B'; lia|].       (* zeroed / bpcs *)
  split; [intros [[_ [ND _]] [_ [D _]]]; exact (ND D)|].            (* zeroed / open *)
  split; [intros [[_ [D M]] [_ [_ N]]]; exact (N (conj D M))|].     (* dims / bpcs *)
  split; [intros [[_ [_ M]] [_ [_ [M' _]]]]; clear - M M'; lia|].   (* dims / open *)
  intros [[_ [B _]] [_ [_ [_ B']]]]; clear - B B'; lia.             (* bpcs / open *)
Qed.

(* length ranges inside the classes (the intervals of the walks' start states) *)
Definition R_main (n : Z) : Prop := 1025 <= n <= 268435449.
Definition R_tail (n : Z) : Prop := 268435450 <= n <= 268435455.

(* the short class splits three ways (zero12v-skel finding, runs/zero12v-skel/PROGRESS.md): the runJ walks need cfg_ed,
   false for n < 1024 (ZERO12VHarnessFacts.cfg_ed_small_impossible), so they cover n = 1024 only; 1..1023 needs CLJR's
   short runner (runS) walks and n = 0 the empty-payload contract *)
Lemma zero12v_small_split : forall (n : Z) (pl : list byte),
  C_small n pl -> exactly_one3 (n = 0) (1 <= n <= 1023) (n = 1024).
Proof. intros n pl S. unfold C_small in S. unfold exactly_one3. clear - S. lia. Qed.

Lemma zero12v_zeroed_range : forall (n : Z) (pl : list byte), n < 2 ^ 28 -> C_zeroed n pl -> 1025 <= n <= 268435455.
Proof. intros n pl R [L _]. change (n < 268435456) in R. clear - R L. lia. Qed.

Lemma zero12v_large_split : forall n : Z, 1024 < n -> n < 2 ^ 28 -> exactly_one2 (R_main n) (R_tail n).
Proof. intros n L R. unfold exactly_one2, R_main, R_tail. change (n < 268435456) in R. clear - L R. lia. Qed.

Lemma zero12v_dims_split : forall (n : Z) (pl : list byte), n < 2 ^ 28 -> C_openfail_dims n pl ->
  exactly_one2 (R_main n) (R_tail n).
Proof. intros n pl R [L _]. exact (zero12v_large_split n L R). Qed.
Lemma zero12v_bpcs_split : forall (n : Z) (pl : list byte), n < 2 ^ 28 -> C_openfail_bpcs n pl ->
  exactly_one2 (R_main n) (R_tail n).
Proof. intros n pl R [L _]. exact (zero12v_large_split n L R). Qed.
Lemma zero12v_open_split : forall (n : Z) (pl : list byte), n < 2 ^ 28 -> C_open n pl ->
  exactly_one2 (R_main n) (R_tail n).
Proof. intros n pl R [L _]. exact (zero12v_large_split n L R). Qed.

(* the coverage lemma in walk-range form: every harness input lies in exactly one class and, inside it, in the length
   range of exactly one walk set *)
Theorem zero12v_coverage : forall (n : Z) (pl : list byte), 0 <= n < 2 ^ 28 ->
  exactly_one5 (C_small n pl) (C_zeroed n pl) (C_openfail_dims n pl) (C_openfail_bpcs n pl) (C_open n pl) /\
  (C_small n pl -> exactly_one3 (n = 0) (1 <= n <= 1023) (n = 1024)) /\
  (C_zeroed n pl -> 1025 <= n <= 268435455) /\
  (C_openfail_dims n pl -> exactly_one2 (R_main n) (R_tail n)) /\
  (C_openfail_bpcs n pl -> exactly_one2 (R_main n) (R_tail n)) /\
  (C_open n pl -> exactly_one2 (R_main n) (R_tail n)).
Proof.
intros n pl R. assert (R' : n < 2 ^ 28) by (clear - R; lia).
split; [exact (zero12v_partition n pl R)|].
split; [exact (zero12v_small_split n pl)|].
split; [exact (zero12v_zeroed_range n pl R')|].
split; [exact (zero12v_dims_split n pl R')|].
split; [exact (zero12v_bpcs_split n pl R')|exact (zero12v_open_split n pl R')].
Qed.

Print Assumptions zero12v_partition.
Print Assumptions zero12v_coverage.
