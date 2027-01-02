(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines
   stand once at the top; the Import lines name the merged file in front of a module that is in one; 'this file' in
   comments is 'this module' now; lines that got too long are broken; 2 comments are reworded in the modules Images (1),
   Shapes (1); a new comment says what the modules hold; the proofs are the sources' own; the sources, in the order of
   the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/OSSV/Images.v,
   sha256 8e09c118d2f8cc600f351bd6df5db9ca1a28914c8038d890335698fcad72dbaa;
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/OSSV/Shapes.v,
   sha256 cfbebd4a5a84962fa77f5adeadabe1387828b4d8cb1d4fe507fb75180b345d57. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/OSSV/StatementForms.v, SHA-256
   4235ac94cf876fa161788aa0d9fc4868c18801322eb4b3e15ecee3166ac4a7ee; only the target's name and the library's path. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; comments reworded. *)
(* 2 modules, each named after the file that it was; other files name them StatementForms.<module>. What they hold:
   - the memory budgets and one form of this collection's statements: Shapes;
   - what makes a program's image well formed: Images. *)
From Stdlib Require Bool.Bool ZArith.ZArith QArith.QArith Lists.List.
From LinuxProcessSemantics Require LinuxProcessSem.MemImageType EquivalenceDefinition.Equivalence
  LinuxProcessSem.BvBase LinuxProcessSem.StackLayout LinuxProcessSem.State LinuxProcessSem.Run
  EquivalenceDefinition.MustExit EquivalenceDefinition.HaltsAllowed EquivalenceDefinition.FinInput
  EquivalenceDefinition.Classifier EquivalenceDefinition.Measure.
From stdpp Require bitvector.bitvector.

Module Images.
(** * Images: well-formed images (the library's copy of theories/Images.v)

    The three computable checks lps asks every consumer to make about an
    image before quantifying over its valid entries
    ([Equivalence.image_entry_fetchable], [Equivalence.image_phdrs_readable],
    [Equivalence.image_brk_satisfiable]; lps states them as the module type
    [Equivalence.IMAGE_WF]).  Without them, an image malformed enough to have
    no valid entry, or to fault on its first instruction, would satisfy every
    "on every run" statement for no reason.

    Every harness's [Images.v] proves [image_wf] of each of its images with
    [check_image_wf], which decides it by computation. *)

Import Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.

(** The image's entry point holds a fetchable instruction, its program-header
    table lies inside one readable loaded segment, and there is room above
    its segments for a program break. *)
Definition image_wf (i : Image) : Prop :=
  match i with
  | mkImage segs pc ph =>
      image_entry_fetchable segs pc = true
      /\ image_phdrs_readable segs ph = true
      /\ image_brk_satisfiable segs = true
  end.

(** The same three checks as one boolean. *)
Definition image_wf_b (i : Image) : bool :=
  match i with
  | mkImage segs pc ph =>
      image_entry_fetchable segs pc && image_phdrs_readable segs ph
      && image_brk_satisfiable segs
  end.

Lemma image_wf_b_sound : forall i, image_wf_b i = true -> image_wf i.
Proof.
  intros [segs pc ph] H. cbn [image_wf_b image_wf] in *.
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  exact (conj H1 (conj H2 H3)).
Qed.

(** Proves [image_wf i] for a concrete image [i] by computation.  It fails,
    rather than proving anything, on an image that is not well formed. *)
Ltac check_image_wf := apply image_wf_b_sound; vm_compute; reflexivity.

End Images.

Module Shapes.
(** * Shapes: the memory budgets and one form of the statements (from theories/Shapes.v)

    This module keeps two things of theories/Shapes.v: the memory budgets (module Budgets), and the form that bounds the
    inputs which a classifier rejects ([classifier_rejects_at_most]). The other forms stand in theories/Shapes.v only.

    An image ([MemImageType.Image]) is what the Linux loader maps from a static riscv64 ELF file: its loadable segments,
    entry point and program-header location.

    Nothing in this module is assumed. *)

Import Stdlib.ZArith.ZArith Stdlib.QArith.QArith Stdlib.Lists.List.
Import stdpp.bitvector.bitvector.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.EquivalenceDefinition.MustExit
  LinuxProcessSemantics.EquivalenceDefinition.HaltsAllowed LinuxProcessSemantics.EquivalenceDefinition.FinInput
  LinuxProcessSemantics.EquivalenceDefinition.Classifier LinuxProcessSemantics.EquivalenceDefinition.Measure.
Import StatementForms.Images.
Import ListNotations.

(** ** Parameters *)

(** Memory budgets in bytes, for the plain build and the sanitizer build. *)
Module Budgets.
  (** 16 GiB for the plain build, 512 GiB for the sanitizer build. *)
  Module Standard := Equivalence.ShippedBudgets.
  (** 2 GiB for the plain build, 512 GiB for the sanitizer build: used when
      the sanitizer build includes AddressSanitizer, whose allocator caps
      each size class well below 16 GiB. *)
  Module Asan := Equivalence.SanitizerBudgets.
End Budgets.

(** [classifier_rejects_at_most C w M b]: the inputs [C] rejects weigh at
    most [b * M], each core counted once.  An input is rejected when it is a
    valid finite input and [C] does not exit 0 on it from every valid entry
    ([Classifier.rejects_fo]). *)
Definition classifier_rejects_at_most (C : Image) (w : FinProcInput -> Q) (M b : Q) : Prop :=
  forall l : list FinProcInput,
    List.NoDup (List.map fin_core l) ->
    (forall f, In f l -> rejects_fo C f) ->
    (sum_weights w l <= b * M)%Q.

End Shapes.
