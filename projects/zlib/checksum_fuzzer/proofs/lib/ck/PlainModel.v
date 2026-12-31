(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/TopLevel.v (lines 520-557: run_of_tree, here
   must_exit_of_tree, with a halting conclusion and its proof changed to match) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainClosed.v (lines 17-21: the
   statement of plain_impl_closed, here tree_walk_stmt over any image, with plain_walk_stmt and ubsan_walk_stmt its two
   instances), both at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the other lemmas are new; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   4 comments are reworded. *)
(** * ck/PlainModel: the plain and the UBSan build's per-build fact at every budget from 2 GiB

    [tree_fo_lim]: given a walk in tree form ([tree_walk_stmt]: the image
    implements [Prog]'s tree), on an image with [PAMusl.img_ok], for every
    budget [lim >= 2^31] the build meets [OGen.side_ok] at
    [Env.alloc_forced_only] with the one model [T_fo]: traces, no error,
    and halting in every set the model ends in.
    - [plain_fo_lim]: the plain walk ([plain_walk_stmt]) gives [OTops]'s
      [plain_fo_2g] and [plain_fo_16g].
    - [ubsan_fo_lim]: the UBSan walk in the same form ([ubsan_walk_stmt])
      gives [ubsan_fo_16g] and [ubsan_fo_512g].
    No simulation.
    - Traces and no error: [TopLevel.run_of_tree] and
      [PAMusl.TP_is_model].
    - Halting: [must_exit_of_tree], [run_of_tree]'s halting twin through
      [TreeHalt.impl_run_must_exit_ends]; the tree's exits are the model's.

    The plain walk is a hypothesis here ([plain_walk_stmt]).

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.zlib.checksum_fuzzer Require Images.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec ITree Nodes ITreeFO RegsEquivFO.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes ITreeFO RegsEquivFO.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require Import UImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require OTraces OGen OTops TreeHalt
  ModelMayFailSafetyAndMallocngTraces.
Import ListNotations.
Open Scope Z_scope.

(** ** Halting from the tree *)

(** [TopLevel.run_of_tree]'s halting twin: a tree that the run implements
    and whose exits are in [S] makes the run exit in [S]. *)
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma must_exit_of_tree : forall {R : Type} segs pc ph lim (t : itree node R) (Q : R -> machine_state -> Prop) en inp S,
  valid_entry (mkImage segs pc ph) en inp ->
  in_va_size inp = Sv48 ->
  in_channel_reader inp = true ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep nsafe t (mo0 segs lim en inp) ->
  TreeHalt.exits_in node nstep nexit S t (mo0 segs lim en inp) ->
  must_exit_in_scfg alloc_forced_cfg S (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp S Hve Hsv48 Hrdr Himpl Hleaves Hsafe HS.
  pose proof (mo0_minv segs pc ph lim en inp Hve Hsv48 Hrdr) as Hminv.
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)) t Q (ms0 segs pc ph en inp)
                (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'.
  pose proof (nodes_sound_fo (segs ++ vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en))) as NS.
  pose proof (TreeHalt.impl_run_must_exit_ends alloc_forced_cfg node _ _ nstep nexit minv nsafe NS S t _ _ _
                Himpl' Hleaves (mo0_not_halted _ _ _ _) Hminv Hsafe HS) as H.
  pose proof (must_exit_in_at_cfg_init_ms _ alloc_forced_cfg S pc ph _ _ _ inp _ H) as H'.
  clear H Himpl' NS. destruct en as [sp brk mb rnd]. cbn [must_exit_in_scfg].
  unfold mo0 in H'. cbn [en_sp en_mmap_base en_draw en_brk] in H'.
  rewrite <- (run_segments_reserved segs inp sp mb) in H'. exact H'.
Qed.

(** ** The walk statement: an image implements [Prog]'s tree

    [impl] takes every answer of every node ([Lib/ITree.impl]: [forall
    rsp]), so this statement names no setting of the environment and no
    budget; those come in only after the walk, through [nstep] and the model's
    safety over it ([ck/ModelMayFailSafetyAndMallocngTraces.MFModel]).  One walk of a build serves every budget
    below. *)
Definition tree_walk_stmt (segs : list Segment) (pc : N) (ph : PhdrInfo) (rs : Z) : Prop :=
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
    impl segs (at_node segs) (prog segs rs inp en) (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 segs pc ph en inp).

(** ** A build's per-build fact at every budget from 2 GiB *)

Theorem tree_fo_lim : forall segs pc ph rs, ModelMayFailSafetyAndMallocngTraces.PAMusl.img_ok segs -> tree_walk_stmt
  segs pc ph rs ->
  forall lim, 2^31 <= lim -> OGen.side_ok Env.alloc_forced_only (mkImage segs pc ph) lim OTops.T_fo.
Proof.
  intros segs pc ph rs HI W lim Hlim en inp Hv Hi.
  pose proof (valid_input_either_of_valid_input _ Hi) as Hie.
  destruct (ModelMayFailSafetyAndMallocngTraces.PAMusl.prog_model_ok_img segs pc ph lim rs en inp HI Hv Hie) as [Hleaves
    Hsafe].
  pose proof (valid_input_either_va_size _ Hie) as Hsv48.
  pose proof (valid_input_either_reader _ Hie) as Hrdr.
  pose proof (W en inp Hv Hie) as Himpl.
  destruct (run_of_tree segs pc ph lim _ _ en inp Hv Hsv48 Hrdr Himpl Hleaves Hsafe) as (Htr & Herr & _).
  pose proof (ModelMayFailSafetyAndMallocngTraces.PAMusl.TP_is_model segs pc ph lim rs en inp HI Hlim Hv Hie) as HM.
  split; [| split].
  - intros tr. pose proof (Htr tr) as E1. pose proof (HM tr) as E2. unfold OTops.T_fo.
    split; intros X; [apply E2, E1, X | apply E1, E2, X].
  - exact Herr.
  - intros S HS.
    assert (HX : TreeHalt.exits_in node nstep nexit S (prog segs rs inp en) (mo0 segs lim en inp)).
    { intros tr code fs Ht. apply (proj1 HS tr code fs). unfold OTops.T_fo.
      apply (proj1 (HM (tr ++ [ExitEv code fs]))). exists (tr ++ [ExitEv code fs]).
      split; [exact Ht | apply is_prefix_refl]. }
    exact (must_exit_of_tree segs pc ph lim _ _ en inp S Hv Hsv48 Hrdr Himpl Hleaves Hsafe HX).
Qed.

(** ** The plain build *)

(** What the plain walk gives (proved in ck/PlainWalkToday.v). *)
Definition plain_walk_stmt : Prop := tree_walk_stmt psegs p_init_pc p_phdrs PREAD_STAGE.

Lemma plain_is : Images.plain = mkImage psegs p_init_pc p_phdrs.
Proof. reflexivity. Qed.

Theorem plain_fo_lim : plain_walk_stmt -> forall lim, 2^31 <= lim ->
  OGen.side_ok Env.alloc_forced_only Images.plain lim OTops.T_fo.
Proof.
  intros W lim Hlim. rewrite plain_is.
  exact (tree_fo_lim psegs p_init_pc p_phdrs PREAD_STAGE ModelMayFailSafetyAndMallocngTraces.PAMusl.img_ok_plain W lim
    Hlim).
Qed.

(** ** The UBSan build *)

(** What the UBSan walk gives: the UBSan image implements the same tree (proved in
    ck/UbsanWalk.v). *)
Definition ubsan_walk_stmt : Prop := tree_walk_stmt usegs u_init_pc u_phdrs UREAD_STAGE.

Lemma ubsan_is : Images.ubsan = mkImage usegs u_init_pc u_phdrs.
Proof. reflexivity. Qed.

Theorem ubsan_fo_lim : ubsan_walk_stmt -> forall lim, 2^31 <= lim ->
  OGen.side_ok Env.alloc_forced_only Images.ubsan lim OTops.T_fo.
Proof.
  intros W lim Hlim. rewrite ubsan_is.
  exact (tree_fo_lim usegs u_init_pc u_phdrs UREAD_STAGE ModelMayFailSafetyAndMallocngTraces.PAMusl.img_ok_ubsan W lim
    Hlim).
Qed.
