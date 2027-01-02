(* SPDX-License-Identifier: MIT *)
(** * ck/InstOrig: the soundness of the two UBSan classifiers, proved

    Four programs: the plain and the UBSan program, each with the zlib patch and without it.  Each has a proved walk
    about the same model ([ck/PlainWalkToday], [ck/UbsanWalk], [ck/OrigPlainWalk], [ck/OrigUbsanWalk]).
    [run_of_walk]: a program with a walk has, from every valid entry, the traces of [model], which names no program
    but the plain one's model and no entry, and reaches no error.  Both statements follow, because the classifier
    program accepts every input ([ClsTops.cls_walk]):
    - [ubsan_ca_sound_holds]: the two programs without the patch agree on every input;
    - [ubsan_cb_sound_holds]: each program with the patch agrees with the one without it on every input.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence FinInput Classifier.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Core Require Import Shapes ClassifierShapes.
From OSSVerify.zlib.zlib_uncompress2_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes
  CTree CTreeGame.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require CRSimAnd7More
  EquivPAAnd2More.
Import CRSimAnd7More.ProgC EquivPAAnd2More.EquivPA.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require ImgFacts.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require UImg.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.OrigPlain Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.asan_agrees_alloc_forced_only.OrigUbsan Require UImg.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require Import ModelGame PlainModel.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib.ck Require OGen ClsTops PlainWalkToday UbsanWalk OrigPlainWalk
  OrigUbsanWalk.
From OSSVerify.Proofs.zlib.zlib_uncompress2_fuzzer.lib Require Import ZArithSel.
Import ListNotations.
Open Scope Z_scope.

(** ** One program's runs, from its walk *)

(** The traces of the plain program's model, from any entry. *)
Definition model (inp : ProcInput) (tr : list event) : Prop :=
  exists e0, valid_entry (mkImage Plain.PImg.psegs Plain.PImg.p_init_pc Plain.PImg.p_phdrs) e0 inp
             /\ tree_traces (progD (fun _ => true) Plain.PImg.psegs 0 inp e0)
                            (mo0 Plain.PImg.psegs (2 ^ 31) e0 inp) tr.

Lemma run_of_walk : forall segs pc ph rs, small_image segs -> tree_walk_stmt segs pc ph rs ->
  forall lim, 2 ^ 31 <= lim -> forall en inp,
  valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
  trace_equiv (bh_traces (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp)) (model inp)
  /\ error_free (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp).
Proof.
  intros segs pc ph rs HS W lim Hlim en inp He Hi. pose (D := fun _ : hist => true).
  destruct (walk_traces segs pc ph rs HS W lim D Hlim en inp He Hi) as [T E]. split; [| exact E].
  assert (G : forall e0, valid_entry (mkImage Plain.PImg.psegs Plain.PImg.p_init_pc Plain.PImg.p_phdrs) e0 inp ->
    forall full, _) by
    exact (fun e0 H0 => game_plain_small segs pc ph (2 ^ 31) lim 0 rs e0 en inp HS (Z.le_refl _) Hlim H0 He Hi).
  intros tr. rewrite (T tr). unfold model, tree_traces. split.
  - intros (full & Hf & Hp). exists (toP en). pose proof (toP_valid segs pc ph en inp He) as H0. split; [exact H0 |].
    exists full. split; [| exact Hp]. apply tends_ttrace in Hf. rewrite <- res_progC_tree in Hf. apply res_angel in Hf.
    apply tends_ttrace. rewrite <- res_progC_tree. exact (demon_res _ _ _ D [] _ _ _ (proj2 (G _ H0 full) Hf)).
  - intros (e0 & H0 & full & Hf & Hp).
    exists full. split; [| exact Hp]. apply tends_ttrace in Hf. rewrite <- res_progC_tree in Hf. apply res_angel in Hf.
    apply tends_ttrace. rewrite <- res_progC_tree. exact (demon_res _ _ _ D [] _ _ _ (proj1 (G _ H0 full) Hf)).
Qed.

(** ** The two programs without the patch *)

Lemma orig_plain_is :
  Images.plain_original = mkImage OrigPlain.PImg.psegs OrigPlain.PImg.p_init_pc OrigPlain.PImg.p_phdrs.
Proof. reflexivity. Qed.
Lemma orig_ubsan_is :
  Images.ubsan_original = mkImage OrigUbsan.UImg.usegs OrigUbsan.UImg.u_init_pc OrigUbsan.UImg.u_phdrs.
Proof. reflexivity. Qed.

(** They lie on the same pages as the patched programs. *)
Lemma small_orig_plain : small_image OrigPlain.PImg.psegs.
Proof.
  unfold small_image. rewrite OrigPlain.PImg.segments_reserved_plain, <- Plain.PImg.segments_reserved_plain.
  exact small_plain.
Qed.
Lemma small_orig_ubsan : small_image OrigUbsan.UImg.usegs.
Proof.
  unfold small_image. rewrite OrigUbsan.UImg.segments_reserved_ubsan, <- PlainU0.UImg.segments_reserved_ubsan.
  exact small_ubsan.
Qed.

(** ** The two statements, from the four walks *)
Section Tops.
Hypothesis W1 : plain_walk_stmt.
Hypothesis W1u : ubsan_walk_stmt.
Hypothesis W1o : tree_walk_stmt OrigPlain.PImg.psegs OrigPlain.PImg.p_init_pc OrigPlain.PImg.p_phdrs
  OrigPlain.PImg.PREAD_STAGE.
Hypothesis W1uo : tree_walk_stmt OrigUbsan.UImg.usegs OrigUbsan.UImg.u_init_pc OrigUbsan.UImg.u_phdrs
  OrigUbsan.UImg.UREAD_STAGE.

Theorem ubsan_ca_sound_ok : Statements.ubsan_ca_sound.
Proof using W1o W1uo. ltac2:(PinC.pin_clear [@W1o; @W1uo]).
  unfold Statements.ubsan_ca_sound. rewrite orig_plain_is, orig_ubsan_is, ClsTops.cls_a_ubsan_is.
  apply classifies_good_inputs_sound_of_classifies. rewrite classifies_is_lps.
  apply (OGen.decides_of_accepts_all _ _ ClsTops.cls_walk). intros f Hf en1 en2 H1 H2.
  pose proof (valid_input_either_of_valid_input _ Hf) as Hi.
  destruct (run_of_walk _ _ _ _ small_orig_plain W1o _ ImgFacts.lim_p en1 _ H1 Hi) as [T1 E1].
  destruct (run_of_walk _ _ _ _ small_orig_ubsan W1uo _ ImgFacts.lim_u en2 _ H2 Hi) as [T2 E2].
  split; [exact E1 |]. split; [exact E2 |]. intros tr. rewrite (T1 tr), (T2 tr). reflexivity.
Qed.

Theorem ubsan_cb_sound_ok : Statements.ubsan_cb_sound.
Proof using W1 W1u W1o W1uo. ltac2:(PinC.pin_clear [@W1; @W1u; @W1o; @W1uo]).
  unfold Statements.ubsan_cb_sound.
  rewrite orig_plain_is, orig_ubsan_is, plain_is, ubsan_is, ClsTops.cls_b_ubsan_is.
  apply classifies_patch_diff_sound_of_exact. rewrite classifies_patch_diff_is_lps.
  apply (OGen.decides_of_accepts_all _ _ ClsTops.cls_walk). intros f Hf.
  pose proof (valid_input_either_of_valid_input _ Hf) as Hi. pose proof ImgFacts.lim_p as Lp.
  pose proof ImgFacts.lim_u as Lu.
  split; (split; [| split; [| split]]).
  1, 5: intros ex ey Hx Hy tr.
  - rewrite (proj1 (run_of_walk _ _ _ _ small_orig_plain W1o _ Lp ex _ Hx Hi) tr).
    symmetry. exact (proj1 (run_of_walk _ _ _ _ small_plain W1 _ Lp ey _ Hy Hi) tr).
  - rewrite (proj1 (run_of_walk _ _ _ _ small_orig_ubsan W1uo _ Lu ex _ Hx Hi) tr).
    symmetry. exact (proj1 (run_of_walk _ _ _ _ small_ubsan W1u _ Lu ey _ Hy Hi) tr).
  (* none of the four runs reaches an error, so none ends in errors alone and none leaves the modelled part *)
  - split; intros (en & He & E); exfalso;
      [exact (proj2 (run_of_walk _ _ _ _ small_orig_plain W1o _ Lp en _ He Hi) E)
      | exact (proj2 (run_of_walk _ _ _ _ small_plain W1 _ Lp en _ He Hi) E)].
  - split; intros (en & He & E); exfalso; apply run_scfg_all_errors_errors in E;
      [exact (proj2 (run_of_walk _ _ _ _ small_orig_plain W1o _ Lp en _ He Hi) E)
      | exact (proj2 (run_of_walk _ _ _ _ small_plain W1 _ Lp en _ He Hi) E)].
  - split; intros (en & He & E); exfalso; apply run_scfg_unmodeled_errors in E;
      [exact (proj2 (run_of_walk _ _ _ _ small_orig_plain W1o _ Lp en _ He Hi) E)
      | exact (proj2 (run_of_walk _ _ _ _ small_plain W1 _ Lp en _ He Hi) E)].
  - split; intros (en & He & E); exfalso;
      [exact (proj2 (run_of_walk _ _ _ _ small_orig_ubsan W1uo _ Lu en _ He Hi) E)
      | exact (proj2 (run_of_walk _ _ _ _ small_ubsan W1u _ Lu en _ He Hi) E)].
  - split; intros (en & He & E); exfalso; apply run_scfg_all_errors_errors in E;
      [exact (proj2 (run_of_walk _ _ _ _ small_orig_ubsan W1uo _ Lu en _ He Hi) E)
      | exact (proj2 (run_of_walk _ _ _ _ small_ubsan W1u _ Lu en _ He Hi) E)].
  - split; intros (en & He & E); exfalso; apply run_scfg_unmodeled_errors in E;
      [exact (proj2 (run_of_walk _ _ _ _ small_orig_ubsan W1uo _ Lu en _ He Hi) E)
      | exact (proj2 (run_of_walk _ _ _ _ small_ubsan W1u _ Lu en _ He Hi) E)].
Qed.
End Tops.

(** ** The proved walks put in *)

Theorem ubsan_ca_sound_holds : Statements.ubsan_ca_sound.
Proof. exact (ubsan_ca_sound_ok OrigPlainWalk.orig_plain_walk OrigUbsanWalk.orig_ubsan_walk). Qed.
Theorem ubsan_cb_sound_holds : Statements.ubsan_cb_sound.
Proof.
  exact (ubsan_cb_sound_ok PlainWalkToday.plain_walk_today UbsanWalk.ubsan_walk OrigPlainWalk.orig_plain_walk
           OrigUbsanWalk.orig_ubsan_walk).
Qed.
