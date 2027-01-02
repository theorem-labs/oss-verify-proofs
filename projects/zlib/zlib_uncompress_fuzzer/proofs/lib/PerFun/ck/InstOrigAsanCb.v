(* SPDX-License-Identifier: MIT *)
(** * ck/InstOrigAsanCb: the soundness of classifier B of the ASan and the ASan+UBSan build, proved

    Classifier B is about four programs: the plain and the sanitized program, each with the zlib patch and without it.
    [has_model img lim]: from every valid entry, the runs of [img] have the traces of [InstOrig.model] and reach no
    error.  Two programs that have it agree ([agree_of_models]).  Where the four programs have it from:
    - the two plain programs from their walks ([ck/PlainWalkToday], [ck/OrigPlainWalk]);
    - the sanitized program with the patch from its walk and the plain one ([AsanMain.asan_sideC],
      [BothMain.both_sideC]);
    - the sanitized program without the patch from the older library beside this one, which proves that it agrees with
      the plain program without the patch ([InstOrigAsanCa.base_orig_asan], [InstOrigAsanUbsanCa.base_orig_asan_ubsan]).
    Both statements follow, because the classifier program accepts every input ([ClsTops.cls_walk]).

    This file declares no axiom and no parameter, and no proof is left open. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence FinInput Classifier.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Core Require Import Shapes ClassifierShapes.
From OSSVerify.zlib.zlib_uncompress_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require
  EquivPAAnd2More ImgFacts.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require
  ZTopCAndZTop AsanMain.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only Require BothMain.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AImg AMain_u2closed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BImg AMain_u2closed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.PerFun.ck Require
  ModelGame PlainModel OGen ClsTops PlainWalkToday OrigPlainWalk InstOrig InstOrigAsanCa
  InstOrigAsanUbsanCa.
Open Scope Z_scope.

(** The older library has files with these names too, so this library's are named in full. *)
Module PlainImg := PerFun.asan_agrees_alloc_forced_only.Plain.PImg.
Module AsanImg := PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Module BothImg := PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.BImg.
Module AsanWalk := PerFun.asan_agrees_alloc_forced_only.AsanW.AMain_u2closed.
Module BothWalk := PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AMain_u2closed.
Module AsanSide := PerFun.asan_agrees_alloc_forced_only.AsanMain.
Module BothSide := PerFun.asan_ubsan_agrees_alloc_forced_only.BothMain.
Module Facts := PerFun.asan_agrees_alloc_forced_only.Spec.ImgFacts.

(** ** Runs with the traces of the model *)

Definition has_model (img : Image) (lim : Z) : Prop :=
  forall en inp, valid_entry img en inp -> valid_input inp ->
    trace_equiv (bh_traces (run_scfg alloc_forced_cfg img lim en inp)) (InstOrig.model inp)
    /\ error_free (run_scfg alloc_forced_cfg img lim en inp).

(** Through a program that has it and starts on every input, to one that agrees with it. *)
Lemma has_model_of_base : forall O X,
  has_model O source_alloc_limit -> image_brk_satisfiable (img_segments O) = true ->
  strong_universal_error_free_T_scfg alloc_forced_cfg O X -> has_model X target_alloc_limit.
Proof.
  intros O X HO Hb B en inp He Hi. destruct (image_brk_satisfiable_entry O inp Hi Hb) as [eo Heo].
  destruct (B eo en inp Heo He Hi) as (_ & E & T). split; [| exact E].
  intros tr. rewrite <- (T tr). exact (proj1 (HO eo inp Heo Hi) tr).
Qed.

Lemma agree_of_models : forall O P lim inp, has_model O lim -> has_model P lim -> valid_input inp ->
  agree_s alloc_forced_cfg O P lim inp.
Proof.
  intros O P lim inp HO HP Hi. split; [| split; [| split]].
  - intros eo ep Ho Hp tr. rewrite (proj1 (HO eo inp Ho Hi) tr). symmetry. exact (proj1 (HP ep inp Hp Hi) tr).
  - split; intros (en & He & E); exfalso; [exact (proj2 (HO en inp He Hi) E) | exact (proj2 (HP en inp He Hi) E)].
  - split; intros (en & He & E); exfalso; apply run_scfg_all_errors_errors in E;
      [exact (proj2 (HO en inp He Hi) E) | exact (proj2 (HP en inp He Hi) E)].
  - split; intros (en & He & E); exfalso; apply run_scfg_unmodeled_errors in E;
      [exact (proj2 (HO en inp He Hi) E) | exact (proj2 (HP en inp He Hi) E)].
Qed.

(** ** The statement, for any four programs with the model and a classifier that accepts every input *)

Lemma cb_sound_of_models : forall O P OX X C,
  has_model O source_alloc_limit -> has_model P source_alloc_limit ->
  has_model OX target_alloc_limit -> has_model X target_alloc_limit ->
  OGen.accepts_all C -> classifies_patch_diff_sound alloc_forced_cfg O P OX X C.
Proof.
  intros O P OX X C HO HP HOX HX HC. apply classifies_patch_diff_sound_of_exact. rewrite classifies_patch_diff_is_lps.
  apply (OGen.decides_of_accepts_all _ _ HC). intros f Hf.
  split; [exact (agree_of_models O P _ _ HO HP Hf) | exact (agree_of_models OX X _ _ HOX HX Hf)].
Qed.

(** ** The model from a walk *)

(** From a walk in the form of [PlainModel]. *)
Lemma has_model_of_walk : forall segs pc ph rs, ModelGame.small_image segs ->
  PlainModel.tree_walk_stmt segs pc ph rs -> has_model (mkImage segs pc ph) source_alloc_limit.
Proof.
  intros segs pc ph rs HS W en inp He Hi.
  exact (InstOrig.run_of_walk segs pc ph rs HS W _ Facts.lim_p en inp He (valid_input_either_of_valid_input _ Hi)).
Qed.

(** From what the walk of a sanitized program gives, for the least budget that it allows. *)
Lemma has_model_of_side : forall segs pc ph,
  ZTopCAndZTop.ZTopC.asan_sideC_stmt segs pc ph -> has_model (mkImage segs pc ph) target_alloc_limit.
Proof.
  intros segs pc ph W en inp He Hi. pose proof (valid_input_either_of_valid_input _ Hi) as Hie.
  destruct (W (2 ^ 31) (Z.le_refl _) en inp He Hie) as [T E]. split; [| exact E].
  pose proof (EquivPAAnd2More.EquivPA.toP_valid segs pc ph en inp He) as H0. intros tr. rewrite (T tr).
  unfold ZTopCAndZTop.ZTopC.TAC, InstOrig.model.
  pose proof (fun e0 H => EquivPAAnd2More.EquivPA.equiv_PP_D (2 ^ 31) (Z.le_refl _) ZTopCAndZTop.ZTopC.D0
    (fun _ => true) PlainImg.PREAD_STAGE 0 (EquivPAAnd2More.EquivPA.toP en) e0 inp H0 H Hie tr) as G. split.
  - intros H. exists (EquivPAAnd2More.EquivPA.toP en). split; [exact H0 | exact (proj1 (G _ H0) H)].
  - intros (e0 & He0 & H). exact (proj2 (G e0 He0) H).
Qed.

(** ** The six programs have the model *)

Lemma plain_model : has_model Images.plain source_alloc_limit.
Proof.
  rewrite PlainModel.plain_is.
  exact (has_model_of_walk _ _ _ _ ModelGame.small_plain PlainWalkToday.plain_walk_today).
Qed.
Lemma orig_plain_model : has_model Images.plain_original source_alloc_limit.
Proof.
  rewrite InstOrig.orig_plain_is.
  exact (has_model_of_walk _ _ _ _ InstOrig.small_orig_plain OrigPlainWalk.orig_plain_walk).
Qed.

Lemma asan_is : Images.asan = mkImage AsanImg.asegs AsanImg.a_init_pc AsanImg.a_phdrs.
Proof. reflexivity. Qed.
Lemma asan_ubsan_is : Images.asan_ubsan = mkImage BothImg.bsegs BothImg.b_init_pc BothImg.b_phdrs.
Proof. reflexivity. Qed.
Lemma asan_model : has_model Images.asan target_alloc_limit.
Proof.
  rewrite asan_is. apply has_model_of_side.
  exact (AsanSide.asan_sideC PlainWalkToday.plain_walk_today _ AsanWalk.asan_implC_u1).
Qed.
Lemma asan_ubsan_model : has_model Images.asan_ubsan target_alloc_limit.
Proof.
  rewrite asan_ubsan_is. apply has_model_of_side.
  exact (BothSide.both_sideC PlainWalkToday.plain_walk_today _ BothWalk.both_implC_u1).
Qed.

(** The plain program without the patch starts on every input. *)
Lemma orig_plain_brk : image_brk_satisfiable (img_segments Images.plain_original) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma orig_asan_model : has_model Images.asan_original target_alloc_limit.
Proof. exact (has_model_of_base _ _ orig_plain_model orig_plain_brk InstOrigAsanCa.base_orig_asan). Qed.
Lemma orig_asan_ubsan_model : has_model Images.asan_ubsan_original target_alloc_limit.
Proof. exact (has_model_of_base _ _ orig_plain_model orig_plain_brk InstOrigAsanUbsanCa.base_orig_asan_ubsan). Qed.

(** ** The two theorems *)

Theorem asan_cb_sound_holds : Statements.asan_cb_sound.
Proof.
  unfold Statements.asan_cb_sound. rewrite ClsTops.cls_b_asan_is.
  exact (cb_sound_of_models _ _ _ _ _ orig_plain_model plain_model orig_asan_model asan_model ClsTops.cls_walk).
Qed.
Theorem asan_ubsan_cb_sound_holds : Statements.asan_ubsan_cb_sound.
Proof.
  unfold Statements.asan_ubsan_cb_sound. rewrite ClsTops.cls_b_asan_ubsan_is.
  exact (cb_sound_of_models _ _ _ _ _ orig_plain_model plain_model orig_asan_ubsan_model asan_ubsan_model
           ClsTops.cls_walk).
Qed.
