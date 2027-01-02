(* SPDX-License-Identifier: MIT *)
(** * ck/InstOrigAsanCb: the soundness of classifier B of the ASan build, proved

    Classifier B is about four programs: the plain and the ASan program, each with the zlib patch and without it.
    [InstOrig.cb_sound_of_models] gives the statement when all four have the traces of [InstOrig.model] and reach no
    error ([InstOrig.has_model]), because the classifier program accepts every input ([ClsTops.cls_walk]).  Where the
    four programs have it from:
    - the two plain programs from their walks ([ck/PlainWalkToday], [ck/OrigPlainWalk]);
    - the ASan program with the patch from its walk and the plain one ([AsanMain.asan_sideC]);
    - the ASan program without the patch from the older library beside this one, which proves that it agrees with the
      plain program without the patch ([InstOrigAsanCa.base_orig_asan]).

    This file declares no axiom and no parameter, and no proof is left open. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence FinInput Classifier.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType State Run.
From OSSVerify.Core Require Import Shapes ClassifierShapes.
From OSSVerify.zlib.zlib_uncompress3_fuzzer Require Statements Images.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require
  EquivPAAnd2More ImgFacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require
  ZTopCAndZTop AsanMain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AImg AMain_u2closed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require
  ModelGame PlainModel ClsTops PlainWalkToday OrigPlainWalk InstOrig InstOrigAsanCa.
Open Scope Z_scope.

(** The older library has files with most of these names too, so this library's are named in full. *)
Module PlainImg := PerFun.asan_agrees_alloc_forced_only.Plain.PImg.
Module AsanImg := PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Module AsanWalk := PerFun.asan_agrees_alloc_forced_only.AsanW.AMain_u2closed.
Module AsanSide := PerFun.asan_agrees_alloc_forced_only.AsanMain.
Module Facts := PerFun.asan_agrees_alloc_forced_only.Spec.ImgFacts.

(** ** The model from another program or from a walk *)

(** Through a program that has it and starts on every input, to one that agrees with it. *)
Lemma has_model_of_base : forall O X,
  InstOrig.has_model O source_alloc_limit -> image_brk_satisfiable (img_segments O) = true ->
  strong_universal_error_free_T_scfg alloc_forced_cfg O X -> InstOrig.has_model X target_alloc_limit.
Proof.
  intros O X HO Hb B en inp He Hi. destruct (image_brk_satisfiable_entry O inp Hi Hb) as [eo Heo].
  destruct (B eo en inp Heo He Hi) as (_ & E & T). split; [| exact E].
  intros tr. rewrite <- (T tr). exact (proj1 (HO eo inp Heo Hi) tr).
Qed.

(** From what the walk of the ASan program gives, for the least budget that it allows. *)
Lemma has_model_of_side : forall segs pc ph,
  ZTopCAndZTop.ZTopC.asan_sideC_stmt segs pc ph -> InstOrig.has_model (mkImage segs pc ph) target_alloc_limit.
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

(** ** The four programs have the model *)

Lemma plain_model : InstOrig.has_model Images.plain source_alloc_limit.
Proof.
  rewrite PlainModel.plain_is.
  exact (InstOrig.has_model_of_walk _ _ _ _ ModelGame.small_plain PlainWalkToday.plain_walk_today _ Facts.lim_p).
Qed.
Lemma orig_plain_model : InstOrig.has_model Images.plain_original source_alloc_limit.
Proof.
  rewrite InstOrig.orig_plain_is.
  exact (InstOrig.has_model_of_walk _ _ _ _ InstOrig.small_orig_plain OrigPlainWalk.orig_plain_walk _ Facts.lim_p).
Qed.

Lemma asan_is : Images.asan = mkImage AsanImg.asegs AsanImg.a_init_pc AsanImg.a_phdrs.
Proof. reflexivity. Qed.
Lemma asan_model : InstOrig.has_model Images.asan target_alloc_limit.
Proof.
  rewrite asan_is. apply has_model_of_side.
  exact (AsanSide.asan_sideC PlainWalkToday.plain_walk_today _ AsanWalk.asan_implC_u3).
Qed.

(** The plain program without the patch starts on every input. *)
Lemma orig_plain_brk : image_brk_satisfiable (img_segments Images.plain_original) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma orig_asan_model : InstOrig.has_model Images.asan_original target_alloc_limit.
Proof. exact (has_model_of_base _ _ orig_plain_model orig_plain_brk InstOrigAsanCa.base_orig_asan). Qed.

(** ** The theorem *)

Theorem asan_cb_sound_holds : Statements.asan_cb_sound.
Proof.
  unfold Statements.asan_cb_sound. rewrite ClsTops.cls_b_asan_is.
  exact (InstOrig.cb_sound_of_models _ _ _ _ _ orig_plain_model plain_model orig_asan_model asan_model
           ClsTops.cls_walk).
Qed.
