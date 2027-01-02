(* SPDX-License-Identifier: MIT *)
(** * HaltsUbsanOkr: the UBSan build halts with status 0 or 2

    Main's [ubsan_halts_any_exit] library gives halting with any status at the source budget
    ([FO.Thm_halts_ubsan_fo.halts_ubsan_core_af]).  Main's [ubsan_agrees_alloc_forced_only] library equates the
    UBSan run's observable traces with its canonical trace set at the target budget ([AgreeW.R52U.side_tgt]);
    [u_canon_src] below makes the same equation at the source budget from the same general facts (its tree, the
    general [prog_model_ok] and [prog_det_gen], no ENOMEM by [prog_no_enomem_any]).  Every canonical trace exits
    0 or 2, so [MustExitNarrowU.must_exit_in_scfg_narrow] narrows the exit set. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_example_large_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_halts_any_exit.FO Require Thm_halts_ubsan_fo.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.FO Require FOCore.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Canon Prog ModelInv ProgDet ProgNoEnomem Unforced.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require TopLevel Obligations.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ITree Image Stage.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Impl_closed Zlib_closed.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Tgt_example_large_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require CanonExit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_halts Require Import MustExitNarrowU.
Import ListNotations.
Open Scope Z_scope.

Lemma ua_evws_writes : forall cs e, In e (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.evws cs) -> exists f b, e = WriteEv f b.
Proof.
  induction cs as [| c cs IH]; intros e H.
  - destruct H.
  - assert (Hw : forall e', In e' (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.evw (fst c) (snd c)) -> exists f b, e' = WriteEv f b).
    { intros e' He'. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.evw in He'. apply in_map_iff in He'.
      destruct He' as [x [Hx _]]. subst e'. eexists. eexists. reflexivity. }
    destruct cs as [| c' cs'].
    + exact (Hw e H).
    + change (In e (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.evw (fst c) (snd c) ++ OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.evws (c' :: cs'))) in H.
      apply in_app_or in H. destruct H as [H | H]; [exact (Hw e H) | exact (IH e H)].
Qed.

Lemma ua_ct_events_cases : forall fs ct e, In e (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ct_events fs ct) ->
  (exists f b, e = WriteEv f b) \/ e = ExitEv (Z_to_bv 64 (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ct_code ct)) fs.
Proof.
  intros fs ct e H. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ct_events in H. apply in_app_or in H.
  destruct H as [H | [H | []]].
  - left. exact (ua_evws_writes _ _ H).
  - right. symmetry. exact H.
Qed.

Lemma ua_ctrace_of_code : forall argv fs ok,
  OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ct_code (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ctrace_of argv fs ok) = 0
  \/ OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ct_code (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ctrace_of argv fs ok) = 2.
Proof.
  intros argv fs ok. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ctrace_of, OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.file_trace. cbv beta zeta.
  do 12 (try (match goal with
              | |- context [match ?x with _ => _ end] => destruct x
              end; cbn [OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.mkCT])).
  all: cbn; first [left; reflexivity | right; reflexivity].
Qed.

Lemma ua_canonT_exits_okr : forall argv fs tr code f,
  OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.canonT argv fs tr -> In (ExitEv code f) tr -> In code OSSVerify.Core.Shapes.Exits.ok_or_refused.
Proof.
  intros argv fs tr code f Htr Hex. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.canonT in Htr. destruct Htr as [ct [Hin Hp]].
  pose proof (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.CanonExit.is_prefix_In tr _ (ExitEv code f) Hp Hex) as Hev.
  destruct (ua_ct_events_cases fs ct (ExitEv code f) Hev) as [[f' [b Heq]] | Heq]; [discriminate Heq |].
  injection Heq as Hc Hf. subst code.
  assert (Hcode : OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ct_code ct = 0 \/ OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.ct_code ct = 2).
  { unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.canon_traces in Hin. cbn [In] in Hin.
    destruct Hin as [Hct | [Hct | []]]; subst ct; apply ua_ctrace_of_code. }
  unfold OSSVerify.Core.Shapes.Exits.ok_or_refused.
  destruct Hcode as [Hz | Hz]; rewrite Hz; cbn [In]; [left | right; left]; reflexivity.
Qed.

Lemma u_noenomem_src :
  OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Unforced.KLIM + OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Unforced.SMALLREQ <= source_alloc_limit.
Proof. unfold OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Unforced.KLIM, OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Unforced.SMALLREQ, source_alloc_limit; lia. Qed.

Lemma u_canon_src : forall en inp,
  valid_entry (mkImage OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Image.usegs OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.init_pc
                       OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.phdrs) en inp ->
  valid_input inp ->
  trace_equiv (bh_traces (run_scfg OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.FO.FOCore.alloc_forced_cfg
                 (mkImage OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Image.usegs OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.init_pc
                          OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.phdrs) source_alloc_limit en inp))
              (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Canon.canonT (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Prog.argv_Z (in_argv inp)) (in_fs inp)).
Proof.
  intros en inp Hv Hvi.
  pose proof (valid_input_channel_reader inp Hvi) as Hrdr.
  pose proof (valid_input_either_of_valid_input inp Hvi) as Hve.
  pose proof (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.U.Impl_closed.impl_U_of_zlib (fun CE => @OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.U.Zlib_closed.zR CE) OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.U.Zlib_closed.zlib_closed_all
                en inp Hv Hvi) as Hi.
  destruct (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ModelInv.prog_model_ok (CE__ := OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Obligations.run_ceiling en)
              OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Image.usegs OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Stage.ustage OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.init_pc
              OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.phdrs source_alloc_limit en inp
              OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ModelInv.segs_ok_usegs Hv Hve
              (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDet.run_ceiling_eq _ _ _ _ _ (valid_input_va_size _ Hvi) Hv)) as [Hl Hs].
  destruct (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.TopLevel.run_of_tree OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Image.usegs OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.init_pc
              OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.phdrs source_alloc_limit
              (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Obligations.the_prog OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Image.usegs OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Stage.ustage inp en)
              (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ITree.epost OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Obligations.the_post)
              en inp Hrdr Hi Hl Hs) as (Htr & _ & _).
  pose proof (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgDet.prog_det_gen OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Image.usegs OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Stage.ustage
                OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.init_pc OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World.Tgt_example_large_fuzzer_ubsan.M.phdrs
                source_alloc_limit OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ModelInv.segs_ok_usegs
                (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ProgNoEnomem.prog_no_enomem_any _ _ _ _ _ OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.ModelInv.segs_ok_usegs u_noenomem_src)
                en inp Hv Hve) as Hd.
  intro tr. split; intro H.
  - exact (proj1 (Hd tr) (proj1 (Htr tr) H)).
  - exact (proj2 (Htr tr) (proj2 (Hd tr) H)).
Qed.

Theorem halts_ubsan_okr_core :
  halts_core alloc_forced_cfg source_alloc_limit OSSVerify.Core.Shapes.Exits.ok_or_refused OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_halts_any_exit.FO.Thm_halts_ubsan_fo.img.
Proof.
  intros en inp He Hi.
  apply (must_exit_in_scfg_narrow _ AnyExit.codes).
  - exact (OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_halts_any_exit.FO.Thm_halts_ubsan_fo.halts_ubsan_core_af en inp He Hi).
  - intros tr code fs Htr.
    pose proof (proj1 (u_canon_src en inp He Hi (tr ++ [ExitEv code fs])) Htr) as Hc.
    exact (ua_canonT_exits_okr _ _ _ code fs Hc
             (in_or_app tr [ExitEv code fs] (ExitEv code fs) (or_intror (or_introl eq_refl)))).
Qed.

Theorem halts_ubsan_okr_forced_only :
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source OSSVerify.Core.Shapes.Exits.ok_or_refused OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_halts_any_exit.FO.Thm_halts_ubsan_fo.img.
Proof.
  apply halts_allowed_T_scfg_budgets_of_core.
  exact (halts_core_mono forced_only_cfg alloc_forced_cfg _ _ _ (forced_only_cfg_least _) halts_ubsan_okr_core).
Qed.
