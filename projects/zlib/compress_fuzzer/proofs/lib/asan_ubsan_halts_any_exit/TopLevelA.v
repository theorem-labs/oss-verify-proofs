(* SPDX-License-Identifier: MIT *)
(** * TopLevelA — the source side and the target side of the ASan-family statements, at memory forced-only

    forced-only port (text; replaces the replay-encoded original): every run below is the filtered run
    [Run.run_scfg alloc_forced_cfg].  The source side is the itree of [TopLevel.run_of_tree] (which reads that
    run); the target side is a realization [SpinAlg.srealizes], whose node relation [ShapeAlg.node_ok] reads the
    filtered step.  The statements keep their names and their hypotheses; their conclusions read the filtered
    run ([strong_universal_error_free_T_scfg] / [_scfg_budgets] at [alloc_forced_cfg]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Frame Exec ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import TopLevel Obligations ProofBase.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prog ModelInv Canon ProgDetIface ProgDet.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require TargetSafeR.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg SpinAlg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Src_zlib_compress_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module SrcPA := Src_zlib_compress_fuzzer_repro.
Import ListNotations.
Open Scope Z_scope.

Theorem P_canon_lim : forall lim, TargetSafeR.NoCkFail ->
  impl_P_stmt ->
  prog_no_enomem_stmt psegs pstage SrcPA.M.init_pc SrcPA.M.phdrs lim ->
  forall en inp,
    valid_entry (mkImage psegs SrcPA.M.init_pc SrcPA.M.phdrs) en inp -> valid_input inp ->
    trace_equiv (bh_traces (run_scfg alloc_forced_cfg (mkImage psegs SrcPA.M.init_pc SrcPA.M.phdrs) lim en inp))
                (canonT (argv_Z (in_argv inp)) (in_fs inp))
    /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage psegs SrcPA.M.init_pc SrcPA.M.phdrs) lim en inp).
Proof.
  intros lim NoCk HP Hne en inp He Hi.
  pose proof (valid_input_either_of_valid_input _ Hi) as Hie.
  destruct (prog_model_ok_run NoCk psegs pstage SrcPA.M.init_pc SrcPA.M.phdrs lim en inp segs_ok_psegs Hne He Hie)
    as [Hl Hs].
  destruct (run_of_tree psegs SrcPA.M.init_pc SrcPA.M.phdrs lim
              (the_prog psegs pstage inp en) (epost the_post) en inp
              (valid_input_either_channel_reader _ Hie) (HP en inp He Hi) Hl Hs)
    as (Htr & Herr & _).
  split; [| exact Herr].
  intros tr. rewrite (Htr tr).
  exact (prog_det_gen NoCk psegs pstage SrcPA.M.init_pc SrcPA.M.phdrs lim segs_ok_psegs Hne en inp He Hie tr).
Qed.

Theorem P_canon : TargetSafeR.NoCkFail ->
  impl_P_stmt ->
  prog_no_enomem_stmt psegs pstage SrcPA.M.init_pc SrcPA.M.phdrs source_alloc_limit ->
  forall en inp,
    valid_entry (mkImage psegs SrcPA.M.init_pc SrcPA.M.phdrs) en inp -> valid_input inp ->
    trace_equiv (bh_traces (run_scfg alloc_forced_cfg (mkImage psegs SrcPA.M.init_pc SrcPA.M.phdrs) source_alloc_limit en inp))
                (canonT (argv_Z (in_argv inp)) (in_fs inp))
    /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage psegs SrcPA.M.init_pc SrcPA.M.phdrs) source_alloc_limit en inp).
Proof. exact (P_canon_lim source_alloc_limit). Qed.

Section TargetSide.
Variables (tsegs : list Segment) (tpc : N) (tph : PhdrInfo).

Definition S3s_stmt : Prop :=
  forall en inp,
    valid_entry (mkImage tsegs tpc tph) en inp -> valid_input inp ->
    srealizes (run_segments tsegs inp (en_sp en) (en_mmap_base en))
              (init_config (run_segments tsegs inp (en_sp en) (en_mmap_base en)) tpc tph
                           (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) target_alloc_limit inp)
              (canonT (argv_Z (in_argv inp)) (in_fs inp)).

Theorem T_canon : S3s_stmt ->
  forall en inp,
    valid_entry (mkImage tsegs tpc tph) en inp -> valid_input inp ->
    trace_equiv (bh_traces (run_scfg alloc_forced_cfg (mkImage tsegs tpc tph) target_alloc_limit en inp))
                (canonT (argv_Z (in_argv inp)) (in_fs inp))
    /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage tsegs tpc tph) target_alloc_limit en inp).
Proof.
  intros HS en inp He Hi. pose proof (HS en inp He Hi) as Hr.
  destruct en as [sp brk mb rnd]. cbn [run_scfg bh_traces bh_errors en_sp en_brk en_mmap_base en_draw] in *.
  split.
  - intros tr. exact (srealizes_obs_iff _ _ _ Hr tr).
  - exact (srealizes_no_error _ _ _ Hr).
Qed.

Theorem error_free_of_S3s : TargetSafeR.NoCkFail ->
  impl_P_stmt ->
  prog_no_enomem_stmt psegs pstage SrcPA.M.init_pc SrcPA.M.phdrs source_alloc_limit ->
  S3s_stmt ->
  strong_universal_error_free_T_scfg alloc_forced_cfg
    (mkImage SrcPA.M.loaded_segments SrcPA.M.init_pc SrcPA.M.phdrs)
    (mkImage tsegs tpc tph).
Proof.
  intros NoCk HP Hne HS enS enT inp HeS HeT Hi.
  destruct (P_canon_lim source_alloc_limit NoCk HP Hne enS inp HeS Hi) as [HtrP HerrP].
  destruct (T_canon HS enT inp HeT Hi) as [HtrT HerrT].
  split; [exact HerrP|]. split; [exact HerrT|].
  intros tr. rewrite (HtrP tr). symmetry. exact (HtrT tr).
Qed.

Theorem error_free_of_S3s_budgets : TargetSafeR.NoCkFail ->
  impl_P_stmt ->
  prog_no_enomem_stmt psegs pstage SrcPA.M.init_pc SrcPA.M.phdrs SanitizerBudgets.lim_source ->
  S3s_stmt ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg SanitizerBudgets.lim_source SanitizerBudgets.lim_target
    (mkImage SrcPA.M.loaded_segments SrcPA.M.init_pc SrcPA.M.phdrs)
    (mkImage tsegs tpc tph).
Proof.
  intros NoCk HP Hne HS enS enT inp HeS HeT Hi _.
  destruct (P_canon_lim SanitizerBudgets.lim_source NoCk HP Hne enS inp HeS Hi) as [HtrP HerrP].
  destruct (T_canon HS enT inp HeT Hi) as [HtrT HerrT].
  split; [exact HerrP|]. split; [exact HerrT|].
  intros tr. rewrite (HtrP tr). symmetry. exact (HtrT tr).
Qed.

End TargetSide.
