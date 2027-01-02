(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Exec ITree Nodes ITreeFO RegsEquivFO.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ProgD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZTopDsl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Lemma hat_nexit_any : forall n mo1 code mo2, nexit n mo1 code mo2 -> In code AnyExit.codes.
Proof.
  intros n mo1 code mo2 H. destruct n; cbn [nexit] in H; try contradiction.
  destruct H as [-> _]. apply any_exit_covers.
Qed.

 
Lemma hat_must_exit_of_tree : forall {R : Type} segs pc ph lim (t : itree node R) (Q : R -> machine_state -> Prop) en inp,
  valid_entry (mkImage segs pc ph) en inp ->
  in_va_size inp = Sv48 -> in_channel_reader inp = true -> valid_image inp ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep nsafe t (mo0 segs lim en inp) ->
  must_exit_in_scfg forced_only_cfg AnyExit.codes (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp Hve Hsv48 Hrdr Hvim Himpl Hleaves Hsafe.
  pose proof (mo0_minv segs pc ph lim en inp Hve Hsv48 Hrdr Hvim) as Hminv.
  apply (must_exit_in_scfg_mono forced_only_cfg alloc_forced_cfg _ _ _ _ _
           (forced_only_cfg_least _) (run_decided_classic _ _ _ _ _)).
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) (en_sp en) (en_mmap_base en)) t Q
                (ms0 segs pc ph en inp) (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'.
  destruct en as [sp brk mb rnd]. cbn [en_sp en_mmap_base en_draw en_brk] in *.
  set (V := vdso_segments (in_kernel inp) sp mb) in *.
  cbn [must_exit_in_scfg].
  assert (Hc : init_config (run_segments segs inp sp mb) pc ph sp brk mb rnd lim inp
               = mkCfg (init_machine_state (segs ++ V) pc ph sp mb rnd inp) (mo0 segs lim (mkEntry sp brk mb rnd) inp)).
  { unfold mo0. cbn [en_sp en_mmap_base en_draw en_brk].
    rewrite <- (run_segments_reserved segs inp sp mb). reflexivity. }
  assert (Hv : run_segments segs inp sp mb = segs ++ V) by reflexivity.
  rewrite Hc, Hv.
  apply must_exit_in_at_cfg_init_ms.
  exact (impl_run_must_exit2_cfg alloc_forced_cfg node (segs ++ V) (at_node (segs ++ V)) nstep nexit minv nsafe
           (nodes_sound_fo (segs ++ V)) AnyExit.codes t _ _ _ Himpl' Hleaves (mo0_not_halted _ _ _ _) Hminv Hsafe
           hat_nexit_any).
Qed.

Section HaltsAny.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.

  

  Theorem halts_any_exit_of_halves : forall (segs : list Segment) (pc : N) (ph : PhdrInfo) (rs : Z) (lim : Z),
    (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input_either inp ->
       impl segs (at_node segs) (ProgD.progDsl zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd segs rs inp en)
         (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 segs pc ph en inp)) ->
    ZTopDsl.model_okD_stmt zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd segs pc ph rs ->
    2^31 <= lim ->
    halts_allowed_T_scfg_budgets forced_only_cfg lim AnyExit.codes (mkImage segs pc ph).
  Proof.
    intros segs pc ph rs lim IMPL MOK Hlim en inp Hve Hvi _.
    assert (Hvie : valid_input_either inp) by exact (valid_input_either_of_valid_input _ Hvi).
    destruct (MOK lim en inp Hlim Hve Hvie) as [Hl Hs].
    exact (hat_must_exit_of_tree segs pc ph lim _ _ en inp Hve (valid_input_either_va_size _ Hvie)
             (valid_input_either_reader _ Hvie) (valid_input_either_image _ Hvie) (IMPL en inp Hve Hvie) Hl Hs).
  Qed.
End HaltsAny.
