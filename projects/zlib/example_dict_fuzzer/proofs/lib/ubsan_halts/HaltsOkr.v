(* SPDX-License-Identifier: MIT *)
(** * HaltsOkr — example_dict_fuzzer halts with status 0 or 2 ([HaltsFO] with an exit set)

    [HaltsFO] proves the forced-only halting core of a build with any exit status.  Here the same walk is
    taken under the node predicate [ExitsIn.nsafe_in okr_code]: the program tree is safe for it because it is
    safe for [Nodes.nsafe] ([Spec.ProgDet.prog_model_ok_run]) and every exit node it holds exits with 0 or 2
    ([ProgExits.prog_exits_okr]), and under it every exit is in [okr_codes] ([ExitsIn.exits_ok_okr]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.PropExec
  asan_agrees_alloc_forced_only.Lib.MState asan_agrees_alloc_forced_only.Lib.Frame
  asan_agrees_alloc_forced_only.Lib.Exec asan_agrees_alloc_forced_only.Lib.ITree asan_agrees_alloc_forced_only.Lib.Nodes
  asan_agrees_alloc_forced_only.Lib.RegsEquiv asan_agrees_alloc_forced_only.Lib.Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import plain_halts_any_exit.Lib.MustExitTree.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.ITreeFO
  asan_agrees_alloc_forced_only.Lib.RegsEquivFO plain_halts_any_exit.Lib.MustExitTreeFO.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.TopLevel
  asan_agrees_alloc_forced_only.Obligations.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prog ModelInv
  ProgDet.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require ProgDetIface ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit Require Import HaltsFO.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import plain_halts.ExitsIn ubsan_halts.ProgExits.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Lemma the_prog_exits_okr : forall segs rstage inp en, texits_in okr_code (the_prog segs rstage inp en).
Proof. intros segs rstage inp en. unfold the_prog. apply prog_exits_okr. Qed.

(** A node tree's three facts, its safety under [nsafe_in okr_code] included, give [must_exit_in_scfg] at the
    forced-only configuration with the exit set [okr_codes]: [HaltsFO.must_exit_in_scfg_of_tree] line for line. *)
Theorem must_exit_in_scfg_of_tree_okr : forall {R : Type} segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) en inp,
  in_channel_reader inp = true ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep (nsafe_in okr_code) t (mo0 segs lim en inp) ->
  must_exit_in_scfg alloc_forced_cfg okr_codes (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp Hrdr Himpl Hleaves Hsafe.
  destruct en as [sp brk mb rnd]. cbn [must_exit_in_scfg]. cbv zeta.
  pose proof (init_config_run_eq segs pc ph lim (mkEntry sp brk mb rnd) inp) as EC.
  cbn [en_sp en_brk en_mmap_base en_draw] in EC. rewrite EC. clear EC.
  unfold run_segments.
  apply must_exit_in_at_cfg_init_ms.
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) sp mb) t Q (ms0 segs pc ph (mkEntry sp brk mb rnd) inp)
                (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_mmap_base en_draw] in Himpl'.
  exact (tree_at_must_exit_in_cfg alloc_forced_cfg node (segs ++ vdso_segments (in_kernel inp) sp mb)
           (at_node (segs ++ vdso_segments (in_kernel inp) sp mb)) nstep nexit minv (nsafe_in okr_code)
           (node_sound_cfg_in alloc_forced_cfg (segs ++ vdso_segments (in_kernel inp) sp mb) okr_code
              (nodes_sound_fo (segs ++ vdso_segments (in_kernel inp) sp mb)))
           okr_codes (exits_ok_okr (segs ++ vdso_segments (in_kernel inp) sp mb)) _ t _ _ _
           (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ Hrdr) Hsafe))))).
Qed.

(** The forced-only core with the exit set [okr_codes], from the program-tree refinement and the no-refusal
    fact: [HaltsFO.halts_core_of_impl] with the exit fact of the program added. *)
Theorem halts_core_of_impl_okr : forall segs rstage pc ph,
  segs_ok segs ->
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
     impl segs (at_node segs) (the_prog segs rstage inp en) (epost the_post) (ms0 segs pc ph en inp)) ->
  ProgDetIface.prog_no_enomem_stmt segs rstage pc ph source_alloc_limit ->
  halts_core alloc_forced_cfg source_alloc_limit okr_codes (mkImage segs pc ph).
Proof.
  intros segs rstage pc ph Hsegs Himpl Hne en inp He Hi.
  destruct (prog_model_ok_run segs rstage pc ph source_alloc_limit en inp Hsegs Hne He
              (valid_input_either_of_valid_input _ Hi)) as [Hl Hs].
  exact (must_exit_in_scfg_of_tree_okr segs pc ph source_alloc_limit (the_prog segs rstage inp en) (epost the_post)
           en inp (valid_input_channel_reader _ Hi) (Himpl en inp He Hi) Hl
           (tsafe_in okr_code _ _ Hs (the_prog_exits_okr segs rstage inp en))).
Qed.
