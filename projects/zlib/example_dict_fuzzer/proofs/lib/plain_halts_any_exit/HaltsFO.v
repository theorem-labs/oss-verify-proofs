(* SPDX-License-Identifier: MIT *)
(** * HaltsFO — example_dict_fuzzer plain halts over the filtered run (twin of the plain half of [Halts])

    [Halts.halts_plain] proved the may-fail statement over the lps patch-04 spec, from
    the tree facts of [Spec.ProgDet.prog_model_ok_run] and the no-refusal fact
    [Spec.ProgNoEnomem.prog_no_enomem_P] (every kernel-placed [mmap] and every [mprotect] the program
    makes answers without an errno).  On the unpatched spec that may-fail statement is false: a refused
    allocation inside [deflateInit2] makes [test_dict_deflate] return before it sets [compr], and the
    harness then frees an uninitialised pointer.  Since the port the node relation is the FILTERED one
    ([Nodes.nstep] drops a refusal beside a grant, [Nodes.nodes_sound_fo]), the no-refusal fact holds
    again (a -ENOMEM survives the filter only when it is forced, and [Spec.Unforced] shows it never is
    at zlib's sizes), and the same tree facts give the forced-only core directly through
    [MustExitTreeFO.tree_at_must_exit_in_cfg], with no budget premise ([FOCore.halts_core]).  The UBSan
    build is not part of this file, so its cone stays out of the build. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import PropExec MState Frame Exec ITree Nodes RegsEquiv Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import MustExitTree.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Lib Require Import ITreeFO RegsEquivFO MustExitTreeFO.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit Require Import TopLevel Obligations.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require Import Prog ModelInv ProgDet.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Spec Require ProgDetIface ProgNoEnomem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Src_zlib_example_dict_fuzzer_repro.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.P Require Rnd Zlib_iface Zlib_closed Impl_closed.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

(** Every exit node exits with an allowed status and is not killed. *)
Lemma nodes_exits_ok : forall segs, @exits_ok node (at_node segs) nexit minv nsafe AnyExit.codes.
Proof.
  intros segs n ms mo code mo' _ Hh _ _ Hex.
  destruct n; cbn [nexit] in Hex; try contradiction.
  destruct Hex as [-> ->]. split; [apply any_exit_covers_masked_status| apply m_killed_with_halted].
Qed.

(** A node tree's three facts give [must_exit_in_scfg] at the forced-only configuration. *)
Theorem must_exit_in_scfg_of_tree : forall {R : Type} segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) en inp,
  in_channel_reader inp = true ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep nsafe t (mo0 segs lim en inp) ->
  must_exit_in_scfg alloc_forced_cfg AnyExit.codes (mkImage segs pc ph) lim en inp.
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
           (at_node (segs ++ vdso_segments (in_kernel inp) sp mb)) nstep nexit minv nsafe
           (nodes_sound_fo (segs ++ vdso_segments (in_kernel inp) sp mb)) AnyExit.codes
           (nodes_exits_ok (segs ++ vdso_segments (in_kernel inp) sp mb)) _ t _ _ _
           (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ Hrdr) Hsafe))))).
Qed.

(** The forced-only core of a build from its program-tree refinement and the no-refusal fact. *)
Theorem halts_core_of_impl : forall segs rstage pc ph,
  segs_ok segs ->
  (forall en inp, valid_entry (mkImage segs pc ph) en inp -> valid_input inp ->
     impl segs (at_node segs) (the_prog segs rstage inp en) (epost the_post) (ms0 segs pc ph en inp)) ->
  ProgDetIface.prog_no_enomem_stmt segs rstage pc ph source_alloc_limit ->
  halts_core alloc_forced_cfg source_alloc_limit AnyExit.codes (mkImage segs pc ph).
Proof.
  intros segs rstage pc ph Hsegs Himpl Hne en inp He Hi.
  destruct (prog_model_ok_run segs rstage pc ph source_alloc_limit en inp Hsegs Hne He
              (valid_input_either_of_valid_input _ Hi)) as [Hl Hs].
  exact (must_exit_in_scfg_of_tree segs pc ph source_alloc_limit (the_prog segs rstage inp en) (epost the_post)
           en inp (valid_input_channel_reader _ Hi) (Himpl en inp He Hi) Hl Hs).
Qed.

(** The plain build: halting under memory forced-only, no budget premise. *)
Theorem halts_plain_core :
  halts_core alloc_forced_cfg source_alloc_limit AnyExit.codes
    (mkImage Src_zlib_example_dict_fuzzer_repro.M.loaded_segments Src_zlib_example_dict_fuzzer_repro.M.init_pc
             Src_zlib_example_dict_fuzzer_repro.M.phdrs).
Proof.
  exact (halts_core_of_impl psegs pstage _ _ segs_ok_psegs
           (P.Impl_closed.impl_P_of_zlib (fun CE => @P.Zlib_closed.zR CE) P.Zlib_closed.zlib_closed_all)
           ProgNoEnomem.prog_no_enomem_P).
Qed.
