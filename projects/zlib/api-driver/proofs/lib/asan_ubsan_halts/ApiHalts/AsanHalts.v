(* SPDX-License-Identifier: MIT *)
(** * Halts.AsanHalts: the skeleton of the api driver's ASan and ASan+UBSan halting statements

    [asan_halts] and [asan_ubsan_halts] are [halts_within_budget Budgets.Standard.lim_source Exits.any] of the ASan
    builds: every run on which the build itself is never refused memory for exceeding 16 GiB exits.  The ASan
    agreement proofs describe the ASan build's run by a tree at the limit the ASan run of an agreement statement
    starts with, [target_alloc_limit] (512 GiB): their model-level proof (D17b/DUA/MokA: [MOK_A], [ROOM_A]) needs
    [target_alloc_limit <= vm_limit], because the ASan allocator's worst case on this driver is about 18.6 GiB
    (quarantine, size-class carving), over 16 GiB.

    So an ASan halting row is two pieces:
    - [HALTS_HI]: the build halts at 512 GiB (the ASan agreement tree, run through the ASan tree library's halting
      theorem, the twin of [ITreeFO.impl_run_must_exit2_cfg] for              );
    - [LIMDOWN]: on a run never refused memory at 16 GiB, halting at 512 GiB gives halting at 16 GiB.  In the model
      the limit is read only by the backing-budget checks (lps Sys/Mm/Mmap.v; Sys/Kernel/Sys.v:373-378: getrlimit
      does not report it), so a run that is never refused at 16 GiB takes only steps the 512 GiB run also takes.

    [asan_halts_of_parts] composes them, for any image. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Section AsanHalts.
  Variable img : Image.
  Variables lo hi : Z.

  (** the build halts at the larger limit, in the memory-only forced configuration of the agreement trees *)
  Hypothesis HALTS_HI : forall en inp, valid_entry img en inp -> valid_input inp ->
    must_exit_in_scfg alloc_forced_cfg AnyExit.codes img hi en inp.

  (** lowering the limit on a run that the lower limit never refuses *)
  Hypothesis LIMDOWN : forall en inp, valid_entry img en inp -> valid_input inp ->
    ~ run_scfg_budget_refused forced_only_cfg img lo en inp ->
    must_exit_in_scfg forced_only_cfg AnyExit.codes img hi en inp ->
    must_exit_in_scfg forced_only_cfg AnyExit.codes img lo en inp.

  Theorem asan_halts_of_parts : halts_allowed_T_scfg_budgets forced_only_cfg lo AnyExit.codes img.
  Proof.
    intros en inp Hve Hvi Hbud.
    apply (LIMDOWN en inp Hve Hvi Hbud).
    apply (must_exit_in_scfg_mono forced_only_cfg alloc_forced_cfg _ _ _ _ _
             (forced_only_cfg_least _) (run_decided_classic _ _ _ _ _)).
    exact (HALTS_HI en inp Hve Hvi).
  Qed.
End AsanHalts.

(** At the statements' limits. *)
Corollary asan_halts_16_of_parts : forall img,
  (forall en inp, valid_entry img en inp -> valid_input inp ->
     must_exit_in_scfg alloc_forced_cfg AnyExit.codes img target_alloc_limit en inp) ->
  (forall en inp, valid_entry img en inp -> valid_input inp ->
     ~ run_scfg_budget_refused forced_only_cfg img ShippedBudgets.lim_source en inp ->
     must_exit_in_scfg forced_only_cfg AnyExit.codes img target_alloc_limit en inp ->
     must_exit_in_scfg forced_only_cfg AnyExit.codes img ShippedBudgets.lim_source en inp) ->
  halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes img.
Proof. intros img H1 H2. exact (asan_halts_of_parts img _ _ H1 H2). Qed.
