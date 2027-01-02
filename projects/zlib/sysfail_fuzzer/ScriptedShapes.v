(** * zlib / sysfail_fuzzer: the halting shapes of a scripted driver, split at
    the counting bit

    A SCRIPTED driver is one whose input is a script of library calls.  It
    ends with 3 when a check its script states fails, and in the driver's
    counting mode (bit 15 of the little-endian config word) it exits with
    an allocation count, capped at 251, in place of the run's own status.
    So its halts statements are split at that bit:
    [halts_within_budget_not_counting] covers the inputs that do not ask for
    counting mode, with the statuses [Exits.ok_refused_or_check_failed];
    [halts_within_budget_counting] covers those that do, with the statuses
    [Exits.count_status].  Each shape is [halts_within_budget] of
    OSSVerify.Core.Shapes with one more premise, on the input only
    ([~ counting_requested inp] or [counting_requested inp]), and that
    premise is built from lps definitions only.  Every input either asks for
    counting mode or does not, so the two shapes together cover every input
    that [halts_within_budget] covers.  lps has no definition either shape
    equals, so neither has an [_is_lps] lemma.

    Nothing in this file is assumed: it declares no axiom or parameter and
    leaves no proof unfinished. *)

From Stdlib Require Import ZArith QArith List.
From stdpp.bitvector Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase MemImageType StackLayout State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import
  Equivalence MustExit HaltsAllowed FinInput Classifier Measure.
From LinuxProcessSemantics.LinuxProcessSem Require Fs.
From OSSVerify.Core Require Import Images.
Import ListNotations.

(** Sets of allowed exit statuses of a scripted driver. *)
Module Exits.
  (** 0, 2 or 3: the statuses of a scripted driver outside the driver's
      counting mode.  0: the script ran, and every check it states passed
      or it states none.  2: the driver refused the input file, or ran out
      of memory, before or instead of running the script.  3: the script
      ran, and a check it states failed; a check the script writes
      malformed, and one the script's step budget kept from running, count
      as failed.  A check is part of the INPUT: it says what value the
      script expects, and a script can expect a wrong value, so a run of a
      correct library can end with 3, and 3 alone is no finding against the
      library.  A script that states no check never ends with 3.  An abort
      (a failed assert(), a sanitizer report) is not an exit at all, and a
      library that calls exit() itself ends the process with ITS status,
      which can be outside this set.  In counting mode the status is an
      allocation count instead, so the statements that use this set leave
      counting mode out ([counting_requested]). *)
  Definition ok_refused_or_check_failed : list word :=
    [Z_to_bv 64 0; Z_to_bv 64 2; Z_to_bv 64 3].
  (** 0 to 251: the statuses of a run in the driver's COUNTING MODE.  There
      the driver exits with the count its adapter reports, capped at 251, or
      with 2 when it refuses the input, which is inside the range.  A
      statement with this set says only that the run ends by exit with one
      of these statuses.  It does NOT say that the status equals the number
      of allocations the run made: this library does not model that count. *)
  Definition count_status : list word :=
    map (fun n => Z_to_bv 64 (Z.of_nat n)) (seq 0 252).
End Exits.

(** [counting_requested inp]: the input asks the driver for COUNTING MODE
    (OSSVerify.Core.Driver describes the input format).  It holds exactly
    when all three of these hold:
    - argv is two strings, so the driver goes on to read the file the
      second one names;
    - that name reaches a regular file, looked up from the working
      directory and through links as the driver's read-only open looks it
      up ([Fs.resolve] with [Fs.WalkFull true false], which is the walk
      lps's openat makes for O_RDONLY, [Sys.Fs.Open.open_walk_mode]);
    - that file, in the image the run is launched over ([in_fs]), has at
      least 2 bytes, and bit 7 of its second byte is set.  That bit is bit
      15 of the little-endian config word, the counting bit.
    lps models no permission bits (a refused open is an injected failure,
    and [Env.forced_only] injects none), so a regular file that the walk
    reaches is one the driver can open.

    So an input does NOT ask for counting mode when argv has any other
    length, when the name reaches no regular file (nothing, a folder, a
    link that leads nowhere or loops), when the file has 0 or 1 bytes, and
    when bit 7 of its second byte is clear.  On the first three the driver
    exits with status 2 before it reads the bit; on the last it runs in its
    ordinary mode.  A file of 2 to 5 bytes with the bit set counts as asking
    for counting mode, although the driver refuses it (it is shorter than
    the header). *)
Definition counting_requested (inp : ProcInput) : Prop :=
  match in_argv inp with
  | [_; name] =>
      match Fs.resolve (Fs.WalkFull true false) (in_fs inp) (in_cwd inp) name with
      | (Fs.RFound _ (Fs.EFile i), _, _) =>
          match Fs.fs_ino_data (in_fs inp) i with
          | _ :: b1 :: _ => Z.testbit (bv_unsigned b1) 7 = true
          | _ => False
          end
      | _ => False
      end
  | _ => False
  end.

(** [halts_within_budget_not_counting lim allowed img]: [halts_within_budget
    lim allowed img] on the inputs that do not ask for counting mode.  The
    premises are those of [halts_within_budget] and one more,
    [~ counting_requested inp]; the conclusion is the same.

    WHY COUNTING MODE IS LEFT OUT.  In counting mode the driver exits with
    the allocation count its adapter reports, capped at 251, in place of the
    status the script chose.  For a scripted driver that is the number of
    allocations the run made, so a run in counting mode can end with any
    status from 0 to 251 with a correct library, and a small set of allowed
    statuses says nothing true about it.  Counting mode is a tool for
    choosing allocation masks; [halts_within_budget_counting] states those
    runs. *)
Definition halts_within_budget_not_counting (lim : Z) (allowed : list word)
    (img : Image) : Prop :=
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry img en inp ->
    valid_input inp ->
    ~ counting_requested inp ->
    ~ run_scfg_budget_refused forced_only_cfg img lim en inp ->
    must_exit_in_scfg forced_only_cfg allowed img lim en inp.

(** [halts_within_budget_counting lim allowed img]: [halts_within_budget
    lim allowed img] on the inputs that DO ask for counting mode.  The
    premises are those of [halts_within_budget] and one more,
    [counting_requested inp]; the conclusion is the same. *)
Definition halts_within_budget_counting (lim : Z) (allowed : list word)
    (img : Image) : Prop :=
  forall (en : ExecEntry) (inp : ProcInput),
    valid_entry img en inp ->
    valid_input inp ->
    counting_requested inp ->
    ~ run_scfg_budget_refused forced_only_cfg img lim en inp ->
    must_exit_in_scfg forced_only_cfg allowed img lim en inp.
