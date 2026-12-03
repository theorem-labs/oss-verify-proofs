(** * zlib / sysfail_fuzzer: theorem statements

    SUBJECT.  Four builds of the fuzz target [sysfail_fuzzer], which OSS Verify
    builds and OSS-Fuzz does not run, for zlib 1.4 (madler/zlib at 99623ef7),
    static riscv64 Linux programs run as [<file> FILE]:
      plain       no sanitizer
      ubsan       UndefinedBehaviorSanitizer; a failed check executes a trap
      asan        AddressSanitizer; a report aborts
      asan_ubsan  both
    [Images] names their memory images.  A driver linked into every build reads
    FILE as [u16 config word][config bytes][u32 allocation mask][payload]
    (little-endian; the low 15 bits of the config word are the config length)
    and runs the payload as a program of calls into zlib's API (source/dsl.c,
    source/dsl.h, source/emit.h, source/faultalloc.h, source/sys.allow,
    source/target.h, source/tramp_alloc.c, source/tramp_alloc.h,
    source/tramp_alloc.redefs, source/tramp_sys.c, source/tramp_sys.h,
    source/tramp_sys.redefs); a set bit of the allocation mask makes the
    corresponding allocation fail.  With a wrong argument count, a missing or
    unreadable FILE, a FILE shorter than its header, or one of 64 MiB or more,
    it exits with status 2 without running anything.  Every statement quantifies
    over all of these cases and over every other process input (see Vocabulary
    in OSSVerify.Core.Shapes).

    WHAT THE HARNESS CHECKS.  Runs the API driver’s 28 operations, seven
    operations for the failure schedule, in-memory file and descriptors, and 24
    zlib gz operations. The driver prints return codes and stream-state digests.
    The script can make zlib’s open, read, write, lseek and close calls fail.
    The driver makes no check of its own beyond not crashing.  Its halts
    statements say only that the code it calls never crashes, hangs or trips a
    sanitizer.  Its agreement statements say only that the code never crashes or
    trips a sanitizer, and allow a run that never ends.

    Whether each statement is open, proved or known false is recorded in the
    harness README, not here: this file changes only when a statement does. *)

From Stdlib Require Import QArith.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.zlib.sysfail_fuzzer Require Images.
From OSSVerify.zlib.sysfail_fuzzer Require Import ScriptedShapes.

(** ** Halting *)

(** On every input on which the plain build is never refused memory for
    exceeding 16 GiB, when the environment refuses nothing it is not forced to,
    and which does not ask the driver for counting mode (bit 15 of the config
    word, [counting_requested] in ScriptedShapes), every execution of the plain
    build exits with status 0, 2 or 3.  It never crashes, fails an assertion,
    hangs, or leaves the model.  Status 3 means that a check the script states
    failed.  A check is part of the input: it says what value the script
    expects, and a script can expect a wrong value, so 3 alone is no finding
    against zlib.

    Not claimed: anything about a run in counting mode, which the counting
    statements state; anything about what the program writes; anything about
    other compilers, architectures or zlib commits. *)
Definition plain_halts : Prop :=
  halts_within_budget_not_counting Budgets.Standard.lim_source Exits.ok_refused_or_check_failed Images.plain.

(** As [plain_halts], for the UBSan build.  A failed UBSan check traps, so a
    proof also shows that no check UBSan makes in this build fails on any such
    input. *)
Definition ubsan_halts : Prop :=
  halts_within_budget_not_counting Budgets.Standard.lim_source Exits.ok_refused_or_check_failed Images.ubsan.

(** As [plain_halts], for the ASan build.  An ASan report aborts, so a proof
    also shows that ASan detects no memory error, in the code it instruments, on
    any such input (the harness README lists the code this build links
    uninstrumented).  The runtime's own address-space reservations are not
    charged to the budget. *)
Definition asan_halts : Prop :=
  halts_within_budget_not_counting Budgets.Standard.lim_source Exits.ok_refused_or_check_failed Images.asan.

(** As [plain_halts], for the ASan+UBSan build.  An ASan report aborts and a
    failed UBSan check traps, so a proof also shows that neither sanitizer
    fires, in the code they instrument, on any such input (the harness README
    lists the code this build links uninstrumented). *)
Definition asan_ubsan_halts : Prop :=
  halts_within_budget_not_counting Budgets.Standard.lim_source Exits.ok_refused_or_check_failed Images.asan_ubsan.

(** On every input on which the plain build is never refused memory for
    exceeding 16 GiB, when the environment refuses nothing it is not forced to,
    and which asks the driver for counting mode (bit 15 of the config word,
    [counting_requested] in ScriptedShapes), every execution of the plain build
    exits with a status from 0 to 251.  It never crashes, fails an assertion,
    hangs, or leaves the model.  In counting mode the driver exits with the
    allocation count it reports, capped at 251, in place of the run's own
    status.

    Not claimed: that the status is the number of allocations the run made;
    anything about what the program writes; anything about other compilers,
    architectures or zlib commits. *)
Definition plain_halts_counting : Prop :=
  halts_within_budget_counting Budgets.Standard.lim_source Exits.count_status Images.plain.

(** On every input on which the plain build is never refused memory for
    exceeding 16 GiB, and when the environment refuses nothing it is not forced
    to, every execution of the plain build exits with any status.  It never
    crashes, fails an assertion, hangs, or leaves the model.

    Not claimed: anything about what the program writes; anything about other
    compilers, architectures or zlib commits. *)
Definition plain_halts_any_exit : Prop :=
  halts_within_budget Budgets.Standard.lim_source Exits.any Images.plain.

(** As [plain_halts_counting], for the UBSan build.  A failed UBSan check traps,
    so a proof also shows that no check UBSan makes in this build fails on any
    such input. *)
Definition ubsan_halts_counting : Prop :=
  halts_within_budget_counting Budgets.Standard.lim_source Exits.count_status Images.ubsan.

(** As [plain_halts_any_exit], for the UBSan build.  A failed UBSan check traps,
    so a proof also shows that no check UBSan makes in this build fails on any
    such input. *)
Definition ubsan_halts_any_exit : Prop :=
  halts_within_budget Budgets.Standard.lim_source Exits.any Images.ubsan.

(** As [plain_halts_counting], for the ASan build.  An ASan report aborts, so a
    proof also shows that ASan detects no memory error, in the code it
    instruments, on any such input (the harness README lists the code this build
    links uninstrumented).  The runtime's own address-space reservations are not
    charged to the budget. *)
Definition asan_halts_counting : Prop :=
  halts_within_budget_counting Budgets.Standard.lim_source Exits.count_status Images.asan.

(** As [plain_halts_any_exit], for the ASan build.  An ASan report aborts, so a
    proof also shows that ASan detects no memory error, in the code it
    instruments, on any such input (the harness README lists the code this build
    links uninstrumented).  The runtime's own address-space reservations are not
    charged to the budget. *)
Definition asan_halts_any_exit : Prop :=
  halts_within_budget Budgets.Standard.lim_source Exits.any Images.asan.

(** As [plain_halts_counting], for the ASan+UBSan build.  An ASan report aborts
    and a failed UBSan check traps, so a proof also shows that neither sanitizer
    fires, in the code they instrument, on any such input (the harness README
    lists the code this build links uninstrumented). *)
Definition asan_ubsan_halts_counting : Prop :=
  halts_within_budget_counting Budgets.Standard.lim_source Exits.count_status Images.asan_ubsan.

(** As [plain_halts_any_exit], for the ASan+UBSan build.  An ASan report aborts
    and a failed UBSan check traps, so a proof also shows that neither sanitizer
    fires, in the code they instrument, on any such input (the harness README
    lists the code this build links uninstrumented). *)
Definition asan_ubsan_halts_any_exit : Prop :=
  halts_within_budget Budgets.Standard.lim_source Exits.any Images.asan_ubsan.

(** ** Agreement of each sanitizer build with the plain build *)

(** On every input on which the plain build is never refused memory for
    exceeding 2 GiB, when a memory request is refused only if the budget is
    spent or no address range is free (any other request may still be refused,
    in either build): neither build ever faults, aborts or leaves the model, and
    the two write the same bytes and exit with the same status.  An ASan report
    aborts, so a proof shows that ASan reports nothing on any such input: no
    memory error that this build's ASan detects happens in the code it
    instruments (the harness, zlib and the driver, less the code the harness
    README lists as uninstrumented).

    Not claimed: anything about inputs on which the plain build needs more than
    2 GiB; memory errors ASan does not detect (for example an access that lands
    inside another live object, or one made in code it does not instrument). *)
Definition asan_agrees : Prop :=
  agrees_in Env.alloc_forced_only Budgets.Asan.lim_source Budgets.Asan.lim_target Images.plain Images.asan.

(** As [asan_agrees], for the UBSan build, with 16 GiB for the plain build.  A
    failed UBSan check traps, so a proof shows that no UBSan check in this build
    fails on any such input. *)
Definition ubsan_agrees : Prop :=
  agrees_in Env.alloc_forced_only Budgets.Standard.lim_source Budgets.Standard.lim_target Images.plain Images.ubsan.

(** As [asan_agrees], for the ASan+UBSan build, with 2 GiB for the plain build.
    An ASan report aborts and a failed UBSan check traps, so a proof shows that
    neither sanitizer fires on any such input in the code they instrument (the
    harness, zlib and the driver, less the code the harness README lists as
    uninstrumented). *)
Definition asan_ubsan_agrees : Prop :=
  agrees_in Env.alloc_forced_only Budgets.Asan.lim_source Budgets.Asan.lim_target Images.plain Images.asan_ubsan.

(** ** Proving a statement

    A proof is a directory named after the statement, in this fuzz target's
    proofs folder (docs/proving.md says where it is), whose Proof.v ends, for
    example, in
      Theorem plain_halts_holds : Statements.plain_halts.

    See docs/proving.md. *)
