(** * example_rs / example_target: theorem statements

    SUBJECT.  Four builds of example_rs's own fuzz target [example_target], as OSS-Fuzz
    builds it, for one commit of example_rs, static
    riscv64 Linux programs run as [<file> FILE]:
      plain       no sanitizer
      ubsan       rustc's UB checks (status 79); UBSan in C code (it traps)
      asan        AddressSanitizer; a report aborts
      asan_ubsan  both
    [Images] names their memory images.  A driver linked into every build reads
    FILE as [u16 config word][config bytes][u32 allocation mask][payload]
    (little-endian; the low 15 bits of the config word are the config length,
    and this harness binary ignores the mask), calls
    LLVMFuzzerTestOneInput(payload, length) one to four times ((config[0] & 3) +
    1; once when there is no config), and prints each return value.  With a
    wrong argument count, a missing or unreadable FILE, a FILE shorter than its
    header, or one of 64 MiB or more, it exits with status 2 without calling the
    harness.  Every statement quantifies over all of these cases and over every
    other process input (see Vocabulary in OSSVerify.Core.Shapes).  In this Rust
    fuzz target, the OSS Verify port's hooks end a failed allocation with status
    2 and a panic (a failed assertion, an unwrap, an overflow check or a failed
    rustc UB check) with status 79, each after one line on standard error:
    neither aborts.

    WHAT THE HARNESS CHECKS.  Copies the input into a buffer and runs example_rs's
    example_target over it, taking one piece after another until the
    example_target needs more data or reports an error. It then asserts that the count
    of bytes the example_target says it processed is no larger than the buffer.  The
    harness checks:
    (a) After the run, the example_target's count of processed bytes must not be
    larger than the buffer's length. If it is, assert! panics. [a panic; not
    confirmed in the binary]
    Only the checks marked ''confirmed in the binary'' had their assertion text
    or message found in the binary's bytes; for the others no usable text was
    found, which does not mean that they are compiled out, and no statement
    below relies on them.

    Whether each statement is open, proved or known false is recorded in the
    harness README, not here: this file changes only when a statement does. *)

From Stdlib Require Import QArith.
From OSSVerify.Core Require Import Shapes.
From OSSVerify.example_rs.example_target Require Images.

(** ** Halting *)

(** On every input on which the plain build is never refused memory for
    exceeding 16 GiB, and when the environment refuses nothing it is not forced
    to, every execution of the plain build exits with status 0 or 2.  It never
    crashes, fails an assertion, hangs, or leaves the model.

    Not claimed: anything about what the program writes; anything about other
    compilers, architectures or example_rs commits. *)
Definition plain_halts : Prop :=
  halts_within_budget Budgets.Standard.lim_source Exits.ok_or_refused Images.plain.

(** As [plain_halts], for the UBSan build.  A failed rustc UB check writes its
    source location on standard error and exits with status 79, which is not
    allowed, and a failed UndefinedBehaviorSanitizer check in C code traps, so a
    proof also shows that no UB check this build makes fails on any such input. *)
Definition ubsan_halts : Prop :=
  halts_within_budget Budgets.Standard.lim_source Exits.ok_or_refused Images.ubsan.

(** As [plain_halts], for the ASan build.  An ASan report aborts, so a proof
    also shows that ASan detects no memory error, in the code it instruments, on
    any such input (the harness README lists the code this build links
    uninstrumented).  The runtime's own address-space reservations are not
    charged to the budget. *)
Definition asan_halts : Prop :=
  halts_within_budget Budgets.Standard.lim_source Exits.ok_or_refused Images.asan.

(** As [plain_halts], for the ASan+UBSan build.  An ASan report aborts, a failed
    rustc UB check exits with status 79, which is not allowed, and a failed
    UndefinedBehaviorSanitizer check in C code traps, so a proof also shows that
    none of them fires, in the code they instrument, on any such input (the
    harness README lists the code this build links uninstrumented). *)
Definition asan_ubsan_halts : Prop :=
  halts_within_budget Budgets.Standard.lim_source Exits.ok_or_refused Images.asan_ubsan.

(** ** Agreement of each sanitizer build with the plain build *)

(** On every input on which the plain build is never refused memory for
    exceeding 2 GiB, when a memory request is refused only if the budget is
    spent or no address range is free (any other request may still be refused,
    in either build): neither build ever faults, aborts or leaves the model, and
    the two write the same bytes and exit with the same status.  An ASan report
    aborts, so a proof shows that ASan reports nothing on any such input: no
    memory error that this build's ASan detects happens in the code it
    instruments (the harness, example_rs and the driver, less the code the harness
    README lists as uninstrumented).  It is read alloc-forced-only because the
    allocation-failure hook writes the failed allocation's size on standard
    error, and ASan's allocator asks the kernel for memory at other allocations
    than musl's: refused at will, the two builds could write different lines for
    a reason that has nothing to do with ASan.

    Not claimed: anything about inputs on which the plain build needs more than
    2 GiB; memory errors ASan does not detect (for example an access that lands
    inside another live object, or one made in code it does not instrument). *)
Definition asan_agrees : Prop :=
  agrees_in Env.alloc_forced_only Budgets.Asan.lim_source Budgets.Asan.lim_target Images.plain Images.asan.

(** As [asan_agrees], for the UBSan build, with 16 GiB for the plain build.  A
    failed rustc UB check writes its source location on standard error and exits
    with status 79, a line the plain build, which makes no such check, does not
    write at that point, and a failed UndefinedBehaviorSanitizer check in C code
    traps, so a proof shows that no UB check this build makes fails on any such
    input. *)
Definition ubsan_agrees : Prop :=
  agrees_in Env.alloc_forced_only Budgets.Standard.lim_source Budgets.Standard.lim_target Images.plain Images.ubsan.

(** As [asan_agrees], for the ASan+UBSan build, with 2 GiB for the plain build.
    An ASan report aborts and a failed UndefinedBehaviorSanitizer check in C
    code traps; a failed rustc UB check writes its source location on standard
    error and exits with status 79, a line the plain build, which makes no such
    check, does not write at that point.  So a proof shows that none of them
    fires on any such input in the code they instrument (the harness, example_rs and
    the driver, less the code the harness README lists as uninstrumented). *)
Definition asan_ubsan_agrees : Prop :=
  agrees_in Env.alloc_forced_only Budgets.Asan.lim_source Budgets.Asan.lim_target Images.plain Images.asan_ubsan.

(** ** Proving a statement

    A proof is a directory named after the statement, in this fuzz target's
    proofs folder (docs/proving.md says where it is), whose Proof.v ends, for
    example, in
      Theorem plain_halts_holds : Statements.plain_halts.

    See docs/proving.md. *)
