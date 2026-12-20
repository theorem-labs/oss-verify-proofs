(* SPDX-License-Identifier: MIT *)
(** * Spec.PngModel.Harness — transcription of the fuzz driver's own logic.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  Depends only on
    [Spec.PngModel.Base] and Stdlib.  Nothing here mentions RISC-V, the
    memory images, the trusted spec, or the trace-set machinery
    of the proofs: this file supplies the
    SOURCE-LEVEL functions those trace sets are stated against — the size
    predicates, the message byte strings, and [rt_viol] — and nothing else.

    Sources, transcribed in full and BUG-FOR-BUG (the harness C sources):

    - the C harness   (455 lines) — the fuzz target: the six phases, the
      allocator/error hooks, the two I/O sinks, and the round-trip core.
    - the C driver (121 lines) — the replay driver: [read_all], the
      64 MiB input limit, and the four loud [exit(2)] messages.
    - the harness's growable buffer (31 lines) — malloc/copy/free growth (no realloc).

    Build defines of the release binary (as the binary's rodata
    shows):
    [-DHARNESS_ROUNDTRIP -DHARNESS_WRITE -DHARNESS_PROGRESSIVE
     -DHARNESS_SIMPLIFIED -DHARNESS_FAIL_EXIT=134 -DHARNESS_QUIET].
    Every [#ifdef] below is resolved at those settings; the disabled
    branches ([abort()] instead of [exit(134)], the non-quiet banners, the
    [selftest OK] line) are NOT transcribed; the binary's string table has
    none of them (no [selftest OK], no
    [provable_main: running], no [Running: ], no [Done:    ]).

    WHY THIS FILE MATTERS.  On a clean run the binary's trace is SILENT:
    file reads emit no events, allocation is trace-silent, and the QUIET
    build suppresses all printing.  The ONE place where a value computed by
    libpng/zlib decides an observable outcome is the round-trip guards
    inside the C harness's assert_roundtrip ([assert_rt]).  [rt_viol] below is
    the predicate that says whether those guards fire.

    Two facts established elsewhere and USED here:

    - **E2 is closed**: no NULL-tolerated, output-relevant allocation site
      exists on the encode path.  Consequently [rt_viol] is a function of
      the FILE BYTES ALONE, independent of which allocations the kernel
      refused — which is why [cd_enc]/[cd_dec] below are the ALL-SUCCESS
      codec functions and allocation refusal appears only as [RtSkip].
    - **HFLAG**: the C harness's flag harness_alloc_failed ([as_sets_flag] lists the sites that set it) is consulted at
      exactly ONE place, in [assert_roundtrip].  See §3 for the per-site table; several
      harness-side allocation failures deliberately do NOT set it, because
      they return before any comparison is reached.  The model records what
      the C does, not what a tidy design would do.

    Structure (matching [Inftrees.v]'s shape: constants, then per-C-function
    transcriptions, [nat]-fuelled [Fixpoint]s whose fuel
    is read off the C loop, a record for loop-carried state, and a [_wf]
    predicate collecting caller obligations):

      §0  byte strings and the printf renderings
      §1  constants
      §2  colour types and [channels_of]
      §3  the allocator hooks, the error hooks, and the two sinks
      §4  the C driver: [read_all], its outcomes and its messages
      §5  the round-trip core: [Shape], [Codec], [assert_rt], [RT_MSG]
      §6  [ReachableShape] and the synthesised pixel family
      §7  [LLVMFuzzerTestOneInput]: the six phases
      §8  facts: the dead guard arms and the Route-A collapse of [rt_viol]

    VALIDATED AGAINST THE RELEASE BINARY
    (all via a qemu GDB-RSP tracer):

    - Shapes — EXHAUSTIVE over the whole [RS_ed] family:
      all 32768 [(data[0..3])] combinations driven through
      [LLVMFuzzerTestOneInput], reading the seven argument registers of
      [assert_roundtrip].  32768/32768 shapes reproduced by [ed_shape],
      129,792,000 pixel bytes reproduced by [synth_bytes], 0 mismatches;
      every call carried [corrupt = 0, expect_ok = 1].
    - End to end — the same 32768 shapes end to end, binary unmodified
      and unstubbed: every run exits 0 with empty stdout and stderr, i.e.
      no round-trip guard fires anywhere in the family.
    - Corpus — 264 real PNGs (pngsuite + 12 generated large/odd
      images) and the 401 injected family inputs: 797 [assert_roundtrip]
      calls, all with [corrupt = 0, expect_ok = 1]; 252 + 401 from the P2
      site and 144 from the P3 site; every P2 shape in [RS_ed], every P3
      shape in [RS_de] (12 of them outside the 64x64 box); every
      [encode_raw] that returned 1 produced at least 67 bytes; every
      [decode_raw] returned 1.
    - Messages — [rt_fail] synthesised on the real binary with 14
      argument tuples: all 18 message byte strings in this file (five
      [rt_what] literals, four [provable_main] messages, nine [RT_MSG]
      renderings) reproduce the binary's output byte for byte, and the
      exit status is 134.
    - the [MAX_INPUT] boundary, as the binary behaves on files
      of 2^26 - 1 (silent, exit 0), 2^26 and 2^26 + 1 (exit 2 with
      [MSG_LM]) bytes; [MSG_CO] and [MSG_RD] by running it on a missing
      path, the empty path, ["."] and ["/tmp"]; and [MSG_OOM] by forcing
      [read_all]'s [malloc(1 << 16)] and its [grow_buf] malloc to return
      NULL over RSP — both print the same string and exit 2.
    - [rw_shape] / [rw_interlace] checked against [png_set_IHDR]'s
      arguments inside [run_write] on 8 inputs, 0 mismatches.


    Worth knowing when reading those numbers: a real PNG always begins with
    the same four signature bytes, so EVERY valid PNG produces the SAME P2
    shape [(w,h,bd,ct) = (15,8,8,2)] — 236 of the 252 corpus files land
    there.  The corpus alone therefore validates almost nothing about
    [ed_shape]; the exhaustive injected sweep is the evidence. *)

(* [String] is required BEFORE [List] on purpose: both export a [length],
   and every [length] below is the list one. *)
From Stdlib Require Import Bool ZArith String Ascii List Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Base.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_Harness () := "I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes4bool00K47Corelib4Init5Logic2eq01I47Corelib4Init5Logic2eq00C47Corelib4Init5Logic3iffI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness5RaOut00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness5RaOut05C56Stdlib6ZArith6BinInt1Z3lebC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness9MAX_INPUTK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness5RaOut04C56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z2leK47Corelib4Init9Datatypes4bool01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z6ltb_ltK47Corelib4Init5Logic3and01I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes:comparison03C47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega5Tauto8GFormula03C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z6ltb_geK46Stdlib9micromega7EnvRing5PExpr05C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness6ra_runK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness;read_all_okI47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01K46Stdlib9micromega5Tauto8GFormula05I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness5Shape00C47Corelib4Init9Datatypes4andbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness4sh_wC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness4sh_hC47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness5sh_bdC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness5sh_ctK47Corelib7Numbers7BinNums8positive01C47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes?RelationClasses>iff_TransitiveI47Corelib4Init5Logic2or00C46Stdlib5Lists4List2InK47Corelib4Init9Datatypes4list02C47Corelib7Classes9Morphisms?eq_proper_proxyC46Stdlib4Bool4Bool=andb_true_iffC47Corelib7Classes>Morphisms_Prop@and_iff_morphismC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes?RelationClasses=iff_ReflexiveC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes9Morphisms:respectfulC46Stdlib4Bool4Bool<orb_true_iffC47Corelib7Classes>Morphisms_Prop?or_iff_morphismC56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6eqb_eqC47Corelib4Init5Logic7and_indC47Corelib4Init5Logic6or_indK47Corelib4Init5Logic2or01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init5Logic2or02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness7rs_ed_bC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel7Harness5RS_ed".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.
(* [&&]/[||] appear in [if] conditions, where no expected type opens
   [bool_scope] for us; neither notation collides with [Z_scope]. *)
Local Open Scope bool_scope.

(** ** §0  Byte strings and the printf renderings *)

(** A C string literal as the byte list a [write]/[writev] would emit.  The
    harness's literals are pure ASCII, so this is unambiguous. *)
Definition bos (s : string) : list Z :=
  map (fun c => Z.of_N (N_of_ascii c)) (list_ascii_of_string s).

Definition LF : Z := 10.   (** ['\n'] *)

(** [%zu] / [%u]: unsigned decimal, no padding, no sign.  The fuel bound 32
    exceeds the 20 digits of [2^64 - 1]. *)
Fixpoint dec_rev (n : nat) (v : Z) : list Z :=
  match n with
  | O => []
  | S k => if v <=? 0 then [] else (48 + v mod 10) :: dec_rev k (v / 10)
  end.

Definition u_dec (v : Z) : list Z :=
  if v <=? 0 then [48] else rev (dec_rev 32%nat v).

(** [%02x]: lowercase hex, zero-padded to two digits.  [rt_fail]'s [a]/[b]
    arguments are [uint8_t] promoted to [unsigned], so they are in [0..255]
    and the field is always exactly two digits. *)
Definition hexdig (v : Z) : Z := if v <? 10 then 48 + v else 87 + v.

Definition hex2 (b : Z) : list Z :=
  [hexdig ((b / 16) mod 16); hexdig (b mod 16)].

(** ** §1  Constants *)

(** [C harness] [static const int kHdr = 8;] — the PNG signature
    length, and also the [size < 8] gate of [LLVMFuzzerTestOneInput]. *)
Definition kHdr : Z := 8.

(** [C harness] [#define MAX_ALLOC 8000000]. *)
Definition MAX_ALLOC : Z := 8000000.

(** [C driver] [#define MAX_INPUT (64u << 20)]. *)
Definition MAX_INPUT : Z := 67108864.

(** [C driver] [size_t cap = 1 << 16]. *)
Definition READ_CAP0 : Z := 65536.

(** [C harness] [exit(HARNESS_FAIL_EXIT)] with
    [-DHARNESS_FAIL_EXIT=134].  134 mirrors SIGABRT's observable low byte
    without [abort()]'s unmodeled [rt_sigprocmask]/[tgkill]. *)
Definition HARNESS_FAIL_EXIT : Z := 134.

(** [C driver] — every loud driver error exits 2. *)
Definition EXIT_IOERR : Z := 2.

(** [C harness] [size_t nc = b->cap ? b->cap : 1024]. *)
Definition DYN_CAP0 : Z := 1024.

(** [C harness] [if (corrupt && enc.len > 60)]. *)
Definition RT_CORRUPT_MIN : Z := 60.

(** ** §2  Colour types and [channels_of] *)

(** [png.h:667-671]. *)
Definition PNG_CT_GRAY       : Z := 0.
Definition PNG_CT_RGB        : Z := 2.
Definition PNG_CT_PALETTE    : Z := 3.
Definition PNG_CT_GRAY_ALPHA : Z := 4.
Definition PNG_CT_RGB_ALPHA  : Z := 6.

(** Interlace types ([png.h:686-687]) are written as the literals 0 and 1
    below rather than as named constants: [Spec/PngModel/Chunk.v] already
    owns [PNG_INTERLACE_NONE] / [PNG_INTERLACE_ADAM7] (same values), and
    this file must not depend on it — [Harness.v]'s only [PngModel]
    dependency is [Base]. *)

(** [C harness].  The [default: return 0] arm covers PALETTE
    (3) and every out-of-range value; the harness never builds one, but the
    transcription keeps the arm. *)
Definition channels_of (ct : Z) : Z :=
  if ct =? PNG_CT_GRAY       then 1 else
  if ct =? PNG_CT_GRAY_ALPHA then 2 else
  if ct =? PNG_CT_RGB        then 3 else
  if ct =? PNG_CT_RGB_ALPHA  then 4 else 0.

(** ** §3  Allocator hooks, error hooks, and the two I/O sinks *)

(** [C harness]:
<<
    static void *limited_malloc(png_structp p, png_alloc_size_t size) {
      if (size > MAX_ALLOC) { harness_alloc_failed = 1; return NULL; }
      void *r = malloc(size);
      if (!r) harness_alloc_failed = 1;
      return r;
    }
>>
    Two distinct refusals share one flag: a DETERMINISTIC threshold refusal
    (a function of [size] alone) and the allocator's own nondeterministic
    NULL.  Only the first is modeled here; the second is the alloc-silence
    layer's business.

    Note the threshold is [>], not [>=]: a request of exactly [MAX_ALLOC]
    bytes is forwarded to [malloc]. *)
Definition lm_refused (size : Z) : bool := MAX_ALLOC <? size.

(** Every libpng allocation on every phase goes through this hook: each of
    the five [png_create_*_struct] sites is followed by [png_set_mem_fn]
    ([C harness]).  The two [decode_raw] creations
    are the exception — they run BEFORE [decode_raw]'s
    [png_set_mem_fn] and therefore use the default allocator; the C
    compensates by setting the flag by hand. *)

(** [C harness], enabled by [-DHARNESS_QUIET]:
<<
    static void quiet_error(png_structp p, png_const_charp msg) { png_longjmp(p, 1); }
    static void quiet_warning(png_structp p, png_const_charp msg) { }
>>
    Both are installed as the [error_fn]/[warn_fn] of every [png_struct]
    the harness creates ([PNG_ERR_HOOKS]).  Neither writes a byte:
    this is the whole of the QUIET property at the libpng boundary.
    [quiet_error] does not return (libpng requires it not to); it unwinds
    to the enclosing [setjmp(png_jmpbuf(p))], which in every case returns
    from the phase or returns 0 from [encode_raw]/[decode_raw]. *)
Definition quiet_error_emits   : bool := false.
Definition quiet_warning_emits : bool := false.

(** [C harness], the counting write sink used by [run_write]:
<<
    typedef struct { size_t n; } SinkState;
    static void mem_write(png_structp p, png_bytep d, size_t len) { s->n += len; }
>>
    The payload [d] is discarded; [s->n] is never read.  So the whole write
    phase is value-irrelevant, and this is the fact that says so. *)
Definition mem_sink_step (n len : Z) : Z := n + len.

(** [C harness], the growable encoder sink.  Growth is by
    [grow_buf()] (malloc / memcpy / free), NEVER by
    [realloc], because [realloc] on an mmap-served musl block issues
    [mremap], which the trusted syscall model does not cover. *)
Record DynBuf : Type := mkDynBuf {
  db_len : Z;             (** [b->len] *)
  db_cap : Z;             (** [b->cap] *)
  db_bytes : list Z       (** the first [db_len] bytes of [b->buf] *)
}.

Definition db_empty : DynBuf := mkDynBuf 0 0 [].

(** [C harness] [while (nc < b->len + n) nc *= 2].  Fuel 64
    exceeds the 64 doublings a [size_t] admits. *)
Fixpoint dyn_grow (k : nat) (nc need : Z) : Z :=
  match k with
  | O => nc
  | S k' => if nc <? need then dyn_grow k' (nc * 2) need else nc
  end.

(** The capacity [dyn_write] settles on for a write of [n] bytes.  Equals
    [db_cap b] when no growth is needed ([dyn_write]'s growth test fails). *)
Definition dyn_newcap (b : DynBuf) (n : Z) : Z :=
  if db_cap b <? db_len b + n
  then dyn_grow 64%nat (if db_cap b =? 0 then DYN_CAP0 else db_cap b) (db_len b + n)
  else db_cap b.

(** One [dyn_write] call, on the all-success path ([grow_buf] returned
    non-NULL; on NULL the C raises [png_error(p, "sink oom")] — SILENT, and
    it makes the enclosing [encode_raw] return 0, i.e. an [RtSkip]).
    The [if (n) memcpy(...)] guard against [memcpy(NULL, d, 0)] has no
    effect on the resulting byte list. *)
Definition dyn_step (b : DynBuf) (d : list Z) : DynBuf :=
  let n := Z.of_nat (length d) in
  mkDynBuf (db_len b + n) (dyn_newcap b n) (db_bytes b ++ d).

(** *** The allocation-site table (HFLAG)

    Every allocation the driver's own code performs, with (a) whether its
    failure sets [harness_alloc_failed] and (b) whether its failure is
    OBSERVABLE (a loud [exit(2)]) or a silent skip.  This is the table the
    alloc-silence layer is stated against, and it is deliberately
    IRREGULAR: several harness-side failures do not set the flag because
    they return before any comparison is reached.

    Exhaustive against the source (every [malloc], [grow_buf] and
    [png_malloc] in the C harness and the C driver); the only site
    not listed is one in the C harness, inside
    [harness_roundtrip_selftest], which no code path in the delivered
    binary reaches (see the note at [arm_vacuous_dead]). *)
Inductive AllocSite : Set :=
| AS_ra_init      (** [C driver]            [malloc(1 << 16)]              *)
| AS_ra_grow      (** [C driver]            [grow_buf(buf, len, cap)]      *)
| AS_ed_orig      (** [C harness]           [malloc(total)] for the pixels *)
| AS_ar_dec       (** [C harness]           [malloc(total)] for [dec]      *)
| AS_enc_struct   (** [C harness]           png_create_write_struct        *)
| AS_enc_info     (** [C harness]           png_create_info_struct         *)
| AS_enc_rows     (** [C harness]           [malloc(8 * h)] in encode_raw  *)
| AS_dec_struct   (** [C harness]           png_create_read_struct         *)
| AS_dec_info     (** [C harness]           png_create_info_struct         *)
| AS_dec_rows     (** [C harness]           [malloc(8 * h)] in decode_raw  *)
| AS_de_struct    (** [C harness]           png_create_read_struct  (P3)   *)
| AS_de_info      (** [C harness]           png_create_info_struct  (P3)   *)
| AS_de_p1        (** [C harness]           [malloc(4 * w * h)]            *)
| AS_de_rows      (** [C harness]           [malloc(8 * h)]                *)
| AS_rw_row       (** [C harness]           [malloc(rb)] in run_write      *)
| AS_simpl_buf    (** [C harness]           [malloc(nbytes)]               *)
| AS_dyn_grow     (** [C harness]           [grow_buf] inside dyn_write    *)
| AS_libpng.      (** every [limited_malloc] call and hence every
                      libpng-internal allocation, incl. the C harness's
                      own [png_malloc]                                     *)

(** Does a failure at this site set [harness_alloc_failed]?  The writes are
    inside [limited_malloc] and, by hand,
    in [decode_raw] — and NOWHERE else.  In particular the
    four harness-side mallocs and the two
    P3 struct creations deliberately do NOT set it: each
    returns before any comparison is reached, so the flag would be dead
    information.  Model what the C does, not what a tidy design would do. *)
Definition as_sets_flag (a : AllocSite) : bool :=
  match a with
  | AS_dec_struct | AS_dec_info | AS_dec_rows | AS_libpng => true
  | _ => false
  end.

(** Is a failure at this site OBSERVABLE?  Only the two [read_all] sites
    are: everything else is a silent skip.  [AS_enc_rows] reaches
    [png_error(p, "rows oom")] and [dyn_write]'s [grow_buf] failure reaches
    [png_error(p, "sink oom")]; under the quiet hooks both longjmp
    silently, so [encode_raw] returns 0 and [assert_roundtrip] returns
    early — a skip, NOT a driver OOM. *)
Definition as_loud (a : AllocSite) : bool :=
  match a with AS_ra_init | AS_ra_grow => true | _ => false end.

(** Sites whose failure can be reached BETWEEN the flag clear and
    the flag test — i.e. the sites the flag actually has to
    cover.  [AS_ar_dec] is excluded because its [malloc] precedes the clear;
    [AS_ed_orig], [AS_de_p1], [AS_de_rows], [AS_enc_rows] are excluded
    because they precede any comparison on their path. *)
Definition as_in_flag_window (a : AllocSite) : bool :=
  match a with
  | AS_dec_struct | AS_dec_info | AS_dec_rows | AS_libpng => true
  | _ => false
  end.

(** The discipline is sound in exactly this sense: within the window, the
    flag is set at every site.  [as_flag_covers_window] is the statement,
    checked by computation over the whole site enumeration.  Hence
    [!ok && !harness_alloc_failed] implies the decode ran its
    all-success path, which is what makes [rt_viol] a function of the file
    bytes alone. *)
Definition all_alloc_sites : list AllocSite :=
  [AS_ra_init; AS_ra_grow; AS_ed_orig; AS_ar_dec; AS_enc_struct; AS_enc_info;
   AS_enc_rows; AS_dec_struct; AS_dec_info; AS_dec_rows; AS_de_struct;
   AS_de_info; AS_de_p1; AS_de_rows; AS_rw_row; AS_simpl_buf; AS_dyn_grow;
   AS_libpng].

Lemma as_flag_covers_window :
  forallb (fun a => implb (as_in_flag_window a) (as_sets_flag a))
          all_alloc_sites = true.
Proof. reflexivity. Qed.

Lemma as_loud_sites_are_driver_only :
  filter as_loud all_alloc_sites = [AS_ra_init; AS_ra_grow].
Proof. reflexivity. Qed.

(** ** §4  the C driver: [read_all], its outcomes, and its messages *)

(** The four loud driver messages.  Format strings byte-for-byte as in
    the binary's rodata, at four file offsets;
    the trailing ['\n'] is INSIDE each format string, so
    each is one [fprintf], i.e. one unbuffered [writev] on musl's stderr. *)

(** [C driver] ["provable_main: cannot open %s\n"]. *)
Definition MSG_CO (p : list Z) : list Z :=
  bos "provable_main: cannot open " ++ p ++ [LF].

(** [C driver], twice: ["provable_main: out of memory\n"] — the
    SAME string at both sites, so the two loud allocation failures are
    observationally identical and contribute one trace, not two. *)
Definition MSG_OOM : list Z :=
  bos "provable_main: out of memory" ++ [LF].

(** [C driver] ["provable_main: read error on %s\n"]. *)
Definition MSG_RD (p : list Z) : list Z :=
  bos "provable_main: read error on " ++ p ++ [LF].

(** [C driver].  The C splits the literal across two source
    lines; concatenated it is
    ["provable_main: %s is at or above the %u-byte input limit\n"], and the
    [%u] argument is [MAX_INPUT], rendered "67108864". *)
Definition MSG_LM (p : list Z) : list Z :=
  bos "provable_main: " ++ p ++ bos " is at or above the "
  ++ u_dec MAX_INPUT ++ bos "-byte input limit" ++ [LF].

(** The outcome of one [read_all] call ([C driver]). *)
Inductive RaOut : Set :=
| RaOpenFail            (** open() < 0        -> [MSG_CO], exit 2 *)
| RaOom                 (** malloc/grow NULL  -> [MSG_OOM], exit 2 *)
| RaReadErr             (** read() < 0        -> [MSG_RD], exit 2 *)
| RaLimit               (** len == cap >= MAX_INPUT -> [MSG_LM], exit 2 *)
| RaOk (len cap : Z).   (** full file read; [cap] = final capacity *)

(** The deterministic all-success run of [read_all] on a REGULAR file of
    [n] bytes.

    Reads on a regular file are deterministic and full: [read(fd, buf+len,
    cap-len)] returns [min(cap - len, n - len)].  So one read per capacity
    brings [len] to [min(cap, n)], and the loop only ever revisits the
    growth test when [len == cap], i.e. when [n >= cap].

    Fuel 32 exceeds the ten doublings from [2^16] to [2^26].

    BUG-FOR-BUG detail worth stating explicitly: a file whose size is
    EXACTLY a capacity ([n = cap]) forces one extra doubling and one extra
    [grow_buf] copy before the terminating zero-length read, because
    the [len == cap] test cannot distinguish end-of-file from
    more-to-come.  That is also what puts the file of exactly [MAX_INPUT]
    bytes on the refusing side of the limit. *)
Fixpoint ra_run (k : nat) (cap n : Z) : RaOut :=
  match k with
  | O => RaLimit                       (** unreachable at fuel 32 *)
  | S k' =>
      if n <? cap then RaOk n cap
      else if MAX_INPUT <=? cap then RaLimit
      else ra_run k' (cap * 2) n
  end.

Definition read_all_ok (n : Z) : RaOut := ra_run 32%nat READ_CAP0 n.

(** The documented boundary ([C driver]): strictly below
    [MAX_INPUT] is read in full, [MAX_INPUT] or more is refused. *)
Definition sz_refused (n : Z) : bool := MAX_INPUT <=? n.

(** [C harness] [if (size < (size_t)kHdr) return 0;] — the
    [LLVMFuzzerTestOneInput] gate.  NOTE: on a clean run this gate has NO
    observable consequence (both sides exit 0 silently); it matters only
    for the REACHABILITY of the round-trip guards. *)
Definition sz_gated (n : Z) : bool := n <? kHdr.

Lemma read_all_ok_below : read_all_ok (MAX_INPUT - 1) = RaOk (MAX_INPUT - 1) MAX_INPUT.
Proof. reflexivity. Qed.

Lemma read_all_at_limit : read_all_ok MAX_INPUT = RaLimit.
Proof. reflexivity. Qed.

Lemma read_all_small : read_all_ok 0 = RaOk 0 READ_CAP0.
Proof. reflexivity. Qed.

(** The extra-doubling corner, at the first capacity. *)
Lemma read_all_exact_cap : read_all_ok READ_CAP0 = RaOk READ_CAP0 (2 * READ_CAP0).
Proof. reflexivity. Qed.

Lemma read_all_just_under_cap :
  read_all_ok (READ_CAP0 - 1) = RaOk (READ_CAP0 - 1) READ_CAP0.
Proof. reflexivity. Qed.

(** The classification the [RaLimit] arm needs: the driver refuses a file
    for the input-limit reason EXACTLY when [sz_refused] says so.  (The
    outcome does not depend on how the kernel chunks the reads: [len] can
    only reach [cap] when the file has at least [cap] bytes, so a partial
    read changes the number of [read] syscalls — all event-free — and
    nothing else.) *)
Lemma read_all_limit_iff : forall n, read_all_ok n = RaLimit <-> MAX_INPUT <= n.
Proof.
  ltac2:(KReplay.run1 (kr_t_Harness ()) [] "p%1p%2p%3p'2g0000S10g000NS11f0g000kS12g001IS13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13g001nS14O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S15O1S16O2g002SS17g0033S18Q17f0O2S19g003MS1:Q17Q11f1Q16O2f0O3Q17Q1:Q17Q11f3Q16O2f0O3g003gS1;Q1:g004@S1<Q17Q1<f1g005^S1=f4Q16O2Q17Q1<g007<S1>g007YS1?Q16O2S1@g0099S1AQ17Q1<Q11f4g00:WS1BQ16Q12Q13Q14O1O1S1CO2S1DO2Q1=f4Q1DO2Q17Q1<Q1>Q1?Q1DO2S1EQ1AQ17Q1<Q11f4Q1BQ1DQ1CO2S1FO2Q1=f4Q1FO2Q17Q1<Q1>Q1?Q1FO2S1GQ1AQ17Q1<Q11f4Q1BQ1FQ1CO2S1HO2Q1=f4Q1HO2Q17Q1<Q1>Q1?Q1HO2S1IQ1AQ17Q1<Q11f4Q1BQ1HQ1CO2S1JO2Q1=f4Q1JO2Q17Q1<Q1>Q1?Q1JO2S1KQ1AQ17Q1<Q11f4Q1BQ1JQ1CO2S1LO2Q1=f4Q1LO2Q17Q1<Q1>Q1?Q1LO2S1MQ1AQ17Q1<Q11f4Q1BQ1LQ1CO2S1NO2Q1=f4Q1NO2Q17Q1<Q1>Q1?Q1NO2S1OQ1AQ17Q1<Q11f4Q1BQ1NQ1CO2S1PO2Q1=f4Q1PO2Q17Q1<Q1>Q1?Q1PO2S1QQ1AQ17Q1<Q11f4Q1BQ1PQ1CO2S1RO2Q1=f4Q1RO2Q17Q1<Q1>Q1?Q1RO2S1SQ1AQ17Q1<Q11f4Q1BQ1RQ1CO2S1TO2Q1=f4Q1TO2Q17Q1<Q1>Q1?Q1TO2S1UQ1AQ17Q1<Q11f4Q1BQ1TQ1CO2S1VO2Q1=f4Q1VO2Q17Q1<Q1>Q1?Q1VO2S1WQ1AQ17Q1<Q11f4Q1BQ1VQ1CO2S1XO2Q1=f4Q1XO2Q17Q1<Q1>Q1?Q1XO2S1YQ1AQ17Q1<Q11f4Q1BQ1XQ1CO2S1ZO2Q1=f4Q1ZO2Q17Q1<Q1>Q1?Q1ZO2S1[Q1AQ17Q1<Q11f4Q1BQ1ZQ1CO2S1\O2Q1=f4Q1\O2Q17Q1<Q1>Q1?Q1\O2S1]Q1AQ17Q1<Q11f4Q1BQ1\Q1CO2S1^O2Q1=f4Q1^O2Q17Q1<Q1>Q1?Q1^O2S1_Q1AQ17Q1<Q11f4Q1BQ1^Q1CO2S1`O2Q1=f4Q1`O2Q17Q1<Q1>Q1?Q1`O2S1aQ1AQ17Q1<Q11f4Q1BQ1`Q1CO2S1bO2Q1=f4Q1bO2Q17Q1<Q1>Q1?Q1bO2S1cQ1AQ17Q1<Q11f4Q1BQ1bQ1CO2S1dO2Q1=f4Q1dO2Q17Q1<Q1>Q1?Q1dO2S1eQ1AQ17Q1<Q11f4Q1BQ1dQ1CO2S1fO2Q1=f4Q1fO2Q17Q1<Q1>Q1?Q1fO2S1gQ1AQ17Q1<Q11f4Q1BQ1fQ1CO2S1hO2Q1=f4Q1hO2Q17Q1<Q1>Q1?Q1hO2S1iQ1AQ17Q1<Q11f4Q1BQ1hQ1CO2S1jO2Q1=f4Q1jO2Q17Q1<Q1>Q1?Q1jO2S1kQ1AQ17Q1<Q11f4Q1BQ1jQ1CO2S1lO2Q1=f4Q1lO2Q17Q1<Q1>Q1?Q1lO2S1mQ1AQ17Q1<Q11f4Q1BQ1lQ1CO2S1nO2Q1=f4Q1nO2Q17Q1<Q1>Q1?Q1nO2S1oQ1AQ17Q1<Q11f4Q1BQ1nQ1CO2S1pO2Q1=f4Q1pO2Q17Q1<Q1>Q1?Q1pO2S1qQ1AQ17Q1<Q11f4Q1BQ1pQ1CO2S1rO2Q1=f4Q1rO2Q17Q1<Q1>Q1?Q1rO2S1sQ1AQ17Q1<Q11f4Q1BQ1rQ1CO2S1tO2Q1=f4Q1tO2Q17Q1<Q1>Q1?Q1tO2S1uQ1AQ17Q1<Q11f4Q1BQ1tQ1CO2S1vO2Q1=f4Q1vO2Q17Q1<Q1>Q1?Q1vO2S1wQ1AQ17Q1<Q11f4Q1BQ1vQ1CO2S1xO2Q1=f4Q1xO2Q17Q1<Q1>Q1?Q1xO2S1yQ1AQ17Q1<Q11f4Q1BQ1xQ1CO2S1zO2Q1=f4Q1zO2Q17Q1<Q1>Q1?Q1zO2S1{Q1AQ17Q1<Q11f4Q1BQ1zQ1CO2S1|O2Q1=f4Q1|O2Q17Q1<Q1>Q1?Q1|O2S1}Q1AQ17Q1<Q11f4Q1BQ1|Q1CO2S1~O2Q1=f4Q1~O2Q17Q1<Q1>Q1?Q1~O2S20Q1AQ17Q1<Q11f4Q1BQ1~Q1CO2S21O2Q1=f4Q21O2Q17Q1<Q1>Q1?Q21O2Q1AQ1An0100000020000S22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3g00;4S23Q12Q13Q13Q13Q13Q13Q13Q13Q13Q13Q13Q15O1O1O1O1O1O1O1O1O1O1O1S24f4O2O2i201EpB1120f1Q1:Q17Q11f2Q16O2S25g00;PS26O3Q10Q10g00<0S27Q1:Q17Q11f1f0O2S28Q26O3g00<KS29f2f1O2pB1000S2:Q29f1f0O2Q1:Q17Q11f2f1O2S2;Q26O3S2<pB1000Q2<Q29f3f2O2pB1000g00<gf1f0O2f1n2001000000120000000i211mpB0121i221npB0122S2=Q10Q10Q2:pB1121pB1122S2>f0f4Q16f1O3S2?Q29f4Q16O2g00=GS2@Q1:Q1<Q1=f5Q16O2Q1AO3S2AQ23Q24f6O2S2BpB1000Q23Q24f5O2S2CQ1:Q1<Q1=f6Q16O2Q1AO3pB1000Q2AQ1:g00=bS2Dg00>HS2EQ24f6O2g00>iS2FO3g00?OS2GQ1<Q1=f7Q16O2S2HQ1<Q1<p-0f0g00?kS2IQ2IQ2IQ2Ig00@Hi231ri243leni253capn0112300050000000020124125i261epB0126S2Jg00@dS2KQ1Af1O6Q2Ig00A@Q2If0O2S2Li272H1pB2127i282H0pB0128Q2Bei291HpB0129Q2Cp-0Q10g00A_S2Mg00B?S2NO1g00BkS2OQ2NO1g00CKQ10f1O2S2Pg00CiS2QQ10O1g00DGS2Rg00DkS2SQ10O1g00EVS2Tg00F5S2UQ2Ug00FUS2Vg00G5S2WQ2SQ10O1Q2TQ2UQ2UQ2Vg00GYS2XQ10g00HDS2YQ10Q24O2g00HgS2Zg00INQ10Q14O2S2[O4g00J1S2\O7S2]g00JQS2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[g00K3S2_Q2YQ10Q16O2S2`O4Q2\O7Q2^Q2UO1g00KZQ2SQ10O1Q2TQ2UQ2UQ2Vf3O6S2aO8O8g00L>Q2SQ10O1Q2VO2S2bg00L`f0f2Q18Q17Q26O2Q1:Q17g00MRf0f2O2Q26O3dg00N>Q10g00N]f1O3O4S2ci2:4__ffpB212:i2;8__varmappB212;i2<5__witpB212<i2=4__x1pB012=i2>4__p1pB012>p-0Q10Q23Q24f0O2S2dQ29f1Q16O2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q2HQ1AO3f7f1f2O4i2?7__arithpB212?pB0000O4pB2120pB2129pB0120Q1:Q17Q25g00O;S2eO3Q10Q10Q27Q1:Q17Q28Q2eO3Q23f1f2O2pB1000S2fQ23f0f1O2Q1:Q17Q2;Q2eO3S2gpB1000Q2gQ23f2f3O2pB1000g00O[f1f0O2f1n2001000000120000000i2@1ypB012@i2A1xpB012AS2hQ10Q10Q2fpB112@pB112AS2iQ2?Q23Q16f4O2Q11f5Q1DO2Q17Q19Q1:Q17Q11f6Q1DO2f0O3Q17Q1:Q17Q11f8Q1DO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<f1Q1=f9Q1DO2Q17Q1<Q1EQ1AQ17Q1<Q11f9Q1FO2Q1=f9Q1FO2Q17Q1<Q1GQ1AQ17Q1<Q11f9Q1HO2Q1=f9Q1HO2Q17Q1<Q1IQ1AQ17Q1<Q11f9Q1JO2Q1=f9Q1JO2Q17Q1<Q1KQ1AQ17Q1<Q11f9Q1LO2Q1=f9Q1LO2Q17Q1<Q1MQ1AQ17Q1<Q11f9Q1NO2Q1=f9Q1NO2Q17Q1<Q1OQ1AQ17Q1<Q11f9Q1PO2Q1=f9Q1PO2Q17Q1<Q1QQ1AQ17Q1<Q11f9Q1RO2Q1=f9Q1RO2Q17Q1<Q1SQ1AQ17Q1<Q11f9Q1TO2Q1=f9Q1TO2Q17Q1<Q1UQ1AQ17Q1<Q11f9Q1VO2Q1=f9Q1VO2Q17Q1<Q1WQ1AQ17Q1<Q11f9Q1XO2Q1=f9Q1XO2Q17Q1<Q1YQ1AQ17Q1<Q11f9Q1ZO2Q1=f9Q1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11f9Q1\O2Q1=f9Q1\O2Q17Q1<Q1]Q1AQ17Q1<Q11f9Q1^O2Q1=f9Q1^O2Q17Q1<Q1_Q1AQ17Q1<Q11f9Q1`O2Q1=f9Q1`O2Q17Q1<Q1aQ1AQ17Q1<Q11f9Q1bO2Q1=f9Q1bO2Q17Q1<Q1cQ1AQ17Q1<Q11f9Q1dO2Q1=f9Q1dO2Q17Q1<Q1eQ1AQ17Q1<Q11f9Q1fO2Q1=f9Q1fO2Q17Q1<Q1gQ1AQ17Q1<Q11f9Q1hO2Q1=f9Q1hO2Q17Q1<Q1iQ1AQ17Q1<Q11f9Q1jO2Q1=f9Q1jO2Q17Q1<Q1kQ1AQ17Q1<Q11f9Q1lO2Q1=f9Q1lO2Q17Q1<Q1mQ1AQ17Q1<Q11f9Q1nO2Q1=f9Q1nO2Q17Q1<Q1oQ1AQ17Q1<Q11f9Q1pO2Q1=f9Q1pO2Q17Q1<Q1qQ1AQ17Q1<Q11f9Q1rO2Q1=f9Q1rO2Q17Q1<Q1sQ1AQ17Q1<Q11f9Q1tO2Q1=f9Q1tO2Q17Q1<Q1uQ1AQ17Q1<Q11f9Q1vO2Q1=f9Q1vO2Q17Q1<Q1wQ1AQ17Q1<Q11f9Q1xO2Q1=f9Q1xO2Q17Q1<Q1yQ1AQ17Q1<Q11f9Q1zO2Q1=f9Q1zO2Q17Q1<Q1{Q1AQ17Q1<Q11f9Q1|O2Q1=f9Q1|O2Q17Q1<Q1}Q1AQ17Q1<Q11f9Q1~O2Q1=f9Q1~O2Q17Q1<Q20Q1AQ17Q1<Q11f9Q21O2Q1=f9Q21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24f9O2O2i2B2E0pB112Bf1Q1:Q17Q11f7Q1DO2S2jQ26O3Q2=Q2>f0f9Q1Df1O3S2kQ29f9Q1DO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ1=f:Q1DO2n0100000020000Q1AO3S2lQ23Q24f;O2S2mpB1000Q23Q24f:O2S2nQ1:Q1<Q17Q1<Q1@Q1AQ1=f;Q1DO2n0100000020000Q1AO3pB1000Q2lQ1:Q2DQ2EQ24f;O2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ1=f<Q1DO2n0100000020000S2oQ2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q2mepB0129Q2np-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_g00P;S2pQ10Q2`Q2YQ10Q1CO2S2qO3S2rO4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1DO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q2oQ1AO3f<f1f2O4pB212?pB0000O4pB212BpB2129pB012BQ1:Q17Q2jQ2eO3Q2hQ2iQ2kQ23Q1Df9O2Q11f:Q1FO2Q17Q19Q1:Q17Q11f;Q1FO2f0O3Q17Q1:Q17Q11f=Q1FO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<f1Q1=f>Q1FO2Q17Q1<Q1GQ1AQ17Q1<Q11f>Q1HO2Q1=f>Q1HO2Q17Q1<Q1IQ1AQ17Q1<Q11f>Q1JO2Q1=f>Q1JO2Q17Q1<Q1KQ1AQ17Q1<Q11f>Q1LO2Q1=f>Q1LO2Q17Q1<Q1MQ1AQ17Q1<Q11f>Q1NO2Q1=f>Q1NO2Q17Q1<Q1OQ1AQ17Q1<Q11f>Q1PO2Q1=f>Q1PO2Q17Q1<Q1QQ1AQ17Q1<Q11f>Q1RO2Q1=f>Q1RO2Q17Q1<Q1SQ1AQ17Q1<Q11f>Q1TO2Q1=f>Q1TO2Q17Q1<Q1UQ1AQ17Q1<Q11f>Q1VO2Q1=f>Q1VO2Q17Q1<Q1WQ1AQ17Q1<Q11f>Q1XO2Q1=f>Q1XO2Q17Q1<Q1YQ1AQ17Q1<Q11f>Q1ZO2Q1=f>Q1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11f>Q1\O2Q1=f>Q1\O2Q17Q1<Q1]Q1AQ17Q1<Q11f>Q1^O2Q1=f>Q1^O2Q17Q1<Q1_Q1AQ17Q1<Q11f>Q1`O2Q1=f>Q1`O2Q17Q1<Q1aQ1AQ17Q1<Q11f>Q1bO2Q1=f>Q1bO2Q17Q1<Q1cQ1AQ17Q1<Q11f>Q1dO2Q1=f>Q1dO2Q17Q1<Q1eQ1AQ17Q1<Q11f>Q1fO2Q1=f>Q1fO2Q17Q1<Q1gQ1AQ17Q1<Q11f>Q1hO2Q1=f>Q1hO2Q17Q1<Q1iQ1AQ17Q1<Q11f>Q1jO2Q1=f>Q1jO2Q17Q1<Q1kQ1AQ17Q1<Q11f>Q1lO2Q1=f>Q1lO2Q17Q1<Q1mQ1AQ17Q1<Q11f>Q1nO2Q1=f>Q1nO2Q17Q1<Q1oQ1AQ17Q1<Q11f>Q1pO2Q1=f>Q1pO2Q17Q1<Q1qQ1AQ17Q1<Q11f>Q1rO2Q1=f>Q1rO2Q17Q1<Q1sQ1AQ17Q1<Q11f>Q1tO2Q1=f>Q1tO2Q17Q1<Q1uQ1AQ17Q1<Q11f>Q1vO2Q1=f>Q1vO2Q17Q1<Q1wQ1AQ17Q1<Q11f>Q1xO2Q1=f>Q1xO2Q17Q1<Q1yQ1AQ17Q1<Q11f>Q1zO2Q1=f>Q1zO2Q17Q1<Q1{Q1AQ17Q1<Q11f>Q1|O2Q1=f>Q1|O2Q17Q1<Q1}Q1AQ17Q1<Q11f>Q1~O2Q1=f>Q1~O2Q17Q1<Q20Q1AQ17Q1<Q11f>Q21O2Q1=f>Q21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24f>O2O2i2C2E1pB112Cf1Q1:Q17Q11f<Q1FO2S2sQ26O3Q2=Q2>f0f>Q1Ff1O3S2tQ29f>Q1FO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ1=f?Q1FO2n0100000020000n0100000020001Q1AO3S2uQ23Q24f@O2S2vpB1000Q23Q24f?O2S2wQ1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ1=f@Q1FO2n0100000020000n0100000020001Q1AO3pB1000Q2uQ1:Q2DQ2EQ24f@O2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ1=fAQ1FO2n0100000020000n0100000020001S2xQ2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q2vepB0129Q2wp-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_Q2pQ10Q2rQ2qO3S2yO4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1FO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q2xQ1AO3fAf1f2O4pB212?pB0000O4pB212CpB2129pB012CQ1:Q17Q2sQ2eO3Q2hQ2iQ2tQ23Q1Ff>O2Q11f?Q1HO2Q17Q19Q1:Q17Q11f@Q1HO2f0O3Q17Q1:Q17Q11fBQ1HO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<f1Q1=fCQ1HO2Q17Q1<Q1IQ1AQ17Q1<Q11fCQ1JO2Q1=fCQ1JO2Q17Q1<Q1KQ1AQ17Q1<Q11fCQ1LO2Q1=fCQ1LO2Q17Q1<Q1MQ1AQ17Q1<Q11fCQ1NO2Q1=fCQ1NO2Q17Q1<Q1OQ1AQ17Q1<Q11fCQ1PO2Q1=fCQ1PO2Q17Q1<Q1QQ1AQ17Q1<Q11fCQ1RO2Q1=fCQ1RO2Q17Q1<Q1SQ1AQ17Q1<Q11fCQ1TO2Q1=fCQ1TO2Q17Q1<Q1UQ1AQ17Q1<Q11fCQ1VO2Q1=fCQ1VO2Q17Q1<Q1WQ1AQ17Q1<Q11fCQ1XO2Q1=fCQ1XO2Q17Q1<Q1YQ1AQ17Q1<Q11fCQ1ZO2Q1=fCQ1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11fCQ1\O2Q1=fCQ1\O2Q17Q1<Q1]Q1AQ17Q1<Q11fCQ1^O2Q1=fCQ1^O2Q17Q1<Q1_Q1AQ17Q1<Q11fCQ1`O2Q1=fCQ1`O2Q17Q1<Q1aQ1AQ17Q1<Q11fCQ1bO2Q1=fCQ1bO2Q17Q1<Q1cQ1AQ17Q1<Q11fCQ1dO2Q1=fCQ1dO2Q17Q1<Q1eQ1AQ17Q1<Q11fCQ1fO2Q1=fCQ1fO2Q17Q1<Q1gQ1AQ17Q1<Q11fCQ1hO2Q1=fCQ1hO2Q17Q1<Q1iQ1AQ17Q1<Q11fCQ1jO2Q1=fCQ1jO2Q17Q1<Q1kQ1AQ17Q1<Q11fCQ1lO2Q1=fCQ1lO2Q17Q1<Q1mQ1AQ17Q1<Q11fCQ1nO2Q1=fCQ1nO2Q17Q1<Q1oQ1AQ17Q1<Q11fCQ1pO2Q1=fCQ1pO2Q17Q1<Q1qQ1AQ17Q1<Q11fCQ1rO2Q1=fCQ1rO2Q17Q1<Q1sQ1AQ17Q1<Q11fCQ1tO2Q1=fCQ1tO2Q17Q1<Q1uQ1AQ17Q1<Q11fCQ1vO2Q1=fCQ1vO2Q17Q1<Q1wQ1AQ17Q1<Q11fCQ1xO2Q1=fCQ1xO2Q17Q1<Q1yQ1AQ17Q1<Q11fCQ1zO2Q1=fCQ1zO2Q17Q1<Q1{Q1AQ17Q1<Q11fCQ1|O2Q1=fCQ1|O2Q17Q1<Q1}Q1AQ17Q1<Q11fCQ1~O2Q1=fCQ1~O2Q17Q1<Q20Q1AQ17Q1<Q11fCQ21O2Q1=fCQ21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24fCO2O2i2D2E2pB112Df1Q1:Q17Q11fAQ1HO2S2zQ26O3Q2=Q2>f0fCQ1Hf1O3S2{Q29fCQ1HO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ1=fDQ1HO2n0100000020000n0100000020001n0100000020001Q1AO3S2|Q23Q24fEO2S2}pB1000Q23Q24fDO2S2~Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ1=fEQ1HO2n0100000020000n0100000020001n0100000020001Q1AO3pB1000Q2|Q1:Q2DQ2EQ24fEO2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ1=fFQ1HO2n0100000020000n0100000020001n0100000020001S30Q2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q2}epB0129Q2~p-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_Q2pQ10Q2yQ2qO3S31O4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1HO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q30Q1AO3fFf1f2O4pB212?pB0000O4pB212DpB2129pB012DQ1:Q17Q2zQ2eO3Q2hQ2iQ2{Q23Q1HfCO2Q11fDQ1JO2Q17Q19Q1:Q17Q11fEQ1JO2f0O3Q17Q1:Q17Q11fGQ1JO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<f1Q1=fHQ1JO2Q17Q1<Q1KQ1AQ17Q1<Q11fHQ1LO2Q1=fHQ1LO2Q17Q1<Q1MQ1AQ17Q1<Q11fHQ1NO2Q1=fHQ1NO2Q17Q1<Q1OQ1AQ17Q1<Q11fHQ1PO2Q1=fHQ1PO2Q17Q1<Q1QQ1AQ17Q1<Q11fHQ1RO2Q1=fHQ1RO2Q17Q1<Q1SQ1AQ17Q1<Q11fHQ1TO2Q1=fHQ1TO2Q17Q1<Q1UQ1AQ17Q1<Q11fHQ1VO2Q1=fHQ1VO2Q17Q1<Q1WQ1AQ17Q1<Q11fHQ1XO2Q1=fHQ1XO2Q17Q1<Q1YQ1AQ17Q1<Q11fHQ1ZO2Q1=fHQ1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11fHQ1\O2Q1=fHQ1\O2Q17Q1<Q1]Q1AQ17Q1<Q11fHQ1^O2Q1=fHQ1^O2Q17Q1<Q1_Q1AQ17Q1<Q11fHQ1`O2Q1=fHQ1`O2Q17Q1<Q1aQ1AQ17Q1<Q11fHQ1bO2Q1=fHQ1bO2Q17Q1<Q1cQ1AQ17Q1<Q11fHQ1dO2Q1=fHQ1dO2Q17Q1<Q1eQ1AQ17Q1<Q11fHQ1fO2Q1=fHQ1fO2Q17Q1<Q1gQ1AQ17Q1<Q11fHQ1hO2Q1=fHQ1hO2Q17Q1<Q1iQ1AQ17Q1<Q11fHQ1jO2Q1=fHQ1jO2Q17Q1<Q1kQ1AQ17Q1<Q11fHQ1lO2Q1=fHQ1lO2Q17Q1<Q1mQ1AQ17Q1<Q11fHQ1nO2Q1=fHQ1nO2Q17Q1<Q1oQ1AQ17Q1<Q11fHQ1pO2Q1=fHQ1pO2Q17Q1<Q1qQ1AQ17Q1<Q11fHQ1rO2Q1=fHQ1rO2Q17Q1<Q1sQ1AQ17Q1<Q11fHQ1tO2Q1=fHQ1tO2Q17Q1<Q1uQ1AQ17Q1<Q11fHQ1vO2Q1=fHQ1vO2Q17Q1<Q1wQ1AQ17Q1<Q11fHQ1xO2Q1=fHQ1xO2Q17Q1<Q1yQ1AQ17Q1<Q11fHQ1zO2Q1=fHQ1zO2Q17Q1<Q1{Q1AQ17Q1<Q11fHQ1|O2Q1=fHQ1|O2Q17Q1<Q1}Q1AQ17Q1<Q11fHQ1~O2Q1=fHQ1~O2Q17Q1<Q20Q1AQ17Q1<Q11fHQ21O2Q1=fHQ21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24fHO2O2i2E2E3pB112Ef1Q1:Q17Q11fFQ1JO2S32Q26O3Q2=Q2>f0fHQ1Jf1O3S33Q29fHQ1JO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ1=fIQ1JO2n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3S34Q23Q24fJO2S35pB1000Q23Q24fIO2S36Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ1=fJQ1JO2n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3pB1000Q34Q1:Q2DQ2EQ24fJO2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ1=fKQ1JO2n0100000020001n0100000020001n0100000020001n0100000020001S37Q2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q35epB0129Q36p-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_Q2pQ10Q31Q2qO3S38O4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1JO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q37Q1AO3fKf1f2O4pB212?pB0000O4pB212EpB2129pB012EQ1:Q17Q32Q2eO3Q2hQ2iQ33Q23Q1JfHO2Q11fIQ1LO2Q17Q19Q1:Q17Q11fJQ1LO2f0O3Q17Q1:Q17Q11fLQ1LO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<f1Q1=fMQ1LO2Q17Q1<Q1MQ1AQ17Q1<Q11fMQ1NO2Q1=fMQ1NO2Q17Q1<Q1OQ1AQ17Q1<Q11fMQ1PO2Q1=fMQ1PO2Q17Q1<Q1QQ1AQ17Q1<Q11fMQ1RO2Q1=fMQ1RO2Q17Q1<Q1SQ1AQ17Q1<Q11fMQ1TO2Q1=fMQ1TO2Q17Q1<Q1UQ1AQ17Q1<Q11fMQ1VO2Q1=fMQ1VO2Q17Q1<Q1WQ1AQ17Q1<Q11fMQ1XO2Q1=fMQ1XO2Q17Q1<Q1YQ1AQ17Q1<Q11fMQ1ZO2Q1=fMQ1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11fMQ1\O2Q1=fMQ1\O2Q17Q1<Q1]Q1AQ17Q1<Q11fMQ1^O2Q1=fMQ1^O2Q17Q1<Q1_Q1AQ17Q1<Q11fMQ1`O2Q1=fMQ1`O2Q17Q1<Q1aQ1AQ17Q1<Q11fMQ1bO2Q1=fMQ1bO2Q17Q1<Q1cQ1AQ17Q1<Q11fMQ1dO2Q1=fMQ1dO2Q17Q1<Q1eQ1AQ17Q1<Q11fMQ1fO2Q1=fMQ1fO2Q17Q1<Q1gQ1AQ17Q1<Q11fMQ1hO2Q1=fMQ1hO2Q17Q1<Q1iQ1AQ17Q1<Q11fMQ1jO2Q1=fMQ1jO2Q17Q1<Q1kQ1AQ17Q1<Q11fMQ1lO2Q1=fMQ1lO2Q17Q1<Q1mQ1AQ17Q1<Q11fMQ1nO2Q1=fMQ1nO2Q17Q1<Q1oQ1AQ17Q1<Q11fMQ1pO2Q1=fMQ1pO2Q17Q1<Q1qQ1AQ17Q1<Q11fMQ1rO2Q1=fMQ1rO2Q17Q1<Q1sQ1AQ17Q1<Q11fMQ1tO2Q1=fMQ1tO2Q17Q1<Q1uQ1AQ17Q1<Q11fMQ1vO2Q1=fMQ1vO2Q17Q1<Q1wQ1AQ17Q1<Q11fMQ1xO2Q1=fMQ1xO2Q17Q1<Q1yQ1AQ17Q1<Q11fMQ1zO2Q1=fMQ1zO2Q17Q1<Q1{Q1AQ17Q1<Q11fMQ1|O2Q1=fMQ1|O2Q17Q1<Q1}Q1AQ17Q1<Q11fMQ1~O2Q1=fMQ1~O2Q17Q1<Q20Q1AQ17Q1<Q11fMQ21O2Q1=fMQ21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24fMO2O2i2F2E4pB112Ff1Q1:Q17Q11fKQ1LO2S39Q26O3Q2=Q2>f0fMQ1Lf1O3S3:Q29fMQ1LO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ1=fNQ1LO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3S3;Q23Q24fOO2S3<pB1000Q23Q24fNO2S3=Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ1=fOQ1LO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3pB1000Q3;Q1:Q2DQ2EQ24fOO2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ1=fPQ1LO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001S3>Q2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q3<epB0129Q3=p-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_Q2pQ10Q38Q2qO3S3?O4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1LO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q3>Q1AO3fPf1f2O4pB212?pB0000O4pB212FpB2129pB012FQ1:Q17Q39Q2eO3Q2hQ2iQ3:Q23Q1LfMO2Q11fNQ1NO2Q17Q19Q1:Q17Q11fOQ1NO2f0O3Q17Q1:Q17Q11fQQ1NO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<f1Q1=fRQ1NO2Q17Q1<Q1OQ1AQ17Q1<Q11fRQ1PO2Q1=fRQ1PO2Q17Q1<Q1QQ1AQ17Q1<Q11fRQ1RO2Q1=fRQ1RO2Q17Q1<Q1SQ1AQ17Q1<Q11fRQ1TO2Q1=fRQ1TO2Q17Q1<Q1UQ1AQ17Q1<Q11fRQ1VO2Q1=fRQ1VO2Q17Q1<Q1WQ1AQ17Q1<Q11fRQ1XO2Q1=fRQ1XO2Q17Q1<Q1YQ1AQ17Q1<Q11fRQ1ZO2Q1=fRQ1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11fRQ1\O2Q1=fRQ1\O2Q17Q1<Q1]Q1AQ17Q1<Q11fRQ1^O2Q1=fRQ1^O2Q17Q1<Q1_Q1AQ17Q1<Q11fRQ1`O2Q1=fRQ1`O2Q17Q1<Q1aQ1AQ17Q1<Q11fRQ1bO2Q1=fRQ1bO2Q17Q1<Q1cQ1AQ17Q1<Q11fRQ1dO2Q1=fRQ1dO2Q17Q1<Q1eQ1AQ17Q1<Q11fRQ1fO2Q1=fRQ1fO2Q17Q1<Q1gQ1AQ17Q1<Q11fRQ1hO2Q1=fRQ1hO2Q17Q1<Q1iQ1AQ17Q1<Q11fRQ1jO2Q1=fRQ1jO2Q17Q1<Q1kQ1AQ17Q1<Q11fRQ1lO2Q1=fRQ1lO2Q17Q1<Q1mQ1AQ17Q1<Q11fRQ1nO2Q1=fRQ1nO2Q17Q1<Q1oQ1AQ17Q1<Q11fRQ1pO2Q1=fRQ1pO2Q17Q1<Q1qQ1AQ17Q1<Q11fRQ1rO2Q1=fRQ1rO2Q17Q1<Q1sQ1AQ17Q1<Q11fRQ1tO2Q1=fRQ1tO2Q17Q1<Q1uQ1AQ17Q1<Q11fRQ1vO2Q1=fRQ1vO2Q17Q1<Q1wQ1AQ17Q1<Q11fRQ1xO2Q1=fRQ1xO2Q17Q1<Q1yQ1AQ17Q1<Q11fRQ1zO2Q1=fRQ1zO2Q17Q1<Q1{Q1AQ17Q1<Q11fRQ1|O2Q1=fRQ1|O2Q17Q1<Q1}Q1AQ17Q1<Q11fRQ1~O2Q1=fRQ1~O2Q17Q1<Q20Q1AQ17Q1<Q11fRQ21O2Q1=fRQ21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24fRO2O2i2G2E5pB112Gf1Q1:Q17Q11fPQ1NO2S3@Q26O3Q2=Q2>f0fRQ1Nf1O3S3AQ29fRQ1NO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ1=fSQ1NO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3S3BQ23Q24fTO2S3CpB1000Q23Q24fSO2S3DQ1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ1=fTQ1NO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3pB1000Q3BQ1:Q2DQ2EQ24fTO2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ1=fUQ1NO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001S3EQ2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q3CepB0129Q3Dp-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_Q2pQ10Q3?Q2qO3S3FO4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1NO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q3EQ1AO3fUf1f2O4pB212?pB0000O4pB212GpB2129pB012GQ1:Q17Q3@Q2eO3Q2hQ2iQ3AQ23Q1NfRO2Q11fSQ1PO2Q17Q19Q1:Q17Q11fTQ1PO2f0O3Q17Q1:Q17Q11fVQ1PO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<f1Q1=fWQ1PO2Q17Q1<Q1QQ1AQ17Q1<Q11fWQ1RO2Q1=fWQ1RO2Q17Q1<Q1SQ1AQ17Q1<Q11fWQ1TO2Q1=fWQ1TO2Q17Q1<Q1UQ1AQ17Q1<Q11fWQ1VO2Q1=fWQ1VO2Q17Q1<Q1WQ1AQ17Q1<Q11fWQ1XO2Q1=fWQ1XO2Q17Q1<Q1YQ1AQ17Q1<Q11fWQ1ZO2Q1=fWQ1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11fWQ1\O2Q1=fWQ1\O2Q17Q1<Q1]Q1AQ17Q1<Q11fWQ1^O2Q1=fWQ1^O2Q17Q1<Q1_Q1AQ17Q1<Q11fWQ1`O2Q1=fWQ1`O2Q17Q1<Q1aQ1AQ17Q1<Q11fWQ1bO2Q1=fWQ1bO2Q17Q1<Q1cQ1AQ17Q1<Q11fWQ1dO2Q1=fWQ1dO2Q17Q1<Q1eQ1AQ17Q1<Q11fWQ1fO2Q1=fWQ1fO2Q17Q1<Q1gQ1AQ17Q1<Q11fWQ1hO2Q1=fWQ1hO2Q17Q1<Q1iQ1AQ17Q1<Q11fWQ1jO2Q1=fWQ1jO2Q17Q1<Q1kQ1AQ17Q1<Q11fWQ1lO2Q1=fWQ1lO2Q17Q1<Q1mQ1AQ17Q1<Q11fWQ1nO2Q1=fWQ1nO2Q17Q1<Q1oQ1AQ17Q1<Q11fWQ1pO2Q1=fWQ1pO2Q17Q1<Q1qQ1AQ17Q1<Q11fWQ1rO2Q1=fWQ1rO2Q17Q1<Q1sQ1AQ17Q1<Q11fWQ1tO2Q1=fWQ1tO2Q17Q1<Q1uQ1AQ17Q1<Q11fWQ1vO2Q1=fWQ1vO2Q17Q1<Q1wQ1AQ17Q1<Q11fWQ1xO2Q1=fWQ1xO2Q17Q1<Q1yQ1AQ17Q1<Q11fWQ1zO2Q1=fWQ1zO2Q17Q1<Q1{Q1AQ17Q1<Q11fWQ1|O2Q1=fWQ1|O2Q17Q1<Q1}Q1AQ17Q1<Q11fWQ1~O2Q1=fWQ1~O2Q17Q1<Q20Q1AQ17Q1<Q11fWQ21O2Q1=fWQ21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24fWO2O2i2H2E6pB112Hf1Q1:Q17Q11fUQ1PO2S3GQ26O3Q2=Q2>f0fWQ1Pf1O3S3HQ29fWQ1PO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ1=fXQ1PO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3S3IQ23Q24fYO2S3JpB1000Q23Q24fXO2S3KQ1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ1=fYQ1PO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3pB1000Q3IQ1:Q2DQ2EQ24fYO2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ1=fZQ1PO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001S3LQ2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q3JepB0129Q3Kp-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_Q2pQ10Q3FQ2qO3S3MO4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1PO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q3LQ1AO3fZf1f2O4pB212?pB0000O4pB212HpB2129pB012HQ1:Q17Q3GQ2eO3Q2hQ2iQ3HQ23Q1PfWO2Q11fXQ1RO2Q17Q19Q1:Q17Q11fYQ1RO2f0O3Q17Q1:Q17Q11f[Q1RO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<f1Q1=f\Q1RO2Q17Q1<Q1SQ1AQ17Q1<Q11f\Q1TO2Q1=f\Q1TO2Q17Q1<Q1UQ1AQ17Q1<Q11f\Q1VO2Q1=f\Q1VO2Q17Q1<Q1WQ1AQ17Q1<Q11f\Q1XO2Q1=f\Q1XO2Q17Q1<Q1YQ1AQ17Q1<Q11f\Q1ZO2Q1=f\Q1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11f\Q1\O2Q1=f\Q1\O2Q17Q1<Q1]Q1AQ17Q1<Q11f\Q1^O2Q1=f\Q1^O2Q17Q1<Q1_Q1AQ17Q1<Q11f\Q1`O2Q1=f\Q1`O2Q17Q1<Q1aQ1AQ17Q1<Q11f\Q1bO2Q1=f\Q1bO2Q17Q1<Q1cQ1AQ17Q1<Q11f\Q1dO2Q1=f\Q1dO2Q17Q1<Q1eQ1AQ17Q1<Q11f\Q1fO2Q1=f\Q1fO2Q17Q1<Q1gQ1AQ17Q1<Q11f\Q1hO2Q1=f\Q1hO2Q17Q1<Q1iQ1AQ17Q1<Q11f\Q1jO2Q1=f\Q1jO2Q17Q1<Q1kQ1AQ17Q1<Q11f\Q1lO2Q1=f\Q1lO2Q17Q1<Q1mQ1AQ17Q1<Q11f\Q1nO2Q1=f\Q1nO2Q17Q1<Q1oQ1AQ17Q1<Q11f\Q1pO2Q1=f\Q1pO2Q17Q1<Q1qQ1AQ17Q1<Q11f\Q1rO2Q1=f\Q1rO2Q17Q1<Q1sQ1AQ17Q1<Q11f\Q1tO2Q1=f\Q1tO2Q17Q1<Q1uQ1AQ17Q1<Q11f\Q1vO2Q1=f\Q1vO2Q17Q1<Q1wQ1AQ17Q1<Q11f\Q1xO2Q1=f\Q1xO2Q17Q1<Q1yQ1AQ17Q1<Q11f\Q1zO2Q1=f\Q1zO2Q17Q1<Q1{Q1AQ17Q1<Q11f\Q1|O2Q1=f\Q1|O2Q17Q1<Q1}Q1AQ17Q1<Q11f\Q1~O2Q1=f\Q1~O2Q17Q1<Q20Q1AQ17Q1<Q11f\Q21O2Q1=f\Q21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24f\O2O2i2I2E7pB112If1Q1:Q17Q11fZQ1RO2S3NQ26O3Q2=Q2>f0f\Q1Rf1O3S3OQ29f\Q1RO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ1=f]Q1RO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3S3PQ23Q24f^O2S3QpB1000Q23Q24f]O2S3RQ1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ1=f^Q1RO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3pB1000Q3PQ1:Q2DQ2EQ24f^O2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ1=f_Q1RO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001S3SQ2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q3QepB0129Q3Rp-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_Q2pQ10Q3MQ2qO3S3TO4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1RO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q3SQ1AO3f_f1f2O4pB212?pB0000O4pB212IpB2129pB012IQ1:Q17Q3NQ2eO3Q2hQ2iQ3OQ23Q1Rf\O2Q11f]Q1TO2Q17Q19Q1:Q17Q11f^Q1TO2f0O3Q17Q1:Q17Q11f`Q1TO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ17Q1<f1Q1=faQ1TO2Q17Q1<Q1UQ1AQ17Q1<Q11faQ1VO2Q1=faQ1VO2Q17Q1<Q1WQ1AQ17Q1<Q11faQ1XO2Q1=faQ1XO2Q17Q1<Q1YQ1AQ17Q1<Q11faQ1ZO2Q1=faQ1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11faQ1\O2Q1=faQ1\O2Q17Q1<Q1]Q1AQ17Q1<Q11faQ1^O2Q1=faQ1^O2Q17Q1<Q1_Q1AQ17Q1<Q11faQ1`O2Q1=faQ1`O2Q17Q1<Q1aQ1AQ17Q1<Q11faQ1bO2Q1=faQ1bO2Q17Q1<Q1cQ1AQ17Q1<Q11faQ1dO2Q1=faQ1dO2Q17Q1<Q1eQ1AQ17Q1<Q11faQ1fO2Q1=faQ1fO2Q17Q1<Q1gQ1AQ17Q1<Q11faQ1hO2Q1=faQ1hO2Q17Q1<Q1iQ1AQ17Q1<Q11faQ1jO2Q1=faQ1jO2Q17Q1<Q1kQ1AQ17Q1<Q11faQ1lO2Q1=faQ1lO2Q17Q1<Q1mQ1AQ17Q1<Q11faQ1nO2Q1=faQ1nO2Q17Q1<Q1oQ1AQ17Q1<Q11faQ1pO2Q1=faQ1pO2Q17Q1<Q1qQ1AQ17Q1<Q11faQ1rO2Q1=faQ1rO2Q17Q1<Q1sQ1AQ17Q1<Q11faQ1tO2Q1=faQ1tO2Q17Q1<Q1uQ1AQ17Q1<Q11faQ1vO2Q1=faQ1vO2Q17Q1<Q1wQ1AQ17Q1<Q11faQ1xO2Q1=faQ1xO2Q17Q1<Q1yQ1AQ17Q1<Q11faQ1zO2Q1=faQ1zO2Q17Q1<Q1{Q1AQ17Q1<Q11faQ1|O2Q1=faQ1|O2Q17Q1<Q1}Q1AQ17Q1<Q11faQ1~O2Q1=faQ1~O2Q17Q1<Q20Q1AQ17Q1<Q11faQ21O2Q1=faQ21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24faO2O2i2J2E8pB112Jf1Q1:Q17Q11f_Q1TO2S3UQ26O3Q2=Q2>f0faQ1Tf1O3S3VQ29faQ1TO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ1=fbQ1TO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3S3WQ23Q24fcO2S3XpB1000Q23Q24fbO2S3YQ1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ1=fcQ1TO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3pB1000Q3WQ1:Q2DQ2EQ24fcO2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ1=fdQ1TO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001S3ZQ2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q3XepB0129Q3Yp-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_Q2pQ10Q3TQ2qO3S3[O4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1TO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q3ZQ1AO3fdf1f2O4pB212?pB0000O4pB212JpB2129pB012JQ1:Q17Q3UQ2eO3Q2hQ2iQ3VQ23Q1TfaO2Q11fbQ1VO2Q17Q19Q1:Q17Q11fcQ1VO2f0O3Q17Q1:Q17Q11feQ1VO2f0O3Q1;Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ17Q1<Q1UQ1AQ17Q1<f1Q1=ffQ1VO2Q17Q1<Q1WQ1AQ17Q1<Q11ffQ1XO2Q1=ffQ1XO2Q17Q1<Q1YQ1AQ17Q1<Q11ffQ1ZO2Q1=ffQ1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11ffQ1\O2Q1=ffQ1\O2Q17Q1<Q1]Q1AQ17Q1<Q11ffQ1^O2Q1=ffQ1^O2Q17Q1<Q1_Q1AQ17Q1<Q11ffQ1`O2Q1=ffQ1`O2Q17Q1<Q1aQ1AQ17Q1<Q11ffQ1bO2Q1=ffQ1bO2Q17Q1<Q1cQ1AQ17Q1<Q11ffQ1dO2Q1=ffQ1dO2Q17Q1<Q1eQ1AQ17Q1<Q11ffQ1fO2Q1=ffQ1fO2Q17Q1<Q1gQ1AQ17Q1<Q11ffQ1hO2Q1=ffQ1hO2Q17Q1<Q1iQ1AQ17Q1<Q11ffQ1jO2Q1=ffQ1jO2Q17Q1<Q1kQ1AQ17Q1<Q11ffQ1lO2Q1=ffQ1lO2Q17Q1<Q1mQ1AQ17Q1<Q11ffQ1nO2Q1=ffQ1nO2Q17Q1<Q1oQ1AQ17Q1<Q11ffQ1pO2Q1=ffQ1pO2Q17Q1<Q1qQ1AQ17Q1<Q11ffQ1rO2Q1=ffQ1rO2Q17Q1<Q1sQ1AQ17Q1<Q11ffQ1tO2Q1=ffQ1tO2Q17Q1<Q1uQ1AQ17Q1<Q11ffQ1vO2Q1=ffQ1vO2Q17Q1<Q1wQ1AQ17Q1<Q11ffQ1xO2Q1=ffQ1xO2Q17Q1<Q1yQ1AQ17Q1<Q11ffQ1zO2Q1=ffQ1zO2Q17Q1<Q1{Q1AQ17Q1<Q11ffQ1|O2Q1=ffQ1|O2Q17Q1<Q1}Q1AQ17Q1<Q11ffQ1~O2Q1=ffQ1~O2Q17Q1<Q20Q1AQ17Q1<Q11ffQ21O2Q1=ffQ21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3Q23Q24ffO2O2i2K2E9pB112Kf1Q1:Q17Q11fdQ1VO2S3\Q26O3Q2=Q2>f0ffQ1Vf1O3S3]Q29ffQ1VO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ17Q1<Q1UQ1AQ1=fgQ1VO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3S3^Q23Q24fhO2S3_pB1000Q23Q24fgO2S3`Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ17Q1<Q1UQ1AQ1=fhQ1VO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3pB1000Q3^Q1:Q2DQ2EQ24fhO2Q2FO3Q2GQ1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ17Q1<Q1UQ1AQ1=fiQ1VO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001S3aQ2JQ2KQ1Af1O6Q2IQ2LpB2127pB0128Q3_epB0129Q3`p-0Q10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2]Q2^Q2UO1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q2[Q2_Q2pQ10Q3[Q2qO3S3bO4Q2\O7Q2^Q2UO1Q2aO8O8Q2bQ2cpB212:pB212;pB212<pB012=pB012>p-0Q10Q2dQ29f1Q1VO2f3pB1000pB1000pB112=pB112>f0Q1:Q1<Q3aQ1AO3fif1f2O4pB212?pB0000O4pB212KpB2129pB012KQ1:Q17Q3\Q2eO3Q2hQ2iQ3]Q23Q1VffO2Q2@Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ17Q1<Q1UQ1AQ17Q1<Q1WQ1AQ17Q1<Q11fgQ1XO2Q1=fgQ1XO2Q17Q1<Q1YQ1AQ17Q1<Q11fgQ1ZO2Q1=fgQ1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11fgQ1\O2Q1=fgQ1\O2Q17Q1<Q1]Q1AQ17Q1<Q11fgQ1^O2Q1=fgQ1^O2Q17Q1<Q1_Q1AQ17Q1<Q11fgQ1`O2Q1=fgQ1`O2Q17Q1<Q1aQ1AQ17Q1<Q11fgQ1bO2Q1=fgQ1bO2Q17Q1<Q1cQ1AQ17Q1<Q11fgQ1dO2Q1=fgQ1dO2Q17Q1<Q1eQ1AQ17Q1<Q11fgQ1fO2Q1=fgQ1fO2Q17Q1<Q1gQ1AQ17Q1<Q11fgQ1hO2Q1=fgQ1hO2Q17Q1<Q1iQ1AQ17Q1<Q11fgQ1jO2Q1=fgQ1jO2Q17Q1<Q1kQ1AQ17Q1<Q11fgQ1lO2Q1=fgQ1lO2Q17Q1<Q1mQ1AQ17Q1<Q11fgQ1nO2Q1=fgQ1nO2Q17Q1<Q1oQ1AQ17Q1<Q11fgQ1pO2Q1=fgQ1pO2Q17Q1<Q1qQ1AQ17Q1<Q11fgQ1rO2Q1=fgQ1rO2Q17Q1<Q1sQ1AQ17Q1<Q11fgQ1tO2Q1=fgQ1tO2Q17Q1<Q1uQ1AQ17Q1<Q11fgQ1vO2Q1=fgQ1vO2Q17Q1<Q1wQ1AQ17Q1<Q11fgQ1xO2Q1=fgQ1xO2Q17Q1<Q1yQ1AQ17Q1<Q11fgQ1zO2Q1=fgQ1zO2Q17Q1<Q1{Q1AQ17Q1<Q11fgQ1|O2Q1=fgQ1|O2Q17Q1<Q1}Q1AQ17Q1<Q11fgQ1~O2Q1=fgQ1~O2Q17Q1<Q20Q1AQ17Q1<Q11fgQ21O2Q1=fgQ21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3S3cQ3_pB1000Q3`Q1:Q1<Q17Q1<Q1@Q1AQ17Q1<Q1EQ1AQ17Q1<Q1GQ1AQ17Q1<Q1IQ1AQ17Q1<Q1KQ1AQ17Q1<Q1MQ1AQ17Q1<Q1OQ1AQ17Q1<Q1QQ1AQ17Q1<Q1SQ1AQ17Q1<Q1UQ1AQ17Q1<Q1WQ1AQ17Q1<Q11fhQ1XO2Q1=fhQ1XO2Q17Q1<Q1YQ1AQ17Q1<Q11fhQ1ZO2Q1=fhQ1ZO2Q17Q1<Q1[Q1AQ17Q1<Q11fhQ1\O2Q1=fhQ1\O2Q17Q1<Q1]Q1AQ17Q1<Q11fhQ1^O2Q1=fhQ1^O2Q17Q1<Q1_Q1AQ17Q1<Q11fhQ1`O2Q1=fhQ1`O2Q17Q1<Q1aQ1AQ17Q1<Q11fhQ1bO2Q1=fhQ1bO2Q17Q1<Q1cQ1AQ17Q1<Q11fhQ1dO2Q1=fhQ1dO2Q17Q1<Q1eQ1AQ17Q1<Q11fhQ1fO2Q1=fhQ1fO2Q17Q1<Q1gQ1AQ17Q1<Q11fhQ1hO2Q1=fhQ1hO2Q17Q1<Q1iQ1AQ17Q1<Q11fhQ1jO2Q1=fhQ1jO2Q17Q1<Q1kQ1AQ17Q1<Q11fhQ1lO2Q1=fhQ1lO2Q17Q1<Q1mQ1AQ17Q1<Q11fhQ1nO2Q1=fhQ1nO2Q17Q1<Q1oQ1AQ17Q1<Q11fhQ1pO2Q1=fhQ1pO2Q17Q1<Q1qQ1AQ17Q1<Q11fhQ1rO2Q1=fhQ1rO2Q17Q1<Q1sQ1AQ17Q1<Q11fhQ1tO2Q1=fhQ1tO2Q17Q1<Q1uQ1AQ17Q1<Q11fhQ1vO2Q1=fhQ1vO2Q17Q1<Q1wQ1AQ17Q1<Q11fhQ1xO2Q1=fhQ1xO2Q17Q1<Q1yQ1AQ17Q1<Q11fhQ1zO2Q1=fhQ1zO2Q17Q1<Q1{Q1AQ17Q1<Q11fhQ1|O2Q1=fhQ1|O2Q17Q1<Q1}Q1AQ17Q1<Q11fhQ1~O2Q1=fhQ1~O2Q17Q1<Q20Q1AQ17Q1<Q11fhQ21O2Q1=fhQ21O2Q22n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1AO3pB1000Q3cQ10Q2MQ2NO1Q2OQ2NO1Q2PQ2QQ10O1Q2RQ2SQ10O1Q2TQ2UQ2UQ2VQ2WQ2SQ10O1Q2TQ2UQ2UQ2VQ2XQ10Q3bQ2ZQ2[O4Q2\O7Q2^Q2UO1Q2]O8Q2bQ2cpB212:pB212;pB212<pB012=Q10Q23Q1Vf0O2Q23Q24f1O2pB1000pB112=f0fif2O2pB212?i2L2_HpB012LQ3`Q18Q1<Q1AO2pB0000O4pB212KpB2129pB012Ki2M1bn0112M01020101f0O1pB212KpB212MpB212JpB2129pB012Jn0112M01020101f0O1pB212JpB212MpB212IpB2129pB012In0112M01020101f0O1pB212IpB212MpB212HpB2129pB012Hn0112M01020101f0O1pB212HpB212MpB212GpB2129pB012Gn0112M01020101f0O1pB212GpB212MpB212FpB2129pB012Fn0112M01020101f0O1pB212FpB212MpB212EpB2129pB012En0112M01020101f0O1pB212EpB212MpB212DpB2129pB012Dn0112M01020101f0O1pB212DpB212MpB212CpB2129pB012Cn0112M01020101f0O1pB212CpB212MpB212BpB2129pB012Bn0112M01020101f0O1pB212BpB212MpB2120pB2129pB0120n0112M01020101f0O1pB2120pB212MQ1;Q1:Q1<g00P^g00R;S3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dQ3dg00RZO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Q16f0O3Q1AO3Q2dO2eQ1;Q1:Q1<g00S9f0O1Q1AO3Q23Q1?f0O2O2epB0122o").
Qed.

Lemma read_all_refused_iff :
  forall n, read_all_ok n = RaLimit <-> sz_refused n = true.
Proof.
  intros n. unfold sz_refused. rewrite Z.leb_le. apply read_all_limit_iff.
Qed.

(** Below the limit the whole file is read, into a buffer whose capacity is
    the first entry of the doubling sequence [2^16, 2^17, ..., 2^26] that
    is strictly greater than the file size — never more than [MAX_INPUT],
    so live allocation is bounded by a constant, not by the input size,
    which is the property [C driver] argues the equivalence
    theorem needs. *)
Lemma read_all_below_limit :
  forall n, 0 <= n -> n < MAX_INPUT ->
  exists c, read_all_ok n = RaOk n c /\ n < c <= MAX_INPUT.
Proof.
  ltac2:(KReplay.run1 (kr_t_Harness ()) [] "p%1p%2p%3p'2g0000S10g00;4S11g00N]S12f0O2g00<KS13f1g007YS14O2g000NS15f2g000kS16g001IS17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17g001nS18O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S19O1S1:O2g002SS1;g0033S1<Q1;f0O2S1=g003MS1>Q1;Q15f3Q1:O2f0O3Q1;Q1>Q1;Q15f5Q1:O2f0O3g00T[S1?Q10Q10g00<0S1@Q1>g004@S1AQ1;Q1Af2g005^S1Bf7Q1:O2S1CQ1;Q1Ag007<S1DQ14Q1:O2S1Eg0099S1FQ1;Q1AQ15f7g00:WS1GQ1:Q16Q17Q18O1O1S1HO2S1IO2S1JQ1Bf7Q1IO2Q1;Q1AQ1DQ14Q1IO2S1KQ1FQ1;Q1AQ15f7Q1GQ1IQ1HO2S1LO2Q1Bf7Q1LO2Q1;Q1AQ1DQ14Q1LO2S1MQ1FQ1;Q1AQ15f7Q1GQ1LQ1HO2S1NO2Q1Bf7Q1NO2Q1;Q1AQ1DQ14Q1NO2S1OQ1FQ1;Q1AQ15f7Q1GQ1NQ1HO2S1PO2Q1Bf7Q1PO2Q1;Q1AQ1DQ14Q1PO2S1QQ1FQ1;Q1AQ15f7Q1GQ1PQ1HO2S1RO2Q1Bf7Q1RO2Q1;Q1AQ1DQ14Q1RO2S1SQ1FQ1;Q1AQ15f7Q1GQ1RQ1HO2S1TO2Q1Bf7Q1TO2Q1;Q1AQ1DQ14Q1TO2S1UQ1FQ1;Q1AQ15f7Q1GQ1TQ1HO2S1VO2Q1Bf7Q1VO2Q1;Q1AQ1DQ14Q1VO2S1WQ1FQ1;Q1AQ15f7Q1GQ1VQ1HO2S1XO2Q1Bf7Q1XO2Q1;Q1AQ1DQ14Q1XO2S1YQ1FQ1;Q1AQ15f7Q1GQ1XQ1HO2S1ZO2Q1Bf7Q1ZO2Q1;Q1AQ1DQ14Q1ZO2S1[Q1FQ1;Q1AQ15f7Q1GQ1ZQ1HO2S1\O2Q1Bf7Q1\O2Q1;Q1AQ1DQ14Q1\O2S1]Q1FQ1;Q1AQ15f7Q1GQ1\Q1HO2S1^O2Q1Bf7Q1^O2Q1;Q1AQ1DQ14Q1^O2S1_Q1FQ1;Q1AQ15f7Q1GQ1^Q1HO2S1`O2Q1Bf7Q1`O2Q1;Q1AQ1DQ14Q1`O2S1aQ1FQ1;Q1AQ15f7Q1GQ1`Q1HO2S1bO2Q1Bf7Q1bO2Q1;Q1AQ1DQ14Q1bO2S1cQ1FQ1;Q1AQ15f7Q1GQ1bQ1HO2S1dO2Q1Bf7Q1dO2Q1;Q1AQ1DQ14Q1dO2S1eQ1FQ1;Q1AQ15f7Q1GQ1dQ1HO2S1fO2Q1Bf7Q1fO2Q1;Q1AQ1DQ14Q1fO2S1gQ1FQ1;Q1AQ15f7Q1GQ1fQ1HO2S1hO2Q1Bf7Q1hO2Q1;Q1AQ1DQ14Q1hO2S1iQ1FQ1;Q1AQ15f7Q1GQ1hQ1HO2S1jO2Q1Bf7Q1jO2Q1;Q1AQ1DQ14Q1jO2S1kQ1FQ1;Q1AQ15f7Q1GQ1jQ1HO2S1lO2Q1Bf7Q1lO2Q1;Q1AQ1DQ14Q1lO2S1mQ1FQ1;Q1AQ15f7Q1GQ1lQ1HO2S1nO2Q1Bf7Q1nO2Q1;Q1AQ1DQ14Q1nO2S1oQ1FQ1;Q1AQ15f7Q1GQ1nQ1HO2S1pO2Q1Bf7Q1pO2Q1;Q1AQ1DQ14Q1pO2S1qQ1FQ1;Q1AQ15f7Q1GQ1pQ1HO2S1rO2Q1Bf7Q1rO2Q1;Q1AQ1DQ14Q1rO2S1sQ1FQ1;Q1AQ15f7Q1GQ1rQ1HO2S1tO2Q1Bf7Q1tO2Q1;Q1AQ1DQ14Q1tO2S1uQ1FQ1;Q1AQ15f7Q1GQ1tQ1HO2S1vO2Q1Bf7Q1vO2Q1;Q1AQ1DQ14Q1vO2S1wQ1FQ1;Q1AQ15f7Q1GQ1vQ1HO2S1xO2Q1Bf7Q1xO2Q1;Q1AQ1DQ14Q1xO2S1yQ1FQ1;Q1AQ15f7Q1GQ1xQ1HO2S1zO2Q1Bf7Q1zO2Q1;Q1AQ1DQ14Q1zO2S1{Q1FQ1;Q1AQ15f7Q1GQ1zQ1HO2S1|O2Q1Bf7Q1|O2Q1;Q1AQ1DQ14Q1|O2S1}Q1FQ1;Q1AQ15f7Q1GQ1|Q1HO2S1~O2Q1Bf7Q1~O2Q1;Q1AQ1DQ14Q1~O2S20Q1FQ1;Q1AQ15f7Q1GQ1~Q1HO2S21O2Q1Bf7Q21O2Q1;Q1AQ1DQ14Q21O2S22Q1FQ1;Q1AQ15f7Q1GQ21Q1HO2S23O2Q1Bf7Q23O2Q1;Q1AQ1DQ14Q23O2S24Q1FQ1;Q1AQ15f7Q1GQ23Q1HO2S25O2Q1Bf7Q25O2Q1;Q1AQ1DQ14Q25O2S26Q1FQ1;Q1AQ15f7Q1GQ25Q1HO2S27O2Q1Bf7Q27O2Q1;Q1AQ1DQ14Q27O2Q1FQ1Fn0100000020000S28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bf7f0O2O3Q1@Q13f7f0O2Q11f0Q16Q17Q17Q17Q17Q17Q17Q17Q17Q17Q17Q19O1O1O1O1O1O1O1O1O1O1O1S29O2S2:O2O2i201cpB0120O2i211EpB1121f1Q1>Q1;Q15f4Q1:O2S2;g00;PS2<O3Q10Q10Q1@Q1>Q1;Q15f1f0O2S2=Q2<O3Q13f2f1O2pB1000S2>Q13f1f0O2Q1>Q1;Q15f2f1O2S2?Q2<O3S2@pB1000Q2@Q13f3f2O2pB1000g00<gf1f0O2f1n2001000000120000000i221mpB0122i231npB0123S2AQ10Q10Q2>pB1122pB1123S2Bf0f6Q1:f1O3S2CQ13f6Q1:O2g00U5S2DQ10Q10Q1@Q1>Q1AQ1Bf8Q1:O2Q1Bf8f0O2O3Q1@Q13f8f0O2Q2:O2O2pB0120Q1:g00=GS2EQ1>Q1AQ1CQ1CO3Q1@Q13f7Q1:O2Q11Q1:Q29O2S2FO2Q1<Q1AQ1CO2Q10g00A_S2Gg00B?S2HO1g00BkS2IQ2HO1g00CKQ10f1O2S2Jg00CiS2KQ10O1g00DGS2Lg00DkS2MQ10O1g00EVS2Ng00F5S2OQ2Og00FUS2Pg00G5S2QQ2MQ10O1Q2NQ2OQ2OQ2Pg00GYS2RQ10g00INQ10Q18O2S2Sg00K3S2Tg00HDS2UQ10Q1:O2S2VO4g00J1S2WO7S2Xg00JQS2YQ2OO1g00UOS2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ2XQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2Vg00HgS2[Q2UQ10Q29O2S2\O4Q2WO7O7O8g00L>Q2MQ10O1Q2PO2S2]g00L`f0f2Q1<Q1;Q2<O2Q1>Q1;g00MRf0f2O2Q2<O3dg00N>Q10Q12f1O3O4S2^i244__ffpB2124i258__varmappB2125i265__witpB2126i274__x1pB0127Q10Q13f0Q1:O2Q1@Q13f1Q1:O2Q2FO2pB1000pB1127f0f8f1O2i287__arithpB2128O4O4pB2121i291HpB2129pB0121Q1>Q1;Q2;g00O;S2_O3Q10Q10Q1@Q1>Q1;Q2=Q2_O3Q11f1f2O2pB1000S2`Q11f0f1O2Q1>Q1;Q2?Q2_O3S2apB1000Q2aQ11f2f3O2pB1000g00O[f1f0O2f1n2001000000120000000i2:1ypB012:i2;1xpB012;S2bQ10Q10Q2`pB112:pB112;S2cQ2CQ11Q1:f6O2Q1JQ1;Q1=Q1>Q1;Q15f8Q1IO2f0O3Q1;Q1>Q1;Q15f:Q1IO2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1Af2Q1Bf<Q1IO2S2dQ1;Q1AQ1KQ1FQ1;Q1AQ15f<Q1LO2S2eQ1Bf<Q1LO2Q1;Q1AQ1MQ1FQ1;Q1AQ15f<Q1NO2Q1Bf<Q1NO2Q1;Q1AQ1OQ1FQ1;Q1AQ15f<Q1PO2Q1Bf<Q1PO2Q1;Q1AQ1QQ1FQ1;Q1AQ15f<Q1RO2Q1Bf<Q1RO2Q1;Q1AQ1SQ1FQ1;Q1AQ15f<Q1TO2Q1Bf<Q1TO2Q1;Q1AQ1UQ1FQ1;Q1AQ15f<Q1VO2Q1Bf<Q1VO2Q1;Q1AQ1WQ1FQ1;Q1AQ15f<Q1XO2Q1Bf<Q1XO2Q1;Q1AQ1YQ1FQ1;Q1AQ15f<Q1ZO2Q1Bf<Q1ZO2Q1;Q1AQ1[Q1FQ1;Q1AQ15f<Q1\O2Q1Bf<Q1\O2Q1;Q1AQ1]Q1FQ1;Q1AQ15f<Q1^O2Q1Bf<Q1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15f<Q1`O2Q1Bf<Q1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15f<Q1bO2Q1Bf<Q1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15f<Q1dO2Q1Bf<Q1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15f<Q1fO2Q1Bf<Q1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15f<Q1hO2Q1Bf<Q1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15f<Q1jO2Q1Bf<Q1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15f<Q1lO2Q1Bf<Q1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15f<Q1nO2Q1Bf<Q1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15f<Q1pO2Q1Bf<Q1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15f<Q1rO2Q1Bf<Q1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15f<Q1tO2Q1Bf<Q1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15f<Q1vO2Q1Bf<Q1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15f<Q1xO2Q1Bf<Q1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15f<Q1zO2Q1Bf<Q1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15f<Q1|O2Q1Bf<Q1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15f<Q1~O2Q1Bf<Q1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15f<Q21O2Q1Bf<Q21O2Q1;Q1AQ22Q1FQ1;Q1AQ15f<Q23O2Q1Bf<Q23O2Q1;Q1AQ24Q1FQ1;Q1AQ15f<Q25O2Q1Bf<Q25O2Q1;Q1AQ26Q1FQ1;Q1AQ15f<Q27O2Q1Bf<Q27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bf<f0O2O3Q1@Q13f<f0O2Q2:O2O2pB0120O2i2<2E0pB112<f1Q1>Q1;Q15f9Q1IO2S2fQ2<O3Q2AQ2Bf0f;Q1If1O3S2gQ13f;Q1IO2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1Bf=Q1IO2n0100000020000Q1Bf=f0O2O3Q1@Q13f=f0O2Q2:O2O2pB0120Q1IQ2EQ1>Q1AQ1;Q1AQ1EQ1FQ2dn0100000020000Q2dO3Q1@Q13f<Q1IO2Q11Q1IQ29O2S2hO2Q1<Q1AQ2dO2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2Tg00P;S2iQ10Q2VQ2UQ10Q1HO2S2jO3S2kO4Q2WO7S2lQ2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ2lQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2kQ2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q1IO2Q1@Q13f1Q1IO2Q2hO2pB1000pB1127f0f=f1O2pB2128O4O4pB212<pB2129pB012<Q1>Q1;Q2fQ2_O3Q2bQ2cQ2gQ11Q1If;O2Q2eQ1;Q1=Q1>Q1;Q15f=Q1LO2f0O3Q1;Q1>Q1;Q15f?Q1LO2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1Af2Q1BfAQ1LO2S2mQ1;Q1AQ1MQ1FQ1;Q1AQ15fAQ1NO2S2nQ1BfAQ1NO2Q1;Q1AQ1OQ1FQ1;Q1AQ15fAQ1PO2Q1BfAQ1PO2Q1;Q1AQ1QQ1FQ1;Q1AQ15fAQ1RO2Q1BfAQ1RO2Q1;Q1AQ1SQ1FQ1;Q1AQ15fAQ1TO2Q1BfAQ1TO2Q1;Q1AQ1UQ1FQ1;Q1AQ15fAQ1VO2Q1BfAQ1VO2Q1;Q1AQ1WQ1FQ1;Q1AQ15fAQ1XO2Q1BfAQ1XO2Q1;Q1AQ1YQ1FQ1;Q1AQ15fAQ1ZO2Q1BfAQ1ZO2Q1;Q1AQ1[Q1FQ1;Q1AQ15fAQ1\O2Q1BfAQ1\O2Q1;Q1AQ1]Q1FQ1;Q1AQ15fAQ1^O2Q1BfAQ1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15fAQ1`O2Q1BfAQ1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15fAQ1bO2Q1BfAQ1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15fAQ1dO2Q1BfAQ1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15fAQ1fO2Q1BfAQ1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15fAQ1hO2Q1BfAQ1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15fAQ1jO2Q1BfAQ1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15fAQ1lO2Q1BfAQ1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15fAQ1nO2Q1BfAQ1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15fAQ1pO2Q1BfAQ1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15fAQ1rO2Q1BfAQ1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15fAQ1tO2Q1BfAQ1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15fAQ1vO2Q1BfAQ1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15fAQ1xO2Q1BfAQ1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15fAQ1zO2Q1BfAQ1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15fAQ1|O2Q1BfAQ1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15fAQ1~O2Q1BfAQ1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15fAQ21O2Q1BfAQ21O2Q1;Q1AQ22Q1FQ1;Q1AQ15fAQ23O2Q1BfAQ23O2Q1;Q1AQ24Q1FQ1;Q1AQ15fAQ25O2Q1BfAQ25O2Q1;Q1AQ26Q1FQ1;Q1AQ15fAQ27O2Q1BfAQ27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1BfAf0O2O3Q1@Q13fAf0O2Q2:O2O2pB0120O2i2=2E1pB112=f1Q1>Q1;Q15f>Q1LO2S2oQ2<O3Q2AQ2Bf0f@Q1Lf1O3S2pQ13f@Q1LO2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1BfBQ1LO2n0100000020000n0100000020001Q1BfBf0O2O3Q1@Q13fBf0O2Q2:O2O2pB0120Q1LQ2EQ1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ2mn0100000020000n0100000020001Q2mO3Q1@Q13fAQ1LO2Q11Q1LQ29O2S2qO2Q1<Q1AQ2mO2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2iQ10Q2kQ2jO3S2rO4Q2WO7S2sQ2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ2sQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2rQ2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q1LO2Q1@Q13f1Q1LO2Q2qO2pB1000pB1127f0fBf1O2pB2128O4O4pB212=pB2129pB012=Q1>Q1;Q2oQ2_O3Q2bQ2cQ2pQ11Q1Lf@O2Q2nQ1;Q1=Q1>Q1;Q15fBQ1NO2f0O3Q1;Q1>Q1;Q15fDQ1NO2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1Af2Q1BfFQ1NO2S2tQ1;Q1AQ1OQ1FQ1;Q1AQ15fFQ1PO2S2uQ1BfFQ1PO2Q1;Q1AQ1QQ1FQ1;Q1AQ15fFQ1RO2Q1BfFQ1RO2Q1;Q1AQ1SQ1FQ1;Q1AQ15fFQ1TO2Q1BfFQ1TO2Q1;Q1AQ1UQ1FQ1;Q1AQ15fFQ1VO2Q1BfFQ1VO2Q1;Q1AQ1WQ1FQ1;Q1AQ15fFQ1XO2Q1BfFQ1XO2Q1;Q1AQ1YQ1FQ1;Q1AQ15fFQ1ZO2Q1BfFQ1ZO2Q1;Q1AQ1[Q1FQ1;Q1AQ15fFQ1\O2Q1BfFQ1\O2Q1;Q1AQ1]Q1FQ1;Q1AQ15fFQ1^O2Q1BfFQ1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15fFQ1`O2Q1BfFQ1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15fFQ1bO2Q1BfFQ1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15fFQ1dO2Q1BfFQ1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15fFQ1fO2Q1BfFQ1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15fFQ1hO2Q1BfFQ1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15fFQ1jO2Q1BfFQ1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15fFQ1lO2Q1BfFQ1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15fFQ1nO2Q1BfFQ1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15fFQ1pO2Q1BfFQ1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15fFQ1rO2Q1BfFQ1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15fFQ1tO2Q1BfFQ1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15fFQ1vO2Q1BfFQ1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15fFQ1xO2Q1BfFQ1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15fFQ1zO2Q1BfFQ1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15fFQ1|O2Q1BfFQ1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15fFQ1~O2Q1BfFQ1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15fFQ21O2Q1BfFQ21O2Q1;Q1AQ22Q1FQ1;Q1AQ15fFQ23O2Q1BfFQ23O2Q1;Q1AQ24Q1FQ1;Q1AQ15fFQ25O2Q1BfFQ25O2Q1;Q1AQ26Q1FQ1;Q1AQ15fFQ27O2Q1BfFQ27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1BfFf0O2O3Q1@Q13fFf0O2Q2:O2O2pB0120O2i2>2E2pB112>f1Q1>Q1;Q15fCQ1NO2S2vQ2<O3Q2AQ2Bf0fEQ1Nf1O3S2wQ13fEQ1NO2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1BfGQ1NO2n0100000020000n0100000020001n0100000020001Q1BfGf0O2O3Q1@Q13fGf0O2Q2:O2O2pB0120Q1NQ2EQ1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ2tn0100000020000n0100000020001n0100000020001Q2tO3Q1@Q13fFQ1NO2Q11Q1NQ29O2S2xO2Q1<Q1AQ2tO2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2iQ10Q2rQ2jO3S2yO4Q2WO7S2zQ2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ2zQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2yQ2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q1NO2Q1@Q13f1Q1NO2Q2xO2pB1000pB1127f0fGf1O2pB2128O4O4pB212>pB2129pB012>Q1>Q1;Q2vQ2_O3Q2bQ2cQ2wQ11Q1NfEO2Q2uQ1;Q1=Q1>Q1;Q15fGQ1PO2f0O3Q1;Q1>Q1;Q15fIQ1PO2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1Af2Q1BfKQ1PO2S2{Q1;Q1AQ1QQ1FQ1;Q1AQ15fKQ1RO2S2|Q1BfKQ1RO2Q1;Q1AQ1SQ1FQ1;Q1AQ15fKQ1TO2Q1BfKQ1TO2Q1;Q1AQ1UQ1FQ1;Q1AQ15fKQ1VO2Q1BfKQ1VO2Q1;Q1AQ1WQ1FQ1;Q1AQ15fKQ1XO2Q1BfKQ1XO2Q1;Q1AQ1YQ1FQ1;Q1AQ15fKQ1ZO2Q1BfKQ1ZO2Q1;Q1AQ1[Q1FQ1;Q1AQ15fKQ1\O2Q1BfKQ1\O2Q1;Q1AQ1]Q1FQ1;Q1AQ15fKQ1^O2Q1BfKQ1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15fKQ1`O2Q1BfKQ1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15fKQ1bO2Q1BfKQ1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15fKQ1dO2Q1BfKQ1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15fKQ1fO2Q1BfKQ1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15fKQ1hO2Q1BfKQ1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15fKQ1jO2Q1BfKQ1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15fKQ1lO2Q1BfKQ1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15fKQ1nO2Q1BfKQ1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15fKQ1pO2Q1BfKQ1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15fKQ1rO2Q1BfKQ1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15fKQ1tO2Q1BfKQ1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15fKQ1vO2Q1BfKQ1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15fKQ1xO2Q1BfKQ1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15fKQ1zO2Q1BfKQ1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15fKQ1|O2Q1BfKQ1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15fKQ1~O2Q1BfKQ1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15fKQ21O2Q1BfKQ21O2Q1;Q1AQ22Q1FQ1;Q1AQ15fKQ23O2Q1BfKQ23O2Q1;Q1AQ24Q1FQ1;Q1AQ15fKQ25O2Q1BfKQ25O2Q1;Q1AQ26Q1FQ1;Q1AQ15fKQ27O2Q1BfKQ27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001Q1BfKf0O2O3Q1@Q13fKf0O2Q2:O2O2pB0120O2i2?2E3pB112?f1Q1>Q1;Q15fHQ1PO2S2}Q2<O3Q2AQ2Bf0fJQ1Pf1O3S2~Q13fJQ1PO2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1BfLQ1PO2n0100000020001n0100000020001n0100000020001n0100000020001Q1BfLf0O2O3Q1@Q13fLf0O2Q2:O2O2pB0120Q1PQ2EQ1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ2{n0100000020001n0100000020001n0100000020001n0100000020001Q2{O3Q1@Q13fKQ1PO2Q11Q1PQ29O2S30O2Q1<Q1AQ2{O2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2iQ10Q2yQ2jO3S31O4Q2WO7S32Q2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ32Q2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q31Q2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q1PO2Q1@Q13f1Q1PO2Q30O2pB1000pB1127f0fLf1O2pB2128O4O4pB212?pB2129pB012?Q1>Q1;Q2}Q2_O3Q2bQ2cQ2~Q11Q1PfJO2Q2|Q1;Q1=Q1>Q1;Q15fLQ1RO2f0O3Q1;Q1>Q1;Q15fNQ1RO2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1Af2Q1BfPQ1RO2S33Q1;Q1AQ1SQ1FQ1;Q1AQ15fPQ1TO2S34Q1BfPQ1TO2Q1;Q1AQ1UQ1FQ1;Q1AQ15fPQ1VO2Q1BfPQ1VO2Q1;Q1AQ1WQ1FQ1;Q1AQ15fPQ1XO2Q1BfPQ1XO2Q1;Q1AQ1YQ1FQ1;Q1AQ15fPQ1ZO2Q1BfPQ1ZO2Q1;Q1AQ1[Q1FQ1;Q1AQ15fPQ1\O2Q1BfPQ1\O2Q1;Q1AQ1]Q1FQ1;Q1AQ15fPQ1^O2Q1BfPQ1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15fPQ1`O2Q1BfPQ1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15fPQ1bO2Q1BfPQ1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15fPQ1dO2Q1BfPQ1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15fPQ1fO2Q1BfPQ1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15fPQ1hO2Q1BfPQ1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15fPQ1jO2Q1BfPQ1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15fPQ1lO2Q1BfPQ1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15fPQ1nO2Q1BfPQ1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15fPQ1pO2Q1BfPQ1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15fPQ1rO2Q1BfPQ1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15fPQ1tO2Q1BfPQ1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15fPQ1vO2Q1BfPQ1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15fPQ1xO2Q1BfPQ1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15fPQ1zO2Q1BfPQ1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15fPQ1|O2Q1BfPQ1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15fPQ1~O2Q1BfPQ1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15fPQ21O2Q1BfPQ21O2Q1;Q1AQ22Q1FQ1;Q1AQ15fPQ23O2Q1BfPQ23O2Q1;Q1AQ24Q1FQ1;Q1AQ15fPQ25O2Q1BfPQ25O2Q1;Q1AQ26Q1FQ1;Q1AQ15fPQ27O2Q1BfPQ27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1BfPf0O2O3Q1@Q13fPf0O2Q2:O2O2pB0120O2i2@2E4pB112@f1Q1>Q1;Q15fMQ1RO2S35Q2<O3Q2AQ2Bf0fOQ1Rf1O3S36Q13fOQ1RO2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1BfQQ1RO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1BfQf0O2O3Q1@Q13fQf0O2Q2:O2O2pB0120Q1RQ2EQ1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ33n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q33O3Q1@Q13fPQ1RO2Q11Q1RQ29O2S37O2Q1<Q1AQ33O2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2iQ10Q31Q2jO3S38O4Q2WO7S39Q2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ39Q2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q38Q2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q1RO2Q1@Q13f1Q1RO2Q37O2pB1000pB1127f0fQf1O2pB2128O4O4pB212@pB2129pB012@Q1>Q1;Q35Q2_O3Q2bQ2cQ36Q11Q1RfOO2Q34Q1;Q1=Q1>Q1;Q15fQQ1TO2f0O3Q1;Q1>Q1;Q15fSQ1TO2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1Af2Q1BfUQ1TO2S3:Q1;Q1AQ1UQ1FQ1;Q1AQ15fUQ1VO2S3;Q1BfUQ1VO2Q1;Q1AQ1WQ1FQ1;Q1AQ15fUQ1XO2Q1BfUQ1XO2Q1;Q1AQ1YQ1FQ1;Q1AQ15fUQ1ZO2Q1BfUQ1ZO2Q1;Q1AQ1[Q1FQ1;Q1AQ15fUQ1\O2Q1BfUQ1\O2Q1;Q1AQ1]Q1FQ1;Q1AQ15fUQ1^O2Q1BfUQ1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15fUQ1`O2Q1BfUQ1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15fUQ1bO2Q1BfUQ1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15fUQ1dO2Q1BfUQ1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15fUQ1fO2Q1BfUQ1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15fUQ1hO2Q1BfUQ1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15fUQ1jO2Q1BfUQ1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15fUQ1lO2Q1BfUQ1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15fUQ1nO2Q1BfUQ1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15fUQ1pO2Q1BfUQ1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15fUQ1rO2Q1BfUQ1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15fUQ1tO2Q1BfUQ1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15fUQ1vO2Q1BfUQ1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15fUQ1xO2Q1BfUQ1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15fUQ1zO2Q1BfUQ1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15fUQ1|O2Q1BfUQ1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15fUQ1~O2Q1BfUQ1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15fUQ21O2Q1BfUQ21O2Q1;Q1AQ22Q1FQ1;Q1AQ15fUQ23O2Q1BfUQ23O2Q1;Q1AQ24Q1FQ1;Q1AQ15fUQ25O2Q1BfUQ25O2Q1;Q1AQ26Q1FQ1;Q1AQ15fUQ27O2Q1BfUQ27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1BfUf0O2O3Q1@Q13fUf0O2Q2:O2O2pB0120O2i2A2E5pB112Af1Q1>Q1;Q15fRQ1TO2S3<Q2<O3Q2AQ2Bf0fTQ1Tf1O3S3=Q13fTQ1TO2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1BfVQ1TO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1BfVf0O2O3Q1@Q13fVf0O2Q2:O2O2pB0120Q1TQ2EQ1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ3:n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q3:O3Q1@Q13fUQ1TO2Q11Q1TQ29O2S3>O2Q1<Q1AQ3:O2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2iQ10Q38Q2jO3S3?O4Q2WO7S3@Q2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ3@Q2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q3?Q2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q1TO2Q1@Q13f1Q1TO2Q3>O2pB1000pB1127f0fVf1O2pB2128O4O4pB212ApB2129pB012AQ1>Q1;Q3<Q2_O3Q2bQ2cQ3=Q11Q1TfTO2Q3;Q1;Q1=Q1>Q1;Q15fVQ1VO2f0O3Q1;Q1>Q1;Q15fXQ1VO2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1Af2Q1BfZQ1VO2S3AQ1;Q1AQ1WQ1FQ1;Q1AQ15fZQ1XO2S3BQ1BfZQ1XO2Q1;Q1AQ1YQ1FQ1;Q1AQ15fZQ1ZO2Q1BfZQ1ZO2Q1;Q1AQ1[Q1FQ1;Q1AQ15fZQ1\O2Q1BfZQ1\O2Q1;Q1AQ1]Q1FQ1;Q1AQ15fZQ1^O2Q1BfZQ1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15fZQ1`O2Q1BfZQ1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15fZQ1bO2Q1BfZQ1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15fZQ1dO2Q1BfZQ1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15fZQ1fO2Q1BfZQ1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15fZQ1hO2Q1BfZQ1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15fZQ1jO2Q1BfZQ1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15fZQ1lO2Q1BfZQ1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15fZQ1nO2Q1BfZQ1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15fZQ1pO2Q1BfZQ1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15fZQ1rO2Q1BfZQ1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15fZQ1tO2Q1BfZQ1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15fZQ1vO2Q1BfZQ1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15fZQ1xO2Q1BfZQ1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15fZQ1zO2Q1BfZQ1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15fZQ1|O2Q1BfZQ1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15fZQ1~O2Q1BfZQ1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15fZQ21O2Q1BfZQ21O2Q1;Q1AQ22Q1FQ1;Q1AQ15fZQ23O2Q1BfZQ23O2Q1;Q1AQ24Q1FQ1;Q1AQ15fZQ25O2Q1BfZQ25O2Q1;Q1AQ26Q1FQ1;Q1AQ15fZQ27O2Q1BfZQ27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1BfZf0O2O3Q1@Q13fZf0O2Q2:O2O2pB0120O2i2B2E6pB112Bf1Q1>Q1;Q15fWQ1VO2S3CQ2<O3Q2AQ2Bf0fYQ1Vf1O3S3DQ13fYQ1VO2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1Bf[Q1VO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bf[f0O2O3Q1@Q13f[f0O2Q2:O2O2pB0120Q1VQ2EQ1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ3An0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q3AO3Q1@Q13fZQ1VO2Q11Q1VQ29O2S3EO2Q1<Q1AQ3AO2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2iQ10Q3?Q2jO3S3FO4Q2WO7S3GQ2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ3GQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q3FQ2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q1VO2Q1@Q13f1Q1VO2Q3EO2pB1000pB1127f0f[f1O2pB2128O4O4pB212BpB2129pB012BQ1>Q1;Q3CQ2_O3Q2bQ2cQ3DQ11Q1VfYO2Q3BQ1;Q1=Q1>Q1;Q15f[Q1XO2f0O3Q1;Q1>Q1;Q15f]Q1XO2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ1;Q1Af2Q1Bf_Q1XO2S3HQ1;Q1AQ1YQ1FQ1;Q1AQ15f_Q1ZO2S3IQ1Bf_Q1ZO2Q1;Q1AQ1[Q1FQ1;Q1AQ15f_Q1\O2Q1Bf_Q1\O2Q1;Q1AQ1]Q1FQ1;Q1AQ15f_Q1^O2Q1Bf_Q1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15f_Q1`O2Q1Bf_Q1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15f_Q1bO2Q1Bf_Q1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15f_Q1dO2Q1Bf_Q1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15f_Q1fO2Q1Bf_Q1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15f_Q1hO2Q1Bf_Q1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15f_Q1jO2Q1Bf_Q1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15f_Q1lO2Q1Bf_Q1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15f_Q1nO2Q1Bf_Q1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15f_Q1pO2Q1Bf_Q1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15f_Q1rO2Q1Bf_Q1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15f_Q1tO2Q1Bf_Q1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15f_Q1vO2Q1Bf_Q1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15f_Q1xO2Q1Bf_Q1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15f_Q1zO2Q1Bf_Q1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15f_Q1|O2Q1Bf_Q1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15f_Q1~O2Q1Bf_Q1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15f_Q21O2Q1Bf_Q21O2Q1;Q1AQ22Q1FQ1;Q1AQ15f_Q23O2Q1Bf_Q23O2Q1;Q1AQ24Q1FQ1;Q1AQ15f_Q25O2Q1Bf_Q25O2Q1;Q1AQ26Q1FQ1;Q1AQ15f_Q27O2Q1Bf_Q27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bf_f0O2O3Q1@Q13f_f0O2Q2:O2O2pB0120O2i2C2E7pB112Cf1Q1>Q1;Q15f\Q1XO2S3JQ2<O3Q2AQ2Bf0f^Q1Xf1O3S3KQ13f^Q1XO2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ1Bf`Q1XO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bf`f0O2O3Q1@Q13f`f0O2Q2:O2O2pB0120Q1XQ2EQ1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ3Hn0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q3HO3Q1@Q13f_Q1XO2Q11Q1XQ29O2S3LO2Q1<Q1AQ3HO2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2iQ10Q3FQ2jO3S3MO4Q2WO7S3NQ2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ3NQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q3MQ2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q1XO2Q1@Q13f1Q1XO2Q3LO2pB1000pB1127f0f`f1O2pB2128O4O4pB212CpB2129pB012CQ1>Q1;Q3JQ2_O3Q2bQ2cQ3KQ11Q1Xf^O2Q3IQ1;Q1=Q1>Q1;Q15f`Q1ZO2f0O3Q1;Q1>Q1;Q15fbQ1ZO2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ1;Q1AQ1YQ1FQ1;Q1Af2Q1BfdQ1ZO2S3OQ1;Q1AQ1[Q1FQ1;Q1AQ15fdQ1\O2S3PQ1BfdQ1\O2Q1;Q1AQ1]Q1FQ1;Q1AQ15fdQ1^O2Q1BfdQ1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15fdQ1`O2Q1BfdQ1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15fdQ1bO2Q1BfdQ1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15fdQ1dO2Q1BfdQ1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15fdQ1fO2Q1BfdQ1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15fdQ1hO2Q1BfdQ1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15fdQ1jO2Q1BfdQ1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15fdQ1lO2Q1BfdQ1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15fdQ1nO2Q1BfdQ1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15fdQ1pO2Q1BfdQ1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15fdQ1rO2Q1BfdQ1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15fdQ1tO2Q1BfdQ1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15fdQ1vO2Q1BfdQ1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15fdQ1xO2Q1BfdQ1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15fdQ1zO2Q1BfdQ1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15fdQ1|O2Q1BfdQ1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15fdQ1~O2Q1BfdQ1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15fdQ21O2Q1BfdQ21O2Q1;Q1AQ22Q1FQ1;Q1AQ15fdQ23O2Q1BfdQ23O2Q1;Q1AQ24Q1FQ1;Q1AQ15fdQ25O2Q1BfdQ25O2Q1;Q1AQ26Q1FQ1;Q1AQ15fdQ27O2Q1BfdQ27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bfdf0O2O3Q1@Q13fdf0O2Q2:O2O2pB0120O2i2D2E8pB112Df1Q1>Q1;Q15faQ1ZO2S3QQ2<O3Q2AQ2Bf0fcQ1Zf1O3S3RQ13fcQ1ZO2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ1;Q1AQ1YQ1FQ1BfeQ1ZO2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bfef0O2O3Q1@Q13fef0O2Q2:O2O2pB0120Q1ZQ2EQ1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ1;Q1AQ1YQ1FQ3On0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q3OO3Q1@Q13fdQ1ZO2Q11Q1ZQ29O2S3SO2Q1<Q1AQ3OO2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2iQ10Q3MQ2jO3S3TO4Q2WO7S3UQ2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ3UQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q3TQ2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q1ZO2Q1@Q13f1Q1ZO2Q3SO2pB1000pB1127f0fef1O2pB2128O4O4pB212DpB2129pB012DQ1>Q1;Q3QQ2_O3Q2bQ2cQ3RQ11Q1ZfcO2Q3PQ1;Q1=Q1>Q1;Q15feQ1\O2f0O3Q1;Q1>Q1;Q15fgQ1\O2f0O3Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ1;Q1AQ1YQ1FQ1;Q1AQ1[Q1FQ1;Q1Af2Q1BfiQ1\O2S3VQ1;Q1AQ1]Q1FQ1;Q1AQ15fiQ1^O2Q1BfiQ1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15fiQ1`O2Q1BfiQ1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15fiQ1bO2Q1BfiQ1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15fiQ1dO2Q1BfiQ1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15fiQ1fO2Q1BfiQ1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15fiQ1hO2Q1BfiQ1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15fiQ1jO2Q1BfiQ1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15fiQ1lO2Q1BfiQ1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15fiQ1nO2Q1BfiQ1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15fiQ1pO2Q1BfiQ1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15fiQ1rO2Q1BfiQ1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15fiQ1tO2Q1BfiQ1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15fiQ1vO2Q1BfiQ1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15fiQ1xO2Q1BfiQ1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15fiQ1zO2Q1BfiQ1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15fiQ1|O2Q1BfiQ1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15fiQ1~O2Q1BfiQ1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15fiQ21O2Q1BfiQ21O2Q1;Q1AQ22Q1FQ1;Q1AQ15fiQ23O2Q1BfiQ23O2Q1;Q1AQ24Q1FQ1;Q1AQ15fiQ25O2Q1BfiQ25O2Q1;Q1AQ26Q1FQ1;Q1AQ15fiQ27O2Q1BfiQ27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bfif0O2O3Q1@Q13fif0O2Q2:O2O2pB0120O2i2E2E9pB112Ef1Q1>Q1;Q15ffQ1\O2S3WQ2<O3Q2AQ2Bf0fhQ1\f1O3S3XQ13fhQ1\O2Q2DQ10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ1;Q1AQ1YQ1FQ1;Q1AQ1[Q1FQ1BfjQ1\O2n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bfjf0O2O3Q1@Q13fjf0O2Q2:O2O2pB0120Q1\Q2EQ1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ1;Q1AQ1YQ1FQ1;Q1AQ1[Q1FQ3Vn0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q3VO3Q1@Q13fiQ1\O2Q11Q1\Q29O2S3YO2Q1<Q1AQ3VO2Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2\O4Q2WO7S3ZQ2YQ2OO1Q2ZQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q2SQ2TQ2iQ10Q3TQ2jO3S3[O4Q2WO7Q2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q3[Q2[Q2\O4Q2WO7O7O8Q2]Q2^pB2124pB2125pB2126pB0127Q10Q13f0Q29O2Q1@Q13f1Q1\O2Q3YO2pB1000pB1127f0fjfhO2pB2128O4O4pB212EpB2129pB012EQ1>Q1;Q3WQ2_O3Q2bQ2cQ3XQ11Q1\fhO2p-0Q10Q2GQ2HO1Q2IQ2HO1Q2JQ2KQ10O1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ2QQ2MQ10O1Q2NQ2OQ2OQ2PQ2RQ10Q3[Q2[Q2SO4Q2WO7Q2YQ2OO1Q2LQ2MQ10O1Q2NQ2OQ2OQ2PQ3ZQ2YQ2OO1g00KZQ2MQ10O1Q2NQ2OQ2OQ2Pf3O6O8O8Q2]Q2^pB2124pB2125pB2126pB0127i2F4__p1pB012Fp-0Q10Q11Q1\f0O2Q13f1Q29O2f3pB1000pB1000pB1127pB112Ff0Q1?Q10Q10Q1@Q1>Q1AQ1;Q1AQ1EQ1FQ1;Q1AQ1KQ1FQ1;Q1AQ1MQ1FQ1;Q1AQ1OQ1FQ1;Q1AQ1QQ1FQ1;Q1AQ1SQ1FQ1;Q1AQ1UQ1FQ1;Q1AQ1WQ1FQ1;Q1AQ1YQ1FQ1;Q1AQ1[Q1FQ1;Q1AQ1]Q1FQ1;Q1AQ15fkQ1^O2Q1BfkQ1^O2Q1;Q1AQ1_Q1FQ1;Q1AQ15fkQ1`O2Q1BfkQ1`O2Q1;Q1AQ1aQ1FQ1;Q1AQ15fkQ1bO2Q1BfkQ1bO2Q1;Q1AQ1cQ1FQ1;Q1AQ15fkQ1dO2Q1BfkQ1dO2Q1;Q1AQ1eQ1FQ1;Q1AQ15fkQ1fO2Q1BfkQ1fO2Q1;Q1AQ1gQ1FQ1;Q1AQ15fkQ1hO2Q1BfkQ1hO2Q1;Q1AQ1iQ1FQ1;Q1AQ15fkQ1jO2Q1BfkQ1jO2Q1;Q1AQ1kQ1FQ1;Q1AQ15fkQ1lO2Q1BfkQ1lO2Q1;Q1AQ1mQ1FQ1;Q1AQ15fkQ1nO2Q1BfkQ1nO2Q1;Q1AQ1oQ1FQ1;Q1AQ15fkQ1pO2Q1BfkQ1pO2Q1;Q1AQ1qQ1FQ1;Q1AQ15fkQ1rO2Q1BfkQ1rO2Q1;Q1AQ1sQ1FQ1;Q1AQ15fkQ1tO2Q1BfkQ1tO2Q1;Q1AQ1uQ1FQ1;Q1AQ15fkQ1vO2Q1BfkQ1vO2Q1;Q1AQ1wQ1FQ1;Q1AQ15fkQ1xO2Q1BfkQ1xO2Q1;Q1AQ1yQ1FQ1;Q1AQ15fkQ1zO2Q1BfkQ1zO2Q1;Q1AQ1{Q1FQ1;Q1AQ15fkQ1|O2Q1BfkQ1|O2Q1;Q1AQ1}Q1FQ1;Q1AQ15fkQ1~O2Q1BfkQ1~O2Q1;Q1AQ20Q1FQ1;Q1AQ15fkQ21O2Q1BfkQ21O2Q1;Q1AQ22Q1FQ1;Q1AQ15fkQ23O2Q1BfkQ23O2Q1;Q1AQ24Q1FQ1;Q1AQ15fkQ25O2Q1BfkQ25O2Q1;Q1AQ26Q1FQ1;Q1AQ15fkQ27O2Q1BfkQ27O2Q28n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020101n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001n0100000020001Q1Bfkf0O2O3Q1@Q13fkf0O2Q2:O2O2pB0120O2fjf1fhO4pB2128pB212EpB2129pB012Ei2G1bn0112G01020101f0O1pB212EpB212GpB212DpB2129pB012Dn0112G01020101f0O1pB212DpB212GpB212CpB2129pB012Cn0112G01020101f0O1pB212CpB212GpB212BpB2129pB012Bn0112G01020101f0O1pB212BpB212GpB212ApB2129pB012An0112G01020101f0O1pB212ApB212GpB212@pB2129pB012@n0112G01020101f0O1pB212@pB212GpB212?pB2129pB012?n0112G01020101f0O1pB212?pB212GpB212>pB2129pB012>n0112G01020101f0O1pB212>pB212GpB212=pB2129pB012=n0112G01020101f0O1pB212=pB212GpB212<pB2129pB012<n0112G01020101f0O1pB212<pB212GpB2121pB2129pB0121n0112G01020101f0O1pB2121pB212GQ1?Q10Q10Q1@Q1>Q1Ag00P^g00R;S3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\Q3\g00RZO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1Q1:f3O3Q1Bf3f0O2S3]O3Q1@Q13f3f0O2S3^Q2:O2O2pB0120O2eQ1?Q10Q10Q1@Q1>Q1Ag00S9f3O1Q3]O3Q1@Q3^Q11f0Q14O2O2O2pB0120O2ei2H2H1pB012Hi2I2H0pB012IpB0123o").
Qed.

(** ** §5  The round-trip core ([C harness]) *)

(** An image shape: the four IHDR fields [assert_roundtrip] is parametric
    in.  Interlacing is not a field because both round-trip encodes are
    [PNG_INTERLACE_NONE]. *)
Record Shape : Set := mkShape {
  sh_w  : Z;
  sh_h  : Z;
  sh_bd : Z;
  sh_ct : Z
}.

(** [C harness] [size_t total = (size_t)w * ch * (bd / 8) * h;]
    — left-associated, and [bd / 8] is INTEGER division, so a hypothetical
    [bd < 8] would give [total = 0] and fire the degenerate arm.  The
    driver only ever passes [bd] in [{8, 16}]. *)
Definition sh_total (s : Shape) : Z :=
  sh_w s * channels_of (sh_ct s) * (sh_bd s / 8) * sh_h s.

(** *** The codec interface

    The three functions the round-trip core consumes, on the ALL-SUCCESS
    allocation path (E2: no NULL-tolerated, output-relevant allocation site
    exists on the encode path, so these are functions of their arguments
    alone).  Allocation refusal never turns a skip into a failure, only a
    failure into a skip — so [rt_viol] computed here is an UPPER BOUND on
    what is reachable, which is the direction both routes need.

    Kept as a record (not assumed constants, which the axiom gate forbids) so
    that the shapes and the round-trip theorem quantify over the same
    interface and Route B remains available without an interface change. *)
Record Codec : Type := mkCodec {
  (** The C harness's encode_raw: [None] is the C's [return 0] (a
      [png_create_*] failure, or a [png_error] caught by its setjmp —
      including its own ["rows oom"] and the ["sink oom"] of dyn_write ([dyn_step])).
      [Some b] is [return 1] with [b] the bytes [dyn_write] accumulated. *)
  cd_enc : list Z -> Shape -> option (list Z);

  (** [decode_raw] at the expected shape, on the all-success
      path: [Some pix] is [return 1] with [out] filled, [None] is the CLEAN
      [return 0] (IHDR/rowbytes mismatch, or a [png_error]
      that is not an allocation failure).  The [!ok && harness_alloc_failed]
      case is NOT here: it is an allocation-pattern skip. *)
  cd_dec : list Z -> Shape -> option (list Z);

  (** The front end of roundtrip_decode_encode ([rt_de]): decode the INPUT
      to canonical RGBA8.  [None] whenever the C bails before reaching
      [assert_roundtrip] — [size < 8] or bad signature, no IHDR,
      [!w || !h || h > 1e8/w], [rb != 4*w], a failed
      [malloc], or a [png_error]. *)
  cd_front : list Z -> option (Shape * list Z)
}.

(** The five [rt_fail] call sites, as a tag.  Keeping the arm identity out
    of the message bytes makes the dead-arm lemmas one [discriminate]. *)
Inductive RtArm : Set :=
| ArmDegenerate   (** [total == 0]                                         *)
| ArmNoBody       (** [enc.len <= kHdr]                                    *)
| ArmIhdr         (** [!ok] with the flag clear                            *)
| ArmNeq          (** [dec[i] != pix[i]]                                   *)
| ArmVacuous.     (** corrupted stream still reproduced P                  *)

(** The [what] argument of [rt_fail] at each site, byte-for-byte.  All five
    literals as in the binary's rodata, at the five
    addresses the five [jal
    rt_fail] sites load, in that order. *)
Definition rt_what (a : RtArm) : list Z :=
  match a with
  | ArmDegenerate => bos "degenerate (zero-size) image reached comparison"
  | ArmNoBody     => bos "encoder produced no PNG body"
  | ArmIhdr       => bos "decode(encode(P)) did not reproduce IHDR/size"
  | ArmNeq        => bos "decode(encode(P)) != P"
  | ArmVacuous    => bos "corrupted stream still reproduced P (check is vacuous)"
  end.

(** A fired guard: which arm, and [rt_fail]'s [off]/[a]/[b] arguments.
    [rf_off = None] models the C's [off == (size_t)-1] sentinel, which
    suppresses the middle [fprintf]; a genuine offset can never equal it
    ([i < total <= 2^63]). *)
Record RtFailure : Set := mkRtFailure {
  rf_arm : RtArm;
  rf_off : option Z;
  rf_a   : Z;
  rf_b   : Z
}.

Definition rf_plain (a : RtArm) : RtFailure := mkRtFailure a None 0 0.

(** [C harness]:
<<
    fprintf(stderr, "ROUNDTRIP VIOLATION: %s", what);
    if (off != (size_t)-1)
      fprintf(stderr, " at byte %zu: got 0x%02x expected 0x%02x", off, a, b);
    fprintf(stderr, "\n");
    exit(HARNESS_FAIL_EXIT);
>>
    Three [fprintf]s (two when [off] is the sentinel), all to musl's
    UNBUFFERED stderr, so the byte stream is their concatenation.  Argument
    order is [off], then [a] = [dec[i]] (the GOT value), then [b] =
    [pix[i]] (the EXPECTED value) — the C passes [dec[i]] before [pix[i]].
    Both format strings are as in
    the binary's rodata. *)
Definition RT_MSG (what : list Z) (off : option Z) (a b : Z) : list Z :=
  bos "ROUNDTRIP VIOLATION: " ++ what
  ++ (match off with
      | None => []
      | Some o => bos " at byte " ++ u_dec o
                  ++ bos ": got 0x" ++ hex2 a
                  ++ bos " expected 0x" ++ hex2 b
      end)
  ++ [LF].

Definition rt_msg (f : RtFailure) : list Z :=
  RT_MSG (rt_what (rf_arm f)) (rf_off f) (rf_a f) (rf_b f).

(** The outcome of one [assert_roundtrip] call. *)
Inductive RtOutcome : Set :=
| RtSkip                  (** a silent [return]: [cd_enc]
                              returned 0, or one of the allocation-pattern
                              skips                                        *)
| RtOk                    (** ran to the end without firing a guard        *)
| RtFail (f : RtFailure). (** [rt_fail] -> [MSG] then [exit 134]           *)

(** [C harness], the byte comparison.  Fuel is
    [total], read off [for (size_t i = 0; i < total; i++)].  Returns the
    FIRST mismatch with its index and the two bytes, in the C's argument
    order (got = [dec], expected = [pix]). *)
Fixpoint rt_cmp (n : nat) (i : Z) (dec pix : list Z) : option (Z * Z * Z) :=
  match n with
  | O => None
  | S k =>
      let a := nth (Z.to_nat i) dec 0 in
      let b := nth (Z.to_nat i) pix 0 in
      if a =? b then rt_cmp k (i + 1) dec pix else Some (i, a, b)
  end.

(** [C harness] [if (corrupt && enc.len > 60) enc.buf[enc.len / 2] ^= 0xFF;].
    Test-only; [corrupt] is 0 on every driver path (§8). *)
Fixpoint list_upd (l : list Z) (i : nat) (f : Z -> Z) : list Z :=
  match l, i with
  | [], _ => []
  | x :: tl, O => f x :: tl
  | x :: tl, S k => x :: list_upd tl k f
  end.

Definition rt_corrupt (b : list Z) : list Z :=
  let n := Z.of_nat (length b) in
  if RT_CORRUPT_MIN <? n then list_upd b (Z.to_nat (n / 2)) (fun v => Z.lxor v 255)
  else b.

(** From the C harness, assert_roundtrip, in full, as [assert_rt].

    The two [corrupt]/[expect_ok] parameters are kept so the transcription
    is faithful; the driver calls it only as [assert_rt C pix s false true]
    (at both call sites).  The C counter harness_rt_pixels_compared is a
    write-only counter — it is never read on this driver, so it is not
    modeled. *)
Definition assert_rt (C : Codec) (pix : list Z) (s : Shape)
                     (corrupt expect_ok : bool) : RtOutcome :=
  if sh_total s =? 0 then RtFail (rf_plain ArmDegenerate)
  else match cd_enc C pix s with
  | None => RtSkip
  | Some enc =>
      if Z.of_nat (length enc) <=? kHdr
      then RtFail (rf_plain ArmNoBody)
      else
        let enc' := if corrupt then rt_corrupt enc else enc in
        (* a [malloc(total)] failure for [dec] is an allocation-pattern
           skip; then the C clears the flag and decodes. *)
        match cd_dec C enc' s with
        | Some dec =>
            match rt_cmp (Z.to_nat (sh_total s)) 0 dec pix with
            | None =>
                if expect_ok then RtOk
                else RtFail (rf_plain ArmVacuous)
            | Some (i, a, b) =>
                if expect_ok then RtFail (mkRtFailure ArmNeq (Some i) a b)
                else RtOk                                         (* the bytes differ *)
            end
        | None =>
            if expect_ok then RtFail (rf_plain ArmIhdr)
            else RtOk    (* the C's [if (ok)] is false: nothing happens *)
        end
  end.

(** ** §6  [ReachableShape] and the synthesised pixel family *)

(** [C harness] [for (size_t i = 0; i < total; i++) orig[i] = data[i % size];]
    and the same idiom in [run_write].  [size >= 8] on every
    driver path, so the [i % size] never divides by zero; the Gallina
    [Nat.modulo _ 0 = _] convention keeps the function total anyway. *)
Definition synth_bytes (d : list Z) (n : Z) : list Z :=
  map (fun k => nth (Nat.modulo k (length d)) d 0) (seq 0 (Z.to_nat n)).

Lemma synth_bytes_length : forall d n, length (synth_bytes d n) = Z.to_nat n.
Proof. intros d n. unfold synth_bytes. now rewrite length_map, length_seq. Qed.

(** [C harness]:
<<
    static const int cts[4] = { PNG_COLOR_TYPE_GRAY, PNG_COLOR_TYPE_RGB,
                                PNG_COLOR_TYPE_RGB_ALPHA, PNG_COLOR_TYPE_GRAY_ALPHA };
    int ct = cts[data[0] & 3];
    int bd = (data[1] & 1) ? 16 : 8;
    png_uint_32 w = 1 + (data[2] & 63);
    png_uint_32 h = 1 + (data[3] & 63);
>>
    Note the table order: index 1 is RGB (2) and index 2 is RGBA (6), so
    the tag values are NOT monotone in the index.  Note also that [bd]'s
    polarity here is the OPPOSITE of [run_write]'s
    ([bd = (data[2] & 1) ? 8 : 16]), and reads a different byte. *)
Definition ed_cts : list Z :=
  [PNG_CT_GRAY; PNG_CT_RGB; PNG_CT_RGB_ALPHA; PNG_CT_GRAY_ALPHA].

Definition ed_shape (d : list Z) : Shape :=
  mkShape (1 + Z.land (nth 2 d 0) 63)
          (1 + Z.land (nth 3 d 0) 63)
          (if Z.land (nth 1 d 0) 1 =? 1 then 16 else 8)
          (nth (Z.to_nat (Z.land (nth 0 d 0) 3)) ed_cts 0).

(** [C harness], [run_write]'s synthetic image.  Transcribed
    for completeness: the phase is value-irrelevant (its sink only counts),
    but the shape family differs from [ed_shape]'s in three ways — a 32,
    not 64, dimension mask; the inverted depth polarity noted above; and
    interlacing, which the round-trip encodes never use. *)
Definition rw_shape (d : list Z) : Shape :=
  mkShape (1 + Z.land (nth 0 d 0) 31)
          (1 + Z.land (nth 1 d 0) 31)
          (if Z.land (nth 2 d 0) 1 =? 1 then 8 else 16)
          PNG_CT_RGB_ALPHA.

Definition rw_interlace (d : list Z) : Z :=
  if Z.land (nth 3 d 0) 1 =? 1 then 1 (* PNG_INTERLACE_ADAM7 *)
                               else 0 (* PNG_INTERLACE_NONE  *).

(** *** The reachable shape family

    This is precisely the domain the round-trip theorem must quantify over:
    the union of the two [assert_roundtrip] call sites' shapes. *)

(** [P2], roundtrip_encode_decode ([rt_ed]): 64 x 64 x 2 x 4 = 32768
    shapes, all non-interlaced. *)
Definition RS_ed (s : Shape) : Prop :=
  1 <= sh_w s <= 64 /\ 1 <= sh_h s <= 64
  /\ (sh_bd s = 8 \/ sh_bd s = 16)
  /\ In (sh_ct s) ed_cts.

(** [P3], roundtrip_decode_encode ([rt_de]): canonical RGBA8 at whatever
    shape the input's IHDR gave, under its work bound.  Unbounded in
    [w] and [h] separately, so this family is infinite; the round-trip
    theorem is universally quantified over the PIXELS, so only these SHAPE
    facts are consumed. *)
Definition RS_de (s : Shape) : Prop :=
  1 <= sh_w s /\ 1 <= sh_h s /\ sh_h s <= 100000000 / sh_w s
  /\ sh_bd s = 8 /\ sh_ct s = PNG_CT_RGB_ALPHA.

Definition ReachableShape (s : Shape) : Prop := RS_ed s \/ RS_de s.

(** Decision procedures, for [vm_compute] inside proofs and for the
    differential harness. *)
Definition rs_ed_b (s : Shape) : bool :=
  (1 <=? sh_w s) && (sh_w s <=? 64) && (1 <=? sh_h s) && (sh_h s <=? 64)
  && ((sh_bd s =? 8) || (sh_bd s =? 16))
  && ((sh_ct s =? 0) || (sh_ct s =? 2) || (sh_ct s =? 6) || (sh_ct s =? 4)).

Definition rs_de_b (s : Shape) : bool :=
  (1 <=? sh_w s) && (1 <=? sh_h s) && (sh_h s <=? 100000000 / sh_w s)
  && (sh_bd s =? 8) && (sh_ct s =? 6).

Lemma rs_ed_b_spec : forall s, rs_ed_b s = true <-> RS_ed s.
Proof.
  ltac2:(KReplay.run1 (kr_t_Harness ()) [] "p%1p%2p%3p%4p%5p%6p'2g00V3g003gS10g003MS11g002SS12g00WQS13Q13Q13Q13Q13g007<S14g000kS15g001nS16O1g00WoS17f0O1O2S18Q14Q17f0O1Q15g001IS19Q19Q19Q19Q19Q19Q16O1O1S1:O1S1;O1S1<O1O1O1S1=O2S1>O2S1?Q14Q15Q16O1g00YJS1@f0O1O2S1AO2S1BQ14Q1@f0O1Q1=O2S1CO2S1Dg00ZeS1Eg00[BS1Fg00[_S1Gf0O1Q15Q1;O1S1HO2S1IQ1FQ1Gf0O1Q15Q1<O1S1JO2S1KO2S1LO2S1MQ1EQ1EQ1EQ1Fg00];S1Nf0O1g00N]S1OO2S1PQ1FQ1Nf0O1Q15Q19Q16O1O1S1QO2S1RO2S1SQ1FQ1Nf0O1Q15Q19g00^WQ16O1O1O1S1TO2S1UO2S1VQ1FQ1Nf0O1Q15Q1:O1S1WO2S1XO2S1YO2g00;PS1ZO3g00<0S1[Q11Q12Q1MQ1ZO3S1\Q11Q12Q1YQ1ZO3S1]O2O2g00_<S1^p-0Q10g00`6S1_Q11Q12Q13Q13Q13Q13Q13Q14Q15Q16O1Q17f1O1O2S1`Q14Q17f1O1Q1=O2S1aO2S1bQ14Q15Q16O1Q1@f1O1O2S1cO2S1dQ14Q1@f1O1Q1=O2S1eO2S1fQ1EQ1FQ1Gf1O1Q1HO2S1gQ1FQ1Gf1O1Q1JO2S1hO2S1iO2S1jQ1EQ1EQ1EQ1FQ1Nf1O1Q1OO2S1kQ1FQ1Nf1O1Q1QO2S1lO2S1mQ1FQ1Nf1O1Q1TO2S1nO2S1oQ1FQ1Nf1O1Q1WO2S1pO2S1qO2Q1ZO3Q1[Q11Q12Q1jQ1ZO3S1rQ11Q12Q1qQ1ZO3S1sO2S1tf0Q1[Q1[g00;4S1uQ15Q16O1Q17f1O1O2S1vQ1uQ17f1O1Q1=O2S1wO2S1xQ1[Q1[Q1uQ15Q16O1Q1@f1O1O2S1yQ1uQ1@f1O1Q1=O2S1zO2S1{Q1[g00`gS1|Q11g0000S1}Q1Gf1O1Q1HO3S1~Q11Q1}Q1Gf1O1Q1JO3S20O2S21g00aAS22Q1}Q1Nf1O1g00aXS23Q1}Q1OQ23Q1}Q1QQ23Q1}Q1TQ23Q1}Q1Wg00A_S24Q1}O1O3O3O3O3S25O3O2O2O2S26Q26g00b8p-0Q26O2S27O9i205lemmapB0120g00bdS28Q1MQ1YO2Q10Q1\Q1[Q11Q12Q1DQ1ZO3S29Q11Q12Q1LQ1ZO3S2:O2O2Q1^p-0Q10Q1_Q1tQ1[Q1[Q11Q12Q1fQ1ZO3S2;Q11Q12Q1iQ1ZO3S2<O2S2=Q1sO2S2>g00cES2?Q1rQ2=f0Q1sQ1sg00d7S2@p-0Q10g00djp-0Q10g00e`O3S2AQ1sO4S2BO6Q26Q26Q27O9pB0120Q28Q1DQ1LO2Q10Q29Q1[Q11Q12Q1BQ1ZO3S2CQ11Q12Q1CQ1ZO3S2DO2O2Q1^p-0Q10Q1_Q2>Q1[Q1[Q1[Q11Q12Q1dQ1ZO3S2EQ11Q12Q1eQ1ZO3S2FO2S2GQ2<O2S2HQ1sO2S2IQ2?Q2=Q2HQ2?Q2;Q2Gf0Q2<Q2<Q2@p-0Q10Q2AQ2<O4S2JO6Q1sQ1sQ2BO6Q26Q26Q27O9pB0120Q28Q1BQ1CO2Q10Q2CQ1[Q11Q12Q1?Q1ZO3S2KQ11Q12Q1AQ1ZO3S2LO2O2Q1^p-0Q10Q1_Q2IQ1[Q1[Q1[Q1[Q11Q12Q1bQ1ZO3S2MQ11Q12Q1cQ1ZO3S2NO2S2OQ2FO2S2PQ2<O2S2QQ1sO2S2RQ2?Q2HQ2QQ2?Q2GQ2PQ2?Q2EQ2Of0Q2FQ2FQ2@p-0Q10Q2AQ2FO4S2SO6Q2<Q2<Q2JO6Q1sQ1sQ2BO6Q26Q26Q27O9pB0120Q28Q1?Q1AO2Q10Q2KQ1[Q11Q12Q18Q1ZO3S2TQ11Q12Q1>Q1ZO3S2UO2O2Q1^p-0Q10Q1_Q2RQ1[Q1[Q1[Q1[Q1[Q11Q12Q1`Q1ZO3S2VQ11Q12Q1aQ1ZO3S2WO2S2XQ2NO2S2YQ2FO2S2ZQ2<O2S2[Q1sO2S2\Q2?Q2QQ2[Q2?Q2PQ2ZQ2?Q2OQ2YQ2?Q2MQ2Xf0Q2NQ2NQ2@p-0Q10Q2AQ2NO4S2]O6Q2FQ2FQ2SO6Q2<Q2<Q2JO6Q1sQ1sQ2BO6Q26Q26Q27O9pB0120Q28Q18Q1>O2Q10Q2:Q1|Q11Q12Q1IQ1ZO3S2^Q11Q12Q1KQ1ZO3S2_O2O2Q1^p-0Q10Q1_Q2\Q1[Q1[Q2ZQ1|Q11Q12Q1gQ1ZO3S2`Q11Q12Q1hQ1ZO3S2aO2S2bO2S2cQ1sO2S2dQ2?Q2[Q2cg00fPS2ep-0p-0p-0i211BpB1121Q10g00gKp-0p-0Q10Q10O4S2fQ1[Q2?Q2ZQ2@p-0Q10Q2AQ2ZO4Q2<Q2bf0O;Q1sQ1sQ2BO6Q26Q26Q27O9pB0120g00h2S2gQ1IQ1KO2Q10Q1]Q1|Q11Q12Q1VQ1ZO3S2hQ11Q12Q1XQ1ZO3S2iO2O2Q1^p-0Q10Q1_Q2dQ1[Q2cQ1|Q11Q12Q1oQ1ZO3S2jQ11Q12Q1pQ1ZO3S2kO2S2lO2S2mQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q2cQ2@p-0Q10Q2AQ2cO4S2nQ1sQ2lf0O;Q26Q26Q27O9pB0120Q2gQ1VQ1XO2Q10Q2hQ1|Q11Q12Q1SQ1ZO3S2oQ11Q12Q1UQ1ZO3S2pO2O2Q1^p-0Q10Q1_Q2mQ1[Q2cQ1|Q1|Q11Q12Q1mQ1ZO3S2qQ11Q12Q1nQ1ZO3S2rO2S2sQ2kO2S2tO2S2uQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q2cQ2nQ2lQ2tg00hRS2vQ2jQ2sf0Q2kQ2kQ2@p-0Q10Q2AQ2kO4S2wO6O;Q26Q26Q27O9pB0120Q2gQ1SQ1UO2Q10Q2oQ1|Q11Q12Q1PQ1ZO3S2xQ11Q12Q1RQ1ZO3S2yO2O2Q1^p-0Q10Q1_Q2uQ1[Q2cQ1|Q1|Q1|Q11Q12Q1kQ1ZO3S2zQ11Q12Q1lQ1ZO3S2{O2S2|Q2rO2S2}Q2kO2S2~O2S30Q2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q2cQ2nQ2tQ2~Q2vQ2sQ2}Q2vQ2qQ2|f0Q2rQ2rQ2@p-0Q10Q2AQ2rO4S31O6Q2kQ2kQ2wO6O;Q26Q26Q27O9pB0120Q2gQ1PQ1RO2Q10Q2TQ1uQ15Q16O1Q17f0O1O2S32O2Q1^p-0Q10Q1_Q30Q1[Q1[Q1[Q1[Q1[Q1vQ2WO2S33Q2NO2S34Q2FO2S35Q2bO2S36Q2~O2S37Q2?Q2cQ36Q2?Q2ZQ35Q2?Q2YQ34Q2?Q2XQ33Q2?Q2VQ1vf0Q2WQ2WQ2@p-0Q10Q2AQ2WO4O6Q2NQ2NQ2]O6Q2FQ2FQ2SO6Q2bQ2bQ2@p-0Q10Q2AQ2bO4S38O6Q2~Q2~Q2@p-0Q10Q2AQ2~O4S39O6Q26Q26Q27O9pB0120g00iCS3:Q15Q16O1Q17f0O1O2Q10Q2UQ1uQ17f0O1Q1=O2S3;O2Q1^p-0Q10Q1_Q37Q1[Q1[Q1[Q1[Q1xQ2NO2S3<Q2FO2S3=Q2bO2S3>Q2~O2S3?Q2?Q36Q3>Q2?Q35Q3=Q2?Q34Q3<Q2?Q33Q1xQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q1vQ2@p-0Q10Q2AQ1vO4Q2WQ1wf0O;Q2NQ2NQ2]O6Q2FQ2FQ2SO6Q2bQ2bQ38O6Q2~Q2~Q39O6Q26Q26Q27O9pB0120Q3:Q17f0O1Q1=O2Q10Q2LQ1uQ15Q16O1Q1@f0O1O2S3@O2Q1^p-0Q10Q1_Q3?Q1[Q1[Q1[Q1[Q1xQ1yO2S3AQ2FO2S3BQ2bO2S3CQ2~O2S3DQ2?Q3>Q3CQ2?Q3=Q3BQ2?Q3<Q3AQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q1xQ2@p-0Q10Q2AQ1xO4Q2NQ1yf0O;Q2FQ2FQ2SO6Q2bQ2bQ38O6Q2~Q2~Q39O6Q26Q26Q27O9pB0120Q3:Q15Q16O1Q1@f0O1O2Q10Q2DQ1uQ1@f0O1Q1=O2S3EO2Q1^p-0Q10Q1_Q3DQ1[Q1[Q1[Q3AQ1zO2S3FQ2bO2S3GQ2~O2S3HQ2?Q3CQ3GQ2?Q3BQ3FQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q3AQ2@p-0Q10Q2AQ3AO4Q2FQ1zf0O;Q2bQ2bQ38O6Q2~Q2~Q39O6Q26Q26Q27O9pB0120Q3:Q1@f0O1Q1=O2Q10Q2^Q11Q1}Q1Gf0O1Q1HO3S3IO2Q1^p-0Q10Q1_Q3HQ1[Q1[Q3FQ1|Q1~Q2aO2S3JO2S3KQ2~O2S3LQ2?Q3GQ3KQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q3FQ2@p-0Q10Q2AQ3FO4S3MQ2bQ3JQ2vQ2`Q1~f0Q2aQ2aQ2@p-0Q10Q2AQ2aO4O6O;Q2~Q2~Q39O6Q26Q26Q27O9pB0120g00icS3NQ1Gf0O1Q1HO2Q10Q2_Q11Q1}Q1Gf0O1Q1JO3S3OO2Q1^p-0Q10Q1_Q3LQ1[Q1[Q3FQ21O2S3PQ2~O2S3QQ2?Q3KQ3PQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q3FQ3MQ3JQ21Q2ep-0p-0p-0pB1121Q10Q2fQ1|Q2vQ1~Q2@p-0Q10Q2AQ1~O4Q2aQ20f0O;O;Q2~Q2~Q39O6Q26Q26Q27O9pB0120Q3NQ1Gf0O1Q1JO2Q10Q2xQ11Q1}Q1Nf0O1Q1OO3S3RO2Q1^p-0Q10Q1_Q3QQ1[Q3PQ1|Q1|Q1|Q11Q1}Q1Nf1O1Q1OO3S3SQ2{O2S3TQ2rO2S3UQ2kO2S3VO2S3WQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q3PQ2@p-0Q10Q2AQ3PO4S3XQ2~Q3VQ2vQ2}Q3UQ2vQ2|Q3TQ2vQ2zQ3Sf0Q2{Q2{Q2@p-0Q10Q2AQ2{O4O6Q2rQ2rQ31O6Q2kQ2kQ2wO6O;Q26Q26Q27O9pB0120Q3NQ1Nf0O1Q1OO2Q10Q2yQ11Q1}Q1Nf0O1Q1QO3S3YO2Q1^p-0Q10Q1_Q3WQ1[Q3PQ1|Q1|Q1|Q3SQ11Q1}Q1Nf1O1Q1QO3S3ZO2S3[Q2rO2S3\Q2kO2S3]O2S3^Q2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q3PQ3XQ3VQ3]Q2vQ3UQ3\Q2vQ3TQ3[Q2ep-0p-0p-0pB1121Q10Q2fQ1|Q2vQ3SQ2@p-0Q10Q2AQ3SO4Q2{Q3Zf0O;Q2rQ2rQ31O6Q2kQ2kQ2wO6O;Q26Q26Q27O9pB0120Q3NQ1Nf0O1Q1QO2Q10Q2pQ11Q1}Q1Nf0O1Q1TO3S3_O2Q1^p-0Q10Q1_Q3^Q1[Q3PQ1|Q1|Q3[Q11Q1}Q1Nf1O1Q1TO3S3`O2S3aQ2kO2S3bO2S3cQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q3PQ3XQ3]Q3bQ2vQ3\Q3aQ2ep-0p-0p-0pB1121Q10Q2fQ1|Q2vQ3[Q2@p-0Q10Q2AQ3[O4Q2rQ3`f0O;Q2kQ2kQ2wO6O;Q26Q26Q27O9pB0120Q3NQ1Nf0O1Q1TO2Q10Q2iQ11Q1}Q1Nf0O1Q1WO3S3dO2Q1^p-0Q10Q1_Q3cQ1[Q3PQ1|Q3aQ11Q1}Q1Nf1O1Q1WO3S3eO2S3fO2S3gQ2ep-0p-0p-0pB1121Q10Q2fQ1[Q2?Q3PQ3XQ3bQ3fQ2ep-0p-0p-0pB1121Q10Q2fQ1|Q2vQ3aQ2@p-0Q10Q2AQ3aO4Q2kQ3ef0O;O;Q26Q26Q27O9pB0120Q3NQ1Nf0O1Q1WO2g00=GS3hQ1[Q1[Q1[Q1[Q1[Q32Q3;O2S3iQ3@O2Q3EO2Q1|Q3IQ3OO2S3jO2Q1|Q1|Q1|Q3RQ3YO2Q3_O2Q3dO2O2S3kQ1[Q1xQ1[Q1{Q1[Q21Q1|Q11Q1}Q1OQ1Nf1O1O3Q1|Q11Q1}Q1QQ1Nf1O1O3Q1|Q11Q1}Q1TQ1Nf1O1O3Q1|Q11Q1}Q1WQ1Nf1O1O3g00?kS3lO2O2O2O2O2O2S3mO2S3npB1000Q1[Q3iQ1[Q1[Q3@Q3EO2S3oQ1[Q3jQ1|Q11Q1}Q1OQ1Nf0O1O3Q1|Q11Q1}Q1QQ1Nf0O1O3Q1|Q11Q1}Q1TQ1Nf0O1O3Q1|Q11Q1}Q1WQ1Nf0O1O3Q3lO2O2O2O2O2O2O2S3pQ3gpB1000Q3kg00jCS3qQ3PQ3fQ3nQ3PQ1|Q1|Q1|Q11Q1}Q1Nf2O1Q1OO3Q11Q1}Q1Nf2O1Q1QO3O2Q11Q1}Q1Nf2O1Q1TO3O2Q11Q1}Q1Nf2O1Q1WO3O2Q3qQ1[Q1[Q1[Q1uQ15Q16O1Q17f3O1O2S3rQ1uQ17f3O1Q1=O2S3sO2S3tQ1uQ15Q16O1Q1@f3O1O2S3uO2Q1uQ1@f3O1Q1=O2S3vO2S3wQ1|Q11Q1}Q1Gf3O1Q1HO3Q11Q1}Q1Gf3O1Q1JO3O2S3xQ1[Q3tQ1[Q1[Q3uQ3vO2Q1[Q3xQ1|Q11Q1}Q1OQ1Nf3O1O3Q1|Q11Q1}Q1QQ1Nf3O1O3Q1|Q11Q1}Q1TQ1Nf3O1O3Q1|Q11Q1}Q1WQ1Nf3O1O3Q3lO2O2O2O2O2O2O2Q3wQ1|Q11Q1}Q1Gf4O1Q1HO3Q11Q1}Q1Gf4O1Q1JO3O2Q3qQ1[Q1[Q1uQ15Q16O1Q17f5O1O2Q1uQ17f5O1Q1=O2O2S3yQ1uQ15Q16O1Q1@f5O1O2S3zO2S3{Q1uQ1@f5O1Q1=O2S3|Q1[Q3yQ1[Q1[Q3zQ3|O2S3}Q1[Q1|Q11Q1}Q1Gf5O1Q1HO3Q11Q1}Q1Gf5O1Q1JO3O2S3~Q1|Q11Q1}Q1OQ1Nf5O1O3Q1|Q11Q1}Q1QQ1Nf5O1O3Q1|Q11Q1}Q1TQ1Nf5O1O3Q1|Q11Q1}Q1WQ1Nf5O1O3Q3lO2O2O2O2O2S40O2O2Q3{Q1uQ1@f6O1Q1=O2Q3qQ1[Q1uQ15Q16O1Q17f7O1O2Q1uQ17f7O1Q1=O2O2S41Q1uQ15Q16O1Q1@f7O1O2S42Q1[Q41Q1[Q1[Q42Q1uQ1@f7O1Q1=O2S43O2Q1[Q1|Q11Q1}Q1Gf7O1Q1HO3Q11Q1}Q1Gf7O1Q1JO3O2S44Q1|Q11Q1}Q1OQ1Nf7O1O3Q1|Q11Q1}Q1QQ1Nf7O1O3Q1|Q11Q1}Q1TQ1Nf7O1O3Q1|Q11Q1}Q1WQ1Nf7O1O3Q3lO2O2O2O2O2O2O2Q41Q1uQ15Q16O1Q1@f8O1O2Q3qQ1uQ15Q16O1Q17f9O1O2S45Q1uQ17f9O1Q1=O2S46Q1[Q1[Q45Q46O2S47Q1[Q1[Q1uQ15Q16O1Q1@f9O1O2S48Q1uQ1@f9O1Q1=O2S49O2Q1[Q1|Q11Q1}Q1Gf9O1Q1HO3Q11Q1}Q1Gf9O1Q1JO3O2S4:Q1|Q11Q1}Q1OQ1Nf9O1O3Q1|Q11Q1}Q1QQ1Nf9O1O3Q1|Q11Q1}Q1TQ1Nf9O1O3Q1|Q11Q1}Q1WQ1Nf9O1O3Q3lO2O2O2O2S4;O2O2O2Q45Q1uQ17f:O1Q1=O2g00j`S4<Q1|Q1|Q11Q1}Q1Nf;O1Q1OO3Q11Q1}Q1Nf;O1Q1QO3O2Q11Q1}Q1Nf;O1Q1TO3O2S4=Q11Q1}Q1Nf;O1Q1WO3S4>Q1[Q1[Q1uQ15Q16O1Q17f;O1O2Q1uQ17f;O1Q1=O2O2S4?Q1[Q1[Q1uQ15Q16O1Q1@f;O1O2S4@Q1uQ1@f;O1Q1=O2S4AO2Q1[Q1|Q11Q1}Q1Gf;O1Q1HO3S4BQ11Q1}Q1Gf;O1Q1JO3S4CO2S4DQ1|Q11Q1}Q1OQ1Nf;O1O3Q1|Q11Q1}Q1QQ1Nf;O1O3Q1|Q11Q1}Q1TQ1Nf;O1O3Q1|Q11Q1}Q1WQ1Nf;O1O3Q3lO2O2O2O2O2O2O2Q4=Q4<Q11Q1}Q1Gf<O1Q1HO3S4EQ11Q1}Q1Gf<O1Q1JO3S4FQ1[Q1[Q1uQ15Q16O1Q17f<O1O2Q1uQ17f<O1Q1=O2O2S4GQ1[Q1[Q1uQ15Q16O1Q1@f<O1O2S4HQ1uQ1@f<O1Q1=O2S4IO2Q1[Q1|Q4EQ4FO2S4JQ1|Q11Q1}Q1OQ1Nf<O1O3S4KQ1|Q11Q1}Q1QQ1Nf<O1O3Q1|Q11Q1}Q1TQ1Nf<O1O3Q1|Q11Q1}Q1WQ1Nf<O1O3Q3lO2O2O2S4LO2O2O2O2S4MQ4EQ4<Q1|Q11Q1}Q1Nf=O1Q1OO3S4NQ11Q1}Q1Nf=O1Q1QO3S4OO2S4PQ11Q1}Q1Nf=O1Q1TO3S4QQ1[Q1[Q1uQ15Q16O1Q17f=O1O2S4RQ1uQ17f=O1Q1=O2S4SO2S4TQ1[Q1[Q1uQ15Q16O1Q1@f=O1O2S4UQ1uQ1@f=O1Q1=O2S4VO2S4WQ1[Q1|Q11Q1}Q1Gf=O1Q1HO3S4XQ11Q1}Q1Gf=O1Q1JO3S4YO2S4ZQ1|Q11Q1}Q1OQ1Nf=O1O3S4[Q1|Q11Q1}Q1QQ1Nf=O1O3S4\Q1|Q11Q1}Q1TQ1Nf=O1O3S4]Q1|Q11Q1}Q1WQ1Nf=O1O3S4^Q3lO2S4_O2S4`O2S4aO2S4bO2S4cO2S4dO2S4eQ4PQ4<Q11Q1}Q1Nf>O1Q1OO3S4fQ11Q1}Q1Nf>O1Q1QO3S4gQ1[Q1[Q1uQ15Q16O1Q17f>O1O2S4hQ1uQ17f>O1Q1=O2S4iO2S4jQ1[Q1[Q1uQ15Q16O1Q1@f>O1O2S4kQ1uQ1@f>O1Q1=O2S4lO2S4mQ1[Q1|Q11Q1}Q1Gf>O1Q1HO3S4nQ11Q1}Q1Gf>O1Q1JO3S4oO2S4pQ1|Q11Q1}Q1OQ1Nf>O1O3S4qQ1|Q11Q1}Q1QQ1Nf>O1O3S4rQ1|Q11Q1}Q1TQ1Nf>O1O3S4sQ1|Q11Q1}Q1WQ1Nf>O1O3Q3lO2S4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zQ4fQ3hQ1[Q1uQ15Q16O1Q17f?O1O2S4{Q1uQ17f?O1Q1=O2S4|O2S4}Q1[Q1[Q1uQ15Q16O1Q1@f?O1O2S4~Q1uQ1@f?O1Q1=O2S50O2S51Q1[Q1|Q11Q1}Q1Gf?O1Q1HO3S52Q11Q1}Q1Gf?O1Q1JO3S53O2S54Q1|Q11Q1}Q1OQ1Nf?O1O3S55Q1|Q11Q1}Q1QQ1Nf?O1O3S56Q1|Q11Q1}Q1TQ1Nf?O1O3Q1|Q11Q1}Q1WQ1Nf?O1O3S57Q3lO2O2S58O2S59O2S5:O2S5;O2S5<Q3hQ4{Q4|f5f4O4S5=Q3hQ51Q5;Q3hQ4~Q50f6f8O4S5>Q3hQ54Q5:g00k<S5?Q52Q53f2O3S5@Q5?Q55Q59Q1}Q23g00B?S5Ag00kVg00lBQ1}g00lkQ1}g00mTQ1}g00n5Q16O1O2g00nSS5BQ1}g00R;g00RZS5CO1O2O3Q5BQ1}Q5CO2O3g00o<O2Q24Q5AO1O3S5Dg00BkS5EQ5AO1g00CKQ1}f1O2S5Fg00CiS5GQ1}O1g00DGS5Hg00DkS5IQ1}O1g00EVS5Jg00F5S5KQ5Kg00FUS5Lg00G5S5MQ5IQ1}O1Q5JQ5KQ5KQ5Lg00GYS5NQ1}g00INQ1}Q16O2S5Og00ohS5Pg00HDS5QQ1}Q1OO2S5RO4g00J1S5SO7S5Tg00JQS5UQ5KO1Q5MQ5IQ1}O1Q5JQ5KQ5KQ5LQ5NQ1}Q5RQ5PQ5OO4Q5SO7S5VO8g00L>Q5IQ1}O1Q5LO2S5Wg00L`f0f2g0033Q12Q1ZO2Q11Q12g00MRf0f2O2Q1ZO3dg00N>Q1}Q1Of1O3O4S5Xi224__ffpB2122i238__varmappB2123i245__witpB2124i254__x1pB0125Q1}Q11Q1}f0Q1OO3Q11Q1}Q1Of1O3pB1000pB1125f0Q1Nf@O1f1O2S5Yi267__arithpB2126Q55eO3S5ZO4O4O4i271HpB0127Q4gQ3hQ4}Q5<Q5=Q3hQ51Q5;Q5>Q3hQ54Q5:Q5@g010OS5[Q55Q59Q5?Q56Q58Q1}Q5DQ5EQ5AO1Q5FQ5GQ1}O1Q5HQ5IQ1}O1Q5JQ5KQ5KQ5LQ5MQ5IQ1}O1Q5JQ5KQ5KQ5LQ5NQ1}Q5OQ5PQ5QQ1}Q1QO2S5\O4Q5SO7S5]Q5UQ5KO1Q5MQ5IQ1}O1Q5JQ5KQ5KQ5LQ5NQ1}Q5\Q5PQ5OO4Q5SO7S5^O8Q5WQ5XpB2122pB2123pB2124pB0125Q1}Q11Q1}f0Q1QO3Q11Q1}Q1Qf1O3pB1000pB1125Q5YpB2126Q56eO3O3S5_O4O4O4pB0127f0O6i282H2pB0128Q4QQ3hQ4jQ4yQ3hQ4hQ4if4f3O4S5`Q3hQ4mQ4xQ3hQ4kQ4lf5f7O4S5aQ3hQ4pQ4wQ5?Q4nQ4of1O3Q5[Q4qQ4vQ5[Q4rQ4uQ5?Q4sQ4tQ1}Q5DQ5EQ5AO1Q5FQ5GQ1}O1Q5HQ5IQ1}O1Q5JQ5KQ5KQ5LQ5MQ5IQ1}O1Q5JQ5KQ5KQ5LQ5NQ1}Q5OQ5PQ5QQ1}Q1TO2S5bO4Q5SO7S5cQ5UQ5KO1Q5MQ5IQ1}O1Q5JQ5KQ5KQ5LQ5NQ1}Q5bQ5PQ5OO4Q5SO7S5dO8Q5WQ5XpB2122pB2123pB2124pB0125Q1}Q11Q1}f0Q1TO3Q11Q1}Q1Tf1O3pB1000pB1125f0Q1Nf?O1f1O2S5epB2126Q4seO3O3O3S5fO4O4O4pB0128f1O6i292H1pB0129Q4FQ4<Q4PQ4QQ4eQ4PQ4<Q4fQ4gQ4zQ4fQ3hQ4}Q5<Q5=Q3hQ51Q5;Q5>Q3hQ54Q5:Q5[Q52Q53f2O3S5gQ5ZO4O4O4pB0127Q4gQ3hQ4}Q5<Q5=Q3hQ51Q5;Q5>Q3hQ54Q5:Q5gQ5_O4O4O4pB0127f0O6pB0128Q4QQ3hQ4jQ4yQ5`Q3hQ4mQ4xQ5aQ3hQ4pQ4wQ5[Q4nQ4of1O3Q5fO4O4O4pB0128f1O6pB0129f7O6pB0127Q4>Q4<Q4EQ4FQ4MQ4EQ3hQ4TQ4dQ3hQ4RQ4Sf3f2O4S5hQ3hQ4WQ4cQ3hQ4UQ4Vf4f6O4S5iQ3hQ4ZQ4bQ5?Q4XQ4Yf0O3Q5[Q4[Q4aQ5[Q4\Q4`Q5[Q4]Q4_Q5?Q4^Q3lQ1}Q5DQ5EQ5AO1Q5FQ5GQ1}O1Q5HQ5IQ1}O1Q5JQ5KQ5KQ5LQ5MQ5IQ1}O1Q5JQ5KQ5KQ5LQ5NQ1}Q5OQ5PQ5QQ1}Q1WO2S5jO4Q5SO7S5kQ5UQ5KO1Q5MQ5IQ1}O1Q5JQ5KQ5KQ5LQ5NQ1}Q5jQ5PQ5OO4Q5SO7S5lO8Q5WQ5XpB2122pB2123pB2124pB0125Q1}Q11Q1}f0Q1WO3Q11Q1}Q1Wf1O3pB1000pB1125f0Q1Nf>O1f2O2pB2126Q4^eO3O3O3O3S5mO4O4O4pB0129Q4FQ3hQ4TQ4dQ5hQ3hQ4WQ4cQ5iQ3hQ4ZQ4bQ5[Q4XQ4Yf0O3Q5mO4O4O4pB0129f7O6pB0127f8O6i2:2H5pB012:i2;2H0pB012;f1O5i2<2H4pB012<pB0127f1O5i2=2H3pB012=pB012;f1O5pB0128pB0127f1O5pB0129pB012;f0O5pB0127Q3pQ3qQ1xQ3mQ3gQ1xQ1[Q1[Q1uQ15Q16O1Q1@f2O1O2Q1uQ1@f2O1Q1=O2O2Q1[Q1|Q11Q1}Q1Gf2O1Q1HO3Q11Q1}Q1Gf2O1Q1JO3O2Q1|Q11Q1}Q1OQ1Nf2O1O3Q1|Q11Q1}Q1QQ1Nf2O1O3Q1|Q11Q1}Q1TQ1Nf2O1O3Q1|Q11Q1}Q1WQ1Nf2O1O3Q3lO2O2O2O2O2O2Q3qQ3rQ3sQ1[Q1[Q3wQ3xO2Q1|Q1|Q1|Q11Q1}Q1Nf3O1Q1OO3Q11Q1}Q1Nf3O1Q1QO3O2Q11Q1}Q1Nf3O1Q1TO3O2Q11Q1}Q1Nf3O1Q1WO3O2O2Q3rQ1uQ17f4O1Q1=O2Q3qQ3}Q40Q1[Q1[Q1[Q3{Q3|O2Q3~O2Q1|Q1|Q1|Q11Q1}Q1Nf5O1Q1OO3Q11Q1}Q1Nf5O1Q1QO3O2Q11Q1}Q1Nf5O1Q1TO3O2Q11Q1}Q1Nf5O1Q1WO3O2O2Q3}Q1[Q1|Q11Q1}Q1Gf6O1Q1HO3Q11Q1}Q1Gf6O1Q1JO3O2Q1|Q11Q1}Q1OQ1Nf6O1O3Q1|Q11Q1}Q1QQ1Nf6O1O3Q1|Q11Q1}Q1TQ1Nf6O1O3Q1|Q11Q1}Q1WQ1Nf6O1O3Q3lO2O2O2O2O2Q3qQ42Q43Q1[Q1[Q1[Q1[Q41Q42O2Q43O2Q44O2Q1|Q1|Q1|Q11Q1}Q1Nf7O1Q1OO3Q11Q1}Q1Nf7O1Q1QO3O2Q11Q1}Q1Nf7O1Q1TO3O2Q11Q1}Q1Nf7O1Q1WO3O2O2Q42Q1uQ1@f8O1Q1=O2Q3qQ4:Q4;Q1[Q1[Q1[Q1[Q47Q48O2Q49O2Q4:O2Q1|Q1|Q1|Q11Q1}Q1Nf9O1Q1OO3Q11Q1}Q1Nf9O1Q1QO3O2Q11Q1}Q1Nf9O1Q1TO3O2Q11Q1}Q1Nf9O1Q1WO3O2O2Q4:Q1|Q11Q1}Q1OQ1Nf:O1O3Q1|Q11Q1}Q1QQ1Nf:O1O3Q1|Q11Q1}Q1TQ1Nf:O1O3Q1|Q11Q1}Q1WQ1Nf:O1O3Q3lO2O2O2O2Q4<Q4BQ4CQ1[Q1[Q1[Q1[Q4?Q4@O2Q4AO2Q4DO2Q1|Q4=Q4>O2O2Q4BQ4<Q4KQ4LQ1[Q1[Q1[Q1[Q4GQ4HO2Q4IO2Q4JO2Q1|Q1|Q1|Q11Q1}Q1Nf<O1Q1OO3Q11Q1}Q1Nf<O1Q1QO3O2Q11Q1}Q1Nf<O1Q1TO3O2Q11Q1}Q1Nf<O1Q1WO3O2O2S5nQ4KQ3hQ1[Q1[Q1[Q4TQ4UO2S5oQ4VO2S5pQ4ZO2S5qQ1|Q1|Q4PQ4QO2S5rQ11Q1}Q1Nf=O1Q1WO3S5sO2S5tQ3hQ5pQ4ZQ3hQ5oQ4VQ3hQ4TQ4UQ3hQ4RQ4Sf9f8O4f5O4f4O4S5uQ5?Q4XQ4Yf1O3O4Q5?Q5rQ5sQ5?Q4PQ4QQ5?Q4NQ4OQ1}Q5DQ5EQ5AO1Q5FQ5GQ1}O1Q5HQ5IQ1}O1Q5JQ5KQ5KQ5LQ5VQ5UQ5KO1Q5TO8Q5WQ5XpB2122pB2123pB2124pB0125Q1}Q11Q1}Q1Of0O3Q11Q1}f1Q1OO3pB1000pB1125f0Q1Nf>O1f1O2pB2126Q4NeO3O3O3S5vO4pB012;Q4LQ4<Q4\Q4`Q1[Q5qQ5tO2S5wQ4\Q3hQ1[Q1[Q1[Q4jQ4kO2S5xQ4lO2S5yQ4pO2S5zQ1|Q1|Q1|Q4fQ4gO2S5{Q11Q1}Q1Nf>O1Q1TO3S5|O2S5}Q11Q1}Q1Nf>O1Q1WO3S5~O2S60Q3hQ5yQ4pQ3hQ5xQ4lQ3hQ4jQ4kQ3hQ4hQ4if:f9O4f6O4f5O4S61Q5?Q4nQ4of2O3O4Q5?Q5}Q5~Q5?Q5{Q5|Q5[Q4fQ4gQ1}Q5DQ5EQ5AO1Q5FQ5GQ1}O1Q5HQ5IQ1}O1Q5JQ5KQ5KQ5LQ5^Q5UQ5KO1Q5]O8Q5WQ5XpB2122pB2123pB2124pB0125Q1}Q11Q1}Q1Qf0O3Q11Q1}f1Q1QO3pB1000pB1125Q5epB2126Q4geO3O3O3S62O4pB012:Q4`Q4<Q4sQ4tQ1[Q5zQ60O2S63Q4sQ3hQ1[Q1[Q1[Q4}Q4~O2S64Q50O2S65Q54O2S66Q1|Q1|Q1|Q11Q1}Q1Nf?O1Q1OO3Q11Q1}Q1Nf?O1Q1QO3O2S67Q11Q1}Q1Nf?O1Q1TO3S68O2S69Q11Q1}Q1Nf?O1Q1WO3S6:O2S6;Q3hQ65Q54Q3hQ64Q50Q3hQ4}Q4~Q3hQ4{Q4|f;f:O4f7O4f6O4S6<Q5?Q52Q53f3O3O4Q5?Q69Q6:Q5[Q67Q68Q1}Q5DQ5EQ5AO1Q5FQ5GQ1}O1Q5HQ5IQ1}O1Q5JQ5KQ5KQ5LQ5dQ5UQ5KO1Q5cO8Q5WQ5XpB2122pB2123pB2124pB0125Q1}Q11Q1}Q1Tf0O3Q11Q1}f1Q1TO3pB1000pB1125Q5YpB2126Q68eO3O3S6=O4pB012;Q4tQ4<Q57Q3lQ1[Q66Q6;O2S6>Q57Q3hQ1[Q1[Q1[Q1[Q1uQ15Q16O1Q17f@O1O2S6?Q1uQ17f@O1Q1=O2S6@O2S6AQ1uQ15Q16O1Q1@f@O1O2S6BO2S6CQ1uQ1@f@O1Q1=O2S6DO2S6EQ1|Q11Q1}Q1Gf@O1Q1HO3S6FQ11Q1}Q1Gf@O1Q1JO3S6GO2S6HO2S6IQ1|Q1|Q1|Q11Q1}Q1Nf@O1Q1OO3Q11Q1}Q1Nf@O1Q1QO3O2Q11Q1}Q1Nf@O1Q1TO3O2S6JQ11Q1}Q1Nf@O1Q1WO3S6KO2S6LQ3hQ6EQ6HQ3hQ6CQ6DQ3hQ6AQ6BQ3hQ6?Q6@f<f;O4f8O4f7O4S6MQ5?Q6FQ6Gf4O3O4Q5[Q6JQ6KQ1}Q5DQ5EQ5AO1Q5FQ5GQ1}O1Q5HQ5IQ1}O1Q5JQ5KQ5KQ5LQ5lQ5UQ5KO1Q5kO8Q5WQ5XpB2122pB2123pB2124pB0125Q1}Q11Q1}Q1Wf0O3Q11Q1}f1Q1WO3pB1000pB1125f0Q1NfAO1f1O2pB2126Q6KeO3S6NO4pB012:Q3lQ3hQ6IQ6LQ3hQ6EQ6HQ3hQ6CQ6DQ3hQ6AQ6BQ3hQ6?Q6@g00A@S6OQ6?f0O2Q6OQ6@f0O2O4Q6OQ6Bf0O2O4Q6OQ6Df0O2O4Q6OQ6Hf0O2O4Q6OQ6Lf0O2O4pB012:S6Pf0O6pB012;f0O6pB012:f0O6pB012;f1O6pB012=Q4CQ4<Q4KQ4LQ5nQ4KQ3hQ5qQ5tQ3hQ5pQ4ZQ5uQ5[Q4XQ4Yf1O3O4Q5vO4pB012;Q4LQ4<Q4\Q4`Q5wQ4\Q3hQ5zQ60Q3hQ5yQ4pQ61Q5[Q4nQ4of2O3O4Q62O4pB012:Q4`Q4<Q4sQ4tQ63Q4sQ3hQ66Q6;Q3hQ65Q54Q6<Q5[Q52Q53f3O3O4Q6=O4pB012;Q4tQ4<Q57Q3lQ6>Q57Q3hQ6IQ6LQ3hQ6EQ6HQ6MQ5[Q6FQ6Gf4O3O4Q6NO4pB012:Q6Pf0O6pB012;f0O6pB012:f0O6pB012;f1O6pB012=f1O6pB012:pB012;f2O5pB012<pB0129f1O5pB012=pB012;f2O5pB0128pB0127f1O5pB0129pB012;f0O5pB0127O4Q10Q3kQ1[Q3iQ1[Q3oQ1[Q3jQ22Q1}Q1Nf0O1Q25O3O2O2O2O2eO2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2O2Q10Q11Q12g010if0O1Q1ZO3g012Gf0O1O2ei2>1spB012>o").
Qed.

Lemma rs_de_b_spec : forall s, rs_de_b s = true <-> RS_de s.
Proof.
  intros s. unfold rs_de_b, RS_de, PNG_CT_RGB_ALPHA.
  rewrite !andb_true_iff, !Z.leb_le, !Z.eqb_eq. tauto.
Qed.

(** The [RS_ed] family, enumerated.  32768 shapes; small enough to sweep
    exhaustively on the delivered binary, which is what
    the validation tools do. *)
Definition z_range (n : nat) : list Z := map (fun k => Z.of_nat (S k)) (seq 0 n).

Definition rs_ed_enum : list Shape :=
  flat_map (fun ct =>
    flat_map (fun bd =>
      flat_map (fun w => map (fun h => mkShape w h bd ct) (z_range 64))
               (z_range 64))
             [8; 16])
    ed_cts.

(* Stated over [Z]: the [nat] literal 32768 is unary and overflows the
   parser's stack. *)
Lemma rs_ed_enum_length : Z.of_nat (length rs_ed_enum) = 32768.
Proof. vm_compute. reflexivity. Qed.

Lemma rs_ed_enum_sound : forallb rs_ed_b rs_ed_enum = true.
Proof. vm_compute. reflexivity. Qed.

Lemma in_z_range : forall n v, 1 <= v <= Z.of_nat n -> In v (z_range n).
Proof.
  intros n v Hv. unfold z_range.
  apply in_map_iff. exists (Z.to_nat (v - 1)). split; [lia|].
  apply in_seq. lia.
Qed.

Lemma rs_ed_enum_complete : forall s, RS_ed s -> In s rs_ed_enum.
Proof.
  (* NB: no [cbn in *] here — it would unfold [rs_ed_enum] in the goal and
     compute all 32768 shapes. *)
  intros [w h bd ct] (Hw & Hh & Hbd & Hct).
  cbn [sh_w sh_h sh_bd sh_ct] in Hw, Hh, Hbd, Hct.
  unfold rs_ed_enum. apply in_flat_map. exists ct. split; [exact Hct|].
  apply in_flat_map. exists bd. split.
  { cbn [In]. destruct Hbd as [-> | ->]; [left | right; left]; reflexivity. }
  apply in_flat_map. exists w. split; [apply in_z_range; cbn; lia|].
  apply in_map_iff. exists h. split; [reflexivity|].
  apply in_z_range; cbn; lia.
Qed.

(** The shape [P2] derives from an input is always in the family — the
    load-bearing fact, and it needs no hypothesis on the input bytes:
    [Z.land _ 63] is [_ mod 64] for every [Z], including negatives. *)
Lemma land_mask_range : forall x m, 0 <= m -> 0 <= Z.land x (Z.ones m) < 2 ^ m.
Proof.
  intros x m Hm. rewrite Z.land_ones by exact Hm.
  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma land_63 : forall x, 0 <= Z.land x 63 <= 63.
Proof. intros x. pose proof (land_mask_range x 6 ltac:(lia)). cbn in *. lia. Qed.

Lemma land_3 : forall x, 0 <= Z.land x 3 <= 3.
Proof. intros x. pose proof (land_mask_range x 2 ltac:(lia)). cbn in *. lia. Qed.

Lemma ed_shape_RS : forall d, RS_ed (ed_shape d).
Proof.
  intros d. unfold RS_ed, ed_shape; cbn [sh_w sh_h sh_bd sh_ct].
  pose proof (land_63 (nth 2 d 0)). pose proof (land_63 (nth 3 d 0)).
  pose proof (land_3 (nth 0 d 0)).
  split; [lia|]. split; [lia|].
  split; [destruct (Z.land (nth 1 d 0) 1 =? 1); [right|left]; reflexivity|].
  unfold ed_cts, PNG_CT_GRAY, PNG_CT_RGB, PNG_CT_RGB_ALPHA, PNG_CT_GRAY_ALPHA.
  remember (Z.to_nat (Z.land (nth 0 d 0) 3)) as k eqn:Hkdef.
  assert (Hk : (k = 0 \/ k = 1 \/ k = 2 \/ k = 3)%nat) by (subst k; lia).
  destruct Hk as [-> | [-> | [-> | ->]]]; cbn [nth In];
    [ left | right; left | right; right; left | right; right; right; left ];
    reflexivity.
Qed.

Lemma ed_shape_reachable : forall d, ReachableShape (ed_shape d).
Proof. intros d. left. apply ed_shape_RS. Qed.

(** Both families have a positive pixel count, which kills the
    degenerate arm. *)
Lemma RS_ed_total_pos : forall s, RS_ed s -> 0 < sh_total s.
Proof.
  intros [w h bd ct] (Hw & Hh & Hbd & Hct); cbn in *.
  unfold sh_total, channels_of, PNG_CT_GRAY, PNG_CT_GRAY_ALPHA,
         PNG_CT_RGB, PNG_CT_RGB_ALPHA; cbn [sh_w sh_h sh_bd sh_ct].
  unfold ed_cts, PNG_CT_GRAY, PNG_CT_RGB, PNG_CT_RGB_ALPHA,
         PNG_CT_GRAY_ALPHA in Hct; cbn [In] in Hct.
  destruct Hbd as [->| ->];
    (destruct Hct as [<-|[<-|[<-|[<-|[]]]]]; cbn; nia).
Qed.

Lemma RS_de_total_pos : forall s, RS_de s -> 0 < sh_total s.
Proof.
  intros [w h bd ct] (Hw & Hh & _ & Hbd & Hct); cbn in *; subst.
  unfold sh_total, channels_of, PNG_CT_GRAY, PNG_CT_GRAY_ALPHA,
         PNG_CT_RGB, PNG_CT_RGB_ALPHA; cbn. nia.
Qed.

Lemma reachable_total_pos : forall s, ReachableShape s -> 0 < sh_total s.
Proof. intros s [H|H]; [apply RS_ed_total_pos|apply RS_de_total_pos]; exact H. Qed.

(** ** §7  [LLVMFuzzerTestOneInput]: the six phases

    A data description of the dispatch, not a simulation of libpng.  Every
    phase creates and destroys its own [png_struct]s; no state flows
    between phases through libpng — only through the heap allocator and the
    two harness globals. *)
Inductive Phase : Set :=
| Ph_read          (** C run_read                                      *)
| Ph_rt_ed         (** C roundtrip_encode_decode                       *)
| Ph_rt_de         (** C roundtrip_decode_encode                       *)
| Ph_progressive   (** C run_progressive                               *)
| Ph_write         (** [run_write]                                     *)
| Ph_simplified.   (** the inline simplified block                     *)

Definition phases : list Phase :=
  [Ph_read; Ph_rt_ed; Ph_rt_de; Ph_progressive; Ph_write; Ph_simplified].

(** Only the two round-trip phases can reach [rt_fail]; every other phase
    is silent on every path. *)
Definition phase_can_rt_fail (p : Phase) : bool :=
  match p with Ph_rt_ed | Ph_rt_de => true | _ => false end.

(** Each phase's own entry gate, over and above the top-level [size < 8]. *)
Definition phase_gate (p : Phase) (n : Z) : bool :=
  match p with
  | Ph_read        => true      (** [run_read] gates on the SIGNATURE, not the size *)
  | Ph_rt_ed       => 4 <=? n   (** [if (size < 4) return]                     *)
  | Ph_rt_de       => kHdr <=? n(** [size < kHdr] or bad signature             *)
  | Ph_progressive => true
  | Ph_write       => 4 <=? n   (** [if (size < 4) return]                     *)
  | Ph_simplified  => true
  end.

(** The top-level gate subsumes both [size < 4] gates, so neither ever fires on
    a driver path. *)
Lemma phase_gates_subsumed :
  forall n, sz_gated n = false -> forallb (fun p => phase_gate p n) phases = true.
Proof.
  intros n H. unfold sz_gated, kHdr in H. apply Z.ltb_ge in H.
  unfold phases. cbn [forallb phase_gate]. unfold kHdr.
  assert (H4 : (4 <=? n) = true) by (apply Z.leb_le; lia).
  assert (H8 : (8 <=? n) = true) by (apply Z.leb_le; lia).
  rewrite H4, H8. reflexivity.
Qed.

(** ** §8  Facts

    The three guard arms that are statically excluded
    on this driver, then the top-level predicate and its Route-A collapse. *)

(** *** Arm 1 (degenerate image): dead on both call sites, because
    [w, h >= 1] by construction and [ch >= 1] for every colour type the
    driver builds. *)
Lemma arm_degenerate_dead :
  forall C pix s corrupt expect_ok,
    ReachableShape s -> assert_rt C pix s corrupt expect_ok <> RtFail (rf_plain ArmDegenerate).
Proof.
  intros C pix s corrupt expect_ok Hs.
  pose proof (reachable_total_pos s Hs) as Hpos.
  unfold assert_rt. rewrite (proj2 (Z.eqb_neq _ _)) by lia.
  destruct (cd_enc C pix s) as [enc|]; [|discriminate].
  destruct (Z.of_nat (length enc) <=? kHdr); [discriminate|].
  destruct (cd_dec C _ s) as [dec|];
    [destruct (rt_cmp _ 0 dec pix) as [[[i a] b]|]|];
    destruct expect_ok; discriminate.
Qed.

(** *** Arm 2 (no PNG body): dead once the encoder completes.  The
    obligation is on the codec — a completed [encode_raw] emits at least
    the 8-byte signature, a 25-byte IHDR chunk and a 12-byte IEND, i.e.
    [>= 45] bytes, comfortably past [kHdr]. *)
Definition codec_body (C : Codec) : Prop :=
  forall pix s enc, cd_enc C pix s = Some enc -> kHdr < Z.of_nat (length enc).

Lemma arm_nobody_dead :
  forall C pix s corrupt expect_ok,
    codec_body C -> assert_rt C pix s corrupt expect_ok <> RtFail (rf_plain ArmNoBody).
Proof.
  intros C pix s corrupt expect_ok Hb. unfold assert_rt.
  destruct (sh_total s =? 0); [discriminate|].
  destruct (cd_enc C pix s) as [enc|] eqn:He; [|discriminate].
  rewrite (proj2 (Z.leb_gt _ _)) by (apply Hb with (pix := pix) (s := s); exact He).
  destruct (cd_dec C _ s) as [dec|];
    [destruct (rt_cmp _ 0 dec pix) as [[[i a] b]|]|];
    destruct expect_ok; discriminate.
Qed.

(** *** Arm 5 (the vacuity check): dead because [corrupt = 0] and
    [expect_ok = 1] on every driver path, and the arm lives in the
    [expect_ok = 0] branch.

    Source: assert_roundtrip ([assert_rt]) has four call sites in the C; only one
    of them passes [corrupt = 1], and it is inside
    [harness_roundtrip_selftest], which nothing calls.  Confirmed in the
    delivered binary: [objdump] finds exactly four [jal 10ad8
    <assert_roundtrip>] — at 0x11740 (P2, inlined into
    LLVMFuzzerTestOneInput), 0x11184 (P3, in roundtrip_decode_encode) and
    0x115bc / 0x115e8 (in harness_roundtrip_selftest) — and ZERO callers of
    [harness_roundtrip_selftest] (0x11564), with no 8-byte occurrence of
    that address anywhere inside a PT_LOAD segment, so it is not reached
    indirectly either.  797 traced calls on real inputs all carried
    [corrupt = 0, expect_ok = 1].

    The same [objdump] pass finds exactly five [jal 10a64 <rt_fail>], all
    inside [assert_roundtrip], loading the five [rt_what] literals in the
    order 0x53640 / 0x536d8 / 0x53690 / 0x536c0 / 0x53670 — i.e. exactly
    the five [RtArm]s, with [(off, a, b) = (-1, 0, 0)] materialised as
    immediates at the four plain arms and left in live registers at
    [ArmNeq]. *)
Lemma arm_vacuous_dead :
  forall C pix s corrupt, assert_rt C pix s corrupt true <> RtFail (rf_plain ArmVacuous).
Proof.
  intros C pix s corrupt. unfold assert_rt.
  destruct (sh_total s =? 0); [discriminate|].
  destruct (cd_enc C pix s) as [enc|]; [|discriminate].
  destruct (Z.of_nat (length enc) <=? kHdr); [discriminate|].
  destruct (cd_dec C _ s) as [dec|];
    [destruct (rt_cmp _ 0 dec pix) as [[[i a] b]|]|]; discriminate.
Qed.

(** With those three gone, only [ArmIhdr] and [ArmNeq] can fire, and both
    are decided by the codec. *)
Lemma live_arms :
  forall C pix s corrupt f,
    ReachableShape s -> codec_body C ->
    assert_rt C pix s corrupt true = RtFail f ->
    rf_arm f = ArmIhdr \/ rf_arm f = ArmNeq.
Proof.
  intros C pix s corrupt f Hs Hb H.
  pose proof (reachable_total_pos s Hs) as Hpos.
  unfold assert_rt in H. rewrite (proj2 (Z.eqb_neq _ _)) in H by lia.
  destruct (cd_enc C pix s) as [enc|] eqn:He; [|discriminate].
  rewrite (proj2 (Z.leb_gt _ _)) in H
    by (apply Hb with (pix := pix) (s := s); exact He).
  destruct (cd_dec C _ s) as [dec|];
    [destruct (rt_cmp _ 0 dec pix) as [[[i a] b]|]|];
    inversion H; subst; cbn; tauto.
Qed.

(** *** [rt_viol]: does any round-trip guard fire on the input bytes?

    A function of the FILE BYTES ALONE (E2), which is what makes the
    per-file classification independent of the allocation pattern.  The two
    round-trip phases run in source order ([P2] then [P3]); [P2] exits
    the process if it fires, so [P3] is only reached when [P2] is clean. *)
Definition rt_ed (C : Codec) (d : list Z) : RtOutcome :=
  if Z.of_nat (length d) <? 4 then RtSkip
  else let s := ed_shape d in
       assert_rt C (synth_bytes d (sh_total s)) s false true.

Definition rt_de (C : Codec) (d : list Z) : RtOutcome :=
  match cd_front C d with
  | None => RtSkip
  | Some (s, pix) => assert_rt C pix s false true
  end.

Definition rt_outcome (C : Codec) (d : list Z) : RtOutcome :=
  match rt_ed C d with
  | RtFail f => RtFail f
  | _        => rt_de C d
  end.

Definition rt_viol (C : Codec) (d : list Z) : bool :=
  match rt_outcome C d with RtFail _ => true | _ => false end.

(** Route B's message: the exact bytes the binary would write.  Defined
    here so that keeping the arm costs no interface change. *)
Definition rt_viol_msg (C : Codec) (d : list Z) : option (list Z) :=
  match rt_outcome C d with
  | RtFail f => Some (rt_msg f)
  | _        => None
  end.

Lemma rt_viol_msg_iff :
  forall C d, rt_viol C d = true <-> exists m, rt_viol_msg C d = Some m.
Proof.
  intros C d. unfold rt_viol, rt_viol_msg.
  destruct (rt_outcome C d); split; try discriminate;
    intros H; try (destruct H; discriminate); eauto.
Qed.

(** *** The caller obligations on the codec — the [_wf] predicate *)
Definition codec_front_wf (C : Codec) : Prop :=
  forall d s pix, cd_front C d = Some (s, pix) ->
                  RS_de s /\ Z.of_nat (length pix) = sh_total s.

Definition codec_wf (C : Codec) : Prop := codec_body C /\ codec_front_wf C.

(** *** Route A: the round-trip theorem, and the collapse it buys

    [codec_ed_id] is exactly the pixel-domain identity
    [decode(encode(P)) = P] on the reachable shapes.  It is the ONE
    obligation the round-trip mathematics owes; everything else about the
    rt arm is discharged here, once. *)
Definition codec_ed_id (C : Codec) : Prop :=
  forall s pix enc,
    ReachableShape s ->
    Z.of_nat (length pix) = sh_total s ->
    cd_enc C pix s = Some enc ->
    cd_dec C enc s = Some pix.

Lemma rt_cmp_refl : forall n i l, rt_cmp n i l l = None.
Proof.
  induction n as [|n IH]; intros i l; cbn; [reflexivity|].
  now rewrite Z.eqb_refl.
Qed.

Lemma assert_rt_clean :
  forall C pix s,
    ReachableShape s -> codec_body C -> codec_ed_id C ->
    Z.of_nat (length pix) = sh_total s ->
    assert_rt C pix s false true = RtSkip \/ assert_rt C pix s false true = RtOk.
Proof.
  intros C pix s Hs Hb Hid Hlen.
  pose proof (reachable_total_pos s Hs) as Hpos.
  unfold assert_rt. rewrite (proj2 (Z.eqb_neq _ _)) by lia.
  destruct (cd_enc C pix s) as [enc|] eqn:He; [|now left].
  rewrite (proj2 (Z.leb_gt _ _)) by (apply Hb with (pix := pix) (s := s); exact He).
  cbn match. rewrite (Hid s pix enc Hs Hlen He).
  rewrite rt_cmp_refl. now right.
Qed.

Theorem rt_viol_false :
  forall C, codec_wf C -> codec_ed_id C -> forall d, rt_viol C d = false.
Proof.
  intros C [Hb Hf] Hid d. unfold rt_viol, rt_outcome.
  assert (Hed : rt_ed C d = RtSkip \/ rt_ed C d = RtOk).
  { unfold rt_ed. destruct (Z.of_nat (length d) <? 4); [now left|].
    apply assert_rt_clean; auto using ed_shape_reachable.
    - now rewrite synth_bytes_length, Z2Nat.id
        by (apply Z.lt_le_incl, reachable_total_pos, ed_shape_reachable). }
  assert (Hde : rt_de C d = RtSkip \/ rt_de C d = RtOk).
  { unfold rt_de. destruct (cd_front C d) as [[s pix]|] eqn:Hfr; [|now left].
    destruct (Hf d s pix Hfr) as [Hrs Hlen].
    apply assert_rt_clean; auto. now right. }
  destruct Hed as [-> | ->]; destruct Hde as [-> | ->]; reflexivity.
Qed.

(** The Route-A payoff, stated the way the round-trip arm consumes it: under
    the round-trip theorem the arm is definitionally the continuation, so
    the 134 printing walk is never written.  Route B keeps [rt_viol] and
    [rt_viol_msg] as they stand and needs no change here. *)
Corollary rt_arm_collapses :
  forall (A : Type) (fail cont : A) C,
    codec_wf C -> codec_ed_id C ->
    forall d, (if rt_viol C d then fail else cont) = cont.
Proof. intros A fail cont C Hwf Hid d. now rewrite rt_viol_false. Qed.
