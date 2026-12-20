(** * Spec.PngModel.Harness — transcription of the fuzz driver's own logic.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  Depends only on
    [Spec.PngModel.Base] and Stdlib.  Nothing here mentions RISC-V, the
    memory images, the trusted spec, or the trace-set machinery
    ([Common/ShapeBudget.v], WP-1's package): this file supplies the
    SOURCE-LEVEL functions those trace sets are stated against — the size
    predicates, the message byte strings, and [rt_viol] — and nothing else.

    Sources, transcribed in full and BUG-FOR-BUG (in-container
    [/harness/problem/materials/harness/src/], host copies at
    [data/libpng4--aug14/materials/harness/src/]):

    - [png_harness.c]   (455 lines) — the fuzz target: the six phases, the
      allocator/error hooks, the two I/O sinks, and the round-trip core.
    - [provable_main.c] (121 lines) — the replay driver: [read_all], the
      64 MiB input limit, and the four loud [exit(2)] messages.
    - [grow_buf.h]      ( 31 lines) — malloc/copy/free growth (no realloc).

    Build defines of the delivered binary (from [build.sh]'s
    [build_provable], confirmed against the binary's rodata):
    [-DHARNESS_ROUNDTRIP -DHARNESS_WRITE -DHARNESS_PROGRESSIVE
     -DHARNESS_SIMPLIFIED -DHARNESS_FAIL_EXIT=134 -DHARNESS_QUIET].
    Every [#ifdef] below is resolved at those settings; the disabled
    branches ([abort()] instead of [exit(134)], the non-quiet banners, the
    [selftest OK] line) are NOT transcribed, and their absence is confirmed
    by the binary's string table (no [selftest OK], no
    [provable_main: running], no [Running: ], no [Done:    ]).

    WHY THIS FILE MATTERS.  On a clean run the binary's trace is SILENT:
    file reads emit no events, allocation is trace-silent, and the QUIET
    build suppresses all printing.  The ONE place where a value computed by
    libpng/zlib decides an observable outcome is the round-trip guards
    inside [assert_roundtrip] ([png_harness.c:308-338]).  [rt_viol] below is
    the predicate that says whether those guards fire.

    Two facts established by other lanes and USED here:

    - **E2 is closed**: no NULL-tolerated, output-relevant allocation site
      exists on the encode path.  Consequently [rt_viol] is a function of
      the FILE BYTES ALONE, independent of which allocations the kernel
      refused — which is why [cd_enc]/[cd_dec] below are the ALL-SUCCESS
      codec functions and allocation refusal appears only as [RtSkip].
    - **HFLAG**: [harness_alloc_failed] ([png_harness.c:71]) is consulted at
      exactly ONE place, [:322].  See §3 for the per-site table; several
      harness-side allocation failures deliberately do NOT set it, because
      they return before any comparison is reached.  The model records what
      the C does, not what a tidy design would do.

    Structure (matching [Inftrees.v]'s shape: constants, then per-C-function
    transcriptions with line citations, [nat]-fuelled [Fixpoint]s whose fuel
    is read off the C loop, a record for loop-carried state, and a [_wf]
    predicate collecting caller obligations):

      §0  byte strings and the printf renderings
      §1  constants
      §2  colour types and [channels_of]
      §3  the allocator hooks, the error hooks, and the two sinks
      §4  [provable_main.c]: [read_all], its outcomes and its messages
      §5  the round-trip core: [Shape], [Codec], [assert_rt], [RT_MSG]
      §6  [ReachableShapes] and the synthesised pixel family
      §7  [LLVMFuzzerTestOneInput]: the six phases
      §8  facts: the dead guard arms and the Route-A collapse of [rt_viol]

    VALIDATED AGAINST THE DELIVERED BINARY [/harness/reference_binary]
    (tools in [a working folder], all via the qemu
    GDB-RSP tracer described in that directory's README.md):

    - [rtsweep.py shapes] — EXHAUSTIVE over the whole [RS_ed] family:
      all 32768 [(data[0..3])] combinations driven through
      [LLVMFuzzerTestOneInput], reading the seven argument registers of
      [assert_roundtrip].  32768/32768 shapes reproduced by [ed_shape],
      129,792,000 pixel bytes reproduced by [synth_bytes], 0 mismatches;
      every call carried [corrupt = 0, expect_ok = 1].
    - [rtexhaust.py] — the same 32768 shapes end to end, binary unmodified
      and unstubbed: every run exits 0 with empty stdout and stderr, i.e.
      no round-trip guard fires anywhere in the family.
    - [rtcorpus.py] — 264 real PNGs (pngsuite + 12 generated large/odd
      images) and the 401 injected family inputs: 797 [assert_roundtrip]
      calls, all with [corrupt = 0, expect_ok = 1]; 252 + 401 from the P2
      site and 144 from the P3 site; every P2 shape in [RS_ed], every P3
      shape in [RS_de] (12 of them outside the 64x64 box); every
      [encode_raw] that returned 1 produced at least 67 bytes; every
      [decode_raw] returned 1.
    - [rtmsg.py] — [rt_fail] synthesised on the real binary with 14
      argument tuples: all 18 message byte strings in this file (five
      [rt_what] literals, four [provable_main] messages, nine [RT_MSG]
      renderings) reproduce the binary's output byte for byte, and the
      exit status is 134.
    - the [MAX_INPUT] boundary is confirmed by running the binary on files
      of 2^26 - 1 (silent, exit 0), 2^26 and 2^26 + 1 (exit 2 with
      [MSG_LM]) bytes; [MSG_CO] and [MSG_RD] by running it on a missing
      path, the empty path, ["."] and ["/tmp"]; and [MSG_OOM] by forcing
      [read_all]'s [malloc(1 << 16)] and its [grow_buf] malloc to return
      NULL over RSP — both print the same string and exit 2.
    - [rw_shape] / [rw_interlace] checked against [png_set_IHDR]'s
      arguments inside [run_write] on 8 inputs, 0 mismatches.

    Full record with reproduction commands:
    [wp4-harness-validation.txt].

    Worth knowing when reading those numbers: a real PNG always begins with
    the same four signature bytes, so EVERY valid PNG produces the SAME P2
    shape [(w,h,bd,ct) = (15,8,8,2)] — 236 of the 252 corpus files land
    there.  The corpus alone therefore validates almost nothing about
    [ed_shape]; the exhaustive injected sweep is the evidence. *)

(* [String] is required BEFORE [List] on purpose: both export a [length],
   and every [length] below is the list one. *)
From Stdlib Require Import Bool ZArith String Ascii List Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Base.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Harness () := KReplay.lz_vm "##BhI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbK!sa?2!sD=8positive!sKI3!tq,4Init9Datatypes4bool00K!sF15Logic2eq01I!s@;0C!s@73iffI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Harness5RaOut00K!t,~t05!wv>ebC!tJy9MAX_INPUT!uS~ut04!uS=mul!sC<2leK!yWA!y=93and!{g>2lt!sB<6ltb_ltK!s}<1!{9<:comparison!tK>7!sL%!uO=!sm/3!{R86eq_ind!uq85False00!sC84True!}':!sB%1!t?89!s{$_ind!wU=list01I4!um&9micromega:ZM!s1';!v&%!yu$!tq4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!wP5!u@-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!tZI5!vCF3!wn<8B!sJ&C!z_@CZ!sT$Checker_sound!sXA=!sX0C!zS<4f!|L0!#<d51!#5AA2!#4b@ge!wsE5!#9=y6ra_run!u7<3nat!y@>!sE$1!tjz;read_all_ok!#?:9x!#?n;x!}RH5".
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

(** [png_harness.c:25] [static const int kHdr = 8;] — the PNG signature
    length, and also the [size < 8] gate of [LLVMFuzzerTestOneInput]. *)
Definition kHdr : Z := 8.

(** [png_harness.c:26] [#define MAX_ALLOC 8000000]. *)
Definition MAX_ALLOC : Z := 8000000.

(** [provable_main.c:51] [#define MAX_INPUT (64u << 20)]. *)
Definition MAX_INPUT : Z := 67108864.

(** [provable_main.c:61] [size_t cap = 1 << 16]. *)
Definition READ_CAP0 : Z := 65536.

(** [png_harness.c:203] [exit(HARNESS_FAIL_EXIT)] with
    [-DHARNESS_FAIL_EXIT=134].  134 mirrors SIGABRT's observable low byte
    without [abort()]'s unmodeled [rt_sigprocmask]/[tgkill]. *)
Definition HARNESS_FAIL_EXIT : Z := 134.

(** [provable_main.c:59,65,74,88] — every loud driver error exits 2. *)
Definition EXIT_IOERR : Z := 2.

(** [png_harness.c:218] [size_t nc = b->cap ? b->cap : 1024]. *)
Definition DYN_CAP0 : Z := 1024.

(** [png_harness.c:316] [if (corrupt && enc.len > 60)]. *)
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

(** [png_harness.c:234-242].  The [default: return 0] arm covers PALETTE
    (3) and every out-of-range value; the harness never builds one, but the
    transcription keeps the arm. *)
Definition channels_of (ct : Z) : Z :=
  if ct =? PNG_CT_GRAY       then 1 else
  if ct =? PNG_CT_GRAY_ALPHA then 2 else
  if ct =? PNG_CT_RGB        then 3 else
  if ct =? PNG_CT_RGB_ALPHA  then 4 else 0.

(** ** §3  Allocator hooks, error hooks, and the two I/O sinks *)

(** [png_harness.c:73-79]:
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
    ([:94, :112, :141, :254, :283, :368]).  The two [decode_raw] creations
    at [:276]/[:278] are the exception — they run BEFORE [:283]'s
    [png_set_mem_fn] and therefore use the default allocator; the C
    compensates by setting the flag by hand at [:277]/[:279]. *)

(** [png_harness.c:36-43], enabled by [-DHARNESS_QUIET]:
<<
    static void quiet_error(png_structp p, png_const_charp msg) { png_longjmp(p, 1); }
    static void quiet_warning(png_structp p, png_const_charp msg) { }
>>
    Both are installed as the [error_fn]/[warn_fn] of every [png_struct]
    the harness creates ([PNG_ERR_HOOKS], [:44]).  Neither writes a byte:
    this is the whole of the QUIET property at the libpng boundary.
    [quiet_error] does not return (libpng requires it not to); it unwinds
    to the enclosing [setjmp(png_jmpbuf(p))], which in every case returns
    from the phase or returns 0 from [encode_raw]/[decode_raw]. *)
Definition quiet_error_emits   : bool := false.
Definition quiet_warning_emits : bool := false.

(** [png_harness.c:60-64], the counting write sink used by [run_write]:
<<
    typedef struct { size_t n; } SinkState;
    static void mem_write(png_structp p, png_bytep d, size_t len) { s->n += len; }
>>
    The payload [d] is discarded; [s->n] is never read.  So the whole write
    phase is value-irrelevant, and this is the fact that says so. *)
Definition mem_sink_step (n len : Z) : Z := n + len.

(** [png_harness.c:214-231], the growable encoder sink.  Growth is by
    [grow_buf()] (malloc / memcpy / free — [grow_buf.h:21-29]), NEVER by
    [realloc], because [realloc] on an mmap-served musl block issues
    [mremap], which the trusted syscall model does not cover. *)
Record DynBuf : Type := mkDynBuf {
  db_len : Z;             (** [b->len] *)
  db_cap : Z;             (** [b->cap] *)
  db_bytes : list Z       (** the first [db_len] bytes of [b->buf] *)
}.

Definition db_empty : DynBuf := mkDynBuf 0 0 [].

(** [png_harness.c:219-220] [while (nc < b->len + n) nc *= 2].  Fuel 64
    exceeds the 64 doublings a [size_t] admits. *)
Fixpoint dyn_grow (k : nat) (nc need : Z) : Z :=
  match k with
  | O => nc
  | S k' => if nc <? need then dyn_grow k' (nc * 2) need else nc
  end.

(** The capacity [dyn_write] settles on for a write of [n] bytes.  Equals
    [db_cap b] when no growth is needed ([:217]'s test fails). *)
Definition dyn_newcap (b : DynBuf) (n : Z) : Z :=
  if db_cap b <? db_len b + n
  then dyn_grow 64%nat (if db_cap b =? 0 then DYN_CAP0 else db_cap b) (db_len b + n)
  else db_cap b.

(** One [dyn_write] call, on the all-success path ([grow_buf] returned
    non-NULL; on NULL the C raises [png_error(p, "sink oom")] — SILENT, and
    it makes the enclosing [encode_raw] return 0, i.e. an [RtSkip]).
    [:229]'s [if (n) memcpy(...)] guard against [memcpy(NULL, d, 0)] has no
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
    [png_malloc] in [png_harness.c] and [provable_main.c]); the only site
    not listed is [png_harness.c:410], inside
    [harness_roundtrip_selftest], which no code path in the delivered
    binary reaches (see the note at [arm_vacuous_dead]). *)
Inductive AllocSite : Set :=
| AS_ra_init      (** [provable_main.c:62]  [malloc(1 << 16)]              *)
| AS_ra_grow      (** [provable_main.c:78]  [grow_buf(buf, len, cap)]      *)
| AS_ed_orig      (** [png_harness.c:350]   [malloc(total)] for the pixels *)
| AS_ar_dec       (** [png_harness.c:317]   [malloc(total)] for [dec]      *)
| AS_enc_struct   (** [png_harness.c:248]   png_create_write_struct        *)
| AS_enc_info     (** [png_harness.c:250]   png_create_info_struct         *)
| AS_enc_rows     (** [png_harness.c:260]   [malloc(8 * h)] in encode_raw  *)
| AS_dec_struct   (** [png_harness.c:276]   png_create_read_struct         *)
| AS_dec_info     (** [png_harness.c:278]   png_create_info_struct         *)
| AS_dec_rows     (** [png_harness.c:293]   [malloc(8 * h)] in decode_raw  *)
| AS_de_struct    (** [png_harness.c:362]   png_create_read_struct  (P3)   *)
| AS_de_info      (** [png_harness.c:364]   png_create_info_struct  (P3)   *)
| AS_de_p1        (** [png_harness.c:388]   [malloc(4 * w * h)]            *)
| AS_de_rows      (** [png_harness.c:390]   [malloc(8 * h)]                *)
| AS_rw_row       (** [png_harness.c:123]   [malloc(rb)] in run_write      *)
| AS_simpl_buf    (** [png_harness.c:447]   [malloc(nbytes)]               *)
| AS_dyn_grow     (** [png_harness.c:220]   [grow_buf] inside dyn_write    *)
| AS_libpng.      (** every [limited_malloc] call ([:73]) and hence every
                      libpng-internal allocation, incl. [png_malloc] at
                      [:163]                                               *)

(** Does a failure at this site set [harness_alloc_failed]?  The writes are
    at [png_harness.c:75, :77] (inside [limited_malloc]) and [:277, :279,
    :294] (by hand in [decode_raw]) — and NOWHERE else.  In particular the
    four harness-side mallocs at [:317], [:350], [:388], [:390] and the two
    P3 struct creations at [:362], [:364] deliberately do NOT set it: each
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
    silently, so [encode_raw] returns 0 and [assert_roundtrip] returns at
    [:314] — a skip, NOT a driver OOM. *)
Definition as_loud (a : AllocSite) : bool :=
  match a with AS_ra_init | AS_ra_grow => true | _ => false end.

(** Sites whose failure can be reached BETWEEN the flag clear at [:319] and
    the flag test at [:322] — i.e. the sites the flag actually has to
    cover.  [AS_ar_dec] is excluded because [:317] precedes the clear;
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
    [!ok && !harness_alloc_failed] at [:322] implies the decode ran its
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

(** ** §4  [provable_main.c]: [read_all], its outcomes, and its messages *)

(** The four loud driver messages.  Format strings confirmed byte-for-byte
    against the delivered binary's rodata (file offsets 0x43720, 0x43740,
    0x43760, 0x437a0); the trailing ['\n'] is INSIDE each format string, so
    each is one [fprintf], i.e. one unbuffered [writev] on musl's stderr. *)

(** [provable_main.c:58] ["provable_main: cannot open %s\n"]. *)
Definition MSG_CO (p : list Z) : list Z :=
  bos "provable_main: cannot open " ++ p ++ [LF].

(** [provable_main.c:64] and [:80] ["provable_main: out of memory\n"] — the
    SAME string at both sites, so the two loud allocation failures are
    observationally identical and contribute one trace, not two. *)
Definition MSG_OOM : list Z :=
  bos "provable_main: out of memory" ++ [LF].

(** [provable_main.c:87] ["provable_main: read error on %s\n"]. *)
Definition MSG_RD (p : list Z) : list Z :=
  bos "provable_main: read error on " ++ p ++ [LF].

(** [provable_main.c:73-74].  The C splits the literal across two source
    lines; concatenated it is
    ["provable_main: %s is at or above the %u-byte input limit\n"], and the
    [%u] argument is [MAX_INPUT], rendered "67108864". *)
Definition MSG_LM (p : list Z) : list Z :=
  bos "provable_main: " ++ p ++ bos " is at or above the "
  ++ u_dec MAX_INPUT ++ bos "-byte input limit" ++ [LF].

(** The outcome of one [read_all] call ([provable_main.c:55-97]). *)
Inductive RaOut : Set :=
| RaOpenFail            (** [:56-60]  open() < 0        -> [MSG_CO], exit 2 *)
| RaOom                 (** [:63,:79] malloc/grow NULL  -> [MSG_OOM], exit 2 *)
| RaReadErr             (** [:86-89]  read() < 0        -> [MSG_RD], exit 2 *)
| RaLimit               (** [:72-76]  len == cap >= MAX_INPUT -> [MSG_LM], exit 2 *)
| RaOk (len cap : Z).   (** [:94-96]  full file read; [cap] = final capacity *)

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
    [:68]'s [len == cap] test cannot distinguish end-of-file from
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

(** The documented boundary ([provable_main.c:45-49]): strictly below
    [MAX_INPUT] is read in full, [MAX_INPUT] or more is refused. *)
Definition sz_refused (n : Z) : bool := MAX_INPUT <=? n.

(** [png_harness.c:427] [if (size < (size_t)kHdr) return 0;] — the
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

(** The classification WP-1's [FBig] arm needs: the driver refuses a file
    for the input-limit reason EXACTLY when [sz_refused] says so.  (The
    outcome does not depend on how the kernel chunks the reads: [len] can
    only reach [cap] when the file has at least [cap] bytes, so a partial
    read changes the number of [read] syscalls — all event-free — and
    nothing else.) *)
Lemma read_all_limit_iff : forall n, read_all_ok n = RaLimit <-> MAX_INPUT <= n.
Proof.
  ltac2:(KReplay.run1z (kr_t_Harness ()) [] "#'{pp%1p%2p%3p'2g0000S10g000NS11f!s0$kS12g001IS13Q!s%Og001nS14O1!s$AS15O1S16O2g002SS17g0033S18Q17f0O2S19g003MS1:Q17Q11f1Q16O2f0O3!s7$!s='3!s=+g003gS1;Q1:g004@S1<!sJ$<f1g005_S1=f4!sT$!s=%g007>S1>g007[S1?!sA$S1@g009<S1A!sL%Q11f4g00:[S1BQ16Q12!ua$!uY$S1CO2S1DO2Q!t'%D!t''Q1>Q1?!s7$S1EQ!st0Q1BQ1DQ!sb%F!sb+F!sb3FO2S1G!sb6F!sb&H!sb+H!sb3HO2S1I!sb6H!sb&J!sb+J!sb3JO2S1K!sb6J!sb&L!sb+L!sb3LO2S1M!sb6L!sb&N!sb+N!sb3NO2S1O!sb6N!sb&P!sb+P!sb3PO2S1Q!sb6P!sb&R!sb+R!sb3RO2S1S!sb6R!sb&T!sb+T!sb3TO2S1U!sb6T!sb&V!sb+V!sb3VO2S1W!sb6V!sb&X!sb+X!sb3XO2S1Y!sb6X!sb&Z!sb+Z!sb3ZO2S1[!sb6Z!sb&\!sb+\!sb3\O2S1]!sb6\!sb&^!sb+^!sb3^O2S1_!sb6^!sb&`!sb+`!sb3`O2S1a!sb6`!sb&b!sb+b!sb3bO2S1c!sb6b!sb&d!sb+d!sb3dO2S1e!sb6d!sb&f!sb+f!sb3fO2S1g!sb6f!sb&h!sb+h!sb3hO2S1i!sb6h!sb&j!sb+j!sb3jO2S1k!sb6j!sb&l!sb+l!sb3lO2S1m!sb6l!sb&n!sb+n!sb3nO2S1o!sb6n!sb&p!sb+p!sb3pO2S1q!sb6p!sb&r!sb+r!sb3rO2S1s!sb6r!sb&t!sb+t!sb3tO2S1u!sb6t!sb&v!sb+v!sb3vO2S1w!sb6v!sb&x!sb+x!sb3xO2S1y!sb6x!sb&z!sb+z!sb3zO2S1{!sb6z!sb&|!sb+|!sb3|O2S1}!sb6|!sb&~!sb+~!sb3~O2S20!sb6~!sb%21!sb'!s0%!sb-!s7%AQ1An010!s#$20000S22!s7-101!sE01!sB~!sB~!sB~!sB~!sB~!sB~!sB~!sB~!sBJ!s4zQ1AO3g00;8S23!#FN&!s%>5!#I:924f4O2O2i201EpB1120f1!#Hh+2!#Gw$25g00;TS26O3Q10Q10g00<4S2!#I;,1f0O2S28Q26!th$<OS29f2f1O2pB1000S2:Q29!sN%!t0-f1O2S2;!s]$S2<!sR%Q2<Q29f3f2!sd'g00<k!sc%f1n20!v+'12!s-%0i211mpB0121i221n!s1$2S2=!u#%Q2:!uU$1!s+$2S2>f0f4Q16f1O3S2?Q29!s5$O2g00=KS2@!tr$<Q1=f5!#K8%AO3S2AQ23Q24f!v6$B!t}'!s9$5O2S2C!s^,6!s^,!sN'A!#LH$=fS2Dg00>LS2E!st&g00>mS2F!v\$?SS2G!sm&7!wK&H!s6$<p-0f0g00?oS2IQ!s%'g00@Li231ri243leni253capn011230005!vF&020124125i261e!vD$6S2Jg00@hS2KQ1Af1O6!sx%ADQ2I!xF%Li272H1pB2127i282H0!sb$8Q2Bei291H!s5$9Q2Cp-!y8&AcS2Mg00BCS2NO1g00BoS2OQ!s3&COQ10!xm%Pg00CmS2QQ10!sB$DKS2Rg00DoS2S!s;'EZS2Tg00F9S2UQ2Ug00FYS2Vg00G9S2WQ!sQ&Q2TQ!sG$Q!sB%]S2X!t`%HHS2Y!x|$4!w7$HkS2Zg00IR!y<$4O2S2[O4g00J5S2\O7S2]g00JUS2^Q2UO1Q2R!t47Q!tK9Q!tF$Q2[g00K7S2_Q!tL%!x>%`O4Q2\O7Q!t&&g00K^!sm7f3O6S2aO8O8g00LB!sJ,VO2S2bg00Ldf0f2Q18Q17Q26!|p'g00MVf0f2O2!|o$dg00NB!v&%Naf1O3O4S2ci2:4__ff!xL$:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!x`$=i2>4__p!s4%>!xk%!{w&!yP$d!~T$!#U9$!{n&!s++12=!s+$>f0!|E&2H!|>$f7f1f2O4i2?7__arith!tJ$?pB0000O4!s4$0!s+$9!tH$!sg%7Q25g00O?S2e!#4Z&Q!#4U'28Q!s=$23!t+$!#4G'fQ23f!zI$!sO';!sO$S2g!}o'gQ23f2f3!#4>,O_!#4>@@1y!th$@i2A1x!s1$AS2h!tc'f!up$@!s+$AS2iQ2?Q23Q16f4O2Q11f5!#W2+9!#6/+6!s<$!#Y:38!s=-;!#41&!#CD$@!#Cu'f1Q1=f9!#X2/!#X#09!#Wj%=!s0+!s@%G!sL3H!sL+!#W^,I!sL3J!sL+!#WH,K!sL3L!sL+!#W2,M!sL3N!sL+!#Vt,O!sL3P!sL+!#V^,Q!sL3R!sL+!#VH,S!sL3T!sL+!#V2,U!sL3V!sL+!#Ut,W!sL3X!sL+!#U^,Y!sL3Z!sL+!#UH,[!sL3\!sL+!#U2,]!sL3^!sL+!#Tt,_!sL3`!sL+!#T^,a!sL3b!sL+!#TH,c!sL3d!sL+!#T2,e!sL3f!sL+!#St,g!sL3h!sL+!#S^,i!sL3j!sL+!#SH,k!sL3l!sL+!#S2,m!sL3n!sL+!#Rt,o!sL3p!sL+!#R^,q!sL3r!sL+!#RH,s!sL3t!sL+!#R2,u!sL3v!sL+!#Qt,w!sL3x!sL+!#Q^,y!sL3z!sL+!#QH,{!sL3|!sL+!#Q2,}!sL3~!sL+!#Pt+!#Pi19!#PC%=!s0'!#P9~!#P9~!#P9~!#P9~!#P9~!#P9~!#P9~!#P9~!#P9~!#P9LQ1AO3!#Ba%9!#OD$B2E!#BN$B!#OE-7!#oC$2jQ26O3Q2=Q2>f0f9Q1D!#M,$kQ29f!#>n%!#M$+!~=%!#?=$=f:!sE$!tP00!#MB%l!tS&;O2S2m!#MB/:O2S2n!sx9;!sx;!sh'lQ1:Q2DQ!#MR$;O2Q2FO3Q!#MH%!ss1<!ss6S2oQ2JQ!#L\-Q2L!#LJ$!#LD&me!#L?&n!#FR&MQ2NO1Q!#L0%Q2PQ!#Kw%!#J4;]Q!#JV`Q2_g00P?S2p!s7$`!#J_&CO2S2qO3S2r!#Jd1Q!#JG$Q2bQ2c!#IG$!#I;$!#I2$!#I&$!#Hz0!#Hp&D!#HpHo!#Hp$<!#Hp$!#He5B!#He,B!#Gx&j!#HI%hQ2iQ2kQ23Q1Df9O2Q11f:!#EC+!#Fi,;!s<$!#Fi3=!s=-!#Fi;!#FW-!#Fu$>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO=>!#FO'>!#FO~!#FO~!#FO~!#FO~!#FO~!#FO~!#FO~!#FO~!#FO~!#FOD!#FA->!#FA$C2E!#l'$C!#FA-<!$5z$2s!#FA0>Q1F!#FA$tQ29f!#>:%!#FA8!s2%!#>m$=f!$6s$!t\00!tj6S2u!tm&@O2S2v!#F[/?O2S2w!t:E@!t:I!t&'u!#Fu/@!#Fu=!t51A!t5DS2x!#G7Cv!#G7'w!#G7~!#G7CQ!#G2%rQ!#G#$y!#G#lF!#G#Hx!#G#$A!#G#;C!#G#,C!#G#&s!#G#/tQ23Q1Ff>O2Q11f?!#EM+!#G#,@!s<$!#G#3B!s=-!#G#G!#Fm-!#G3$C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe=C!#Fe'C!#Fe~!#Fe~!#Fe~!#Fe~!#Fe~!#Fe~!#Fe~!#Fe~!#Fe~!#Fe6!#FW-C!#FW$D2E2pB112D!#FW-A!$To$2z!#FW0CQ1H!#FW${Q29f!#=^%!#FWD!s2%!#>E$=fD!s]$!th00!u+DS2|!u/&EO2S2}!#Fq/DO2S2~!tTQE!tTW!tD'|!#G3/E!#G3I!tO1F!tORS30!#GMC}!#GM'~!#GM~!#GMKy!#GM$31!#GMlH!#GMG3!#kz$fF!#GM;D!#GM,D!#GM&z!#GM/{Q23Q1HfCO2Q11fD!#Eg+!#GM,E!s<$!#GM3G!s=-!#GMS!#G;-!#GY$H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3=H!#G3'H!#G3~!#G3~!#G3~!#G3~!#G3~!#G3~!#G3~!#G3~!#G3~!#G3$!#F}-H!#F}$E2E3pB112E!#F}-F!$t2$32!#F}0HQ1Jf1O3S33Q29f!#=&%!#F}P!s2%!#=u$=fI!si$!uF`S34!uI&!u%$5!#G?/IO2S36!tn]J!tne!t^&34!#GY/J!#GYU!ti1K!ti`S37!#GsB35!#Gs&36!#Gs~!#GsJ31!#Gs%8!#GslJ!#GsH7!#Gs$K!#Gs;E!#Gs,E!|V&32!#Gs-3!}/$1JfHO2Q11fI!#F%+!#Gs,J!s<$!#Gs3L!s=-!#Gs_!#Ga-!#H#$M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY=M!#GY'M!#GY~!#GY~!#GY~!#GY~!#GY~!#GY~!#GY~!#GY~!#GYI!s4P!#GK-M!#GK$F2E4pB112F!#GK-K!%;s$39!#GK0MQ1L!#GK$:Q29f!#<N%!#GK\!s2%!#=M$=fN!su$!u`nS3;!uc&OO2S3<!#Ge/NO2S3=!u0iO!u0s!#H#&;!#H#/O!#H#a!u'1P!u'nS3>!#HAC<!#HA'=!#HA~!#HAK8!#HA%?!#HAlL!#HAH>!#HA$P!#HA;F!#HA,F!#HA&9!#HA/:Q23Q1LfMO2Q11fN!#FC+!#HA,O!s<$!#HA3Q!s=-!#HAk!#H/-!#HM$R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#=R!#H#'R!#H#~!#H#~!#H#~!#H#~!#H#~!#H#~!#H#~!#H#~!#H#,!s4^!#Gq-R!#Gq$G2E5pB112G!#Gq-P!%\&$3@!#Gq0RQ1N!#Gq$AQ29f!#;r%!#Gqh!s2%!#<}$=fS!t%$!uz|S3B!u}&TO2S3C!#H3/SO2S3D!uJuT!uJ~!#HM,B!#HM/T!#HMm!uE1U!uE|S3E!#HgCC!#Hg'D!#Hg~!#HgK?!#Hg%F!#HglN!#HgHE!#Hg$U!#Hg;G!#Hg,G!#Hg&@!#Hg/AQ23Q1NfRO2Q11fS!#F]+!#Hg,T!s<$!#Hg3V!s=-!#Hgw!#HU-!#Hs$W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM=W!#HM'W!#HM~!#HM~!#HM~!#HM~!#HM~!#HM~!#HM~!#HMm!s4l!#H?-W!#H?$H2E6pB112H!#H?-UQ1PO2S3G!#H?0WQ1P!#H?$HQ29f!#;>%!#H?t!s2%!#<U$=fX!t5$!v<~!v</S3I!v?&YO2S3J!#HY/XO2S3K!ud~1=fY!ud~!ud4!#Hs&I!#Hs/Y!#Hsy!u_1Z!u_~!u_/S3L!#I5CJ!#I5'K!#I5~!#I5KF!#I5%M!#I5lP!#I5HL!#I5$Z!#I5;H!#I5,H!#I5&G!#I5/HQ23Q1PfWO2Q11fX!#Fw+!#I5,Y!s<$!#I53[!s=-!#I5~!s2&!#H{+!#IA$\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs=\!#Hs'\!#Hs~!#Hs~!#Hs~!#Hs~!#Hs~!#Hs~!#Hs~!#HsQ!s4z!#He-\!#He$I2E7pB112I!#He-ZQ1RO2S3N!#He0\Q1R!#He$OQ29f!#:b%!#He~!s2'!#<,$=f]!tA$!vV~!vV=S3P!vY&^O2S3Q!#I#/]O2S3R!u~~!u~2^!u~~!u~B!#IA&P!#IA/^!#IA~!#IA%!uy1_!uy~!uy=S3S!#I[CQ!#I['R!#I[~!#I[KM!#I[%T!#I[lR!#I[HS!#I[$_!#I[;I!#I[,I!#I[&N!#I[/OQ23Q1Rf\O2Q11f]!#G9+!#I[,^!s<$!#I[3`!s=-!#I[~!#I[3!#II-!#Ig$a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA=a!#IA'a!#IA~!#IA~!#IA~!#IA~!#IA~!#IA~!#IA~!#IA5!s4~!s4,!#I3-a!#I3$J2E8pB112J!#I3-_Q1TO2S3U!#I30aQ1T!#I3$VQ29f!#:-%!#I3~!#I30!s2%!#;]$=fb!tM$!vp~!vpKS3W!vs&cO2S3X!#IM/bO2S3Y!v@~!v@>c!v@~!v@P!#Ig&W!#Ig/c!#Ig~!#Ig5!v;1d!v;~!v;KS3Z!#J%CX!#J%'Y!#J%~!#J%KT!#J%%[!#J%lT!#J%HZ!#J%$d!#J%;J!#J%,J!#J%&U!#J%/VQ23Q1TfaO2Q11fb!#GS+!#J%,c!s<$!#J%3e!s=-!#J%~!#J%?!#Io-!#J5$f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig=f!#Ig'f!#Ig~!#Ig~!#Ig~!#Ig~!#Ig~!#Ig~!#Igu!s4~!s4;!#IY-f!#IY$K2E9pB112K!#IY-dQ1VO2S3\!#IY0fQ1V!#IY$]Q29f!#9R%!#IY~!#IY<!s2%!#;5$=fg!tY$!w2~!w2YS3^!w5&hO2S3_!#Is/gO2S3`!vZ~!vZJh!vZ~!vZ^!#J5&^!#J5/h!#J5~!#J5A!vU1i!vU~!vUYS3a!#JOC_!#JO'`!#JO~!#JOK[!#JO%b!#JOlV!#JOHa!#JO$i!#JO;K!#JO,K!#JO&\!#JO/]Q23Q1Vff!#5]~!#5]K!s2%!#IZ0g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ=g!#IZ'g!#IZ~!#IZ~!#IZ~!#IZ~!#IZ~!#IZ~!#IZY!s4~!s4I!#E@%cQ!#E6'!#E+~!#E+H!s2%!#:%0h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%=h!#:%'h!#:%~!#:%~!#:%~!#:%~!#:%~!#:%~!#:%~!#:%~!#Tg/c!#PlY!#PJ>3bQ2ZQ2!#se4]!#P:B!t[$3Q1Vf0O2!#Yx%!'ML'!#P0$f0fi!'@?$212?i2L2_!'H>$LQ3`Q18!~-$AO2!#P4<i2M1bn0112M01!ws%f0O1!sO-M!s+$!#t:/!sV:J!sV-!$?m/!sV:I!sV-!$bz/!sV:H!sV-!%,a/!sV:G!sV-!%Oz/!sV:F!sV-!%qm/!sV:E!sV-!&;:/!sV:D!sV-!&\9/!sV:C!sV-!&|j/!sV:B!sV-!'G%/!sV:!sJ%M!#xL'g00Pbg00R@S3dQ!s%~dg00R_!'Vy8!s$MQ16!#z[$AO3Q2dO2e!u@/S>f0O!#gf+1?f0O2O2!#\;$2o").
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
    which is the property [provable_main.c:26-49] argues the equivalence
    theorem needs. *)
Lemma read_all_below_limit :
  forall n, 0 <= n -> n < MAX_INPUT ->
  exists c, read_all_ok n = RaOk n c /\ n < c <= MAX_INPUT.
Proof.
  ltac2:(KReplay.run1z (kr_t_Harness ()) [] "#'WMp%1p%2p%3p'2g0000S10g00;8S11g00NaS12f0O2g00<OS13f1g007[S14!s:$0NS15f!s0$kS16g001IS17Q!s%Og001nS18O1!s$AS19O1S1:!tG$2SS1;g0033S1<Q1;f0O2S1=g003MS1>Q1;Q15f3Q1:O2f0O3!s7$!s='5!s=+g00TaS1?Q10Q!uo$<4S1@Q1>g004@S1A!sX$A!uX$5_S1Bf7!sb$S1C!s@%g007>S1DQ14!s?&Eg009<S1F!sG%Q15f7g00:[S1GQ1:Q16!um$!ue$S1HO2S1IO2S1JQ!t+%IO2!s`'!s|%!sD$KQ!sw0Q1GQ1IQ!se%LO2!sb&L!sb3LO2S1M!sb6L!sb&N!sb+N!sb3NO2S1O!sb6N!sb&P!sb+P!sb3PO2S1Q!sb6P!sb&R!sb+R!sb3RO2S1S!sb6R!sb&T!sb+T!sb3TO2S1U!sb6T!sb&V!sb+V!sb3VO2S1W!sb6V!sb&X!sb+X!sb3XO2S1Y!sb6X!sb&Z!sb+Z!sb3ZO2S1[!sb6Z!sb&\!sb+\!sb3\O2S1]!sb6\!sb&^!sb+^!sb3^O2S1_!sb6^!sb&`!sb+`!sb3`O2S1a!sb6`!sb&b!sb+b!sb3bO2S1c!sb6b!sb&d!sb+d!sb3dO2S1e!sb6d!sb&f!sb+f!sb3fO2S1g!sb6f!sb&h!sb+h!sb3hO2S1i!sb6h!sb&j!sb+j!sb3jO2S1k!sb6j!sb&l!sb+l!sb3lO2S1m!sb6l!sb&n!sb+n!sb3nO2S1o!sb6n!sb&p!sb+p!sb3pO2S1q!sb6p!sb&r!sb+r!sb3rO2S1s!sb6r!sb&t!sb+t!sb3tO2S1u!sb6t!sb&v!sb+v!sb3vO2S1w!sb6v!sb&x!sb+x!sb3xO2S1y!sb6x!sb&z!sb+z!sb3zO2S1{!sb6z!sb&|!sb+|!sb3|O2S1}!sb6|!sb&~!sb+~!sb3~O2S20!sb6~!sb%21!sb'!s0%!sb-21O2S22!sb521!sb&3!sb+3!sb33O2S24!sb63!sb&5!sb+5!sb35O2S26!sb65!sb&7!sb+7!sb3!s7$FQ1Fn010!s#$20000S28!s7-101!sE01!sB~!sB~!sB~!sB~!sB~!sB~!sB~!sB~!sBJ!s4z!}Z$f0O2O3Q1@Q13!s4%Q11f0!#F`&!s%>9!#IX929O2S2:O2O2i201cpB0120O2i211EpB1121f1!#I>+!#HA%2;g00;TS2<O3!#I?$!tb$!sL'1f0O2S2=Q!sF%3f2f1O2pB1000S2>Q13!sI%!sX,!sG$S2?!sX$S2@!sR%Q2!u_$3f2!sd'g00<k!sc%f1n20!vA'12!s-%0i221m!u;$2i231n!s1$3S2A!tu&2>!uK$2!s+$3S2Bf0f6Q1:f1O3S2CQ13!s5$O2g00U;S2D!uU1AQ1Bf8!sG$!s0$!wW0!s4$Q!vk%!vf%Q1:g00=KS2E!se'CQ1C!x1,!sp&1Q1:Q!wQ%FO2Q1<!sQ%O2!#M9$AcS2Gg00BCS2HO1g00BoS2IQ!s3&COQ10!v_%Jg00CmS2KQ10!sB$DKS2Lg00DoS2M!s;'EZS2Ng00F9S2OQ2Og00FYS2Pg00G9S2QQ!sQ&Q2NQ!sG$Q!sB%]S2R!t`%IR!v3$8O2S2Sg00K7S2Tg00HHS2U!sA$!y=$VO4g00J5S2WO7S2Xg00JUS2YQ2O!tW$UUS2Z!t<7Q2XQ!tV9Q!tQ$Q2Vg00HkS2[Q!t?%!v\%\O4Q2WO7O7O8g00LB!si,PO2S2]g00Ldf0f!w'%;Q2<!zE'g00MVf0f2O2!zD$dg00NB!uB$2f1O3O4S2^i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x|$7!sr$3f!v;%!xp&1!s3%2F!{H'!zW$7f0f8f1O2i287__arith!sx$8O4O4!s0$1i291H!s1$9!t,$!}\'!}R$O?S2_!}R52=Q!s=%1f1!|c,S2`Q11f!yY$!sO'?!sO$S2a!}@'aQ11f2f3!}@-O_!}@A:1y!th$:i2;1x!s1$;S2b!}@'`!ua$:!s+$;S2cQ2C!{p%f6O2Q1J!~y$=!#3&+8Q1I!#VY5:!s=-?!}d4!#@]$E!#A6'f!}n$<!#U:$2d!sG'!#UC0<!#Tu$2e!sR&!#U;,M!sO3!#T}%<!#T}/O!sL3P!sL+!#Tg,Q!sL3R!sL+!#TQ,S!sL3T!sL+!#T;,U!sL3V!sL+!#S},W!sL3X!sL+!#Sg,Y!sL3Z!sL+!#SQ,[!sL3\!sL+!#S;,]!sL3^!sL+!#R},_!sL3`!sL+!#Rg,a!sL3b!sL+!#RQ,c!sL3d!sL+!#R;,e!sL3f!sL+!#Q},g!sL3h!sL+!#Qg,i!sL3j!sL+!#QQ,k!sL3l!sL+!#Q;,m!sL3n!sL+!#P},o!sL3p!sL+!#Pg,q!sL3r!sL+!#PQ,s!sL3t!sL+!#P;,u!sL3v!sL+!#O},w!sL3x!sL+!#Og,y!sL3z!sL+!#OQ,{!sL3|!sL+!#O;,}!sL3~!sL+!#N}+!#Nr1<!#N]%B!s0+!sL%2!sL33!sL+!#NQ+!#NF1<!#N1%B!s0+!sL%6!sL37!sL+7O2Q!#MX~!#MX~!#MX~!#MX~!#MX~!#MX~!#MX~!#MX~!#MX~!#MXL!}#$!#Hq/<!#Hq3O2i2<2E!#BV$<!#LZ-9!#>c%f!#L5$2AQ2Bf0f;Q1I!#JL$gQ13!s5$O2Q!#JG5!~[%!#?a$Bf=!sN$!tn00!s>$!tn0=!#Ja5IQ!#J\+!sz-2d!ss22d!u],!#o;%1!sd$9O2S2hO!#Jv&2dO2Q10Q2GQ2HO1Q!#Jg%Q2JQ!#JV%Q2L!#HI8!#H`?SQ2Tg00P?S2i!#Hq$!#Hi%!#\V$jO3S2k!#Hn%S2lQ!#I}%Q!#Ix:l!t>BkQ2[Q!#Ih/Q2]Q2^!#Hj$!#H^$!#HU$!#HM2!v:$!#HM&!x+$h!#HM3=!#Qi$!#HB/<!#H=,<!#GP&f!#Gy$2bQ2cQ2g!w;%f;O2Q2e!ww$!#FA,=Q1L!#FA5?!s=-!#FAD!#F+-!#FM$A!#F-%m!sG'!#E|0A!#s`$2n!sR&!#F#;A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#=A!#F#'A!#F#~!#F#~!#F#~!#F#~!#F#~!#F#~!#F#~!#F#~!#F#~!#F#D!|q$!#D%/A!#Eq7=2E1pB112=!#Eq->!#>/%o!#Eq0@Q1L!#Eq$pQ13!s5$!#EqD!s2%!#?9$BfB!sZ$!tz00!u05B!u00B!#F35L!#F38!t</2m!t5@2m!v9,!#_i%1!s~$9O2S2qO!#FM'mO!#FM{Q!#FH%kQ!#F=$r!#F='s!#F=Cs!t-Br!#F=[!v&$!#F=&!xP$q!#F=3B!#F=5=!#F=,!#Ek&2o!#F=/p!w'%f@O2Q2n!wu$!#F=,BQ1N!#F=5D!s=-!#F=P!#F$-!#FI$F!#F&%t!sG'!#Ex0F!$:G$2u!sR&!#E{;F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{=F!#E{'F!#E{~!#E{~!#E{~!#E{~!#E{~!#E{~!#E{~!#E{~!#E{~!#E{6!|c$!#Cc/F!#Em7>2E!$/i$>!#Em-C!#=S%v!#Em0EQ1N!#Em$wQ13!s5$!#EmP!s2%!#>i$BfG!sf$!u-00!uJCG!uJ0G!#F/5N!#F/D!tV/2t!tON2t!vm,!#_e%1!t@$9O2S2xO!#FI'tO!#FI~!#EM&jO3S2y!#FI'z!#FICz!t-By!#FI[!v&$!#FI&!y+$x!#FI3G!#FI5>!#FI,>!#FI&v!#FI/w!w'%fEO2Q2u!x'$!#FI,GQ1P!#FI5I!s=-!#FI\!#F4-!#FU$K!#F6%{!sG'!#F+0K!$Y:$2|!sR&!#F/;K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/=K!#F/'K!#F/~!#F/~!#F/~!#F/~!#F/~!#F/~!#F/~!#F/~!#F/~!#F/$!|U$!#CU/K!#Ey7?2E3pB112?!#Ey-H!#<w%}!#Ey0JQ1P!#Ey$~Q13!s5$!#Ey\!s2%!#>A$BfL!sr$!ud_L!ud0L!#F;5P!#F;P!tp/2{!ti\2{!wI,!#_q%1!tZ$9O2S30O!#FU'{O!#FU~!#EY&jO3S31!#FU&32!#FUB32!t-A31!#FU[!v&$!#FU&PO2Q30!#FU3L!#FU5?!#FU,?!#FU&}!#FU/~!w'%fJO2Q2|!x9$!#FU,LQ1R!#FU5N!s=-!#FUh!#F@-!#Fa$P!#FB$33!sG'!#F80P!$x9$34!sR&!#F;;P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;=P!#F;'P!#F;~!#F;~!#F;~!#F;~!#F;~!#F;~!#F;~!#F;~!#F;I!s4P!|G$!#CG/P!#F,7@2E4pB112@!#F,-M!#<C%5!#F,0OQ1Rf1O3S36Q13!s5$!#F,h!s2%!#=q$BfQ!s~$!u~mQ!u~0Q!#FG5R!#FG\!u2/33!u'j33!w},!#_}%1!tt$9O2S37O!#Fa&33O!#Fa~!#Ee&jO3S38!#Fa'9!#FaC9!#FaA8!#Fa[!v&$!#Fa&RO2Q37!#Fa3Q!#Fa5@!#Fa,!$mm&35!#Fa-36!w'%fOO2Q34!xG$!#Fa,QQ1T!#Fa5S!s=-!#Fat!#FL-!#Fm$U!#FN%:!sG'!#FD0U!%?D$3;!sR&!#FG;U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG=U!#FG'U!#FG~!#FG~!#FG~!#FG~!#FG~!#FG~!#FG~!#FG~!#FG,!s4^!|9$!#C9/U!#F97A2E5pB112A!#F9-R!#;g%<!#F90TQ1T!#F9$=Q13!s5$!#F9t!s2%!#=I$BfV!t2$!v@{V!v@0V!#FS5T!#FSh!uL/3:!uEx3:!xY,!#`1%1!u6$9O2S3>O!#Fm':O!#Fm~!#Eq&jO3S3?!#Fm'@!#FmC@!#FmA?!#Fm[!v&$!#Fm&TO2Q3>!#Fm3V!#Fm5A!#Fm,A!#Fm&<!#Fm/=!w'%f!s|$;!xU$!#Fm,VQ1V!#Fm5X!s=-!#Fm~1!#FX/!#Fy$Z!#FZ%!t7+!#FP0Z!%^[$3B!sR&!#FS;Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS=Z!#FS'Z!#FS~!#FS~!#FS~!#FS~!#FS~!#FS~!#FS~!#FSm!s4l!|'$!#C'/Z!#FE7B2E6pB112B!#FE-W!#;3%C!#FE0YQ1V!#FE$DQ13!s5$!#FE~!s2'!#<y$Bf[!t>$!vZ~!vZ-[!vZ0[!#F_5V!#F_t!uf/3A!u_~!u_'3A!y5,!#`=%1!uP$9O2S3EO!#Fy'AO!#Fy~!#E}&jO3S3F!#Fy'G!#FyCG!#FyAF!#Fy[!v&$!#Fy&VO2Q3E!#Fy3[!#Fy5B!#Fy,B!#Fy&C!#Fy/D!w'%fYO2Q3B!xc$!#Fy,[Q1X!#Fy5]!s=-!#Fy~!#Fy0!#Fd-!#G,$_!#Ff%H!sG'!#F\0_!%}~$3I!sR&!#F_;_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_=_!#F_'_!#F_~!#F_~!#F_~!#F_~!#F_~!#F_~!#F_~!#F_Q!s4z!{u$!#Bu/_!#FQ7C2E7pB112C!#FQ-\!#:W%J!#FQ0^Q1X!#FQ$KQ13!s5$!#FQ~!#FQ0!s2%!#<Q$Bf`!tJ$!vt~!vt<`!vt0`!#Fk5X!#Fk~!v$13H!uy~!uy93H!yi,!#`I%1!uj$9O2S3LO!#G,'HO!#G,~!#F1&jO3S3M!#G,'N!#G,CN!#G,AM!#G,[!v&$!#G,&XO2Q3L!#G,3`!#G,5C!#G,,C!#G,&J!#G,/K!w'%f^O2Q3I!xq$!#G,,`Q1Z!#G,5b!s=-!#G,~!#G,<!#Fp-!#G9$d!#Fr%O!sG'!#Fh0dQ1\O2S3P!sR&!#Fk;d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk=d!#Fk'd!#Fk~!#Fk~!#Fk~!#Fk~!#Fk~!#Fk~!#Fk~!#Fk5!s4~!s4,!{g$!#Bg/d!#F]7D2E8pB112D!#F]-a!#9{%Q!#F]0cQ1Z!#F]$RQ13!s5$!#F]~!#F]<!s2%!#<%$Bfe!tV$!w6~!w6Je!w60e!#Fw5Z!#Fw~!#Fw0!vB/3O!v;~!v;G3O!zE,!#`U%1!v+$9O2S3SO!#G9'OO!#G9~!#F=&jO3S3T!#G9'U!#G9CU!#G9AT!#G9[!v&$!#G9&ZO2Q3S!#G93e!#G95D!#G9,D!#G9&Q!#G9/R!w'%fcO2Q3P!y#$!#G9,eQ1\!#G95g!s=-!#G9~!#G9H!#F|-!#GE$i!#F~%V!sG'!#Ft0i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft=i!#Ft'i!#Ft~!#Ft~!#Ft~!#Ft~!#Ft~!#Ft~!#Ftu!s4~!s4;!{Y$!#BV/i!#Ff7E2E9pB112E!#Ff-f!#9D%W!#Ff0hQ1\!#Ff$XQ13!s5$!#Ff~!#FfH!s2%!#;V$Bfj!tb$!wP~!wPXj!wP0j!#G$5\!#G$~!#G$<!v\/3V!vU~!vUU3V!zy,!#`^%1!vF$9O2S3YO!#GB'VO!#GB}!#F:&S3Z!%VJC!#H9KT!#H9%[!t'&!#GlA[!#GlZ29O!#Gl,\O2Q3Y!#Gl3jfh!#Gl3E!#Gl,E!#Gl&W!#Gl/X!wU%!sc$-0!wGv!um&S!vB+!wD'!sr9!wf,g00K^!sJ7f3O6O8!v\Ci2F4__p!&bw$F!uR&!ub%0O2!vj%29O2f3!vg+!vm+!s+$Ff0!#JB~!#JBV!#J,2k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,=k!#J,'k!#J,~!#J,~!#J,~!#J,~!#J,~!#J,~!#J,Y!s4~!s4I!{K$!#EM/k!#Iw5fjf1fh!#>4%8!#>:4i2G1bn0112G01!ui%f0O1!sO-G!#_]4!sV:D!sV-!$$H/!sV:C!sV-!$I#/!sV:B!sV-!$iR/!sV:A!sV-!%1q/!sV:@!sV-!%R+/!sV:?!sV-!%r3/!sV:>!sV-!&:-/!sV:=!sV-!&Yu/!sV:<!sV-1!sV-1!sV:!s+%G!#@Z4g00Pbg00R@S3\Q!s%~\g00R_!'0m8!s$MQ1:f3O3Q1Bf3f0O2S3]!{z+!s7&^!{}2e!uk8S>f3O1Q!se'3^!'3$%4O2!sc0i2H2H!#Dn$Hi2I2H0!s2$I!s+$3o").
Qed.

(** ** §5  The round-trip core ([png_harness.c:244-355]) *)

(** An image shape: the four IHDR fields [assert_roundtrip] is parametric
    in.  Interlacing is not a field because both round-trip encodes are
    [PNG_INTERLACE_NONE] ([:256]). *)
Record Shape : Set := mkShape {
  sh_w  : Z;
  sh_h  : Z;
  sh_bd : Z;
  sh_ct : Z
}.

(** [png_harness.c:311] [size_t total = (size_t)w * ch * (bd / 8) * h;]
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

    Kept as a record (not [Parameter]s, which the axiom gate forbids) so
    that WP-1's shapes and the round-trip theorem quantify over the same
    interface and Route B remains available without an interface change. *)
Record Codec : Type := mkCodec {
  (** [encode_raw] ([:246-268]): [None] is the C's [return 0] (a
      [png_create_*] failure, or a [png_error] caught by [:253]'s setjmp —
      including ["rows oom"] at [:261] and ["sink oom"] from [dyn_write]).
      [Some b] is [return 1] with [b] the bytes [dyn_write] accumulated. *)
  cd_enc : list Z -> Shape -> option (list Z);

  (** [decode_raw] ([:273-304]) at the expected shape, on the all-success
      path: [Some pix] is [return 1] with [out] filled, [None] is the CLEAN
      [return 0] (IHDR/rowbytes mismatch at [:288-292], or a [png_error]
      that is not an allocation failure).  The [!ok && harness_alloc_failed]
      case is NOT here: it is an allocation-pattern skip. *)
  cd_dec : list Z -> Shape -> option (list Z);

  (** [roundtrip_decode_encode]'s front end ([:360-393]): decode the INPUT
      to canonical RGBA8.  [None] whenever the C bails before reaching
      [:395] — [size < 8] or bad signature ([:361]), no IHDR ([:375]),
      [!w || !h || h > 1e8/w] ([:376]), [rb != 4*w] ([:386]), a failed
      [malloc] ([:388], [:390]), or a [png_error]. *)
  cd_front : list Z -> option (Shape * list Z)
}.

(** The five [rt_fail] call sites, as a tag.  Keeping the arm identity out
    of the message bytes makes the dead-arm lemmas one [discriminate]. *)
Inductive RtArm : Set :=
| ArmDegenerate   (** [:312] [total == 0]                                  *)
| ArmNoBody       (** [:315] [enc.len <= kHdr]                             *)
| ArmIhdr         (** [:323] [!ok] with the flag clear                     *)
| ArmNeq          (** [:325] [dec[i] != pix[i]]                            *)
| ArmVacuous.     (** [:334] corrupted stream still reproduced P           *)

(** The [what] argument of [rt_fail] at each site, byte-for-byte.  All five
    literals confirmed in the delivered binary's rodata at VMAs 0x53640,
    0x53670, 0x53690, 0x536c0, 0x536d8 — the five addresses the five [jal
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

(** [png_harness.c:197-209]:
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
    [pix[i]] (the EXPECTED value) — [:325] passes [dec[i]] before [pix[i]].
    Both format strings confirmed in the binary's rodata at 0x435f8 and
    0x43610. *)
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
| RtSkip                  (** a silent [return]: [:314] ([encode_raw]
                              returned 0), or one of the allocation-pattern
                              skips at [:318] and [:322]                   *)
| RtOk                    (** ran to [:337] without firing a guard         *)
| RtFail (f : RtFailure). (** [rt_fail] -> [MSG] then [exit 134]           *)

(** [png_harness.c:324-325] and [:333], the byte comparison.  Fuel is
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

(** [png_harness.c:316] [if (corrupt && enc.len > 60) enc.buf[enc.len / 2] ^= 0xFF;].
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

(** [png_harness.c:308-338], [assert_roundtrip], in full.

    The two [corrupt]/[expect_ok] parameters are kept so the transcription
    is faithful; the driver calls it only as [assert_rt C pix s false true]
    ([:353] and [:395]).  [harness_rt_pixels_compared] ([:326]) is a
    write-only counter — it is never read on this driver, so it is not
    modeled. *)
Definition assert_rt (C : Codec) (pix : list Z) (s : Shape)
                     (corrupt expect_ok : bool) : RtOutcome :=
  if sh_total s =? 0 then RtFail (rf_plain ArmDegenerate)         (* :312 *)
  else match cd_enc C pix s with
  | None => RtSkip                                                (* :314 *)
  | Some enc =>
      if Z.of_nat (length enc) <=? kHdr
      then RtFail (rf_plain ArmNoBody)                            (* :315 *)
      else
        let enc' := if corrupt then rt_corrupt enc else enc in    (* :316 *)
        (* :317-318's [malloc(total)] failure is an allocation-pattern
           skip; :319 clears the flag; :320 decodes. *)
        match cd_dec C enc' s with
        | Some dec =>
            match rt_cmp (Z.to_nat (sh_total s)) 0 dec pix with
            | None =>
                if expect_ok then RtOk                            (* :326 *)
                else RtFail (rf_plain ArmVacuous)                 (* :334 *)
            | Some (i, a, b) =>
                if expect_ok then RtFail (mkRtFailure ArmNeq (Some i) a b)  (* :325 *)
                else RtOk                                         (* :333, differs *)
            end
        | None =>
            if expect_ok then RtFail (rf_plain ArmIhdr)           (* :323 *)
            else RtOk    (* :331's [if (ok)] is false: nothing happens *)
        end
  end.

(** ** §6  [ReachableShapes] and the synthesised pixel family *)

(** [png_harness.c:352] [for (size_t i = 0; i < total; i++) orig[i] = data[i % size];]
    and [:125] (the same idiom in [run_write]).  [size >= 8] on every
    driver path, so the [i % size] never divides by zero; the Gallina
    [Nat.modulo _ 0 = _] convention keeps the function total anyway. *)
Definition synth_bytes (d : list Z) (n : Z) : list Z :=
  map (fun k => nth (Nat.modulo k (length d)) d 0) (seq 0 (Z.to_nat n)).

Lemma synth_bytes_length : forall d n, length (synth_bytes d n) = Z.to_nat n.
Proof. intros d n. unfold synth_bytes. now rewrite length_map, length_seq. Qed.

(** [png_harness.c:343-348]:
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
    polarity here is the OPPOSITE of [run_write]'s ([:117]
    [bd = (data[2] & 1) ? 8 : 16]), and reads a different byte. *)
Definition ed_cts : list Z :=
  [PNG_CT_GRAY; PNG_CT_RGB; PNG_CT_RGB_ALPHA; PNG_CT_GRAY_ALPHA].

Definition ed_shape (d : list Z) : Shape :=
  mkShape (1 + Z.land (nth 2 d 0) 63)
          (1 + Z.land (nth 3 d 0) 63)
          (if Z.land (nth 1 d 0) 1 =? 1 then 16 else 8)
          (nth (Z.to_nat (Z.land (nth 0 d 0) 3)) ed_cts 0).

(** [png_harness.c:106-120], [run_write]'s synthetic image.  Transcribed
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

(** [P2], [roundtrip_encode_decode] ([:341-355]): 64 x 64 x 2 x 4 = 32768
    shapes, all non-interlaced. *)
Definition RS_ed (s : Shape) : Prop :=
  1 <= sh_w s <= 64 /\ 1 <= sh_h s <= 64
  /\ (sh_bd s = 8 \/ sh_bd s = 16)
  /\ In (sh_ct s) ed_cts.

(** [P3], [roundtrip_decode_encode] ([:395]): canonical RGBA8 at whatever
    shape the input's IHDR gave, under [:376]'s work bound.  Unbounded in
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
  intros s. unfold rs_ed_b, RS_ed, ed_cts, PNG_CT_GRAY, PNG_CT_RGB,
    PNG_CT_RGB_ALPHA, PNG_CT_GRAY_ALPHA.
  rewrite !andb_true_iff, !orb_true_iff, !Z.leb_le, !Z.eqb_eq.
  cbn [In]. intuition lia.
Qed.

Lemma rs_de_b_spec : forall s, rs_de_b s = true <-> RS_de s.
Proof.
  intros s. unfold rs_de_b, RS_de, PNG_CT_RGB_ALPHA.
  rewrite !andb_true_iff, !Z.leb_le, !Z.eqb_eq. tauto.
Qed.

(** The [RS_ed] family, enumerated.  32768 shapes; small enough to sweep
    exhaustively on the delivered binary, which is what
    [a working folder] does. *)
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

(** Both families have a positive pixel count, which kills [:312]'s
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

(** ** §7  [LLVMFuzzerTestOneInput]: the six phases ([:426-455])

    A data description of the dispatch, not a simulation of libpng.  Every
    phase creates and destroys its own [png_struct]s; no state flows
    between phases through libpng — only through the heap allocator and the
    two harness globals. *)
Inductive Phase : Set :=
| Ph_read          (** [:428] [run_read]                  ([:134-169]) *)
| Ph_rt_ed         (** [:430] [roundtrip_encode_decode]   ([:341-355]) *)
| Ph_rt_de         (** [:431] [roundtrip_decode_encode]   ([:360-400]) *)
| Ph_progressive   (** [:434] [run_progressive]           ([:89-100])  *)
| Ph_write         (** [:437] [run_write]                 ([:106-131]) *)
| Ph_simplified.   (** [:439-453] the inline simplified block          *)

Definition phases : list Phase :=
  [Ph_read; Ph_rt_ed; Ph_rt_de; Ph_progressive; Ph_write; Ph_simplified].

(** Only the two round-trip phases can reach [rt_fail]; every other phase
    is silent on every path. *)
Definition phase_can_rt_fail (p : Phase) : bool :=
  match p with Ph_rt_ed | Ph_rt_de => true | _ => false end.

(** Each phase's own entry gate, over and above [:427]'s [size < 8]. *)
Definition phase_gate (p : Phase) (n : Z) : bool :=
  match p with
  | Ph_read        => true      (** [:135] gates on the SIGNATURE, not the size *)
  | Ph_rt_ed       => 4 <=? n   (** [:342] [if (size < 4) return]              *)
  | Ph_rt_de       => kHdr <=? n(** [:361] [size < kHdr] or bad signature      *)
  | Ph_progressive => true
  | Ph_write       => 4 <=? n   (** [:107] [if (size < 4) return]              *)
  | Ph_simplified  => true
  end.

(** [:427]'s gate subsumes both [size < 4] gates, so neither ever fires on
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

    The three guard arms the campaign notes classify as statically excluded
    on this driver, then the top-level predicate and its Route-A collapse. *)

(** *** Arm 1 ([:312], degenerate image): dead on both call sites, because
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

(** *** Arm 2 ([:315], no PNG body): dead once the encoder completes.  The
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

(** *** Arm 5 ([:334], the vacuity check): dead because [corrupt = 0] and
    [expect_ok = 1] on every driver path, and the arm lives in the
    [expect_ok = 0] branch.

    Source: [assert_roundtrip] has four call sites in the C ([:353], [:395],
    [:414], [:416]); only [:416] passes [corrupt = 1], and it is inside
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
    round-trip phases run in source order ([:430] then [:431]); [P2] exits
    the process if it fires, so [P3] is only reached when [P2] is clean. *)
Definition rt_ed (C : Codec) (d : list Z) : RtOutcome :=
  if Z.of_nat (length d) <? 4 then RtSkip                       (* :342 *)
  else let s := ed_shape d in
       assert_rt C (synth_bytes d (sh_total s)) s false true.   (* :353 *)

Definition rt_de (C : Codec) (d : list Z) : RtOutcome :=
  match cd_front C d with
  | None => RtSkip
  | Some (s, pix) => assert_rt C pix s false true               (* :395 *)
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

(** The Route-A payoff, stated the way WP-1's [rt_arm] consumes it: under
    the round-trip theorem the arm is definitionally the continuation, so
    the 134 printing walk is never written.  Route B keeps [rt_viol] and
    [rt_viol_msg] as they stand and needs no change here. *)
Corollary rt_arm_collapses :
  forall (A : Type) (fail cont : A) C,
    codec_wf C -> codec_ed_id C ->
    forall d, (if rt_viol C d then fail else cont) = cont.
Proof. intros A fail cont C Hwf Hid d. now rewrite rt_viol_false. Qed.
