(** * Spec.PngModel.Inflate — transcription of zlib-1.3.1's [inflate].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.  Depends only on
    [Spec.PngModel.{Base, ZBitsIn, Checksum, Inftrees, InflateFast}] and
    Stdlib.

    Source: [materials/zlib-1.3.1/inflate.c] (in-container
    [/harness/problem/materials/zlib-1.3.1/inflate.c]) — the lifecycle
    entry points [inflateResetKeep] / [inflateReset] / [inflateReset2] /
    [inflateInit2_] / [inflateEnd] ([:105-207], [:1245-1256]),
    [fixedtables] ([:245-290]), [updatewindow] ([:365-412]) and the
    [for (;;) switch (state->mode)] mode machine ([:585-1241]) with its
    [inf_leave] epilogue ([:1243-1273]).  [inffixed.h] is transcribed here
    because [inflate.c] is what [#include]s it ([:283]).

    BUG-FOR-BUG, and the deviations from a clean-room inflate that this
    file exists to pin:

    1. [inflateInit2(strm, 0)] is what libpng asks for ([pngrutil.c:415],
       and [inflateReset2(strm, 0)] at [:406] on every later chunk), so
       [inflateReset2] computes [wrap = (0 >> 4) + 5 = 5] and
       [windowBits &= 15 = 0] ([inflate.c:155-159]).  Consequences that
       run through the whole file:
         - [wrap & 2 == 0], so the gzip-magic test at [:617] can never
           fire and the arms FLAGS/TIME/OS/EXLEN/EXTRA/NAME/COMMENT/HCRC
           are DEAD (see the dead-arm finding below);
         - [wrap & 1 != 0], so the zlib header check IS performed;
         - [wrap & 4 != 0], so the ADLER-32 trailer IS validated;
         - [wbits = 0], so the HEAD arm takes the window size from the
           stream's own CINFO nibble ([:636-637]) — which is exactly the
           byte [Spec/PngModel/Chunk.v]'s [optimize_cmf] rewrites, so
           [wsize] here is [emitted_window] there, in [256 .. 32768], NOT
           a constant 32768.
    2. [INFLATE_STRICT] is not defined ([materials/Makefile:18] passes only
       [-O2 -static -no-pie]), so DISTEXT's [offset > dmax] rejection
       ([:1121-1127]) is compiled out.  [dmax] is computed and stored and
       then never read.
    3. [INFLATE_ALLOW_INVALID_DISTANCE_TOOFAR_ARRR] is not defined either
       (note this vendored copy's [_ARRR] spelling), so MATCH's zero-fill
       arm ([:1138-1150]) is compiled out, leaving
       [[if (copy > whave) { if (sane) { BAD; break; } }]] with an EMPTY
       else.  [sane] is 1 from [inflateResetKeep] ([:120]) and only
       [inflateUndermine] clears it, which libpng never calls, so the
       fall-through is dead — transcribed anyway.
    4. [PKZIP_BUG_WORKAROUND] is not defined, so TABLE's
       [nlen > 286 || ndist > 30] rejection ([:900-905]) IS active.
    5. The [state->head] arms ([:623-624], [:667-668], [:702-705],
       [:717-718], [:752-756], [:775-779], [:800-803]) are all dead:
       [head] is [Z_NULL] from [inflateResetKeep] ([:117]) and only
       [inflateGetHeader] sets it, which libpng never calls.
    6. [flush] is only ever [Z_NO_FLUSH], [Z_SYNC_FLUSH] or [Z_FINISH]
       ([pngrutil.c:563-564], [:814], [:4225]), so the [Z_BLOCK]/[Z_TREES]
       early exits at [:826], [:846-849], [:871] and [:1021] are dead.
       Transcribed, because the theorem is universally quantified.
    7. The [ret = inflate_table(...)] assignments ([:920], [:1003],
       [:1012]) CLOBBER the [ret] local that [inf_leave] returns.  On the
       success path they store 0, which happens to equal [Z_OK]; the model
       stores the same value rather than pretending [ret] is untouched.
    8. [inflate_state] is [ZALLOC]ed and NOT zeroed ([:190]; libpng's
       [png_zalloc] is a plain [png_malloc_warn]), and [inflateResetKeep]
       ([:105-127]) does not write eleven of its fields: [check], [length],
       [offset], [extra], [lenbits], [distbits], [ncode], [nlen], [ndist],
       [have], [was], nor [lens[320]] or [work[288]].  Every one of them
       holds allocator garbage until the mode machine first assigns it.
       [check] is the surprising member of that list — it is reset only in
       the HEAD arm ([:641]), so a stream that fails its header check
       leaves [state->check] holding whatever the allocator left, and
       [inf_leave]'s [UPDATE_CHECK] ([:1264]) would fold that garbage in
       if [out] were nonzero.  Confirmed empirically: the delivered musl
       binary and an independent glibc/Debian riscv64 build of the same
       sources disagree on exactly these eleven fields (and on [lens]) in
       ~1500 of 6620 recorded calls, and on nothing else.  The model
       therefore takes all eleven as INPUTS of a call rather than
       assuming a reset value.

    9. [out] is the C's own double duty: the [avail_out] snapshot at entry
       AND, after the CHECK arm's [out -= left; ... out = left]
       ([:1194-1201]), a fresh snapshot — so that [inf_leave] does not
       count the same output bytes into the ADLER twice.  Transcribed as
       written; [q_out] is that one variable.

    DEAD-ARM FINDING (requested explicitly, and load-bearing for the size
    of the machine-level walk).  With [wrap = 5] and [head = Z_NULL] the
    reachable mode set for THIS driver is

      HEAD, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY, TABLE,
      LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT,
      CHECK, LENGTH, DONE, BAD, MEM

    and the dead ones are

      FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC   [wrap & 2 == 0]
      SYNC and the [default:] label                        [inflateSync is
                                                            never called,
                                                            and [mode] is
                                                            always one of
                                                            the enum's
                                                            32 values]

    Two of the "reachable" ones deserve a note.  LENGTH is reached (it is
    CHECK's fallthrough) but its BODY is dead: it is gated on
    [state->wrap && state->flags], and [flags] is 0 for a zlib stream
    ([:642]).  MEM is reachable only if the window [ZALLOC] fails
    ([:375-379]); the model carries that as the [n_walloc] parameter
    rather than simulating an allocator, per the campaign's call-boundary
    convention.  DICTID/DICT ARE reachable: the fuzz driver feeds
    attacker-chosen IDAT bytes to the decoder, and a header with FDICT set
    ([:645]) takes DICTID -> DICT -> [return Z_NEED_DICT] since libpng
    never calls [inflateSetDictionary].

    Style follows [Spec/PngModel/Inftrees.v]: C line-number citations at
    every phase; [nat]-fuelled [Fixpoint]s whose fuel is a static bound
    read off the same C loop; a record for loop-carried state plus a
    single-trip [_step] returning a small sum type, so a machine-level
    walk can index its loop invariant by trip count; [_wf] predicates
    collecting the caller obligations.  There are no [Admitted]s,
    [Axiom]s or [Parameter]s.

    THE CUT POINTS, and why they are these.  c5-invariants.md §3.5
    prescribes one CPS lemma per mode arm rather than one lemma for the
    whole [for(;;)], and this file exposes exactly that: [inf_HEAD],
    [inf_TYPEDO], ... are each a total function [InfCtx -> InfSt ->
    InfStep], [inf_step] is the [switch] that dispatches to them, and
    [inf_loop] is the [for(;;)].  A C [break] out of the switch is
    [InfCont]; a [goto inf_leave] is [InfLeave]; the three [return]s that
    bypass the epilogue are [InfRet].  Where the C FALLS THROUGH from one
    [case] to the next, the arm function CALLS the next arm function
    directly rather than setting the mode and returning [InfCont] — that
    is not cosmetic: [case TYPE] falls into [case TYPEDO] WITHOUT
    assigning [state->mode] ([:824-828]), and [inf_leave]'s [data_type]
    computation ([:1268]) can observe the difference.

    INTENDED TERMINATION MEASURE (not proved here; stated for the walk).
    §3.5's lexicographic pair: [(8 * br_have + br_bits) + o_left] strictly
    decreases on every arm that consumes input or produces output, and for
    the epsilon-transitions (the arms that only change [mode]) the
    mode rank orders the acyclic chains
    HEAD -> DICTID -> DICT -> TYPE -> TYPEDO -> {STORED, TABLE, LEN_} and
    TABLE -> LENLENS -> CODELENS -> LEN_ -> LEN and
    LEN -> LENEXT -> DIST -> DISTEXT -> MATCH and CHECK -> LENGTH -> DONE.
    [m_val] is the C enum's own numeric value, which is why it is
    tempting to use it as that rank -- it is literally the register
    comparison the compiled code performs at [:1259] and [:1261].

    BUT [m_val] IS NOT A MEASURE, and this header used to claim it was.
    [InflateThy.inf_rank_is_not_a_measure] exhibits a reachable
    [InfCont] across which it strictly INCREASES: [inflate.c:884-886],
    [case COPY] with [state->length = 0], sets [mode = TYPE] and touches
    neither the byte/bit budget nor [left], and
    [m_val COPY = 16195 > m_val TYPE = 16191].  It is reachable twice
    over -- an empty stored block, and the trip after an exactly-filled
    stored copy.  The C enum's order is simply not a topological order of
    the epsilon edges.  Use [InflateThy.inf_mrank] instead: the same
    [16180..16211] interval permuted so COPY_/COPY sink below TYPE, which
    is why [inf_fuel_dominates_rank] transfers to it verbatim
    ([InflateThy.inf_fuel_dominates_rank2]).

    Validated against the delivered binary: see
    [a working folder] (R1 boundary records from
    [/harness/reference_binary] under qemu GDB-RSP, plus an injected
    stress set). *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Base.
(* THE ONE LINE TO REPOINT when the lane lead's [ZBits.v] carries the
   inflate-side bit reader too. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import ZBitsIn.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Checksum.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import InflateFast.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_Inflate () := KReplay.lz_vm "##P;I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel7Inflate4Mode00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tdy5m_valK!ui~01K!uO?2!sD=8positive!sKI1!sKG3K!wF;1C!s@77f_equalI!t&F0!sh86eq_ind!xf85Fals!y';4True00K!sB=!u%99!s{$_ind!xE~e02!t+~e03!t+~e04!t+~e05!t+~e06!t+~e07!t+~e08!t+~e09!t+~e0:!t+~e0;!t+~e0<!t+~e0=!t+~e0>!t+~e0?!t+~e0@!t+~e0A!t+~e0B!t+~e0C!t+~e0D!t+~e0E!t+~e0F!t+~e0G!t+~e0H!t+~e0I!t+~e0J!t+~e0K!t+~e0L!t+~e0M!t+~e0N!t+~e0O!t+~e0P".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

(** ** zlib return codes ([zlib.h:180-189]) and flush values ([:172-178])

    [Z_OK], [Z_STREAM_END], [Z_STREAM_ERROR], [Z_BUF_ERROR], [Z_NO_FLUSH],
    [Z_SYNC_FLUSH], [Z_FINISH], [Z_BLOCK] and [Z_DEFLATED] are shared with
    [Deflate.v] and are declared once in [Base.v] (see the integration note
    there); only the inflate-specific ones are declared here. *)

Definition Z_NEED_DICT     : Z := 2.
Definition Z_DATA_ERROR    : Z := -3.
Definition Z_MEM_ERROR     : Z := -4.
Definition Z_VERSION_ERROR : Z := -6.

Definition Z_TREES      : Z := 6.

(** [zlib.h:107] [#define DEF_WBITS MAX_WBITS] = 15 ([zconf.h:274]). *)
Definition DEF_WBITS : Z := 15.

(** ** The mode enum ([inflate.h:20-53])

    Represented as an inductive so the [switch] is a [match], with
    [m_val] giving the C enum's own numeric value so that the epilogue's
    [state->mode < BAD] / [< CHECK] comparisons ([inflate.c:1259],
    [:1261]) are the literal register comparisons. *)

Inductive Mode : Set :=
| M_HEAD  | M_FLAGS   | M_TIME     | M_OS   | M_EXLEN  | M_EXTRA
| M_NAME  | M_COMMENT | M_HCRC     | M_DICTID | M_DICT
| M_TYPE  | M_TYPEDO  | M_STORED   | M_COPY_ | M_COPY
| M_TABLE | M_LENLENS | M_CODELENS
| M_LEN_  | M_LEN     | M_LENEXT   | M_DIST | M_DISTEXT | M_MATCH | M_LIT
| M_CHECK | M_LENGTH  | M_DONE     | M_BAD  | M_MEM     | M_SYNC.

Definition m_val (m : Mode) : Z :=
  match m with
  | M_HEAD  => 16180 | M_FLAGS   => 16181 | M_TIME     => 16182
  | M_OS    => 16183 | M_EXLEN   => 16184 | M_EXTRA    => 16185
  | M_NAME  => 16186 | M_COMMENT => 16187 | M_HCRC     => 16188
  | M_DICTID=> 16189 | M_DICT    => 16190
  | M_TYPE  => 16191 | M_TYPEDO  => 16192 | M_STORED   => 16193
  | M_COPY_ => 16194 | M_COPY    => 16195 | M_TABLE    => 16196
  | M_LENLENS => 16197 | M_CODELENS => 16198
  | M_LEN_  => 16199 | M_LEN     => 16200 | M_LENEXT   => 16201
  | M_DIST  => 16202 | M_DISTEXT => 16203 | M_MATCH    => 16204
  | M_LIT   => 16205 | M_CHECK   => 16206 | M_LENGTH   => 16207
  | M_DONE  => 16208 | M_BAD     => 16209 | M_MEM      => 16210
  | M_SYNC  => 16211
  end.

(** ** Which table [lencode] / [distcode] point at

    The C stores a [code *].  It is either an offset into [state->codes]
    (every dynamic block) or the address of one of the two static tables
    [inffixed.h] provides (every fixed block).  [inflateResetKeep] sets
    both to [state->codes], i.e. [TRcodes 0] ([inflate.c:121]). *)

Inductive TblRef : Set :=
| TRcodes (off : Z)
| TRlenfix
| TRdistfix.

(** ** [inffixed.h] — the fixed-code tables

    [BUILDFIXED] is not defined ([materials/Makefile] passes no zlib
    defines), so [fixedtables] ([inflate.c:245-290]) hands out these
    literals rather than building them.  Transcribed verbatim from
    [materials/zlib-1.3.1/inffixed.h]; [lenfix_is_inflate_table] below
    ties them to [Inftrees.it_model], which is what [makefixed] used to
    generate them. *)
Definition lenfix_list : list (Z * Z * Z) :=
  [(96,7,0);(0,8,80);(0,8,16);(20,8,115);(18,7,31);(0,8,112)
  ;(0,8,48);(0,9,192);(16,7,10);(0,8,96);(0,8,32);(0,9,160)
  ;(0,8,0);(0,8,128);(0,8,64);(0,9,224);(16,7,6);(0,8,88)
  ;(0,8,24);(0,9,144);(19,7,59);(0,8,120);(0,8,56);(0,9,208)
  ;(17,7,17);(0,8,104);(0,8,40);(0,9,176);(0,8,8);(0,8,136)
  ;(0,8,72);(0,9,240);(16,7,4);(0,8,84);(0,8,20);(21,8,227)
  ;(19,7,43);(0,8,116);(0,8,52);(0,9,200);(17,7,13);(0,8,100)
  ;(0,8,36);(0,9,168);(0,8,4);(0,8,132);(0,8,68);(0,9,232)
  ;(16,7,8);(0,8,92);(0,8,28);(0,9,152);(20,7,83);(0,8,124)
  ;(0,8,60);(0,9,216);(18,7,23);(0,8,108);(0,8,44);(0,9,184)
  ;(0,8,12);(0,8,140);(0,8,76);(0,9,248);(16,7,3);(0,8,82)
  ;(0,8,18);(21,8,163);(19,7,35);(0,8,114);(0,8,50);(0,9,196)
  ;(17,7,11);(0,8,98);(0,8,34);(0,9,164);(0,8,2);(0,8,130)
  ;(0,8,66);(0,9,228);(16,7,7);(0,8,90);(0,8,26);(0,9,148)
  ;(20,7,67);(0,8,122);(0,8,58);(0,9,212);(18,7,19);(0,8,106)
  ;(0,8,42);(0,9,180);(0,8,10);(0,8,138);(0,8,74);(0,9,244)
  ;(16,7,5);(0,8,86);(0,8,22);(64,8,0);(19,7,51);(0,8,118)
  ;(0,8,54);(0,9,204);(17,7,15);(0,8,102);(0,8,38);(0,9,172)
  ;(0,8,6);(0,8,134);(0,8,70);(0,9,236);(16,7,9);(0,8,94)
  ;(0,8,30);(0,9,156);(20,7,99);(0,8,126);(0,8,62);(0,9,220)
  ;(18,7,27);(0,8,110);(0,8,46);(0,9,188);(0,8,14);(0,8,142)
  ;(0,8,78);(0,9,252);(96,7,0);(0,8,81);(0,8,17);(21,8,131)
  ;(18,7,31);(0,8,113);(0,8,49);(0,9,194);(16,7,10);(0,8,97)
  ;(0,8,33);(0,9,162);(0,8,1);(0,8,129);(0,8,65);(0,9,226)
  ;(16,7,6);(0,8,89);(0,8,25);(0,9,146);(19,7,59);(0,8,121)
  ;(0,8,57);(0,9,210);(17,7,17);(0,8,105);(0,8,41);(0,9,178)
  ;(0,8,9);(0,8,137);(0,8,73);(0,9,242);(16,7,4);(0,8,85)
  ;(0,8,21);(16,8,258);(19,7,43);(0,8,117);(0,8,53);(0,9,202)
  ;(17,7,13);(0,8,101);(0,8,37);(0,9,170);(0,8,5);(0,8,133)
  ;(0,8,69);(0,9,234);(16,7,8);(0,8,93);(0,8,29);(0,9,154)
  ;(20,7,83);(0,8,125);(0,8,61);(0,9,218);(18,7,23);(0,8,109)
  ;(0,8,45);(0,9,186);(0,8,13);(0,8,141);(0,8,77);(0,9,250)
  ;(16,7,3);(0,8,83);(0,8,19);(21,8,195);(19,7,35);(0,8,115)
  ;(0,8,51);(0,9,198);(17,7,11);(0,8,99);(0,8,35);(0,9,166)
  ;(0,8,3);(0,8,131);(0,8,67);(0,9,230);(16,7,7);(0,8,91)
  ;(0,8,27);(0,9,150);(20,7,67);(0,8,123);(0,8,59);(0,9,214)
  ;(18,7,19);(0,8,107);(0,8,43);(0,9,182);(0,8,11);(0,8,139)
  ;(0,8,75);(0,9,246);(16,7,5);(0,8,87);(0,8,23);(64,8,0)
  ;(19,7,51);(0,8,119);(0,8,55);(0,9,206);(17,7,15);(0,8,103)
  ;(0,8,39);(0,9,174);(0,8,7);(0,8,135);(0,8,71);(0,9,238)
  ;(16,7,9);(0,8,95);(0,8,31);(0,9,158);(20,7,99);(0,8,127)
  ;(0,8,63);(0,9,222);(18,7,27);(0,8,111);(0,8,47);(0,9,190)
  ;(0,8,15);(0,8,143);(0,8,79);(0,9,254);(96,7,0);(0,8,80)
  ;(0,8,16);(20,8,115);(18,7,31);(0,8,112);(0,8,48);(0,9,193)
  ;(16,7,10);(0,8,96);(0,8,32);(0,9,161);(0,8,0);(0,8,128)
  ;(0,8,64);(0,9,225);(16,7,6);(0,8,88);(0,8,24);(0,9,145)
  ;(19,7,59);(0,8,120);(0,8,56);(0,9,209);(17,7,17);(0,8,104)
  ;(0,8,40);(0,9,177);(0,8,8);(0,8,136);(0,8,72);(0,9,241)
  ;(16,7,4);(0,8,84);(0,8,20);(21,8,227);(19,7,43);(0,8,116)
  ;(0,8,52);(0,9,201);(17,7,13);(0,8,100);(0,8,36);(0,9,169)
  ;(0,8,4);(0,8,132);(0,8,68);(0,9,233);(16,7,8);(0,8,92)
  ;(0,8,28);(0,9,153);(20,7,83);(0,8,124);(0,8,60);(0,9,217)
  ;(18,7,23);(0,8,108);(0,8,44);(0,9,185);(0,8,12);(0,8,140)
  ;(0,8,76);(0,9,249);(16,7,3);(0,8,82);(0,8,18);(21,8,163)
  ;(19,7,35);(0,8,114);(0,8,50);(0,9,197);(17,7,11);(0,8,98)
  ;(0,8,34);(0,9,165);(0,8,2);(0,8,130);(0,8,66);(0,9,229)
  ;(16,7,7);(0,8,90);(0,8,26);(0,9,149);(20,7,67);(0,8,122)
  ;(0,8,58);(0,9,213);(18,7,19);(0,8,106);(0,8,42);(0,9,181)
  ;(0,8,10);(0,8,138);(0,8,74);(0,9,245);(16,7,5);(0,8,86)
  ;(0,8,22);(64,8,0);(19,7,51);(0,8,118);(0,8,54);(0,9,205)
  ;(17,7,15);(0,8,102);(0,8,38);(0,9,173);(0,8,6);(0,8,134)
  ;(0,8,70);(0,9,237);(16,7,9);(0,8,94);(0,8,30);(0,9,157)
  ;(20,7,99);(0,8,126);(0,8,62);(0,9,221);(18,7,27);(0,8,110)
  ;(0,8,46);(0,9,189);(0,8,14);(0,8,142);(0,8,78);(0,9,253)
  ;(96,7,0);(0,8,81);(0,8,17);(21,8,131);(18,7,31);(0,8,113)
  ;(0,8,49);(0,9,195);(16,7,10);(0,8,97);(0,8,33);(0,9,163)
  ;(0,8,1);(0,8,129);(0,8,65);(0,9,227);(16,7,6);(0,8,89)
  ;(0,8,25);(0,9,147);(19,7,59);(0,8,121);(0,8,57);(0,9,211)
  ;(17,7,17);(0,8,105);(0,8,41);(0,9,179);(0,8,9);(0,8,137)
  ;(0,8,73);(0,9,243);(16,7,4);(0,8,85);(0,8,21);(16,8,258)
  ;(19,7,43);(0,8,117);(0,8,53);(0,9,203);(17,7,13);(0,8,101)
  ;(0,8,37);(0,9,171);(0,8,5);(0,8,133);(0,8,69);(0,9,235)
  ;(16,7,8);(0,8,93);(0,8,29);(0,9,155);(20,7,83);(0,8,125)
  ;(0,8,61);(0,9,219);(18,7,23);(0,8,109);(0,8,45);(0,9,187)
  ;(0,8,13);(0,8,141);(0,8,77);(0,9,251);(16,7,3);(0,8,83)
  ;(0,8,19);(21,8,195);(19,7,35);(0,8,115);(0,8,51);(0,9,199)
  ;(17,7,11);(0,8,99);(0,8,35);(0,9,167);(0,8,3);(0,8,131)
  ;(0,8,67);(0,9,231);(16,7,7);(0,8,91);(0,8,27);(0,9,151)
  ;(20,7,67);(0,8,123);(0,8,59);(0,9,215);(18,7,19);(0,8,107)
  ;(0,8,43);(0,9,183);(0,8,11);(0,8,139);(0,8,75);(0,9,247)
  ;(16,7,5);(0,8,87);(0,8,23);(64,8,0);(19,7,51);(0,8,119)
  ;(0,8,55);(0,9,207);(17,7,15);(0,8,103);(0,8,39);(0,9,175)
  ;(0,8,7);(0,8,135);(0,8,71);(0,9,239);(16,7,9);(0,8,95)
  ;(0,8,31);(0,9,159);(20,7,99);(0,8,127);(0,8,63);(0,9,223)
  ;(18,7,27);(0,8,111);(0,8,47);(0,9,191);(0,8,15);(0,8,143)
  ;(0,8,79);(0,9,255)].

Definition distfix_list : list (Z * Z * Z) :=
  [(16,5,1);(23,5,257);(19,5,17);(27,5,4097);(17,5,5);(25,5,1025)
  ;(21,5,65);(29,5,16385);(16,5,3);(24,5,513);(20,5,33);(28,5,8193)
  ;(18,5,9);(26,5,2049);(22,5,129);(64,5,0);(16,5,2);(23,5,385)
  ;(19,5,25);(27,5,6145);(17,5,7);(25,5,1537);(21,5,97);(29,5,24577)
  ;(16,5,4);(24,5,769);(20,5,49);(28,5,12289);(18,5,13);(26,5,3073)
  ;(22,5,193);(64,5,0)].

Definition tbl_of_list (l : list (Z * Z * Z)) : ztbl :=
  fun i => let '(op, bits, val) := nth (Z.to_nat i) l (0, 0, 0) in mkCode op bits val.

Definition lenfix  : ztbl := tbl_of_list lenfix_list.
Definition distfix : ztbl := tbl_of_list distfix_list.

(** ** The output buffer

    [strm->next_out] as an index into a total array, plus [avail_out].
    Indices are absolute, so the C's [*(put - state->offset)] is a read at
    index [o_put - offset] and needs no separate base. *)
Record OB : Type := mkOB { o_buf : zarr; o_put : Z; o_left : Z }.

(** [*put++ = v; left--;] *)
Definition ob_write (o : OB) (v : Z) : OB :=
  {| o_buf := zset (o_buf o) (o_put o) v;
     o_put := o_put o + 1;
     o_left := o_left o - 1 |}.

(** The [n] bytes at index [i], as a list — what the ADLER/CRC update at
    [inflate.c:1198] and [:1265] is applied to. *)
Definition ob_slice (o : OB) (i n : Z) : list Z :=
  map (fun k => o_buf o (i + Z.of_nat k)) (seq 0 (Z.to_nat n)).

(** [zmemcpy(dst + di, src + si, n)] over total arrays. *)
Fixpoint zcopy (n : nat) (dst : zarr) (di : Z) (src : zarr) (si : Z) {struct n}
  : zarr :=
  match n with
  | O => dst
  | S k => zcopy k (zset dst di (src si)) (di + 1) src (si + 1)
  end.

(** [while (n--) a[i++] = v;] *)
Fixpoint zfill (n : nat) (a : zarr) (i v : Z) {struct n} : zarr :=
  match n with
  | O => a
  | S k => zfill k (zset a i v) (i + 1) v
  end.

(** MATCH's [from] ([inflate.c:1152-1163]) points either into
    [state->window] or into the output buffer, exactly as [inflate_fast]'s
    does; and as there, a copy from the output buffer must see its own
    earlier writes ([dist < len] run-length expansion), so the read is
    taken from the CURRENT [OB]. *)
Inductive OSrc : Set := OSwin (i : Z) | OSout (i : Z).

Definition os_read (win : zarr) (o : OB) (r : OSrc) : Z :=
  match r with OSwin i => win i | OSout i => o_buf o i end.

Definition os_bump (r : OSrc) : OSrc :=
  match r with OSwin i => OSwin (i + 1) | OSout i => OSout (i + 1) end.

Fixpoint ob_copyn (n : nat) (win : zarr) (o : OB) (r : OSrc) {struct n} : OB :=
  match n with
  | O => o
  | S k => ob_copyn k win (ob_write o (os_read win o r)) (os_bump r)
  end.

(** [zutil.h:251-252] [ZSWAP32]. *)
Definition zswap32 (q : Z) : Z :=
  Z.land (Z.shiftr q 24) 255 + Z.land (Z.shiftr q 8) 65280
  + Z.shiftl (Z.land q 65280) 8 + Z.shiftl (Z.land q 255) 24.

(** [inflate.c:416-421] [UPDATE_CHECK].  The CRC arm is gzip-only and
    therefore dead here ([flags] is 0 for a zlib stream, [:642]); its
    [align] argument is 0 because the answer does not depend on it —
    [Spec/PngModel/ChecksumThy.v]'s [crc32_z_at_align]. *)
Definition upd_check (flags check : Z) (bs : list Z) : Z :=
  if Z.eqb flags 0 then adler32_z check false bs else crc32_z check false 0 bs.

(** [inflate.c:504] [order[19]], the code-length code permutation. *)
Definition inf_order_l : list Z :=
  [16;17;18;0;8;7;9;6;10;5;11;4;12;3;13;2;14;1;15].
Definition inf_order : zarr := zlist inf_order_l.

(** ** [NEEDBITS] with the partial state kept

    The frozen [br_needbits] answers [None] on the [goto inf_leave] path,
    which loses the bytes the loop DID consume before the failing
    [PULLBYTE] — and the C keeps them ([hold], [bits], [next] and [have]
    are all updated in place by [PULLBYTE], and [RESTORE] then writes them
    to [strm]).  This wrapper keeps them; [inf_nb_needbits] below proves
    the two agree on the success path, so nothing here silently forks from
    the frozen interface.

    Fuel [Z.to_nat n]: every trip adds 8 to [bits], so at most
    [ceil(n/8) <= n] trips are needed for [n >= 1] and none for [n <= 0]. *)
Inductive NB : Type := NBOk (b : BR) | NBLeave (b : BR).

Fixpoint inf_nb_go (f : nat) (n : Z) (b : BR) {struct f} : NB :=
  match f with
  | O => if Z.ltb (br_bits b) n then NBLeave b else NBOk b
  | S k =>
      if Z.ltb (br_bits b) n
      then match br_pullbyte b with
           | None => NBLeave b
           | Some b' => inf_nb_go k n b'
           end
      else NBOk b
  end.

Definition inf_nb (n : Z) (b : BR) : NB := inf_nb_go (Z.to_nat n) n b.

(** ** The two code-fetch loops

    [inflate.c:1036-1040] / [:1085-1089] (root) and [:1043-1047] /
    [:1092-1096] (second level).  Both are
    [[for (;;) { here = tbl[...]; if (here.bits <= bits) break; PULLBYTE(); }]],
    i.e. "pull until the accumulator holds enough bits for the entry the
    accumulator selects".  Fuel [S (Z.to_nat (br_have b))]: every trip
    that recurses has just consumed one input byte, so the [O] case is
    unreachable — with an adversarial table the loop simply drains the
    input and takes the [goto inf_leave], which is what the C does. *)
Inductive Fetch : Type :=
| FetchOk (h : Code) (b : BR)
| FetchLeave (b : BR)
| FetchFuel.

Fixpoint inf_fetch_go (f : nat) (t : ztbl) (nb : Z) (b : BR) {struct f} : Fetch :=
  match f with
  | O => FetchFuel
  | S k =>
      let h := t (br_bits_of nb b) in
      if Z.leb (c_bits h) (br_bits b) then FetchOk h b
      else match br_pullbyte b with
           | None => FetchLeave b
           | Some b' => inf_fetch_go k t nb b'
           end
  end.

Definition inf_fetch (t : ztbl) (nb : Z) (b : BR) : Fetch :=
  inf_fetch_go (S (Z.to_nat (br_have b))) t nb b.

Fixpoint inf_fetch2_go (f : nat) (t : ztbl) (lst : Code) (b : BR) {struct f}
  : Fetch :=
  match f with
  | O => FetchFuel
  | S k =>
      let h := t (c_val lst
                  + Z.shiftr (br_bits_of (c_bits lst + c_op lst) b) (c_bits lst)) in
      if Z.leb (c_bits lst + c_bits h) (br_bits b) then FetchOk h b
      else match br_pullbyte b with
           | None => FetchLeave b
           | Some b' => inf_fetch2_go k t lst b'
           end
  end.

Definition inf_fetch2 (t : ztbl) (lst : Code) (b : BR) : Fetch :=
  inf_fetch2_go (S (Z.to_nat (br_have b))) t lst b.
Record IHdr : Type := mkIHdr {
  h_mode : Mode;
  h_last : Z;
  h_wrap : Z;
  h_havedict : Z;
  h_flags : Z;
  h_dmax : Z;
  h_check : Z;
  h_total : Z;
  h_head : Z
}.

Record IWin : Type := mkIWin {
  w_wbits : Z;
  w_wsize : Z;
  w_whave : Z;
  w_wnext : Z;
  w_alloc : bool;
  w_win : zarr
}.

Record ICur : Type := mkICur {
  u_length : Z;
  u_offset : Z;
  u_extra : Z;
  u_back : Z;
  u_was : Z
}.

Record ITab : Type := mkITab {
  t_lencode : TblRef;
  t_distcode : TblRef;
  t_lenbits : Z;
  t_distbits : Z;
  t_next : Z;
  t_codes : ztbl;
  t_sane : Z
}.

Record IBld : Type := mkIBld {
  b_ncode : Z;
  b_nlen : Z;
  b_ndist : Z;
  b_have : Z;
  b_lens : zarr;
  b_work : zarr
}.

Record IState : Type := mkIState {
  s_hdr : IHdr;
  s_win : IWin;
  s_cur : ICur;
  s_tab : ITab;
  s_bld : IBld;
  s_hold : Z;
  s_bits : Z
}.

(** Field setters.  Rocq has no record-update syntax, so each write the C
    performs gets a one-line setter; the arms below then read like the C's
    statement sequence.  Mechanically generated, and each one rebuilds only
    its own cluster. *)

Definition set_mode (s : IState) (v : Mode) : IState :=
  let x := s_hdr s in let y := mkIHdr v (h_last x) (h_wrap x) (h_havedict x) (h_flags x) (h_dmax x) (h_check x) (h_total x) (h_head x) in
  mkIState y (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_last (s : IState) (v : Z) : IState :=
  let x := s_hdr s in let y := mkIHdr (h_mode x) v (h_wrap x) (h_havedict x) (h_flags x) (h_dmax x) (h_check x) (h_total x) (h_head x) in
  mkIState y (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_wrap (s : IState) (v : Z) : IState :=
  let x := s_hdr s in let y := mkIHdr (h_mode x) (h_last x) v (h_havedict x) (h_flags x) (h_dmax x) (h_check x) (h_total x) (h_head x) in
  mkIState y (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_havedict (s : IState) (v : Z) : IState :=
  let x := s_hdr s in let y := mkIHdr (h_mode x) (h_last x) (h_wrap x) v (h_flags x) (h_dmax x) (h_check x) (h_total x) (h_head x) in
  mkIState y (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_flags (s : IState) (v : Z) : IState :=
  let x := s_hdr s in let y := mkIHdr (h_mode x) (h_last x) (h_wrap x) (h_havedict x) v (h_dmax x) (h_check x) (h_total x) (h_head x) in
  mkIState y (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_dmax (s : IState) (v : Z) : IState :=
  let x := s_hdr s in let y := mkIHdr (h_mode x) (h_last x) (h_wrap x) (h_havedict x) (h_flags x) v (h_check x) (h_total x) (h_head x) in
  mkIState y (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_check (s : IState) (v : Z) : IState :=
  let x := s_hdr s in let y := mkIHdr (h_mode x) (h_last x) (h_wrap x) (h_havedict x) (h_flags x) (h_dmax x) v (h_total x) (h_head x) in
  mkIState y (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_total (s : IState) (v : Z) : IState :=
  let x := s_hdr s in let y := mkIHdr (h_mode x) (h_last x) (h_wrap x) (h_havedict x) (h_flags x) (h_dmax x) (h_check x) v (h_head x) in
  mkIState y (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_head (s : IState) (v : Z) : IState :=
  let x := s_hdr s in let y := mkIHdr (h_mode x) (h_last x) (h_wrap x) (h_havedict x) (h_flags x) (h_dmax x) (h_check x) (h_total x) v in
  mkIState y (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_wbits (s : IState) (v : Z) : IState :=
  let x := s_win s in let y := mkIWin v (w_wsize x) (w_whave x) (w_wnext x) (w_alloc x) (w_win x) in
  mkIState (s_hdr s) y (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_wsize (s : IState) (v : Z) : IState :=
  let x := s_win s in let y := mkIWin (w_wbits x) v (w_whave x) (w_wnext x) (w_alloc x) (w_win x) in
  mkIState (s_hdr s) y (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_whave (s : IState) (v : Z) : IState :=
  let x := s_win s in let y := mkIWin (w_wbits x) (w_wsize x) v (w_wnext x) (w_alloc x) (w_win x) in
  mkIState (s_hdr s) y (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_wnext (s : IState) (v : Z) : IState :=
  let x := s_win s in let y := mkIWin (w_wbits x) (w_wsize x) (w_whave x) v (w_alloc x) (w_win x) in
  mkIState (s_hdr s) y (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_alloc (s : IState) (v : bool) : IState :=
  let x := s_win s in let y := mkIWin (w_wbits x) (w_wsize x) (w_whave x) (w_wnext x) v (w_win x) in
  mkIState (s_hdr s) y (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_win (s : IState) (v : zarr) : IState :=
  let x := s_win s in let y := mkIWin (w_wbits x) (w_wsize x) (w_whave x) (w_wnext x) (w_alloc x) v in
  mkIState (s_hdr s) y (s_cur s) (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_length (s : IState) (v : Z) : IState :=
  let x := s_cur s in let y := mkICur v (u_offset x) (u_extra x) (u_back x) (u_was x) in
  mkIState (s_hdr s) (s_win s) y (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_offset (s : IState) (v : Z) : IState :=
  let x := s_cur s in let y := mkICur (u_length x) v (u_extra x) (u_back x) (u_was x) in
  mkIState (s_hdr s) (s_win s) y (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_extra (s : IState) (v : Z) : IState :=
  let x := s_cur s in let y := mkICur (u_length x) (u_offset x) v (u_back x) (u_was x) in
  mkIState (s_hdr s) (s_win s) y (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_back (s : IState) (v : Z) : IState :=
  let x := s_cur s in let y := mkICur (u_length x) (u_offset x) (u_extra x) v (u_was x) in
  mkIState (s_hdr s) (s_win s) y (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_was (s : IState) (v : Z) : IState :=
  let x := s_cur s in let y := mkICur (u_length x) (u_offset x) (u_extra x) (u_back x) v in
  mkIState (s_hdr s) (s_win s) y (s_tab s) (s_bld s) (s_hold s) (s_bits s).

Definition set_lencode (s : IState) (v : TblRef) : IState :=
  let x := s_tab s in let y := mkITab v (t_distcode x) (t_lenbits x) (t_distbits x) (t_next x) (t_codes x) (t_sane x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) y (s_bld s) (s_hold s) (s_bits s).

Definition set_distcode (s : IState) (v : TblRef) : IState :=
  let x := s_tab s in let y := mkITab (t_lencode x) v (t_lenbits x) (t_distbits x) (t_next x) (t_codes x) (t_sane x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) y (s_bld s) (s_hold s) (s_bits s).

Definition set_lenbits (s : IState) (v : Z) : IState :=
  let x := s_tab s in let y := mkITab (t_lencode x) (t_distcode x) v (t_distbits x) (t_next x) (t_codes x) (t_sane x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) y (s_bld s) (s_hold s) (s_bits s).

Definition set_distbits (s : IState) (v : Z) : IState :=
  let x := s_tab s in let y := mkITab (t_lencode x) (t_distcode x) (t_lenbits x) v (t_next x) (t_codes x) (t_sane x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) y (s_bld s) (s_hold s) (s_bits s).

Definition set_next (s : IState) (v : Z) : IState :=
  let x := s_tab s in let y := mkITab (t_lencode x) (t_distcode x) (t_lenbits x) (t_distbits x) v (t_codes x) (t_sane x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) y (s_bld s) (s_hold s) (s_bits s).

Definition set_codes (s : IState) (v : ztbl) : IState :=
  let x := s_tab s in let y := mkITab (t_lencode x) (t_distcode x) (t_lenbits x) (t_distbits x) (t_next x) v (t_sane x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) y (s_bld s) (s_hold s) (s_bits s).

Definition set_sane (s : IState) (v : Z) : IState :=
  let x := s_tab s in let y := mkITab (t_lencode x) (t_distcode x) (t_lenbits x) (t_distbits x) (t_next x) (t_codes x) v in
  mkIState (s_hdr s) (s_win s) (s_cur s) y (s_bld s) (s_hold s) (s_bits s).

Definition set_ncode (s : IState) (v : Z) : IState :=
  let x := s_bld s in let y := mkIBld v (b_nlen x) (b_ndist x) (b_have x) (b_lens x) (b_work x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) (s_tab s) y (s_hold s) (s_bits s).

Definition set_nlen (s : IState) (v : Z) : IState :=
  let x := s_bld s in let y := mkIBld (b_ncode x) v (b_ndist x) (b_have x) (b_lens x) (b_work x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) (s_tab s) y (s_hold s) (s_bits s).

Definition set_ndist (s : IState) (v : Z) : IState :=
  let x := s_bld s in let y := mkIBld (b_ncode x) (b_nlen x) v (b_have x) (b_lens x) (b_work x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) (s_tab s) y (s_hold s) (s_bits s).

Definition set_have (s : IState) (v : Z) : IState :=
  let x := s_bld s in let y := mkIBld (b_ncode x) (b_nlen x) (b_ndist x) v (b_lens x) (b_work x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) (s_tab s) y (s_hold s) (s_bits s).

Definition set_lens (s : IState) (v : zarr) : IState :=
  let x := s_bld s in let y := mkIBld (b_ncode x) (b_nlen x) (b_ndist x) (b_have x) v (b_work x) in
  mkIState (s_hdr s) (s_win s) (s_cur s) (s_tab s) y (s_hold s) (s_bits s).

Definition set_work (s : IState) (v : zarr) : IState :=
  let x := s_bld s in let y := mkIBld (b_ncode x) (b_nlen x) (b_ndist x) (b_have x) (b_lens x) v in
  mkIState (s_hdr s) (s_win s) (s_cur s) (s_tab s) y (s_hold s) (s_bits s).

Definition set_hold (s : IState) (v : Z) : IState :=
  mkIState (s_hdr s) (s_win s) (s_cur s) (s_tab s) (s_bld s) v (s_bits s).

Definition set_bits (s : IState) (v : Z) : IState :=
  mkIState (s_hdr s) (s_win s) (s_cur s) (s_tab s) (s_bld s) (s_hold s) v.
(** The [z_stream] fields that survive across an [inflate] call and are
    not held in a C local: [total_in], [total_out], [adler], [data_type],
    [msg].  [next_in]/[avail_in] live in the [BR] and
    [next_out]/[avail_out] in the [OB], because [LOAD]/[RESTORE]
    ([inflate.c:441-457]) keep exactly those four in locals for the whole
    body; the model never separates the two copies, so [RESTORE] is a
    no-op on them and only [q_restore]'s [hold]/[bits] write remains. *)
Record Strm : Type := mkStrm {
  z_tin : Z;
  z_tout : Z;
  z_adler : Z;
  z_dtype : Z;
  z_msg : Z
}.

Definition zset_tin (z : Strm) (v : Z) : Strm := mkStrm v (z_tout z) (z_adler z) (z_dtype z) (z_msg z).
Definition zset_tout (z : Strm) (v : Z) : Strm := mkStrm (z_tin z) v (z_adler z) (z_dtype z) (z_msg z).
Definition zset_adler (z : Strm) (v : Z) : Strm := mkStrm (z_tin z) (z_tout z) v (z_dtype z) (z_msg z).
Definition zset_dtype (z : Strm) (v : Z) : Strm := mkStrm (z_tin z) (z_tout z) (z_adler z) v (z_msg z).
Definition zset_msg (z : Strm) (v : Z) : Strm := mkStrm (z_tin z) (z_tout z) (z_adler z) (z_dtype z) v.

(** The whole machine state of one [inflate] call: the [inflate_state],
    the surviving [z_stream] fields, and the C locals
    [next]/[have]/[hold]/[bits] (the [BR]), [put]/[left] (the [OB]),
    [in], [out] and [ret] ([inflate.c:585-598]). *)
Record InfSt : Type := mkInfSt {
  q_st : IState;
  q_z : Strm;
  q_br : BR;
  q_ob : OB;
  q_in : Z;
  q_out : Z;
  q_ret : Z
}.

Definition qset_st (q : InfSt) (v : IState) : InfSt := mkInfSt v (q_z q) (q_br q) (q_ob q) (q_in q) (q_out q) (q_ret q).
Definition qset_z (q : InfSt) (v : Strm) : InfSt := mkInfSt (q_st q) v (q_br q) (q_ob q) (q_in q) (q_out q) (q_ret q).
Definition qset_br (q : InfSt) (v : BR) : InfSt := mkInfSt (q_st q) (q_z q) v (q_ob q) (q_in q) (q_out q) (q_ret q).
Definition qset_ob (q : InfSt) (v : OB) : InfSt := mkInfSt (q_st q) (q_z q) (q_br q) v (q_in q) (q_out q) (q_ret q).
Definition qset_in (q : InfSt) (v : Z) : InfSt := mkInfSt (q_st q) (q_z q) (q_br q) (q_ob q) v (q_out q) (q_ret q).
Definition qset_out (q : InfSt) (v : Z) : InfSt := mkInfSt (q_st q) (q_z q) (q_br q) (q_ob q) (q_in q) v (q_ret q).
Definition qset_ret (q : InfSt) (v : Z) : InfSt := mkInfSt (q_st q) (q_z q) (q_br q) (q_ob q) (q_in q) (q_out q) v.

(** Resolve a [code *] to the table it denotes. *)
Definition tbl_of (s : IState) (r : TblRef) : ztbl :=
  match r with
  | TRcodes k => fun i => t_codes (s_tab s) (k + i)
  | TRlenfix  => lenfix
  | TRdistfix => distfix
  end.

(** Write an [inflate_table] result back into [state->codes] at the offset
    the C's [*table] pointer had.  [it_model] indexes its output table
    from [*table], so the shift is exactly the C's pointer arithmetic;
    indices below [k] are untouched, and [it_model] never writes a
    negative index. *)
Definition codes_wb (cs : ztbl) (k : Z) (t : ztbl) : ztbl :=
  fun i => if Z.leb k i then t (i - k) else cs i.

(** ** [updatewindow] — [inflate.c:365-412]

    [alloc] says whether the [ZALLOC] at [:375-377] succeeds and [fresh]
    what it hands back; per the campaign's call-boundary convention the
    allocation is a PARAMETER of the model, not a simulated allocator.
    The fresh bytes are never read below [whave], which starts at 0.
    [None] is the C's [return 1] (out of memory). *)
Definition uw (alloc : bool) (fresh : zarr) (s : IState) (o : OB) (copy : Z)
  : option IState :=
  let wn := s_win s in
  match (if w_alloc wn then Some (w_win wn)
         else if alloc then Some fresh else None) with
  | None => None                                       (* :378 [return 1] *)
  | Some win0 =>
      let s1 := set_win (set_alloc s true) win0 in
      (* :382-386: [if (state->wsize == 0) { wsize = 1U << wbits; wnext = 0;
         whave = 0; }] *)
      let wsz := if Z.eqb (w_wsize wn) 0 then Z.shiftl 1 (w_wbits wn)
                 else w_wsize wn in
      let wnx := if Z.eqb (w_wsize wn) 0 then 0 else w_wnext wn in
      let whv := if Z.eqb (w_wsize wn) 0 then 0 else w_whave wn in
      let e   := o_put o in                            (* [end] = strm->next_out *)
      if Z.leb wsz copy then
        (* :389-393 *)
        Some (set_whave (set_wnext (set_wsize
                (set_win s1 (zcopy (Z.to_nat wsz) win0 0 (o_buf o) (e - wsz)))
                wsz) 0) wsz)
      else
        (* :395-411 *)
        let d0   := wsz - wnx in
        let dist := if Z.ltb copy d0 then copy else d0 in
        let win1 := zcopy (Z.to_nat dist) win0 wnx (o_buf o) (e - copy) in
        let cp1  := u32 (copy - dist) in
        if negb (Z.eqb cp1 0) then
          (* :400-404 *)
          Some (set_whave (set_wnext (set_wsize
                  (set_win s1 (zcopy (Z.to_nat cp1) win1 0 (o_buf o) (e - cp1)))
                  wsz) cp1) wsz)
        else
          (* :406-410 *)
          let w1 := wnx + dist in
          let w2 := if Z.eqb w1 wsz then 0 else w1 in
          let h1 := if Z.ltb whv wsz then whv + dist else whv in
          Some (set_whave (set_wnext (set_wsize (set_win s1 win1) wsz) w2) h1)
  end.

(** ** The call context

    Everything an [inflate] call is parameterised by that is not state:
    the [flush] argument, and the window allocation the first
    [updatewindow] may need. *)
Record InfCtx : Type := mkInfCtx {
  n_flush  : Z;
  n_walloc : bool;   (** does the [ZALLOC] at [inflate.c:376] succeed? *)
  n_wfresh : zarr    (** and what does it hand back (never read below whave) *)
}.

(** What one trip of the [for (;;) switch] does.

    [InfCont] is a C [break] out of the [switch] (the [for(;;)] then
    re-dispatches), [InfLeave] a [goto inf_leave], and [InfRet] one of the
    three [return]s that bypass the epilogue entirely — DICT's
    [Z_NEED_DICT] ([:817]) does [RESTORE()] first, MEM's [Z_MEM_ERROR]
    ([:1236]) and SYNC/[default]'s [Z_STREAM_ERROR] ([:1239]) do not.
    [InfDead] marked the eight gzip arms until the 2026-08-19 zlib-rt
    transcription; it is retained for interface stability but no longer
    produced.  [InfFuel] marks a fuel bound that [inf_wf] rules out. *)
Inductive InfStep : Type :=
| InfCont  (q : InfSt)
| InfLeave (q : InfSt)
| InfRet   (q : InfSt) (r : Z)
| InfDead  (m : Mode)
| InfFuel.

(** ** Small state moves shared by the arms *)

Definition q_mode (q : InfSt) : Mode := h_mode (s_hdr (q_st q)).

Definition qmode (q : InfSt) (m : Mode) : InfSt :=
  qset_st q (set_mode (q_st q) m).

(** [strm->msg = "..."; state->mode = BAD;] — fifteen sites. *)
Definition qbad (q : InfSt) (m : Z) : InfSt :=
  qmode (qset_z q (zset_msg (q_z q) m)) M_BAD.

(** [inflate.c:449-457] [RESTORE()].  [next]/[have]/[put]/[left] are not
    duplicated in this model, so all that is left is the [hold]/[bits]
    write-back into the struct. *)
Definition q_restore (q : InfSt) : InfSt :=
  qset_st q (set_bits (set_hold (q_st q) (br_hold (q_br q)))
                      (br_bits (q_br q))).

(** [inflate.c:441-447] [LOAD()], likewise. *)
Definition q_load (q : InfSt) : InfSt :=
  let b := q_br q in
  qset_br q {| br_in := br_in b; br_have := br_have b; br_next := br_next b;
               br_hold := s_hold (q_st q); br_bits := s_bits (q_st q) |}.

(** [strm->adler = state->check = v] — the pair that always moves
    together ([:641], [:811], [:820], [:1198]). *)
Definition qcheck (q : InfSt) (v : Z) : InfSt :=
  qset_z (qset_st q (set_check (q_st q) v)) (zset_adler (q_z q) v).

(** ** The mode arms

    One total function per [case], in reverse fallthrough order so that a
    [case] that falls into the next one can CALL it (see the header on why
    that, and not "assign the mode and re-dispatch"). *)

(** [inflate.c:1235-1236] [case MEM]: [return Z_MEM_ERROR] with no
    [RESTORE]. *)
Definition inf_MEM (q : InfSt) : InfStep := InfRet q Z_MEM_ERROR.

(** [inflate.c:1237-1240] [case SYNC] / [default]: [return Z_STREAM_ERROR]
    with no [RESTORE].  Unreachable: [inflateSync] is never called and
    [mode] always holds one of the enum's values. *)
Definition inf_SYNC (q : InfSt) : InfStep := InfRet q Z_STREAM_ERROR.

(** [inflate.c:1232-1234] [case BAD]. *)
Definition inf_BAD (q : InfSt) : InfStep := InfLeave (qset_ret q Z_DATA_ERROR).

(** [inflate.c:1229-1231] [case DONE]. *)
Definition inf_DONE (q : InfSt) : InfStep := InfLeave (qset_ret q Z_STREAM_END).

(** [inflate.c:1206-1228] [case LENGTH], falling through to DONE.  The
    body is gated on [state->wrap && state->flags] and [flags] is 0 for a
    zlib stream, so for this driver only the fallthrough executes. *)
Definition inf_LENGTH (q : InfSt) : InfStep :=
  let h := s_hdr (q_st q) in
  if negb (Z.eqb (h_wrap h) 0) && negb (Z.eqb (h_flags h) 0) then
    match inf_nb 32 (q_br q) with
    | NBLeave b => InfLeave (qset_br q b)
    | NBOk b =>
        if negb (Z.eqb (Z.land (h_wrap h) 4) 0)
           && negb (Z.eqb (br_hold b) (Z.land (h_total h) 4294967295)) then
          (* :1213-1216 *)
          InfCont (qbad (qset_br q b) MSG_LENGTH_CHECK)
        else
          inf_DONE (qmode (qset_br q (br_initbits b)) M_DONE)
    end
  else inf_DONE (qmode q M_DONE).

(** [inflate.c:1188-1205] [case CHECK], falling through to LENGTH.

    [out] is doing double duty here: [out -= left] turns the entry
    snapshot into "bytes written this call", they are folded into the
    running totals and the check value, and then [out = left] restarts the
    snapshot so [inf_leave] does not count them twice. *)
Definition inf_CHECK (q : InfSt) : InfStep :=
  let st := q_st q in
  let h  := s_hdr st in
  if Z.eqb (h_wrap h) 0 then inf_LENGTH (qmode q M_LENGTH)
  else
    match inf_nb 32 (q_br q) with
    | NBLeave b => InfLeave (qset_br q b)
    | NBOk b =>
        let o    := q_ob q in
        let wrote := q_out q - o_left o in                    (* :1191 *)
        let q1 := qset_br q b in
        let q2 := qset_z q1 (zset_tout (q_z q1) (z_tout (q_z q1) + wrote)) in
        let q3 := qset_st q2 (set_total (q_st q2) (h_total h + wrote)) in
        let q4 := if negb (Z.eqb (Z.land (h_wrap h) 4) 0) && negb (Z.eqb wrote 0)
                  then qcheck q3 (upd_check (h_flags h) (h_check h)
                                            (ob_slice o (o_put o - wrote) wrote))
                  else q3 in
        let q5 := qset_out q4 (o_left o) in                   (* :1199 *)
        let ck := h_check (s_hdr (q_st q5)) in
        if negb (Z.eqb (Z.land (h_wrap h) 4) 0)
           && negb (Z.eqb (if Z.eqb (h_flags h) 0 then zswap32 (br_hold b)
                           else br_hold b) ck) then
          (* :1202-1205 *)
          InfCont (qbad q5 MSG_DATA_CHECK)
        else
          inf_LENGTH (qmode (qset_br q5 (br_initbits b)) M_LENGTH)
    end.

(** [inflate.c:1181-1187] [case LIT]. *)
Definition inf_LIT (q : InfSt) : InfStep :=
  if Z.eqb (o_left (q_ob q)) 0 then InfLeave q
  else
    let len := u_length (s_cur (q_st q)) in
    InfCont (qmode (qset_ob q (ob_write (q_ob q) (u8 len))) M_LEN).

(** [inflate.c:1129-1180] [case MATCH].

    The [do { *put++ = *from++; } while (--copy);] at [:1174-1176] runs
    with [copy >= 1] on every reachable path: [left != 0] was just tested,
    [state->length >= 1] (MATCH is entered from DISTEXT with a length code
    base of at least 3, and the arm sets [mode = LEN] as soon as [length]
    hits 0), and the window branch takes [copy = min(copy, length, left)]
    of three positive quantities.  So [ob_copyn (Z.to_nat copy)] is
    faithful; [inf_wf] records the obligation.

    The [INFLATE_ALLOW_INVALID_DISTANCE_TOOFAR_ARRR] arm at [:1138-1150]
    is compiled out, leaving [if (copy > whave) { if (sane) {...} }] with
    an empty else — so [sane = 0] would fall through into the window read.
    Dead ([sane] is 1) and transcribed. *)
Definition inf_MATCH (q : InfSt) : InfStep :=
  let st := q_st q in
  let o  := q_ob q in
  let wn := s_win st in
  let cu := s_cur st in
  if Z.eqb (o_left o) 0 then InfLeave q
  else
    let outd := u32 (q_out q - o_left o) in               (* :1131 *)
    if Z.ltb outd (u_offset cu) then
      (* :1132-1170 copy from the window *)
      let cw := u32 (u_offset cu - outd) in
      if Z.ltb (w_whave wn) cw && negb (Z.eqb (t_sane (s_tab st)) 0) then
        InfCont (qbad q MSG_DIST_FAR)
      else
        let '(cw1, src) :=
          if Z.ltb (w_wnext wn) cw
          then let c1 := u32 (cw - w_wnext wn) in
               (c1, OSwin (w_wsize wn - c1))              (* :1160-1162 *)
          else (cw, OSwin (w_wnext wn - cw)) in           (* :1164 *)
        let cw2 := if Z.ltb (u_length cu) cw1 then u_length cu else cw1 in
        let cw3 := if Z.ltb (o_left o) cw2 then o_left o else cw2 in
        let o'  := ob_copyn (Z.to_nat cw3) (w_win wn) o src in
        let st' := set_length st (u32 (u_length cu - cw3)) in
        let q'  := qset_ob (qset_st q st') o' in
        InfCont (if Z.eqb (u_length cu - cw3) 0 then qmode q' M_LEN else q')
    else
      (* :1171-1174 copy direct from the output *)
      let src := OSout (o_put o - u_offset cu) in
      let cw3 := if Z.ltb (o_left o) (u_length cu) then o_left o else u_length cu in
      let o'  := ob_copyn (Z.to_nat cw3) (w_win wn) o src in
      let st' := set_length st (u32 (u_length cu - cw3)) in
      let q'  := qset_ob (qset_st q st') o' in
      InfCont (if Z.eqb (u_length cu - cw3) 0 then qmode q' M_LEN else q').

(** [inflate.c:1113-1128] [case DISTEXT], falling through to MATCH.  The
    [INFLATE_STRICT] [offset > dmax] rejection at [:1121-1127] is compiled
    out. *)
Definition inf_DISTEXT (q : InfSt) : InfStep :=
  let cu := s_cur (q_st q) in
  if Z.eqb (u_extra cu) 0 then inf_MATCH (qmode q M_MATCH)
  else
    match inf_nb (u_extra cu) (q_br q) with
    | NBLeave b => InfLeave (qset_br q b)
    | NBOk b =>
        let st1 := set_offset (q_st q) (u_offset cu + br_bits_of (u_extra cu) b) in
        let st2 := set_back st1 (u_back cu + u_extra cu) in
        inf_MATCH (qmode (qset_br (qset_st q st2) (br_dropbits (u_extra cu) b))
                         M_MATCH)
    end.

(** ** The two-level table decode

    Shared by LEN ([inflate.c:1036-1052]) and DIST ([:1085-1101]), which
    differ only in the guard that decides whether the root entry is a
    sub-table pointer: LEN tests [here.op && (here.op & 0xf0) == 0]
    ([:1041]), DIST tests [(here.op & 0xf0) == 0] with no [here.op &&]
    ([:1090]).  Both then [DROPBITS] the parent's bits and the entry's,
    adding both to [state->back].  [nb] is that total. *)
Inductive Dec : Type :=
| DecOk    (h : Code) (b : BR) (nb : Z)
| DecLeave (b : BR)
| DecFuel.

Definition inf_decode (sub : Code -> bool) (t : ztbl) (rootbits : Z) (b : BR)
  : Dec :=
  match inf_fetch t rootbits b with
  | FetchFuel     => DecFuel
  | FetchLeave b' => DecLeave b'
  | FetchOk h0 b0 =>
      if sub h0 then
        match inf_fetch2 t h0 b0 with
        | FetchFuel     => DecFuel
        | FetchLeave b' => DecLeave b'
        | FetchOk h1 b1 =>
            let b2 := br_dropbits (c_bits h0) b1 in
            DecOk h1 (br_dropbits (c_bits h1) b2) (c_bits h0 + c_bits h1)
        end
      else DecOk h0 (br_dropbits (c_bits h0) b0) (c_bits h0)
  end.

Definition sub_len  (h : Code) : bool :=
  negb (Z.eqb (c_op h) 0) && Z.eqb (Z.land (c_op h) 240) 0.
Definition sub_dist (h : Code) : bool := Z.eqb (Z.land (c_op h) 240) 0.

(** [inflate.c:1084-1112] [case DIST], falling through to DISTEXT. *)
Definition inf_DIST (q : InfSt) : InfStep :=
  let st := q_st q in
  let tb := s_tab st in
  match inf_decode sub_dist (tbl_of st (t_distcode tb)) (t_distbits tb) (q_br q) with
  | DecFuel      => InfFuel
  | DecLeave b   => InfLeave (qset_br q b)
  | DecOk h b nb =>
      let q1 := qset_br (qset_st q (set_back st (u_back (s_cur st) + nb))) b in
      if negb (Z.eqb (Z.land (c_op h) 64) 0) then
        (* :1103-1106 *)
        InfCont (qbad q1 MSG_DIST_CODE)
      else
        let st1 := set_extra (set_offset (q_st q1) (c_val h)) (Z.land (c_op h) 15) in
        inf_DISTEXT (qmode (qset_st q1 st1) M_DISTEXT)
  end.

(** [inflate.c:1073-1083] [case LENEXT], falling through to DIST. *)
Definition inf_LENEXT (q : InfSt) : InfStep :=
  let cu := s_cur (q_st q) in
  match (if Z.eqb (u_extra cu) 0 then NBOk (q_br q)
         else inf_nb (u_extra cu) (q_br q)) with
  | NBLeave b => InfLeave (qset_br q b)
  | NBOk b =>
      let '(st1, b1) :=
        if Z.eqb (u_extra cu) 0 then (q_st q, b)
        else (set_back (set_length (q_st q)
                          (u_length cu + br_bits_of (u_extra cu) b))
                       (u_back cu + u_extra cu),
              br_dropbits (u_extra cu) b) in
      let st2 := set_was st1 (u_length (s_cur st1)) in
      inf_DIST (qmode (qset_br (qset_st q st2) b1) M_DIST)
  end.

(** [inflate.c:1025-1072] [case LEN], falling through to LENEXT.

    The [inflate_fast] fast path at [:1026-1033] is an ordinary call node:
    [RESTORE()], the call, [LOAD()].  [start] is the C's [out] local. *)
Definition inf_LEN (q : InfSt) : InfStep :=
  let st := q_st q in
  let tb := s_tab st in
  let b  := q_br q in
  let o  := q_ob q in
  if Z.leb 6 (br_have b) && Z.leb 258 (o_left o) then
    let q0 := q_restore q in
    match if_model {| a_inbuf     := br_in b;
                      a_next_in   := br_next b;
                      a_avail_in  := br_have b;
                      a_buf       := o_buf o;
                      a_next_out  := o_put o;
                      a_avail_out := o_left o;
                      a_start     := q_out q;
                      a_wsize     := w_wsize (s_win st);
                      a_whave     := w_whave (s_win st);
                      a_wnext     := w_wnext (s_win st);
                      a_window    := w_win (s_win st);
                      a_lcode     := tbl_of st (t_lencode tb);
                      a_dcode     := tbl_of st (t_distcode tb);
                      a_lenbits   := t_lenbits tb;
                      a_distbits  := t_distbits tb;
                      a_sane      := t_sane tb;
                      a_hold      := s_hold (q_st q0);
                      a_bits      := s_bits (q_st q0) |} with
    | None => InfFuel
    | Some y =>
        (* [inflate_fast] writes back [next_in]/[avail_in]/[next_out]/
           [avail_out]/[hold]/[bits] and, on an exit other than LEN,
           [state->mode] and [strm->msg] ([inffast.c:276-283]). *)
        let st1 := set_bits (set_hold (q_st q0) (y_hold y)) (y_bits y) in
        let q1  := qset_st q0 st1 in
        let q2  := qset_br q1 {| br_in := br_in b; br_have := y_avail_in y;
                                 br_next := y_in y;
                                 br_hold := br_hold b; br_bits := br_bits b |} in
        let q3  := qset_ob q2 {| o_buf := y_buf y; o_put := y_out y;
                                 o_left := y_avail_out y |} in
        let q4  := match y_exit y with
                   | ExLen    => q3
                   | ExType   => qmode q3 M_TYPE
                   | ExBad m  => qbad q3 m
                   end in
        (* [LOAD()] at [:1030] *)
        let q5 := q_load q4 in
        (* :1031-1032 *)
        InfCont (match q_mode q5 with
                 | M_TYPE => qset_st q5 (set_back (q_st q5) (-1))
                 | _ => q5
                 end)
    end
  else
    let q0 := qset_st q (set_back st 0) in                     (* :1034 *)
    match inf_decode sub_len (tbl_of st (t_lencode tb)) (t_lenbits tb) b with
    | DecFuel      => InfFuel
    | DecLeave b'  => InfLeave (qset_br q0 b')
    | DecOk h b' nb =>
        let st1 := set_length (set_back (q_st q0) (0 + nb)) (c_val h) in
        let q1  := qset_br (qset_st q0 st1) b' in
        if Z.eqb (c_op h) 0 then
          (* :1053-1058 literal *)
          InfCont (qmode q1 M_LIT)
        else if negb (Z.eqb (Z.land (c_op h) 32) 0) then
          (* :1059-1064 end of block *)
          InfCont (qmode (qset_st q1 (set_back (q_st q1) (-1))) M_TYPE)
        else if negb (Z.eqb (Z.land (c_op h) 64) 0) then
          (* :1065-1069 *)
          InfCont (qbad q1 MSG_LIT_LEN_CODE)
        else
          let st2 := set_extra (q_st q1) (Z.land (c_op h) 15) in
          inf_LENEXT (qmode (qset_st q1 st2) M_LENEXT)
    end.

(** [inflate.c:1023-1024] [case LEN_], falling through to LEN. *)
Definition inf_LEN_ (q : InfSt) : InfStep := inf_LEN (qmode q M_LEN).

(** ** CODELENS's inner [while] — [inflate.c:935-985]

    One trip per code-length symbol decoded, which is the granularity a
    machine-level loop invariant wants.  [tot] is [nlen + ndist], at most
    [286 + 30 = 316 < 320], so the writes into [lens[320]] stay in range
    (TABLE's check at [:900] is what guarantees that; [inf_wf] records
    it). *)
Record ClSt : Type := mkClSt { cl_have : Z; cl_lens : zarr; cl_br : BR }.

Inductive ClStep : Type :=
| ClCont  (s : ClSt)
| ClDone  (s : ClSt)          (** the [while] condition went false *)
| ClBad   (s : ClSt) (m : Z)  (** [break] out of the [while], [mode := BAD] *)
| ClLeave (s : ClSt)          (** [goto inf_leave] *)
| ClFuel.

Definition cl_step (t : ztbl) (nb tot : Z) (s : ClSt) : ClStep :=
  if Z.leb tot (cl_have s) then ClDone s
  else
    match inf_fetch t nb (cl_br s) with
    | FetchFuel    => ClFuel
    | FetchLeave b => ClLeave {| cl_have := cl_have s; cl_lens := cl_lens s;
                                 cl_br := b |}
    | FetchOk h b =>
        if Z.ltb (c_val h) 16 then
          (* :941-944 *)
          ClCont {| cl_have := cl_have s + 1;
                    cl_lens := zset (cl_lens s) (cl_have s) (c_val h);
                    cl_br   := br_dropbits (c_bits h) b |}
        else
          (* :946-971: NEEDBITS first, then DROPBITS(here.bits) *)
          let need := if Z.eqb (c_val h) 16 then c_bits h + 2
                      else if Z.eqb (c_val h) 17 then c_bits h + 3
                      else c_bits h + 7 in
          match inf_nb need b with
          | NBLeave b' => ClLeave {| cl_have := cl_have s; cl_lens := cl_lens s;
                                     cl_br := b' |}
          | NBOk b' =>
              let b1 := br_dropbits (c_bits h) b' in
              let r :=
                if Z.eqb (c_val h) 16 then
                  (* :948-957 *)
                  if Z.eqb (cl_have s) 0 then None
                  else Some (cl_lens s (cl_have s - 1), 3 + br_bits_of 2 b1,
                             br_dropbits 2 b1)
                else if Z.eqb (c_val h) 17 then
                  (* :958-964 *)
                  Some (0, 3 + br_bits_of 3 b1, br_dropbits 3 b1)
                else
                  (* :965-971 *)
                  Some (0, 11 + br_bits_of 7 b1, br_dropbits 7 b1) in
              match r with
              | None =>
                  ClBad {| cl_have := cl_have s; cl_lens := cl_lens s;
                           cl_br := b1 |} MSG_BL_REPEAT
              | Some (len, cp, b2) =>
                  if Z.ltb tot (cl_have s + cp) then
                    (* :973-977 *)
                    ClBad {| cl_have := cl_have s; cl_lens := cl_lens s;
                             cl_br := b2 |} MSG_BL_REPEAT
                  else
                    (* :978-979 *)
                    ClCont {| cl_have := cl_have s + cp;
                              cl_lens := zfill (Z.to_nat cp) (cl_lens s)
                                               (cl_have s) len;
                              cl_br   := b2 |}
              end
          end
    end.

(** The state after [k] fall-through trips, and the run to the exit.
    Every [ClCont] advances [cl_have] by at least 1 (by [cp >= 3] on the
    repeat arms), so [S (Z.to_nat tot)] trips always reach an exit. *)
Fixpoint cl_iter (k : nat) (t : ztbl) (nb tot : Z) (s : ClSt) {struct k}
  : option ClSt :=
  match k with
  | O => Some s
  | S k' => match cl_step t nb tot s with
            | ClCont s' => cl_iter k' t nb tot s'
            | _ => None
            end
  end.

Fixpoint cl_loop (n : nat) (t : ztbl) (nb tot : Z) (s : ClSt) {struct n}
  : option ClStep :=
  match n with
  | O => None
  | S k => match cl_step t nb tot s with
           | ClCont s' => cl_loop k t nb tot s'
           | r => Some r
           end
  end.

(** One [inflate_table] call, with the C's pointer bookkeeping:
    [*table] is [state->codes + k], the result advances it by [used] on
    success only, and [*bits] is left alone on an error return
    ([Inftrees]'s [o_bits] already encodes that). *)
Definition inf_table (st : IState) (ty : Z) (lens : zarr) (n root k : Z)
  : option (Z * Z * Z * ztbl) :=
  match it_model ty lens n root (fun i => t_codes (s_tab st) (k + i)) with
  | None => None
  | Some o => Some (o_ret o, o_bits o, k + o_used o,
                    codes_wb (t_codes (s_tab st)) k (o_tbl o))
  end.

(** [inflate.c:934-1022] [case CODELENS], falling through to LEN_. *)
Definition inf_CODELENS (c : InfCtx) (q : InfSt) : InfStep :=
  let st := q_st q in
  let bd := s_bld st in
  let tb := s_tab st in
  let tot := b_nlen bd + b_ndist bd in
  let put_cl (s : ClSt) : InfSt :=
    qset_br (qset_st q (set_lens (set_have st (cl_have s)) (cl_lens s)))
            (cl_br s) in
  match cl_loop (S (Z.to_nat tot)) (tbl_of st (t_lencode tb)) (t_lenbits tb)
                tot {| cl_have := b_have bd; cl_lens := b_lens bd;
                       cl_br := q_br q |} with
  | None             => InfFuel
  | Some ClFuel      => InfFuel
  | Some (ClCont _)  => InfFuel                     (* unreachable *)
  | Some (ClLeave s) => InfLeave (put_cl s)
  | Some (ClBad s m) => InfCont (qbad (put_cl s) m) (* :983 [if (mode == BAD) break] *)
  | Some (ClDone s) =>
      let q1 := put_cl s in
      let st1 := q_st q1 in
      if Z.eqb (cl_lens s 256) 0 then
        (* :986-991 *)
        InfCont (qbad q1 MSG_NO_EOB)
      else
        (* :996-1000: [state->next = state->codes; lencode = next; lenbits = 9] *)
        match inf_table st1 CT_LENS (cl_lens s) (b_nlen bd) 9 0 with
        | None => InfFuel
        | Some (rl, bl, nx, cd) =>
            let st2 := set_codes (set_next (set_lenbits
                          (set_lencode st1 (TRcodes 0)) bl) nx) cd in
            let q2 := qset_ret (qset_st q1 st2) rl in
            if negb (Z.eqb rl 0) then InfCont (qbad q2 MSG_LIT_LEN_SET)
            else
              (* :1010-1013 *)
              match inf_table st2 CT_DISTS
                      (fun i => cl_lens s (i + b_nlen bd)) (b_ndist bd) 6 nx with
              | None => InfFuel
              | Some (rd, bdst, nx2, cd2) =>
                  let st3 := set_codes (set_next (set_distbits
                                (set_distcode st2 (TRcodes nx)) bdst) nx2) cd2 in
                  let q3 := qset_ret (qset_st q2 st3) rd in
                  if negb (Z.eqb rd 0) then InfCont (qbad q3 MSG_DIST_SET)
                  else if Z.eqb (n_flush c) Z_TREES then
                    InfLeave (qmode q3 M_LEN_)
                  else inf_LEN_ (qmode q3 M_LEN_)
              end
        end
  end.

(** ** LENLENS's two [while]s — [inflate.c:911-916]

    Fuel 19: [ncode = BITS(4) + 4 <= 19] ([:894]), and both loops write at
    most 19 entries. *)
Inductive LlRes : Type :=
| LlOk    (have : Z) (lens : zarr) (b : BR)
| LlLeave (have : Z) (lens : zarr) (b : BR).

Fixpoint ll_go (f : nat) (ncode have : Z) (lens : zarr) (b : BR) {struct f}
  : LlRes :=
  match f with
  | O => LlOk have lens b
  | S k =>
      if Z.ltb have ncode then
        match inf_nb 3 b with
        | NBLeave b' => LlLeave have lens b'
        | NBOk b' =>
            ll_go k ncode (have + 1)
                  (zset lens (inf_order have) (br_bits_of 3 b'))
                  (br_dropbits 3 b')
        end
      else LlOk have lens b
  end.

Fixpoint ll_zero (f : nat) (have : Z) (lens : zarr) {struct f} : Z * zarr :=
  match f with
  | O => (have, lens)
  | S k => if Z.ltb have 19
           then ll_zero k (have + 1) (zset lens (inf_order have) 0)
           else (have, lens)
  end.

(** [inflate.c:910-933] [case LENLENS], falling through to CODELENS. *)
Definition inf_LENLENS (c : InfCtx) (q : InfSt) : InfStep :=
  let st := q_st q in
  let bd := s_bld st in
  match ll_go 19 (b_ncode bd) (b_have bd) (b_lens bd) (q_br q) with
  | LlLeave hv ls b =>
      InfLeave (qset_br (qset_st q (set_lens (set_have st hv) ls)) b)
  | LlOk hv ls b =>
      let '(hv1, ls1) := ll_zero 19 hv ls in
      let st1 := set_lens (set_have st hv1) ls1 in
      (* :917-920 *)
      match inf_table st1 CT_CODES ls1 19 7 0 with
      | None => InfFuel
      | Some (rc, bc, nx, cd) =>
          let st2 := set_codes (set_next (set_lenbits
                        (set_lencode st1 (TRcodes 0)) bc) nx) cd in
          let q1 := qset_ret (qset_br (qset_st q st2) b) rc in
          if negb (Z.eqb rc 0) then InfCont (qbad q1 MSG_CODE_LENGTHS)
          else inf_CODELENS c (qmode (qset_st q1 (set_have (q_st q1) 0))
                                     M_CODELENS)
      end
  end.

(** [inflate.c:888-909] [case TABLE], falling through to LENLENS.
    [PKZIP_BUG_WORKAROUND] is not defined, so the [:900-905] rejection is
    live. *)
Definition inf_TABLE (c : InfCtx) (q : InfSt) : InfStep :=
  match inf_nb 14 (q_br q) with
  | NBLeave b => InfLeave (qset_br q b)
  | NBOk b =>
      let nlen  := br_bits_of 5 b + 257 in
      let b1    := br_dropbits 5 b in
      let ndist := br_bits_of 5 b1 + 1 in
      let b2    := br_dropbits 5 b1 in
      let ncode := br_bits_of 4 b2 + 4 in
      let b3    := br_dropbits 4 b2 in
      let st1   := set_ncode (set_ndist (set_nlen (q_st q) nlen) ndist) ncode in
      let q1    := qset_br (qset_st q st1) b3 in
      if Z.ltb 286 nlen || Z.ltb 30 ndist then InfCont (qbad q1 MSG_TOO_MANY)
      else inf_LENLENS c (qmode (qset_st q1 (set_have (q_st q1) 0)) M_LENLENS)
  end.

(** [inflate.c:875-887] [case COPY].  The copy is from the INPUT pointer,
    not through the bit accumulator: STORED's [BYTEBITS] + [INITBITS] left
    [bits = 0], so [next] is byte-aligned. *)
Definition inf_COPY (q : InfSt) : InfStep :=
  let st := q_st q in
  let b  := q_br q in
  let o  := q_ob q in
  let cp := u_length (s_cur st) in
  if Z.eqb cp 0 then InfCont (qmode q M_TYPE)
  else
    let c1 := if Z.ltb (br_have b) cp then br_have b else cp in
    let c2 := if Z.ltb (o_left o) c1 then o_left o else c1 in
    if Z.eqb c2 0 then InfLeave q
    else
      let o' := {| o_buf  := zcopy (Z.to_nat c2) (o_buf o) (o_put o)
                                   (br_in b) (br_next b);
                   o_put  := o_put o + c2;
                   o_left := o_left o - c2 |} in
      let b' := {| br_in := br_in b; br_have := br_have b - c2;
                   br_next := br_next b + c2;
                   br_hold := br_hold b; br_bits := br_bits b |} in
      InfCont (qset_ob (qset_br (qset_st q (set_length st (u32 (cp - c2)))) b') o').

(** [inflate.c:873-874] [case COPY_], falling through to COPY. *)
Definition inf_COPY_ (q : InfSt) : InfStep := inf_COPY (qmode q M_COPY).

(** [inflate.c:858-872] [case STORED], falling through to COPY_. *)
Definition inf_STORED (c : InfCtx) (q : InfSt) : InfStep :=
  match inf_nb 32 (br_bytebits (q_br q)) with
  | NBLeave b => InfLeave (qset_br q b)
  | NBOk b =>
      if negb (Z.eqb (Z.land (br_hold b) 65535)
                     (Z.lxor (Z.shiftr (br_hold b) 16) 65535)) then
        (* :861-865 *)
        InfCont (qbad (qset_br q b) MSG_STORED_LEN)
      else
        let st1 := set_length (q_st q) (Z.land (u32 (br_hold b)) 65535) in
        let q1  := qmode (qset_br (qset_st q st1) (br_initbits b)) M_COPY_ in
        if Z.eqb (n_flush c) Z_TREES then InfLeave q1 else inf_COPY_ q1
  end.

(** [inflate.c:245-290] [fixedtables]. *)
Definition fixedtables (s : IState) : IState :=
  set_distbits (set_distcode (set_lenbits (set_lencode s TRlenfix) 9) TRdistfix) 5.

(** [inflate.c:828-857] [case TYPEDO]. *)
Definition inf_TYPEDO (c : InfCtx) (q : InfSt) : InfStep :=
  let st := q_st q in
  if negb (Z.eqb (h_last (s_hdr st)) 0) then
    (* :829-833 *)
    InfCont (qmode (qset_br q (br_bytebits (q_br q))) M_CHECK)
  else
    match inf_nb 3 (q_br q) with
    | NBLeave b => InfLeave (qset_br q b)
    | NBOk b =>
        let lastb := br_bits_of 1 b in
        let b1    := br_dropbits 1 b in
        let ty    := br_bits_of 2 b1 in
        let q1    := qset_br (qset_st q (set_last st lastb)) b1 in
        if Z.eqb ty 0 then
          (* :839-843 stored *)
          InfCont (qset_br (qmode q1 M_STORED) (br_dropbits 2 b1))
        else if Z.eqb ty 1 then
          (* :844-852 fixed *)
          let q2 := qmode (qset_st q1 (fixedtables (q_st q1))) M_LEN_ in
          if Z.eqb (n_flush c) Z_TREES
          then InfLeave (qset_br q2 (br_dropbits 2 b1))
          else InfCont (qset_br q2 (br_dropbits 2 b1))
        else if Z.eqb ty 2 then
          (* :853-856 dynamic *)
          InfCont (qset_br (qmode q1 M_TABLE) (br_dropbits 2 b1))
        else
          (* :857-859 *)
          InfCont (qset_br (qbad q1 MSG_BLOCK_TYPE) (br_dropbits 2 b1))
    end.

(** [inflate.c:825-827] [case TYPE], falling through to TYPEDO WITHOUT
    assigning [state->mode] — which [inf_leave]'s [data_type] can see. *)
Definition inf_TYPE (c : InfCtx) (q : InfSt) : InfStep :=
  if Z.eqb (n_flush c) Z_BLOCK || Z.eqb (n_flush c) Z_TREES then InfLeave q
  else inf_TYPEDO c q.

(** [inflate.c:815-823] [case DICT], falling through to TYPE. *)
Definition inf_DICT (c : InfCtx) (q : InfSt) : InfStep :=
  if Z.eqb (h_havedict (s_hdr (q_st q))) 0 then
    InfRet (q_restore q) Z_NEED_DICT
  else
    inf_TYPE c (qmode (qcheck q (adler32_z 0 true [])) M_TYPE).

(** [inflate.c:809-814] [case DICTID], falling through to DICT. *)
Definition inf_DICTID (c : InfCtx) (q : InfSt) : InfStep :=
  match inf_nb 32 (q_br q) with
  | NBLeave b => InfLeave (qset_br q b)
  | NBOk b =>
      inf_DICT c (qmode (qset_br (qcheck q (zswap32 (br_hold b)))
                                 (br_initbits b)) M_DICT)
  end.

(** The eight gzip header arms, [inflate.c:671-808] — transcribed
    2026-08-19 (zlib-rt Q3 gzip extension; until then they were [InfDead],
    the libpng-era dead-arm cut: entry is the gzip-magic branch of
    [inf_HEAD], gated on [state->wrap & 2], and libpng's
    [inflateInit2(strm, 0)] gave [wrap = 5]).  They are LIVE at
    [windowBits] 31/47 (wrap 6/7), z-repro's gzip and auto configs.

    [state->head] is [h_head], and it is 0 ([Z_NULL]) on every state this
    model can build: [inflateResetKeep] writes it and nothing else does —
    [inflateGetHeader] is not in the modeled surface, matching a driver
    that never calls it.  So the C's [if (state->head != Z_NULL)] writes
    into the header STRUCT are no-ops here; each is recorded at its line
    number, not transcribed.  [state->length] writes are NOT
    head-conditioned and are transcribed.

    In the C the fallthrough order is FLAGS -> TIME -> OS -> EXLEN ->
    EXTRA -> NAME -> COMMENT -> HCRC -> (TYPE via [break]); definitions
    below are in reverse so a fallthrough can CALL the next arm, per this
    file's convention. *)

(** [n] bytes of raw input at [br_next] — what the header-field CRC at
    [:737], [:759-760], [:778-779] is applied to.  The [ob_slice]
    counterpart for the INPUT array. *)
Definition br_slice (b : BR) (n : Z) : list Z :=
  map (fun k => br_in b (br_next b + Z.of_nat k)) (seq 0 (Z.to_nat n)).

(** [have -= copy; next += copy;] — raw byte consumption, [inf_COPY]'s
    idiom without the output write. *)
Definition br_consume (b : BR) (copy : Z) : BR :=
  {| br_in := br_in b; br_have := br_have b - copy;
     br_next := br_next b + copy;
     br_hold := br_hold b; br_bits := br_bits b |}.

(** [copy = 0; do { len = next[copy++]; } while (len && copy < have);]
    ([:753-758] NAME / [:772-777] COMMENT): consume up to and including
    the string terminator, or the whole input, whichever first.  Returns
    (copy, len).  Fuel [Z.to_nat have] suffices — every trip consumes one
    byte under the guard [copy < have] — so [None] is unreachable for
    [have >= 1]; the arms map it to [InfFuel], never a silent answer. *)
Fixpoint gz_strz (f : nat) (a : zarr) (i have copy : Z) {struct f}
  : option (Z * Z) :=
  match f with
  | O => None
  | S k =>
      let len := a i in
      let copy' := copy + 1 in
      if negb (Z.eqb len 0) && Z.ltb copy' have
      then gz_strz k a (i + 1) have copy'
      else Some (copy', len)
  end.

(** [inflate.c:786-808] [case HCRC], exiting to TYPE with a [break].
    [:799-803] head-struct writes skipped ([h_head] = 0); [:804] is the
    [strm->adler = state->check = crc32(0,Z_NULL,0)] pair write. *)
Definition inf_HCRC (q : InfSt) : InfStep :=
  let h := s_hdr (q_st q) in
  if negb (Z.eqb (Z.land (h_flags h) 512) 0) then
    match inf_nb 16 (q_br q) with
    | NBLeave b => InfLeave (qset_br q b)
    | NBOk b =>
        if negb (Z.eqb (Z.land (h_wrap h) 4) 0)
           && negb (Z.eqb (br_hold b) (Z.land (h_check h) 65535)) then
          (* :791-794 *)
          InfCont (qbad (qset_br q b) MSG_HEADER_CRC)
        else
          InfCont (qmode (qcheck (qset_br q (br_initbits b))
                                 (crc32_z 0 true 0 [])) M_TYPE)
    end
  else
    InfCont (qmode (qcheck q (crc32_z 0 true 0 [])) M_TYPE).

(** [inflate.c:769-785] [case COMMENT], falling through to HCRC.
    [:774-776] head-struct writes skipped, so the do-while's
    [state->length++] (inside the head guard) never fires; unlike NAME
    there is NO trailing [state->length = 0] in this case. *)
Definition inf_COMMENT (q : InfSt) : InfStep :=
  let h := s_hdr (q_st q) in
  if negb (Z.eqb (Z.land (h_flags h) 4096) 0) then
    let b := q_br q in
    if Z.eqb (br_have b) 0 then InfLeave q
    else
      match gz_strz (Z.to_nat (br_have b)) (br_in b) (br_next b) (br_have b) 0 with
      | None => InfFuel
      | Some (copy, len) =>
          let q1 := if negb (Z.eqb (Z.land (h_flags h) 512) 0)
                       && negb (Z.eqb (Z.land (h_wrap h) 4) 0)
                    then qset_st q (set_check (q_st q)
                           (crc32_z (h_check h) false 0 (br_slice b copy)))
                    else q in
          let q2 := qset_br q1 (br_consume b copy) in
          if negb (Z.eqb len 0) then InfLeave q2
          else inf_HCRC (qmode q2 M_HCRC)
      end
  else
    (* :783-784 head write skipped *)
    inf_HCRC (qmode q M_HCRC).

(** [inflate.c:750-768] [case NAME], falling through to COMMENT.
    [:755-757] head-struct writes skipped; [:766] [state->length = 0] on
    both paths. *)
Definition inf_NAME (q : InfSt) : InfStep :=
  let h := s_hdr (q_st q) in
  if negb (Z.eqb (Z.land (h_flags h) 2048) 0) then
    let b := q_br q in
    if Z.eqb (br_have b) 0 then InfLeave q
    else
      match gz_strz (Z.to_nat (br_have b)) (br_in b) (br_next b) (br_have b) 0 with
      | None => InfFuel
      | Some (copy, len) =>
          let q1 := if negb (Z.eqb (Z.land (h_flags h) 512) 0)
                       && negb (Z.eqb (Z.land (h_wrap h) 4) 0)
                    then qset_st q (set_check (q_st q)
                           (crc32_z (h_check h) false 0 (br_slice b copy)))
                    else q in
          let q2 := qset_br q1 (br_consume b copy) in
          if negb (Z.eqb len 0) then InfLeave q2
          else inf_COMMENT
                 (qmode (qset_st q2 (set_length (q_st q2) 0)) M_COMMENT)
      end
  else
    (* :764-765 head write skipped *)
    inf_COMMENT (qmode (qset_st q (set_length (q_st q) 0)) M_COMMENT).

(** [inflate.c:725-749] [case EXTRA], falling through to NAME.
    [:731-738] the copy into [head->extra] is skipped ([h_head] = 0); the
    CRC at [:739-740] and the [length]/input bookkeeping at [:741-743]
    are not head-conditioned and are transcribed. *)
Definition inf_EXTRA (q : InfSt) : InfStep :=
  let st := q_st q in
  let h := s_hdr st in
  if negb (Z.eqb (Z.land (h_flags h) 1024) 0) then
    let b := q_br q in
    let copy0 := u_length (s_cur st) in
    let copy := if Z.ltb (br_have b) copy0 then br_have b else copy0 in
    let q2 :=
      if negb (Z.eqb copy 0) then
        let q1 := if negb (Z.eqb (Z.land (h_flags h) 512) 0)
                     && negb (Z.eqb (Z.land (h_wrap h) 4) 0)
                  then qset_st q (set_check (q_st q)
                         (crc32_z (h_check h) false 0 (br_slice b copy)))
                  else q in
        qset_br (qset_st q1 (set_length (q_st q1) (copy0 - copy)))
                (br_consume b copy)
      else q in
    (* :745 [if (state->length) goto inf_leave;] *)
    if negb (Z.eqb (u_length (s_cur (q_st q2))) 0) then InfLeave q2
    else inf_NAME (qmode (qset_st q2 (set_length (q_st q2) 0)) M_NAME)
  else
    (* :747-748 head write skipped *)
    inf_NAME (qmode (qset_st q (set_length (q_st q) 0)) M_NAME).

(** [inflate.c:711-724] [case EXLEN], falling through to EXTRA.
    [:716-717] head write skipped. *)
Definition inf_EXLEN (q : InfSt) : InfStep :=
  let h := s_hdr (q_st q) in
  if negb (Z.eqb (Z.land (h_flags h) 1024) 0) then
    match inf_nb 16 (q_br q) with
    | NBLeave b => InfLeave (qset_br q b)
    | NBOk b =>
        let st1 := set_length (q_st q) (br_hold b) in
        let st2 := if negb (Z.eqb (Z.land (h_flags h) 512) 0)
                      && negb (Z.eqb (Z.land (h_wrap h) 4) 0)
                   then set_check st1 (crc32_z (h_check h) false 0
                          [Z.land (br_hold b) 255;
                           Z.land (Z.shiftr (br_hold b) 8) 255])
                   else st1 in
        inf_EXTRA (qmode (qset_br (qset_st q st2) (br_initbits b)) M_EXTRA)
    end
  else
    (* :722-723 head write skipped *)
    inf_EXTRA (qmode q M_EXTRA).

(** [inflate.c:700-710] [case OS], falling through to EXLEN.
    [:702-705] head writes skipped. *)
Definition inf_OS (q : InfSt) : InfStep :=
  let h := s_hdr (q_st q) in
  match inf_nb 16 (q_br q) with
  | NBLeave b => InfLeave (qset_br q b)
  | NBOk b =>
      let st1 := if negb (Z.eqb (Z.land (h_flags h) 512) 0)
                    && negb (Z.eqb (Z.land (h_wrap h) 4) 0)
                 then set_check (q_st q) (crc32_z (h_check h) false 0
                        [Z.land (br_hold b) 255;
                         Z.land (Z.shiftr (br_hold b) 8) 255])
                 else q_st q in
      inf_EXLEN (qmode (qset_br (qset_st q st1) (br_initbits b)) M_EXLEN)
  end.

(** [inflate.c:691-699] [case TIME], falling through to OS.
    [:693-694] head write skipped; [:695-696] is [CRC4]. *)
Definition inf_TIME (q : InfSt) : InfStep :=
  let h := s_hdr (q_st q) in
  match inf_nb 32 (q_br q) with
  | NBLeave b => InfLeave (qset_br q b)
  | NBOk b =>
      let st1 := if negb (Z.eqb (Z.land (h_flags h) 512) 0)
                    && negb (Z.eqb (Z.land (h_wrap h) 4) 0)
                 then set_check (q_st q) (crc32_z (h_check h) false 0
                        [Z.land (br_hold b) 255;
                         Z.land (Z.shiftr (br_hold b) 8) 255;
                         Z.land (Z.shiftr (br_hold b) 16) 255;
                         Z.land (Z.shiftr (br_hold b) 24) 255])
                 else q_st q in
      inf_OS (qmode (qset_br (qset_st q st1) (br_initbits b)) M_OS)
  end.

(** [inflate.c:671-690] [case FLAGS], falling through to TIME.
    [state->flags = (int)(hold)] takes the WHOLE accumulator, as the C
    does; the BAD exits keep [hold]/[bits] (no [INITBITS] before
    [break]), also as the C does.  [:683-684] head write skipped. *)
Definition inf_FLAGS (q : InfSt) : InfStep :=
  match inf_nb 16 (q_br q) with
  | NBLeave b => InfLeave (qset_br q b)
  | NBOk b =>
      let st1 := set_flags (q_st q) (br_hold b) in
      if negb (Z.eqb (Z.land (h_flags (s_hdr st1)) 255) Z_DEFLATED) then
        (* :674-677 *)
        InfCont (qbad (qset_br (qset_st q st1) b) MSG_UNKNOWN_METHOD)
      else if negb (Z.eqb (Z.land (h_flags (s_hdr st1)) 57344) 0) then
        (* :679-682 [0xe000] *)
        InfCont (qbad (qset_br (qset_st q st1) b) MSG_HEADER_FLAGS)
      else
        let st2 := if negb (Z.eqb (Z.land (h_flags (s_hdr st1)) 512) 0)
                      && negb (Z.eqb (Z.land (h_wrap (s_hdr st1)) 4) 0)
                   then set_check st1 (crc32_z (h_check (s_hdr st1)) false 0
                          [Z.land (br_hold b) 255;
                           Z.land (Z.shiftr (br_hold b) 8) 255])
                   else st1 in
        inf_TIME (qmode (qset_br (qset_st q st2) (br_initbits b)) M_TIME)
  end.

(** [inflate.c:588-649] [case HEAD]. *)
Definition inf_HEAD (c : InfCtx) (q : InfSt) : InfStep :=
  let st := q_st q in
  let h  := s_hdr st in
  if Z.eqb (h_wrap h) 0 then
    (* :589-592 raw stream *)
    inf_TYPEDO c (qmode q M_TYPEDO)
  else
    match inf_nb 16 (q_br q) with
    | NBLeave b => InfLeave (qset_br q b)
    | NBOk b =>
        if negb (Z.eqb (Z.land (h_wrap h) 2) 0) && Z.eqb (br_hold b) 35615 then
          (* :617-624 gzip magic 0x8b1f *)
          let st1 := if Z.eqb (w_wbits (s_win st)) 0 then set_wbits st 15 else st in
          let st2 := set_check st1 (crc32_z 0 true 0 []) in
          let ck  := crc32_z (h_check (s_hdr st2)) false 0
                             [Z.land (br_hold b) 255;
                              Z.land (Z.shiftr (br_hold b) 8) 255] in
          InfCont (qmode (qset_br (qset_st q (set_check st2 ck))
                                  (br_initbits b)) M_FLAGS)
        else if Z.eqb (Z.land (h_wrap h) 1) 0
                || negb (Z.eqb ((Z.shiftl (br_bits_of 8 b) 8
                                 + Z.shiftr (br_hold b) 8) mod 31) 0) then
          (* :626-631 *)
          InfCont (qbad (qset_br q b) MSG_HEADER_CHECK)
        else if negb (Z.eqb (br_bits_of 4 b) Z_DEFLATED) then
          (* :632-636 *)
          InfCont (qbad (qset_br q b) MSG_UNKNOWN_METHOD)
        else
          let b1  := br_dropbits 4 b in
          let len := br_bits_of 4 b1 + 8 in
          let st1 := if Z.eqb (w_wbits (s_win st)) 0 then set_wbits st len else st in
          if Z.ltb 15 len || Z.ltb (w_wbits (s_win st1)) len then
            (* :640-644 *)
            InfCont (qbad (qset_br (qset_st q st1) b1) MSG_WINDOW_SIZE)
          else
            let st2 := set_flags (set_dmax st1 (Z.shiftl 1 len)) 0 in
            let q1  := qcheck (qset_st q st2) (adler32_z 0 true []) in
            let m   := if Z.eqb (Z.land (br_hold b1) 512) 0 then M_TYPE else M_DICTID in
            let q2  := qset_br (qmode q1 m) (br_initbits b1) in
            InfCont q2
    end.

(** ** The [switch] — [inflate.c:586-1241] *)

Definition inf_step (c : InfCtx) (q : InfSt) : InfStep :=
  match q_mode q with
  | M_HEAD     => inf_HEAD c q
  | M_FLAGS    => inf_FLAGS q
  | M_TIME     => inf_TIME q
  | M_OS       => inf_OS q
  | M_EXLEN    => inf_EXLEN q
  | M_EXTRA    => inf_EXTRA q
  | M_NAME     => inf_NAME q
  | M_COMMENT  => inf_COMMENT q
  | M_HCRC     => inf_HCRC q
  | M_DICTID   => inf_DICTID c q
  | M_DICT     => inf_DICT c q
  | M_TYPE     => inf_TYPE c q
  | M_TYPEDO   => inf_TYPEDO c q
  | M_STORED   => inf_STORED c q
  | M_COPY_    => inf_COPY_ q
  | M_COPY     => inf_COPY q
  | M_TABLE    => inf_TABLE c q
  | M_LENLENS  => inf_LENLENS c q
  | M_CODELENS => inf_CODELENS c q
  | M_LEN_     => inf_LEN_ q
  | M_LEN      => inf_LEN q
  | M_LENEXT   => inf_LENEXT q
  | M_DIST     => inf_DIST q
  | M_DISTEXT  => inf_DISTEXT q
  | M_MATCH    => inf_MATCH q
  | M_LIT      => inf_LIT q
  | M_CHECK    => inf_CHECK q
  | M_LENGTH   => inf_LENGTH q
  | M_DONE     => inf_DONE q
  | M_BAD      => inf_BAD q
  | M_MEM      => inf_MEM q
  | M_SYNC     => inf_SYNC q
  end.

(** The state after [k] trips of the [for(;;)] that all ended in a
    [break] — the term a machine-level invariant on the dispatch head is
    indexed by. *)
Fixpoint inf_iter (k : nat) (c : InfCtx) (q : InfSt) {struct k} : option InfSt :=
  match k with
  | O => Some q
  | S k' => match inf_step c q with
            | InfCont q' => inf_iter k' c q'
            | _ => None
            end
  end.

Fixpoint inf_loop (n : nat) (c : InfCtx) (q : InfSt) {struct n} : option InfStep :=
  match n with
  | O => None
  | S k => match inf_step c q with
           | InfCont q' => inf_loop k c q'
           | r => Some r
           end
  end.

(** ** [inf_leave] — [inflate.c:1243-1273] *)

Definition inf_leave_tail (c : InfCtx) (q : InfSt) (wrote : Z) : InfSt * Z :=
  let st := q_st q in
  let h  := s_hdr st in
  let o  := q_ob q in
  let consumed := q_in q - br_have (q_br q) in           (* :1262 *)
  let q1 := qset_z q (zset_tin (q_z q) (z_tin (q_z q) + consumed)) in
  let q2 := qset_z q1 (zset_tout (q_z q1) (z_tout (q_z q1) + wrote)) in
  let q3 := qset_st q2 (set_total (q_st q2) (h_total h + wrote)) in
  let q4 := if negb (Z.eqb (Z.land (h_wrap h) 4) 0) && negb (Z.eqb wrote 0)
            then qcheck q3 (upd_check (h_flags h) (h_check h)
                                      (ob_slice o (o_put o - wrote) wrote))
            else q3 in
  let q5 := qset_out (qset_in q4 consumed) wrote in
  let m  := h_mode (s_hdr (q_st q5)) in
  (* :1268-1271 *)
  let dt := s_bits (q_st q5)
            + (if Z.eqb (h_last (s_hdr (q_st q5))) 0 then 0 else 64)
            + (match m with M_TYPE => 128 | _ => 0 end)
            + (match m with M_LEN_ | M_COPY_ => 256 | _ => 0 end) in
  let q6 := qset_z q5 (zset_dtype (q_z q5) dt) in
  (* :1272 *)
  let r := if ((Z.eqb consumed 0 && Z.eqb wrote 0) || Z.eqb (n_flush c) Z_FINISH)
              && Z.eqb (q_ret q6) Z_OK
           then Z_BUF_ERROR else q_ret q6 in
  (qset_ret q6 r, r).

Definition inf_leave (c : InfCtx) (q0 : InfSt) : InfSt * Z :=
  let q  := q_restore q0 in                              (* :1250 *)
  let st := q_st q in
  let o  := q_ob q in
  let wrote := q_out q - o_left o in
  let m  := h_mode (s_hdr st) in
  (* :1251-1256 *)
  if negb (Z.eqb (w_wsize (s_win st)) 0)
     || (negb (Z.eqb (q_out q) (o_left o))
         && Z.ltb (m_val m) (m_val M_BAD)
         && (Z.ltb (m_val m) (m_val M_CHECK)
             || negb (Z.eqb (n_flush c) Z_FINISH)))
  then
    match uw (n_walloc c) (n_wfresh c) st o wrote with
    | None => let q' := qset_ret (qmode q M_MEM) Z_MEM_ERROR in (q', Z_MEM_ERROR)
    | Some st' => inf_leave_tail c (qset_st q st') wrote
    end
  else inf_leave_tail c q wrote.

(** ** The whole call

    [inflateStateCheck] ([inflate.c:93-103]) fails on five conditions.
    Four of them cannot be expressed here (a NULL [strm], a NULL
    [zalloc]/[zfree], a [state] that does not point back at [strm], a
    [mode] outside the enum) and none is reachable; the fifth,
    [state == Z_NULL], IS reachable and is [g_state_null]. *)
Record InfArgs : Type := mkInfArgs {
  g_st        : IState;
  g_state_null : bool;  (** [strm->state == Z_NULL]: the one
                            [inflateStateCheck] condition ([:98]) that is
                            REACHABLE here — [pngpread.c:679] calls
                            [inflate] on the progressive reader's
                            [z_stream] without having claimed it, so a
                            corrupt PNG that never reaches
                            [png_inflate_claim] gets [Z_STREAM_ERROR]
                            straight out of [:580].  Observed on 40 of the
                            252 corpus files. *)
  g_z         : Strm;
  g_inbuf     : zarr;
  g_next_in   : Z;
  g_avail_in  : Z;
  g_in_null   : bool;
  g_outbuf    : zarr;
  g_next_out  : Z;
  g_avail_out : Z;
  g_out_null  : bool;
  g_flush     : Z;
  g_walloc    : bool;   (** does the window [ZALLOC] succeed? *)
  g_wfresh    : zarr
}.

Record InfRes : Type := mkInfRes { r_ret : Z; r_q : InfSt }.

Definition inf_st0 (a : InfArgs) : InfSt :=
  (* :584 [if (state->mode == TYPE) state->mode = TYPEDO;] *)
  let st0 := match h_mode (s_hdr (g_st a)) with
             | M_TYPE => set_mode (g_st a) M_TYPEDO
             | _ => g_st a
             end in
  {| q_st := st0; q_z := g_z a;
     q_br := {| br_in := g_inbuf a; br_have := g_avail_in a;
                br_next := g_next_in a;
                br_hold := s_hold st0; br_bits := s_bits st0 |};
     q_ob := {| o_buf := g_outbuf a; o_put := g_next_out a;
                o_left := g_avail_out a |};
     q_in := g_avail_in a; q_out := g_avail_out a; q_ret := Z_OK |}.

Definition inf_ctx (a : InfArgs) : InfCtx :=
  {| n_flush := g_flush a; n_walloc := g_walloc a; n_wfresh := g_wfresh a |}.

(** The lexicographic measure of c5-invariants.md §3.5, turned into a
    fuel: an arm that makes no input-or-output progress strictly raises
    the mode rank, and each of the four mode chains is acyclic, so 33
    trips per unit of [8 * avail_in + bits + avail_out] is an
    over-approximation of the trip count. *)
Definition inf_fuel (q : InfSt) : nat :=
  S (Z.to_nat (33 * (8 * br_have (q_br q) + br_bits (q_br q)
                     + o_left (q_ob q) + 1))).

(** [None] means the model declined on a fuel bound ([inf_wf] rules it
    out).  [InfDead] is retained in the [InfStep] type for interface
    stability but no arm produces it since the 2026-08-19 gzip
    transcription; its match arm below is unreachable. *)
Definition inflate_model (a : InfArgs) : option InfRes :=
  let q0 := inf_st0 a in
  if g_state_null a || g_out_null a
     || (g_in_null a && negb (Z.eqb (g_avail_in a) 0)) then
    Some {| r_ret := Z_STREAM_ERROR; r_q := q0 |}
  else
    let c := inf_ctx a in
    match inf_loop (inf_fuel q0) c q0 with
    | None              => None
    | Some InfFuel      => None
    | Some (InfDead _)  => None
    | Some (InfCont _)  => None                (* unreachable *)
    | Some (InfRet q r) => Some {| r_ret := r; r_q := q |}
    | Some (InfLeave q) =>
        let '(q', r) := inf_leave c q in Some {| r_ret := r; r_q := q' |}
    end.

(** ** Lifecycle — [inflate.c:105-207] and [:1245-1256]

    The allocations are call boundaries, so they are parameters: the
    [inflate_state] itself never fails to allocate in this model (its
    absence is not expressible), and the window's [ZALLOC] is
    [InfCtx]'s [n_walloc]. *)

(** [inflate.c:105-127] [inflateResetKeep]. *)
Definition inflateResetKeep (z : Strm) (s : IState) : Strm * IState :=
  let z1 := zset_msg (zset_tout (zset_tin z 0) 0) MSG_NONE in
  let z2 := if Z.eqb (h_wrap (s_hdr s)) 0 then z1
            else zset_adler z1 (Z.land (h_wrap (s_hdr s)) 1) in
  let s1 := set_back (set_sane
              (set_next (set_distcode (set_lencode
                (set_bits (set_hold
                  (set_head (set_dmax (set_flags (set_havedict
                    (set_last (set_mode (set_total s 0) M_HEAD) 0)
                  0) (-1)) 32768) 0)
                0) 0)
              (TRcodes 0)) (TRcodes 0)) 0)
            1) (-1) in
  (z2, s1).

(** [inflate.c:129-139] [inflateReset]. *)
Definition inflateReset (z : Strm) (s : IState) : Strm * IState :=
  inflateResetKeep z (set_wnext (set_whave (set_wsize s 0) 0) 0).

(** [inflate.c:141-171] [inflateReset2].  [None] is [Z_STREAM_ERROR].
    For libpng's [windowBits = 0] this gives [wrap = 5], [wbits = 0] —
    the configuration the whole file is written against. *)
Definition inflateReset2 (z : Strm) (s : IState) (windowBits : Z)
  : option (Strm * IState) :=
  let r := if Z.ltb windowBits 0 then
             (if Z.ltb windowBits (-15) then None else Some (0, - windowBits))
           else
             Some ((Z.shiftr windowBits 4) + 5,
                   if Z.ltb windowBits 48 then Z.land windowBits 15
                   else windowBits) in
  match r with
  | None => None
  | Some (wrap, wb) =>
      if negb (Z.eqb wb 0) && (Z.ltb wb 8 || Z.ltb 15 wb) then None
      else
        (* :162-165: free the window if the requested size changed *)
        let s1 := if w_alloc (s_win s) && negb (Z.eqb (w_wbits (s_win s)) wb)
                  then set_alloc s false else s in
        Some (inflateReset z (set_wbits (set_wrap s1 wrap) wb))
  end.

(** The freshly [ZALLOC]ed [inflate_state] before [inflateReset2] runs
    ([inflate.c:190-198]): [window = Z_NULL] and [mode = HEAD] are the
    only fields set, the rest is whatever the allocator left.  Those
    "rest" fields are parameters here rather than zeros, because
    [ZALLOC] does not zero ([zutil.c:298]) and every one of them is
    written by [inflateReset2]/[inflateResetKeep] before it is read. *)
Definition inflate_state0 (garbage : IState) : IState :=
  set_alloc (set_mode garbage M_HEAD) false.

(** [inflate.c:173-207] [inflateInit2_], minus the version/size checks
    ([:177-179]) and the [strm == Z_NULL] test, none of which this model
    can express.  [None] is [Z_STREAM_ERROR]. *)
Definition inflateInit2 (z : Strm) (garbage : IState) (windowBits : Z)
  : option (Strm * IState) :=
  inflateReset2 z (inflate_state0 garbage) windowBits.

(** [inflate.c:209-212] [inflateInit_]: [DEF_WBITS = 15]. *)
Definition inflateInit (z : Strm) (garbage : IState) : option (Strm * IState) :=
  inflateInit2 z garbage DEF_WBITS.

(** [inflate.c:1245-1256] [inflateEnd]: frees the window and the state.
    All that survives in this model is "the window is gone". *)
Definition inflateEnd (s : IState) : IState := set_alloc s false.

(** ** Well-formedness of a call

    The obligations that make the model's total functions equal to the C,
    plus the two that make the unmodelled arms unreachable.  Every call
    [png_inflate] makes satisfies them: [png_inflate_claim]
    ([pngrutil.c:406], [:415]) asks for [windowBits = 0], which
    [inflateReset2] turns into [wrap = 5], and nothing ever calls
    [inflateUndermine] or [inflateGetHeader]. *)
Definition inf_wf (a : InfArgs) : Prop :=
  (* The eight gzip arms are unreachable.  QUANTIFIER, because this
     conjunct has been read one scope too wide: it is true of RUNS from
     this entry state, NOT of arbitrary states.  [h_wrap] and [q_mode] are
     independent fields, so as a hypothesis on a single state this does
     NOT rule out [q_mode = M_FLAGS] — wp5-pf's
     [wrap_hypothesis_does_not_repair_Hstep] exhibits [wrap = 5] sitting in
     [M_FLAGS].  What blocks the arms step-by-step is the [gzip_off]
     conjunct of [INV] ([InvPreserve.v]), preserved because the single
     transition that can set a gzip mode is guarded at [Inflate.v:1504]. *)
  Z.land (h_wrap (s_hdr (g_st a))) 2 = 0
  (* [state->sane] is 1, so MATCH's compiled-out arm is unreachable *)
  /\ t_sane (s_tab (g_st a)) = 1
  (* [inflateGetHeader] is never called *)
  /\ h_head (s_hdr (g_st a)) = 0
  (* the buffers hold bytes *)
  /\ (forall i, 0 <= g_inbuf a i < 256)
  /\ (forall i, 0 <= g_outbuf a i < 256)
  /\ (forall i, 0 <= w_win (s_win (g_st a)) i < 256)
  /\ 0 <= g_avail_in a
  /\ 0 <= g_avail_out a
  (* [inflateReset2] leaves [wbits] either 0 (take it from the header) or
     a legal window exponent *)
  /\ (w_wbits (s_win (g_st a)) = 0 \/ 8 <= w_wbits (s_win (g_st a)) <= 15)
  (* MATCH's [do { } while (--copy)] needs a positive length; the arm is
     only entered from DISTEXT, whose length code base is at least 3 *)
  /\ (h_mode (s_hdr (g_st a)) = M_MATCH -> 1 <= u_length (s_cur (g_st a)))
  (* the CODELENS writes stay inside [lens[320]]; TABLE's check at
     [inflate.c:900] establishes this before CODELENS is ever entered *)
  /\ (h_mode (s_hdr (g_st a)) = M_CODELENS ->
        b_nlen (s_bld (g_st a)) <= 286 /\ b_ndist (s_bld (g_st a)) <= 30)
  (* ---------------------------------------------------------------
     Added 2026-08-16 by the LT (fuel-sufficiency) lane's findings, folded
     in by the interface arbiter.  These are the ENTRY-condition halves of
     six facts the termination measure needs; the LOOP-INVARIANT halves are
     published separately as carried facts for L6/L7 (see
     notes/wp4-roundtrip-manifest.md) because [inf_wf] is a precondition of
     a call and cannot state what must hold at every trip.

     MEASURED, not argued -- a precondition that is too strong is
     unprovable at establish time rather than merely useless.  All of the
     clauses below hold on 38,527 recorded [inflate] entry states from the
     delivered binary, spanning 9 distinct modes, with zero violations.

     [0 <= u_offset < 2^32] is the load-bearing one: without the upper
     bound, [u32 (offset - outd)] wraps to 0 in MATCH, [cw3] is 0, and the
     mode machine stays in MATCH forever on an unchanged state -- a real
     non-termination, not a proof inconvenience ([InflateThy.match_side]).
     --------------------------------------------------------------- *)
  /\ 0 <= u_offset (s_cur (g_st a)) < 4294967296
  /\ 0 <= u_length (s_cur (g_st a))
  /\ 0 <= w_wnext (s_win (g_st a))
  /\ 0 <= s_bits (g_st a).

(** ** Elementary facts

    Cheap, and each is used by the walk.  Anything substantial (that the
    table decode agrees with the canonical code, that the window holds the
    last [whave] bytes of the output history, termination) belongs to
    [Spec/PngModel/InflateThy.v] and to the machine-level lane. *)

(** The wrapper [inf_nb] and the frozen [br_needbits] agree wherever
    [br_needbits] commits to an answer — so nothing above silently forks
    from the lane's bit-reader interface; the wrapper only adds the state
    the C leaves behind on the [goto inf_leave] path, which [br_needbits]
    discards. *)
Lemma inf_nb_go_needbits :
  forall f n b b', inf_nb_go f n b = NBOk b' <-> br_needbits_go f n b = Some b'.
Proof.
  induction f as [|f IH]; intros n b b'; cbn [inf_nb_go br_needbits_go].
  - destruct (Z.ltb (br_bits b) n);
      split; intros H; try discriminate; congruence.
  - destruct (Z.ltb (br_bits b) n).
    + destruct (br_pullbyte b) as [b1|].
      * apply IH.
      * split; intros H; discriminate.
    + split; intros H; congruence.
Qed.

Lemma inf_nb_needbits :
  forall n b b', inf_nb n b = NBOk b' <-> br_needbits n b = Some b'.
Proof. intros n b b'; apply inf_nb_go_needbits. Qed.

(** The mode encoding is injective, so "the machine's mode register holds
    [m_val m]" pins [m]. *)
Lemma m_val_inj : forall m1 m2, m_val m1 = m_val m2 -> m1 = m2.
Proof. ltac2:(KReplay.run1z (kr_t_Inflate ()) [] "#=$&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2g0000S10Q!s%$g001NS11g001hS12g002FS13f0O1Q13f1O1O3Q11Q10f1f2O3pB1000f1!se$1Q12Q13g003cS14!sY%0!sY,Q14f1!sZ+!sW&g005AS15g005_S16Q16g006DS17Q16Q17Q!s/&!s2+!s%&g006iO1!s$,S18!s/'9O1S1:O1S1;O1S1<O1S1=O1S1>Q1>O3g007NS1?!tb%O2i201HpB012!u<,Q!u7&!s-$!u8-Q14!u9'e!sS'>Q15!tc$!t7$@O1S1A!t4%hS1B!u[%8ES1C!sT$2Q1Cf0Q1=!s'$i211zn01121000300100!s'&i221t!te$2S1D!t5$Af0O6!tE$CQ1=Q1@!t5$8jS1E!s9'CQ1Cp-0f0g009FS1Fg009cS1GQ1Fi231p!t;$30003!t9,00i241e!t;$4S1Hg00:?S1IQ1@!t@%Fg00:[S1J!v#+g00;:S1KO3S1Lf0O2i252H0pB2125i263Heq!s3$6!vx<K!vx%L!vm8!x^%!x-$MO1S1NO1S1OO3Q1B!u[%!s%+f0Q1<!s'$!uQ9!va'P!v>$N!sg$2!sa$!vs%Of0O6!vu,<Q1MO3S1QQ!vs&<Q1HQ1IQ1Mf0O6S1RQ1FQ!v$1<XS1SO3S1Tf0O2!uz%!usBS!us%T!yb;!uk$UO1S1V!uk&!u&/V!xw2UO3Q!xr,!t}%U!x%&!tz2>6S1WO3S1X!tzLW!tz%X!wo;!}U+!}/$YO1S1ZO1S1[O1S1\O1S1]!x#;;!s'$!x#A^!wJ$[!sg-!x9%\!v54]!x9%!v9,;Q1ZO3S1_!v<';!si%!|0$Q!{{$Q1F!tM>4S1`!vl$Z!xk%a!vo5?TS1bO3S1c!voLb!vo%c!xk;!vW$dO1S1e!xk6e!xk2d!xk6d!xk9A2S1fO3S1g!tzLf!tz%g!}\>!x[$hO1S1iO1S1j!x[0!wr%i!u<4j!},4hO3S1k!},4h!w@%l!uD5BPS1mO3S1n!uDLm!uD%n!w@;!u<$oO1S1p!w@6p!w@2o!w@6o!w@9CnS1qO3S1r!tzLq!tz%r!},>7Q!|}%sO1S1tO1S1uO1S1v!|}9f0Q1:Q1:!|}Aw!|4$s!sg-!}7%t!xC4u!v?4v!}7'!vE,:Q1YO3S1x!vH':!vH'Y!xG%y!vK5ELS1zO3S1{!vKLz!vK%{!xG;!v;$|O1S1}!xG6}!xG2|!xG6|!xG9FjS1~O3S20!tzL~!tz$20!|a>sO1S21O1S22O1S23!|a522!u<323!|a321O3S24!|a321!w@$25!uD5HHS26O3S27!uDK26!uD%7!w@:!u<%8O1S29!w@529!w@128!w@528!w@9IfS2:O3S2;!tzL:!tz%;!#:h@!#:q-8O!u6$<O1S2=O1S2>O1S2?O1S2@O1S2AO1S2B!we0!|=$2@!ww4A!us4B!#:N42?O3S2C!#:N,`!uz$?!wy%D!u}5KDS2EO3S2F!u}LE!u}%F!wy;!uP$GO1S2H!wy6H!wy2G!wy6G!wy9LbS2IO3S2J!tzLI!tz%J!|;=!wT%KO1S2LO1S2M!|;6L!u<4M!|;4KO3S2N!|;4K!w@%O!uD5N@S2PO3S2Q!uDLP!uD%Q!w@;!u<$RO1S2S!w@6S!w@2R!w@6R!w@9O^S2TO3S2U!tzLT!tz%U!#9v?!{v%VO1S2WO1S2XO1S2Y!#9v8Q19!s'$!#9v?2ZQ1:Q2>!sg-w!|#$V!|q4W!xU4X!vQ4Y!#:0+!vY,9Q2=O3S2[!v\'9!|u'=!x[%\!v_5Q<S2]O3S2^!v_L]!v_%^!x[;!vO$_O1S2`!x[6`!x[2_!x[6_!x[9RZS2aO3S2b!tzLa!tz%b!|u>!xS$cO1S2dO1S2e!|u6d!u<4e!|u4cO3S2f!|u4c!w@%g!uD5T8S2hO3S2i!uDLh!uD%i!w@;!u<$jO1S2k!w@6k!w@2j!w@6j!w@9UVS2lO3S2m!tzLl!tz%m!#MtB!#9u$nO1S2oO1S2pO1S2qO1S2r!#9u5p!wb4q!u^4r!#9u5oO3S2s!#9u3o!wd%t!uh5W4S2uO3S2v!uhLu!uh%v!wd;!uP$wO1S2x!wd6x!wd2w!wd6w!wd9XRS2yO3S2z!tzLy!tz%z!{~>!wT${O1S2|O1S2}!{~6|!u<4}!{~4{O3S2~!{~4{!w@$30!uD5Z0S31O3S32!uDK3!#`P$32!w@;{O1S33O1S34!w@534!w@133!w@533!w@9[NS35O3S36!tzL5!tz%6!#9u@nO1S37O1S38O1S39O1S3:!wH0wQ1;Q37!|0338!wl339!uh4:f!#L>52nO3S3;!#L>22n!wp%<!ut5\lS3=O3S3>!utL=!ut%>!wp:!ud%?O1S3@!wp6@!wp2?!wp6?!wp9^JS3AO3S3B!tzLA!tz%B!|2=!wh%CO1S3DO1S3E!|253D!u<4E!|233CO3S3F!|233C!w@%G!uD5_hS3HO3S3I!uDLH!uD%I!w@;!u<$JO1S3K!w@6K!w@2J!w@6J!w@9aFS3LO3S3M!tzLL!tz%M!#L>C7Q2<O1S3NO1S3OO1S3PO1S3QO1S3RO1S3S!#9:43Q!wj4R!uf4S!#9:43PO3S3T!#9:23P!wl%U!up5bdS3VO3S3W!upLV!up%W!wl;!uP$XO1S3Y!wl6Y!wl2X!wl6X!wl9dBS3ZO3S3[!tzLZ!tz%[!|->!wT$\O1S3]O1S3^!|-6]!u<4^!|-4\O3S3_!|-4\!w@%`!uD5e`S3aO3S3!#DXK3!#DX$3b!w@;!u<$cO1S3d!w@6d!w@2c!w@6c!w@9g>S3eO3S3f!tzLe!tz%f!tz&i271mn01127000P01!s$a!th$!tB+K!tB$!#uH0K!#uH4Q1AQ1>!v80!#rt,@!s'$!#ro8!u\$2S3g!si%!vg/@Q1=!vg,@!}$&1=!vg5KQ14O3S3h!vbD!uF%!vj$O3Q3h!x^2AQ1AO3Q!#vE%KO2!sg<K!v00Q1K!#v@3AQ!#r9'!v0$!uY&O!uY2N!uY6N!uY8SO3S3i!uYL!#qC$3i!te5V!}?0!s%&!#dx$<!#sxB3j!tv$U!uN4V!}n'QQ!#sT2KQ1WO3S3k!u2L!#qS$3k!u25]!vq6]!vq2\!vq6\!vq8bO3S3l!teL!#oI$3l!te5e!#9`4!#r;-!vT&d!u14e!#9`+_Q!#q?2KQ1fO3S3m!toL!#o>$3m!to5j!vV6j!vV2i!vV6i!vV8mO3S3n!teL!#n_$3n!te5p!vV/!vD&o!tw4p!yr'kQ!#pA2KQ1qO3S3o!t[L!#n@$3o!t[5v!vB6v!vB2u!vB6u!vB8zO3S3p!teL!#lZ$3p!te5!#N:0!#o0E!vf&|!uC4!#N^%!vj%xQ!#nd2KQ1~O3S3q!u'L!#lc$3q!u'4!#lK'!tM-!#l9$!vj,22!vj522!vj726O3S3r!teK!#l+%3r!te59!z-528!tw49!z-&24Q!#mf2KQ2:O3S3s!t[L!#ke$3s!t[5B!vB6B!vB2A!vB6A!vB8EO3S3t!teL!#jM$3t!te5H!#4z4!#lg-!vT&G!u14H!#4z'2CQ!#lC2KQ2IO3S3u!toL!#jB$3u!to5M!vV6M!vV2L!vV6L!vV8PO3S3v!teL!#ic$3v!te5S!yr6R!tw4!#Jz%Q2NQ!#kE2KQ2TO3S3w!t[L!#iD$3w!t[5Y!vB6Y!vB2X!vB6X!vB8]O3S3x!teL!#gJ$3x!te5`!vB/!#j4X!vx&_!uU4`f!#j4-2[Q!#ih2KQ2aO3S3y!u?L!#J5%y!u?5e!v~6e!v~2d!v~6d!v~8hO3S3z!teL!#g0$3z!te5k!zB6j!tw4k!zB'fQ!#hj2KQ2lO3S3{!t[L!#fi$3{!t[5r!vB6r!vB2q!vB6q!vB8uO3S3|!teL!#ef$3|!te5x!#565p!vT4w!u14x!#56+sQ!#g\2KQ2yO3S3}!toL!#e[$3}!to5}!vV6}!vV2|!vV6!$'S5KQ!#d|$~!teK!#d|&~!te4!#dl'!vD-3!tw4!#d~$O6Q2~Q!#f^2KQ35O3S40!t[L!#d]$40!t[5:!vB5!#c_$!vB,39!vB539!vB8=O3S41!teL!#cN$41!te5@!yr0!#e|E!vf&?!uC4@!#4|+Q3;Q!#eX2KQ3AO3S42!u'L!#cW$42!u'5E!vj6E!vj2D!vj6D!vj8HO3S43!teL!#bx$4!#SD4!#bh'!vF/J!tw4K!z-&3FQ!#dZ2KQ3LO3S44!t[L!#bY$44!t[5S!vB6S!vB2R!vB6R!vB8VO3S45!teL!#aN$45!te5Y!#4z4!#ch-!vT&X!u14!$#$'Q3TQ!#cD2KQ3ZO3S46!toL!#aC$46!to5^!vV6^!vV2]!vV6]!vV8aO3S47!teL!#=U$47!te5d!yr6c!tw4d!yr'_Q!#bF2KQ3eO3S48!t[L!#`E$48!t[&!#`@zS!t=$!#`@0S!#`@6O!#`@+C!s%/f0Q1M!s'$!#[O?49Q1NQ1=!vS,1!#a%,N!s'$!#a%?4:!tR%f!#fn/MQ1<O3S4!#t8'M!#Sl&<f0O6S4!#5^1S!#a1$4=!wND!v7%!#a1&4=!y'2O!#a1%!uD'!tm&!$V\/NQ1@!zj,N!#fY%!$Uf'!te1KO3S4>!teL!#b/$4>!te5OO!#bp'SO2!sg<S!x`0Q1S!#bp3OQ!$S>0!uY&V!uY2U!uY6U!uY8WO3S4?!uYL!#`d$4?!te5!$Ri/!yp&\!tw4]!yA4[O3S4@!yA4[!yA%A!u#4bO3S4B!u#L!#`~$4B!u#5e!vf6e!vf2d!vf6d!vf8fO3S4C!teL!#`t$4C!te5j!~/9f0Q1;!$VQB4D!v`$h!wO4i!u`4jf!#c<=S!#aU$4E!uFL!#aU$4E!uF5p!w,6p!w,2o!w,6o!w,8qO3S4F!teL!#a_$4F!te5v!zm6u!tw4v!zm4tO3S4G!zm4t!zm%H!u#4zO3S4I!u#L!#ay$4I!u#5}!vf6}!vf2|!vf6|!vf8~O3S4J!teL!#a[$4!$F'2OQ!$O$1!#c`3!zP%21!w23!$OL-!uC%!$OL&O!#c`9S!#ay$4K!u'K!#ay%4K!u'59!vj5!$No0N!$No/!vj'!$No6S!#b'$4L!teL!#b'$4L!te5B!zR5!$Ms-!tw&B!zR32@O3S4M!zR32@!zR%N!u#4EO3S4O!u#L!#bE$4O!u#5H!vf6H!vf2G!vf6G!vf8IO3S4P!teL!#b;$4P!te5!$M?/!z@&K!vx4L!u14Mf!#d+=S!#bE$4Q!toL!#bE$4Q!to5S!vV6S!vV2R!vV6R!vV8TO3S4R!teL!#bO$4R!te5Y!z>6X!tw4Y!z>4WO3S4S!z>4W!z>%T!u#4]O3S4U!u#L!#bi$4U!u#5`!vf6`!vf2_!vf6_!vf8aO3S4V!teL!#K`%V!te5!#y@/!#dPF!zb&c!wD4d!uU4!#yd'O!#dP9S!#bi$4W!u?L!#bi$4W!u?5k!v~6k!v~2j!v~6j!v~8lO3S4X!teL!#bs$4X!te5r!zf6q!tw4r!zf4pO3S4Y!zf4p!zf%Z!u#4uO3S4[!u#L!#c5$4[!u#5x!vf6x!vf2w!vf6w!vf8yO3S4\!teL!#c'$4\!te5}!#5~5{!vx4|!u14!#yz'!#dt6S!#c5$4]!toK!#c5%4]!to4!$H{0!tK%!$H{0N!$H{/!vV'!$H{6S!#c?%^!teL!#c?%^!te5:!z>5!$H2-!tw&:!z>338O3S4_!z>338!z>%`!u#4=O3S4a!u#L!#cY%a!u#5@!vf6@!vf2?!vf6?!vf8AO3S4b!teL!#c;%b!te5!$GT0!#e@3!zP%3C!w24D!uC4Ef!#e@?S!#cY%c!u'L!#cY%c!u'5K!vj6K!vj2J!vj6J!vj8LO3S4d!teL!#cc%d!te5S!zR6R!tw4S!zR4QO3S4e!zR4Q!zR%f!u#4VO3S4g!u#L!#c}%g!u#5Y!vf6Y!vf2X!vf6X!vf8ZO3S4h!teL!#cs%h!te5^!#5j43\!vx4]!u14^f!#ed=S!#c}%i!toL!#?C%i!to5d!vV6d!vV2c!vV6c!vV8eO3S4j!teL!#d/%j!te&!#d/zW!t=$!#d/0W!#d/6V!$EI=U!s'$!#cF@k!si%!v]/U!$EI/U!#U7&!$EI5W!#c>%!$>{D!uF%!#c>'!$>{2V!#c>+C!s%/!#[<$M!#fECm!tv$@!y,-!uN%A!~L&4;Q!#eJ2W!#cc%n!u2L!#cc%n!u25!$Fa/!tI&O!vq2N!vq6N!vq8SO3S4o!teL!#da$4o!te5VO!#eJ'WO2!sg<W!y{0Q1W!#eJ3V!$EI1!uY&]!uY2\!uY6\!uY8bO3S4p!uYL!#cI%p!te5!#K//!xu&d!tw4!$ni&4@Q!#d~2W!#c?%q!t[L!#c?%q!t[5j!vB6j!vB2i!vB6i!vB8mO3S4r!teL!#b^%r!te5p!#7w4!#dO/!vT%o!u14pf!#dO=W!#bh%s!toL!#bh%s!to5v!vV6v!vV2u!vV6u!vV8zO3S4t!teL!#bN%t!te5}!yr6|!tw4!$l]&4GQ!#d'2W!#bD%u!t[L!#bD%!$>,2V!$Dy1!tI%!$Dy0U!$Dy/!vB'!$Dy6W!#a~%v!teK!#a~&v!te5!$Dy/!#d'G!vf$!$EE-!uC&!$EE%O!#d'9W!#bD%w!u'L!#bD%w!u'5B!vj6B!vj2A!vj6A!vj8EO3S4x!teL!#b&%x!te5H!z-5!$E7-!tw&!$E7%Q4MQ!#c_2W!#ax%y!t[L!#ax%y!t[5M!vB6M!vB2L!vB6L!vB8PO3S4z!teL!#an%z!te5S!#4z4!#c_/!vT%R!u14!$iC+!#c_5W!#ax%{!toL!#ax%{!to5Y!vV6Y!vV2X!vV6X!vV8]O3S4|!teL!#a^%|!te5`!yr6_!tw4!$Dk%Q4SQ!#c;2W!#aT%}!t[L!#I7%}!t[5e!vB6e!vB2d!vB6d!vB8hO3S4~!teL!#`z%~!te5!$De/!#c;Y!vx%j!uU4kf!#c;AW!#aT$50!u?L!#aT$50!u?5r!v~6r!v~2q!v~6q!v~8uO3S51!teL!#a:$51!te5x!zB6w!tw4!$E7%Q4YQ!#bo2W!#a0$52!t[L!#a0$52!t[5}!vB6}!vB2|!vB6!#yC5W!#`~$53!teK!#`~%5!#H54!$E50!#bo5!vT$3!u14!$EG&!#bo8W!#a0$54!toL!#a0$54!to5:!vV5!$EI0U!$EI/!vV'!$EI6W!#`n$55!teL!#`n$55!te5@!yr5!$D}-!tw&!$D}%Q4_Q!#bK2W!#`d$56!t[L!#`d$56!t[5E!vB6E!vB2D!vB6D!vB8HO3S57!teL!#`F$57!te5!$Dy/!#bKG!vf%J!uC4Kf!#bK?W!#`d$58!u'L!#`d$58!u'5S!vj6S!vj2R!vj6R!vj8VO3S59!teL!#`J$59!te5Y!z-6X!tw4!#xw&4eQ!#b#2W!#`@$5:!t[L!#`@$5:!t[5^!vB6^!vB2]!vB6]!vB8aO3S5;!teL!#=}$5;!te5d!#4z4!#b#/!vT%c!u14df!#b#=W!#`@$5<!toL!#`@$5<!to&!#`@zb!t=$!#`@0b!#`@6]!$EI=Z!s'$!#^&?5=Q1[Q1<!sg9[!s'$!sgA>Q1\!$F2;\!s'$!#aj?5?!u;%!wm+!y|&ZQ1;O3S5!$?q'Z!$6@&;f0O6S5!#Yq1b!#at$5!$?qD!vz%!#at&5!$?q2]!$F41!to&!$F4/\!$F4/\!th'!$F45b!#aO$5C!teL!#aO$5C!te5!%tE/!w?&N!tw4!%sn1[!%sn$5D!t|'[!t|'!%sn$5E!u#4SO3S5F!u#L!#ai$5F!u#5V!vf6V!vf2U!vf6U!vf8WO3S5G!teL!#bg$5G!te5]O!#cP'bO2!sg<b!}30Q1b!#cP3]!$F41!uY&e!uY2d!uY6d!uY8fO3S5H!uYL!#as$5H!te5j!yA6i!tw4j!yA4hO3S5I!yA4!%p&$5J!u#4mO3S5K!u#L!#b5$5K!u#5p!vf6p!vf2o!vf6o!vf8qO3S5L!teL!#b'$5L!te5!$Em/!#6'%t!vx4u!u14v!#4}5sO3S5M!#4}3s!vz%N!u;4zO3S5O!u;L!#bY$5O!u;5}!vz6}!vz2|!vz6|!vz8~O3S5P!teL!#bc$5!$>U2]!$F%1!vh%!$E]-!tw%!%n'2[!%n'$5Q!zb3!%n'%5!%5?1b!#b}$5S!u#K!#b}%5S!u#59!vf5!$E}0\!$E}/!vf'!$E}6b!#b_$5T!teL!#b_$5T!te5!%m+0!#=U,Y!s'$!#=U@UQ1ZQ2?!{K3!%$+-!wa&A!ur4!%mm'!ux,YQ2>O3S5V!u{'Y!#RI&>!we%W!u~4EO3S5X!u~L!#cx$5X!u~5H!we6H!we2G!we6G!we8IO3S5Y!teL!#d&$5Y!te5M!{M6L!tw4M!{M4KO3S5Z!{M4!%m=$5[!u#4PO3S5\!u#L!#dD$5\!u#5S!vf6S!vf2R!vf6R!vf8TO3S5]!teL!#d:$5]!te5Y!#714!%$R-!vx&X!u14Y!#7142VO3S5^!#7122V!vz%_!u;4]O3S5`!u;L!#dh$5`!u;5`!vz6`!vz2_!vz6_!vz8aO3S5a!teL!#Ms%a!te5e!zb6d!tw4e!zb4cO3S5b!zb4!%k&$5c!u#4hO3S5d!u#L!#e4$5d!u#5k!vf6k!vf2j!vf6j!vf8lO3S5e!teL!#dZ%e!te5r!#718f0Q19!%t?B5fQ1YQ2n!wO-!#7C$o!{]4p!ws4q!v+4!%k;'O!#gJ9b!#ec%g!unL!#ec%g!un5x!wU6x!wU2w!wU6w!wU8yO3S5h!teL!#em%h!te5}!{=6|!tw4}!{=4{O3S5i!{=4!%jA$5j!u#3!#f/$k!u#K!#f/&!%Ma2]!$H/1!tm%!$H/0\!$H//!vf'!$H/6b!#e}%l!teL!#e}%l!te5:!#6y4!%&O-!vx%!$HA-!u1&:!#6y437O3S5m!#6y237!vz%n!u;4=O3S5o!u;L!#fS%o!u;5@!vz6@!vz2?!vz6?!vz8AO3S5p!teL!#f]%p!te5E!zb5!$Gw-!tw&!%hq1[!%hq$5q!zb3!%hq%5r!u#4HO3S5s!u#L!#fw%s!u#5K!vf6K!vf2J!vf6J!vf8LO3S5t!teL!#fY%t!te5!#}b/!#68$3P!zt4Q!w24R!uC4!#}t'!uI,YQ3OO3S5u!#FU23O!w6%v!uO4VO3S5w!uOL!#gC%w!uO5Y!w66Y!w62X!w66X!w68ZO3S5x!teL!#gM%x!te5^!zv6]!tw4^!zv4\O3S5y!zv4!%ga$5z!u#4aO3S5{!u#L!#@r%{!u#5d!vf6d!vf2c!vf6c!vf8eO3S5|!teL!#g]%!$&&&!#g]zf!t=$!#g]0f!#g]6e!$Hw=d!s'$!#f3@}!si%!v]/d!$Hw/d!$;]&!$Hw5f!#f%%!$&ED!uF%!#f%'!$&E2e!$Hw1!#iD>f0!sB$!#iD@60!u0$!$I1,!u`&!$I1%O6Q5@Q!#hI2f!#fb$61!uFL!#fb$61!uF5!$I3/!tK&O!w,2N!w,6N!w,8SO3S62!teL!#fH$62!te5!%hn/!vD&U!tw4!%h?&5DQ!#g}2f!#f>$63!t[L!#f>$63!t[5]!vB6]!vB2\!vB6\!vB8bO3S64!teL!#g<$64!te5eO!#g}'fO2!sg<f!}S0Q1fO!uY6j!uY6j!uY2i!uY6i!uY8mO3S65!uYL!#e|$65!te5p!xu6o!tw4!%gB&5IQ!#gY2f!#er$66!t[L!#er$66!t[5v!vB6v!vB2u!vB6u!vB8zO3S67!teL!#eD$67!te5}!#4@5t!vT4|!u14!$l4+5MQ!#g52f!#eN$68!toL!#eN$6!$%;2e!$I31!tK%!$I30d!$I3/!vV'!$I36f!#e4$69!teK!#e4%69!te59!yr5!$Hg-!tw&!%g-&5QQ!#fi2f!#e&$6:!t[L!#e&$6:!t[5B!vB6B!vB2A!vB6A!vB8EO3S6;!teL!#ci$6;!te5!$Hc/!#f:F!vf&G!uC4!%g@'O6Q5VQ!#en2f!#d/$6<!u'L!#d/$6<!u'5M!vj6M!vj2L!vj6L!vj8PO3S6=!teL!#cm$6=!te5S!z-6R!tw4!$kh&5ZQ!#eJ2f!#cc$6>!t[L!#cc$6>!t[5Y!vB6Y!vB2X!vB6X!vB8]O3S6?!teL!#c5$6?!te5`!#4z4!#eJ-!vT&_!u14!%fv'Q5^Q!#d~2f!#c?$6@!toL!#IK$6@!to5e!vV6e!vV2d!vV6d!vV8hO3S6A!teL!#b}$6A!te5k!yr6j!tw4!%fr&5bQ!#dZ2f!#bs$6B!t[L!#bs$6B!t[5r!vB6r!vB2q!vB6q!vB8uO3S6C!teL!#aj$6C!te5!$HO/!#d'X!vx&w!uU4!%g>'O!#d'9f!#bD$6D!u?L!#bD$6D!u?5}!v~6}!v~2|!v~6!#|M5f!#b&$6E!teK!#b&%6!%Hw2e!$I31!vH%3!tw4!%gB'5iQ!#c_2f!#ax$6F!t[L!#ax$6F!t[5:!vB5!$Hw0d!$Hw/!vB'!$Hw6f!#aJ$6G!teL!#aJ$6G!te5@!#564!#c_-!vT&?!u14!%g0'Q5mQ!#c;2f!#aT$6H!toL!#aT$6H!to5E!vV6E!vV2D!vV6D!vV8HO3S6I!teL!#a:$6I!te5K!yr6J!tw4!%g-&5qQ!#bo2f!#a0$6J!t[L!#a0$6J!t[5S!vB6S!vB2R!vB6R!vB8VO3S6K!teL!#`F$6K!te5!#zN0!#boE!vf&X!uC4!&gB,Q5uQ!#bK2f!#`d$6L!u'L!#`d$6L!u'5^!vj6^!vj2]!vj6]!vj8aO3S6M!teL!#=}%M!te5d!z-6c!tw4!%gB&5yQ!#b#2f!#`@$6N!t[L!#`@$6N!t[&!#`@zm!t=$!#`@0m!#`@6j!$Hw=h!s'$!#]p@OQ1i!$H6;i!s'$!#a%?6P!tR%f!#fO/h!%gB$6!$6M'h!#Sl&!%gB$6!#Nb1m!#a1$6!$6MD!v7%!#a1&6!$6M2j!$H41!tm&!$H4/i!$H4/i!#fO%!$H46m!#`P%T!teL!#`P%T!te5!'=S9f0Q1Z!$MeB6U!v`$M!{S-!w~%N!u`4Of!#bp=m!#a1%V!uFL!#a1%V!uF5V!w,6V!w,2U!w,6U!w,8WO3S6W!teL!#a;%W!te5!%hn/!vD&\!tw4]!zm4[O3S6X!zm4!%hn$6Y!u#4bO3S6Z!u#L!#aU%Z!u#5e!vf6e!vf2d!vf6d!vf8fO3S6[!teL!#bS$6[!te5jO!#c<'mO2!sg<m!#4O/Q1m!#c<3j!$HS1!uY&p!uY2o!uY6o!uY8qO3S6\!uYL!#a_%\!te5v!yA6u!tw4v!yA4tO3S6]!yA4!%gB$6^!u#4zO3S6_!u#L!#ay%_!u#5}!vf6}!vf2|!vf6|!vf8~O3S6`!teL!#ao%!$9s2j!$H?1!#4Y$!%&'-!vx%!$HQ-!u1%!%g0+!#c`6m!#ay%a!toK!#ay&a!to59!vV5!$H/0i!$H//!vV'!$H/6m!#b'%b!teL!#b'%b!te5B!z>5!$G4-!tw&!%g-1h!%g-$6c!z>3!%g-%6d!u#4EO3S6e!u#L!#bE%e!u#5H!vf6H!vf2G!vf6G!vf8IO3S6f!teL!#b#%f!te5!$G00!#d+3!zP&K!w24L!uC4!%g@'!#d+8m!#bE%g!u'L!#bE%g!u'5S!vj6S!vj2R!vj6R!vj8TO3S6h!teL!#bO%h!te5Y!zR6X!tw4Y!zR4WO3S6i!zR4!%gB$6j!u#4]O3S6k!u#L!#bi%k!u#5`!vf6`!vf2_!vf6_!vf8aO3S6l!teL!#K`%l!te5e!#5j5c!vx4d!u14!&a\+!#dP5m!#bi%m!toL!#bi%m!to5k!vV6k!vV2j!vV6j!vV8lO3S6n!teL!#bs%n!te5r!z>6q!tw4r!z>4pO3S6o!z>4!%fr$6p!u#4uO3S6q!u#L!#c5%q!u#5x!vf6x!vf2w!vf6w!vf8yO3S6r!teL!#b[%r!te5!#yd0!#dtE!zb&{!wD4|!uU4!&b:,!#dt8m!#c5%s!u?K!#c5&!$>U2j!$F91!tO%!$F90i!$F9/!v~'!$F96m!#c?%t!teL!#c?%t!te5:!zf5!$F#-!tw&!%gB1h!%gB$6u!zf3!%gB%6v!u#4=O3S6w!u#L!#cY%w!u#5@!vf6@!vf2?!vf6?!vf8AO3S6x!teL!#cO%x!te5E!#5~4!%'c-!vx&D!u14!%g0'!#e@6m!#cY%y!toL!#cY%y!to5K!vV6K!vV2J!vV6J!vV8LO3S6z!teL!#cc%z!te5S!z>6R!tw4S!z>4QO3S6{!z>4!%g-$6|!u#4VO3S6}!u#L!#c}%}!u#5Y!vf6Y!vf2X!vf6X!vf8ZO3S6~!teL!#c_%~!te5!$EE0!#ed3!zP&\!w24]!uC4!%g@'!#ed8m!#c}$70!u'L!#?C$70!u'5d!vj6d!vj2c!vj6c!vj8eO3S71!teL!#d/$7!$?J&!#d/zq!t=$!#d/0q!#d/6p!$EI=o!s'$!#cF?7!si&!v]/o!$EI/o!#U7&!$EI5q!#c>$7!$?eD!uF%!#c>&7!#Xt2p!%gB?h!#fEB74!tv$!$E7,!uN&!%gB&6QQ!#eJ2q!#cc$75!u2L!#cc$75!u25!$E5/!tI&O!vq2N!vq6N!vq8SO3S76!teL!#c&$76!te5V!#9T4!#ds-!vT&U!u14Vf!#ds=q!#c4$77!toL!#c4$77!to5]!vV6]!vV2\!vV6\!vV8bO3S78!teL!#br$78!te5!#L+/!vD&d!tw4!$k~&6XQ!#dO2q!#bh$79!t[L!#bh$79!t[5j!vB6j!vB2i!vB6i!vB8mO3S7:!teL!#cf$7:!te5pO!#dO'qO2!sg<q!#4o/Q1qO!~Y6v!uY6v!uY2u!uY6u!uY8zO3S7;!uYL!#bN$7;!te5}!xu6|!tw4!$i^&6]Q!#d'2q!#bD$7<!t[L!#bD$7!$>,2p!$E51!tI%!$E50o!$E5/!vB'!$E56q!#b:$7=!teK!#b:%7=!te59!#3i4!#d'-!vT%!$EG-!u1&!%g0'!#d'6q!#bD$7>!toL!#bD$7>!to5B!vV6B!vV2A!vV6A!vV8EO3S7?!teL!#b&$7?!te5H!yr5!$D}-!tw&!%g-&6cQ!#c_2q!#ax$7@!t[L!#ax$7@!t[5M!vB6M!vB2L!vB6L!vB8PO3S7A!teL!#aZ$7A!te5!$hJ5!#c_@!vf&R!uC4!$hJ-!#c_5q!#ax$7B!u'L!#ax$7B!u'5Y!vj6Y!vj2X!vj6X!vj8]O3S7C!teL!#a^$7C!te5`!z-6_!tw4!%gB&6iQ!#c;2q!#aT$7D!t[L!#I7%D!t[5e!vB6e!vB2d!vB6d!vB8hO3S7E!teL!#aJ$7E!te5k!#4z5c!vT4j!u14!%fv'!#c;6q!#aT$7F!toL!#aT$7F!to5r!vV6r!vV2q!vV6q!vV8uO3S7G!teL!#a:$7G!te5x!yr6w!tw4!%fr&6oQ!#bo2q!#a0$7H!t[L!#a0$7H!t[5}!vB6}!vB2|!vB6!#xs5q!#`V$7I!teK!#`V%7!$=q2p!$De1!#boX!vx%3!uU4!%g>+O!#bo9q!#a0$7J!u?L!#a0$7J!u?5:!v~5!$EI0o!$EI/!v~'!$EI6q!#`n$7K!teL!#`n$7K!te5@!zB5!$E7-!tw&!%gB&6uQ!#bK2q!#`d$7L!t[L!#`d$7L!t[5E!vB6E!vB2D!vB6D!vB8HO3S7M!teL!#`Z$7M!te5K!#564!#bK-!vT&J!u14!%g0'!#bK6q!#`d$7N!toL!#`d$7N!to5S!vV6S!vV2R!vV6R!vV8VO3S7O!teL!#`J$7O!te5Y!yr6X!tw4!#xc&6{Q!#b#2q!#`@$7P!t[L!#`@$7P!t[5^!vB6^!vB2]!vB6]!vB8aO3S7Q!teL!#=i%Q!te5!$Dy/!#b#F!vf&c!uC4!%g@'!#b#8q!#`@%R!u'L!#`@%!&fH&!#`@zz!t=$!#`@0z!#`@6v!$EI;f0Q1Y!%P&B7SQ1sQ1;!sg7Q1s!s'$!sgATQ1t!%h';t!s'$!sgAUQ1u!$Fs;u!s'$!#bS@V!u|%!xX-!z{&YQ1:O3S7W!z~'!%20&1:f0O6S7X!x|1z!#b_%!%OxD!we%!#b_'!%Ox2v!$Fw1!tq&!$Fw/u!$Fw/u!$Fw=z!#b:%Z!teL!#b:%Z!te5!$Fw/!wA&N!tw4!%h,1t!%h,$7!+:A't!t|'!%h,$7\!u#4SO3S7]!u#L!#bT%]!u#5V!vf6V!vf2U!vf6U!vf8WO3S7^!teL!#bJ%^!te5!$FX/!{j&[!vx4\!u14!+[\3s!+[\$7!&c%'s!zb'!+[+$7`!u;4bO3S7a!u;L!#bx%a!u;5e!vz6e!vz2d!vz6d!vz8fO3S7b!teL!#c&%b!te5j!zb6i!tw4j!zb4hO3S7c!zb4!%iN$7d!u#4mO3S7e!u#L!#cD%e!u#5p!vf6p!vf2o!vf6o!vf8qO3S7f!teL!#dB$7f!te5vO!#e''zO2!sg<z!#9Z/Q1z!#e'3v!$Fl1!uY&}!uY2|!uY6|!uY8~O3S7g!uYL!#cN%!$=O2v!$Fl1!yA%!$FZ-!tw%!%h,2t!%h,$7h!yA3!%h,%7i!u#3!#ch$j!u#K!#ch&j!u#59!vf5!$F|0u!$F|/!vf'!$F|6z!#c^%k!teL!#c^%k!te5B!#4}4!%$0-!vx&A!u14!+V33s!+V3$7l!#4}2!+V3%7m!u;4EO3S7n!u;L!#d4%n!u;5H!vz6H!vz2G!vz6G!vz8IO3S7o!teL!#d>%o!te5M!zb6L!tw4M!zb4KO3S7p!zb4!%gB$7q!u#4PO3S7r!u#L!#dX%r!u#5S!vf6S!vf2R!vf6R!vf8TO3S7s!teL!#d:%s!te5!#MO0S!z&$V!zt4W!w24X!uC4!$kr/!#f?4z!#dX%t!u'L!#dX%t!u'5`!vj6`!vj2_!vj6_!vj8aO3S7u!teL!#Mw%u!te5e!zR6d!tw4e!zR4cO3S7v!zR4!%g2$7w!u#4hO3S7x!u#L!#d|%x!u#5k!vf6k!vf2j!vf6j!vf8lO3S7y!teL!#dr%y!te5r!#665p!vx4q!u14r!#665oO3S7z!#663!+RL$7{!u;4uO3S7|!u;L!#eH%|!u;5x!vz6x!vz2w!vz6w!vz8yO3S7}!teL!#eR%}!te5}!zb6|!tw4}!zb4{O3S7~!zb4!%fW$8!'j:1z!#el$81!u#K!#el%8!%O=2v!$GD1!tm%!$GD0u!$GD/!vf'!$GD6z!#e:$82!teL!#e:$82!te5!%fW0!#gS3!#6H$!&He-!{-%!%&B-!wD%!$Gz-!uU&!+QJ,!#gS8z!#el$83!u?L!#el$8!#EZ4!$G\0!tO&@!v~2?!v~6?!v~8AO3S84!teL!#ev$84!te5E!zf5!$GJ-!tw&!%f[1t!%f[$85!zf3!%f[%8!u#5HO3S87!u#L!#f8$87!u#5K!vf6K!vf2J!vf6J!vf8LO3S88!teL!#f-$88!te5S!#6J4!%&X-!vx&R!u14S!#6J43PO3S89!#6J2!+O\%8:!u;4VO3S8;!u;L!#f\$8;!u;5Y!vz6Y!vz2X!vz6X!vz8ZO3S8<!teL!#ff$8<!te5^!zb6]!tw4^!zb4\O3S8=!zb4!%fG$8>!u#4aO3S8?!u#L!#@/$8?!u#5d!vf6d!vf2c!vf6c!vf8eO3S8@!teL!#fb$8!$-Z&!#fbz~!t=$!#fb0~!#fb6}!$G|=|!s'$!#dO?8A!si%!v]/|!$G|/|!#\b&!$G|5~!#dC$8!$-MD!uF%!#dC&8!$-M2}!$G|1!#hI4!#gr>f0!sB$!#gr@8!uB%!$HH,!ur&!%fY'O6Q7WQ!#fw2~!#e8$8D!uZL!#e8$8D!uZ5!$HL/!tM&O!wA2N!wA6N!wA8SO3S8E!teL!#dv$8E!te5!$HL/!vF&U!tw4!%f[&7[Q!#fS2~!#dl$8F!t[L!#dl$8F!t[5]!vB6]!vB2\!vB6\!vB8bO3S8G!teL!#d>$8G!te5e!#9x4!#fS-!vT&d!u14!$m>+7_Q!#f/2~!#dH$8H!toL!#dH$8H!to5j!vV6j!vV2i!vV6i!vV8mO3S8I!teL!#d-$8I!te5p!yr6o!tw4!%gX&7cQ!#ec2~!#c|$8J!t[L!#c|$8J!t[5v!vB6v!vB2u!vB6u!vB8zO3S8K!teL!#dz$8K!te5}O!#ec'~O2!sg<~!#8[/Q1~!#ec3}!$HL1!uY%!$HL0|!$HL/!uY'!$HL6~!#cb$8L!uYK!#cb%8L!te59!xu5!$H:-!tw&!%f[&7hQ!#e?2~!#cX$8M!t[L!#cX$8M!t[5B!vB6B!vB2A!vB6A!vB8EO3S8N!teL!#c&$8N!te5H!#3i4!#e?-!vT&G!u14!+Nc+7lQ!#ds2~!#c4$8O!toL!#c4$8O!to5M!vV6M!vV2L!vV6L!vV8PO3S8P!teL!#br$8P!te5S!yr6R!tw4!$k%&7pQ!#dO2~!#bh$8Q!t[L!#bh$8Q!t[5Y!vB6Y!vB2X!vB6X!vB8]O3S8R!teL!#bJ$8R!te5!$G|0!#dOE!vf&_!uC4!+NQ,!#dO6~!#bh$8S!u'L!#I_%S!u'5e!vj6e!vj2d!vj6d!vj8hO3S8T!teL!#bN$8T!te5k!z-6j!tw4!%f[&7vQ!#d'2~!#bD$8U!t[L!#bD$8U!t[5r!vB6r!vB2q!vB6q!vB8uO3S8V!teL!#an$8V!te5x!#4z5p!vT4w!u14!+NO+7zQ!#c_2~!#ax$8W!toL!#ax$8W!to5}!vV6}!vV2|!vV6!#zS5~!#a^%X!teK!#a^&!&\r2}!$HL1!vD%3!tw4!%f3'7~Q!#c;2~!#aT%Y!t[L!#aT%Y!t[5:!vB5!$Gh0|!$Gh/!vB'!$Gh6~!#`z%Z!teL!#`z%Z!te5!%f30!#c;W!vx&?!uU4!%fW'O!#c;9~!#aT%[!u?L!#aT%[!u?5E!v~6E!v~2D!v~6D!v~8HO3S8\!teL!#a:%\!te5K!zB6J!tw4!%f[&85Q8!t[5LO3S8]!t[L!#a0%]!t[5S!vB6S!vB2R!vB6R!vB8VO3S8^!teL!#`Z%^!te5Y!#564!#bo-!vT&X!u14!&b'+89Q!#bK2~!#`d%_!toL!#`d%_!to5^!vV6^!vV2]!vV6]!vV8aO3S8`!teL!#=i%`!te5d!yr6c!tw4!%fG&8=Q!#b#2~!#`@%a!t[L!#`@%!$:B&!#`@y26!t=$!#`@/26!#`@523!%fG<21!s'$!#]^@bQ22!$FR:22!s'$!#a%@c!tR%f!#fO-21!%fG$8d!y$&21!#R[&!%fG$8e!wN026!#a1%!$9CC!v7&!#a1'!$9C123!$FN1!tm&!$FN-22!$FN-22!#fO%!$FN526!#`<%g!teL!#`<%g!te5!$FN0!$L;=f0!sB$!$L;@8!$sv$!%$d,!x8&N!ur4!%fY'!#bp726!#a1%i!uZL!#a1%i!uZ5V!wA6V!wA2U!wA6U!wA8WO3S8j!teL!#a;%j!te5!$G%/!vF&\!tw4]!{%4[O3S8k!{%4!%f[$8l!u#4bO3S8m!u#L!#aU%m!u#5e!vf6e!vf2d!vf6d!vf8fO3S8n!teL!#aK%n!te5!$Fm/!z@&h!vx4i!u14!+Ot+!#c<426!#aU%o!toL!#aU%o!to5p!vV6p!vV2o!vV6o!vV8qO3S8p!teL!#a_%p!te5v!z>6u!tw4v!z>4tO3S8q!z>4!%gX$8r!u#4zO3S8s!u#L!#ay%s!u#5}!vf6}!vf2|!vf6|!vf8~O3S8t!teL!#bw$8t!te4!#bl$?!s}%O2!sg;!#an%!tN+26!#c`223!$F]1!uY%!$F]/22!$F]-!uY+!$F]526!#b'%u!uYK!#b'&u!te5B!yA5!$FK-!tw&B!yA32@O3S8v!yA3!%f[%8w!u#4EO3S8x!u#L!#bE%x!u#5H!vf6H!vf2G!vf6G!vf8IO3S8y!teL!#b;%y!te5M!#4Y4!%%h-!vx&L!u14!+Nc+!#d+426!#bE%z!toL!#bE%z!to5S!vV6S!vV2R!vV6R!vV8TO3S8{!teL!#bO%{!te5Y!z>6X!tw4Y!z>4WO3S8|!z>4!%fG$8}!u#4]O3S8~!u#L!#bi%~!u#5`!vf6`!vf2_!vf6_!vf8aO3S90!teL!#K`$90!te5!#x/0!#dP3!zP&c!w24d!uC4!#xA'!#dP726!#bi$91!u'L!#bi$91!u'5k!vj6k!vj2j!vj6j!vj8lO3S92!teL!#bs$92!te5r!zR6q!tw4r!zR4pO3S93!zR4!%f[$94!u#4uO3S95!u#L!#c5$95!u#5x!vf6x!vf2w!vf6w!vf8yO3S96!teL!#c'$96!te5}!#5j5{!vx4|!u14!&aA+!#dt426!#c5$97!toK!#c5%97!to4!$Em0!tK%!$Em/22!$Em-!vV+!$Em526!#c?$98!teL!#c?$98!te5:!z>5!$E7-!tw&:!z>338O3S99!z>3!%f3%9:!u#4=O3S9;!u#L!#cY$9;!u#5@!vf6@!vf2?!vf6?!vf8AO3S9<!teL!#c#$9<!te5!',20!#e@E!zb%!%'2-!wD&D!uU4!+Na,!#e@726!#cY$9=!u?L!#cY$9=!u?5K!v~6K!v~2J!v~6J!v~8LO3S9>!teL!#cc$9>!te5S!zf6R!tw4S!zf4QO3S9?!zf4!%f[$9@!u#4VO3S9A!u#L!#c}$9A!u#5Y!vf6Y!vf2X!vf6X!vf8ZO3S9B!teL!#cs$9B!te5^!#5~4!%'H-!vx&]!u14!+Nc+!#ed426!#c}$9C!toL!#?C%C!to5d!vV6d!vV2c!vV6c!vV8eO3S9D!teL!#d/$9!$?6&!#d/z:!t=$!#d/0:!#d/69!$EI<28!s'$!#cF?9E!si%!v]/8!$EI-28!#S~&!$EI42:!#c>$9!$?QC!uF&!#c>&9!$?Q129!%fG>21!#fEB9G!tv$!$D},!uN&!%fG&8dQ!#eJ2:!#cc$9H!u2L!#cc$9H!u25!$Dy/!tI&O!vq2N!vq6N!vq8SO3S9I!teL!#bn$9I!te5!$Dy/!#eJ4!#ds4!vf&U!uC4!%fY'!#ds8:!#c4$9J!u'L!#c4$9J!u'5]!vj6]!vj2\!vj6\!vj8bO3S9K!teL!#br$9K!te5!#L@/!vF&d!tw4!$kO&8kQ!#dO2:!#bh$9L!t[L!#bh$9L!t[5j!vB6j!vB2i!vB6i!vB8mO3S9M!teL!#b^$9M!te5p!#904!#dO-!vT&o!u14!+Ot+!#dO5:!#bh$9N!toL!#bh$9N!to5v!vV6v!vV2u!vV6u!vV8zO3S9O!teL!#bN$9O!te5}!yr6|!tw4!$j_&8qQ!#d'2:!#bD$9P!t[L!#bD$9P!t[4!$F20!tI%!$F2/28!$F2-!vB+!$F252:Q26O3S9Q!teK2!#cB$9Q!te59O!#d'':O2!sg<:!#;w/Q2:!#d'39!$EI1!uY&B!uY2A!uY6A!uY8EO3S9R!uYL!#b&$9R!te5H!xu5!$E7-!tw&!%f[&8vQ!#c_2:!#ax$9S!t[L!#ax$9S!t[5M!vB6M!vB2L!vB6L!vB8PO3S9T!teL!#an$9T!te5S!#3i4!#c_-!vT&R!u14!$hJ+!#c_5:!#ax$9U!toL!#ax$9U!to5Y!vV6Y!vV2X!vV6X!vV8]O3S9V!teL!#a^$9V!te5`!yr6_!tw4!%fG&8|Q!#c;2:!#aT%W!t[L!#I7%W!t[5e!vB6e!vB2d!vB6d!vB8hO3S9X!teL!#a6%X!te5!$Dy/!#c;F!vf&j!uC4!+NQ,!#c;6:!#aT%Y!u'L!#aT%Y!u'5r!vj6r!vj2q!vj6q!vj8uO3S9Z!teL!#a:%Z!te5x!z-6w!tw4!%f[&93Q!#bo2:!#a0%[!t[L!#a0%[!t[5}!vB6}!vB2|!vB6!#wv5:!#`~%\!teK!#`~&\!te4!$E51!#bo3!vT%3!u14!+NO,!#bo5:!#a0%]!toL!#a0%]!to5:!vV5!$EI/28!$EI-!vV+!$EI52:!#`n%^!teL!#`n%^!te5@!yr5!$Dk-!tw&!%f3&99Q!#bK2:!#`d%_!t[L!#`d%_!t[5E!vB6E!vB2D!vB6D!vB8HO3S9`!teL!#`2%`!te5!$De/!#bKX!vx&J!uU4!+Na,!#bK8:!#`d%a!u?L!#`d%a!u?5S!v~6S!v~2R!v~6R!v~8VO3S9b!teL!#`J%b!te5Y!zB6X!tw4!#xw&9?Q!#b#2:!#`@%c!t[L!#`@%c!t[5^!vB6^!vB2]!vB6]!vB8aO3S9d!teL!#=}%d!te5d!#564!#b#-!vT&c!u14!%fI'!#b#6:!#`@%e!toL!#`@%!%T}&!#`@zE!t=$!#`@0E!#`@6B!$EI=?!s'$!#^&@fQ2@!%e^:2@!s'$!sgAgQ2A!$F2;A!s'$!#aj@h!u;%!wm+!y|&?!+Nc$9!&h_&2?!$5/&!+Nc$9!&+J02E!#at%!%R6C!vz&!#at'!%R612B!$F41!to&!$F4/A!$F4/A!th'!$F45E!#aO%l!teL!#aO%l!te5!$F4/!w?&N!tw4!%e\02@!%e\$9!'|F&2@!t|'!%e\$9n!u#4SO3S9o!u#L!#ai%o!u#5V!vf6V!vf2U!vf6U!vf8WO3S9p!teL!#aK%p!te5]!|?;>!s'$!{VAq!zH$Z!wO-!|Q%[!wa4\!ur4!%fE'!ux,>!/8j$9r!u{'>!u{'Y!we%s!u~4bO3S9t!u~L!#bd%t!u~5e!we6e!we2d!we6d!we8fO3S9u!teL!#bn%u!te5j!{M6i!tw4j!{M4hO3S9v!{M4!%fG$9w!u#4mO3S9x!u#L!#c0%x!u#5p!vf6p!vf2o!vf6o!vf8qO3S9y!teL!#b~%y!te5!$Fh/!zd&t!vx4u!u14v!#715sO3S9z!#713!+Po$9{!u;4zO3S9|!u;L!#cT%|!u;5}!vz6}!vz2|!vz6|!vz8~O3S9}!teL!#c^%}!te4!%gh0!vh%22!tw3!%gh12@!%gh$9~!zb3!%gh%:0!u#326O3S:1!u#K!#cx%:1!u#59!vf5!$H10A!$H1/!vf'!$H16EQ2:O3S:2!teL!#dv$:2!te5BO!#e_'EO2!sg<E!#A>/Q2E!#e_3B!$F|1!uY&H!uY2G!uY6G!uY8IO3S:3!uYL!#d&$:!te6M!yA6L!tw4M!yA4KO3S:4!yA4!%fG$:5!u#4PO3S:6!u#L!#dD$:6!u#5S!vf6S!vf2R!vf6R!vf8TO3S:7!teL!#d:$:7!te5Y!#4}4!%$d-!vx&X!u14Y!#4}42VO3S:8!#4}2!+Nc%:9!u;4]O3S::!u;L!#dh$::!u;5`!vz6`!vz2_!vz6_!vz8aO3S:;!teL!#Ms$:;!te5e!zb6d!tw4e!zb4cO3S:<!zb4!%fW$:=!u#4hO3S:>!u#L!#e4$:>!u#5k!vf6k!vf2j!vf6j!vf8lO3S:?!teL!#dn$:?!te5!$GD/!#DY$!&G6-!zt&p!w24q!uC4!+Mz,!uI'>!/1,$:@!#DY2!/1,%:A!uO4uO3S:B!uOL!#eX$:B!uO5x!w66x!w62w!w66w!w68yO3S:C!teL!#eb$:C!te5}!zv6|!tw4}!zv4{O3S:D!zv4!%fk$:E!u#331O3S:F!u#K!#e|%:!$3^2B!$G|1!tm%!$G|0A!$G|/!vf'!$G|6E!#er$:G!teL!#er$:G!te5:!#6Z4!%&2-!vx%!$H6-!u1&:!#6Z437O3S:H!#6Z2!+ND%:I!u;4=O3S:J!u;L!#fH$:J!u;5@!vz6@!vz2?!vz6?!vz8AO3S:K!teL!#fR$:K!te5E!zb5!$GZ-!tw&E!zb33CO3S:L!zb3!%fg%:M!u#4HO3S:N!u#L!#fl$:N!u#5K!vf6K!vf2J!vf6J!vf8LO3S:O!teL!#f:$:O!te5!#}C/!s%'f0Q2=!s'$!#Td?:PQ2>Q3O!#7C2!&IU-!{]&Q!ws4R!v+4!&ea,!v4,=Q3NO3S:!'cv&2!/2''N!wy%R!v:4VO3S:S!v:L!#gg$:S!v:5Y!wy6Y!wy2X!wy6X!wy8ZO3S:T!teL!#gq$:T!te5^!{a6]!tw4^!{a4\O3S:U!{a4!%gf$:V!u#4aO3S:W!u#L!#A>%W!u#5d!vf6d!vf2c!vf6c!vf8eO3S:X!teL!#h%$:!$#2&!#h%zI!t=$!#h%0I!#h%6H!$IC=G!s'$!#fW?:Y!si%!v]/G!$IC/G!$IC=I!#fM$:!#~}D!uF%!#fM&:!#~}2H!$IC1!#ih>f0Q2@!#ihB:[!u0$!$IU,!u`&!+O/+9iQ!#hm2I!#g-$:\!uFL!#g-$:\!uF5!$IW/!tK&O!w,2N!w,6N!w,8SO3S:]!teL!#fl$:]!te5!$IW/!vD&U!tw4!%gR&9mQ!#hI2I!#fb$:^!t[L!#fb$:^!t[5]!vB6]!vB2\!vB6\!vB8bO3S:_!teL!#eI$:_!te5!#N#0!#grE!vf&d!uC4!$nI-9rQ!#gN2I!#eg$:`!u'L!#eg$:`!u'5j!vj6j!vj2i!vj6i!vj8mO3S:a!teL!#eM$:a!te5p!z-6o!tw4!%gf&9vQ!#g&2I!#eC$:b!t[L!#eC$:b!t[5v!vB6v!vB2u!vB6u!vB8zO3S:c!teL!#dm$:c!te5}!#5Q5t!vT4|!u14!$m}+9zQ!#f^2I!#dw$:d!toL!#dw$:!#}m2H!$IW1!tK%!$IW0G!$IW/G!$IW=I!#d]%e!teK!#d]&e!te59!yr528!tw4!%hc&9~Q!#f:2I!#dS%f!t[L!#dS%f!t[5B!vB6B!vB2A!vB6A!vB8EO3S:g!teL!#eQ$:g!te5HO!#f:'IO2!sg<I!#?O/Q2I!#f:3H!$IW1!uY&M!uY2L!uY6L!uY8PO3S:h!uYL!#d9%h!te5S!xu6R!tw4!$l4&:4Q!#en2I!#d/%i!t[L!#d/%i!t[5Y!vB6Y!vB2X!vB6X!vB8]O3S:j!teL!#cY%j!te5`!#3i4!#en-!vT&_!u14!+O/+:8Q!#eJ2I!#cc%k!toL!#IK%k!to5e!vV6e!vV2d!vV6d!vV8hO3S:l!teL!#cI%l!te5k!yr6j!tw4!%gR&:<Q!#d~2I!#c?%m!t[L!#c?%m!t[5r!vB6r!vB2q!vB6q!vB8uO3S:n!teL!#bU%n!te5!$I/0!#d~E!vf&w!uC4!+Nu,Q:@Q!#dZ2I!#bs%o!u'L!#bs%o!u'5}!vj6}!vj2|!vj6!#zQ5I!#bY%p!teK!#bY&!$-t2H!$IW1!vF%3!tw4!%gf':DQ!#d62I!#bO%q!t[L!#bO%q!t[5:!vB5!$IC0G!$IC/G!$IC=I!#ay%r!teL!#ay%r!te5@!#4z4!#d6-!vT&?!u14!+Ns+:HQ!#cj2I!#b'%s!toL!#b'%s!to5E!vV6E!vV2D!vV6D!vV8HO3S:t!teL!#ai%t!te5K!yr6J!tw4!%g>&:LQ!#cF2I!#a_%u!t[L!#a_%u!t[5S!vB6S!vB2R!vB6R!vB8VO3S:v!teL!#`2%v!te5!#z^/!#boX!vx&X!uU4!&b9,O6Q:QQ!#bK2I!#`d%w!u?L!#`d%w!u?5^!v~6^!v~2]!v~6]!v~8aO3S:x!teL!#=}%x!te5d!zB6c!tw4!%gf&:UQ!#b#2I!#`@%y!t[L!#`@%!$6:&!#`@zP!t=$!#`@0P!#`@6M!$IC=K!s'$!#]p@zQ2L!$HZ;L!s'$!#a%@{!tR%f!#fO/K!%gf$:!%Jp'K!#R[&!%gf$:!$f[1P!#a1%!%JpD!v7%!#a1'!%Jp2M!$HX1!tm&!$HX/L!$HX/L!#fO%!$HX6P!#`P$;0!teL!#`P$;0!te5!+O/<2?!$N1B;!$m{$!%%_,!w~&N!u`4!+O/+!#bp5P!#a1$;2!uFL!#a1$;2!uF5V!w,6V!w,2U!w,6U!w,8WO3S;3!teL!#a;$;3!te5!$Hw/!vD&\!tw4]!zm4[O3S;4!zm4!%gR$;5!u#4bO3S;6!u#L!#aU$;6!u#5e!vf6e!vf2d!vf6d!vf8fO3S;7!teL!#a7$;7!te5!$Gx0!#c<3!zP&h!w24i!uC4!%gd'!#c<8P!#aU$;8!u'L!#aU$;8!u'5p!vj6p!vj2o!vj6o!vj8qO3S;9!teL!#a_$;9!te5v!zR6u!tw4v!zR4tO3S;:!zR4!%gf$;;!u#4zO3S;<!u#L!#ay$;<!u#5}!vf6}!vf2|!vf6|!vf8~O3S;=!teL!#ao$;!%I-2M!$Gh1!z@%!'k;-!vx%!$Gz-!u1%!+P@,!#c`5P!#ay$;>!toK!#ay%;>!to59!vV5!$GX0L!$GX/!vV'!$GX6P!#b'$;?!teL!#b'$;?!te5B!z>52A!tw4!%hc1K!%hc$;@!z>3!%hc%;A!u#4EO3S;B!u#L!#bE$;B!u#5H!vf6H!vf2G!vf6G!vf8IO3S;C!teL!#cC$;C!te5MO!#d+'PO2!sg<P!#C;/Q2P!#d+3M!$GX1!uY&S!uY2R!uY6R!uY8TO3S;D!uYL!#bO$;D!te5Y!yA6X!tw4Y!yA4WO3S;E!yA4!%gf$;F!u#4]O3S;G!u#L!#bi$;G!u#5`!vf6`!vf2_!vf6_!vf8aO3S;H!teL!#K`$;H!te5e!#4Y5c!vx4d!u14!&`o+!#dP5P!#bi$;I!toL!#bi$;I!to5k!vV6k!vV2j!vV6j!vV8lO3S;J!teL!#bs$;J!te5r!z>6q!tw4r!z>4pO3S;K!z>4!%gR$;L!u#4uO3S;M!u#L!#c5$;M!u#5x!vf6x!vf2w!vf6w!vf8yO3S;N!teL!#bo$;N!te5!#xS0!#dt3!zP&{!w24|!uC4!#xe'!#dt8P!#c5$;O!u'K!#c5%;!$=E2M!$Fh1!tM%!$Fh0L!$Fh/!vj'!$Fh6P!#c?$;P!teL!#c?$;P!te5:!zR5!$FV-!tw&!%gf1K!%gf$;Q!zR3!%gf%;R!u#4=O3S;S!u#L!#cY$;S!u#5@!vf6@!vf2?!vf6?!vf8AO3S;T!teL!#cO$;T!te5E!#5j4!%'u-!vx&D!u14!+Ns+!#e@5P!#cY$;U!toL!#cY$;U!to5K!vV6K!vV2J!vV6J!vV8LO3S;V!teL!#cc$;V!te5S!z>6R!tw4S!z>4QO3S;W!z>4!%g>$;X!u#4VO3S;Y!u#L!#c}$;Y!u#5Y!vf6Y!vf2X!vf6X!vf8ZO3S;Z!teL!#cK$;Z!te5!$E1/!#edF!zb&\!wD4]!uU4!+O,,!#ed8P!#c}$;[!u?L!#?C%[!u?5d!v~6d!v~2c!v~6c!v~8eO3S;\!teL!#d/$;!$?J&!#d/zT!t=$!#d/0T!#d/6S!$EI=R!s'$!#cF?;]!si%!v]/R!$EI/R!#S~&!$EI5T!#c>$;!$?eD!uF%!#c>&;!$?e2S!%gf?K!#fEB;_!tv$!$E7,!uN&!%gf&:|Q!#eJ2T!#cc%`!u2L!#cc%`!u25!$E5/!tI&O!vq2N!vq6N!vq8SO3S;a!teL!#c&%a!te5V!#9h4!#ds-!vT&U!u14!+O/+!#ds5T!#c4%b!toL!#c4%b!to5]!vV6]!vV2\!vV6\!vV8bO3S;c!teL!#br%c!te5!#L+0!vD%d!tw4!$lJ&;4Q!#dO2T!#bh%d!t[L!#bh%d!t[5j!vB6j!vB2i!vB6i!vB8mO3S;e!teL!#bJ%e!te5!$Dy/!#dOF!vf&o!uC4!%gd'!#dO8T!#bh%f!u'L!#bh%f!u'5v!vj6v!vj2u!vj6u!vj8zO3S;g!teL!#bN%g!te5}!z-6|!tw4!$kZ&;:Q!#d'2T!#bD%h!t[L!#bD%!$=W2S!$E51!tI%!$E50R!$E5/!vB'!$E56T!#b:%i!teK!#b:&i!te59!#4z4!#d'-!vT%!$EG-!u1&!+P@+!#d'5T!#bD%j!toL!#bD%j!to5B!vV6B!vV2A!vV6A!vV8EO3S;k!teL!#b&%k!te5H!yr52G!tw4!%hc&;@Q!#c_2T!#ax%l!t[L!#ax%l!t[5M!vB6M!vB2L!vB6L!vB8PO3S;m!teL!#bv$;m!te5SO!#c_'TO2!sg<T!#Bk/Q2T!#c_3S!$EI1!uY&Y!uY2X!uY6X!uY8]O3S;n!uYL!#a^%n!te5`!xu6_!tw4!%gf&;EQ!#c;2T!#aT%o!t[L!#I7%o!t[5e!vB6e!vB2d!vB6d!vB8hO3S;p!teL!#aJ%p!te5k!#3i5c!vT4j!u14!+O/+!#c;5T!#aT%q!toL!#aT%q!to5r!vV6r!vV2q!vV6q!vV8uO3S;r!teL!#a:%r!te5x!yr6w!tw4!%gR&;KQ!#bo2T!#a0%s!t[L!#a0%s!t[5}!vB6}!vB2|!vB6!#wb5T!#`j%t!teK!#`j&!$>,2S!$Dy1!#boF!vf%3!uC4!+Nu-!#bo6T!#a0%u!u'L!#a0%u!u'5:!vj5!$EI0R!$EI/!vj'!$EI6T!#`n%v!teL!#`n%v!te5@!z-5!$E7-!tw&!%gf&;QQ!#bK2T!#`d%w!t[L!#`d%w!t[5E!vB6E!vB2D!vB6D!vB8HO3S;x!teL!#`Z%x!te5K!#4z4!#bK-!vT&J!u14!+Ns+!#bK5T!#`d%y!toL!#`d%y!to5S!vV6S!vV2R!vV6R!vV8VO3S;z!teL!#`J%z!te5Y!yr6X!tw4!#xO&;WQ!#b#2T!#`@%{!t[L!#`@%{!t[5^!vB6^!vB2]!vB6]!vB8aO3S;|!teL!#=U%|!te5!$De0!#b#W!vx&c!uU4!%gb'O!#b#9T!#`@%}!u?L!#`@%!%Pa&!#`@z]!t=$!#`@0]!#`@6Y!$EI1!v`%1:!s8,!s%'!#^<$>!%^_B;~Q2V!+OA:2V!s'$!sg@<0Q2W!%ha;W!s'$!sgA1Q2X!$G,;X!s'$!#be?<!v6&!xl0!{K&=Q19O3S<!{N+!1p''9f0O6S<!&#`1]!#bs$<!&cQD!wy%!#bs&<!&cQ2Y!$G31!ts&!$G3/X!$G3/X!th'!$G35]!#bN$<6!teL!#bN$<6!te5!$G3/!wC&N!tw4!%he1W!%he$<7!t|'W!t|'!%he$<8!u#4SO3S<9!u#L!#bh$<9!u#5V!vf6V!vf2U!vf6U!vf8WO3S<:!teL!#b^$<:!te5!$Fl/!{l&[!vx4\!u14!+OC22V!+OC$<!0_<&2V!#\%&!+OC$<<!u;4bO3S<=!u;L!#c4$<=!u;5e!vz6e!vz2d!vz6d!vz8fO3S<>!teL!#c>$<>!te5j!zb6i!tw4j!zb4hO3S<?!zb4!%gz$<@!u#4mO3S<A!u#L!#cX$<A!u#5p!vf6p!vf2o!vf6o!vf8qO3S<B!teL!#c:$<B!te5!$F|/!#89%s!zt4t!w24u!uC4!%h4'!#e?8]!#cX$<C!u'L!#cX$<C!u'5}!vj6}!vj2|!vj6|!vj8~O3S<D!teL!#cb$<!$=52Y!$G$1!vF%!$Fn-!tw%!%gj2W!%gj$<E!zR3!%gj%<!#Xx1]!#c|$<G!u#K!#c|%<G!u#59!vf5!$G80X!$G8/!vf'!$G86]!#cr$<H!teL!#cr$<H!te5B!#6642@!vx4A!u14B!#6642?O3S<I!#662!+PT%<J!u;4EO3S<K!u;L!#dH$<K!u;5H!vz6H!vz2G!vz6G!vz8IO3S<L!teL!#dR$<L!te5M!zb6L!tw4M!zb4KO3S<M!zb4!%i3$<N!u#4PO3S<O!u#L!#dl$<O!u#5S!vf6S!vf2R!vf6R!vf8TO3S<P!teL!#ej$<P!te5YO!#fS']O2!sg<!#da$!tN,]!#fS3Y!$GL1!uY&`!uY2_!uY6_!uY8aO3S<Q!uYL!#NG$<Q!te5e!yA6d!tw4e!yA4cO3S<R!yA4!%gj$<S!u#4hO3S<T!u#L!#e8$<T!u#5k!vf6k!vf2j!vf6j!vf8lO3S<U!teL!#e-$<U!te5r!#4}5p!vx4q!u14r!#4}5oO3S<V!#4}3!+OC$<W!u;4uO3S<X!u;L!#e\$<X!u;5x!vz6x!vz2w!vz6w!vz8yO3S<Y!teL!#ef$<Y!te5}!zb6|!tw4}!zb4{O3S<Z!zb4!%gV$<[!u#331O3S<\!u#K!#f$%<!%OQ2Y!$Gl1!tm%!$Gl0X!$Gl/!vf'!$Gl6]!#eb$<]!teL!#eb$<]!te5!$Gl/!#D5$!&I5-!zt%!%&X-!w2%!$H8-!uC&!+O1,!#gg6]!#f$$<^!u'L!#f$$<^!u'5@!vj6@!vj2?!vj6?!vj8AO3S<_!teL!#f2$<_!te5E!zR5!$G^-!tw&!%gF1W!%gF$<`!zR3!%gF%<a!u#4HO3S<b!u#L!#fL$<b!u#5K!vf6K!vf2J!vf6J!vf8LO3S<c!teL!#fB$<c!te5S!#664!%&Z-!vx&R!u14S!#6643PO3S<d!#662!+O/%<e!u;4VO3S<f!u;L!#fp$<f!u;5Y!vz6Y!vz2X!vz6X!vz8ZO3S<g!teL!#fz$<g!te5^!zb6]!tw4^!zb4\O3S<h!zb4!%fG$<i!u#4aO3S<j!u#L!#?s%j!u#5d!vf6d!vf2c!vf6c!vf8eO3S<k!teL!#fb$<!$-~&!#fbza!t=$!#fb0a!#fb6`!$G|=_!s'$!#d=@l!si%!v]/_!$G|/_!#\N&!$G|5a!#d/%!$/AD!uF%!#d/'!$/A2`!$G|1!#hx4!#hI4!#gr>f!#B9$!#grAn!uT$!$HZ,!v+&!+OA,O6Q<3Q!#fw2a!#e8%o!unL!#e8%o!un5!$H`/!tO&O!wU2N!wU6N!wU8SO3S<p!teL!#dv%p!te5!$H`/!vH&U!tw4!%fo&<7Q!#fS2a!#dl%q!t[L!#dl%q!t[5]!vB6]!vB2\!vB6\!vB8bO3S<r!teL!#d>%r!te5e!#:44!#fS/!vT%d!u14!$mR+<;Q!#f/2a!#dH%s!toL!#dH%s!to5j!vV6j!vV2i!vV6i!vV8mO3S<t!teL!#d-%t!te5p!yr6o!tw4!%f[&<?Q!#ec2a!#c|%u!t[L!#c|%u!t[5v!vB6v!vB2u!vB6u!vB8zO3S<v!teL!#c^%v!te5!$H80!#ecF!vf%|!uC4!$m--!#ec5a!#c|%w!u'L!#c|%!$,y2`!$H`1!tM%!$H`0_!$H`/!vj'!$H`6a!#cb%x!teK!#cb&x!te59!z-5!$HN-!tw&!%fo&<EQ!#e?2a!#cX%y!t[L!#cX%y!t[5B!vB6B!vB2A!vB6A!vB8EO3S<z!teL!#c&%z!te5H!#4z4!#e?/!vT%G!u14!+PT+<IQ!#ds2a!#c4%{!toL!#c4%{!to5M!vV6M!vV2L!vV6L!vV8PO3S<|!teL!#br%|!te5S!yr6R!tw4!$lb&<MQ!#dO2a!#bh%}!t[L!#bh%}!t[5Y!vB6Y!vB2X!vB6X!vB8]O3S<~!teL!#cf$<~!te5`O!#dO'aO2!sg<!#Ih$!tN,a!#dO3`!$H`1!uY&e!uY2d!uY6d!uY8hO3S=0!uYL!#bN$=0!te5k!xu6j!tw4!%fo&<RQ!#d'2a!#bD$=1!t[L!#bD$=1!t[5r!vB6r!vB2q!vB6q!vB8uO3S=2!teL!#an$=2!te5x!#3i5p!vT4w!u14!+OC+<VQ!#c_2a!#ax$=3!toL!#ax$=!yr6}!vV6}!vV2|!vV6!#yB5a!#a^$=4!teK!#a^%=4!te4!$H`0!vD%3!tw4!%f['<ZQ!#c;2a!#aT$=5!t[L!#aT$=5!t[5:!vB5!$H80_!$H8/!vB'!$H86a!#a6$=6!teL!#a6$=6!te5!$H80!#c;F!vf%?!uC4!+O1,!#c;6a!#aT$=7!u'L!#aT$=7!u'5E!vj6E!vj2D!vj6D!vj8HO3S=8!teL!#a:$=8!te5K!z-6J!tw4!%fo&<`Q!#bo2a!#a0$=9!t[L!#a0$=9!t[5S!vB6S!vB2R!vB6R!vB8VO3S=:!teL!#`Z$=:!te5Y!#4z4!#bo/!vT%X!u14!&bO+<dQ!#bK2a!#`d$=;!toL!#`d$=;!to5^!vV6^!vV2]!vV6]!vV8aO3S=<!teL!#=`$=<!te5d!yr6c!tw4!%fG&<hQ!#b#2a!#`@$==!t[L!#`@$=!$:-&!#`@zh!t=$!#`@0h!#`@6e!%fG=c!s'$!#]L?=>Q2d!$F@;d!s'$!#a%?=?!tR%f!#fO/c!%fG$=!%Ol'c!#RG&!%fG$=!#5^1h!#a1$=!$9/D!v7%!#a1&=!$9/2e!$F:1!tm&!$F:/d!$F:/d!#fO%!$F:6h!#`$$=C!teL!#`$$=C!te5!$F:/!#bpF!x8,f0Q2V!$L;B=D!w+$!%$v,!xJ&N!v+4!+OA,!#bp8h!#a1$=E!unL!#a1$=E!un5V!wU6V!wU2U!wU6U!wU8WO3S=F!teL!#a;$=F!te5!$G%/!vH&\!tw4]!{=4[O3S=G!{=4!%fo$=H!u#4bO3S=I!u#L!#aU$=I!u#5e!vf6e!vf2d!vf6d!vf8fO3S=J!teL!#aK$=J!te5!$Fm/!zB&h!vx4i!u14!+OC+!#c<5h!#aU$=K!toL!#aU$=K!to5p!vV6p!vV2o!vV6o!vV8qO3S=L!teL!#a_$=L!te5v!z>6u!tw4v!z>4tO3S=M!z>4!%f[$=N!u#4zO3S=O!u#L!#ay$=O!u#5}!vf6}!vf2|!vf6|!vf8~O3S=P!teL!#a[$=!$;52e!%f[2!#c`3!zP%!%%h-!w2%!$F}-!uC%!1x9/!#c`5h!#ay$=Q!u'K!#ay%=Q!u'59!vj5!$F]0d!$F]/!vj'!$F]6h!#b'$=R!teL!#b'$=R!te5B!zR5!$FK-!tw&!%fo1c!%fo$=S!zR3!%fo%=T!u#4EO3S=U!u#L!#bE$=U!u#5H!vf6H!vf2G!vf6G!vf8IO3S=V!teL!#b;$=V!te5M!#5j4!'ks-!vx&L!u14!+PT+!#d+5h!#bE$=W!toL!#bE$=W!to5S!vV6S!vV2R!vV6R!vV8TO3S=X!teL!#bO$=X!te5Y!z>6X!tw4Y!z>4WO3S=Y!z>4!%gl$=Z!u#4]O3S=[!u#L!#bi$=[!u#5`!vf6`!vf2_!vf6_!vf8aO3S=\!teL!#M,%\!te5eO!#dP'hO2!sg<!#b^$!tN,h!#dP3e!$F91!uY&k!uY2j!uY6j!uY8lO3S=]!uYL!#bs%]!te5r!yA6q!tw4r!yA4pO3S=^!yA4!%fo$=_!u#4uO3S=`!u#L!#c5%`!u#5x!vf6x!vf2w!vf6w!vf8yO3S=a!teL!#c'%a!te5}!#4Y5{!vx4|!u14!&`D+!#dt5h!#c5%b!toK!#c5&!$>A2e!$Em1!tK%!$Em0d!$Em/!vV'!$Em6h!#c?%c!teL!#c?%c!te5:!z>5!$EI-!tw&!%f[1c!%f[$=d!z>3!%f[%=e!u#4=O3S=f!u#L!#cY%f!u#5@!vf6@!vf2?!vf6?!vf8AO3S=g!teL!#c;%g!te5!%f[0!#e@3!zP%!%'H-!w2&D!uC4!+O1,!#e@6h!#cY%h!u'L!#cY%h!u'5K!vj6K!vj2J!vj6J!vj8LO3S=i!teL!#cc%i!te5S!zR6R!tw4S!zR4QO3S=j!zR4!%fo$=k!u#4VO3S=l!u#L!#c}%l!u#5Y!vf6Y!vf2X!vf6X!vf8ZO3S=m!teL!#cs%m!te5^!#5j4!%'J-!vx&]!u14!+O/+!#ed5h!#c}%n!toL!#=v%n!to5d!vV6d!vV2c!vV6c!vV8eO3S=o!teL!#d/%!$>z&!#d/zl!t=$!#d/0l!#d/6k!$EI=j!s'$!#cF@p!si%!v]/j!$EI/j!#Sj&!$EI5l!#c>%!$?=D!uF%!#c>'!$?=2k!%fG?c!#fECr!tv$!$Dk,!uN&!%fG&=@Q!#eJ2l!#cc%s!u2L!#cc%s!u25!$De/!tI&O!vq2N!vq6N!vq8SO3S=t!teL!#bZ%t!te5!'+V0!#eJE!#ds5!vx%U!uU4!+OA,!#ds8l!#c4%u!u?L!#c4%u!u?5]!v~6]!v~2\!v~6\!v~8bO3S=v!teL!#br%v!te5!$EI/!vH&d!tw4!$kO&=GQ!#dO2l!#bh%w!t[L!#bh%w!t[5j!vB6j!vB2i!vB6i!vB8mO3S=x!teL!#b^%x!te5p!#9D4!#dO/!vT%o!u14!+OC+!#dO5l!#bh%y!toL!#bh%y!to5v!vV6v!vV2u!vV6u!vV8zO3S=z!teL!#bN%z!te5}!yr6|!tw4!$j_&=MQ!#d'2l!#bD%{!t[L!#bD%!$>,2k!$Dy1!tI%!$Dy0j!$Dy/!vB'!$Dy6l!#a~%|!teK!#a~&|!te5!%f[0!#d'F!vf$!$EE-!uC&!%fm'!#d'8l!#bD%}!u'L!#bD%}!u'5B!vj6B!vj2A!vj6A!vj8EO3S=~!teL!#b&%~!te5H!z-5!$E7-!tw&!%fo&=SQ!#c_2l!#ax$>0!t[L!#ax$>0!t[5M!vB6M!vB2L!vB6L!vB8PO3S>1!teL!#an$>1!te5S!#4z4!#c_/!vT%R!u14!$io+!#c_5l!#ax$>2!toL!#ax$>2!to5Y!vV6Y!vV2X!vV6X!vV8]O3S>3!teL!#a^$>3!te5`!yr6_!tw4!%gl&=YQ!#c;2l!#aT$>4!t[L!#J\$>4!t[5e!vB6e!vB2d!vB6d!vB8hO3S>5!teL!#bR$>5!te5kO!#c;'lO2!sg<!#aI$!tN,lO!w66r!uY6r!uY2q!uY6q!uY8uO3S>6!uYL!#a:$>6!te5x!xu6w!tw4!%fo&=^Q!#bo2l!#a0$>7!t[L!#a0$>7!t[5}!vB6}!vB2|!vB6!#wv5l!#`~$>8!teK!#`~%>!$>,2k!$E51!#bo5!vT$3!u14!+OC,!#bo5l!#a0$>9!toL!#a0$>9!to5:!vV5!$EI0j!$EI/!vV'!$EI6l!#`n$>:!teL!#`n$>:!te5@!yr5!$D}-!tw&!%f[&=dQ!#bK2l!#`d$>;!t[L!#`d$>;!t[5E!vB6E!vB2D!vB6D!vB8HO3S><!teL!#`F$><!te5!%f[0!#bKF!vf%J!uC4!+O1,!#bK6l!#`d$>=!u'L!#`d$>=!u'5S!vj6S!vj2R!vj6R!vj8VO3S>>!teL!#`J$>>!te5Y!z-6X!tw4!#wR&=jQ!#b#2l!#`@$>?!t[L!#`@$>?!t[5^!vB6^!vB2]!vB6]!vB8aO3S>@!teL!#<X%@!te5d!#4z4!#b#/!vT%c!u14!%fK'!#b#6l!#`@$>A!toL!#`@$>!%Ti&!#`@zu!t=$!#`@0u!#`@6r!$EI=o!s'$!#^&?>BQ2p!%eL;p!s'$!sgACQ2q!$F2;q!s'$!#aj?>D!u;%!wm+!y|&o!+O/$>!%RP'o!$4s&!+O/$>!$l71u!#at$>!%RPD!vz%!#at&>!%RP2r!$F41!to&!$F4/q!$F4/q!th'!$F45u!#aO$>H!teL!#aO$>H!te5!$F4/!w?&N!tw4!%eH1p!%eH$>!%R<'p!t|'!%eH$>J!u#4SO3S>K!u#L!#ai$>K!u#5V!vf6V!vf2U!vf6U!vf8WO3S>L!teL!#a7$>L!te5!+O/9f0Q2=!'yIB>MQ2nQ1Y!|?9n!s'$!sgAN!{1$!&E=,!}:&[!xJ4\!v[4!+Op,!#dV8u!#bo$>O!vEL!#bo$>O!vE5e!x+6e!x+2d!x+6d!x+8fO3S>P!teL!#by$>P!te5j!{l6i!tw4j!{l4hO3S>Q!{l4!%fR$>R!u#4mO3S>S!u#L!#c;$>S!u#5p!vf6p!vf2o!vf6o!vf8qO3S>T!teL!#c1$>T!te5!$Fs/!zB&t!vx4u!u14v!#7P5sO3S>U!#7P3!+ON$>V!u;4zO3S>W!u;L!#c_$>W!u;5}!vz6}!vz2|!vz6|!vz8~O3S>X!teL!#ci$>!$<'2r!$G/1!vh%!$Fc-!tw%!%fb2p!%fb$>Y!zb3!%fb%>!#Wn1u!#d'$>[!u#K!#d'%>[!u#59!vf5!$G'0q!$G'/!vf'!$G'6u!#ce$>\!teL!#ce$>\!te5!$G'/!#68$!/om-!zt%!%$[-!w2&A!uC4!%ft'!uI,n!1xh$>!0_v&2n!#TE&>!w6%^!uO4EO3S>_!uOL!#dO$>_!uO5H!w66H!w62G!w66G!w68IO3S>`!teL!#dY%`!te5M!zv6L!tw4M!zv4KO3S>a!zv4!%fv$>b!u#4PO3S>c!u#L!#ds%c!u#5S!vf6S!vf2R!vf6R!vf8TO3S>d!teL!#di%d!te5Y!#6Z42W!vx4X!u14Y!#6Z42VO3S>e!#6Z2!+Q'%>f!u;4]O3S>g!u;L!#e?%g!u;5`!vz6`!vz2_!vz6_!vz8aO3S>h!teL!#Oo%h!te5e!zb6d!tw4e!zb4cO3S>i!zb4!%h?$>j!u#4hO3S>k!u#L!#ec%k!u#5k!vf6k!vf2j!vf6j!vf8lO3S>l!teL!#fa$>l!te5rO!#gJ'uO2!sg<!#eX$!tN,u!#gJ3r!$Gw1!uY&x!uY2w!uY6w!uY8yO3S>m!uYL!#em%m!te5}!yA6|!tw4}!yA4{O3S>n!yA4!%fv$>o!u#3!#f/$p!u#K!#f/&!%Mq2r!$H/1!tm%!$H/0q!$H//!vf'!$H/6u!#e}%q!teL!#e}%q!te5:!#4}4!%&O-!vx%!$HA-!u1&!+ON3o!+ON$>r!#4}2!+ON%>s!u;4=O3S>t!u;L!#fS%t!u;5@!vz6@!vz2?!vz6?!vz8AO3S>u!teL!#f]%u!te5E!zb5!$Gw-!tw&!%g-1p!%g-$>v!zb3!%g-%>w!u#4HO3S>x!u#L!#fw%x!u#5K!vf6K!vf2J!vf6J!vf8LO3S>y!teL!#fY%y!te5!#|=/!#DY$!&I5-!zt&Q!w24R!uC4!#|O'!uI,n!1vl$>z!#DY2!1vl%>{!uO4VO3S>|!uOL!#gC%|!uO5Y!w66Y!w62X!w66X!w68ZO3S>}!teL!#gM%}!te5^!zv6]!tw4^!zv4\O3S>~!zv4!%gB$?0!u#4aO3S?1!u#L!#>v$?1!u#5d!vf6d!vf2c!vf6c!vf8eO3S?2!teL!#g]$?!$&D&!#g]zy!t=$!#g]0y!#g]6x!$Hw=w!s'$!#f3??3!si%!v]/w!$Hw/w!$:8&!$Hw5y!#f%$?!$&_D!uF%!#f%&?!$&_2x!$Hw1!#iD>f0Q2p!#iDB?5!u0$!$I1,!u`&!+Nc+>EQ!#hI2y!#fb$?6!uFL!#fb$?6!uF5!$I3/!tK&O!w,2N!w,6N!w,8SO3S?7!teL!#fH$?7!te5!$I3/!vD&U!tw4!%fr&>IQ!#g}2y!#f>$?8!t[L!#f>$?8!t[5]!vB6]!vB2\!vB6\!vB8bO3S?9!teL!#d^$?9!te5!#K_0!#gN3!#fwF!vx&d!uU4!%g>'O!#fw9y!#e8$?:!u?L!#e8$?:!u?5j!v~6j!v~2i!v~6i!v~8mO3S?;!teL!#dv$?;!te5p!zB6o!tw4!%gB&>QQ!#fS2y!#dl$?<!t[L!#dl$?<!t[5v!vB6v!vB2u!vB6u!vB8zO3S?=!teL!#d>$?=!te5}!#5e5t!vT4|!u14!$mY+>UQ!#f/2y!#dH$?>!toL!#dH$?!$$y2x!$I31!tK%!$I30w!$I3/!vV'!$I36y!#d-$??!teK!#d-%??!te59!yr5!$Hg-!tw&!%g-&>YQ!#ec2y!#c|$?@!t[L!#c|$?@!t[5B!vB6B!vB2A!vB6A!vB8EO3S?A!teL!#c:$?A!te5!$Hc/!#ecF!vf&G!uC4!%g@'O6Q>]Q!#e?2y!#cX$?B!u'L!#cX$?B!u'5M!vj6M!vj2L!vj6L!vj8PO3S?C!teL!#c>$?C!te5S!z-6R!tw4!$m5&>aQ!#ds2y!#c4$?D!t[L!#c4$?D!t[5Y!vB6Y!vB2X!vB6X!vB8]O3S?E!teL!#b^$?E!te5`!#4z4!#ds-!vT&_!u14!+P0+>eQ!#dO2y!#bh$?F!toL!#Jp%F!to5e!vV6e!vV2d!vV6d!vV8hO3S?G!teL!#bN$?G!te5k!yr6j!tw4!%h?&>iQ!#d'2y!#bD$?H!t[L!#bD$?H!t[5r!vB6r!vB2q!vB6q!vB8uO3S?I!teL!#cB$?I!te5xO!#d''yO2!sg<!#b9$!tN,y!#d'3x!$I31!uY&}!uY2|!uY6!#yz5y!#b&$?J!uYK!#b&%?!%IC2x!$I31!xu%3!tw4!%gB'>nQ!#c_2y!#ax$?K!t[L!#ax$?K!t[5:!vB5!$Hw0w!$Hw/!vB'!$Hw6y!#aJ$?L!teL!#aJ$?L!te5@!#3i4!#c_-!vT&?!u14!+Nw+>rQ!#c;2y!#aT$?M!toL!#aT$?M!to5E!vV6E!vV2D!vV6D!vV8HO3S?N!teL!#a:$?N!te5K!yr6J!tw4!%g-&>vQ!#bo2y!#a0$?O!t[L!#a0$?O!t[5S!vB6S!vB2R!vB6R!vB8VO3S?P!teL!#`F$?P!te5!#xR0!#boE!vf&X!uC4!#xd'O6Q>zQ!#bK2y!#`d$?Q!u'L!#`d$?Q!u'5^!vj6^!vj2]!vj6]!vj8aO3S?R!teL!#<X%R!te5d!z-6c!tw4!%gB&>~Q!#b#2y!#`@%S!t[L!#`@%!$76&!#`@y31!t=$!#`@/31!#`@6}!$Hw={!s'$!#]p@TQ2|!$H6;|!s'$!#a%@U!tR%f!#fO/{!%gB$?!&ac'{!#RG&!%gB$?!$[C031!#a1%!$5{C!v7&!#a1'!$5{2}!$H41!tm&!$H4/|!$H4/|!#fO%!$H4531!#`P%Y!teL!#`P%Y!te5!+Nc=o!$MeB?Z!v`$!%%%,!w~&N!u`4!+Nc+!#bp431!#a1%[!uFL!#a1%[!uF5V!w,6V!w,2U!w,6U!w,8WO3S?\!teL!#a;%\!te5!$HS/!vD&\!tw4]!zm4[O3S?]!zm4!%fr$?^!u#4bO3S?_!u#L!#aU%_!u#5e!vf6e!vf2d!vf6d!vf8fO3S?`!teL!#`{%`!te5!$G50!#c<E!zb&h!wD4i!uU4!+Nu,!#c<731!#aU%a!u?L!#aU%a!u?5p!v~6p!v~2o!v~6o!v~8qO3S?b!teL!#a_%b!te5v!zf6u!tw4v!zf4tO3S?c!zf4!%gB$?d!u#4zO3S?e!u#L!#ay%e!u#5}!vf6}!vf2|!vf6|!vf8~O3S?f!teL!#ao%!%Lb2}!$G91!zB%!%&'-!vx%!$GK-!u1%!+Nw,!#c`431!#ay%g!toK!#ay&g!to59!vV5!$G%0|!$G%/!vV'!$G%531!#b'%h!teL!#b'%h!te5B!z>5!$F]-!tw&!%g-1{!%g-$?i!z>3!%g-%?j!u#4EO3S?k!u#L!#bE%k!u#5H!vf6H!vf2G!vf6G!vf8IO3S?l!teL!#b#%l!te5!$FY0!#d+3!zP&K!w24L!uC4!%g@'!#d+731!#bE%m!u'L!#bE%m!u'5S!vj6S!vj2R!vj6R!vj8TO3S?n!teL!#bO%n!te5Y!zR6X!tw4Y!zR4WO3S?o!zR4!%gB$?p!u#4]O3S?q!u#L!#bi%q!u#5`!vf6`!vf2_!vf6_!vf8aO3S?r!teL!#M,%r!te5e!#5j5c!vx4d!u14!&a\+!#dP431!#bi%s!toL!#bi%s!to5k!vV6k!vV2j!vV6j!vV8lO3S?t!teL!#bs%t!te5r!z>6q!tw4r!z>4pO3S?u!z>4!%h?$?v!u#4uO3S?w!u#L!#c5%w!u#5x!vf6x!vf2w!vf6w!vf8yO3S?x!teL!#d3$?x!te5}O!#dt&31O2!sg;3!#c&$!tN+31!#dt3}!$F91!uY%!$F90|!$F9/!uY'!$F9531!#c?%y!uYK!#c?&y!te5:!yA5!$F#-!tw&!%gB1{!%gB$?z!yA3!%gB%?{!u#4=O3S?|!u#L!#cY%|!u#5@!vf6@!vf2?!vf6?!vf8AO3S?}!teL!#cO%}!te5E!#4Y4!%'c-!vx&D!u14!+Nw+!#e@431!#cY%~!toL!#cY%~!to5K!vV6K!vV2J!vV6J!vV8LO3S@0!teL!#cc$@0!te5S!z>6R!tw4S!z>4QO3S@1!z>4!%g-$@2!u#4VO3S@3!u#L!#c}$@!}~6Y!vf6Y!vf2X!vf6X!vf8ZO3S@4!teL!#c_$@4!te5!$EE0!#ed3!zP&\!w24]!uC4!+Ne,!#ed531!#c}$@5!u'L!#=v$@5!u'5d!vj6d!vj2c!vj6c!vj8eO3S@6!teL!#d/$@!$?J&!#d/z5!t=$!#d/05!#d/534!$EI<33!s'$!#cF?@7!si%!v]-33!$EI-33!#Sj&!$EI435!#c>$@!$?eC!uF&!#c>&@!$?e134!%gB?{!#fEB@9!tv$!$E7,!uN&!%gB&?VQ!#eJ25!#cc$@:!u2L!#cc$@:!u25!$E5/!tI&O!vq2N!vq6N!vq8SO3S@;!teL!#c&$@;!te5V!#9T4!#ds-!vT&U!u14!+Nc+!#ds55!#c4$@<!toL!#c4$@<!to5]!vV6]!vV2\!vV6\!vV8bO3S@=!teL!#br$@=!te5!#J_/!vD&d!tw4!$j&&?]Q!#dO25!#bh$@>!t[L!#bh$@>!t[5j!vB6j!vB2i!vB6i!vB8mO3S@?!teL!#b6$@?!te5!$De/!#dOX!vx&o!uU4!+Nu,!#dO85!#bh$@@!u?L!#bh$@@!u?5v!v~6v!v~2u!v~6u!v~8zO3S@A!teL!#bN$@A!te5}!zB6|!tw4!$k'&?cQ!#d'25!#bD$@B!t[L!#bD$@B!t[4!$E50!tI%!$E5/33!$E5-!vB+!$E5535!#b:$@C!teK!#b:%@C!te59!#564!#d'-!vT%!$EG-!u1&!%g0'!#d'65!#bD$@D!toL!#bD$@D!to5B!vV6B!vV2A!vV6A!vV8EO3S@E!teL!#b&$@E!te5H!yr5!$D}-!tw&!%g-&?iQ!#c_25!#ax$@F!t[L!#ax$@F!t[5M!vB6M!vB2L!vB6L!vB8PO3S@G!teL!#aZ$@G!te5!$io5!#c_@!vf&R!uC4!$io-!#c_55!#ax$@H!u'L!#ax$@H!u'5Y!vj6Y!vj2X!vj6X!vj8]O3S@I!teL!#a^$@I!te5`!z-6_!tw4!%gB&?oQ!#c;25!#aT$@J!t[L!#J\%J!t[5e!vB6e!vB2d!vB6d!vB8hO3S@K!teL!#aJ$@K!te5k!#4z5c!vT4j!u14!+P0+!#c;55!#aT$@L!toL!#aT$@L!to5r!vV6r!vV2q!vV6q!vV8uO3S@M!teL!#a:$@M!te5x!yr6w!tw4!%h?&?uQ!#bo25!#a0$@N!t[L!#a0$@N!t[5}!vB6}!vB2|!vB6!#xs55Q31O3S@O!teK!#b-%@O!te4!#a{$!#bo$5O2!sg<!#`}$!tN,5!#bo234!$EI1!uY%!$EI/33!$EI-!uY+!$EI535!#`n$@P!uYL!#`n$@P!te5@!xu5!$E7-!tw&!%gB&?zQ!#bK25!#`d$@Q!t[L!#`d$@Q!t[5E!vB6E!vB2D!vB6D!vB8HO3S@R!teL!#`Z$@R!te5K!#3i4!#bK-!vT&J!u14!+Nw+!#bK55!#`d%S!toL!#`d%S!to5S!vV6S!vV2R!vV6R!vV8VO3S@T!teL!#`J%T!te5Y!yr6X!tw4!#w>&@1Q!#b#25!#`@%U!t[L!#`@%U!t[5^!vB6^!vB2]!vB6]!vB8aO3S@V!teL!#<D%V!te5!$Dy/!#b#F!vf&c!uC4!%g@'!#b#85!#`@%W!u'L!#`@%!%Q]&!#`@z=!t=$!#`@0=!#`@6:!1vl>2n!%]@B@XQ37!+NQ:37!s'$!sgAYQ38!%h':38!s'$!sgAZQ39!$Fs:39!s'$!#bS@[!u|%!xX-!z{%2n!1vl$@\!z~&!%20'!1vl%@]!x|1=!#b_%!'z0C!we&!#b_'!'z013:!$Fw1!tq&!$Fw-39!$Fw-39!$Fw==!#b:%_!teL!#b:%_!te5!$Fw/!wA&N!tw4!%h,038!%h,$@!'z0&38!t|'!%h,$@a!u#4SO3S@b!u#L!#bT%b!u#5V!vf6V!vf2U!vf6U!vf8WO3S@c!teL!#bJ%c!te5!$FX/!{j&[!vx4\!u14!+NO237!+NO$@!&c%&37!zb'!+NO$@e!u;4bO3S@f!u;L!#bx%f!u;5e!vz6e!vz2d!vz6d!vz8fO3S@g!teL!#c&%g!te5j!zb6i!tw4j!zb4hO3S@h!zb4!%f{$@i!u#4mO3S@j!u#L!#cD%j!u#5p!vf6p!vf2o!vf6o!vf8qO3S@k!teL!#bj%k!te5!%f{0!#e'3!#8I%s!{-4t!wD4u!uU4!+Na,!#e'8=!#cD%l!u?L!#cD%l!u?5}!v~6}!v~2|!v~6|!v~8~O3S@m!teL!#cN%m!te4!$Fl0!vH%!$FZ-!tw%!%g#138!%g#$@n!zf3!%g#%@o!u#3!#ch$p!u#K!#ch&p!u#59!vf5!$F|/39!$F|-!vf+!$F|6=!#c^%q!teL!#c^%q!te5B!#6J4!%$0-!vx&A!u14B!#6J42?O3S@r!#6J2!+Nc%@s!u;4EO3S@t!u;L!#d4%t!u;5H!vz6H!vz2G!vz6G!vz8IO3S@u!teL!#d>%u!te5M!zb6L!tw4M!zb4KO3S@v!zb4!%fk$@w!u#4PO3S@x!u#L!#dX%x!u#5S!vf6S!vf2R!vf6R!vf8TO3S@y!teL!#d:%y!te5!#Nt0X!z&$V!zt4W!w24X!uC4!$m?/!#f?4=!#dX%z!u'L!#dX%z!u'5`!vj6`!vj2_!vj6_!vj8aO3S@{!teL!#OD%{!te5e!zR6d!tw4e!zR4cO3S@|!zR4!%f[$@}!u#4hO3S@~!u#L!#d|%~!u#5k!vf6k!vf2j!vf6j!vf8lO3SA0!teL!#dr$A0!te5r!#665p!vx4q!u14r!#665oO3SA1!#663!+Ot$A2!u;4uO3SA3!u;L!#eH$A3!u;5x!vz6x!vz2w!vz6w!vz8yO3SA4!teL!#eR$A4!te5}!zb6|!tw4}!zb4{O3SA5!zb4!%g|$A!u#431O3SA7!u#K!#el%A7!u#4!$Hi0!tm%!$Hi/39!$Hi-!vf+!$Hi6=Q35O3SA8!teL!#fj$A8!te5:O!#gS'=O2!sg<!#ea$!tN,=!#gS3:!$G\1!uY&@!uY2?!uY6?!uY8AO3SA9!uYL!#ev$A9!te5E!yA5!$GJ-!tw&E!yA33CO3SA:!yA3!%f[%A;!u#4HO3SA<!u#L!#f8$A<!u#5K!vf6K!vf2J!vf6J!vf8LO3SA=!teL!#f-$A=!te5S!#4}4!%&X-!vx&R!u14S!#4}43PO3SA>!#4}2!+Nc%A?!u;4VO3SA@!u;L!#f\$A@!u;5Y!vz6Y!vz2X!vz6X!vz8ZO3SAA!teL!#ff$AA!te5^!zb6]!tw4^!zb4\O3SAB!zb4!%fG$AC!u#4aO3SAD!u#L!#>b$AD!u#5d!vf6d!vf2c!vf6c!vf8eO3SAE!teL!#fb$A!$-j&!#fbzA!t=$!#fb0A!#fb6@!$G|=?!s'$!#dO?AF!si%!v]/?!$G|/?!#\b&!$G|5A!#dC$A!$/,D!uF%!#dC&A!$/,2@!$G|1!#hI4!#gr>f0!zO$!#gr@AH!uB$!$HH,!ur&!+NQ,Q@\Q!#fw2A!#e8$AI!uZL!#e8$AI!uZ5!$HL/!tM&O!wA2N!wA6N!wA8SO3SAJ!teL!#dv$AJ!te5!$HL/!vF&U!tw4!%f[&@`Q!#fS2A!#dl$AK!t[L!#dl$AK!t[5]!vB6]!vB2\!vB6\!vB8bO3SAL!teL!#d>$AL!te5e!#9x4!#fS-!vT&d!u14!$kq+@dQ!#f/2A!#dH$AM!toL!#dH$AM!to5j!vV6j!vV2i!vV6i!vV8mO3SAN!teL!#d-$AN!te5p!yr6o!tw4!%f3&@hQ!#ec2A!#c|$AO!t[L!#c|$AO!t[5v!vB6v!vB2u!vB6u!vB8zO3SAP!teL!#cJ$AP!te5!%f30!#ecW!vx&|!uU4!%fW'O!#ec9A!#c|$AQ!u?L!#c|$A!$,e2@!$HL1!tO%!$HL0?!$HL/!v~'!$HL6A!#cb$AR!teK!#cb%AR!te59!zB5!$H:-!tw&!%f[&@nQ!#e?2A!#cX$AS!t[L!#cX$AS!t[5B!vB6B!vB2A!vB6A!vB8EO3SAT!teL!#c&$AT!te5H!#564!#e?-!vT&G!u14!+Nc+@rQ!#ds2A!#c4$AU!toL!#c4$AU!to5M!vV6M!vV2L!vV6L!vV8PO3SAV!teL!#br$AV!te5S!yr6R!tw4!$lN&@vQ!#dO2A!#bh$AW!t[L!#bh$AW!t[5Y!vB6Y!vB2X!vB6X!vB8]O3SAX!teL!#bJ$AX!te5!$G|0!#dOE!vf&_!uC4!%fY'!#dO8A!#bh$AY!u'L!#K+%Y!u'5e!vj6e!vj2d!vj6d!vj8hO3SAZ!teL!#bN$AZ!te5k!z-6j!tw4!%f[&@|Q!#d'2A!#bD%[!t[L!#bD%[!t[5r!vB6r!vB2q!vB6q!vB8uO3SA\!teL!#an%\!te5x!#4z5p!vT4w!u14!+Ot+A1Q!#c_2A!#ax%]!toL!#ax%]!to5}!vV6}!vV2|!vV6!#zS5A!#a^%^!teK!#a^&!$3^2@!%gX1!vD%3!tw4!%gX'A5QA!t[55O3SA_!t[L!#aT%_!t[5:!vB5!$I50?!$I5/!vB'!$I56AQ3=O3SA`!teL!#bR$A`!te5@O!#c;'AO2!sg<!#aI$!tN,A!#c;3@!$HL1!uY&E!uY2D!uY6D!uY8HO3SAa!uYL!#a:%a!te5K!xu6J!tw4!%f[&A:Q!#bo2A!#a0%b!t[L!#a0%b!t[5S!vB6S!vB2R!vB6R!vB8VO3SAc!teL!#`Z%c!te5Y!#3i4!#bo-!vT&X!u14!&`/+A>Q!#bK2A!#`d%d!toL!#`d%d!to5^!vV6^!vV2]!vV6]!vV8aO3SAe!teL!#<D%e!te5d!yr6c!tw4!%fG&ABQ!#b#2A!#`@%f!t[L!#`@%!$:B&!#`@zH!t=$!#`@0H!#`@6E!%fG<3!s'%!#]^@gQ3D!$FR;D!s'$!#a%@h!tR%f!#fO/C!%fG$A!%OX&3C!#R[&!%fG$A!$jw1H!#a1%!$9CD!v7%!#a1'!$9C2E!$FN1!tm&!$FN/D!$FN/D!#fO%!$FN6H!#`<%l!teL!#`<%l!te5!$FN0!$L;=f0Q37!$L;BAm!vr$!%$d,!x8&N!ur4!+NQ,!#bp6H!#a1%n!uZL!#a1%n!uZ5V!wA6V!wA2U!wA6U!wA8WO3SAo!teL!#a;%o!te5!$G%/!vF&\!tw4]!{%4[O3SAp!{%4!%f[$Aq!u#4bO3SAr!u#L!#aU%r!u#5e!vf6e!vf2d!vf6d!vf8fO3SAs!teL!#aK%s!te5!$Fm/!z@&h!vx4i!u14!+NO+!#c<5H!#aU%t!toL!#aU%t!to5p!vV6p!vV2o!vV6o!vV8qO3SAu!teL!#a_%u!te5v!z>6u!tw4v!z>4tO3SAv!z>4!%f3$Aw!u#4zO3SAx!u#L!#ay%x!u#5}!vf6}!vf2|!vf6|!vf8~O3SAy!teL!#aG%!$:y2E!'-F2!#c`E!zb%!%%R-!wD%!$F{-!uU%!+Na-!#c`8H!#ay%z!u?K!#ay&z!u?59!v~5!$F]0D!$F]/!v~'!$F]6H!#b'%{!teL!#b'%{!te5B!zf5!$FK-!tw&B!zf32@O3SA|!zf3!%f[%A}!u#4EO3SA~!u#L!#bE%~!u#5H!vf6H!vf2G!vf6G!vf8IO3SB0!teL!#b;$B0!te5M!#5~4!%%h-!vx&L!u14!+Nc+!#d+5H!#bE$B1!toL!#bE$B1!to5S!vV6S!vV2R!vV6R!vV8TO3SB2!teL!#bO$B2!te5Y!z>6X!tw4Y!z>4WO3SB3!z>4!%fG$B!}~5]O3SB5!u#L!#bi$B5!u#5`!vf6`!vf2_!vf6_!vf8aO3SB6!teL!#M,$B6!te5!#yT0!#dP3!zP&c!w24d!uC4!&`w,!#dP6H!#bi$B7!u'L!#bi$B7!u'5k!vj6k!vj2j!vj6j!vj8lO3SB8!teL!#bs$B8!te5r!zR6q!tw4r!zR4pO3SB9!zR4!%f[$B:!u#4uO3SB;!u#L!#c5$B;!u#5x!vf6x!vf2w!vf6w!vf8yO3SB<!teL!#c'$B<!te5}!#5j5{!vx4|!u14!&aA+!#dt5H!#c5$B=!toK!#c5%B!$=k2E!$Em1!tK%!$Em0D!$Em/!vV'!$Em6H!#c?$B>!teL!#c?$B>!te5:!z>539!tw4:!z>338O3SB?!z>3!%gX%B@!u#4=O3SBA!u#L!#cY$BA!u#5@!vf6@!vf2?!vf6?!vf8AO3SBB!teL!#dW$BB!te5EO!#e@'HO2!sg<!#cN$!tN,H!#e@3E!$Em1!uY&K!uY2J!uY6J!uY8LO3SBC!uYL!#cc$BC!te5S!yA6R!tw4S!yA4QO3SBD!yA4!%f[$BE!u#4VO3SBF!u#L!#c}$BF!u#5Y!vf6Y!vf2X!vf6X!vf8ZO3SBG!teL!#cs$BG!te5^!#4Y4!%'H-!vx&]!u14!+Nc+!#ed5H!#c}$BH!toL!#=v%H!to5d!vV6d!vV2c!vV6c!vV8eO3SBI!teL!#d/$B!$?6&!#d/zL!t=$!#d/0L!#d/6K!$EI=J!s'$!#cF?BJ!si%!v]/J!$EI/J!#S~&!$EI5L!#c>$B!$?QD!uF%!#c>&B!$?Q2K!%fG>3C!#fEBBL!tv$!$D},!uN&!%fG&AiQ!#eJ2L!#cc$BM!u2L!#cc$BM!u25!$Dy/!tI&O!vq2N!vq6N!vq8SO3SBN!teL!#bn$BN!te5!$Dy/!#eJ4!#ds4!vf&U!uC4!+NQ,!#ds6L!#c4$BO!u'L!#c4$BO!u'5]!vj6]!vj2\!vj6\!vj8bO3SBP!teL!#br$BP!te5!#Js/!vF&d!tw4!$j&&ApQ!#dO2L!#bh$BQ!t[L!#bh$BQ!t[5j!vB6j!vB2i!vB6i!vB8mO3SBR!teL!#b^$BR!te5p!#904!#dO-!vT&o!u14!+NO+!#dO5L!#bh$BS!toL!#bh$BS!to5v!vV6v!vV2u!vV6u!vV8zO3SBT!teL!#bN$BT!te5}!yr6|!tw4!$i:&AvQ!#d'2L!#bD$BU!t[L!#bD$B!$=q2K!$De1!tI%!$De0J!$De/!vB'!$De6L!#aj$BV!teK!#aj%BV!te5!$De/!#d'X!vx%!$EC-!uU&!+Na,!#d'8L!#bD$BW!u?L!#bD$BW!u?5B!v~6B!v~2A!v~6A!v~8EO3SBX!teL!#b&$BX!te5H!zB5!$E7-!tw&!%f[&A|Q!#c_2L!#ax%Y!t[L!#ax%Y!t[5M!vB6M!vB2L!vB6L!vB8PO3SBZ!teL!#an%Z!te5S!#564!#c_-!vT&R!u14!$io+!#c_5L!#ax%[!toL!#ax%[!to5Y!vV6Y!vV2X!vV6X!vV8]O3SB\!teL!#a^%\!te5`!yr6_!tw4!%fG&B3QB!}65aO3SB]!t[L!#J\%]!t[5e!vB6e!vB2d!vB6d!vB8hO3SB^!teL!#a6%^!te5!$Dy/!#c;F!vf&j!uC4!%fY'!#c;8L!#aT%_!u'L!#aT%_!u'5r!vj6r!vj2q!vj6q!vj8uO3SB`!teL!#a:%`!te5x!z-6w!tw4!%f[&B9Q!#bo2L!#a0%a!t[L!#a0%a!t[5}!vB6}!vB2|!vB6!#yC5L!#`~%b!teK!#`~&!$=a2K!$E52!#bo3!vT%3!u14!+Ot,!#bo5L!#a0%c!toL!#a0%c!to5:!vV5!$EI0J!$EI/!vV'!$EI6L!#`n%d!teL!#`n%d!te5@!yr53?!tw4!%gX&B?Q!#bK2L!#`d%e!t[L!#`d%e!t[5E!vB6E!vB2D!vB6D!vB8HO3SBf!teL!#ab$Bf!te5KO!#bK'LO2!sg<!#`Y$!tN,L!#bK3K!$EI1!uY&S!uY2R!uY6R!uY8VO3SBg!uYL!#`J%g!te5Y!xu6X!tw4!#wR&BDQ!#b#2L!#`@%h!t[L!#`@%h!t[5^!vB6^!vB2]!vB6]!vB8aO3SBi!teL!#<X%i!te5d!#3i4!#b#-!vT&c!u14!%fI'!#b#6L!#`@%j!toL!#`@%!8#k~!yB&!#`@3V!#`@6S!$EI=P!s'$!#^&@kQ3Q!%e^;Q!s'$!sgAlQ3R!$F2;R!s'$!#aj@m!u;%!wm+!y|&P!+Nc$B!%RP'P!$5/&!+Nc$B!$l71V!#at%!%RPD!vz%!#at'!%RP2S!$F41!to&!$F4/R!$F4/R!th'!$F45V!#aO%q!teL!#aO%q!te5!$F4/!w?&N!tw4!%e\1Q!%e\$B!%R<'Q!t|'!%e\$Bs!u#4SO3SBt!u#L!#ai%t!u#5V!vf6V!vf2U!vf6U!vf8WO3SBu!teL!#aK%u!te5!+Nc9Q3O!s'$!{VAv!zH$!&DB,!|Q&[!wa4\!ur4!+Mz,!ux'O!1vl$Bw!u{'O!u{'Y!we%x!u~4bO3SBy!u~L!#bd%y!u~5e!we6e!we2d!we6d!we8fO3SBz!teL!#bn%z!te5j!{M6i!tw4j!{M4hO3SB{!{M4!%fG$B|!u#4mO3SB}!u#L!#c0%}!u#5p!vf6p!vf2o!vf6o!vf8qO3SB~!teL!#b~%~!te5!$Fh/!zd&t!vx4u!u14v!#715sO3SC0!#713!+ND$C1!u;4zO3SC2!u;L!#cT$C2!u;5}!vz6}!vz2|!vz6|!vz8~O3SC3!teL!#c^$C!#Dw2S!$F|1!vh%!$FF-!tw%!%fC2Q!%fC$C4!zb3!%fC%C5!u#326O3SC6!u#K!#cx%C6!u#59!vf5!$Fd0R!$Fd/!vf'!$Fd6V!#cF$C7!teL!#cF$C7!te5B!#71:N!s'$!#71?C8Q3O!7xv/!#7C$!&Fa-!{]%!%$}-!ws&A!v+4!+O,,!v4,N!:,k$C!$93'N!#SX&=!wy%:!v:4EO3SC;!v:L!#ds$C;!v:5H!wy6H!wy2G!wy6G!wy8IO3SC<!teL!#d}$C<!te5M!{a6L!tw4M!{a4KO3SC=!{a4!%gB$C>!u#4PO3SC?!u#L!#e?$C?!u#5S!vf6S!vf2R!vf6R!vf8TO3SC@!teL!#e5$C@!te5Y!#7E4!%%_-!vx&X!u14Y!#7E42VO3SCA!#7E2!+O/%CB!u;4]O3SCC!u;L!#ec$CC!u;5`!vz6`!vz2_!vz6_!vz8aO3SCD!teL!#P;$CD!te5e!zb6d!tw4e!zb4cO3SCE!zb4!%gR$CF!u#4hO3SCG!u#L!#f/$CG!u#5k!vf6k!vf2j!vf6j!vf8lO3SCH!teL!#ei$CH!te5!$H?/!#6\%o!zt4p!w24q!uC4!%gd'!uI,O!1y4$CI!#Fy2!1y4%CJ!uO4uO3SCK!uOL!#fS$CK!uO5x!w66x!w62w!w66w!w68yO3SCL!teL!#f]$CL!te5}!zv6|!tw4}!zv4{O3SCM!zv4!%gf$CN!u#331O3SCO!u#K!#fw%C!$0-2S!$Hw1!tm%!$Hw0R!$Hw/!vf'!$Hw6V!#fm$CP!teL!#fm$CP!te5:!#6Z438!vx3!$I1-!u1&:!#6Z437O3SCQ!#6Z2!+Pd%CR!u;4=O3SCS!u;L!#gC$CS!u;5@!vz6@!vz2?!vz6?!vz8AO3SCT!teL!#gM$CT!te5E!zb53D!tw4!%i/1Q!%i/$CU!zb3!%i/%CV!u#4HO3SCW!u#L!#gg$CW!u#5K!vf6K!vf2J!vf6J!vf8LO3SCX!teL!#he$CX!te5SO!#iN'VO2!sg<!#g\$!tN,V!#iN3S!$I31!uY&Y!uY2X!uY6X!uY8ZO3SCY!uYL!#gq$CY!te5^!yA6]!tw4^!yA4\O3SCZ!yA4!%gf$C[!u#4aO3SC\!u#L!#>v%\!u#5d!vf6d!vf2c!vf6c!vf8eO3SC]!teL!#h%$C!$#L&!#h%zZ!t=$!#h%0Z!#h%6Y!$IC=X!s'$!#fW?C^!si%!v]/X!$IC/X!$:p&!$IC5Z!#fM$C!$#?D!uF%!#fM&C!$#?2Y!$IC1!#ih>f0!z=$!#ih@C`!u0$!$IU,!u`&!+O/+BnQ!#hm2Z!#g-$Ca!uFL!#g-$Ca!uF5!$IW/!tK&O!w,2N!w,6N!w,8SO3SCb!teL!#fl$Cb!te5!$IW/!vD&U!tw4!%gR&BrQ!#hI2Z!#fb$Cc!t[L!#fb$Cc!t[5]!vB6]!vB2\!vB6\!vB8bO3SCd!teL!#eI$Cd!te5!#K_0!#grE!vf&d!uC4!$l|-BwQ!#gN2Z!#eg$Ce!u'L!#eg$Ce!u'5j!vj6j!vj2i!vj6i!vj8mO3SCf!teL!#eM$Cf!te5p!z-6o!tw4!%gf&B{Q!#g&2Z!#eC$Cg!t[L!#eC$Cg!t[5v!vB6v!vB2u!vB6u!vB8zO3SCh!teL!#dm%h!te5}!#5Q5t!vT4|!u14!$lX+C0Q!#f^2Z!#dw%i!toL!#dw%!#}m2Y!$IW1!tK%!$IW0X!$IW/!vV'!$IW6Z!#d]%j!teK!#d]&j!te59!yr5!$Hy-!tw&!%g>&C4Q!#f:2Z!#dS%k!t[L!#dS%k!t[5B!vB6B!vB2A!vB6A!vB8EO3SCl!teL!#b~%l!te5!$Hs/!#ecX!vx&G!uU4!+O,,O6QC9Q!#e?2Z!#cX%m!u?L!#cX%m!u?5M!v~6M!v~2L!v~6L!v~8PO3SCn!teL!#c>%n!te5S!zB6R!tw4!$mY&C=Q!#ds2Z!#c4%o!t[L!#c4%o!t[5Y!vB6Y!vB2X!vB6X!vB8]O3SCp!teL!#b^%p!te5`!#564!#ds-!vT&_!u14!+O/+CAQ!#dO2Z!#bh%q!toL!#Jp%q!to5e!vV6e!vV2d!vV6d!vV8hO3SCr!teL!#bN%r!te5k!yr6j!tw4!%gR&CEQ!#d'2Z!#bD%s!t[L!#bD%s!t[5r!vB6r!vB2q!vB6q!vB8uO3SCt!teL!#aZ%t!te5!$I/0!#d'E!vf&w!uC4!%gd'O6QCIQ!#c_2Z!#ax%u!u'L!#ax%u!u'5}!vj6}!vj2|!vj6!#{v5Z!#a^%v!teK!#a^&v!te4!$IW0!vF%3!tw4!%gf'CMQ!#c;2Z!#aT%w!t[L!#aT%w!t[5:!vB5!$IC0X!$IC/!vB'!$IC6Z!#`~%x!teL!#`~%x!te5@!#4z4!#c;-!vT&?!u14!+P@+CQQ!#bo2Z!#a0%y!toL!#a0%y!to5E!vV6E!vV2D!vV6D!vV8HO3SCz!teL!#`n%z!te5K!yr6J!tw4!%hc&CUQ!#bK2Z!#`d%{!t[L!#`d%{!t[5S!vB6S!vB2R!vB6R!vB8VO3SC|!teL!#ab$C|!te5YO!#bK'ZO2!sg<!#`Y$!tN,Z!#bK3Y!$IW1!uY&^!uY2]!uY6]!uY8aO3SC}!uYL!#<X%}!te5d!xu6c!tw4!%gf&CZQ!#b#2Z!#`@%~!t[L!#`@%!$6:&!#`@z!/8b$!#`@0!/pe63^!$IC=\!s'$!#]p?D0Q3]!$HZ;]!s'$!#a%?D1!tR%f!#fO/\!%gf$D2!y$'\!#R[&!%gf$D3!wN1!/qV%D!&_7D!/;s%!#a1%D!&_72^!$HX1!tm&!$HX/]!$HX/]!#fO%!$HX6!/pM%D5!teL!#`P$D5!te5!+O/<3P!$N1BD6!v`$!%%_,!w~&N!u`4!+O/+!#bp5!/q-%D7!uFL!#a1$D7!uF5V!w,6V!w,2U!w,6U!w,8WO3SD8!teL!#a;$D8!te5!$Hw/!vD&\!tw4]!zm4[O3SD9!zm4!%gR$D:!u#4bO3SD;!u#L!#aU$D;!u#5e!vf6e!vf2d!vf6d!vf8fO3SD<!teL!#a7$D<!te5!$Gx0!#c<3!zP&h!w24i!uC4!+Nu,!#c<6!/qf%D=!u'L!#aU$D=!u'5p!vj6p!vj2o!vj6o!vj8qO3SD>!teL!#a_$D>!te5v!zR6u!tw4v!zR4tO3SD?!zR4!%gf$D@!u#4zO3SDA!u#L!#ay$DA!u#5}!vf6}!vf2|!vf6|!vf8~O3SDB!teL!#ao$D!%Iz2^!$Gh1!z@%!%&=-!vx%!$Gz-!u1%!+Ns,!#c`5!/qv%DC!toK!#ay%DC!to59!vV5!$GX0]!$GX/!vV'!$GX6!/r$%DD!teL!#b'$DD!te5B!z>5!$FK-!tw&!%g>1\!%g>$DE!z>3!%g>%DF!u#4EO3SDG!u#L!#bE$DG!u#5H!vf6H!vf2G!vf6G!vf8IO3SDH!teL!#ak$DH!te5!$FE/!#d+F!zb&K!wD4L!uU4!+O,,!#d+8!/rj%DI!u?L!#bE$DI!u?5S!v~6S!v~2R!v~6R!v~8TO3SDJ!teL!#bO$DJ!te5Y!zf6X!tw4Y!zf4WO3SDK!zf4!%gf$DL!u#4]O3SDM!u#L!#bi$DM!u#5`!vf6`!vf2_!vf6_!vf8aO3SDN!teL!#M,$DN!te5e!#5~5c!vx4d!u14!&b<+!#dP5!/t3%DO!toL!#bi$DO!to5k!vV6k!vV2j!vV6j!vV8lO3SDP!teL!#bs$DP!te5r!z>6q!tw4r!z>4pO3SDQ!z>4!%gR$DR!u#4uO3SDS!u#L!#c5$DS!u#5x!vf6x!vf2w!vf6w!vf8yO3SDT!teL!#bo$DT!te5!#yx0!#dt3!zP&{!w24|!uC4!&bN,!#dt6!/tk%DU!u'K!#c5%D!%De2^!$Em1!tM%!$Em0]!$Em/!vj'!$Em6!/tu%DV!teL!#c?$DV!te5:!zR5!$E[-!tw&!%gf1\!%gf$DW!zR3!%gf%DX!u#4=O3SDY!u#L!#cY$DY!u#5@!vf6@!vf2?!vf6?!vf8AO3SDZ!teL!#cO$DZ!te5E!#5j4!'ls-!vx&D!u14!+P@+!#e@5!/t{%D[!toL!#cY$D[!to5K!vV6K!vV2J!vV6J!vV8LO3SD\!teL!#cc$D\!te5S!z>6R!tw4S!z>4QO3SD]!z>4!%hc$D^!u#4VO3SD_!u#L!#c}$D_!u#5Y!vf6Y!vf2X!vf6X!vf8ZO3SD`!teL!#d{$D`!te5^O!#ed'!02y5!sg+!#=k$!tN,!02y33^!$EI1!uY&d!uY2c!uY6c!uY8eO3SDa!uYL!#d/$D!5D]~!t5&!#d/3e!#d/6d!$EI=c!s'$!#cF@b!si%!v]/c!$EI/!/d7'!$EI5e!#c>%!$?eD!uF%!#c>'!$?e2d!%gf?\!#fEC!81f$!$E7,!uN&!%gf&D2Q!#eJ2e!#cc%e!u2L!#cc%e!u25!$E5/!tI&O!vq2N!vq6N!vq8SO3SDf!teL!#c&%f!te5V!#8C4!#ds/!vT%U!u14!+O/+!#ds5e!#c4%g!toL!#c4%g!to5]!vV6]!vV2\!vV6\!vV8bO3SDh!teL!#br%h!te5!#J_0!vD%d!tw4!$j&&D9Q!#dO2e!#bh%i!t[L!#bh%i!t[5j!vB6j!vB2i!vB6i!vB8mO3SDj!teL!#bJ%j!te5!$Dy/!#dOG!vf%o!uC4!+Nu,!#dO6e!#bh%k!u'L!#bh%k!u'5v!vj6v!vj2u!vj6u!vj8zO3SDl!teL!#bN%l!te5}!z-6|!tw4!$i:&D?Q!#d'2e!#bD%m!t[L!#bD%!$=q2d!$E51!tI%!$E50c!$E5/!/`w'!$E55e!#b:%n!teK!#b:&n!te59!#4z4!#d'/!vT$!$EG-!u1&!+Ns+!#d'5e!#bD%o!toL!#bD%o!to5B!vV6B!vV2A!vV6A!vV8EO3SDp!teL!#b&%p!te5H!yr5!$Dk-!tw&!%g>&DEQ!#c_2e!#ax%q!t[L!#ax%q!t[5M!vB6M!vB2L!vB6L!vB8PO3SDr!teL!#aF%r!te5!$De0!#c_X!vx%R!uU4!%gb'O!#c_9e!#ax%s!u?L!#ax%s!u?5Y!v~6Y!v~2X!v~6X!v~8]O3SDt!teL!#a^%t!te5`!zB6_!tw4!%gf&DKQ!#c;2e!#aT%u!t[L!#aT%u!t[5e!vB6e!vB2d!vB6d!vB8hO3SDv!teL!#aJ%v!te5k!#565c!vT4j!u14!+O/+!#c;5e!#aT%w!toL!#aT%w!to5r!vV6r!vV2q!vV6q!vV8uO3SDx!teL!#a:%x!te5x!yr6w!tw4!%gR&DQQ!#bo2e!#a0%y!t[L!#a0%y!t[5}!vB6}!vB2|!vB6!#y/5e!#`j%z!teK!#`j&!$>,2d!$Dy1!#boG!vf$3!uC4!1x9/!#bo5e!#a0%{!u'L!#a0%{!u'5:!vj5!$EI0c!$EI/!/j{'9!vj8=O3SD|!teL!#`n%|!te5@!z-5!$E7-!tw&!%gf&DWQ!#bK2e!#`d%}!t[L!#`d%}!t[5E!vB6E!vB2D!vB6D!vB8HO3SD~!teL!#`Z%~!te5K!#4z4!#bK/!vT%J!u14!+P@+!#bK5e!#`d$E0!toL!#`d$E0!to5S!vV6S!vV2R!vV6R!vV8VO3SE1!teL!#`J$E1!te5Y!yr6X!tw4!#xO&D]Q!#b#2e!#`@$E2!t[L!#`@$E2!t[5^!vB6^!vB2]!vB6]!vB8aO3SE3!teL!#=U$E3!te5dO!#b#'eO2!sg<!#`5$!tN,e!#b#'!#`@l!spmi282m!uC%8i292m1!s2$9o").
Qed.

(** The unfolding lemmas the walk steps the outer loop with.  As in
    [InflateFast.v] these are [reflexivity] rather than [cbn], because
    the arms contain fuelled fixpoints whose literal unfolding is
    exponential. *)
Lemma inf_iter_O : forall c q, inf_iter 0 c q = Some q.
Proof. reflexivity. Qed.

Lemma inf_iter_S :
  forall k c q,
    inf_iter (S k) c q
    = match inf_step c q with InfCont q' => inf_iter k c q' | _ => None end.
Proof. reflexivity. Qed.

Lemma inf_loop_S :
  forall k c q,
    inf_loop (S k) c q
    = match inf_step c q with InfCont q' => inf_loop k c q' | r => Some r end.
Proof. reflexivity. Qed.

Lemma inf_iter_loop :
  forall k n c q q',
    inf_iter k c q = Some q' -> inf_loop (k + n) c q = inf_loop n c q'.
Proof.
  induction k as [|k IH]; intros n c q q' H.
  - rewrite inf_iter_O in H. inversion H; subst. reflexivity.
  - rewrite inf_iter_S in H.
    replace (S k + n)%nat with (S (k + n)) by reflexivity.
    rewrite inf_loop_S.
    destruct (inf_step c q); try discriminate H.
    now apply IH.
Qed.

(** Same three for CODELENS's inner loop. *)
Lemma cl_iter_O : forall t nb tot s, cl_iter 0 t nb tot s = Some s.
Proof. reflexivity. Qed.

Lemma cl_iter_S :
  forall k t nb tot s,
    cl_iter (S k) t nb tot s
    = match cl_step t nb tot s with ClCont s' => cl_iter k t nb tot s' | _ => None end.
Proof. reflexivity. Qed.

Lemma cl_loop_S :
  forall k t nb tot s,
    cl_loop (S k) t nb tot s
    = match cl_step t nb tot s with ClCont s' => cl_loop k t nb tot s' | r => Some r end.
Proof. reflexivity. Qed.

Lemma cl_iter_loop :
  forall k n t nb tot s s',
    cl_iter k t nb tot s = Some s' ->
    cl_loop (k + n) t nb tot s = cl_loop n t nb tot s'.
Proof.
  induction k as [|k IH]; intros n t nb tot s s' H.
  - rewrite cl_iter_O in H. inversion H; subst. reflexivity.
  - rewrite cl_iter_S in H.
    replace (S k + n)%nat with (S (k + n)) by reflexivity.
    rewrite cl_loop_S.
    destruct (cl_step t nb tot s); try discriminate H.
    now apply IH.
Qed.

(** ** Fuel monotonicity and the lexicographic measure

    FUEL MONOTONICITY.  A result obtained at ANY fuel is the result at
    every larger fuel, so a walk may prove termination at whatever bound
    is convenient and transfer it to [inf_fuel]. *)
Lemma inf_loop_fuel_mono :
  forall n n' c q r,
    (n <= n')%nat -> inf_loop n c q = Some r -> inf_loop n' c q = Some r.
Proof.
  induction n as [|n IH]; intros n' c q r Hle H.
  - cbn [inf_loop] in H. discriminate H.
  - destruct n' as [|n']; [lia|].
    rewrite inf_loop_S. rewrite inf_loop_S in H.
    destruct (inf_step c q) eqn:E.
    + apply IH; [lia | exact H].
    + exact H.
    + exact H.
    + exact H.
    + exact H.
Qed.

(** THE MEASURE named in the file header, turned into a definition.

    §3.5's lexicographic pair: the byte/bit budget
    [8 * avail_in + bits + avail_out] strictly decreases on every arm that
    consumes input or produces output, and the epsilon-transitions (the
    arms that only change [mode]) strictly RAISE the mode rank.  [m_val],
    the C enum's own numeric value ([m_val_range]: 16180..16211, so at
    most 32 of them in a row), does NOT have that property -- see
    [InflateThy.inf_rank_is_not_a_measure] and use
    [InflateThy.inf_mrank].  What survives here is the ARITHMETIC:
    [inf_fuel_dominates_rank] is about the width of the interval, so it
    holds for any permutation of it.  [inf_rank] flattens the pair into the single
    [nat] the fuel counts, at 33 trips per unit of budget — exactly the
    33 in [inf_fuel]. *)
Definition inf_budget (q : InfSt) : Z :=
  8 * br_have (q_br q) + br_bits (q_br q) + o_left (q_ob q).

Definition inf_rank (q : InfSt) : nat :=
  Z.to_nat (33 * inf_budget q + (16212 - m_val (q_mode q))).

Lemma m_val_range : forall m, 16180 <= m_val m <= 16211.
Proof. intros m; destruct m; cbn [m_val]; lia. Qed.

(** The fuel [inflate_model] actually picks DOMINATES that rank — which is
    the half of the termination argument that is arithmetic rather than
    per-arm, and the half that a reader is most likely to get wrong (the
    [+1] inside [inf_fuel] is what pays for the 32 mode steps). *)
Lemma inf_fuel_dominates_rank :
  forall q, 0 <= inf_budget q -> (inf_rank q < inf_fuel q)%nat.
Proof.
  intros q Hb. unfold inf_rank, inf_fuel.
  pose proof (m_val_range (q_mode q)) as Hm.
  assert (Hq : inf_budget q
               = 8 * br_have (q_br q) + br_bits (q_br q) + o_left (q_ob q))
    by reflexivity.
  lia.
Qed.

(** NOT PROVED HERE, and deliberately not claimed: the per-arm decrease
    [inf_step c q = InfCont q' -> (inf_rank q' < inf_rank q)%nat].  It is
    one obligation per mode arm (twenty-odd of them), each needing that
    arm's own effect on [br_have]/[br_bits]/[o_left]/[mode], and it is
    round-trip work rather than hygiene.  [inf_rank] and
    [inf_fuel_dominates_rank] fix the shape it has to be proved against,
    so the lanes cannot each pick a different one. *)

(** MATCH's byte-at-a-time copy advances the write cursor by exactly [n]
    and touches nothing below it. *)
Lemma ob_copyn_put :
  forall n win o r, o_put (ob_copyn n win o r) = o_put o + Z.of_nat n.
Proof.
  induction n as [|n IH]; intros win o r; cbn [ob_copyn]; [cbn; lia|].
  rewrite IH. cbn [ob_write o_put]. lia.
Qed.

Lemma ob_copyn_left :
  forall n win o r, o_left (ob_copyn n win o r) = o_left o - Z.of_nat n.
Proof.
  induction n as [|n IH]; intros win o r; cbn [ob_copyn]; [cbn; lia|].
  rewrite IH. cbn [ob_write o_left]. lia.
Qed.

Lemma ob_copyn_below :
  forall n win o r j,
    j < o_put o -> o_buf (ob_copyn n win o r) j = o_buf o j.
Proof.
  induction n as [|n IH]; intros win o r j Hj; cbn [ob_copyn]; [reflexivity|].
  rewrite IH by (cbn [ob_write o_put]; lia).
  cbn [ob_write o_buf]. apply zset_other. lia.
Qed.

(** [zcopy] writes exactly [n] entries and leaves everything else alone —
    the two facts a [WIN_rep] needs across [updatewindow]'s [zmemcpy]s. *)
Lemma zcopy_miss :
  forall n dst di src si j,
    (forall m, (m < n)%nat -> j <> di + Z.of_nat m) ->
    zcopy n dst di src si j = dst j.
Proof.
  induction n as [|n IH]; intros dst di src si j Hm; cbn [zcopy]; [reflexivity|].
  rewrite IH.
  - apply zset_other. intros ->. apply (Hm 0%nat); lia.
  - intros m Hlt. specialize (Hm (S m) ltac:(lia)). lia.
Qed.

Lemma zcopy_hit :
  forall n dst di src si m,
    (m < n)%nat ->
    zcopy n dst di src si (di + Z.of_nat m) = src (si + Z.of_nat m).
Proof.
  induction n as [|n IH]; intros dst di src si m Hm; [lia|]. cbn [zcopy].
  destruct m as [|m'].
  - replace (di + Z.of_nat 0) with di by lia.
    rewrite zcopy_miss by (intros k Hk; lia).
    replace (si + Z.of_nat 0) with si by lia.
    apply zset_same.
  - replace (di + Z.of_nat (S m')) with (di + 1 + Z.of_nat m') by lia.
    rewrite IH by lia. f_equal; lia.
Qed.

(** [zfill] likewise — CODELENS's [while (copy--) lens[have++] = len]. *)
Lemma zfill_miss :
  forall n a i v j,
    (forall m, (m < n)%nat -> j <> i + Z.of_nat m) ->
    zfill n a i v j = a j.
Proof.
  induction n as [|n IH]; intros a i v j Hm; cbn [zfill]; [reflexivity|].
  rewrite IH.
  - apply zset_other. intros ->. apply (Hm 0%nat); lia.
  - intros m Hlt. specialize (Hm (S m) ltac:(lia)). lia.
Qed.

Lemma zfill_hit :
  forall n a i v m, (m < n)%nat -> zfill n a i v (i + Z.of_nat m) = v.
Proof.
  induction n as [|n IH]; intros a i v m Hm; [lia|]. cbn [zfill].
  destruct m as [|m'].
  - replace (i + Z.of_nat 0) with i by lia.
    rewrite zfill_miss by (intros k Hk; lia). apply zset_same.
  - replace (i + Z.of_nat (S m')) with (i + 1 + Z.of_nat m') by lia.
    apply IH; lia.
Qed.

(** [zcopy] / [zfill] as RANGE facts.  The [_miss] lemmas above are
    pointwise with a per-index side condition; every window invariant
    wants the window, and [Base]'s [arr_eq_on] is the shape the rest of
    the tree composes with. *)
Lemma zcopy_arr_eq_on :
  forall n dst di src si lo hi,
    (forall m, (m < n)%nat -> ~ (lo <= di + Z.of_nat m < hi)) ->
    arr_eq_on (zcopy n dst di src si) dst lo hi.
Proof.
  intros n dst di src si lo hi Hmiss j Hj.
  apply zcopy_miss. intros m Hm Heq. apply (Hmiss m Hm). now rewrite <- Heq.
Qed.

Lemma zcopy_arr_eq_on_below :
  forall n dst di src si lo,
    arr_eq_on (zcopy n dst di src si) dst lo di.
Proof.
  intros n dst di src si lo. apply zcopy_arr_eq_on.
  intros m Hm [H1 H2]. lia.
Qed.

Lemma zfill_arr_eq_on :
  forall n a i v lo hi,
    (forall m, (m < n)%nat -> ~ (lo <= i + Z.of_nat m < hi)) ->
    arr_eq_on (zfill n a i v) a lo hi.
Proof.
  intros n a i v lo hi Hmiss j Hj.
  apply zfill_miss. intros m Hm Heq. apply (Hmiss m Hm). now rewrite <- Heq.
Qed.

Lemma zfill_arr_eq_on_below :
  forall n a i v lo, arr_eq_on (zfill n a i v) a lo i.
Proof.
  intros n a i v lo. apply zfill_arr_eq_on. intros m Hm [H1 H2]. lia.
Qed.

(** The configuration libpng asks for, pinned.  [png_inflate_claim]
    ([pngrutil.c:415]) calls [inflateInit2(&zstream, 0)] and, on every
    later chunk, [inflateReset2(&zstream, 0)] ([:406]); [inflateReset2]
    turns [windowBits = 0] into [wrap = (0 >> 4) + 5 = 5] and
    [wbits = 0 & 15 = 0] ([inflate.c:155-159]).  Those two numbers are
    what make the eight gzip arms unreachable ([wrap & 2 = 0]) and the
    window size header-driven rather than a constant 32768.  Independent
    of whatever the allocator left in the fresh state.

    Corroborated on the delivered binary: all 6580 recorded [inflate]
    calls with a non-NULL state have [wrap = 5] and [sane = 1], and
    [wsize] ranges over 256..32768 rather than being constant. *)
Lemma png_inflate_claim_config :
  forall g z,
    match inflateInit2 z g 0 with
    | Some (_, s) =>
        h_wrap (s_hdr s) = 5
        /\ Z.land (h_wrap (s_hdr s)) 2 = 0     (* no gzip: FLAGS.. are dead *)
        /\ Z.land (h_wrap (s_hdr s)) 1 = 1     (* the zlib header IS checked *)
        /\ Z.land (h_wrap (s_hdr s)) 4 = 4     (* the ADLER trailer IS checked *)
        /\ w_wbits (s_win s) = 0               (* window size from the header *)
        /\ h_mode (s_hdr s) = M_HEAD
        /\ h_flags (s_hdr s) = -1
        /\ h_dmax (s_hdr s) = 32768
        /\ h_head (s_hdr s) = 0                (* inflateGetHeader arms dead *)
        /\ t_sane (s_tab s) = 1                (* MATCH's sane arm dead *)
        /\ u_back (s_cur s) = -1
        /\ w_wsize (s_win s) = 0
        /\ w_alloc (s_win s) = false
    | None => False
    end.
Proof. intros g z. cbn. repeat split. Qed.

(** ** Cross-validation of [inffixed.h] against [Inftrees]

    [makefixed] ([inflate.c:311-347]) is what generated [inffixed.h], and
    it does NOT print [inflate_table]'s output verbatim: line 328 is

<<
        printf("{%u,%u,%d}", (low & 127) == 99 ? 64 : state.lencode[low].op,
               state.lencode[low].bits, state.lencode[low].val);
>>

    so the four slots with [(low & 127) == 99] get [op = 64] instead of
    what [inflate_table] computed.  Those are the root-table entries for
    the unused length symbols 286 and 287, whose [op] comes from
    [inftrees.c:60]'s deliberate garbage [lext[29] = 203] and
    [lext[30] = 77].  A [-DBUILDFIXED] build would therefore hold
    DIFFERENT BYTES in those four entries than the shipped
    [inffixed.h]-using build does — which is exactly why the
    transcription above carries [inffixed.h]'s literals and not a call to
    [it_model].

    These three [vm_compute] facts pin all of it, and tie this file's
    tables to the already binary-validated [Spec/PngModel/Inftrees.v]. *)

Definition fixed_lens_l : zarr :=
  fun i => if Z.ltb i 144 then 8 else if Z.ltb i 256 then 9
           else if Z.ltb i 280 then 7 else 8.
Definition fixed_lens_d : zarr := fun _ => 5.

(** [inflate.c:264-271] then [:277-279]: the two [inflate_table] calls a
    [BUILDFIXED] build would make.  Both succeed, with the root sizes and
    entry counts [fixedtables] hard-codes. *)
Lemma fixedtables_shape :
  match it_model CT_LENS fixed_lens_l 288 9 tnone,
        it_model CT_DISTS fixed_lens_d 32 5 tnone with
  | Some ol, Some od =>
      (o_ret ol, o_bits ol, o_used ol, o_ret od, o_bits od, o_used od)
      = (0, 9, 512, 0, 5, 32)
  | _, _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** [distfix] IS [inflate_table]'s output — no symbol of the fixed
    distance code is unused, so [makefixed]'s patch never fires there. *)
Lemma distfix_is_inflate_table :
  match it_model CT_DISTS fixed_lens_d 32 5 tnone with
  | Some o => forallb (fun k => code_eqb (o_tbl o (Z.of_nat k))
                                         (distfix (Z.of_nat k)))
                      (seq 0 32) = true
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** [lenfix] agrees with [inflate_table] EXCEPT at exactly the four
    [(low & 127) == 99] slots, where [inffixed.h] has [op = 64] and
    [inflate_table] would have [lext[29] = 203] / [lext[30] = 77]. *)
Lemma lenfix_differs_only_at_makefixed_patch :
  match it_model CT_LENS fixed_lens_l 288 9 tnone with
  | Some o =>
      filter (fun k => negb (code_eqb (o_tbl o (Z.of_nat k))
                                      (lenfix (Z.of_nat k))))
             (seq 0 512)
      = [99; 227; 355; 483]%nat
      /\ map (fun k => (c_op (o_tbl o (Z.of_nat k)), c_op (lenfix (Z.of_nat k)),
                        c_bits (lenfix (Z.of_nat k)), c_val (lenfix (Z.of_nat k))))
             [99; 227; 355; 483]%nat
         = [(203, 64, 8, 0); (77, 64, 8, 0); (203, 64, 8, 0); (77, 64, 8, 0)]
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

(** ...and the patch is not observable through the decoder: 203, 77 and
    64 all have bit 6 set and bits 4,5 clear and the high nibble nonzero,
    so LEN ([inflate.c:1041], [:1059], [:1065]) and [inflate_fast]
    ([inffast.c:118], [:251], [:263]) take the same
    "invalid literal/length code" branch on all three.  The bytes differ,
    the behaviour does not — which is why the machine-level walk must use
    [lenfix] but the round-trip theorem need not care. *)
Lemma makefixed_patch_decodes_the_same :
  forallb (fun op => (negb (Z.eqb (Z.land op 240) 0))     (* not a sub-table *)
                     && Z.eqb (Z.land op 16) 0            (* not a length base *)
                     && Z.eqb (Z.land op 32) 0            (* not end-of-block *)
                     && negb (Z.eqb (Z.land op 64) 0))    (* invalid code *)
          [203; 77; 64] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** gzip-arm controls (2026-08-19 Q3 extension)

    Differentially validated against zlib-1.3.1 ITSELF (the shipped
    problem source compiled host-side; harness
    [a working folder]): every vector below was run
    through the real [inflate()] with the same windowBits/flush/cap, and
    (rc, total_in, output) agree exactly — including the four rejection
    paths and the fully-loaded header that walks all eight arms.  The
    plumbing mirrors [Codec.z_fresh]/[state_fresh] (not imported: Codec
    Requires THIS file). *)

Definition gzctl_state0 : IState :=
  {| s_hdr := {| h_mode := M_HEAD; h_last := 0; h_wrap := 0; h_havedict := 0;
                 h_flags := 0; h_dmax := 0; h_check := 0; h_total := 0;
                 h_head := 0 |};
     s_win := {| w_wbits := 0; w_wsize := 0; w_whave := 0; w_wnext := 0;
                 w_alloc := false; w_win := zzero |};
     s_cur := {| u_length := 0; u_offset := 0; u_extra := 0; u_back := 0;
                 u_was := 0 |};
     s_tab := {| t_lencode := TRcodes 0; t_distcode := TRcodes 0;
                 t_lenbits := 0; t_distbits := 0; t_next := 0;
                 t_codes := tnone; t_sane := 0 |};
     s_bld := {| b_ncode := 0; b_nlen := 0; b_ndist := 0; b_have := 0;
                 b_lens := zlist []; b_work := zlist [] |};
     s_hold := 0; s_bits := 0 |}.

Definition gzctl_z0 : Strm :=
  {| z_tin := 0; z_tout := 0; z_adler := 0; z_dtype := 0; z_msg := 0 |}.

(** One [inflate] call on a fresh stream: (ret, consumed, out). *)
Definition gzctl (flush wb availin cap : Z) (enc : list Z)
  : option (Z * Z * list Z) :=
  match inflateInit2 gzctl_z0 gzctl_state0 wb with
  | None => None
  | Some (z, s) =>
      match inflate_model {| g_st := s; g_state_null := false; g_z := z;
                             g_inbuf := zlist enc; g_next_in := 0;
                             g_avail_in := availin; g_in_null := false;
                             g_outbuf := zzero; g_next_out := 0;
                             g_avail_out := cap; g_out_null := false;
                             g_flush := flush; g_walloc := true;
                             g_wfresh := zzero |} with
      | None => None
      | Some r => Some (r_ret r, availin - br_have (q_br (r_q r)),
                        ob_slice (q_ob (r_q r)) 0 (o_put (q_ob (r_q r))))
      end
  end.

(** The (9,31) level-9 stream for input "H" — [Deflate.v]'s
    [gzip_stream_level9_H], byte-validated there. *)
Definition gzctl_basic : list Z :=
  [31;139;8;0;0;0;0;0;2;3; 243;0;0; 47;38;5;170; 1;0;0;0].

(** deflateSetHeader-generated (real zlib): FLG = 0x1f
    (FTEXT|FHCRC|FEXTRA|FNAME|FCOMMENT), MTIME 0x01020304, XLEN 3 extra
    aa bb cc, name "nm", comment "cm", header CRC16 0x2eb1 — walks
    FLAGS/TIME/OS/EXLEN/EXTRA/NAME/COMMENT/HCRC in one call. *)
Definition gzctl_loaded : list Z :=
  [31;139;8;31; 4;3;2;1; 2;3; 3;0; 170;187;204; 110;109;0; 99;109;0; 177;46;
   243;0;0; 47;38;5;170; 1;0;0;0].

(** zlib-1.3.1: rc=1 totin=21 out="H" — and via wb 47 auto-detect. *)
Example gz_rt_basic : gzctl 4 31 21 16 gzctl_basic = Some (1, 21, [72]).
Proof. vm_compute. reflexivity. Qed.
Example gz_rt_auto : gzctl 4 47 21 16 gzctl_basic = Some (1, 21, [72]).
Proof. vm_compute. reflexivity. Qed.

(** zlib-1.3.1: rc=0 totin=2 — magic consumed, FLAGS starves, clean
    inf_leave. *)
Example gz_partial_magic : gzctl 0 47 2 16 [31;139] = Some (0, 2, []).
Proof. vm_compute. reflexivity. Qed.

(** zlib-1.3.1: rc=-3 "unknown compression method" / "unknown header
    flags set" — FLAGS' two BAD exits. *)
Example gz_bad_cm : gzctl 0 47 4 16 [31;139;7;0] = Some (-3, 4, []).
Proof. vm_compute. reflexivity. Qed.
Example gz_bad_flags : gzctl 0 47 4 16 [31;139;8;224] = Some (-3, 4, []).
Proof. vm_compute. reflexivity. Qed.

(** zlib-1.3.1: rc=-3 "incorrect data check" (CRC32 corrupted, totin 17)
    / "incorrect length check" (ISIZE corrupted, totin 21) — the gzip
    sides of CHECK and LENGTH. *)
Example gz_bad_crc32 :
  gzctl 4 31 21 16 [31;139;8;0;0;0;0;0;2;3; 243;0;0; 47;38;5;171; 1;0;0;0]
  = Some (-3, 17, [72]).
Proof. vm_compute. reflexivity. Qed.
Example gz_bad_isize :
  gzctl 4 31 21 16 [31;139;8;0;0;0;0;0;2;3; 243;0;0; 47;38;5;170; 2;0;0;0]
  = Some (-3, 21, [72]).
Proof. vm_compute. reflexivity. Qed.

(** zlib-1.3.1: rc=1 totin=34 out="H" through ALL EIGHT arms; corrupting
    the header CRC16 gives rc=-3 "header crc mismatch" at totin=23. *)
Example gz_loaded_header_all_arms :
  gzctl 4 31 34 16 gzctl_loaded = Some (1, 34, [72]).
Proof. vm_compute. reflexivity. Qed.
Example gz_bad_hcrc :
  gzctl 4 31 34 16 (firstn 21 gzctl_loaded ++ [178;46] ++ skipn 23 gzctl_loaded)
  = Some (-3, 23, []).
Proof. vm_compute. reflexivity. Qed.

(** Cross-call re-entry through the header arms: the loaded stream split
    mid-MTIME (after byte 5).  Call 1 leaves inside TIME with the partial
    accumulator ([inf_nb] keeps it); call 2 finishes.  zlib-1.3.1
    byte-at-a-time chunking agrees (final rc=1, out="H"). *)
Example gz_split_reentry :
  match inflateInit2 gzctl_z0 gzctl_state0 31 with
  | None => False
  | Some (z, s) =>
      match inflate_model {| g_st := s; g_state_null := false; g_z := z;
                             g_inbuf := zlist (firstn 5 gzctl_loaded);
                             g_next_in := 0; g_avail_in := 5;
                             g_in_null := false;
                             g_outbuf := zzero; g_next_out := 0;
                             g_avail_out := 16; g_out_null := false;
                             g_flush := 0; g_walloc := true;
                             g_wfresh := zzero |} with
      | None => False
      | Some r1 =>
          match inflate_model {| g_st := q_st (r_q r1); g_state_null := false;
                                 g_z := q_z (r_q r1);
                                 g_inbuf := zlist (skipn 5 gzctl_loaded);
                                 g_next_in := 0; g_avail_in := 29;
                                 g_in_null := false;
                                 g_outbuf := zzero; g_next_out := 0;
                                 g_avail_out := 16; g_out_null := false;
                                 g_flush := 4; g_walloc := true;
                                 g_wfresh := zzero |} with
          | None => False
          | Some r2 =>
              (r_ret r1, r_ret r2,
               ob_slice (q_ob (r_q r2)) 0 (o_put (q_ob (r_q r2))))
              = (0, 1, [72])
          end
      end
  end.
Proof. vm_compute. reflexivity. Qed.
