(** * Gz.GzContracts — the machine contracts of the gz API (steps c1 and c2), over symbolic addresses
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    One statement per gz function the harness calls (gzlib.c, gzwrite.c, gzclose.c; gzread.c is c4,
    gzprintf c3), in the submission-5 machine framework ([Spec.Monad.implM] over the model's monad):
    a call of the function's entry with the C arguments in a0..a3 runs the model's action from the
    state [s], and returns to [ra] with the callee-saved registers kept, the C result in a0, and the
    gzFile's memory related to the model's result by [GzRel.gzf_rel].

    Everything the instance decides is a section variable, so the statements are ready to instantiate:
    - where each function is ([pc_of]; [gzio_pc] below is gzio_fuzzer's issued link, from port-large's
      nostrip rebuild, port/reloc/gzio/gzio.nm) and how much stack it may use below [sp] ([stack_of]);
    - the model's effects ([gops], run on [gfuel]) and the instance's representation of a handle
      ([addr], [zrd] / [zri], the stream counters and allocations, as in [GzRel]);
    - [env]: the rest of the world while a gz handle [f] is live (the heap with what [f] owns,
      [GzRel.gz_allocs], the
      statics, the stack from [lo] up, the thread pointer); the client resources [Cl] are whatever
      the caller keeps there (for submission 5's framework: its live blocks, the stack top, the
      canary);
    - [frame]: what a call leaves alone: the client's memory, except the intervals [X] the call
      writes for the client ([gzerror]'s [*errnum]); [client] says which memory is the caller's own,
      so a call may write it.

    The model is unbounded where C is 64-bit: [gz_ok] says a handle's fields hold values of their C
    types, and [gz_room] that the position has room for the call's bytes (2^62, far above what the
    harness reaches); a contract asks for both and gives [gz_ok] back.

    Not here: the internal functions ([gz_open], [gz_error], [gz_init], [gz_comp], [gz_zero],
    [gz_write]) get their contracts with their proofs; the zlib and musl callees' contracts are the
    instance's (submission 5's machine deflate plus the gzip-wrapper items, port-small's musl
    wrappers).  The harness keeps no value in an FP register across a gz call (its only FP code
    is the double it passes to gzprintf, in fa5), so the FP registers and fcsr are not kept, as in
    submission 5's library contracts. *)

(* Modified by Theorem Labs, 2026-12. Use the shared retained intervals of a gzip handle. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.Contracts.Framework Require Retained.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzClose GzRel.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** A C [int] / [long] in a register: sign-extended to 64 bits. *)
Definition gzw (v : Z) : word := wz (v mod 2 ^ 64).

(* ------------------------------------------------------------------------- *)
(* Where the gz functions are                                                *)
(* ------------------------------------------------------------------------- *)

(** Every gz function of the binary (gzwrite, gztell64, gzoffset64, gz_reset, gz_load and gz_skip
    have no symbol: the link drops gzwrite, which nothing calls, and the others are inlined). *)
Inductive gz_fn : Type :=
(* c1, gzlib.c and gzclose.c *)
| FGzopen | FGz_open | FGzbuffer | FGzrewind | FGzseek64 | FGz_error | FGzseek | FGztell | FGzoffset
| FGzeof | FGzerror | FGzclearerr | FGzclose
(* c2, gzwrite.c *)
| FGz_write | FGzfwrite | FGzputc | FGz_zero | FGzputs | FGz_init | FGz_comp | FGzflush | FGzsetparams
| FGzclose_w
(* c3, gzprintf *)
| FGzvprintf | FGzprintf
(* c4, gzread.c *)
| FGzread | FGz_read | FGzfread | FGzgetc | FGzgetc_ | FGzungetc | FGz_look | FGzgets | FGz_fetch
| FGzdirect | FGzclose_r | FGz_decomp | FGz_avail.

(** gzio_fuzzer's issued link (port/reloc/gzio/gzio.nm: the     rebuild at b0f5dcad88ab, whose
    stripped flavour loads the issued image byte for byte).
    zlib 1.4 (       , 2026-11-07): every entry moved to the issued 1.4 link, read from the symbolized 1.4 build
    (wt-14-sym/build/riscv64/zlib-gzio_fuzzer-repro, whose .text equals the issued binary's byte for byte);
    1.3.1's entries in the comments. *)
Definition gzio_pc (f : gz_fn) : Z :=
  match f with
  | FGzopen => (symaddr Symbols.Plain.s_gzopen) | FGz_open => (symaddr Symbols.Plain.s_gz_open) | FGzbuffer => (symaddr (Symbols.Plain.s_gz_comp + 0x15c)%Z) | FGzrewind => (symaddr (Symbols.Plain.s_gz_comp + 0xa4)%Z)
  | FGzseek64 => (symaddr (Symbols.Plain.s_gz_comp + 0x21c)%Z) | FGz_error => (symaddr Symbols.Plain.s_gz_error) | FGzseek => (symaddr (Symbols.Plain.s_gz_open + 0x1c4)%Z) | FGztell => (symaddr (Symbols.Plain.s_gz_open + 0x1c8)%Z)
  | FGzoffset => (symaddr (Symbols.Plain.s_gz_open + 0x2ec)%Z) | FGzeof => (symaddr (Symbols.Plain.s_gz_open + 0x1bc)%Z) | FGzerror => (symaddr Symbols.Plain.s_gzerror) | FGzclearerr => (symaddr (Symbols.Plain.s_gz_open + 0x23c)%Z)
  | FGzclose => (symaddr Symbols.Plain.s_gzclose)
  | FGz_write => (symaddr Symbols.Plain.s_gz_write) | FGzfwrite => (symaddr (Symbols.Plain.s_deflateInit2_ + 0x34)%Z) | FGzputc => (symaddr (Symbols.Plain.s_deflateInit2_ + 0xd8)%Z) | FGz_zero => (symaddr Symbols.Plain.s_gz_zero)
  | FGzputs => (symaddr (Symbols.Plain.s_deflateEnd + 0x8)%Z) | FGz_init => (symaddr Symbols.Plain.s_gz_init) | FGz_comp => (symaddr Symbols.Plain.s_gz_comp) | FGzflush => (symaddr (Symbols.Plain.s_deflateResetKeep + 0x94)%Z)
  | FGzsetparams => (symaddr (Symbols.Plain.s_deflate + 0xc)%Z) | FGzclose_w => (symaddr Symbols.Plain.s_gzclose_w)
  | FGzvprintf => (symaddr (Symbols.Plain.s_deflateEnd + 0xb0)%Z) | FGzprintf => (symaddr (Symbols.Plain.s_deflateResetKeep + 0x5c)%Z)
  | FGzread => (symaddr Symbols.Plain.s_gzread) | FGz_read => (symaddr Symbols.Plain.s_gz_read) | FGzfread => (symaddr (Symbols.Plain.s_inflate + 0x4c4)%Z) | FGzgetc => (symaddr (Symbols.Plain.s_inflate + 0x560)%Z)
  | FGzgetc_ => (symaddr (Symbols.Plain.s_inflate + 0x274)%Z) | FGzungetc => (symaddr (Symbols.Plain.s_inflate + 0x678)%Z) | FGz_look => (symaddr Symbols.Plain.s_gz_look) | FGzgets => (symaddr (Symbols.Plain.s_inflate + 0xa64)%Z)
  | FGz_fetch => (symaddr Symbols.Plain.s_gz_fetch) | FGzdirect => (symaddr (Symbols.Plain.s_inflate + 0xd90)%Z) | FGzclose_r => (symaddr Symbols.Plain.s_gzclose_r) | FGz_decomp => (symaddr Symbols.Plain.s_gz_decomp)
  | FGz_avail => (symaddr Symbols.Plain.s_gz_avail)
  end.

(** The callees of the c1/c2 functions in the same link (zlib's deflate entry points, musl). *)
Inductive gz_callee : Type :=
| CDeflateInit2_ | CDeflate | CDeflateReset | CDeflateParams | CDeflateEnd
| CInflateEnd
| COpen | CClose | CLseek | CWrite | CMalloc | CFree | CSnprintf | CStrlen | CMemcpy | CMemset
| CStrerror | CErrno_location.

(* zlib 1.4 (       , 2026-11-07): the issued 1.4 link, as gzio_pc; 1.3.1's entries in the comments *)
Definition gzio_callee_pc (c : gz_callee) : Z :=
  match c with
  | CDeflateInit2_ => (symaddr Symbols.Plain.s_deflateInit2_) | CDeflate => (symaddr Symbols.Plain.s_deflate) | CDeflateReset => (symaddr Symbols.Plain.s_deflateReset)
  | CDeflateParams => (symaddr (Symbols.Plain.s_deflate + 0xbc4)%Z) | CDeflateEnd => (symaddr Symbols.Plain.s_deflateEnd)
  | CInflateEnd => (symaddr Symbols.Plain.s_inflateEnd)
  | COpen => (symaddr Symbols.Plain.s_open) | CClose => (symaddr Symbols.Plain.s_close) | CLseek => (symaddr Symbols.Plain.s___lseek) | CWrite => (symaddr Symbols.Plain.s_write)
  | CMalloc => (symaddr Symbols.Plain.s_default_malloc) | CFree => (symaddr Symbols.Plain.s_free) | CSnprintf => (symaddr Symbols.Plain.s_snprintf) | CStrlen => (symaddr Symbols.Plain.s_strlen)
  | CMemcpy => (symaddr Symbols.Plain.s_memcpy) | CMemset => (symaddr Symbols.Plain.s_memset) | CStrerror => (symaddr Symbols.Plain.s_strerror) | CErrno_location => (symaddr Symbols.Plain.s____errno_location)
  end.

(* ------------------------------------------------------------------------- *)
(* Handles: C ranges and room                                                *)
(* ------------------------------------------------------------------------- *)

(** The offset [x.pos] stays below this, and so does it with a pending [skip] ([gz_room]; z_off64_t is 64-bit;
    the harness writes a few KiB).  A pending [skip] alone may exceed it on a read handle: gzseek's skip is the
    target minus [x.pos], and [x.pos] can be negative after gzungetc. *)
Definition POS_MAX : Z := 2 ^ 62.

Definition in_int (v : Z) : Prop := - 2 ^ 31 <= v < 2 ^ 31.

Section Ok.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

(** The fields hold values of their C types; the buffers have their allocated lengths (writing: [in]
    double size for gzprintf; reading: [out] double size). [want] is at most 32256, so every buffer malloc
    (want, and want * 2 = 64512) stays within the ASan runtime's flat-charge range (gap (e); gzopen sets 8192,
    gzbuffer at most 255 in the harness). *)
Definition gz_ok (g : G) : Prop :=
  0 <= x_have (g_x g) < 2 ^ 31 /\ 0 <= x_next (g_x g) <= 2 * g_size g /\ - POS_MAX <= x_pos (g_x g) <= POS_MAX
  /\ in_int (g_mode g) /\ in_int (g_fd g) /\ 0 <= g_size g < 2 ^ 31 /\ 8 <= g_want g <= 32256
  /\ in_int (g_direct g) /\ in_int (g_how g) /\ 0 <= g_start g < 2 ^ 63 /\ in_int (g_eof g)
  /\ in_int (g_past g) /\ in_int (g_level g) /\ in_int (g_strategy g) /\ in_int (g_reset g)
  (* 1.4 (        04:10Z, TL 04:10Z s2, amend path): the ghost seek is [skip <> 0], the law every 1.4 store keeps
     (set_skip14); it replaces 1.3.1's [in_int (g_seek g)] in place, which it implies (gz_seek_int), so the
     conjuncts keep their positions *)
  /\ 0 <= g_skip g < 2 ^ 63 /\ g_seek g = (if g_skip g =? 0 then 0 else 1) /\ in_int (g_err g)
  /\ 0 <= s_ain (g_strm g) < 2 ^ 32 /\ 0 <= s_nout (g_strm g) <= 2 * g_size g
  (* avail_out: a uInt; a write handle keeps it within its buffers, a read handle may leave gz_read's direct branch
     with up to the caller's count (HNE-3 R0,         10:47Z) *)
  /\ (0 <= s_aout (g_strm g) < 2 ^ 32 /\ (g_mode g <> GZ_READ -> s_aout (g_strm g) <= 2 * g_size g))
  /\ (g_size g <> 0 -> zlen (b_data (g_in g)) = (if g_mode g =? GZ_READ then 1 else 2) * g_size g)
  /\ (out_live g -> zlen (b_data (g_out g)) = (if g_mode g =? GZ_READ then 2 else 1) * g_size g)
  /\ Forall (fun c => 0 < c < 256) (snd (g_path g)) /\ zlen (snd (g_path g)) < 32
  (* zlib 1.4 (               11:10Z on g-residue's 11:03Z finding, choice (a)): again is a C int; 1.4's API
     entries test it as one (lw 76; beqz), so the model's [g_again g =? 0] needs the range *)
  /\ in_int (g_again g).

(** The position (with a pending seek) has room for [k] more bytes. *)
Definition gz_room (f : option G) (k : Z) : Prop :=
  forall g, f = Some g -> x_pos (g_x g) + (if g_seek g =? 0 then 0 else g_skip g) + k <= POS_MAX.

(** [gz_room]'s measure: the position, with a pending seek counted. *)
Definition gz_used (g : G) : Z := x_pos (g_x g) + (if g_seek g =? 0 then 0 else g_skip g).

(** 1.4 (amend path): gz_ok's seek law, its 1.3.1 consequence, and what it gives gztell: with the law, a pending
    skip is counted exactly when it is not 0, so [gz_used] is [x.pos + skip] and [gz_room] bounds [x.pos + skip]. *)
Lemma gz_ok_seek : forall g : G, gz_ok g -> g_seek g = (if g_skip g =? 0 then 0 else 1).
Proof. intros g H. unfold gz_ok in H. tauto. Qed.

Lemma gz_seek_int : forall g : G, g_seek g = (if g_skip g =? 0 then 0 else 1) -> in_int (g_seek g).
Proof. intros g H. rewrite H. unfold in_int. destruct (g_skip g =? 0); lia. Qed.

Lemma gz_used_ok : forall g : G, gz_ok g -> gz_used g = x_pos (g_x g) + g_skip g.
Proof.
  intros g H. pose proof (gz_ok_seek g H) as E. unfold gz_used. rewrite E.
  destruct (Z.eqb_spec (g_skip g) 0) as [Z0|NZ]; cbn [Z.eqb]; [rewrite Z0; lia | reflexivity].
Qed.

Lemma gz_room_ok : forall (g : G) k, gz_ok g -> gz_room (Some g) k -> x_pos (g_x g) + g_skip g + k <= POS_MAX.
Proof.
  intros g k H R. pose proof (R g eq_refl) as R'. pose proof (gz_used_ok g H) as U. unfold gz_used in U. lia.
Qed.

(** What an API call other than gzclose does to a handle: a live one stays live, its mode and fd stay, its
    [gz_used] grows by at most [k] (so a caller carries [gz_room] from one call to the next, and a read
    handle's file stays the one [rd_eof] speaks of; a negative [gz_used], after gzungetc, counts as 0: gzrewind
    goes back to 0), and [x.pos] drops by at most 1 below min(0, old) (only gzungetc lowers it, by one; the caller
    carries the lower room the same way). *)
Definition gz_step (f f' : option G) (k : Z) : Prop :=
  (f' = None -> f = None)
  /\ forall g g', f = Some g -> f' = Some g' ->
       g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ gz_used g' <= Z.max 0 (gz_used g) + k
       /\ Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g').

(** gzopen's handles read or write (append writes), the only modes gzclose frees. *)
Definition mode_ok (f : option G) : Prop :=
  forall g, f = Some g -> g_mode g = GZ_READ \/ g_mode g = GZ_WRITE.

(** A handle as gzopen returns it: [mode_ok], position 0, no seek pending. *)
Definition open_ok (f : option G) : Prop :=
  mode_ok f /\ forall g, f = Some g -> gz_used g = 0 /\ x_pos (g_x g) = 0.

Lemma gz_step_same : forall f k, 0 <= k -> gz_step f f k.
Proof.
  intros f k Hk. split; [exact (fun E => E)|].
  intros g g' E1 E2. rewrite E1 in E2. inversion E2; subst. repeat (split; [reflexivity|]). lia.
Qed.

(** A write handle before its first allocation ([size] = 0) has no input pending and no stream state (what
    gz_init needs; its failures keep it); a direct write never has [out] or a stream (gz_init allocates them only
    when compressing), at any size (port-design: gzclose_w frees neither for it). *)
Definition fresh_ok (g : G) : Prop :=
  (g_size g = 0 -> s_ain (g_strm g) = 0 /\ s_z (g_strm g) = ZNone)
  /\ (g_direct g <> 0 -> b_ptr (g_out g) = None /\ s_z (g_strm g) = ZNone).

(** A held message is short: gz_error's "path: msg", the path under 32 bytes and the message at most 46
    ([gz_error_stmt]'s premises), so at most 79 bytes (        msg_short, TL 17:19Z item 1: minigzip's error()
    fprintf prints it, and musl's printf fails past INT_MAX). *)
(** Stated over the message field itself, so that a handle's setters reduce away under cbn and conversion compares
    messages, not whole handles. *)
Definition msg_short_m (o : option (ptr * list Z)) : Prop :=
  forall p bs, o = Some (p, bs) -> zlen bs <= 79 /\ Forall (fun c => 0 < c < 256) bs.
Definition msg_short (g : G) : Prop := msg_short_m (g_msg g).

(** A Z_MEM_ERROR state has no message (gz_error drops an old message without freeing it then); a message is short
    (msg_short,         2026-11-03). *)
Definition msg_ok (g : G) : Prop := (g_err g = Z_MEM_ERROR -> g_msg g = None) /\ msg_short_m (g_msg g).

(** A compressing write's [out]: [x.next <= next_out] and [next_out + avail_out = out + size]. *)
Definition out_ok (g : G) : Prop :=
  comp_live g -> 0 <= x_next (g_x g) <= s_nout (g_strm g) /\ 0 <= s_aout (g_strm g)
                 /\ s_nout (g_strm g) + s_aout (g_strm g) = g_size g.

(** The write side's invariant at the API: a fresh handle is fresh, the pending input (if any: see
    [room_ok]) leaves room in [in], and it is in [in] (a caller's buffer is pending only inside gz_write),
    from its start (whenever C adds input with none pending, it first points next_in at [in]).
    zlib 1.4 (               12:2xZ on g-residue's 12:01Z finding 4): the src clause holds with no input pending
    too, since 1.4's gz_write points next_in back at [in] on every exit of its direct loop (GzWrite.gz_wdir_loop /
    gz_write), so a caller's buffer never outlives the call; gz_vacate reads next_in at avail_in = 0.
    Position unchanged (the third conjunct); only its premise is gone.
    zlib 1.4 (               12:3xZ on g-residue's 12:22Z addendum, TL 12:24Z s1): APPENDED last, the size clause
    er_api already carries for read handles, [g_size g = 0 \/ g_size g = g_want g]: gz_init sets size to want, and
    gzbuffer, the only setter of want, refuses once size is not 0; gzvprintf's second vacate reads it for
    [avail_in < 2^31]. *)
Definition wr_api (g : G) : Prop :=
  g_mode g = GZ_WRITE ->
  fresh_ok g /\ (g_size g <> 0 -> s_ain (g_strm g) <> 0 -> in_off g + s_ain (g_strm g) <= g_size g)
  /\ (exists off, s_src (g_strm g) = SrcIn off)
  /\ msg_ok g /\ out_ok g
  /\ (s_ain (g_strm g) <> 0 -> in_off g = 0)
  /\ (g_size g = 0 \/ g_size g = g_want g).

(** No caller buffer is pending: any input is in [in] (in either mode; gz_write's direct branch hands
    gz_comp a caller's buffer, but only inside gz_write). *)
Definition src_ok (g : G) : Prop := s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off.

(** The read side's invariant at the API (pc-inflate's [GzR.GzReadContracts.gz_er], per handle).
    1.4 (         , TL 05:39Z s3,        's 05:36Z sketch): a 'G' read handle opens with direct -1 (GzLib.gz_open);
    its first look takes the gzip-only branch (gz_look: how GZIP, direct 0, junk 0, the buffers and the inflate state
    already allocated); its fetch on an empty file raises Z_BUF_ERROR "unexpected end of file" (gz_decomp); and
    gz_reset restores how LOOK and junk -1 but not direct.  So, in place: slot 1 is how LOOK or GZIP (GZIP with direct 0
    and buffers), slot 2 is direct -1, 0 or 1, slot 9 admits Z_BUF_ERROR; APPENDED: junk -1 or 0.  Every other conjunct
    and every position is r4's. *)
Definition er_api (g : G) : Prop :=
  g_mode g = GZ_READ ->
  (g_how g = LOOK \/ (g_how g = GZIP /\ g_direct g = 0 /\ g_size g <> 0))
  /\ (g_direct g = -1 \/ g_direct g = 0 \/ g_direct g = 1)
  /\ s_ain (g_strm g) = 0 /\ (g_eof g = 0 \/ g_eof g = 1)
  /\ (x_have (g_x g) <> 0 -> x_next (g_x g) + x_have (g_x g) = 2 * g_size g)
  /\ (g_size g = 0 \/ g_size g = g_want g) /\ 0 < g_want g < 2 ^ 30 /\ 0 <= g_fd g
  /\ (g_err g = Z_OK \/ g_err g = Z_MEM_ERROR \/ g_err g = Z_DATA_ERROR \/ g_err g = Z_BUF_ERROR)
  /\ (g_size g = 0 -> s_z (g_strm g) = ZNone)
  /\ (g_size g <> 0 -> exists i, s_z (g_strm g) = ZInf i)
  /\ msg_ok g
  /\ Forall (fun c => 0 <= c < 256) (b_data (g_out g))
  /\ (g_junk g = -1 \/ g_junk g = 0)
  (* 1.4, slot 15 APPENDED (TL 06:15Z s2,        's draft for               , 2026-11-07): the only Z_BUF_ERROR on
     these paths is "unexpected end of file", raised at how = GZIP after eof is set (gz_decomp at the end of input,
     gz_skip / gz_read's end check); gzclearerr / gz_reset clear it, the other calls keep error, how and eof *)
  /\ (g_err g = Z_BUF_ERROR -> g_eof g = 1 /\ g_how g = GZIP)
  (* 1.4, slot 16 APPENDED ((R):        's draft,               's YES 17:58Z, TL 18:08Z s6, 2026-11-07): no stall
     on a read handle.  gzopen and gz_reset set again 0; on a read handle only gz_load sets it to 1, on a read that
     answers EAGAIN, and no read node on a handle's fd answers EAGAIN (the node lemma, discharged at the instance,
     never a premise of a top); every other call keeps it (gz_error keeps again).  So every reading entry's
     read_unstall is the identity. *)
  /\ g_again g = 0.

(** The handle invariant every API function takes and gives back, so a caller carries it from one call
    to the next: no caller buffer pending, and each side's invariant. *)
Definition api_ok (f : option G) : Prop := forall g, f = Some g -> src_ok g /\ wr_api g /\ er_api g.

(** The room in [in] after the pending input, when there is some (with none, C points next_in at [in]
    before it copies more, and the model drops the stale offset). *)
Definition room_ok (g : G) : Prop :=
  g_size g <> 0 -> s_ain (g_strm g) <> 0 -> in_off g + s_ain (g_strm g) <= g_size g.

(** wr_api's two 1.4 clauses, by name (their texts are wr_api's third and last conjuncts, word for word) *)
Definition src_in (g : G) : Prop := exists off, s_src (g_strm g) = SrcIn off.
Definition size_want (g : G) : Prop := g_size g = 0 \/ g_size g = g_want g.

(** What an internal write call gives its caller back of the handle: the mode and the fd kept, and
    [src_ok] and the room if they held before (port-large's c2 wrappers).
    zlib 1.4 (               12:4xZ on g-residue's 12:43Z P1c, beside P1 / P1b): APPENDED, [src_in] and [size_want]
    kept when they held before, so an API post rebuilds wr_api after its internal call: in_advance keeps SrcIn, the
    resets are SrcIn 0, a SrcUser source is made and retired inside gz_write, and gz_init (gz_write's, gz_zero's
    1.4 first allocation) sets size to want, which nothing else writes. *)
Definition w_back (g g' : G) : Prop :=
  g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ (src_ok g -> room_ok g -> src_ok g' /\ room_ok g')
  /\ (src_in g -> src_in g') /\ (size_want g -> size_want g').

(** A write handle's fd is open for writing in state [s] ([wr_ok] below, which gz_comp, gz_zero and gz_write
    take). *)
Definition wr_okf {St0 : Type} (wr_ok : St0 -> Z -> Prop) (s : St0) (f : option G) : Prop :=
  forall g, f = Some g -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g).

End Ok.

(** Every interval of [Kx] misses every interval of [W]. *)
Definition disj_all (W Kx : list (Z * Z)) : Prop :=
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) Kx.

(** A C string: [bs], then a NUL, readable at [P]. *)
Definition cstr (segs : list Segment) (m : mem) (P : Z) (bs : list Z) : Prop :=
  bytes_at segs m P (gz_bytes (bs ++ [0])) /\ Forall (fun c => 0 < c < 256) bs.

(* ------------------------------------------------------------------------- *)
(* The generic call                                                          *)
(* ------------------------------------------------------------------------- *)

Section Contracts.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
(** client resources, state, memory, the allocations the gz layer owns (with their sizes), sp, tp,
    the stack's low bound *)
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
(** client resources, state and memory before and after, sp, the client intervals written *)
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
(** client resources, state, sp, [a], [n]: the [n] bytes at [a] are the caller's own (in its frame
    above [sp], or in one of its blocks), so a gz function may write them for it *)
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** forced-only: a write on [fd] cannot fail in state [s] ([GzCallees.write_ok_spec]): the instance's
    ghost of the temp file has [fd] open for writing (the read side's counterpart: [rd_eof]; both carried
    across calls by their frame laws, [GzEnvLaws.law_wr_frame] / [law_rd_frame]). *)
Variable wr_ok : St -> Z -> Prop.
(** forced-only, the read side: the file behind [fd] reads as at its end in state [s]
    ([GzR.GzReadContracts.rd_eof]; only gzclose's dispatch to gzclose_r needs it here). *)
Variable rd_eof : St -> Z -> Prop.

(** The gzFile at [file] is the model's [f]: its fields in range, the state block at a heap address. *)
Definition gzf (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  gzf_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m file f
  /\ (forall g, f = Some g -> gz_ok g /\ 0 < file /\ file + GZ_STATE_SIZE < 2 ^ 63).

(** What a live handle owns ([GzRel.gz_allocs]); NULL owns nothing. *)
Definition owned (f : option G) : list (ptr * Z) :=
  match f with None => [] | Some g => gz_allocs dblocks iblocks g end.

(** Inside [W], memory is unchanged and stays writable (what a callee leaves of its caller's
    allocations). *)
Definition keeps (W : list (Z * Z)) (m m' : mem) : Prop :=
  Retained.keeps outside (fun m x => wview segs m x <> None) W m m'.

Lemma keeps_nil : forall m m', keeps [] m m'.
Proof. intros m m' x H. exfalso. apply H. exact I. Qed.

(** The stream relations read only the z_stream's private part and the stream's allocations (instance
    laws; a proof that carries a handle across a call takes them). *)
Definition zrd_keep_law : Prop := forall b m m' S d, zrd b m S d ->
  keeps ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
(** A live stream is a stream ([zrd]'s flag: [true] = not finished). *)
Definition zrd_weak_law : Prop := forall m S d, zrd true m S d -> zrd false m S d.
Definition zri_keep_law : Prop := forall m m' S i, zri m S i ->
  keeps ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.

(** The return: callee-saved registers kept, the stack pointer back, [env] for what the gz layer
    owns afterwards ([O' r]), the client framed, the kept intervals [K] unchanged, and the result
    relation [R] (model result, state, memory, a0). *)
Definition gz_post {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (R : A -> St -> mem -> word -> Prop) : A -> St -> machine_state -> Prop :=
  fun r s' ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom segs)
    /\ frm0 fc'
    /\ env c s' m' (O' r) sp tp lo
    /\ frame c s s' m m' sp X
    /\ Retained.post outside (fun m x => wview segs m x <> None) K m m' R r s' a0.

(** A call of the function at [pc] (stack budget [stk]) while the gz layer owns [O], with the
    arguments [pre] describes (client, state, memory, sp, a0..a3), refines the model's [act].  The
    gz functions' contracts and their callees' ([GzCallees]) share this shape. *)
Definition call_contract {A : Type} (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  env c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  implM segs act s (gz_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz pc) fc None m (seg_rom segs)).

(** A call of the gz function [fn] while the handle [f] is live; [hd r] is the handle after. *)
Definition gz_contract {A : Type} (fn : gz_fn) (f : option G) (act : @M St A) (X : list (Z * Z))
    (hd : A -> option G) (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> St -> mem -> word -> Prop) : Prop :=
  call_contract (pc_of fn) (stack_of fn) (owned f) act X [] (fun r => owned (hd r)) pre R.

(** The handle argument. *)
Definition at_file (f : option G) (file : Z) (s : St) (m : mem) (a0 : word) : Prop :=
  gzf s m file f /\ a0 = wz file.

(** An API result [(handle, C value)]: the value in a0; a handle that survives is still at [file]. *)
Definition res_file (file : Z) (r : option G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  a0' = gzw (snd r) /\ match fst r with Some _ => gzf s' m' file (fst r) | None => True end.

(** An API result as the harness carries it to the next call: [res_file], the value a signed word (the
    harness tests its sign), the handle's step and invariant. *)
Definition res_api (f : option G) (k file : Z) (r : option G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ gz_step f (fst r) k /\ api_ok (fst r).

(** A query: the value in a0 (a signed word), the handle unchanged. *)
Definition res_same (f : option G) (file : Z) (r : Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  a0' = gzw r /\ - 2 ^ 63 <= r < 2 ^ 63 /\ gzf s' m' file f.

Local Notation ret := (gret gops).

(* ------------------------------------------------------------------------- *)
(* gz_error (gzlib.c, internal), as every gz function calls it               *)
(* ------------------------------------------------------------------------- *)

(** What gz_error leaves of a handle: the same but for x.have (0 for a fatal error), the error (the
    one asked for, or Z_MEM_ERROR when the message could not be allocated) and the message. *)
Definition err_result (g : G) (err : Z) (g' : G) : Prop :=
  exists have' err' msg', g' = set_msg msg' (set_err err' (set_have have' g))
                          /\ (err' = err \/ err' = Z_MEM_ERROR) /\ (have' = 0 \/ have' = x_have (g_x g)).

(** gz_error(state, err, msg), also mid-function (gz_init and gzclose_w call it with freed buffers
    still pointed to), so its footprint is local: the three head words it writes (x.have, err, msg),
    the old message (freed unless the old error was Z_MEM_ERROR, which never allocates one) and a new
    message block "path: msg" (none for Z_MEM_ERROR or msg = NULL).  The state block comes first in
    what the gz layer owns, then the message, then the caller's [Orest], which the call keeps (with the
    state block's z_stream).  The path is one of [Orest]'s blocks (only gzclose frees it), and the message
    is a string in rodata (every caller passes a literal), so both survive the calls gz_error makes.  musl's
    strlen reads each string's NUL word whole: the path's tail is [GzEnvLaws.law_owned_slack]'s, the message's
    is in rodata (given here when gz_error reads the message, i.e. for any error but Z_MEM_ERROR).  The path is
    at most 31 bytes and the message 46, so "path: msg" fits snprintf's 80-byte text. *)
Definition gz_error_stmt : Prop :=
  forall (g : G) (err : Z) (msg : option (list Z)) (M : Z) (Orest : list (ptr * Z))
         (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  in_int err -> in_int (g_err g) ->
  0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 ->
  In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr Orest) ->
  msg_ok g ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  let A := addr (g_self g) in
  call_contract (pc_of FGz_error) (stack_of FGz_error)
    ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ Orest) (gz_error gops g err msg) []
    ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr Orest)
    (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       rw_cells segs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       /\ cstr segs m (addr (fst (g_path g))) (snd (g_path g))
       /\ a0 = wz A /\ a1 = gzw err
       /\ match msg with
          | None => a2 = wz 0
          | Some bs => cstr segs m M bs /\ ro_bytes segs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46 /\ a2 = wz M
                       /\ (err <> Z_MEM_ERROR ->
                            exists sl, ro_bytes segs (M + zlen bs + 1) sl
                                       /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                       /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
          end)
    (fun g' _ m' _ =>
       err_result g err g' /\ msg_ok g'
       /\ rw_cells segs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
       /\ forall p bs, g_msg g' = Some (p, bs) ->
            u8arr segs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
            /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                      ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest)).

(** The same, also saying that gz_error makes no message when given none: gzclose_r and gzclose_w free
    the path and the state right after gz_error(state, Z_OK, NULL), and must then own nothing.
    [gz_error_stmt2_weak] gives [gz_error_stmt] from it. *)
Definition gz_error_stmt2 : Prop :=
  forall (g : G) (err : Z) (msg : option (list Z)) (M : Z) (Orest : list (ptr * Z))
         (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  in_int err -> in_int (g_err g) ->
  0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 ->
  In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr Orest) ->
  msg_ok g ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  let A := addr (g_self g) in
  call_contract (pc_of FGz_error) (stack_of FGz_error)
    ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ Orest) (gz_error gops g err msg) []
    ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr Orest)
    (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       rw_cells segs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       /\ cstr segs m (addr (fst (g_path g))) (snd (g_path g))
       /\ a0 = wz A /\ a1 = gzw err
       /\ match msg with
          | None => a2 = wz 0
          | Some bs => cstr segs m M bs /\ ro_bytes segs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46 /\ a2 = wz M
                       /\ (err <> Z_MEM_ERROR ->
                            exists sl, ro_bytes segs (M + zlen bs + 1) sl
                                       /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                       /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
          end)
    (fun g' _ m' _ =>
       err_result g err g' /\ msg_ok g' /\ (msg = None -> g_msg g' = None)
       /\ rw_cells segs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
       /\ forall p bs, g_msg g' = Some (p, bs) ->
            u8arr segs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
            /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                      ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest)).

(** A weaker result: the same call meets a contract with a weaker post. *)
Lemma call_contract_mono : forall {A : Type} pc stk O (act : @M St A) X K O' pre
                                  (R R' : A -> St -> mem -> word -> Prop),
  (forall r s' m' a0', R r s' m' a0' -> R' r s' m' a0') ->
  call_contract pc stk O act X K O' pre R -> call_contract pc stk O act X K O' pre R'.
Proof.
  intros A pc stk O act X K O' pre R R' HR H. unfold call_contract in *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  eapply implM_mono; [exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6 F fc m c s lo Henv Hpre Hlo Hsp Hfc)|].
  intros r s' ms' Hp. unfold gz_post in *.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & Hp).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  destruct Hp as (E & H1 & H2 & H3 & H4 & H5).
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  apply HR. exact H5.
Qed.

Lemma gz_error_stmt2_weak : gz_error_stmt2 -> gz_error_stmt.
Proof.
  intros H g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 H1 H2 H3 H4 H5 H6 H7 H8 H9 A.
  eapply call_contract_mono;
    [| exact (H g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 H1 H2 H3 H4 H5 H6 H7 H8 H9)].
  intros g' s' m' a0' (Her & Hmok & _ & Hhead & Hmsg).
  split; [exact Her|]. split; [exact Hmok|]. split; [exact Hhead| exact Hmsg].
Qed.

(* ------------------------------------------------------------------------- *)
(* c1: gzlib.c, gzclose.c                                                    *)
(* ------------------------------------------------------------------------- *)

(** gzopen(path, mode): no handle is live before; the new one (or NULL) is returned.  The path is at most 31
    bytes (snprintf's 80-byte text), with readable bytes after its NUL up to the aligned word (musl's strlen),
    above [sp] (the harness's mkstemp template). *)
Definition gzopen_stmt : Prop :=
  forall (path mode : list Z) (P Mo : Z),
  zlen path < 32 -> zlen mode < 2 ^ 20 ->
  gz_contract FGzopen None (gzopen gops path mode) [] (fun r => r)
    (fun _ s m sp a0 a1 _ _ _ _ _ _ =>
       cstr segs m P path /\ (ro_bytes segs P (gz_bytes (path ++ [0])) \/ bv_unsigned sp <= P)
       /\ (exists sl, bytes_at segs m (P + zlen path + 1) sl /\ (- (P + zlen path + 1)) mod 8 <= Z.of_nat (length sl)
                       /\ bv_unsigned sp <= P + zlen path + 1)
       /\ cstr segs m Mo mode /\ (ro_bytes segs Mo (gz_bytes (mode ++ [0])) \/ bv_unsigned sp <= Mo)
       /\ a0 = wz P /\ a1 = wz Mo)
    (fun r s' m' a0' => exists file, gzf s' m' file r /\ a0' = wz file /\ open_ok r /\ api_ok r).

(** gzbuffer(file, size), [size] below 2^30 (the read side keeps want below 2^30; the harness: 1..255). *)
Definition gzbuffer_stmt : Prop :=
  forall (f : option G) (file size : Z),
  0 <= size <= 32256 -> api_ok f ->
  gz_contract FGzbuffer f (gzbuffer gops f size) [] fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = wz size)
    (res_api f 0 file).

(** gzrewind(file). *)
Definition gzrewind_stmt : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> api_ok f ->
  gz_contract FGzrewind f (gzrewind gops f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0)
    (res_api f 0 file).

(** gzseek64(file, offset, whence) and gzseek (a tail call of gzseek64: z_off_t is 64-bit).  It takes the lower
    room gzungetc takes, so its offset sums stay within z_off64_t. *)
Definition gzseek_at_stmt (fn : gz_fn) : Prop :=
  forall (f : option G) (file off whence : Z),
  Z.abs off <= POS_MAX -> in_int whence -> gz_room f (Z.max off 0) -> api_ok f ->
  (forall g, f = Some g -> - POS_MAX < x_pos (g_x g)) ->
  gz_contract fn f (gzseek64 gops f off whence) [] fst
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw off /\ a2 = gzw whence)
    (res_api f (Z.max off 0) file).

Definition gzseek64_stmt : Prop := gzseek_at_stmt FGzseek64.
Definition gzseek_stmt : Prop := gzseek_at_stmt FGzseek.

(** gztell(file): pure. *)
Definition gztell_stmt : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> api_ok f ->
  gz_contract FGztell f (ret (gztell f)) [] (fun _ => f)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0)
    (res_same f file).

(** gzoffset(file): lseek(fd, 0, SEEK_CUR). *)
Definition gzoffset_stmt : Prop :=
  forall (f : option G) (file : Z),
  api_ok f ->
  gz_contract FGzoffset f (gzoffset gops f) [] (fun _ => f)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0)
    (res_same f file).

(** gzeof(file): pure. *)
Definition gzeof_stmt : Prop :=
  forall (f : option G) (file : Z),
  api_ok f ->
  gz_contract FGzeof f (ret (gzeof f)) [] (fun _ => f)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0)
    (res_same f file).

(** gzerror(file, errnum): [*errnum] (the caller's own int; [errnum] may be NULL) written when the
    model says so, the message returned as a readable C string, or NULL. *)
Definition gzerror_stmt : Prop :=
  forall (f : option G) (file E : Z),
  api_ok f ->
  gz_contract FGzerror f (ret (gzerror f)) (if E =? 0 then [] else [(E, E + 4)]) (fun _ => f)
    (fun c s m sp a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = wz E
                               /\ (E <> 0 -> client c s sp E 4 /\ exists v, rw_cells segs m E [C4 v]))
    (fun r s' m' a0' =>
       gzf s' m' file f
       /\ match snd r with
          | Some e => E <> 0 -> rw_cells segs m' E [C4 (gzw e)]
          | None => E <> 0 -> exists v, rw_cells segs m' E [C4 v]
          end
       /\ match fst r with
          | None => a0' = wz 0
          | Some bs => exists P, a0' = wz P /\ bytes_at segs m' P (gz_bytes (bs ++ [0]))
          end).

(** gzclearerr(file) (void). *)
Definition gzclearerr_stmt : Prop :=
  forall (f : option G) (file : Z),
  api_ok f ->
  gz_contract FGzclearerr f (gzclearerr gops f) [] (fun r => r)
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0)
    (fun r s' m' _ => gzf s' m' file r /\ gz_step f r 0 /\ api_ok r).

(** gzclose(file): gzclose_r or gzclose_w; the handle is gone (or NULL stays NULL).  A read handle's file
    reads as empty (the body of [GzR.GzReadContracts.rd_ok], which gzclose_r takes), and a write handle's fd is
    open for writing (gzclose_w's flush). *)
Definition gzclose_stmt : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> mode_ok f -> api_ok f ->
  gz_contract FGzclose f (gzclose gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       at_file f file s m a0 /\ (forall g, f = Some g -> g_mode g = GZ_READ -> rd_eof s (g_fd g))
       /\ wr_okf wr_ok s f)
    (fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).

Definition c1_ok : Prop :=
  gzopen_stmt /\ gzbuffer_stmt /\ gzrewind_stmt /\ gzseek64_stmt /\ gzseek_stmt /\ gztell_stmt
  /\ gzoffset_stmt /\ gzeof_stmt /\ gzerror_stmt /\ gzclearerr_stmt /\ gzclose_stmt.

(* ------------------------------------------------------------------------- *)
(* c2: gzwrite.c                                                             *)
(* ------------------------------------------------------------------------- *)

(** gzfwrite(buf, size, nitems, file): the [size * nitems] bytes [bs] readable at [Bf] in the caller's frame
    (the harness: at most 256, a VLA on its stack). *)
Definition gzfwrite_stmt : Prop :=
  forall (f : option G) (file Bf size nitems : Z) (bs : list Z),
  0 <= size -> 0 <= nitems -> size * nitems < 2 ^ 31 -> zlen bs = size * nitems ->
  gz_room f (size * nitems) -> api_ok f ->
  gz_contract FGzfwrite f (gzfwrite gops gfuel bs size nitems f) [] fst
    (fun _ s m sp a0 a1 a2 a3 _ _ _ _ =>
       bytes_at segs m Bf (gz_bytes bs) /\ Forall (fun c => 0 <= c < 256) bs
       /\ a0 = wz Bf /\ a1 = wz size /\ a2 = wz nitems /\ at_file f file s m a3 /\ wr_okf wr_ok s f
       /\ bv_unsigned sp <= Bf /\ 0 < Bf /\ Bf + zlen bs < 2 ^ 63)
    (res_api f (size * nitems) file).

(** gzputc(file, c). *)
Definition gzputc_stmt : Prop :=
  forall (f : option G) (file c : Z),
  in_int c -> gz_room f 1 -> api_ok f ->
  gz_contract FGzputc f (gzputc gops gfuel f c) [] fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw c /\ wr_okf wr_ok s f)
    (res_api f 1 file).

(** gzputs(file, s), [s] a C string at [P] in the caller's frame (the harness: a VLA; strlen's
    [str_home]), with readable bytes after its NUL up to the aligned word (musl's strlen). *)
Definition gzputs_stmt : Prop :=
  forall (f : option G) (file P : Z) (str : list Z),
  zlen str < 2 ^ 31 -> gz_room f (zlen str) -> api_ok f ->
  gz_contract FGzputs f (gzputs gops gfuel f str) [] fst
    (fun _ s m sp a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ cstr segs m P str /\ a1 = wz P
                                        /\ bv_unsigned sp <= P /\ wr_okf wr_ok s f
                                        /\ (exists sl, bytes_at segs m (P + zlen str + 1) sl
                                                        /\ (- (P + zlen str + 1)) mod 8 <= Z.of_nat (length sl))
                                        /\ 0 < P /\ P + zlen str < 2 ^ 63)
    (res_api f (zlen str) file).

(** gzflush(file, flush). *)
Definition gzflush_stmt : Prop :=
  forall (f : option G) (file flush : Z),
  in_int flush -> gz_room f 0 -> api_ok f ->
  gz_contract FGzflush f (gzflush gops gfuel f flush) [] fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw flush /\ wr_okf wr_ok s f)
    (res_api f 0 file).

(** gzsetparams(file, level, strategy) (the harness: 0..255 each, so invalid values too). *)
Definition gzsetparams_stmt : Prop :=
  forall (f : option G) (file level strategy : Z),
  in_int level -> in_int strategy -> gz_room f 0 -> api_ok f ->
  gz_contract FGzsetparams f (gzsetparams gops gfuel f level strategy) [] fst
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ => at_file f file s m a0 /\ a1 = gzw level /\ a2 = gzw strategy
                                       /\ wr_okf wr_ok s f)
    (res_api f 0 file).

(** gzclose_w(file) (reached through gzclose, for a writing handle). *)
Definition gzclose_w_stmt : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) -> api_ok f ->
  gz_contract FGzclose_w f (gzclose_w gops gfuel f) [] fst
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file f file s m a0 /\ wr_okf wr_ok s f)
    (fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).

Definition c2_ok : Prop :=
  gzfwrite_stmt /\ gzputc_stmt /\ gzputs_stmt /\ gzflush_stmt /\ gzsetparams_stmt /\ gzclose_w_stmt.

(* ------------------------------------------------------------------------- *)
(* c2 internals (gzwrite.c statics), as the API functions call them          *)
(* ------------------------------------------------------------------------- *)

(** An internal result [(handle, C value)]: the handle stays live at [file]. *)
Definition res_int (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  a0' = gzw (snd r) /\ gzf s' m' file (Some (fst r)).

(** An internal c2 result: [res_int], and the handle is fresh again if it has no buffers. *)
Definition res_w (file : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  res_int file r s' m' a0' /\ fresh_ok (fst r) /\ msg_ok (fst r) /\ out_ok (fst r).

(** gz_init(state): only before the first allocation ([size] = 0), only when writing, no input
    pending.  A direct write has never had [out] (gz_init allocates it only when compressing; the
    buffers count as owned once [size] is set).  0 with the buffers there, or -1; the file, the mode and
    the pending input stay. *)
Definition gz_init_stmt : Prop :=
  forall (g : G) (file : Z),
  g_size g = 0 -> g_mode g = GZ_WRITE -> s_ain (g_strm g) = 0 -> s_z (g_strm g) = ZNone ->
  (g_direct g <> 0 -> b_ptr (g_out g) = None) -> msg_ok g ->
  gz_contract FGz_init (Some g) (gz_init gops g) [] (fun r => Some (fst r))
    (fun _ s m _ a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0)
    (fun r s' m' a0' => res_w file r s' m' a0' /\ ((snd r = 0 /\ g_size (fst r) <> 0) \/ snd r = -1)
                        /\ g_fd (fst r) = g_fd g /\ g_mode (fst r) = g_mode g
                        /\ s_ain (g_strm (fst r)) = s_ain (g_strm g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_seek (fst r) = g_seek g
                        /\ g_skip (fst r) = g_skip g /\ s_src (g_strm (fst r)) = s_src (g_strm g)
                        /\ g_direct (fst r) = g_direct g
                        (* zlib 1.4 P1e (g-residue 13:49Z;                14:0xZ): APPENDED, the handle's size is 0 or
                           want: success sets size to want; every failure exit is gz_error, which keeps size 0 *)
                        /\ size_want (fst r)).

(** gz_write's direct branch hands gz_comp the caller's buffer, in the caller's frame: whichever
    buffer [next_in] points into (at its offset) lies above [sp]. *)
Definition user_src (m : mem) (sp : word) (file : Z) (g : G) : Prop :=
  forall bs off ua, s_src (g_strm g) = SrcUser bs off -> s_ain (g_strm g) <> 0 -> 0 < ua -> ua + off < 2 ^ 63 ->
    bytes_at segs m (file + GZ_OFF_STRM) (le8 (wz (ua + off))) -> bv_unsigned sp <= ua.

(** gz_comp(state, flush): the pending input at next_in compressed (or written, transparent) and out
    written out; flush 0..5.  The handle's mode, fd, position (with the pending seek) and size once set
    are kept, and no caller buffer pending with room after the input, if it held (port-large's c2 wrappers);
    nothing pending afterwards (see [gz_comp_stmt2]). *)
Definition gz_comp_stmt : Prop :=
  forall (g : G) (file flush : Z),
  0 <= flush <= Z_BLOCK -> g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 ->
  gz_contract FGz_comp (Some g) (gz_comp gops gfuel g flush) [] (fun r => Some (fst r))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ a1 = gzw flush /\ wr_ok s (g_fd g) /\ user_src m sp file g)
    (fun r s' m' a0' => res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ g_direct (fst r) = g_direct g /\ s_ain (g_strm (fst r)) = 0).

(** [gz_comp_stmt], and gz_comp cannot fail once the buffers exist: writes cannot fail under forced-only, and
    deflate's error arm is never entered (gz_write's direct branch, gz_zero, c3); nothing is pending afterwards
    either way (a failure comes only from gz_init, at size 0, with nothing pending). *)
Definition gz_comp_stmt2 : Prop :=
  forall (g : G) (file flush : Z),
  0 <= flush <= Z_BLOCK -> g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> s_ain (g_strm g) < 2 ^ 31 ->
  gz_contract FGz_comp (Some g) (gz_comp gops gfuel g flush) [] (fun r => Some (fst r))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ a1 = gzw flush /\ wr_ok s (g_fd g) /\ user_src m sp file g)
    (fun r s' m' a0' => res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) = gz_used g
                        /\ (snd r = 0 \/ snd r = -1) /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ g_direct (fst r) = g_direct g /\ (g_size g <> 0 -> snd r = 0)
                        /\ s_ain (g_strm (fst r)) = 0).

Lemma gz_comp_stmt2_weak : gz_comp_stmt2 -> gz_comp_stmt.
Proof.
  intros H g file flush H1 H2 H3 H4 H5 H6. unfold gz_contract in *.
  eapply call_contract_mono; [| exact (H g file flush H1 H2 H3 H4 H5 H6)].
  intros r s' m' a0' (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _ & A10).
  exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 A10)))))))).
Qed.

(** gz_zero(state), zlib 1.4 (              , frozen 2026-11-06 per TL 22:25Z s2; case 2 by signature): 1.4's
    gz_zero has NO len argument and writes [state->skip] (> 0) zeros (a pending forward seek, a z_off64_t), after
    the pending input (from [in], with room); back as [w_back], the position used grown by at most [skip], 0 or
    -1, the direct flag kept, x.pos not lowered; on success x.pos grown by exactly [skip], skip cleared (so the
    ghost seek is 0) and nothing pending, the size kept once set, and no failure then; nothing pending afterwards
    either way.  Against 1.3.1's text: [len] becomes [g_skip g] (no binder, no a1 conjunct), and the success
    clause gains [g_skip (fst r) = 0]. *)
Definition gz_zero_stmt : Prop :=
  forall (g : G) (file : Z),
  0 < g_skip g < 2 ^ 63 -> g_mode g = GZ_WRITE -> x_pos (g_x g) + g_skip g <= POS_MAX -> fresh_ok g -> msg_ok g ->
  out_ok g -> src_ok g -> room_ok g ->
  gz_contract FGz_zero (Some g) (gz_zero gops gfuel g) [] (fun r => Some (fst r))
    (fun c s m _ a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0 /\ wr_ok s (g_fd g))
    (fun r s' m' a0' => res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) <= x_pos (g_x g) + g_skip g
                        /\ (snd r = 0 \/ snd r = -1) /\ g_direct (fst r) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))
                        /\ (snd r = 0 -> x_pos (g_x (fst r)) = x_pos (g_x g) + g_skip g /\ g_skip (fst r) = 0)
                        /\ (g_size g <> 0 -> g_size (fst r) = g_size g)
                        /\ (snd r = 0 -> s_ain (g_strm (fst r)) = 0)
                        /\ (g_size g <> 0 -> snd r = 0)
                        /\ s_ain (g_strm (fst r)) = 0).

(** gz_write(state, buf, len): [len] bytes of [buf] readable at [Bf], in the caller's frame (above [sp]: the
    direct branch hands gz_comp the caller's buffer), after the pending input (from [in], with room); back as
    [w_back], the position used grown by at most [len], [len] or 0, the direct flag kept, x.pos not lowered
    (port-large's gz_write_c2w), and the pending input still from the start of [in] if it was ([wr_api]'s
    last clause). *)
Definition gz_write_stmt : Prop :=
  forall (g : G) (file Bf len : Z) (buf : list Z),
  0 <= len < 2 ^ 31 -> zlen buf = len -> Forall (fun c => 0 <= c < 256) buf -> g_mode g = GZ_WRITE ->
  gz_room (Some g) len -> fresh_ok g -> msg_ok g -> out_ok g -> src_ok g -> room_ok g ->
  gz_contract FGz_write (Some g) (gz_write gops gfuel g buf len) [] (fun r => Some (fst r))
    (fun c s m sp a0 a1 a2 _ _ _ _ _ =>
       at_file (Some g) file s m a0 /\ bytes_at segs m Bf (gz_bytes buf) /\ a1 = wz Bf /\ a2 = wz len
       /\ bv_unsigned sp <= Bf /\ wr_ok s (g_fd g) /\ 0 < Bf /\ Bf + len < 2 ^ 63)
    (fun r s' m' a0' => res_w file r s' m' a0' /\ w_back g (fst r) /\ gz_used (fst r) <= gz_used g + len
                        /\ (snd r = 0 \/ snd r = len) /\ g_direct (fst r) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r))
                        /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) ->
                            s_ain (g_strm (fst r)) <> 0 -> in_off (fst r) = 0)).

Definition c2_internal_ok : Prop := gz_init_stmt /\ gz_comp_stmt /\ gz_zero_stmt /\ gz_write_stmt.

End Contracts.
