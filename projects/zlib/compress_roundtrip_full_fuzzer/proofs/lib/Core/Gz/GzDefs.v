(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Gz.GzDefs — zlib's gzip file layer: constants, the [gz_state] record, byte-buffer helpers

           gzio_fuzzer (tier 2a): the gz-layer reference model of zlib 1.3.1 (madler/zlib 51b7f2ab, the
    commit every zlib target of the task builds), files [gzguts.h], [gzlib.c], [gzwrite.c], [gzread.c],
    [gzclose.c].  This file holds what every part of the model shares and needs no effects:

    - the constants of [zlib.h] / [gzguts.h] the gz layer reads;
    - [gzst], the model of [gz_state], field for field.  A gzFile is [option gzst] in the harness model
      ([None] = NULL); the record is threaded explicitly through every gz function;
    - the byte-list helpers that model [memcpy] / [memset] / [memmove] on the record's buffers.

    Representation choices (each one is a statement about what the C code can observe):
    - pointers the gz layer allocates are the allocator's handles ([ptr]); the bytes behind a buffer are a
      Gallina list, starting as what the allocation held ([GzOps.gfresh]): [gz_zero] run before
      [gz_init] compresses [in] before writing it (see [GzOps]);
    - [x.next], [next_in] and [next_out] are offsets into [out] / [in].  [next_in] may also point into a
      caller's buffer ([gz_write]'s direct branch): [gz_src] says which.  While [avail_in = 0], C never
      reads [next_in] before reassigning it, so the model does not track its value then ([gz_init] sets
      it to NULL: the model keeps offset 0);
    - the zlib stream state behind [strm.state] is the instance's [DS] (deflate) or [IS] (inflate);
    - C integers are Z.  The unsigned / [z_off64_t] arithmetic the gz layer does on its own fields stays
      far from every bound for the sizes the harness can reach, and the model does not wrap it; the
      places where C converts a caller's value ([gzwrite]'s [(int)len < 0], [gzbuffer]'s doubling check)
      are modelled exactly. *)

From Stdlib Require Import ZArith List.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Constants                                                                 *)
(* ------------------------------------------------------------------------- *)

(* zlib.h return codes *)
Definition Z_OK : Z := 0.
Definition Z_STREAM_END : Z := 1.
Definition Z_NEED_DICT : Z := 2.
Definition Z_ERRNO : Z := -1.
Definition Z_STREAM_ERROR : Z := -2.
Definition Z_DATA_ERROR : Z := -3.
Definition Z_MEM_ERROR : Z := -4.
Definition Z_BUF_ERROR : Z := -5.

(* flush values *)
Definition Z_NO_FLUSH : Z := 0.
Definition Z_PARTIAL_FLUSH : Z := 1.
Definition Z_SYNC_FLUSH : Z := 2.
Definition Z_FULL_FLUSH : Z := 3.
Definition Z_FINISH : Z := 4.
Definition Z_BLOCK : Z := 5.

(* levels and strategies *)
Definition Z_DEFAULT_COMPRESSION : Z := -1.
Definition Z_DEFAULT_STRATEGY : Z := 0.
Definition Z_FILTERED : Z := 1.
Definition Z_HUFFMAN_ONLY : Z := 2.
Definition Z_RLE : Z := 3.
Definition Z_FIXED : Z := 4.

(* gzguts.h *)
Definition GZBUFSIZE : Z := 8192.
Definition GZ_NONE : Z := 0.
Definition GZ_READ : Z := 7247.
Definition GZ_WRITE : Z := 31153.
Definition GZ_APPEND : Z := 1.
Definition LOOK : Z := 0.
Definition COPY : Z := 1.
Definition GZIP : Z := 2.

(* lseek whence *)
Definition SEEK_SET : Z := 0.
Definition SEEK_CUR : Z := 1.
Definition SEEK_END : Z := 2.

(* errno values the model names *)
Definition EINTR : Z := 4.

(* open(2) flags and fcntl, riscv64 Linux / musl *)
Definition O_RDONLY : Z := 0.
Definition O_WRONLY : Z := 1.
Definition O_CREAT : Z := 64.
Definition O_EXCL : Z := 128.
Definition O_TRUNC : Z := 512.
Definition O_APPEND : Z := 1024.
Definition O_LARGEFILE : Z := 32768.
Definition O_CLOEXEC : Z := 524288.
Definition F_SETFD : Z := 2.
Definition FD_CLOEXEC : Z := 1.
(* zlib 1.4: mode 'N' (O_NONBLOCK), and gz_open's fcntl on a caller's fd (gzdopen) *)
Definition O_NONBLOCK : Z := 2048.
Definition F_GETFD : Z := 1.
Definition F_GETFL : Z := 3.
Definition F_SETFL : Z := 4.
(* gzguts.h 1.4's GZ_OFF_MAX: the largest z_off64_t *)
Definition GZ_OFF_MAX : Z := 2 ^ 63 - 1.

(* sizeof(gz_state) on riscv64 (LP64), zlib 1.4: x 24, mode/fd 8, path 8, size/want 8, in/out 16,
   direct/junk 8, how/again 8, start 8, eof/past 8, level/strategy 8, reset 4 + 4 padding, skip 8, err 4 + 4
   padding, msg 8, z_stream 112 (1.3.1: direct/how 8, seek/err 8, so 240). The 1.4 gzio binary's gz_open calls
   malloc(248) (li a0,248 at        ,    's symbolized 1.4 build). *)
Definition GZ_STATE_SIZE : Z := 248.

(* [gz_comp]'s write chunk: ((unsigned)-1 >> 2) + 1 *)
Definition GZ_MAXPUT : Z := 2 ^ 30.
(* (unsigned)-1, [gz_write]'s direct-branch chunk *)
Definition UINT_MAX : Z := 2 ^ 32 - 1.
(* INT_MAX, for the C [(int)x < 0] tests on unsigned / size_t values *)
Definition INT_MAX : Z := 2 ^ 31 - 1.

(* 1.4's BLOCKED(e): EAGAIN, which is EWOULDBLOCK on Linux (gzguts.h 1.4). A read or write on a regular file never
   answers it, so [g_again] stays 0 on every file the harnesses open. *)
Definition EAGAIN : Z := 11.
Definition blocked (e : Z) : bool := e =? EAGAIN.

(* the strings the gz layer passes to gz_error, as bytes (no NUL) *)
Definition msg_stalled_printf : list Z :=
  (* "stalled write on gzprintf" (gzwrite.c 1.4) *)
  [115; 116; 97; 108; 108; 101; 100; 32; 119; 114; 105; 116; 101; 32; 111; 110; 32; 103; 122; 112; 114; 105;
   110; 116; 102].
Definition msg_state_corrupt : list Z :=
  (* "state corrupt" (gzread.c 1.4 gz_fetch's default case) *)
  [115; 116; 97; 116; 101; 32; 99; 111; 114; 114; 117; 112; 116].
Definition msg_out_of_memory : list Z :=
  [111; 117; 116; 32; 111; 102; 32; 109; 101; 109; 111; 114; 121].  (* "out of memory" *)
Definition msg_deflate_corrupt : list Z :=
  (* "internal error: deflate stream corrupt" *)
  [105; 110; 116; 101; 114; 110; 97; 108; 32; 101; 114; 114; 111; 114; 58; 32; 100; 101; 102; 108; 97;
   116; 101; 32; 115; 116; 114; 101; 97; 109; 32; 99; 111; 114; 114; 117; 112; 116].
Definition msg_len_not_int : list Z :=
  (* "requested length does not fit in int" *)
  [114; 101; 113; 117; 101; 115; 116; 101; 100; 32; 108; 101; 110; 103; 116; 104; 32; 100; 111; 101;
   115; 32; 110; 111; 116; 32; 102; 105; 116; 32; 105; 110; 32; 105; 110; 116].
Definition msg_req_not_size_t : list Z :=
  (* "request does not fit in a size_t" *)
  [114; 101; 113; 117; 101; 115; 116; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102; 105; 116;
   32; 105; 110; 32; 97; 32; 115; 105; 122; 101; 95; 116].
Definition msg_unexpected_eof : list Z :=
  (* "unexpected end of file" *)
  [117; 110; 101; 120; 112; 101; 99; 116; 101; 100; 32; 101; 110; 100; 32; 111; 102; 32; 102; 105; 108;
   101].
Definition msg_inflate_corrupt : list Z :=
  (* "internal error: inflate stream corrupt" *)
  [105; 110; 116; 101; 114; 110; 97; 108; 32; 101; 114; 114; 111; 114; 58; 32; 105; 110; 102; 108; 97;
   116; 101; 32; 115; 116; 114; 101; 97; 109; 32; 99; 111; 114; 114; 117; 112; 116].
Definition msg_data_error : list Z :=
  (* "compressed data error" *)
  [99; 111; 109; 112; 114; 101; 115; 115; 101; 100; 32; 100; 97; 116; 97; 32; 101; 114; 114; 111; 114].
Definition msg_req_not_int : list Z :=
  (* "request does not fit in an int" *)
  [114; 101; 113; 117; 101; 115; 116; 32; 100; 111; 101; 115; 32; 110; 111; 116; 32; 102; 105; 116;
   32; 105; 110; 32; 97; 110; 32; 105; 110; 116].
Definition msg_no_room : list Z :=
  (* "out of room to push characters" *)
  [111; 117; 116; 32; 111; 102; 32; 114; 111; 111; 109; 32; 116; 111; 32; 112; 117; 115; 104; 32; 99;
   104; 97; 114; 97; 99; 116; 101; 114; 115].
Definition msg_strlen_not_int : list Z :=
  (* "string length does not fit in int" *)
  [115; 116; 114; 105; 110; 103; 32; 108; 101; 110; 103; 116; 104; 32; 100; 111; 101; 115; 32; 110;
   111; 116; 32; 102; 105; 116; 32; 105; 110; 32; 105; 110; 116].

(* ------------------------------------------------------------------------- *)
(* Byte lists                                                                *)
(* ------------------------------------------------------------------------- *)

Definition zlen {A} (l : list A) : Z := Z.of_nat (length l).

(** [n] copies of [v]. *)
Definition zrep (n : Z) (v : Z) : list Z := repeat v (Z.to_nat n).

(** The [n] bytes at offset [off] (C reads them; the model never reads past the list). *)
Definition lsub (l : list Z) (off n : Z) : list Z := firstn (Z.to_nat n) (skipn (Z.to_nat off) l).

(** [memcpy(l + off, bs, length bs)]: overwrite, keeping the length of [l]. *)
Definition lput (l : list Z) (off : Z) (bs : list Z) : list Z :=
  firstn (Z.to_nat off) l ++ bs ++ skipn (Z.to_nat off + length bs) l.

(** One byte. *)
Definition lset1 (l : list Z) (off : Z) (b : Z) : list Z := lput l off [b].

(** The byte at [off] (0 past the end; never read there). *)
Definition lget (l : list Z) (off : Z) : Z := nth (Z.to_nat off) l 0.

(* ------------------------------------------------------------------------- *)
(* The gz_state record                                                       *)
(* ------------------------------------------------------------------------- *)

(** What [strm.state] holds: nothing yet, a deflate state (writing), or an inflate state (reading). *)
Inductive gz_z (DS IS : Type) : Type :=
| ZNone
| ZDef (d : DS)
| ZInf (i : IS).
Arguments ZNone {DS IS}.
Arguments ZDef {DS IS}.
Arguments ZInf {DS IS}.

(** Where [strm.next_in] points: into [state->in] at an offset, or into a caller's buffer (whose bytes
    the model keeps) at an offset. *)
Inductive gz_src : Type :=
| SrcIn (off : Z)
| SrcUser (bytes : list Z) (off : Z).

(** An allocated buffer: its handle ([None] before the first allocation) and its bytes. *)
Record gzbuf (ptr : Type) : Type := mkBuf {
  b_ptr : option ptr;
  b_data : list Z
}.
Arguments mkBuf {ptr}.
Arguments b_ptr {ptr}.
Arguments b_data {ptr}.

(** [struct gzFile_s x]: the exposed part read by the [gzgetc] macro. *)
Record gzx : Type := mkX {
  x_have : Z;       (* bytes available at x.next *)
  x_next : Z;       (* offset of x.next into [out] *)
  x_pos : Z         (* position in the uncompressed data *)
}.

(** The z_stream fields the gz layer reads and writes, and the stream's state. *)
Record gzstrm (DS IS : Type) : Type := mkStrm {
  s_src : gz_src;   (* next_in *)
  s_ain : Z;        (* avail_in *)
  s_nout : Z;       (* next_out, an offset into [out] *)
  s_aout : Z;       (* avail_out *)
  s_z : gz_z DS IS  (* the stream state *)
}.
Arguments mkStrm {DS IS}.
Arguments s_src {DS IS}.
Arguments s_ain {DS IS}.
Arguments s_nout {DS IS}.
Arguments s_aout {DS IS}.
Arguments s_z {DS IS}.

(** [gz_state], field for field (gzguts.h). *)
Record gzst (ptr DS IS : Type) : Type := mkGz {
  g_self : ptr;                   (* the gz_state allocation itself *)
  g_x : gzx;
  g_mode : Z;
  g_fd : Z;
  g_path : ptr * list Z;          (* the path copy and its bytes (no NUL) *)
  g_size : Z;                     (* buffer size, 0 if not allocated yet *)
  g_want : Z;                     (* requested buffer size *)
  g_in : gzbuf ptr;
  g_out : gzbuf ptr;
  g_direct : Z;
  g_junk : Z;                     (* 1.4: -1 = start, 1 = junk candidate, 0 = in gzip *)
  g_how : Z;
  g_again : Z;                    (* 1.4: EAGAIN / EWOULDBLOCK on the last i/o (0 on a regular file) *)
  g_start : Z;
  g_eof : Z;
  g_past : Z;
  g_level : Z;
  g_strategy : Z;
  g_reset : Z;
  g_skip : Z;
  g_seek : Z;                     (* 1.4: a GHOST, no C field: (skip != 0), kept by set_skip14 *)
  g_err : Z;
  g_msg : option (ptr * list Z);  (* the allocated message and its bytes (no NUL) *)
  g_strm : gzstrm DS IS
}.
Arguments mkGz {ptr DS IS}.
Arguments g_self {ptr DS IS}.
Arguments g_x {ptr DS IS}.
Arguments g_mode {ptr DS IS}.
Arguments g_fd {ptr DS IS}.
Arguments g_path {ptr DS IS}.
Arguments g_size {ptr DS IS}.
Arguments g_want {ptr DS IS}.
Arguments g_in {ptr DS IS}.
Arguments g_out {ptr DS IS}.
Arguments g_direct {ptr DS IS}.
Arguments g_junk {ptr DS IS}.
Arguments g_how {ptr DS IS}.
Arguments g_again {ptr DS IS}.
Arguments g_start {ptr DS IS}.
Arguments g_eof {ptr DS IS}.
Arguments g_past {ptr DS IS}.
Arguments g_level {ptr DS IS}.
Arguments g_strategy {ptr DS IS}.
Arguments g_reset {ptr DS IS}.
Arguments g_skip {ptr DS IS}.
Arguments g_seek {ptr DS IS}.
Arguments g_err {ptr DS IS}.
Arguments g_msg {ptr DS IS}.
Arguments g_strm {ptr DS IS}.

Section Setters.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

Definition set_x (v : gzx) (g : G) : G :=
  mkGz (g_self g) v (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g) (g_junk g)
       (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_mode (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) v (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g) (g_junk g)
       (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_fd (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) v (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g) (g_junk g)
       (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_size (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) v (g_want g) (g_in g) (g_out g) (g_direct g) (g_junk g)
       (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_want (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) v (g_in g) (g_out g) (g_direct g) (g_junk g)
       (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_in (v : gzbuf ptr) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) v (g_out g) (g_direct g) (g_junk g)
       (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_out (v : gzbuf ptr) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) v (g_direct g) (g_junk g)
       (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_direct (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) v (g_junk g)
       (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_junk (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g) v
       (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_how (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) v (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_again (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) v (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_start (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) v (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_eof (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) v (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_past (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) (g_eof g) v (g_level g) (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_level (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) v (g_strategy g) (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_strategy (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) v (g_reset g) (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_reset (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) v (g_skip g)
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_skip (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) v
       (g_seek g) (g_err g) (g_msg g) (g_strm g).
Definition set_seek (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g)
       (g_skip g) v (g_err g) (g_msg g) (g_strm g).
Definition set_err (v : Z) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g)
       (g_skip g) (g_seek g) v (g_msg g) (g_strm g).
Definition set_msg (v : option (ptr * list Z)) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g)
       (g_skip g) (g_seek g) (g_err g) v (g_strm g).
Definition set_strm (v : gzstrm DS IS) (g : G) : G :=
  mkGz (g_self g) (g_x g) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g) (g_in g) (g_out g) (g_direct g)
       (g_junk g) (g_how g) (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g)
       (g_skip g) (g_seek g) (g_err g) (g_msg g) v.
(** 1.4: every store to skip keeps the ghost seek = (skip != 0) (gzlib.c 1.4 has no seek field; each
    1.3.1 test of seek is 1.4's test of skip). *)
Definition set_skip14 (v : Z) (g : G) : G := set_seek (if v =? 0 then 0 else 1) (set_skip v g).
(* the nested fields *)
Definition set_have (v : Z) (g : G) : G := set_x (mkX v (x_next (g_x g)) (x_pos (g_x g))) g.
Definition set_xnext (v : Z) (g : G) : G := set_x (mkX (x_have (g_x g)) v (x_pos (g_x g))) g.
Definition set_pos (v : Z) (g : G) : G := set_x (mkX (x_have (g_x g)) (x_next (g_x g)) v) g.
Definition set_src (v : gz_src) (g : G) : G :=
  let s := g_strm g in set_strm (mkStrm v (s_ain s) (s_nout s) (s_aout s) (s_z s)) g.
Definition set_ain (v : Z) (g : G) : G :=
  let s := g_strm g in set_strm (mkStrm (s_src s) v (s_nout s) (s_aout s) (s_z s)) g.
Definition set_nout (v : Z) (g : G) : G :=
  let s := g_strm g in set_strm (mkStrm (s_src s) (s_ain s) v (s_aout s) (s_z s)) g.
Definition set_aout (v : Z) (g : G) : G :=
  let s := g_strm g in set_strm (mkStrm (s_src s) (s_ain s) (s_nout s) v (s_z s)) g.
Definition set_z (v : gz_z DS IS) (g : G) : G :=
  let s := g_strm g in set_strm (mkStrm (s_src s) (s_ain s) (s_nout s) (s_aout s) v) g.
Definition set_inb (v : list Z) (g : G) : G := set_in (mkBuf (b_ptr (g_in g)) v) g.
Definition set_outb (v : list Z) (g : G) : G := set_out (mkBuf (b_ptr (g_out g)) v) g.

(** The [avail_in] bytes at [next_in]. *)
Definition in_avail (g : G) : list Z :=
  match s_src (g_strm g) with
  | SrcIn off => lsub (b_data (g_in g)) off (s_ain (g_strm g))
  | SrcUser bs off => lsub bs off (s_ain (g_strm g))
  end.

(** [next_in += k; avail_in -= k]. *)
Definition in_advance (k : Z) (g : G) : G :=
  let src' := match s_src (g_strm g) with
              | SrcIn off => SrcIn (off + k)
              | SrcUser bs off => SrcUser bs (off + k)
              end in
  set_ain (s_ain (g_strm g) - k) (set_src src' g).

(** [next_in - in] when [next_in] points into [in] (0 otherwise: C only takes this difference while
    [next_in] points into [in]). *)
Definition in_off (g : G) : Z :=
  match s_src (g_strm g) with SrcIn off => off | SrcUser _ _ => 0 end.

(** Deflate's output: [bs] land at [next_out]; [next_out += |bs|; avail_out -= |bs|]. *)
Definition out_put (bs : list Z) (g : G) : G :=
  let s := g_strm g in
  set_aout (s_aout s - zlen bs)
    (set_nout (s_nout s + zlen bs) (set_outb (lput (b_data (g_out g)) (s_nout s) bs) g)).

End Setters.
