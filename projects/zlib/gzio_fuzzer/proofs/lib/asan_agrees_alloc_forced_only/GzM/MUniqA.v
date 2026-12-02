(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzContracts GzLib GzRead GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApiS MOkP MOkPP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW Require Import MWarm.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The control fields                                                        *)
(* ------------------------------------------------------------------------- *)

Record ctl : Type := mkCtl {
  c_mode : Z; c_err : Z; c_direct : Z; c_size : Z; c_want : Z; c_pos : Z; c_have : Z; c_seek : Z; c_skip : Z;
  c_how : Z; c_eof : Z; c_past : Z; c_start : Z; c_level : Z; c_strategy : Z;
  c_plen : Z;  (* the path's length: no call changes it; gz_error's message allocation reads it *)
  c_junk : Z   (* 1.4: gz_look's member state (-1 first member, 0 gzip seen, 1 later-member candidate) *)
}.

Definition alpha {ptr DS IS : Type} (g : gzst ptr DS IS) : ctl :=
  mkCtl (g_mode g) (g_err g) (g_direct g) (g_size g) (g_want g) (x_pos (g_x g)) (x_have (g_x g)) (g_seek g)
        (g_skip g) (g_how g) (g_eof g) (g_past g) (g_start g) (g_level g) (g_strategy g) (zlen (snd (g_path g)))
        (g_junk g).

Definition cs_err (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) v (c_direct a) (c_size a) (c_want a) (c_pos a) (c_have a) (c_seek a) (c_skip a) (c_how a)
        (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_direct (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) v (c_size a) (c_want a) (c_pos a) (c_have a) (c_seek a) (c_skip a) (c_how a)
        (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_size (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) v (c_want a) (c_pos a) (c_have a) (c_seek a) (c_skip a) (c_how a)
        (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_want (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) v (c_pos a) (c_have a) (c_seek a) (c_skip a) (c_how a)
        (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_pos (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) v (c_have a) (c_seek a) (c_skip a) (c_how a)
        (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_have (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) (c_pos a) v (c_seek a) (c_skip a) (c_how a)
        (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_seek (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) (c_pos a) (c_have a) v (c_skip a) (c_how a)
        (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_skip (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) (c_pos a) (c_have a) (c_seek a) v (c_how a)
        (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_how (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) (c_pos a) (c_have a) (c_seek a) (c_skip a) v
        (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_eof (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) (c_pos a) (c_have a) (c_seek a) (c_skip a)
        (c_how a) v (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_past (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) (c_pos a) (c_have a) (c_seek a) (c_skip a)
        (c_how a) (c_eof a) v (c_start a) (c_level a) (c_strategy a) (c_plen a) (c_junk a).
Definition cs_level (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) (c_pos a) (c_have a) (c_seek a) (c_skip a)
        (c_how a) (c_eof a) (c_past a) (c_start a) v (c_strategy a) (c_plen a) (c_junk a).
Definition cs_strategy (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) (c_pos a) (c_have a) (c_seek a) (c_skip a)
        (c_how a) (c_eof a) (c_past a) (c_start a) (c_level a) v (c_plen a) (c_junk a).
Definition cs_junk (v : Z) (a : ctl) : ctl :=
  mkCtl (c_mode a) (c_err a) (c_direct a) (c_size a) (c_want a) (c_pos a) (c_have a) (c_seek a) (c_skip a)
        (c_how a) (c_eof a) (c_past a) (c_start a) (c_level a) (c_strategy a) (c_plen a) v.

(** 1.4's [set_skip14]: the skip, with the ghost seek following it. *)
Definition cs_skip14 (v : Z) (a : ctl) : ctl := cs_seek (if v =? 0 then 0 else 1) (cs_skip v a).

(** gz_error(state, err, msg) on the control fields, once its message allocation succeeds.  1.4 (O5): a fatal
    error no longer clears x.have. *)
Definition u_error (e : Z) (a : ctl) : ctl := cs_err e a.

(** gz_reset(state) (1.4): past = 0 in both modes; reading: eof 0, how LOOK, junk -1; skip 0 (the ghost seek
    with it); again 0 (not a control field); the error cleared; x.pos 0. *)
Definition u_reset (a : ctl) : ctl :=
  let a1 := cs_past 0 (cs_have 0 a) in
  let a2 := if c_mode a1 =? GZ_READ then cs_junk (-1) (cs_how LOOK (cs_eof 0 a1)) else a1 in
  cs_pos 0 (u_error Z_OK (cs_skip14 0 a2)).

(** 1.4's entry tests at [again = 0]: writing refuses any error; reading refuses a serious error only when
    nothing is left in [out] (data read before it is still delivered). *)
Definition c_not_writing (a : ctl) : bool := negb (c_mode a =? GZ_WRITE) || negb (c_err a =? Z_OK).
Definition c_not_reading (a : ctl) : bool :=
  negb (c_mode a =? GZ_READ) || (negb ((c_err a =? Z_OK) || (c_err a =? Z_BUF_ERROR)) && (c_have a =? 0)).
Definition c_not_rw (a : ctl) : bool := negb ((c_mode a =? GZ_READ) || (c_mode a =? GZ_WRITE)).

(** Not a serious error: Z_OK or Z_BUF_ERROR. *)
Definition c_err_ok (a : ctl) : bool := (c_err a =? Z_OK) || (c_err a =? Z_BUF_ERROR).

Section Abstract.

(** deflateInit2's level / strategy check at gz_init's arguments (the instance's: GzW/DInstance's
    [gd_init2_of], level -1 for 6, then level 0..9 and strategy 0..Z_FIXED). *)
Variable dvalid : Z -> Z -> bool.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

(* ------------------------------------------------------------------------- *)
(* The write side                                                            *)
(* ------------------------------------------------------------------------- *)

(** gz_init (called with nothing allocated): it fails only at deflateInit2's check, compressing. *)
Definition u_init (a : ctl) : ctl * Z :=
  if (c_direct a =? 0) && negb (dvalid (c_level a) (c_strategy a)) then (u_error Z_MEM_ERROR a, -1)
  else (cs_size (c_want a) a, 0).

(** gz_init when nothing is allocated yet, else nothing. *)
Definition u_init0 (a : ctl) : ctl * Z := if c_size a =? 0 then u_init a else (a, 0).

(** gz_comp: past gz_init it never fails (a write writes all; deflate returns no Z_STREAM_ERROR), and it
    consumes all its input. *)
Definition u_comp (a : ctl) : ctl * Z := u_init0 a.

(** gz_zero (1.4: no length; it compresses [skip] zeros): gz_init first; then every zero is consumed (gz_comp
    leaves avail_in = 0), so x.pos moves by [skip] and the skip (with the ghost seek) is cleared. *)
Definition u_zero (a : ctl) : ctl * Z :=
  let '(a0, r0) := u_init0 a in
  if r0 =? -1 then (a0, -1) else (cs_skip14 0 (cs_pos (c_pos a0 + c_skip a0) a0), 0).

(** gz_seek_pending (1.4: tests [skip]). *)
Definition u_seekp (a : ctl) : ctl * Z := if c_skip a =? 0 then (a, 0) else u_zero a.

(** gz_write(state, buf, len): [len], or 0 if gz_init failed (past it nothing fails, so no partial count). *)
Definition u_write (a : ctl) (len : Z) : ctl * Z :=
  if len =? 0 then (a, 0)
  else
    let '(a0, r0) := u_init0 a in
    if r0 =? -1 then (a0, 0)
    else
      let '(a1, r1) := u_seekp a0 in
      if r1 =? -1 then (a1, 0) else (cs_pos (c_pos a1 + len) a1, len).

(** Each write entry past its test clears the error (1.4: gz_error(state, Z_OK, NULL)). *)
Definition u_putc (a : ctl) (c : Z) : ctl * Z :=
  if c_not_writing a then (a, -1)
  else
    let a0 := u_error Z_OK a in
    let '(a1, r1) := u_seekp a0 in
    if r1 =? -1 then (a1, -1)
    else let '(a2, put) := u_write a1 1 in (a2, if put =? 1 then Z.land c 255 else -1).

(** gzputs (1.4): [put], or -1 when something was asked and nothing written. *)
Definition u_puts (a : ctl) (s : list Z) : ctl * Z :=
  if c_not_writing a then (a, -1)
  else
    let a0 := u_error Z_OK a in
    let len := zlen s in
    if len >? INT_MAX then (u_error Z_STREAM_ERROR a0, -1)
    else let '(a', put) := u_write a0 len in (a', if negb (len =? 0) && (put =? 0) then -1 else put).

Definition u_fwrite (a : ctl) (size nitems : Z) : ctl * Z :=
  if c_not_writing a then (a, 0)
  else
    let a0 := u_error Z_OK a in
    let len := (nitems * size) mod 2 ^ 64 in
    if negb (size =? 0) && negb (len / size =? nitems) then (u_error Z_STREAM_ERROR a0, 0)
    else if len =? 0 then (a0, 0)
    else let '(a', put) := u_write a0 len in (a', put / size).

Definition u_flush (a : ctl) (flush : Z) : ctl * Z :=
  if c_not_writing a then (a, Z_STREAM_ERROR)
  else
    let a0 := u_error Z_OK a in
    if (flush <? 0) || (flush >? Z_FINISH) then (a0, Z_STREAM_ERROR)
    else
      let '(a1, r1) := u_seekp a0 in
      if r1 =? -1 then (a1, c_err a1) else let '(a2, _) := u_comp a1 in (a2, c_err a2).

Definition u_setparams (a : ctl) (level strategy : Z) : ctl * Z :=
  if c_not_writing a || negb (c_direct a =? 0) then (a, Z_STREAM_ERROR)
  else
    let a0 := u_error Z_OK a in
    if (level =? c_level a0) && (strategy =? c_strategy a0) then (a0, Z_OK)
    else
      let '(a1, r1) := u_seekp a0 in
      if r1 =? -1 then (a1, c_err a1) else (cs_strategy strategy (cs_level level a1), Z_OK).

(** gzvprintf: the text goes to the pending input; x.pos moves by its length when it fits the buffer (the
    model's check of the last byte always passes: vsnprintf writes its NUL within [size]).  1.4's gz_vacate
    compresses (never failing, consuming all), so neither vacate stalls at [again = 0]. *)
Definition u_printf (a : ctl) (fmt : list Z) (args : list gz_arg) : ctl * Z :=
  if c_not_writing a then (a, Z_STREAM_ERROR)
  else
    let a0 := u_error Z_OK a in
    let '(a1, r1) := u_init0 a0 in
    if r1 =? -1 then (a1, c_err a1)
    else
      let '(a2, r2) := u_seekp a1 in
      if r2 =? -1 then (a2, c_err a2)
      else
        let len := match vsnprintf fmt args with None => -1 | Some out => zlen out end in
        if (len =? 0) || (len <? 0) || (len >=? c_size a2) then (a2, 0) else (cs_pos (c_pos a2 + len) a2, len).

(* ------------------------------------------------------------------------- *)
(* The read side, on the harness's empty file (avail_in stays 0)             *)
(* ------------------------------------------------------------------------- *)

(** gz_avail on the empty file: refused after a serious error, else the read finds the end. *)
Definition u_avail (a : ctl) : ctl * Z :=
  if negb (c_err_ok a) then (a, -1) else (if c_eof a =? 0 then cs_eof 1 a else a, 0).

(** gz_look (1.4): allocate on first use; then with transparent reading off ('G', direct = -1) or after a
    member (junk = 0) go to gzip at once (with junk = 0 it first waits for input, and the empty file ends
    that wait), else auto-detect (the read finds the end, [how] stays LOOK). *)
Definition u_look (a : ctl) : ctl * Z :=
  let a0 := if c_size a =? 0 then cs_size (c_want a) a else a in
  if (c_direct a0 =? -1) || (c_junk a0 =? 0) then
    if c_junk a0 =? 0 then u_avail a0
    else (cs_direct 0 (cs_junk (if c_junk a0 =? -1 then 0 else 1) (cs_how GZIP a0)), 0)
  else u_avail a0.

(** gz_decomp at the end of input: refused after a serious error (its gz_avail), else "unexpected end of
    file" (Z_BUF_ERROR, at [again = 0]) with the previous answer Z_OK; nothing produced, so x.have = 0. *)
Definition u_decomp (a : ctl) : ctl * Z :=
  let '(a1, r1) := u_avail a in
  if r1 =? -1 then (cs_have 0 a1, -1) else (cs_have 0 (u_error Z_BUF_ERROR a1), 0).

(** gz_fetch (1.4, [again = 0]): refused after a serious error; LOOK looks, and a look that went to GZIP
    decompresses at once when nothing is buffered and the end is not reached; GZIP decompresses; COPY's read
    finds the end; any other [how] is "internal error: inflate stream corrupt". *)
Definition u_fetch (a : ctl) : ctl * Z :=
  if negb (c_err_ok a) then (a, -1)
  else if c_how a =? LOOK then
    let '(a1, r1) := u_look a in
    if r1 =? -1 then (a1, -1)
    else if c_how a1 =? LOOK then (a1, 0)
    else if negb (c_have a1 =? 0) || negb (c_eof a1 =? 0) then (a1, 0)
    else u_decomp a1
  else if c_how a =? GZIP then u_decomp a
  else if c_how a =? COPY then (cs_have 0 (cs_eof 1 a), 0)
  else (u_error Z_STREAM_ERROR a, -1).

(** 1.4's gz_skip_have: as much of the pending skip as x.have allows. *)
Definition u_skip_have (a : ctl) : ctl :=
  let k := if c_have a >? c_skip a then c_skip a else c_have a in
  cs_skip14 (c_skip a - k) (cs_pos (c_pos a + k) (cs_have (c_have a - k) a)).

(** gz_skip's and gz_read's end of file: inside a gzip member with no error yet, "unexpected end of file". *)
Definition u_eofchk (a : ctl) : ctl :=
  if (c_how a =? GZIP) && (c_err a =? Z_OK) then u_error Z_BUF_ERROR a else a.

(** gz_skip's end: the skip is dropped and past set. *)
Definition u_skip_eof (a : ctl) : ctl := cs_past 1 (cs_skip14 0 (u_eofchk a)).

(** gz_skip (skip > 0) with nothing in [out]: at the end, its end; else a fetch, after which (the empty
    file: nothing buffered, the end reached) the next round ends. *)
Definition u_skip_end (a : ctl) : ctl * Z :=
  if negb (c_eof a =? 0) then (u_skip_eof a, 0)
  else
    let '(a2, r2) := u_fetch a in
    if (r2 =? -1) && (c_have a2 =? 0) then (a2, -1) else (u_skip_eof a2, 0).

(** gz_skip (1.4, skip > 0): what is in [out] first; if the skip is left, its end. *)
Definition u_skip (a : ctl) : ctl * Z :=
  if c_have a =? 0 then u_skip_end a
  else
    let a1 := u_skip_have a in
    if c_skip a1 =? 0 then (a1, 0) else u_skip_end a1.

(** gz_skip_pending (1.4: tests [skip]). *)
Definition u_skipp (a : ctl) : ctl * Z := if c_skip a =? 0 then (a, 0) else u_skip a.

(** gz_read's loop filling [out] or the caller's buffer, with nothing in [out]: a fetch for a small [len] or a
    new stream; COPY's direct read finds the end; GZIP's direct decompress ends like a fetch's. *)
Definition u_rfill (a : ctl) (len : Z) : ctl * Z :=
  if (c_how a =? LOOK) || (len <? c_size a * 2) then u_fetch a
  else if c_how a =? COPY then (cs_eof 1 a, 0)
  else u_decomp a.

(** gz_read's loop with nothing in [out]: at the end, its end check; else one fill, after which (the empty
    file) the next round is at the end. *)
Definition u_rend (a : ctl) (len : Z) : ctl :=
  if negb (c_eof a =? 0) then u_eofchk a
  else let '(a2, r2) := u_rfill a len in if r2 =? -1 then a2 else u_eofchk a2.

(** gz_read's loop (1.4, [len] > 0): what is in [out] (stopping after it on any error: a deferred error), then
    the end; the number of bytes read. *)
Definition u_rloop (a : ctl) (len : Z) : ctl * Z :=
  if c_have a =? 0 then (u_rend a len, 0)
  else
    let k := Z.min len (c_have a) in
    let a1 := cs_have (c_have a - k) (cs_pos (c_pos a + k) a) in
    if (len - k =? 0) || negb (c_err a1 =? Z_OK) then (a1, k) else (u_rend a1 (len - k), k).

(** gz_read: [past] set when bytes were still wanted at the end. *)
Definition u_gz_read (a : ctl) (len : Z) : ctl * Z :=
  if len =? 0 then (a, 0)
  else
    let '(a1, r1) := u_skipp a in
    if r1 =? -1 then (a1, 0)
    else
      let '(a2, k) := u_rloop a1 len in
      (if negb (len - k =? 0) && negb (c_eof a2 =? 0) then cs_past 1 a2 else a2, k).

(** gzread (1.4): -1 when refused, for a length over INT_MAX (keeping a serious error), or when nothing was read
    after a serious error. *)
Definition u_read (a : ctl) (len : Z) : ctl * Z :=
  if c_not_reading a then (a, -1)
  else if len >? INT_MAX then (if c_err_ok a then u_error Z_STREAM_ERROR a else a, -1)
  else
    let '(a1, k) := u_gz_read a len in
    if (k =? 0) && negb (c_err_ok a1) then (a1, -1) else (a1, k).

Definition u_fread (a : ctl) (size nitems : Z) : ctl :=
  if c_not_reading a then a
  else
    let len := (nitems * size) mod 2 ^ 64 in
    if negb (size =? 0) && negb (len / size =? nitems) then (if c_err_ok a then u_error Z_STREAM_ERROR a else a)
    else if len =? 0 then a
    else fst (u_gz_read a len).

Definition u_getc (a : ctl) : ctl :=
  if c_not_reading a then a
  else if negb (c_have a =? 0) then cs_have (c_have a - 1) (cs_pos (c_pos a + 1) a)
  else fst (u_gz_read a 1).

(** gzungetc (1.4): a read handle only; the look on a fresh handle; refused after a serious error only when
    there is no buffer; when [out] is full, Z_DATA_ERROR unless a serious error is pending. *)
Definition u_ungetc (a : ctl) (c : Z) : ctl * Z :=
  if negb (c_mode a =? GZ_READ) then (a, -1)
  else
    let a0 := if (c_how a =? LOOK) && (c_have a =? 0) then fst (u_look a) else a in
    if negb (c_err_ok a0) && (c_size a0 =? 0) then (a0, -1)
    else
      let '(a1, r1) := u_skipp a0 in
      if r1 =? -1 then (a1, -1)
      else if c <? 0 then (a1, -1)
      else
        let cap := c_size a1 * 2 in
        if c_have a1 =? 0 then (cs_past 0 (cs_pos (c_pos a1 - 1) (cs_have 1 a1)), c)
        else if c_have a1 =? cap then (if c_err_ok a1 then u_error Z_DATA_ERROR a1 else a1, -1)
        else (cs_past 0 (cs_pos (c_pos a1 - 1) (cs_have (c_have a1 + 1) a1)), c).

(** gzgets with nothing in [out] after the pending skip (its copy loop then fetches once and finds the end);
    1.4: [len = 1] returns "" past the skip. *)
Definition u_gets (a : ctl) (len : Z) : ctl :=
  if len <? 1 then a
  else if c_not_reading a then a
  else
    let '(a1, r1) := u_skipp a in
    if r1 =? -1 then a1
    else if len - 1 =? 0 then a1
    else let '(a2, r2) := u_fetch a1 in if r2 =? -1 then a2 else cs_past 1 a2.

(** gzdirect (1.4): on a fresh read handle, the look, then gz_skip_have. *)
Definition u_direct (a : ctl) : ctl :=
  if (c_mode a =? GZ_READ) && (c_how a =? LOOK) && (c_have a =? 0) then u_skip_have (fst (u_look a)) else a.

(* ------------------------------------------------------------------------- *)
(* gzlib                                                                     *)
(* ------------------------------------------------------------------------- *)

Definition u_buffer (a : ctl) (size : Z) : ctl * Z :=
  if c_not_rw a then (a, -1)
  else if negb (c_size a =? 0) then (a, -1)
  else if size >=? 2 ^ 31 then (a, -1)
  else (cs_want (Z.max size 8) a, 0).

(** gzrewind's body: on a read handle, the lseek to [start] succeeds (the file is empty and [start] is 0). *)
Definition u_rewind_st (a : ctl) : ctl * Z :=
  if negb (c_mode a =? GZ_READ) || negb (c_err_ok a) then (a, -1)
  else (u_reset a, 0).

Definition u_clearerr (a : ctl) : ctl :=
  if c_not_rw a then a
  else u_error Z_OK (if c_mode a =? GZ_READ then cs_past 0 (cs_eof 0 a) else a).

(** gzseek64 (1.4) with [how] never COPY (the harness's read handles never leave LOOK / GZIP on their empty
    file): the absolute position, a pending skip counting only before the end ([past]); a SEEK_CUR from a
    negative position (after a gzungetc at the start), overflow and before-start refused first, as in GzLib's
    gzseek64; a backward seek rewinds (reading) or fails (writing); reading skips what is in [out]; the rest
    becomes the skip. *)
Definition u_seek (a : ctl) (offset whence : Z) : ctl * Z :=
  if c_not_rw a then (a, -1)
  else if negb (c_err_ok a) then (a, -1)
  else if negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) then (a, -1)
  else
    let pos0 := if whence =? SEEK_SET then 0 else c_pos a + (if negb (c_past a =? 0) then 0 else c_skip a) in
    (* 1.4 with madler/zlib PR #1361: the overflow test only for
       pos0 > 0, then before-start, then from a negative x.pos the displacement must fit *)
    if (0 <? pos0) && (offset >? GZ_OFF_MAX - pos0) then (a, -1)
    else if offset <? - pos0 then (a, -1)
    else
      let pos := pos0 + offset in
      if (c_pos a <? 0) && (GZ_OFF_MAX + c_pos a <? pos) then (a, -1)
      else
      let '(a2, ok) :=
        if pos <? c_pos a then
          if negb (c_mode a =? GZ_READ) then (a, false)
          else let '(a', r) := u_rewind_st a in (a', negb (r =? -1))
        else (a, true) in
      if negb ok then (a2, -1)
      else
        let off2 := pos - c_pos a2 in
        let '(a3, off3) :=
          if c_mode a2 =? GZ_READ then
            let n := if c_have a2 >? off2 then off2 else c_have a2 in
            (cs_pos (c_pos a2 + n) (cs_have (c_have a2 - n) a2), off2 - n)
          else (a2, off2) in
        (cs_skip14 off3 a3, pos).

End Abstract.

(* ------------------------------------------------------------------------- *)
(* The characterization rows                                                 *)
(* ------------------------------------------------------------------------- *)

Section Rows.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Variable dvalid : Z -> Z -> bool.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).

(** The instance premises the characterizations take: the allocator never answers NULL on an Ok path for a size
    below 2^62 (MUniqP's [malloc_never_null] at this record; at gnstep there is no memory node, so a model
    allocation has an Ok path only when mallocng needs no kernel memory, and its other NULL is the size check),
    deflateInit2 fails exactly at [dvalid]'s check, and inflateInit2 never fails. *)
Definition u_malloc : Prop :=
  forall n, 0 <= n < 2 ^ 62 -> ospec ns (fun _ _ => True) (g_malloc n) (fun r _ _ => r <> None).
Definition u_dinit : Prop :=
  forall lv st, ospec ns (fun _ _ => True) (d_init2 lv st)
                  (fun r _ _ => match r with inl _ => dvalid lv st = true | inr _ => dvalid lv st = false end).
Definition u_iinit : Prop := ospec ns (fun _ _ => True) i_init2 (fun r _ _ => exists i, r = inl i).

(** A call's characterization: from its D row's precondition (MApiS's [api_s] at [k] bytes) and [again = 0],
    every Ok path ends with a handle whose control fields are [U]'s ([X] says when they are pinned), whose
    [again] is still 0, and a result [R] allows. *)
Definition urow {A} (k : Z) (m : option G -> Monad.M GSt (option G * A)) (X : ctl -> Prop) (U : ctl -> ctl)
    (R : ctl -> A -> Prop) : Prop :=
  forall Y C g p s0,
    gz_room (Some g) k -> gz_low1 (Some g) -> fd_on s0 (g_fd g) p -> w_cap obound wcost s0 (Some g) k C ->
    g_again g = 0 ->
    ospec ns (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (m (Some g))
      (fun r s mo => exists g', fst r = Some g' /\ R (alpha g) (snd r) /\ (X (alpha g) -> alpha g' = U (alpha g))
                                /\ g_again g' = 0).

(** A call whose result and handle are both pinned. *)
Definition urow_eq {A} (k : Z) (m : option G -> Monad.M GSt (option G * A)) (U : ctl -> ctl * A) : Prop :=
  urow k m (fun _ => True) (fun a => fst (U a)) (fun a r => r = snd (U a)).

(** The write side's rows (the D rows' size and range premises, as MApiS's [gzputc_s] .. [gzprintf_s]). *)
Definition uw_putc : Prop := forall c, urow_eq 1 (fun f => gzputc gops gfuel f c) (fun a => u_putc dvalid a c).
Definition uw_puts : Prop := forall s, urow_eq (zlen s) (fun f => gzputs gops gfuel f s) (fun a => u_puts dvalid a s).
Definition uw_fwrite : Prop :=
  forall buf sz n, 0 <= sz -> 0 <= n -> sz * n <= zlen buf -> sz * n < 2 ^ 31 ->
    urow_eq (sz * n) (fun f => gzfwrite gops gfuel buf sz n f) (fun a => u_fwrite dvalid a sz n).
Definition uw_flush : Prop := forall fl, urow_eq 0 (fun f => gzflush gops gfuel f fl) (fun a => u_flush dvalid a fl).
Definition uw_setparams : Prop :=
  forall l st, in_int l -> in_int st ->
    urow_eq 0 (fun f => gzsetparams gops gfuel f l st) (fun a => u_setparams dvalid a l st).
Definition uw_printf : Prop :=
  forall fmt args, (forall out, vsnprintf fmt args = Some out -> zlen out <= 80) ->
    urow 80 (fun f => gzprintf gops gfuel f fmt args) (fun _ => True)
      (fun a => fst (u_printf dvalid vsnprintf a fmt args)) (fun _ _ => True).

(** The read side's rows: gzread's result is pinned (1.4: -1 also when nothing was read after a serious
    error); gzgets' handle is pinned when nothing is in [out]. *)
(** The read calls' triple, without the bytes read. *)
Definition drop3 {B D} (m : Monad.M GSt (option G * B * D)) : Monad.M GSt (option G * B) :=
  mbind m (fun p => mret (fst (fst p), snd (fst p))).

Definition ur_read : Prop :=
  forall len, 0 <= len < 2 ^ 31 -> urow_eq len (fun f => drop3 (gzread gops gfuel f len)) (fun a => u_read a len).
Definition ur_fread : Prop :=
  forall sz n, 0 <= sz < 2 ^ 31 -> 0 <= n < 2 ^ 31 -> sz * n < 2 ^ 31 ->
    urow (sz * n) (fun f => drop3 (gzfread gops gfuel sz n f)) (fun _ => True) (fun a => u_fread a sz n)
      (fun _ _ => True).
Definition ur_getc : Prop :=
  urow 1 (fun f => gzgetc gops gfuel f) (fun _ => True) u_getc (fun _ _ => True).
Definition ur_ungetc : Prop := forall c, urow_eq 1 (fun f => gzungetc gops gfuel c f) (fun a => u_ungetc a c).
Definition ur_gets : Prop :=
  forall len, 0 <= len ->
    urow len (fun f => gzgets gops gfuel f len) (fun a => c_have a = 0) (fun a => u_gets a len) (fun _ _ => True).
Definition ur_direct : Prop := urow 0 (fun f => gzdirect gops gfuel f) (fun _ => True) u_direct (fun _ _ => True).

(** gzlib's rows: gzseek and gzrewind pinned on a handle at [start] 0 (gz_open's lseek on its fresh fd), gzseek's
    also whose [how] is not COPY. *)
Definition ul_seek : Prop :=
  forall off w, off <= POS_MAX ->
    urow (Z.max 0 off) (fun f => gzseek gops f off w) (fun a => c_how a <> COPY /\ c_start a = 0)
      (fun a => fst (u_seek a off w)) (fun a r => c_how a <> COPY /\ c_start a = 0 -> r = snd (u_seek a off w)).
Definition ul_rewind : Prop :=
  urow 0 (fun f => gzrewind gops f) (fun a => c_start a = 0) (fun a => fst (u_rewind_st a)) (fun _ _ => True).
Definition ul_buffer : Prop := forall sz, sz < 2 ^ 30 -> urow_eq 0 (fun f => gzbuffer gops f sz) (fun a => u_buffer a sz).
Definition ul_offset : Prop :=
  urow 0 (fun f => mbind (gzoffset gops f) (fun r => mret (f, r))) (fun _ => True) (fun a => a) (fun _ _ => True).
Definition ul_clearerr : Prop :=
  urow 0 (fun f => mbind (gzclearerr gops f) (fun f' => mret (f', tt))) (fun _ => True) u_clearerr (fun _ _ => True).

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)


(** The slots of the handle's blocks (MHandle's [hblk], the blocks [own_g] counts). *)
Definition wslots (f : option G) : list Malloc.cptr := map fst (hblk dblocks iblocks f).

(** The model allocator is warm with exactly the handle's blocks live, each slot once. *)
Definition wh (f : option G) (s : GSt) : Prop :=
  warm (wslots f) (Prog.ps_m (gs_p s)) /\ List.NoDup (wslots f).

Definition u_malloc_w : Prop :=
  forall (S : list Malloc.cptr) s0 n, warm S (Prog.ps_m (gs_p s0)) -> Z.of_nat (length S) < WARM_L -> 1 <= n <= WARM_N ->
    ospecP ns (fun s _ => s = s0) (g_malloc n)
      (fun r s _ => exists p, r = Some p /\ ~ In (fst (fst p)) S /\ warm (fst (fst p) :: S) (Prog.ps_m (gs_p s))).
Definition u_iinit_w : Prop :=
  forall (S : list Malloc.cptr) s0, warm S (Prog.ps_m (gs_p s0)) -> List.NoDup S -> (length S <= 5)%nat ->
    ospecP ns (fun s _ => s = s0) i_init2
      (fun r s _ => exists i, r = inl i /\ List.NoDup (map fst (iblk iblocks i) ++ S)
                              /\ warm (map fst (iblk iblocks i) ++ S) (Prog.ps_m (gs_p s))).
Definition u_dinit_w : Prop :=
  forall lv st (S : list Malloc.cptr) s0, warm S (Prog.ps_m (gs_p s0)) -> List.NoDup S -> (length S <= 5)%nat ->
    ospecP ns (fun s _ => s = s0) (d_init2 lv st)
      (fun r s _ => match r with
                    | inl d => dvalid lv st = true /\ List.NoDup (map fst (dblk dblocks d) ++ S)
                               /\ warm (map fst (dblk dblocks d) ++ S) (Prog.ps_m (gs_p s))
                    | inr _ => dvalid lv st = false /\ warm S (Prog.ps_m (gs_p s))
                    end).

(** [urow] with the warm heap at the handle before and after. *)
Definition urow_w {A} (k : Z) (m : option G -> Monad.M GSt (option G * A)) (X : ctl -> Prop) (U : ctl -> ctl)
    (R : ctl -> A -> Prop) : Prop :=
  forall Y C g p s0,
    gz_room (Some g) k -> gz_low1 (Some g) -> fd_on s0 (g_fd g) p -> w_cap obound wcost s0 (Some g) k C ->
    wh (Some g) s0 -> g_again g = 0 ->
    ospecP ns (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (m (Some g))
      (fun r s mo => exists g', fst r = Some g' /\ R (alpha g) (snd r) /\ (X (alpha g) -> alpha g' = U (alpha g))
                                /\ wh (Some g') s /\ g_again g' = 0).

Definition urow_eq_w {A} (k : Z) (m : option G -> Monad.M GSt (option G * A)) (U : ctl -> ctl * A) : Prop :=
  urow_w k m (fun _ => True) (fun a => fst (U a)) (fun a r => r = snd (U a)).

Definition uw_putc_w : Prop := forall c, urow_eq_w 1 (fun f => gzputc gops gfuel f c) (fun a => u_putc dvalid a c).
Definition uw_puts_w : Prop :=
  forall s, urow_eq_w (zlen s) (fun f => gzputs gops gfuel f s) (fun a => u_puts dvalid a s).
Definition uw_fwrite_w : Prop :=
  forall buf sz n, 0 <= sz -> 0 <= n -> sz * n <= zlen buf -> sz * n < 2 ^ 31 ->
    urow_eq_w (sz * n) (fun f => gzfwrite gops gfuel buf sz n f) (fun a => u_fwrite dvalid a sz n).
Definition uw_flush_w : Prop :=
  forall fl, urow_eq_w 0 (fun f => gzflush gops gfuel f fl) (fun a => u_flush dvalid a fl).
Definition uw_setparams_w : Prop :=
  forall l st, in_int l -> in_int st ->
    urow_eq_w 0 (fun f => gzsetparams gops gfuel f l st) (fun a => u_setparams dvalid a l st).
Definition uw_printf_w : Prop :=
  forall fmt args, (forall out, vsnprintf fmt args = Some out -> zlen out <= 80) ->
    urow_w 80 (fun f => gzprintf gops gfuel f fmt args) (fun _ => True)
      (fun a => fst (u_printf dvalid vsnprintf a fmt args)) (fun _ _ => True).

Definition ur_read_w : Prop :=
  forall len, 0 <= len < 2 ^ 31 ->
    urow_eq_w len (fun f => drop3 (gzread gops gfuel f len)) (fun a => u_read a len).
Definition ur_fread_w : Prop :=
  forall sz n, 0 <= sz < 2 ^ 31 -> 0 <= n < 2 ^ 31 -> sz * n < 2 ^ 31 ->
    urow_w (sz * n) (fun f => drop3 (gzfread gops gfuel sz n f)) (fun _ => True) (fun a => u_fread a sz n)
      (fun _ _ => True).
Definition ur_getc_w : Prop :=
  urow_w 1 (fun f => gzgetc gops gfuel f) (fun _ => True) u_getc (fun _ _ => True).
Definition ur_ungetc_w : Prop := forall c, urow_eq_w 1 (fun f => gzungetc gops gfuel c f) (fun a => u_ungetc a c).
Definition ur_gets_w : Prop :=
  forall len, 0 <= len ->
    urow_w len (fun f => gzgets gops gfuel f len) (fun a => c_have a = 0) (fun a => u_gets a len) (fun _ _ => True).
Definition ur_direct_w : Prop :=
  urow_w 0 (fun f => gzdirect gops gfuel f) (fun _ => True) u_direct (fun _ _ => True).

Definition ul_seek_w : Prop :=
  forall off w, off <= POS_MAX ->
    urow_w (Z.max 0 off) (fun f => gzseek gops f off w) (fun a => c_how a <> COPY /\ c_start a = 0)
      (fun a => fst (u_seek a off w)) (fun a r => c_how a <> COPY /\ c_start a = 0 -> r = snd (u_seek a off w)).
Definition ul_rewind_w : Prop :=
  urow_w 0 (fun f => gzrewind gops f) (fun a => c_start a = 0) (fun a => fst (u_rewind_st a)) (fun _ _ => True).
Definition ul_buffer_w : Prop :=
  forall sz, sz < 2 ^ 30 -> urow_eq_w 0 (fun f => gzbuffer gops f sz) (fun a => u_buffer a sz).
Definition ul_offset_w : Prop :=
  urow_w 0 (fun f => mbind (gzoffset gops f) (fun r => mret (f, r))) (fun _ => True) (fun a => a) (fun _ _ => True).
Definition ul_clearerr_w : Prop :=
  urow_w 0 (fun f => mbind (gzclearerr gops f) (fun f' => mret (f', tt))) (fun _ => True) u_clearerr
    (fun _ _ => True).

End Rows.

(* ------------------------------------------------------------------------- *)
(* The model's tests and setters on the control fields (1.4, [again = 0])    *)
(* ------------------------------------------------------------------------- *)

Section Alpha.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

Lemma alpha_set_err : forall v (g : G), alpha (set_err v g) = cs_err v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_direct : forall v (g : G), alpha (set_direct v g) = cs_direct v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_junk : forall v (g : G), alpha (set_junk v g) = cs_junk v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_size : forall v (g : G), alpha (set_size v g) = cs_size v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_want : forall v (g : G), alpha (set_want v g) = cs_want v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_pos : forall v (g : G), alpha (set_pos v g) = cs_pos v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_have : forall v (g : G), alpha (set_have v g) = cs_have v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_xnext : forall v (g : G), alpha (set_xnext v g) = alpha g. Proof. reflexivity. Qed.
Lemma alpha_set_seek : forall v (g : G), alpha (set_seek v g) = cs_seek v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_skip : forall v (g : G), alpha (set_skip v g) = cs_skip v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_skip14 : forall v (g : G), alpha (set_skip14 v g) = cs_skip14 v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_how : forall v (g : G), alpha (set_how v g) = cs_how v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_eof : forall v (g : G), alpha (set_eof v g) = cs_eof v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_past : forall v (g : G), alpha (set_past v g) = cs_past v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_level : forall v (g : G), alpha (set_level v g) = cs_level v (alpha g). Proof. reflexivity. Qed.
Lemma alpha_set_strategy : forall v (g : G), alpha (set_strategy v g) = cs_strategy v (alpha g).
Proof. reflexivity. Qed.
Lemma alpha_set_again : forall v (g : G), alpha (set_again v g) = alpha g. Proof. reflexivity. Qed.
Lemma alpha_set_reset : forall v (g : G), alpha (set_reset v g) = alpha g. Proof. reflexivity. Qed.

(** The entry tests at [again = 0]. *)
Lemma not_writing_alpha : forall g : G, g_again g = 0 -> not_writing g = c_not_writing (alpha g).
Proof.
  intros g Ha. unfold not_writing, c_not_writing. cbn [alpha c_mode c_err]. rewrite Ha. cbn [Z.eqb].
  rewrite andb_true_r. reflexivity.
Qed.

Lemma not_reading_alpha : forall g : G, g_again g = 0 -> not_reading g = c_not_reading (alpha g).
Proof.
  intros g Ha. unfold not_reading, read_blocked, c_not_reading. cbn [alpha c_mode c_err c_have]. rewrite Ha.
  cbn [Z.eqb]. rewrite andb_true_r. reflexivity.
Qed.

End Alpha.
