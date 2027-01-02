(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Gz.GzLib — the reference model of zlib's gzlib.c

    [gz_open] / [gzopen], [gzbuffer], [gzrewind], [gzseek64] / [gzseek], [gztell64] / [gztell],
    [gzoffset64] / [gzoffset], [gzeof], [gzerror], [gzclearerr] ([gz_error] and [gz_reset] are in
    [GzOps]; [gzclose], which dispatches to gzread.c / gzwrite.c, is in [GzClose]).

    z_off_t is [long], 64 bits on riscv64, so [gzseek] / [gztell] / [gzoffset] equal their 64-bit
    versions (the C truncation test never fires). *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzOps.
Import ListNotations.
Local Open Scope Z_scope.

(** What gz_open's mode loop computes. *)
Record gzmode : Type := mkMode {
  pm_mode : Z;
  pm_level : Z;
  pm_strategy : Z;
  pm_direct : Z;
  pm_cloexec : bool;
  pm_excl : bool;
  pm_nonblock : bool              (* 1.4: mode 'N' *)
}.

Definition mode0 : gzmode := mkMode GZ_NONE Z_DEFAULT_COMPRESSION Z_DEFAULT_STRATEGY 0 false false false.

Definition pm_set_mode (v : Z) (p : gzmode) : gzmode :=
  mkMode v (pm_level p) (pm_strategy p) (pm_direct p) (pm_cloexec p) (pm_excl p) (pm_nonblock p).
Definition pm_set_level (v : Z) (p : gzmode) : gzmode :=
  mkMode (pm_mode p) v (pm_strategy p) (pm_direct p) (pm_cloexec p) (pm_excl p) (pm_nonblock p).
Definition pm_set_strategy (v : Z) (p : gzmode) : gzmode :=
  mkMode (pm_mode p) (pm_level p) v (pm_direct p) (pm_cloexec p) (pm_excl p) (pm_nonblock p).
Definition pm_set_direct (v : Z) (p : gzmode) : gzmode :=
  mkMode (pm_mode p) (pm_level p) (pm_strategy p) v (pm_cloexec p) (pm_excl p) (pm_nonblock p).
Definition pm_set_cloexec (p : gzmode) : gzmode :=
  mkMode (pm_mode p) (pm_level p) (pm_strategy p) (pm_direct p) true (pm_excl p) (pm_nonblock p).
Definition pm_set_excl (p : gzmode) : gzmode :=
  mkMode (pm_mode p) (pm_level p) (pm_strategy p) (pm_direct p) (pm_cloexec p) true (pm_nonblock p).
Definition pm_set_nonblock (p : gzmode) : gzmode :=
  mkMode (pm_mode p) (pm_level p) (pm_strategy p) (pm_direct p) (pm_cloexec p) (pm_excl p) true.

(** The [while ( *mode)] loop over the mode string's bytes (before its NUL).  [None]: a '+'
    (gz_open frees the state and returns NULL at once). *)
Fixpoint parse_mode (m : list Z) (p : gzmode) : option gzmode :=
  match m with
  | [] => Some p
  | c :: m' =>
      if (48 <=? c) && (c <=? 57) then parse_mode m' (pm_set_level (c - 48) p)     (* '0'..'9' *)
      else if c =? 114 then parse_mode m' (pm_set_mode GZ_READ p)                   (* 'r' *)
      else if c =? 119 then parse_mode m' (pm_set_mode GZ_WRITE p)                  (* 'w' *)
      else if c =? 97 then parse_mode m' (pm_set_mode GZ_APPEND p)                  (* 'a' *)
      else if c =? 43 then None                                                     (* '+' *)
      else if c =? 101 then parse_mode m' (pm_set_cloexec p)                        (* 'e' *)
      else if c =? 120 then parse_mode m' (pm_set_excl p)                           (* 'x' *)
      else if c =? 102 then parse_mode m' (pm_set_strategy Z_FILTERED p)            (* 'f' *)
      else if c =? 104 then parse_mode m' (pm_set_strategy Z_HUFFMAN_ONLY p)        (* 'h' *)
      else if c =? 82 then parse_mode m' (pm_set_strategy Z_RLE p)                  (* 'R' *)
      else if c =? 70 then parse_mode m' (pm_set_strategy Z_FIXED p)                (* 'F' *)
      else if c =? 71 then parse_mode m' (pm_set_direct (-1) p)                     (* 'G' (1.4, O4) *)
      else if c =? 78 then parse_mode m' (pm_set_nonblock p)                        (* 'N' (1.4, O4) *)
      else if c =? 84 then parse_mode m' (pm_set_direct 1 p)                        (* 'T' *)
      else parse_mode m' p                                                          (* 'b', others *)
  end.

(** The flags gz_open passes to open() (1.4: with O_NONBLOCK for 'N'). *)
Definition gz_oflag (mode : Z) (cloexec excl nonblock : bool) : Z :=
  Z.lor (if nonblock then O_NONBLOCK else 0) (Z.lor O_LARGEFILE
    (Z.lor (if cloexec then O_CLOEXEC else 0)
       (if mode =? GZ_READ then O_RDONLY
        else Z.lor O_WRONLY (Z.lor O_CREAT (Z.lor (if excl then O_EXCL else 0)
                                                    (if mode =? GZ_WRITE then O_TRUNC else O_APPEND)))))).

Section Lib.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).
Local Notation unr := (gunr ops).
Local Notation "x <- m ;; k" := (gbind ops m (fun x => k))
  (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (gbind ops m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).
Local Notation "m ;;; k" := (gbind ops m (fun _ => k)) (at level 61, right associativity).

(** [state->mode != GZ_READ && state->mode != GZ_WRITE] *)
Definition not_rw (g : G) : bool := negb ((g_mode g =? GZ_READ) || (g_mode g =? GZ_WRITE)).

(* ------------------------------------------------------------------------- *)
(* gz_open                                                                   *)
(* ------------------------------------------------------------------------- *)

(** gz_open(path, fd, mode) for a path ([path] and [mode]: the bytes before their NULs).  The fields
    gz_open leaves unset ([x.next], [in], [out], [start] when writing, [skip], the stream's
    [next_out] / [avail_out]) are written before they are read; the model starts them at 0 / [None]. *)
Definition gz_open (path : list Z) (fd : Z) (mode : list Z) : M (option G) :=
  sp <- gmalloc ops GZ_STATE_SIZE ;;
  match sp with
  | None => ret None
  | Some p =>
      match parse_mode mode mode0 with
      | None => gfree ops (Some p) ;;; ret None
      | Some pm =>
          if pm_mode pm =? GZ_NONE then gfree ops (Some p) ;;; ret None
          (* 1.4 (O4): reading can't force transparent ('T'); 'G' (direct -1) has no meaning when writing *)
          else if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 1) then gfree ops (Some p) ;;; ret None
          else if negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1) then gfree ops (Some p) ;;; ret None
          else
            (* reading: 1 = auto-detect (transparent until a gzip header is seen), -1 = gzip only *)
            let direct := if (pm_mode pm =? GZ_READ) && (pm_direct pm =? 0) then 1 else pm_direct pm in
            pp <- gmalloc ops (zlen path + 1) ;;
            match pp with
            | None => gfree ops (Some p) ;;; ret None
            | Some q =>
                (* snprintf(state->path, len + 1, "%s", path) copies the whole path *)
                let oflag := gz_oflag (pm_mode pm) (pm_cloexec pm) (pm_excl pm) (pm_nonblock pm) in
                rfd <- (if fd =? -1 then c_open ops path oflag 438   (* 0666 *)
                        else
                          (* 1.4: a caller's fd takes O_NONBLOCK / FD_CLOEXEC by fcntl *)
                          (if pm_nonblock pm then
                             fl <- gsys_fcntl ops fd F_GETFL 0 ;;
                             _ <- gsys_fcntl ops fd F_SETFL (Z.lor (if sys_failed fl then -1 else fl) O_NONBLOCK) ;;
                             ret tt
                           else ret tt) ;;;
                          (if pm_cloexec pm then
                             fd0 <- gsys_fcntl ops fd F_GETFD 0 ;;
                             _ <- gsys_fcntl ops fd F_SETFD (Z.lor (if sys_failed fd0 then -1 else fd0) FD_CLOEXEC) ;;
                             ret tt
                           else ret tt) ;;;
                          ret (inl fd)) ;;
                match rfd with
                | inr _ => gfree ops (Some q) ;;; gfree ops (Some p) ;;; ret None
                | inl fd' =>
                    let g0 : G :=
                      (* 1.4: junk and again start at 0 here; gz_reset sets them (junk = -1 when reading) *)
                      mkGz p (mkX 0 0 0) (pm_mode pm) fd' (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None [])
                           direct 0 LOOK 0 0 0 0 (pm_level pm) (pm_strategy pm) 0 0 0 Z_OK None
                           (mkStrm (SrcIn 0) 0 0 0 ZNone) in
                    g1 <- (if pm_mode pm =? GZ_APPEND then
                             (* LSEEK(fd, 0, SEEK_END), so gzoffset() is correct *)
                             _ <- c_lseek ops fd' 0 SEEK_END ;; ret (set_mode GZ_WRITE g0)
                           else ret g0) ;;
                    g2 <- (if g_mode g1 =? GZ_READ then
                             r <- c_lseek ops fd' 0 SEEK_CUR ;;
                             ret (set_start (match r with inl o => o | inr _ => 0 end) g1)
                           else ret g1) ;;
                    g3 <- gz_reset ops g2 ;;
                    ret (Some g3)
                end
            end
      end
  end.

Definition gzopen (path mode : list Z) : M (option G) := gz_open path (-1) mode.

(* ------------------------------------------------------------------------- *)
(* gzbuffer, gzrewind, gzseek, gztell, gzoffset                              *)
(* ------------------------------------------------------------------------- *)

(** gzbuffer(file, size), [size] unsigned. *)
Definition gzbuffer (f : option G) (size : Z) : M (option G * Z)%type :=
  match f with
  | None => ret (None, -1)
  | Some g =>
      if not_rw g then ret (Some g, -1)
      else if negb (g_size g =? 0) then ret (Some g, -1)
      else if size >=? 2 ^ 31 then ret (Some g, -1)   (* (size << 1) < size *)
      else ret (Some (set_want (Z.max size 8) g), 0)
  end.

(** gzrewind(file): reading only. *)
Definition gzrewind_st (g : G) : M (G * Z)%type :=
  if negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) then ret (g, -1)
  else
    r <- c_lseek ops (g_fd g) (g_start g) SEEK_SET ;;
    match r with
    | inr _ => ret (g, -1)
    | inl _ => g' <- gz_reset ops g ;; ret (g', 0)
    end.

Definition gzrewind (f : option G) : M (option G * Z)%type :=
  match f with
  | None => ret (None, -1)
  | Some g => '(g', r) <- gzrewind_st g ;; ret (Some g', r)
  end.

(** gzseek64(file, offset, whence). *)
Definition gzseek64 (f : option G) (offset whence : Z) : M (option G * Z)%type :=
  match f with
  | None => ret (None, -1)
  | Some g =>
      if not_rw g then ret (Some g, -1)
      else if negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) then ret (Some g, -1)
      else if negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) then ret (Some g, -1)
      else
        (* 1.4 (gzlib.c 1.4 l.389-439): the absolute position; a pending skip counts only before end of file
           (past); overflow and before-start are refused first *)
        let pos0 := if whence =? SEEK_SET then 0
                    else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g) in
        (* 1.4 with madler/zlib PR #1361 applied (the gzio submission's patch 06,           s1;                   ):
           the overflow test runs only for pos0 > 0, so after a gzungetc at the start of a file (x.pos -1) a SEEK_CUR
           is no longer refused; the before-start test is unchanged *)
        if (0 <? pos0) && (offset >? GZ_OFF_MAX - pos0) then ret (Some g, -1)
        else if offset <? - pos0 then ret (Some g, -1)
        else
        let pos := pos0 + offset in
        (* PR #1361: from a negative x.pos the displacement pos - x.pos must fit in z_off64_t *)
        if (x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos) then ret (Some g, -1)
        else
        if (g_mode g =? GZ_READ) && (g_how g =? COPY) then
          (* within the raw area while reading: just go there *)
          r <- c_lseek ops (g_fd g) (pos - x_pos (g_x g) - x_have (g_x g)) SEEK_CUR ;;
          match r with
          | inr _ => ret (Some g, -1)
          | inl _ =>
              g2 <- gz_error ops (set_skip14 0 (set_past 0 (set_eof 0 (set_have 0 g)))) Z_OK None ;;
              ret (Some (set_pos pos (set_ain 0 g2)), pos)
          end
        else
          (* a backward seek: writing can't; reading rewinds, then skips *)
          '(g2, ok) <-
            (if pos <? x_pos (g_x g) then
               if negb (g_mode g =? GZ_READ) then ret (g, false)
               else '(g', r) <- gzrewind_st g ;; ret (g', negb (r =? -1))
             else ret (g, true)) ;;
          if negb ok then ret (Some g2, -1)
          else
            let off2 := pos - x_pos (g_x g2) in
            (* reading: skip what is in the output buffer (GT_OFF is false) *)
            let '(g3, off3) :=
              if g_mode g2 =? GZ_READ then
                let n := if x_have (g_x g2) >? off2 then off2 else x_have (g_x g2) in
                (set_pos (x_pos (g_x g2) + n) (set_xnext (x_next (g_x g2) + n) (set_have (x_have (g_x g2) - n) g2)),
                 off2 - n)
              else (g2, off2) in
            (* request the skip (1.4 stores it even when 0; the ghost seek follows) *)
            ret (Some (set_skip14 off3 g3), pos)
  end.

Definition gzseek := gzseek64.

(** gztell64(file) (1.4: a pending skip counts only before end of file). *)
Definition gztell64 (f : option G) : Z :=
  match f with
  | None => -1
  | Some g =>
      if not_rw g then -1 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)
  end.

Definition gztell := gztell64.

(** gzoffset64(file). *)
Definition gzoffset64 (f : option G) : M Z :=
  match f with
  | None => ret (-1)
  | Some g =>
      if not_rw g then ret (-1)
      else
        r <- c_lseek ops (g_fd g) 0 SEEK_CUR ;;
        match r with
        | inr _ => ret (-1)
        | inl o => ret (if g_mode g =? GZ_READ then o - s_ain (g_strm g) else o)
        end
  end.

Definition gzoffset := gzoffset64.

(* ------------------------------------------------------------------------- *)
(* gzeof, gzerror, gzclearerr                                                *)
(* ------------------------------------------------------------------------- *)

(** gzeof(file). *)
Definition gzeof (f : option G) : Z :=
  match f with
  | None => 0
  | Some g => if not_rw g then 0 else if g_mode g =? GZ_READ then g_past g else 0
  end.

(** gzerror(file, &errnum): the message ([None] = NULL) and what is stored in [*errnum] ([None]: not
    written). *)
Definition gzerror (f : option G) : option (list Z) * option Z :=
  match f with
  | None => (None, None)
  | Some g =>
      if not_rw g then (None, None)
      else (Some (if g_err g =? Z_MEM_ERROR then msg_out_of_memory
                  else match g_msg g with None => [] | Some (_, m) => m end),
            Some (g_err g))
  end.

(** gzclearerr(file). *)
Definition gzclearerr (f : option G) : M (option G) :=
  match f with
  | None => ret None
  | Some g =>
      if not_rw g then ret (Some g)
      else
        let g1 := if g_mode g =? GZ_READ then set_past 0 (set_eof 0 g) else g in
        g2 <- gz_error ops g1 Z_OK None ;;
        ret (Some g2)
  end.

End Lib.
