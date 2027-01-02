(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Gz.GzOps — the effects of the gz layer, musl's syscall wrappers, [gz_error], [gz_reset]

    Every gz function is generic over [gz_ops M ptr DS IS] (the style of [Spec.ZTarget.target_ops]):
    - a monad ([gret] / [gbind]) with [gunr] for "not reached" (fuel run out, a case the instance
      shows impossible);
    - the allocator ([gmalloc] / [gfree]), and [gfresh]: the bytes a fresh allocation holds.  The gz
      layer does read some of them before writing them: [gz_zero] run before [gz_init] (a forward
      [gzseek] on a write file before its first write, then [gzputc], [gzflush], [gzsetparams] or
      [gzclose_w]) zeroes [n = size = 0] bytes, lets [gz_comp] allocate [in], and then compresses
      [in] as malloc left it (zlib 1.3.1, gzwrite.c [gz_zero]).  [gfresh] is an effect: those bytes
      are whatever the machine's memory holds, which a model of the program cannot compute from its
      input in general (a later call of the adapter reuses the blocks an earlier call freed), so an
      instance answers it the way it answers the harness's uninitialized stack cells;
    - RAW system calls: each returns what the kernel returns, a count or a negated errno.  musl's
      wrappers ([write]'s and [close]'s conversion to -1 and errno) are modelled here, over them, so an
      instance only supplies the kernel's answers;
    - musl's pure text functions the gz layer uses: [strerror], and [vsnprintf]'s complete output;
    - the zlib calls the gz layer makes on its [z_stream], as functions of the stream state ([DS] for
      deflate, [IS] for inflate).  The stream's own allocations happen inside [gd_init2] / [gd_end] (and
      the inflate pair), in [M].

    The harness model instantiates [gz_ops] with its monad and its syscall nodes; the zlib calls with
    submission 5's deflate model (deflateParams from submission 20's) and the inflate model. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs.
Import ListNotations.
Local Open Scope Z_scope.

(** A [gzprintf] argument, after the default promotions: an [int], a [double] (its IEEE-754 bits), or
    a string (the bytes up to its NUL). *)
Inductive gz_arg : Type :=
| GaInt (v : Z)
| GaDouble (bits : Z)
| GaStr (s : list Z).

Record gz_ops (M : Type -> Type) (ptr DS IS : Type) : Type := mkGzOps {
  gret : forall A : Type, A -> M A;
  gbind : forall A B : Type, M A -> (A -> M B) -> M B;
  gunr : forall A : Type, M A;

  gmalloc : Z -> M (option ptr);
  gfree : option ptr -> M unit;
  gfresh : ptr -> Z -> M (list Z);              (* the n bytes a fresh allocation holds *)

  (* raw system calls: the kernel's result *)
  gsys_write : Z -> list Z -> M Z;              (* write(fd, bytes) *)
  gsys_read : Z -> Z -> M (Z * list Z)%type;         (* read(fd, count): result, the bytes read *)
  gsys_lseek : Z -> Z -> Z -> M Z;              (* lseek(fd, offset, whence) *)
  gsys_close : Z -> M Z;                        (* close(fd) *)
  gsys_open : list Z -> Z -> Z -> M Z;          (* open(path, flags, mode) *)
  gsys_fcntl : Z -> Z -> Z -> M Z;              (* fcntl(fd, cmd, arg) *)

  (* musl text *)
  gstrerror : Z -> list Z;                      (* strerror(e), no NUL *)
  gvsnprintf : list Z -> list gz_arg -> option (list Z);
      (* the complete output vsnprintf counts (Some), or its -1 (None) *)

  (* zlib, deflate side: deflateInit2(strm, level, Z_DEFLATED, MAX_WBITS + 16, DEF_MEM_LEVEL,
     strategy) gives the state, or its return code *)
  gd_init2 : Z -> Z -> M (DS + Z)%type;
  (* deflate(strm, flush): state, the avail_in bytes, avail_out, flush ->
     state, bytes consumed, bytes written at next_out, return code *)
  gd_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z)%type;
  gd_reset : DS -> DS;                          (* deflateReset *)
  (* deflateParams(strm, level, strategy), called with avail_in = 0: state, avail_out, level,
     strategy -> state, bytes written at next_out, return code *)
  gd_params : DS -> Z -> Z -> Z -> (DS * list Z * Z)%type;
  gd_end : DS -> M Z;                           (* deflateEnd *)

  (* zlib, inflate side *)
  gi_init2 : M (IS + Z)%type;                        (* inflateInit2(strm, 15 + 16) *)
  (* inflate(strm, Z_NO_FLUSH): state, the avail_in bytes, avail_out ->
     state, bytes consumed, bytes written at next_out, return code, strm->msg ([None] = NULL).  In [M]: inflate
     allocates its window on its first output (updatewindow's ZALLOC). *)
  gi_inflate : IS -> list Z -> Z -> M (IS * Z * list Z * Z * option (list Z))%type;
  gi_reset : IS -> IS;                          (* inflateReset *)
  gi_end : IS -> M Z                            (* inflateEnd *)
}.
Arguments gret {M ptr DS IS} _ {A}.
Arguments gbind {M ptr DS IS} _ {A B}.
Arguments gunr {M ptr DS IS} _ {A}.
Arguments gmalloc {M ptr DS IS}.
Arguments gfree {M ptr DS IS}.
Arguments gfresh {M ptr DS IS}.
Arguments gsys_write {M ptr DS IS}.
Arguments gsys_read {M ptr DS IS}.
Arguments gsys_lseek {M ptr DS IS}.
Arguments gsys_close {M ptr DS IS}.
Arguments gsys_open {M ptr DS IS}.
Arguments gsys_fcntl {M ptr DS IS}.
Arguments gstrerror {M ptr DS IS}.
Arguments gvsnprintf {M ptr DS IS}.
Arguments gd_init2 {M ptr DS IS}.
Arguments gd_deflate {M ptr DS IS}.
Arguments gd_reset {M ptr DS IS}.
Arguments gd_params {M ptr DS IS}.
Arguments gd_end {M ptr DS IS}.
Arguments gi_init2 {M ptr DS IS}.
Arguments gi_inflate {M ptr DS IS}.
Arguments gi_reset {M ptr DS IS}.
Arguments gi_end {M ptr DS IS}.

Section Ops.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).

Local Notation "x <- m ;; k" := (gbind ops m (fun x => k))
  (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (gbind ops m (fun x => match x with p => k end))
  (at level 61, p pattern, m at next level, right associativity).
Local Notation "m ;;; k" := (gbind ops m (fun _ => k)) (at level 61, right associativity).

(* ------------------------------------------------------------------------- *)
(* musl's wrappers                                                           *)
(* ------------------------------------------------------------------------- *)

(** __syscall_ret: a raw result in [-4095, -1] is an error. *)
Definition sys_failed (r : Z) : bool := (-4095 <=? r) && (r <? 0).

(** write(fd, buf, n): the count, or [inr errno] (C: -1 with errno set). *)
Definition c_write (fd : Z) (bs : list Z) : M (Z + Z)%type :=
  r <- gsys_write ops fd bs ;;
  ret (if sys_failed r then inr (- r) else inl r).

(** read(fd, buf, n): the count and the bytes, or [inr errno]. *)
Definition c_read (fd n : Z) : M ((Z * list Z) + Z)%type :=
  '(r, bs) <- gsys_read ops fd n ;;
  ret (if sys_failed r then inr (- r) else inl (r, bs)).

(** close(fd): musl turns EINTR into success; 0, or [inr errno]. *)
Definition c_close (fd : Z) : M (Z + Z)%type :=
  r <- gsys_close ops fd ;;
  let r := if r =? - EINTR then 0 else r in
  ret (if sys_failed r then inr (- r) else inl r).

(** open(path, flags, mode): the mode argument is read only with O_CREAT; with O_CLOEXEC a
    successful open is followed by fcntl(fd, F_SETFD, FD_CLOEXEC), whose result musl ignores.
    The fd, or [inr errno]. *)
Definition c_open (path : list Z) (flags mode : Z) : M (Z + Z)%type :=
  r <- gsys_open ops path flags (if Z.land flags O_CREAT =? 0 then 0 else mode) ;;
  (if (0 <=? r) && negb (Z.land flags O_CLOEXEC =? 0)
   then _ <- gsys_fcntl ops r F_SETFD FD_CLOEXEC ;; ret tt
   else ret tt) ;;;
  ret (if sys_failed r then inr (- r) else inl r).

(** lseek(fd, off, whence): the offset, or [inr errno]. *)
Definition c_lseek (fd off whence : Z) : M (Z + Z)%type :=
  r <- gsys_lseek ops fd off whence ;;
  ret (if sys_failed r then inr (- r) else inl r).

(* ------------------------------------------------------------------------- *)
(* gz_error (gzlib.c)                                                        *)
(* ------------------------------------------------------------------------- *)

(** [gz_error(state, err, msg)] (gzlib.c 1.4 l.559-590), [msg = None] for NULL.  A previous message is freed
    (unless the previous error was Z_MEM_ERROR, which never allocates one); with a message other than for
    Z_MEM_ERROR, "path: msg" is allocated, and an allocation failure turns the error into Z_MEM_ERROR.
    1.4 (O5): a fatal error no longer clears [x.have], so output already decompressed stays readable. *)
Definition gz_error (g : G) (err : Z) (msg : option (list Z)) : M G :=
  g1 <- match g_msg g with
        | Some (p, _) =>
            (if negb (g_err g =? Z_MEM_ERROR) then gfree ops (Some p) else ret tt) ;;;
            ret (set_msg None g)
        | None => ret g
        end ;;
  let g3 := set_err err g1 in
  match msg with
  | None => ret g3
  | Some m =>
      if err =? Z_MEM_ERROR then ret g3
      else
        let path := snd (g_path g3) in
        p <- gmalloc ops (zlen path + zlen m + 3) ;;
        match p with
        | None => ret (set_err Z_MEM_ERROR g3)
        | Some q => ret (set_msg (Some (q, path ++ [58; 32] ++ m)) g3)   (* "%s%s%s", path, ": ", msg *)
        end
  end.

(** [gz_reset(state)] (gzlib.c 1.4 l.69-84): past = 0 in both modes; reading also sets junk = -1 (first
    member); again = 0; skip = 0 (1.3.1 cleared seek only; the ghost seek follows skip, set_skip14). *)
Definition gz_reset (g : G) : M G :=
  let g1 := set_past 0 (set_have 0 g) in
  let g2 := if g_mode g1 =? GZ_READ then set_junk (-1) (set_how LOOK (set_eof 0 g1)) else set_reset 0 g1 in
  let g3 := set_skip14 0 (set_again 0 g2) in
  g4 <- gz_error g3 Z_OK None ;;
  ret (set_ain 0 (set_pos 0 g4)).

End Ops.
