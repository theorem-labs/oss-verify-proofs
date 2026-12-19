(** * GzInst.GzStdioMg — musl stdio as minigzip's harness uses it, over the instance's state (       , minigzip S2,
    2026-11-03).

    The harness (0001+0002+0003, minigzip_fuzzer.c md5 cddb7823) opens its files with fopen ("w", "rb", "wb"),
    reads them with fread, writes them with fwrite, closes them with fclose and reports with perror.  This file is
    the model those calls are walked against, on the minigzip instance's [GSt] (GzStW's ghost).

    FILE ACTIONS, in GzStW's style: the model computes lps's answer from the ghost and accepts only the response
    that carries it, so a machine contract meets only lps's answer.
    - [g_sys_ioctlFW]: __fdopen's TIOCGWINSZ on a writable FILE's fd ([Lib.Nodes] NIoctlF): -EBADF on a closed fd,
      else -ENOTTY;
    - [g_sys_readv2W]: __stdio_read's readv of the caller's buffer less one byte and the FILE's buffer ([Lib.Nodes]
      NReadvF): read's answer for the total ([GzStW.read_resW]); both addresses are picks, answered by the machine;
    - [g_sys_writevFW]: __stdio_write's writev on a write FILE's fd ([Lib.Nodes] NWritevF): lps's answer on a
      write-only fd (all the bytes at the offset, or -EINVAL past [rw_verify_area]'s bound); [munr] on any other fd
      and for an empty vector, which no stdio call of the harness makes.
    The opens, closes and unlinks are GzStW's and GzSt's ([g_sys_openW], [g_sys_close], [g_unlinkatW]).

    A FILE is a value of the harness model ([mfile]): its heap block, fd, direction, the bytes its buffer holds (a
    read FILE's rpos..rend, a write FILE's wbase..wpos), and its end-of-file flag.  musl's error flag never arises:
    the model is [munr] where lps's answer is one the harness never meets (a read error on a read FILE, a write that
    is not the whole vector, a read FILE closed with bytes still buffered).

    musl 1.2.x as linked in the 0003 candidate (sha256 23009b59..): fopen 0x249c0, __fmodeflags 0x24a9c,
    __fdopen 0x24b50, __stdio_read 0x24d28, __stdio_write 0x24e40, __stdio_close 0x24fdc, fread 0x2506c,
    __toread 0x251a8, fwrite 0x25518, fclose 0x245d0, ferror 0x2469c, perror 0x256a0. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes Decode RelSpecF Ceiling SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.

(* ------------------------------------------------------------------------- *)
(* Constants                                                                 *)
(* ------------------------------------------------------------------------- *)

(** __fmodeflags: "w" and "wb" give O_WRONLY|O_CREAT|O_TRUNC, "rb" O_RDONLY; fopen adds O_LARGEFILE. *)
Definition FOPEN_W : Z := 577.
Definition FOPEN_R : Z := 0.
Definition FOPEN_MODE : Z := 438.          (* 0666 *)
(** __fdopen's block: sizeof(FILE) 232, UNGET 8, BUFSIZ 1024. *)
Definition FILE_BLOCK : Z := 1264.
Definition FBUFSIZ : Z := 1024.

(* ------------------------------------------------------------------------- *)
(* A ledger test                                                             *)
(* ------------------------------------------------------------------------- *)

Fixpoint wl_eqb (a b : list (word * list byte)) : bool :=
  match a, b with
  | [], [] => true
  | (w, x) :: a', (w', x') :: b' => bv_eqb w w' && path_eqb x x' && wl_eqb a' b'
  | _, _ => false
  end.

Lemma wl_eqb_eq : forall a b, wl_eqb a b = true -> a = b.
Proof.
  induction a as [|[w x] a IH]; intros [|[w' x'] b] H; cbn [wl_eqb] in H; try discriminate H; [reflexivity|].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply bv_eqb_eq in H1. apply path_eqb_eq in H2. apply IH in H3. subst. reflexivity.
Qed.

Lemma wl_eqb_refl : forall a, wl_eqb a a = true.
Proof.
  induction a as [|[w x] a IH]; [reflexivity|]. cbn [wl_eqb].
  rewrite (proj2 (bv_eqb_eq w w) eq_refl), path_eqb_refl, IH. reflexivity.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* ioctl                                                                     *)
(* ------------------------------------------------------------------------- *)

Definition ioctl_resW (s : GSt) (fd : Z) : Z :=
  match gfd s fd with None => - EBADF | Some _ => - ENOTTY end.

Definition g_sys_ioctlFW (fd : Z) : M GSt Z :=
  mbind mget (fun s =>
    if fd_rangeb fd then msys (NIoctlF fd) (dec_isW (ioctl_resW s fd) (ioctl_resW s fd)) else munr).

(* ------------------------------------------------------------------------- *)
(* readv of two vectors                                                      *)
(* ------------------------------------------------------------------------- *)

(** The answer: an errno and nothing written, or the bytes [bs] scattered as [Lib.Nodes.readv2_writes]. *)
Definition dec_rv2W (B0 n0 B1 r : Z) (bs : list byte) (rsp : resp) : option unit :=
  match rsp with
  | mkEffectU w ws [] [] [] [] =>
      if r <? 0 then (if bv_eqb w (Z_to_bv 64 r) && wl_eqb ws [] then Some tt else None)
      else if bv_eqb w (len_word bs) && wl_eqb ws (readv2_writes B0 n0 B1 bs) then Some tt else None
  | _ => None
  end.

Lemma dec_rv2W_Some : forall B0 n0 B1 r bs rsp u, dec_rv2W B0 n0 B1 r bs rsp = Some u ->
  (r < 0 /\ rsp = eff0 (Z_to_bv 64 r)) \/
  (0 <= r /\ rsp = mkEffect (len_word bs) (readv2_writes B0 n0 B1 bs) []).
Proof.
  intros B0 n0 B1 r bs [w ws zs us cs ci] u H. unfold dec_rv2W in H.
  destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (Z.ltb_spec r 0) as [Hr|Hr].
  - left. split; [exact Hr|].
    destruct (bv_eqb w (Z_to_bv 64 r) && wl_eqb ws []) eqn:E; [|discriminate].
    apply andb_prop in E as [E1 E2]. apply bv_eqb_eq in E1. apply wl_eqb_eq in E2. subst. reflexivity.
  - right. split; [exact Hr|].
    destruct (bv_eqb w (len_word bs) && wl_eqb ws (readv2_writes B0 n0 B1 bs)) eqn:E; [|discriminate].
    apply andb_prop in E as [E1 E2]. apply bv_eqb_eq in E1. apply wl_eqb_eq in E2. subst. reflexivity.
Qed.

(** readv(fd, {B0, n0}, {B1, n1}): read's answer for n0 + n1 bytes. *)
Definition g_sys_readv2W (fd n0 n1 : Z) : M GSt (Z * list Z) :=
  mbind mget (fun s =>
    if fd_rangeb fd && (0 <? n0) && (0 <? n1) && (n0 + n1 <=? 0x7ffff000)
    then match read_resW s fd (n0 + n1) with
         | Some (r, bs, s') =>
             mbind pick_z (fun B0 => mbind pick_z (fun B1 =>
             mbind (msys (NReadvF fd B0 n0 B1 n1) (dec_rv2W B0 n0 B1 r bs)) (fun _ =>
             mbind (mput s') (fun _ => mret (r, map bv_unsigned bs)))))
         | None => munr
         end
    else munr).

(* ------------------------------------------------------------------------- *)
(* writev to a write FILE's fd                                               *)
(* ------------------------------------------------------------------------- *)

(** lps's answer to writev of [bs] (nonempty) on a write-only fd ([Lib.Nodes.writev_res]); [None] elsewhere. *)
Definition writev_resW (s : GSt) (fd : Z) (bs : list byte) : option (Z * GSt) :=
  match gfd s fd with
  | Some (FdFileW p off) =>
      (*          b1 (#2049): the fd holds an inode, which always has bytes; the position test stays *)
      if rw_pos_einvalb off (Z.of_nat (length bs)) then Some (- EINVAL, s)
      else Some (bv_unsigned (len_word bs), write_ghost fd bs s)
  | _ => None
  end.

Definition g_sys_writevFW (fd : Z) (bufs : list (list Z)) : M GSt Z :=
  mbind mget (fun s =>
    if fd_rangeb fd && (1 <=? zlen (concat bufs)) && (zlen (concat bufs) <=? 0x7ffff000)
       && Nat.leb 1 (length bufs) && Nat.leb (length bufs) 1024
    then match writev_resW s fd (bytes_of (concat bufs)) with
         | Some (r, s') =>
             mbind (msys (NWritevF fd (map bytes_of bufs)) (dec_isW r r)) (fun v => mbind (mput s') (fun _ => mret v))
         | None => munr
         end
    else munr).

Lemma writev_resW_p : forall st fd bs r st', writev_resW st fd bs = Some (r, st') -> gs_p st' = gs_p st.
Proof.
  intros st fd bs r st' H. unfold writev_resW in H.
  destruct (gfd st fd) as [[]|]; try discriminate H.
  destruct (rw_pos_einvalb _ _); injection H as <- <-; [reflexivity|].
  unfold write_ghost. cbv zeta. destruct (fd_lookup (gs_fds st) (Z_to_bv 64 fd)) as [[]|]; reflexivity.
Qed.

(** __stdio_write(f, s, |s|) with [b] buffered: one writev of [iov_start b s] (musl skips the empty first vector),
    which the harness needs to be the whole of both; any other answer of lps (-EINVAL past 2^63) is [munr]. *)
Definition mg_wvF (fd : Z) (b s : list Z) : M GSt unit :=
  r <- g_sys_writevFW fd (iov_start b s) ;;
  if r =? zlen b + zlen s then mret tt else munr.

(* ------------------------------------------------------------------------- *)
(* FILE                                                                      *)
(* ------------------------------------------------------------------------- *)

Record mfile := mkMFile {
  mf_ptr : gptr;      (* the block __fdopen allocated *)
  mf_fd : Z;
  mf_wr : bool;       (* opened "w" / "wb"; else "rb" *)
  mf_buf : list Z;    (* a read FILE's unread buffered bytes, a write FILE's unwritten ones *)
  mf_eof : bool       (* a read answered 0: musl's F_EOF *)
}.

Definition mf_with_buf (b : list Z) (f : mfile) : mfile := mkMFile (mf_ptr f) (mf_fd f) (mf_wr f) b (mf_eof f).
Definition mf_with_eof (f : mfile) : mfile := mkMFile (mf_ptr f) (mf_fd f) (mf_wr f) (mf_buf f) true.

(** fopen(path, "w" / "wb" / "rb"): the FILE, or [inr errno].  openat (no 'e', so no fcntl); __fdopen's malloc,
    whose failure leaves an errno the model does not know (a pick) after fopen's close of the fd; a write FILE's
    TIOCGWINSZ, whose -ENOTTY leaves the FILE fully buffered (a 0 would make it line buffered: [munr], since lps
    answers no fd so). *)
(** __fdopen(fd, mode): the block, or NULL when malloc fails. *)
Definition mg_fdopen (fd : Z) (wr : bool) : M GSt (option gptr) :=
  o <- g_malloc FILE_BLOCK ;;
  match o with
  | None => mret None
  | Some p =>
      (if wr then r <- g_sys_ioctlFW fd ;; (if r =? 0 then munr else mret tt) else mret tt) ;;;
      mret (Some p)
  end.

Definition mg_fopen (path : list Z) (wr : bool) : M GSt (mfile + Z) :=
  fd <- g_sys_openW path (if wr then FOPEN_W else FOPEN_R) FOPEN_MODE ;;
  if fd <? 0 then mret (inr (- fd)) else
  o <- mg_fdopen fd wr ;;
  match o with
  | None => _ <- g_sys_close fd ;; e <- pick_z ;; mret (inr e)
  | Some p => mret (inl (mkMFile p fd wr [] false))
  end.

(** __stdio_read(f, dest, len), 1 <= len, after __toread emptied the buffer: readv of len - 1 bytes to dest and
    FBUFSIZ to the buffer (read of the buffer alone when len = 1).  The bytes dest receives, and the FILE. *)
Definition mg_stdio_read (f : mfile) (len : Z) : M GSt (list Z * mfile) :=
  '(r, bs) <- (if len =? 1 then g_sys_readW (mf_fd f) FBUFSIZ else g_sys_readv2W (mf_fd f) (len - 1) FBUFSIZ) ;;
  if r <? 0 then munr
  else if r =? 0 then mret ([], mf_with_eof f)
  else if r <=? len - 1 then mret (bs, f)
  else mret (firstn (Z.to_nat len) bs, mf_with_buf (skipn (Z.to_nat len) bs) f).

(** fread's loop once the buffer is empty: __toread (EOF if F_EOF), then f->read, until [len] bytes or a 0. *)
Fixpoint mg_fread_loop (fuel : nat) (f : mfile) (len : Z) : M GSt (list Z * mfile) :=
  match fuel with
  | O => munr
  | S fuel' =>
      if len <=? 0 then mret ([], f)
      else if mf_eof f then mret ([], f)
      else '(bs, f') <- mg_stdio_read f len ;;
           if zlen bs =? 0 then mret ([], f')
           else '(rest, f'') <- mg_fread_loop fuel' f' (len - zlen bs) ;; mret (bs ++ rest, f'')
  end.

(** fread(dest, 1, n, f) on a read FILE: the buffered bytes first, then the loop. *)
Definition mg_fread (f : mfile) (n : Z) : M GSt (list Z * mfile) :=
  let k := Z.min (zlen (mf_buf f)) n in
  '(rest, f') <- mg_fread_loop (S (Z.to_nat (n - k))) (mf_with_buf (skipn (Z.to_nat k) (mf_buf f)) f) (n - k) ;;
  mret (firstn (Z.to_nat k) (mf_buf f) ++ rest, f').

(** fwrite(src, 1, |s|, f) on a write FILE (fully buffered): into the buffer if it fits, else one writev of the
    buffered bytes and [s] (__stdio_write), which lps answers with the whole vector. *)
Definition mg_fwrite (f : mfile) (s : list Z) : M GSt (Z * mfile) :=
  if FBUFSIZ - zlen (mf_buf f) <? zlen s then
    mg_wvF (mf_fd f) (mf_buf f) s ;;; mret (zlen s, mf_with_buf [] f)
  else mret (zlen s, mf_with_buf (mf_buf f ++ s) f).

(** fclose(f): fflush (a write FILE's buffered bytes; the harness closes a read FILE only with its buffer empty),
    __stdio_close's close, free of the block (getln_buf is NULL: free(0) does nothing).  0, or -1 when close
    failed. *)
Definition mg_fclose (f : mfile) : M GSt Z :=
  (if zlen (mf_buf f) =? 0 then mret tt
   else if mf_wr f then mg_wvF (mf_fd f) (mf_buf f) []
   else munr) ;;;
  r <- g_sys_close (mf_fd f) ;;
  _ <- g_free (Some (mf_ptr f)) ;;
  mret (if r =? 0 then 0 else -1).

(** perror(msg) with errno [e]: stderr is unbuffered, so each fwrite and fputc is one write of its bytes. *)
Definition mg_perror (strerror : Z -> list Z) (msg : list Z) (e : Z) : M GSt unit :=
  (if zlen msg =? 0 then mret tt
   else stderr_fwrite msg ;;; stderr_fwrite [58] ;;; stderr_fwrite [32]) ;;;
  stderr_fwrite (strerror e) ;;; stderr_fwrite [10].

End WithCeiling.
