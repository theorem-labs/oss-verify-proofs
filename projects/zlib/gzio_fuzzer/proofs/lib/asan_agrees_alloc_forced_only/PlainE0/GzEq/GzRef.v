(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Lib.ITree Lib.Nodes Lib.RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioDecode GzH.GzioNodes GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarnessP.
(* the reference's deflate is the ROOT
   GzW/DInstance and GzDP/DP_Bridge, the ones the equivalence stage's light instance GzModelsL names, so RDS and GDS
   are one type; E0's copies differ only in their DInitKit / DInit2c imports (DP_Model byte-equal) *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require GzDP.DP_Bridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation fdtab := (list (word * FdEntry)).

(* ------------------------------------------------------------------------- *)
(* State                                                                     *)
(* ------------------------------------------------------------------------- *)

Record RSt := mkRSt {
  r_fds : fdtab;          (* lps's fd table *)
  r_fs : Fs.Fs;           (* lps's file system *)
  r_next : Z;             (* the next address the allocator hands out *)
  r_w : list bool         (* the refusal word still to read *)
}.

Definition rs_fds (v : fdtab) (s : RSt) : RSt := mkRSt v (r_fs s) (r_next s) (r_w s).
Definition rs_fs (v : Fs.Fs) (s : RSt) : RSt := mkRSt (r_fds s) v (r_next s) (r_w s).
Definition rs_next (v : Z) (s : RSt) : RSt := mkRSt (r_fds s) (r_fs s) v (r_w s).
Definition rs_w (v : list bool) (s : RSt) : RSt := mkRSt (r_fds s) (r_fs s) (r_next s) v.

(** The next bit of the word (false once it is used up). *)
Definition r_bit : M RSt bool :=
  fun s => match r_w s with
           | [] => Ret (Ok (false, s))
           | b :: w => Ret (Ok (b, rs_w w s))
           end.

(* ------------------------------------------------------------------------- *)
(* GzSt's ghost functions over (fds, fs)                                     *)
(* ------------------------------------------------------------------------- *)

(** Each is GzSt's with [gs_fds] / [gs_fs] read from [RSt]; [*_eq] below says so for every [PState]. *)
Definition r_gfd (s : RSt) (fd : Z) : option FdEntry := fd_lookup (r_fds s) (Z_to_bv 64 fd).

Definition r_write_ghost (fd : Z) (bs : list byte) (s : RSt) : RSt :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (r_fds s) k with
  | Some (FdFileW p off) =>
      match fs_lookup (r_fs s) p with
      | Some data => rs_fs (fs_set (r_fs s) p (file_write data off bs))
                       (rs_fds (fd_insert (r_fds s) k (FdFileW p (off + len_word bs)%bv)) s)
      | None => s
      end
  | Some (FdFileA p off) =>
      match fs_lookup (r_fs s) p with
      | Some data => rs_fs (fs_set (r_fs s) p (file_write data (len_word data) bs))
                       (rs_fds (fd_insert (r_fds s) k (FdFileA p (append_new_pos data bs off))) s)
      | None => s
      end
  | _ => s
  end.

Definition r_seek (s : RSt) (fd off whence : Z) : seek_ans :=
  match r_gfd s fd with
  | None => SkErr EBADF
  | Some e =>
      match fe_file e with
      | Some (p, cur) =>
          match fs_lookup (r_fs s) p with
          | Some data =>
              match lseek_base (Z_to_bv 64 whence) cur (len_word data) with
              | Some base =>
                  match lseek_dest base (Z_to_bv 64 off) with
                  | None => SkErr EINVAL
                  | Some r => SkTo r (fe_at e r)
                  end
              | None => SkNone
              end
          | None => SkNone
          end
      | None => SkNone
      end
  end.

Definition r_open_okb (s : RSt) (p : path) (fl : Z) : bool :=
  if open_word fl =? 0 then match fs_lookup (r_fs s) p with Some _ => true | None => false end
  else negb (fs_under (r_fs s) p)
       && (if is_excl_create (open_word fl) || (open_word fl =? excl_append_create_flags)
           then match fs_lookup (r_fs s) p with Some _ => false | None => true end
           else true).

(** lps's lowest fd is free (else every open answers an errno: [GzioNodesMF.fd_freeb]). *)
Definition r_fd_free (s : RSt) : bool :=
  match fd_lookup (r_fds s) (alloc_fd (r_fds s)) with None => true | Some _ => false end.

Lemma r_write_ghost_eq : forall p0 fds fs nx w fd bs,
  let s' := write_ghost fd bs (mkGSt p0 fds fs) in
  r_write_ghost fd bs (mkRSt fds fs nx w) = mkRSt (gs_fds s') (gs_fs s') nx w.
Proof.
  intros p0 fds fs nx w fd bs. unfold write_ghost, r_write_ghost. cbn [gs_fds gs_fs r_fds r_fs].
  destruct (fd_lookup fds (Z_to_bv 64 fd)) as [[]|]; try reflexivity;
    destruct (fs_lookup fs _); reflexivity.
Qed.


Lemma r_seek_eq : forall p0 fds fs nx w fd off wh,
  seek_ghost (mkGSt p0 fds fs) fd off wh = r_seek (mkRSt fds fs nx w) fd off wh.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The actions                                                               *)
(* ------------------------------------------------------------------------- *)

(** The allocator: NULL only at an overflowing size (as the plain malloc), else counter addresses; fresh bytes are
    zeros. *)
Definition r_malloc (n : Z) : M RSt (option Z) :=
  fun s => if Malloc.size_overflows n then Ret (Ok (None, s))
           else Ret (Ok (Some (r_next s), rs_next (r_next s + Z.max n 0 + 16) s)).
Definition r_free (_ : option Z) : M RSt unit := mret tt.
Definition r_fresh (_ : Z) (n : Z) : M RSt (list Z) := mret (repeat 0 (Z.to_nat n)).

(** write(fd, bs): lps's answer ([Lib.Nodes.write_res]) for a file of any size. *)
Definition r_write (s : RSt) (fd : Z) (bs : list byte) : option (Z * RSt) :=
  match r_gfd s fd with
  | None | Some (FdFile _ _) | Some FdDir => Some (- EBADF, s)
  | Some (FdFileW p _) =>
      match fs_lookup (r_fs s) p with
      | Some _ => Some (bv_unsigned (len_word bs), r_write_ghost fd bs s)
      | None => None
      end
  | Some (FdFileA p off) =>
      match fs_lookup (r_fs s) p with
      | Some data =>
          if rw_pos_einvalb off (Z.of_nat (length bs)) then Some (- EINVAL, s)
          else if (append_max_bytes <=? Z.of_nat (length data))%Z then Some (- EFBIG, s)
          else Some (bv_unsigned (len_word (append_cut data bs)), r_write_ghost fd (append_cut data bs) s)
      | None => None
      end
  | Some _ => None
  end.

Definition r_sys_write (fd : Z) (bs : list Z) : M RSt Z :=
  mbind mget (fun s =>
    if fd_rangeb fd && (1 <=? zlen bs)
    then match r_write s fd (bytes_of bs) with
         | Some (r, s') => mbind (mput s') (fun _ => mret r)
         | None => munr
         end
    else munr).

(** read(fd, n): lps's answer ([Lib.Nodes.nstep] at [NRead]), over real data. *)
Definition r_read (s : RSt) (fd n : Z) : option (Z * list Z * RSt) :=
  let k := Z_to_bv 64 fd in
  match fd_lookup (r_fds s) k with
  | None | Some (FdFileW _ _) | Some (FdFileA _ _) => Some (- EBADF, [], s)
  | Some FdDir => Some (- EISDIR, [], s)
  | Some (FdFile p off) =>
      match fs_lookup (r_fs s) p with
      | Some data =>
          let bs := file_read data off (Z_to_bv 64 n) in
          Some (zlen bs, map bv_unsigned bs, rs_fds (fd_insert (r_fds s) k (FdFile p (off + len_word bs)%bv)) s)
      | None => None
      end
  | Some _ => None
  end.

Definition r_sys_read (fd n : Z) : M RSt (Z * list Z) :=
  mbind mget (fun s =>
    if fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000)
    then match r_read s fd n with
         | Some (r, bs, s') => mbind (mput s') (fun _ => mret (r, bs))
         | None => munr
         end
    else munr).

(** lseek(fd, off, whence): lps's answer ([Lib.Nodes.lseek_res]); GzSt's [g_sys_lseek] without its room test. *)
Definition r_sys_lseek (fd off whence : Z) : M RSt Z :=
  mbind mget (fun s =>
    if negb (fd_rangeb fd) then munr else
    match r_seek s fd off whence with
    | SkNone => munr
    | SkErr e => mret (- e)
    | SkTo r e' => mbind (mput (rs_fds (fd_insert (r_fds s) (Z_to_bv 64 fd) e') s)) (fun _ => mret (bv_unsigned r))
    end).

(** The errno lps answers an open that cannot succeed (the callers only test its sign). *)
Definition r_open_errno (s : RSt) (p : path) (fl : Z) : Z :=
  if negb (r_fd_free s) then EMFILE
  else if open_word fl =? 0 then ENOENT
  else if fs_under (r_fs s) p then EISDIR else EEXIST.

(** open(path, fl, mode): refusable when lps lets it succeed with a free descriptor.  A second fd on a name is
    left out ([munr]): the harness closes every fd before it opens the name again. *)
Definition r_sys_open (path : list Z) (fl mode : Z) : M RSt Z :=
  mbind mget (fun s =>
    let p := bytes_of path in
    let fl' := Z.lor fl O_LARGEFILE in
    if fd_names_path (r_fds s) p then munr
    else if r_open_okb s p fl' && r_fd_free s
    then mbind r_bit (fun b =>
           if b then mret (- ENOMEM)
           else let v := bv_unsigned (alloc_fd (r_fds s)) in
                (* an update of the state after [r_bit], never [mput] of [s]: that would give the bit back *)
                mbind (mupd (fun s0 => rs_fs (open_fs (r_fs s0) p fl')
                                         (rs_fds (fd_insert (r_fds s0) (Z_to_bv 64 v) (open_entry p fl')) s0)))
                      (fun _ => mret v))
    else mret (- r_open_errno s p fl')).

(** fcntl(fd, F_SETFD, FD_CLOEXEC). *)
Definition r_sys_fcntl (fd cmd _ : Z) : M RSt Z :=
  if (cmd =? F_SETFD) && fd_rangeb fd
  then mbind mget (fun s => mret (match r_gfd s fd with None => - EBADF | Some _ => 0 end))
  else munr.

(** close(fd); close(-1) is the kernel's fd 2^32 - 1. *)
Definition r_sys_close (fd : Z) : M RSt Z :=
  let neg := fd =? -1 in
  if neg || fd_rangeb fd then
    mbind mget (fun s =>
      let k := Z_to_bv 64 (if neg then 2 ^ 32 - 1 else fd) in
      match fd_lookup (r_fds s) k with
      | None => mret (- EBADF)
      | Some _ => mbind (mput (rs_fds (fd_remove (r_fds s) k) s)) (fun _ => mret 0)
      end)
  else munr.

(** unlinkat(AT_FDCWD, path, flags) ([Lib.RelSpecF.unlink_res]): refusable at an unlink of a file no fd names
    (lps answers [Unmodeled] when a fd names it).  An rmdir of an implied directory with no entry is left out:
    GzSt's [gzio_name_canon] says the name's implied directory always shows one. *)
Definition r_unlinkat (path : list Z) (flags : Z) : M RSt Z :=
  mbind mget (fun s =>
    let p := bytes_of path in
    let rmdir := flags =? AT_REMOVEDIR in
    if fs_under (r_fs s) p then
      (if rmdir then (if fs_entry_under (r_fs s) p then mret (- ENOTEMPTY) else munr)
       else mret (- EISDIR_N))
    else match fs_lookup (r_fs s) p with
         | None => mret (- ENOENT)
         | Some _ =>
             if rmdir then mret (- ENOTDIR)
             else if fd_names_path (r_fds s) p then munr
             else mbind r_bit (fun b =>
                    if b then mret (- ENOMEM)
                    else mbind (mupd (fun s0 => rs_fs (fs_remove (r_fs s0) p) s0)) (fun _ => mret 0))
         end).

(** Stack cells: the copied prefix, then zeros, then the NUL; an uninitialized cell is zeros. *)
Definition r_vla_open (i : vla_init) : M RSt (list Z) :=
  match i with
  | VCopy v => mret (vla_bytes v [])
  | VZero v => mret (vla_bytes v [])
  | VNone sz => mret (repeat 0 (Z.to_nat sz))
  end.

(* ------------------------------------------------------------------------- *)
(* The effect records and the call function                                  *)
(* ------------------------------------------------------------------------- *)

Definition RDS : Type := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.DInstance.dstate Z.

(** A run that issues no node and no pick: its result and final state; [None] for [munr]. *)
Definition rpure {A} (m : M RSt A) (s : RSt) : option (A * RSt) :=
  match m s with Ret (Ok p) => Some p | _ => None end.

Definition r_init (fds : fdtab) (fs : Fs.Fs) (w : list bool) : RSt := mkRSt fds fs 65536 w.

Section Ref.
Context {RIS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
(** The inflate side (E1 fixes it). *)
Variable ri_init2 : M RSt (RIS + Z).
Variable ri_inflate : RIS -> list Z -> Z -> M RSt (RIS * Z * list Z * Z * option (list Z)).  (* 1.4: monadic *)
Variable ri_reset : RIS -> RIS.
Variable ri_end : RIS -> M RSt Z.
Variable gfuel : nat.

Definition refops : gz_ops (M RSt) Z RDS RIS :=
  @mkGzOps (M RSt) Z RDS RIS (@mret RSt) (@mbind RSt) (@munr RSt)
    r_malloc r_free r_fresh r_sys_write r_sys_read r_sys_lseek r_sys_close r_sys_open r_sys_fcntl
    strerror vsnprintf
    (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.DInstance.gd_init2_of r_malloc r_free r_fresh)
    OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.DInstance.gd_deflate_of OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.DInstance.gd_reset_of
    OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDP.DP_Bridge.gd_params_of
    (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.DInstance.gd_end_of r_free)
    ri_init2 ri_inflate ri_reset ri_end.

(** The adapter's line is not part of a call (run_calls_p prints it). *)
Definition refhops : h_ops (M RSt) := @mkHOps (M RSt) (fun _ => mret tt) r_unlinkat r_vla_open (mret tt).

(** One patched [LLVMFuzzerTestOneInput] on the payload [d], from the fd table [fds] and file system [fs], with
    the refusal word [w]: its result (0, or -1 after a [goto exit]), the fd table and file system it leaves,
    and the rest of the word. *)
Definition gz_call (d : list Z) (fds : fdtab) (fs : Fs.Fs) (w : list bool)
    : option (Z * fdtab * Fs.Fs * list bool) :=
  match rpure (fuzz_one_p refops refhops gfuel d) (r_init fds fs w) with
  | Some (r, s') => Some (r, r_fds s', r_fs s', r_w s')
  | None => None
  end.

(** [n] calls in a row, each from where the last one left the files and the word. *)
Fixpoint gz_calls (d : list Z) (n : nat) (fds : fdtab) (fs : Fs.Fs) (w : list bool)
    : option (list Z * fdtab * Fs.Fs * list bool) :=
  match n with
  | O => Some ([], fds, fs, w)
  | S n' =>
      match gz_call d fds fs w with
      | Some (r, fds1, fs1, w1) =>
          match gz_calls d n' fds1 fs1 w1 with
          | Some (rs, fds2, fs2, w2) => Some (r :: rs, fds2, fs2, w2)
          | None => None
          end
      | None => None
      end
  end.

End Ref.
